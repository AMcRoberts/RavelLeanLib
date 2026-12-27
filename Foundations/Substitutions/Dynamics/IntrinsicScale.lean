import Foundations.Substitutions.Dynamics.IntrinsicTiling

/-! A common dilation is extra structure on the substitution language.
At each candidate scale the alternative below either produces lengths or
certifies their impossibility by a vector in the standard simplex. -/
namespace PisotSpec.IntrinsicTiling

open Matrix Subst Polynomial
open Foundations.Substitutions.Geometry.PhysicalWordRealization
variable {n : ℕ}

noncomputable def incidence (σ : Subst n) : Matrix (Fin n) (Fin n) ℝ :=
  σ.mat.map (Int.castRingHom ℝ)

noncomputable def balance (σ : Subst n) (b : ℝ) := Matrix.scalar (Fin n) b - incidence σ

/-- A nonnegative discrepancy of total one is incompatible with
a strictly positive row that annihilates the balance matrix. -/
def Obstruction (σ : Subst n) (b : ℝ) : Prop :=
  ∃ v : Fin n → ℝ, balance σ b *ᵥ v ∈ stdSimplex ℝ (Fin n)

theorem balance_iff (σ : Subst n) (b : ℝ) (ℓ : Fin n → ℝ) :
    σ.LengthVec b ℓ ↔ (∀ i, 0 < ℓ i) ∧ ℓ ᵥ* balance σ b = 0 := by
  rw [LengthVec,balance,vecMul_sub,sub_eq_zero]
  refine and_congr_right fun _ => ?_
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [Matrix.scalar_apply,Matrix.vecMul_diagonal]
  simp only [Matrix.vecMul, dotProduct,incidence,Matrix.map_apply,Int.coe_castRingHom]

theorem incompatible {σ : Subst n} {b : ℝ} {ℓ : Fin n → ℝ}
    (L : σ.LengthVec b ℓ) (h : Obstruction σ b) : False := by
  obtain ⟨v,pos,one⟩ := h
  have some : ∃ i, 0 < (balance σ b *ᵥ v) i := by
    by_contra! none
    have zero : balance σ b *ᵥ v = 0 := funext fun i => le_antisymm (none i) (pos i)
    simp [zero] at one
  obtain ⟨i,hi⟩ := some
  have p : 0 < ℓ ⬝ᵥ (balance σ b *ᵥ v) :=
    Finset.sum_pos' (fun j _ => mul_nonneg (L.1 j).le (pos j))
      ⟨i,Finset.mem_univ i,mul_pos (L.1 i) hi⟩
  rw [dotProduct_mulVec,((balance_iff σ b ℓ).mp L).2,zero_dotProduct] at p
  exact lt_irrefl _ p

theorem lengths_iff (σ : Subst n) (b : ℝ) :
    (∃ ℓ, σ.LengthVec b ℓ) ↔ ¬ Obstruction σ b := by
  constructor
  · exact fun ⟨_,L⟩ => incompatible L
  intro h
  let D := balance σ b
  let S := LinearMap.range D.mulVecLin
  have dis : Disjoint (↑S : Set (Fin n → ℝ)) (stdSimplex ℝ (Fin n)) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨v,rfl⟩ hz
    exact h ⟨v,hz⟩
  obtain ⟨f,u,v,low,lt,high⟩ := geometric_hahn_banach_closed_compact S.convex
    S.closed_of_finiteDimensional (convex_stdSimplex ℝ (Fin n)) (isCompact_stdSimplex ℝ (Fin n)) dis
  have u0 : 0 < u := by simpa using low 0 (Submodule.zero_mem S)
  have annihilate (z : Fin n → ℝ) (hz : z ∈ S) : f z = 0 := by
    by_contra nz
    have test := low _ (S.smul_mem (u / f z) hz)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ nz] at test
    exact lt_irrefl _ test
  let l := fun i => f (Pi.single i 1)
  have asrow (x : Fin n → ℝ) : f x = l ⬝ᵥ x := by
    have e : ∑ i : Fin n, (x i) • (Pi.single i (1:ℝ) : Fin n → ℝ) = x := by
      funext a
      simp only [← Pi.single_smul,smul_eq_mul,mul_one,Finset.sum_apply,Fintype.sum_pi_single]
    calc f x = f (∑ i : Fin n, (x i) • (Pi.single i (1:ℝ) : Fin n → ℝ)) := congrArg f e.symm
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  refine ⟨l,(balance_iff σ b l).mpr ⟨fun i =>
    (u0.trans lt).trans (high _ (single_mem_stdSimplex ℝ i)),?_⟩⟩
  funext i
  have eq := annihilate _ (D.mulVecLin.mem_range_self (Pi.single i 1))
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one,asrow] at eq
  exact eq

theorem candidate (σ : Subst n) (a : Fin n) {b : ℝ} {l : Fin n → ℝ} (L : σ.LengthVec b l) :
    b ∈ (incidence σ).charpoly.roots := by
  rw [Polynomial.mem_roots (incidence σ).charpoly_monic.ne_zero,Polynomial.IsRoot,
    Matrix.eval_charpoly,← Matrix.exists_vecMul_eq_zero_iff]
  exact ⟨l,fun z => (L.1 a).ne' (congrFun z a),((balance_iff σ b l).mp L).2⟩


open ATGConclusions

/-- The common scale can be recovered without supplying lengths.
When growth is detected, every admissible scale is expanding. -/
theorem scale_of_growth {σ : Subst n} (g : hasTiling σ = true)
    {b : ℝ} {l : Fin n → ℝ} (L : σ.LengthVec b l) : 1 < b := by
  obtain ⟨T⟩ := (tiling_iff σ l L.1).mpr g
  exact SpectralBridge.PisotMismatch.one_lt_of_tiling L T

/-- The finite set of possible scales is read off the incidence matrix.
Unsuccessful scales have certificates using that same matrix. -/
theorem no_scale_iff (σ : Subst n) (a : Fin n) :
    (∀ b l, ¬ σ.LengthVec b l) ↔
      ∀ b ∈ (incidence σ).charpoly.roots, Obstruction σ b := by
  constructor
  · intro none b _
    by_contra miss
    obtain ⟨l,L⟩ := (lengths_iff σ b).mpr miss
    exact none b l L
  · exact fun all _ _ L => incompatible L (all _ (candidate σ a L))

/-- Classification for a growing substitution. Both outcomes have a
tiling flow by every_substitution. The second outcome certifies why the
same positive lengths cannot make every image expand by the same factor. -/
theorem scale_cases (σ : Subst n) (g : hasTiling σ = true) :
    (∃ (b : ℝ) (l : Fin n → ℝ) (L : σ.LengthVec b l) (ex : 1 < b),
      b ∈ (incidence σ).charpoly.roots ∧ InvariantFlow σ l ∧
      (∀ X, TileChains.bd X = 0 → (¬ TileChains.Slow σ l X ↔
        ∃ k Q, CriticalCarrier.Tiled σ b l X k Q)) ∧
      (RegularPackets L ex ∨ SingularPacket L ex) ∧
      ¬ (RegularPackets L ex ∧ SingularPacket L ex)) ∨
    ((∀ b ∈ (incidence σ).charpoly.roots, Obstruction σ b) ∧
      ∀ b l, ¬ σ.LengthVec b l) := by
  obtain ⟨_,a,_⟩ := (hasTiling_iff_long σ).mp g 1
  by_cases common : ∃ b l, σ.LengthVec b l
  · obtain ⟨b,l,L⟩ := common
    have ex := scale_of_growth g L
    exact Or.inl ⟨b,l,L,ex,candidate σ a L,(flow_iff σ l L.1).mpr g,expanding_coverage L ex⟩
  · push Not at common
    exact Or.inr ⟨(no_scale_iff σ a).mp common,common⟩


open OrderedSourceRefinement

/-- A child retains both its parent and its position in that parent's
image. Erased parents have no slots. -/
abbrev Slot (τ : Subst n) (w : List (Fin n)) :=
  Σ i : Fin w.length, Fin (τ.img (w.get i)).length

def place (τ : Subst n) (w : List (Fin n)) (s : Slot τ w) :
    Fin (w.flatMap τ.img).length := embed τ w s.1 s.2

theorem place_bijective (τ : Subst n) (w : List (Fin n)) :
    Function.Bijective (place τ w) := by
  constructor
  · rintro ⟨i,j⟩ ⟨a,b⟩ same
    obtain ⟨eq,h⟩ := same_embedded_occurrence τ w i a j b same
    subst a
    rw [show j = b from Fin.ext h]
  · intro z
    obtain ⟨i,j,hi,hj,split,_⟩ :=
      Foundations.Substitutions.Dynamics.ContactTheory.subst_take τ.img w z.val z.isLt
    refine ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,Fin.ext ?_⟩
    have eq := congrArg List.length split
    simp only [Foundations.WordSubstitution.substituteWord,List.length_take,min_eq_left z.isLt.le,List.length_append,min_eq_left hj.le] at eq
    exact eq.symm

/-- The physical unit position after another k steps is computed along
the original parent prefix and the original child prefix. -/
theorem prefix_transport (σ : Subst n) (w : List (Fin n)) (s : Slot σ w) (k : ℕ) :
    (((w.flatMap σ.img).take (place σ w s).val).map (width σ k)).sum =
      ((w.take s.1.val).map (width σ (k+1))).sum +
      (((σ.img (w.get s.1)).take s.2.val).map (width σ k)).sum := by
  rw [place,embed_prefix,List.map_append,List.sum_append]
  congr 1
  generalize w.take s.1.val = u
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      width_succ,ih]

/-- Incidence of the actual indexed slots at a cut. -/
def slotMatrix (τ : Subst n) (w : List (Fin n)) :
    Matrix (Slot τ w) (Fin (w.flatMap τ.img).length) ℤ :=
  fun s j => if place τ w s = j then 1 else 0

theorem slot_rank (τ : Subst n) (w : List (Fin n))
    {d : ℤ} (nd : ¬ IsUnit d)
    (Z : Matrix (Slot τ w) (Fin (w.flatMap τ.img).length) ℤ)
    (cong : ∀ i j, d ∣ slotMatrix τ w i j - Z i j) :
    (Z.map (Int.castRingHom ℚ)).rank = (w.flatMap τ.img).length := by
  have bij := place_bijective τ w
  have block : (slotMatrix τ w).submatrix id (place τ w) = 1 := by
    ext i j
    simp [slotMatrix,Matrix.one_apply,bij.1.eq_iff]
  refine le_antisymm (by simpa using Matrix.rank_le_card_width (Z.map (Int.castRingHom ℚ))) ?_
  have lower := ExactATG.cut_rank_int nd cong id (place τ w) block
  rwa [Fintype.card_congr (Equiv.ofBijective _ bij),Fintype.card_fin] at lower

/-- No length or scale is an input at any horizon. -/
theorem rank_at_depth (σ : Subst n) (k : ℕ) (w : List (Fin n)) :
    ((slotMatrix (⟨σ.iter k⟩ : Subst n) w).map (Int.castRingHom ℚ)).rank =
      (w.map (width σ k)).sum := by
  rw [slot_rank (⟨σ.iter k⟩ : Subst n) w (d := 0) (by simp) _ (by simp),
    List.length_flatMap]
  rfl


/-- No supplied widths, expansion factor or assumptions on the rule.
The first conclusion tracks reads through all indexed refinements.
The second decides whether there is a tiling and classifies the possible
common dilations. When none exists the unit tiling and all finite
refinement identities still hold. -/
theorem intrinsic_main (σ : Subst n) :
    (∀ k (w : List (Fin n)),
      Function.Bijective (place (⟨σ.iter k⟩ : Subst n) w) ∧
      ((slotMatrix (⟨σ.iter k⟩ : Subst n) w).map (Int.castRingHom ℚ)).rank =
        (w.map (width σ k)).sum) ∧
    ((hasTiling σ = false ∧ (∃ N, ∀ k a, width σ k a < N) ∧
      ∀ ℓ : Fin n → ℝ, IsEmpty (PhysicalTiling σ.img ℓ)) ∨
    (hasTiling σ = true ∧ Nonempty (PhysicalTiling σ.img (fun _ => 1)) ∧
      InvariantFlow σ (fun _ => 1) ∧
      ((∃ (b : ℝ) (l : Fin n → ℝ) (L : σ.LengthVec b l) (ex : 1 < b),
        b ∈ (incidence σ).charpoly.roots ∧ InvariantFlow σ l ∧
        (∀ X, TileChains.bd X = 0 → (¬ TileChains.Slow σ l X ↔
          ∃ k Q, CriticalCarrier.Tiled σ b l X k Q)) ∧
        (RegularPackets L ex ∨ SingularPacket L ex) ∧
        ¬ (RegularPackets L ex ∧ SingularPacket L ex)) ∨
      ((∀ b ∈ (incidence σ).charpoly.roots, Obstruction σ b) ∧
        ∀ b l, ¬ σ.LengthVec b l)))) := by
  refine ⟨fun k w => ⟨place_bijective _ _,rank_at_depth σ k w⟩,?_⟩
  rcases every_substitution σ with ⟨g,tiling,flow,_⟩ | stopped
  · exact Or.inr ⟨g,tiling,flow,scale_cases σ g⟩
  · exact Or.inl stopped

end PisotSpec.IntrinsicTiling
