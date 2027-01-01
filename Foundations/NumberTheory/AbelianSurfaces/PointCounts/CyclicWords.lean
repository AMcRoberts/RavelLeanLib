import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicPopulation

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG.Phase Scalar.Places
open NumberField RamanujanBound.Statement MeasureTheory
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open private integrable_cusp_slice from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

variable {n : ℕ}
local notation "G" => GL (Fin n) 𝔸[ℚ]

/-- All challenge cusp laws closed under linear operations. -/
def space (n : ℕ) : Submodule ℂ (GL (Fin n) 𝔸[ℚ] → ℂ) where
  carrier := {φ | Continuous φ ∧ (∃ C, ∀ g, ‖φ g‖ ≤ C) ∧
    (∀ γ : GL (Fin n) ℚ, ∀ g, φ (ratAdele n γ * g) = φ g) ∧ IsCuspidal φ}
  zero_mem' := by
    refine ⟨continuous_const,⟨0,fun _ => le_of_eq norm_zero⟩,fun _ _ => rfl,?_⟩
    intro meas borel μ haar k lo hi g
    exact integral_zero _ _
  add_mem' := by
    rintro a b ⟨ca,⟨A,ba⟩,la,za⟩ ⟨cb,⟨B,bb⟩,lb,zb⟩
    refine ⟨ca.add cb,⟨A+B,fun g => (norm_add_le _ _).trans (add_le_add (ba g) (bb g))⟩,
      fun γ g => congrArg₂ (· + ·) (la γ g) (lb γ g),?_⟩
    intro meas borel μ haar k lo hi g
    simp only [Pi.add_apply]
    rw [integral_add (integrable_cusp_slice a ca la k g meas borel μ haar)
      (integrable_cusp_slice b cb lb k g meas borel μ haar),za μ k lo hi,zb μ k lo hi,add_zero]
  smul_mem' := by
    rintro c a ⟨ca,⟨A,ba⟩,la,za⟩
    refine ⟨continuous_const.mul ca,⟨‖c‖*A,fun g => ?_⟩,
      fun γ g => congrArg (c * ·) (la γ g),?_⟩
    · rw [Pi.smul_apply,smul_eq_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (ba g) (norm_nonneg _)
    intro meas borel μ haar k lo hi g
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [integral_const_mul,za μ k lo hi, mul_zero]

def transport (a : G) : space n →ₗ[ℂ] space n where
  toFun φ := ⟨fun g => φ.val (g*a),by
    obtain ⟨cont,⟨C,bd⟩,left,z⟩ := φ.property
    refine ⟨cont.comp (continuous_id.mul continuous_const),⟨C,fun g => bd (g*a)⟩,
      fun γ g => ?_,?_⟩
    · dsimp only; rw [mul_assoc,left]
    intro meas borel μ haar k lo hi g
    simp only [mul_assoc]
    exact z μ k lo hi (g*a)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {S : Finset LocalHecke.Prime}
open PointCounts.HeckeCoincidence

/-- The same admitted child pairs for linear operators and scalar readings. -/
def admittedSum {M : Type*} [AddCommMonoid M] (r : HeckeConstraint n S)
    (v : r.Sheet → M) : M :=
  let _ := localSheetsGLFintype r.p n r.j r.hj
  let a : Fin r.degree := ⟨0,r.degree_pos⟩
  ∑ ij ∈ exits r.degree_pos (a,a), v ((Fintype.equivFin r.Sheet).symm ij.1)

theorem admittedSum_indexed {M : Type*} [AddCommMonoid M] (r : HeckeConstraint n S)
    (v : r.Sheet → M) : admittedSum r v =
    let _ := localSheetsGLFintype r.p n r.j r.hj
    ∑ i : Fin r.degree, v ((Fintype.equivFin r.Sheet).symm i) := by
  let a : Fin r.degree := ⟨0,r.degree_pos⟩
  have e : exits r.degree_pos (a,a) =
      Finset.univ.image (fun i : Fin r.degree => (i,i)) := by
    ext ⟨i,j⟩
    rw [exits_iff]
    simp [eq_comm]
  unfold admittedSum
  dsimp only
  rw [e,Finset.sum_image]
  exact fun _ _ _ _ eq => congrArg Prod.fst eq

def sheets (r : HeckeConstraint n S) : space n →ₗ[ℂ] space n :=
  admittedSum r fun s => transport (matrixAt r.p (s.out.val * glHecke r.p n r.j))

theorem sheets_indexed (r : HeckeConstraint n S) : sheets r =
  let _ := localSheetsGLFintype r.p n r.j r.hj
  ∑ j : Fin r.degree, transport
    (matrixAt r.p (((Fintype.equivFin r.Sheet).symm j).out.val * glHecke r.p n r.j)) := by
  exact admittedSum_indexed r (fun s => transport (matrixAt r.p (s.out.val * glHecke r.p n r.j)))

def word : List (HeckeConstraint n S) → space n →ₗ[ℂ] space n
  | [] => LinearMap.id
  | r :: rs => (sheets r).comp (word rs)

def seed (w : LocalHecke.Prime) [NeZero n] : space n :=
  let h := cusp_form w (n:=n)
  ⟨form w,h.continuous,h.bounded,h.left,h.cuspidal⟩

theorem word_cuspidal (w : LocalHecke.Prime) [NeZero n] (rs : List (HeckeConstraint n S)) :
    IsCuspidal (word rs (seed w)).val :=
  (word rs (seed w)).property.2.2.2

theorem row_exact [NeZero n] {N : ℕ} (v : Fin N ↪ LocalHecke.Prime)
    (α : LocalHecke.Prime → Fin n → ℂ) (r : HeckeConstraint n S) (i : Fin N) :
    heckeRowVec (population v) S α r i =
      (sheets r (seed (v i))).val r.g - r.expected α * form (v i) r.g := by
  rw [HeckeConstraint.index_exact]
  simp only [HeckeConstraint.reading,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (show (r.degree : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr r.degree_pos.ne')]
  rw [sheets_indexed]
  simp only [LinearMap.sum_apply,Submodule.coe_sum,Finset.sum_apply]
  rfl

theorem disjoint (p q : LocalHecke.Prime) (h : p ≠ q) (a : LocalGL p n) (b : LocalGL q n) :
    matrixAt p a * matrixAt q b = matrixAt q b * matrixAt p a := by
  have ea : arch n (matrixAt p a * matrixAt q b) = arch n (matrixAt q b * matrixAt p a) := by
    rw [map_mul,map_mul,arch_one,arch_one]
  have ef : finite n (matrixAt p a * matrixAt q b) = finite n (matrixAt q b * matrixAt p a) := by
    rw [map_mul,map_mul,matrix_at,matrix_at]
    apply finite_slide
    rw [projGLAt_embedGLAt_ne n h,mul_one,one_mul]
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact Prod.ext (Scalar.Cusp.ratInfRingEquiv.injective
    (congrFun (congrFun (congrArg (fun a => a.val) ea) i) j))
    (congrFun (congrFun (congrArg (fun a => a.val) ef) i) j)

/-- Move the ramified shift past every sheet, retaining the same phase. -/
theorem word_shift (w : LocalHecke.Prime) (hw : w ∈ S) (a : LocalGL w n)
    (rs : List (HeckeConstraint n S)) (φ : space n) :
    transport (matrixAt w a) (word rs φ) = word rs (transport (matrixAt w a) φ) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [word,LinearMap.comp_apply,LinearMap.comp_apply,← ih]
    rw [sheets_indexed]
    simp only [LinearMap.sum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    let _ := localSheetsGLFintype r.p n r.j r.hj
    let b := ((Fintype.equivFin r.Sheet).symm j).out.val * glHecke r.p n r.j
    apply Subtype.ext
    funext g
    change (word rs φ).val (g * matrixAt w a * matrixAt r.p b) =
      (word rs φ).val (g * matrixAt r.p b * matrixAt w a)
    have h : w ≠ r.p := fun eq => r.hp (eq ▸ hw)
    rw [mul_assoc,disjoint w r.p h,mul_assoc]

theorem word_character [NeZero n] (w : LocalHecke.Prime) (hw : w ∈ S)
    (rs : List (HeckeConstraint n S)) (y : glK w n)
    (Y : Matrix (Fin n) (Fin n) (LocalInt w))
    (e : y.val.val = liftMat w (1 + (localPiInt w)^2 • Y)) :
    transport (matrixAt w y.val) (word rs (seed w)) = sign w Y • word rs (seed w) := by
  have h : transport (matrixAt w y.val) (seed w) = sign w Y • seed (n:=n) w := by
    apply Subtype.ext
    funext g
    exact (form_right w g y Y e).trans (mul_comm _ _)
  rw [word_shift w hw,h,map_smul]

variable [NeZero n] (w : LocalHecke.Prime)

/-- All word lengths at once, with the original section as the empty word. -/
def orbit (S : Finset LocalHecke.Prime) : Submodule ℂ (space n) :=
  Submodule.span ℂ (Set.range (fun rs : List (HeckeConstraint n S) => word rs (seed w)))

theorem orbit_live (S : Finset LocalHecke.Prime) : orbit (n:=n) w S ≠ ⊥ := by
  have mem : seed (n:=n) w ∈ orbit w S := Submodule.subset_span ⟨[],rfl⟩
  intro eq
  rw [eq,Submodule.mem_bot] at mem
  exact (cusp_form w (n:=n)).ne_zero (congrArg Subtype.val mem)

theorem sheets_preserve (r : HeckeConstraint n S) :
    ∀ φ ∈ orbit (n:=n) w S, sheets r φ ∈ orbit w S := by
  intro φ hφ
  change φ ∈ Submodule.span ℂ _ at hφ
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨rs,rfl⟩ := hx
    exact Submodule.subset_span ⟨r :: rs,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

/-- A single pair of evaluation arguments recovers every reading in
the orbit, even after taking linear combinations of different words. -/
theorem orbit_pair (hw : w ∈ S) (hn : 1 < n) :
    ∃ a : G, ∃ c : ℂ, c ≠ 0 ∧
      (∀ φ ∈ orbit w S, ∀ g : G, φ.val (g*a) - φ.val g = c * φ.val g) ∧
      form w a - form w (1 : G) = c := by
  obtain ⟨_,y,Y,e,nz,_⟩ := local_move w (1 : LocalGL w n) 1 Nat.one_pos hn
  let a := matrixAt w y.val
  let c := sign w Y - 1
  have act (φ : space n) (mem : φ ∈ orbit w S) : transport a φ = sign w Y • φ := by
    change φ ∈ Submodule.span ℂ _ at mem
    induction mem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨rs,rfl⟩ := hx
      exact word_character w hw rs y Y e
    | zero => rw [map_zero,smul_zero]
    | add x z _ _ hx hz => rw [map_add,hx,hz,smul_add]
    | smul d x _ hx => rw [map_smul,hx,smul_comm]
  have recover (φ : space n) (mem : φ ∈ orbit w S) (g : G) :
      φ.val (g*a) - φ.val g = c * φ.val g := by
    have eq : φ.val (g*a) = sign w Y * φ.val g :=
      congrFun (congrArg Subtype.val (act φ mem)) g
    rw [eq,show c = sign w Y - 1 from rfl,sub_mul,one_mul]
  refine ⟨a,c,sub_ne_zero.mpr nz,recover,?_⟩
  have eq := recover (seed w) (Submodule.subset_span ⟨[],rfl⟩) 1
  change form w (1*a) - form w (1 : G) = c * form w (1 : G) at eq
  rw [one_mul,form_one,mul_one] at eq
  rw [form_one]
  exact eq

#print axioms word_cuspidal
#print axioms row_exact
#print axioms word_character
#print axioms orbit_live
#print axioms sheets_preserve
#print axioms orbit_pair
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
