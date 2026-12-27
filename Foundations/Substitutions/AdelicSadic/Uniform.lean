/- Ravel Project, various models
Common-matrix uniform coincidence for arbitrary nonunit and unit
Pisot families. Uses Dan Rust's subset automaton on the complete pool. -/
import Foundations.Substitutions.AdelicSadic.CommonPower
import Foundations.Substitutions.AdelicSadic.LatticeClosure
namespace PisotSpec.AdelicSadic.Family
open Matrix Subst NonunitReturnSeparation OrderedResidueSupport ExposedPairExclusion
open DigitOccupancy LevelBalance ResetBranching
noncomputable section
variable {d : ℕ} (F : AdelicSadic.Family d)
local notation "Z" => Fin d → ℤ
def IntegralOffset (o : Overlap d) := ∃ z : Z, observedLength F.ell z = o.2.2

theorem no_product_trap (hd : 2 ≤ d) (w : List F.ι) (hw : w ≠ [])
    (T : Finset (Overlap d)) (ne : T.Nonempty)
    (ok : ∀ o ∈ T, IsOverlap F.ell o ∧ F.IntegralOffset o)
    (nc : ∀ o ∈ T, ¬ coincident o)
    (cl : ∀ o ∈ T, ∀ c, (F.block w).IsChild (F.beta^w.length) F.ell o c → c ∈ T) : False := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨o,ho⟩ := ne
  have det : (F.block w).mat.det ≠ 0 := by
    rw [block_mat, Matrix.det_pow]
    exact pow_ne_zero _ F.nonsingular
  exact no_lattice_trap hd (F.block_pisot w hw)
    (PisotSpec.NoRealTrap.onlyLength_of_det (F.block_pisot w hw) (F.block_length w) det)
    (F.block_length w)
    (T := T) ⟨fun o h => (ok o h).1,nc,cl⟩ o ho (ok o ho).2

theorem uniform_pool (hd : 2 ≤ d) (P : Finset (Overlap d))
    (ok : ∀ o ∈ P, IsOverlap F.ell o ∧ F.IntegralOffset o)
    (cl : ∀ s o c, o ∈ P → (F.subst s).IsChild F.beta F.ell o c → c ∈ P)
    (w : List F.ι) (long : 2^P.card ≤ w.length) (o : Overlap d) (ho : o ∈ P) :
    ∃ c, (F.block w).IsChild (F.beta^w.length) F.ell o c ∧ coincident c := by
  apply SAdicCommonMatrix.uniform_geometric_coincidence F.subst P
    (zero_lt_one.trans F.pisot.2.1) (F.lengths (Classical.arbitrary F.ι)).1
    F.lengths (fun o h => (ok o h).1) cl _ w long o ho
  exact fun u hu T ne sub nc => F.no_product_trap hd u hu T ne
    (fun x hx => ok x (sub hx)) nc

theorem common_contraction (hd : 2 ≤ d) :
    ∃ (I : Type) (_ : Fintype I) (H : (Z) →+ (I → ℂ)) (θ : ℝ), 0 ≤ θ ∧ θ < 1 ∧
      (∀ z, ‖H (F.mat *ᵥ z)‖ ≤ θ * ‖H z‖) ∧
      ∀ r s : ℝ, {z : Z | |observedLength F.ell z| ≤ r ∧ ‖H z‖ ≤ s}.Finite := by
  classical
  let i := Classical.arbitrary F.ι
  obtain ⟨I,fI,H,θ,θ0,θ1,shrink,split⟩ :=
    full_split (F.subst i) ⟨0,by omega⟩ (by rw [F.same_mat]; exact F.pisot)
      (F.lengths i)
  rw [F.same_mat] at shrink
  refine ⟨I,fI,H,θ,θ0,θ1,shrink,?_⟩
  have coord (a : Fin d) : ∃ (c W : ℝ) (φ : (Fin d → ℤ) →+ ℝ), 0 ≤ W ∧
      (∀ E, |φ E| ≤ W * ‖H E‖) ∧ ∀ E : Fin d → ℤ, (E a : ℝ) = c * observedLength F.ell E + φ E := by
    obtain ⟨c,W,φ,W0,hφ,s⟩ := split (Pi.single a 1)
    refine ⟨c,W,φ,W0,hφ,fun E => ?_⟩
    rw [← s E]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ h; simp [h]
    · simp
  choose c W φ W0 hφ hs using coord
  · intro r s
    let K : ℝ := ∑ a, (|c a| * |r| + W a * |s|)
    have part (a : Fin d) : |c a| * |r| + W a * |s| ≤ K :=
      Finset.single_le_sum (f := fun a => |c a| * |r| + W a * |s|)
        (fun b _ => add_nonneg (by positivity) (mul_nonneg (W0 b) (abs_nonneg _))) (Finset.mem_univ a)
    refine (Finset.finite_toSet (Finset.Icc (fun _ : Fin d => -⌈K⌉) (fun _ => ⌈K⌉))).subset ?_
    rintro D ⟨h₁,h₂⟩
    have bound (a : Fin d) : |(D a : ℝ)| ≤ K := by
      rw [hs a D]
      refine (abs_add_le _ _).trans (le_trans ?_ (part a))
      refine add_le_add ?_ ?_
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h₁.trans (le_abs_self r)) (abs_nonneg _)
      · exact (hφ a D).trans (mul_le_mul_of_nonneg_left (h₂.trans (le_abs_self s)) (W0 a))
    have up (a : Fin d) : D a ≤ ⌈K⌉ := by
      have := (le_abs_self _).trans ((bound a).trans (Int.le_ceil K))
      exact_mod_cast this
    have down (a : Fin d) : -⌈K⌉ ≤ D a := by
      have := (neg_abs_le _).trans' (neg_le_neg ((bound a).trans (Int.le_ceil K)))
      exact_mod_cast this
    rw [Finset.coe_Icc]
    exact ⟨fun a => down a,fun a => up a⟩

theorem finite_pool (hd : 2 ≤ d) (seeds : Finset (Z)) :
    ∃ P : Finset (Overlap d),
      (∀ o ∈ P, IsOverlap F.ell o ∧ F.IntegralOffset o) ∧
      (∀ s o c, o ∈ P → (F.subst s).IsChild F.beta F.ell o c → c ∈ P) ∧
      ∀ i j z, z ∈ seeds → IsOverlap F.ell (i,j,observedLength F.ell z) →
        (i,j,observedLength F.ell z) ∈ P := by
  classical
  obtain ⟨I,fI,H,θ,h0,h1,shrink,fin⟩ := F.common_contraction hd
  let digs (s : F.ι) (i : Fin d) := (Finset.range ((F.subst s).img i).length).image
    (cut ((F.subst s).img i))
  let U := seeds ∪ Finset.univ.biUnion fun s => Finset.univ.biUnion (digs s)
  let B := ∑ z ∈ U, ‖H z‖
  have bp : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have cap (z) (hz : z ∈ U) : ‖H z‖ ≤ B :=
    Finset.single_le_sum (f := fun z => ‖H z‖) (fun _ _ => norm_nonneg _) hz
  have db (s i j) (hj : j < ((F.subst s).img i).length) :
      ‖H (cut ((F.subst s).img i) j)‖ ≤ B :=
    cap _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)⟩⟩))
  let R := 2*B/(1-θ)
  have e : R*(1-θ) = 2*B := div_mul_cancel₀ _ (by linarith)
  have br : B ≤ R := by
    apply (le_div_iff₀ (by linarith : 0 < 1-θ)).mpr
    nlinarith
  let L := ∑ i, F.ell i
  have capL (i) : F.ell i ≤ L := Finset.single_le_sum (f := F.ell)
    (fun j _ => ((F.lengths (Classical.arbitrary F.ι)).1 j).le) (Finset.mem_univ _)
  let Zs := (fin L R).toFinset
  let put (v : (Fin d × Fin d) × (Z)) : Overlap d := (v.1.1,v.1.2,observedLength F.ell v.2)
  let P := ((Finset.univ ×ˢ Zs).image put).filter (IsOverlap F.ell)
  have add (i j : Fin d) (z : Z) (h : ‖H z‖ ≤ R)
      (ov : IsOverlap F.ell (i,j,observedLength F.ell z)) :
      (i,j,observedLength F.ell z) ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨((i,j),z),
      Finset.mem_product.mpr ⟨Finset.mem_univ _,(fin L R).mem_toFinset.mpr ⟨?_,h⟩⟩,rfl⟩,ov⟩
    rw [abs_le]
    exact ⟨(neg_le_neg (capL j)).trans ov.2.le,ov.1.le.trans (capL i)⟩
  refine ⟨P,?_,?_,fun i j z hz => add i j z ((cap z (Finset.mem_union_left _ hz)).trans br)⟩
  · intro o ho
    obtain ⟨t,ov⟩ := Finset.mem_filter.mp ho
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp t
    exact ⟨ov,v.2,rfl⟩
  · intro s o c ho hc
    obtain ⟨⟨⟨i,j⟩,z⟩,hz,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ho).1
    have zr : ‖H z‖ ≤ R := ((fin L R).mem_toFinset.mp (Finset.mem_product.mp hz).2).2
    obtain ⟨u,v,hu,hv,rfl,ov⟩ := hc
    let x := cut ((F.subst s).img j) v
    let y := cut ((F.subst s).img i) u
    have bound : ‖H (F.mat *ᵥ z + x - y)‖ ≤ R := by
      rw [map_sub,map_add]
      have t := (shrink z).trans (mul_le_mul_of_nonneg_left zr h0)
      refine (norm_sub_le _ _).trans ?_
      have t₁ : ‖H x‖ ≤ B := db s j v hv
      have t₂ : ‖H y‖ ≤ B := db s i u hu
      linarith [norm_add_le (H (F.mat *ᵥ z)) (H x)]
    have dz := length_pow (F.lengths s) 1 z
    rw [F.same_mat,pow_one,pow_one] at dz
    have coord : observedLength F.ell (F.mat *ᵥ z + x - y) =
        F.beta * observedLength F.ell z + pos F.ell ((F.subst s).img j) v -
          pos F.ell ((F.subst s).img i) u := by
      rw [length_sub,length_add,dz,pos_cut,pos_cut]
    dsimp only [put] at ov ⊢
    rw [← coord] at ov ⊢
    exact add _ _ _ bound ov

theorem uniform_coincidence (hd : 2 ≤ d) (seeds : Finset (Z)) :
    ∃ N : ℕ, ∀ w : List F.ι, N ≤ w.length → ∀ i j z, z ∈ seeds →
      IsOverlap F.ell (i,j,observedLength F.ell z) →
      ∃ c, (F.block w).IsChild (F.beta^w.length) F.ell (i,j,observedLength F.ell z) c ∧
        coincident c := by
  obtain ⟨P,ok,cl,inc⟩ := F.finite_pool hd seeds
  exact ⟨2^P.card,fun w h i j z hz ov => F.uniform_pool hd P ok cl w h _ (inc i j z hz ov)⟩
end
end PisotSpec.AdelicSadic.Family
