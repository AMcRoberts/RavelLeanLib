import Mathlib
import Foundations.Substitutions.PhysicalFields.ActualSubstitutionTileBijection
import Foundations.Substitutions.PhysicalFields.ActualCauchySummability

/-! Actual labelled endpoint Cauchy refinement. Geometry constructs the
parent/occurrence bijection; absolute summability justifies sigma/Fubini
reindexing of the FULL two-sided source series. -/
namespace ActualSubstitutionCauchyRefinement
open Foundations.Substitutions.Geometry ActualSubstitutionTileBijection
open ActualCauchySummability
open scoped BigOperators
noncomputable section
variable {A : Type*} {ell : A → ℝ}

def indexTileEquiv [Finite A] (P : LabelledIntervalPartition A ell) (origin : P.Tile) : ℤ ≃ P.Tile :=
  Equiv.ofBijective (P.tileAt origin) ⟨
    (fun _ _ h => (P.endpointAt_strictMono origin).injective (congrArg (fun t : P.Tile => t.val.1) h)),
    P.tileAt_surjective origin⟩

def tileCurvature (P : LabelledIntervalPartition A ell) (weight : A → ℂ) (a y : ℝ) : ℂ :=
  ∑' t : P.Tile, weight t.val.2*kernel a y t.val.1

theorem tileCurvature_eq_indexed [Finite A]
    (P : LabelledIntervalPartition A ell) (origin : P.Tile) (weight : A → ℂ) (a y : ℝ) :
    tileCurvature P weight a y=labelledCurvature P origin weight a y := by
  symm
  exact (indexTileEquiv P origin).tsum_eq
    (fun t : P.Tile => weight t.val.2*kernel a y t.val.1)

theorem tileCurvature_eq_canonical [Finite A]
    (P : LabelledIntervalPartition A ell) (weight : A → ℂ) (a y : ℝ) :
    tileCurvature P weight a y=curvature P weight a y := tileCurvature_eq_indexed P (anchor P) weight a y

/-- Both physical half-planes are absolutely summable. Height zero is
not treated as an analytic boundary value. -/
theorem indexed_norm_summable_of_ne_zero [Finite A]
    (P : LabelledIntervalPartition A ell) (origin : P.Tile) (weight : A → ℂ)
    (a y : ℝ) (hy : y ≠ 0) :
    Summable (fun n : ℤ => ‖weight (P.labelAt origin n)*kernel a y (P.endpointAt origin n)‖) := by
  have h := labelledCurvature_norm_summable P origin weight a |y| (abs_pos.mpr hy)
  apply h.congr
  intro n
  simp only [norm_mul,kernel_norm,sq_abs]

theorem tile_terms_norm_summable [Finite A]
    (P : LabelledIntervalPartition A ell) (weight : A → ℂ) (a y : ℝ) (hy : y ≠ 0) :
    Summable (fun t : P.Tile => ‖weight t.val.2*kernel a y t.val.1‖) := by
  apply ((indexTileEquiv P (anchor P)).summable_iff).mp
  exact indexed_norm_summable_of_ne_zero P (anchor P) weight a y hy

theorem tile_terms_summable [Finite A]
    (P : LabelledIntervalPartition A ell) (weight : A → ℂ) (a y : ℝ) (hy : y ≠ 0) :
    Summable (fun t : P.Tile => weight t.val.2*kernel a y t.val.1) :=
  (tile_terms_norm_summable P weight a y hy).of_norm

/-- Exact physical kernel identity with the actual prefix retained. -/
theorem kernel_real_affine (beta p a y x : ℝ) (hb : beta ≠ 0) :
    kernel a y (beta*x+p)=((beta^2:ℝ):ℂ)⁻¹*kernel ((a-p)/beta) (y/beta) x := by
  have hc : (beta:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have he : (a:ℂ)+(y:ℂ)*Complex.I-((beta*x+p:ℝ):ℂ)=
      (beta:ℂ)*((((a-p)/beta:ℝ):ℂ)+((y/beta:ℝ):ℂ)*Complex.I-(x:ℂ)) := by
    push_cast
    field_simp
    ring
  simp only [kernel,he,mul_pow,mul_inv,Complex.ofReal_pow]

/-- Reindex by the DERIVED actual child/parent-occurrence bijection.
This statement still retains the parent TILE and every occurrence index. -/
theorem curvature_all_children [Finite A]
    (P Q : LabelledIntervalPartition A ell) (sigma : A → List A)
    (beta : ℝ) (hb : 0 < beta) (hlen : ∀ b, total ell (sigma b)=beta*ell b)
    (himages : ∀ c : Child P sigma, childPoint P sigma beta c ∈ Q.tiles)
    (weight : A → ℂ) (a y : ℝ) (hy : y ≠ 0) :
    tileCurvature Q weight a y=
      ∑' t : P.Tile, ∑ j : Fin (sigma t.val.2).length,
        weight ((sigma t.val.2)[j.val])*
          kernel a y (beta*t.val.1+offset ell (sigma t.val.2) j.val) := by
  let E := childTileEquiv P Q sigma beta hb hlen himages
  have hs := E.summable_iff.mpr (tile_terms_summable Q weight a y hy)
  change Summable (fun c : Child P sigma =>
    weight (childPoint P sigma beta c).2*kernel a y (childPoint P sigma beta c).1) at hs
  have he : tileCurvature Q weight a y=∑' c : Child P sigma,
      weight (childPoint P sigma beta c).2*kernel a y (childPoint P sigma beta c).1 := by
    symm
    exact E.tsum_eq (fun t : Q.Tile => weight t.val.2*kernel a y t.val.1)
  rw [he]
  simpa only [Child,tsum_fintype,childPoint] using hs.tsum_sigma

theorem curvature_parent_occurrence_affine [Finite A]
    (P Q : LabelledIntervalPartition A ell) (sigma : A → List A)
    (beta : ℝ) (hb : 0 < beta) (hlen : ∀ b, total ell (sigma b)=beta*ell b)
    (himages : ∀ c : Child P sigma, childPoint P sigma beta c ∈ Q.tiles)
    (weight : A → ℂ) (a y : ℝ) (hy : y ≠ 0) :
    tileCurvature Q weight a y=((beta^2:ℝ):ℂ)⁻¹*
      ∑' t : P.Tile, ∑ j : Fin (sigma t.val.2).length,
        weight ((sigma t.val.2)[j.val])*
          kernel ((a-offset ell (sigma t.val.2) j.val)/beta) (y/beta) t.val.1 := by
  rw [curvature_all_children P Q sigma beta hb hlen himages weight a y hy]
  have he (t : P.Tile) :
      (∑ j : Fin (sigma t.val.2).length, weight ((sigma t.val.2)[j.val])*
        kernel a y (beta*t.val.1+offset ell (sigma t.val.2) j.val))=
      ((beta^2:ℝ):ℂ)⁻¹*(∑ j : Fin (sigma t.val.2).length,
        weight ((sigma t.val.2)[j.val])*
          kernel ((a-offset ell (sigma t.val.2) j.val)/beta) (y/beta) t.val.1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [kernel_real_affine beta _ a y _ (ne_of_gt hb)]
    ring
  simp_rw [he]
  exact tsum_mul_left

/-- Finite rows may be interchanged with an actual absolutely convergent
parent series. The hypotheses are proved below for each original prefix. -/
theorem tsum_finite_rows {T B : Type*} [Fintype B] {J : B → Type*} [∀ b, Fintype (J b)]
    (f : T → (b : B) → J b → ℂ) (hs : ∀ b j, Summable (fun t => f t b j)) :
    (∑' t, ∑ b, ∑ j, f t b j)=∑ b, ∑ j, ∑' t, f t b j := by
  rw [Summable.tsum_finsetSum (fun b _ => summable_sum (fun j _ => hs b j))]
  apply Finset.sum_congr rfl
  intro b hb
  exact Summable.tsum_finsetSum (fun j _ => hs b j)

section Rows
variable [Fintype A] [DecidableEq A]

def labelIndicator (b a : A) : ℂ := if b=a then 1 else 0

def rowTerm (P : LabelledIntervalPartition A ell) (sigma : A → List A) (beta : ℝ)
    (weight : A → ℂ) (a y : ℝ) (b : A) (j : Fin (sigma b).length) (t : P.Tile) : ℂ :=
  weight ((sigma b)[j.val])*labelIndicator b t.val.2*
    kernel ((a-offset ell (sigma b) j.val)/beta) (y/beta) t.val.1

theorem rowTerm_summable (P : LabelledIntervalPartition A ell) (sigma : A → List A)
    (beta : ℝ) (hb : beta ≠ 0) (weight : A → ℂ) (a y : ℝ) (hy : y ≠ 0)
    (b : A) (j : Fin (sigma b).length) : Summable (rowTerm P sigma beta weight a y b j) := by
  have h := tile_terms_summable P (labelIndicator b)
    ((a-offset ell (sigma b) j.val)/beta) (y/beta) (div_ne_zero hy hb)
  have hm : Summable (fun t : P.Tile => weight ((sigma b)[j.val])*
      (labelIndicator b t.val.2*kernel ((a-offset ell (sigma b) j.val)/beta) (y/beta) t.val.1)) :=
    h.mul_left (weight ((sigma b)[j.val]))
  apply hm.congr
  intro t
  unfold rowTerm
  ring

/-- This is an exact parent-label partition of the FULL occurrence sum,
not a replacement of individual occurrences by incidence counts. -/
theorem parent_row_partition (P : LabelledIntervalPartition A ell) (sigma : A → List A)
    (beta : ℝ) (weight : A → ℂ) (a y : ℝ) (t : P.Tile) :
    (∑ j : Fin (sigma t.val.2).length, weight ((sigma t.val.2)[j.val])*
      kernel ((a-offset ell (sigma t.val.2) j.val)/beta) (y/beta) t.val.1)=
    ∑ b : A, ∑ j : Fin (sigma b).length, rowTerm P sigma beta weight a y b j t := by
  rw [Finset.sum_eq_single t.val.2]
  · simp [rowTerm,labelIndicator]
  · intro b hb hne
    simp [rowTerm,labelIndicator,hne]
  · intro hn
    simp at hn

theorem rowTerm_tsum (P : LabelledIntervalPartition A ell) (sigma : A → List A)
    (beta : ℝ) (weight : A → ℂ) (a y : ℝ) (b : A) (j : Fin (sigma b).length) :
    (∑' t : P.Tile, rowTerm P sigma beta weight a y b j t)=
      weight ((sigma b)[j.val])*tileCurvature P (labelIndicator b)
        ((a-offset ell (sigma b) j.val)/beta) (y/beta) := by
  simp only [rowTerm,tileCurvature,mul_assoc]
  exact tsum_mul_left

/-- The COMPLETE finite original-prefix Cauchy identity, now derived from
actual output tiles, parent/occurrence bijection and absolute convergence.
It holds in both physical half-planes and keeps every prefix position. -/
theorem tileCurvature_full_prefix_refinement
    (P Q : LabelledIntervalPartition A ell) (sigma : A → List A)
    (beta : ℝ) (hb : 0 < beta) (hlen : ∀ b, total ell (sigma b)=beta*ell b)
    (himages : ∀ c : Child P sigma, childPoint P sigma beta c ∈ Q.tiles)
    (weight : A → ℂ) (a y : ℝ) (hy : y ≠ 0) :
    tileCurvature Q weight a y=((beta^2:ℝ):ℂ)⁻¹*
      ∑ b : A, ∑ j : Fin (sigma b).length, weight ((sigma b)[j.val])*
        tileCurvature P (labelIndicator b) ((a-offset ell (sigma b) j.val)/beta) (y/beta) := by
  rw [curvature_parent_occurrence_affine P Q sigma beta hb hlen himages weight a y hy]
  congr 1
  simp_rw [parent_row_partition P sigma beta weight a y]
  rw [tsum_finite_rows (fun t b j => rowTerm P sigma beta weight a y b j t)
    (rowTerm_summable P sigma beta (ne_of_gt hb) weight a y hy)]
  simp_rw [rowTerm_tsum]

theorem canonical_full_prefix_refinement
    (P Q : LabelledIntervalPartition A ell) (sigma : A → List A)
    (beta : ℝ) (hb : 0 < beta) (hlen : ∀ b, total ell (sigma b)=beta*ell b)
    (himages : ∀ c : Child P sigma, childPoint P sigma beta c ∈ Q.tiles)
    (weight : A → ℂ) (a y : ℝ) (hy : y ≠ 0) :
    curvature Q weight a y=((beta^2:ℝ):ℂ)⁻¹*
      ∑ b : A, ∑ j : Fin (sigma b).length, weight ((sigma b)[j.val])*
        curvature P (labelIndicator b) ((a-offset ell (sigma b) j.val)/beta) (y/beta) := by
  simpa only [tileCurvature_eq_canonical] using
    tileCurvature_full_prefix_refinement P Q sigma beta hb hlen himages weight a y hy

/-- The actual signed-sheet identity, with every original source prefix
and both complete infinite endpoint series retained. -/
theorem signed_full_prefix_refinement
    (Pp Pm Qp Qm : LabelledIntervalPartition A ell) (sigma : A → List A)
    (beta : ℝ) (hb : 0 < beta) (hlen : ∀ b, total ell (sigma b)=beta*ell b)
    (hip : ∀ c : Child Pp sigma, childPoint Pp sigma beta c ∈ Qp.tiles)
    (him : ∀ c : Child Pm sigma, childPoint Pm sigma beta c ∈ Qm.tiles)
    (weight : A → ℂ) (a y : ℝ) (hy : y ≠ 0) :
    curvature Qp weight a y-curvature Qm weight a y=((beta^2:ℝ):ℂ)⁻¹*
      ∑ b : A, ∑ j : Fin (sigma b).length, weight ((sigma b)[j.val])*
        (curvature Pp (labelIndicator b) ((a-offset ell (sigma b) j.val)/beta) (y/beta)-
         curvature Pm (labelIndicator b) ((a-offset ell (sigma b) j.val)/beta) (y/beta)) := by
  rw [canonical_full_prefix_refinement Pp Qp sigma beta hb hlen hip weight a y hy,
    canonical_full_prefix_refinement Pm Qm sigma beta hb hlen him weight a y hy]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  ring
end Rows

#print axioms indexTileEquiv
#print axioms tileCurvature_eq_indexed
#print axioms tileCurvature_eq_canonical
#print axioms indexed_norm_summable_of_ne_zero
#print axioms tile_terms_norm_summable
#print axioms tile_terms_summable
#print axioms kernel_real_affine
#print axioms curvature_all_children
#print axioms curvature_parent_occurrence_affine
#print axioms tsum_finite_rows
#print axioms rowTerm_summable
#print axioms parent_row_partition
#print axioms rowTerm_tsum
#print axioms tileCurvature_full_prefix_refinement
#print axioms canonical_full_prefix_refinement
#print axioms signed_full_prefix_refinement
end
end ActualSubstitutionCauchyRefinement
