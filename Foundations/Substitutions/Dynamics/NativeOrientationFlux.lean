import Foundations.Substitutions.Dynamics.NativeIntegralCarrier

/-! Test the scalar odd ansatz on the actual complete child list. Its
defect has one-signed physical flux at each vertex: it vanishes exactly
when no outgoing occurrence changes sign. No such condition is assumed
from NC. This is a limitation of the ansatz, not a limitation of LCP. -/
namespace PisotSpec

open PairedOccurrenceEnumeration
variable {n : ℕ}

noncomputable def orientationFlipMass (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (V : Set (OriginalOverlap n)) (closed : OriginalClosed sigma ell V)
    (h : V → ℚ) (v : V) : ℝ := by
  classical
  exact ((originalChildren sigma ell V closed v).map fun t =>
    if h t=h v then 0 else stateMass (nativeGeometry sigma beta ell) (nativePairState ell t.val)).sum

theorem orientationDefect_flip_flux (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (V : Set (OriginalOverlap n)) (closed : OriginalClosed sigma ell V)
    (h : V → ℚ) (signs : ∀ v, h v=1 ∨ h v= -1) (v : V) :
    Lam ell (orientationDefect sigma ell V closed h v)=
      -2*(h v : ℝ)*orientationFlipMass sigma beta ell V closed h v := by
  classical
  rw [orientationDefect_physical_flux sigma beta]
  have point (t : V) : ((h t-h v : ℚ) : ℝ)*
      stateMass (nativeGeometry sigma beta ell) (nativePairState ell t.val)=
      (-2*(h v : ℝ))*(if h t=h v then 0 else
        stateMass (nativeGeometry sigma beta ell) (nativePairState ell t.val)) := by
    rcases signs v with hv | hv <;> rcases signs t with ht | ht <;> rw [hv,ht] <;> norm_num
  simp_rw [point]
  exact List.sum_map_mul_left _ _ _

theorem native_overlap_mass_positive (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (v : OriginalOverlap n)
    (legal : Subst.IsOverlap ell (originalProjection ell v)) :
    0<stateMass (nativeGeometry sigma beta ell) (nativePairState ell v) := by
  apply overlap_mass_positive _ lengths.1
  dsimp only [InteriorOverlap,nativeGeometry,nativePairState]
  change Lam ell v.2.2<ell v.1 ∧ -ell v.2.1<Lam ell v.2.2 at legal
  constructor <;> linarith [legal.1,legal.2]

theorem orientationFlipMass_zero_iff (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (V : Set (OriginalOverlap n))
    (closed : OriginalClosed sigma ell V)
    (legal : ∀ v∈V, Subst.IsOverlap ell (originalProjection ell v))
    (h : V → ℚ) (v : V) :
    orientationFlipMass sigma beta ell V closed h v=0 ↔
      ∀ t∈originalChildren sigma ell V closed v, h t=h v := by
  classical
  let mass (t : V) := stateMass (nativeGeometry sigma beta ell) (nativePairState ell t.val)
  have positive (t : V) : 0 < mass t := native_overlap_mass_positive sigma beta ell lengths t.val (legal t.val t.property)
  have nonnegative (xs : List V) : 0≤(xs.map (fun t => if h t=h v then 0 else mass t)).sum := by
    apply List.sum_nonneg
    intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    split_ifs
    · exact le_rfl
    · exact (positive t).le
  have equivalence (xs : List V) :
      (xs.map (fun t => if h t=h v then 0 else mass t)).sum=0 ↔ ∀ t∈xs, h t=h v := by
    induction xs with
    | nil => simp
    | cons t xs ih =>
      by_cases same : h t=h v
      · simpa [same] using ih
      · constructor
        · intro zero
          have tail := nonnegative xs
          have head := positive t
          simp only [List.map_cons,List.sum_cons,if_neg same] at zero
          linarith
        · intro all
          exact False.elim (same (all t (by simp)))
  exact equivalence _

theorem orientationDefect_physical_zero_iff_no_flip (sigma : Subst n)
    (beta : ℝ) (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (V : Set (OriginalOverlap n)) (closed : OriginalClosed sigma ell V)
    (legal : ∀ v∈V, Subst.IsOverlap ell (originalProjection ell v))
    (h : V → ℚ) (signs : ∀ v, h v=1 ∨ h v= -1) (v : V) :
    Lam ell (orientationDefect sigma ell V closed h v)=0 ↔
      ∀ t∈originalChildren sigma ell V closed v, h t=h v := by
  have factor : -2*(h v : ℝ)≠0 := by rcases signs v with hv | hv <;> rw [hv] <;> norm_num
  have physical := orientationDefect_flip_flux sigma beta ell V closed h signs v
  rw [← orientationFlipMass_zero_iff sigma beta ell lengths V closed legal h v]
  constructor
  · intro zero
    rw [zero] at physical
    exact (mul_eq_zero.mp physical.symm).resolve_left factor
  · intro zero
    rw [physical,zero,mul_zero]

theorem orientationDefect_zero_iff_no_flip (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (V : Set (OriginalOverlap n)) (closed : OriginalClosed sigma ell V)
    (legal : ∀ v∈V, Subst.IsOverlap ell (originalProjection ell v))
    (h : V → ℚ) (signs : ∀ v, h v=1 ∨ h v= -1) (v : V) :
    orientationDefect sigma ell V closed h v=0 ↔
      ∀ t∈originalChildren sigma ell V closed v, h t=h v := by
  rw [← orientationDefect_physical_zero_iff_no_flip sigma beta ell lengths V closed legal h signs v]
  constructor
  · intro zero
    simp [zero,Lam]
  · intro zero
    apply Lam_injective_of_irreducible sigma irreducible beta ell lengths
    rw [zero]
    simp [Lam]

inductive OriginalChildReach (sigma : Subst n) (ell : Fin n → ℝ)
    (V : Set (OriginalOverlap n)) (closed : OriginalClosed sigma ell V) : V → V → Prop
  | refl (v : V) : OriginalChildReach sigma ell V closed v v
  | snoc {a b c : V} : OriginalChildReach sigma ell V closed a b →
      c∈originalChildren sigma ell V closed b → OriginalChildReach sigma ell V closed a c

/-- If a vertex reaches its exchanged partner, NO odd ±1 scalar gauge
can make h*J covariant. Its discrepancy has nonzero physical length at
some vertex, so it is not the desired original length-kernel witness. -/
theorem exchange_path_forces_physical_defect (sigma : Subst n)
    (beta : ℝ) (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (V : Set (OriginalOverlap n)) (closed : OriginalClosed sigma ell V)
    (legal : ∀ v∈V, Subst.IsOverlap ell (originalProjection ell v))
    (exclosed : ∀ v∈V, originalExchange v∈V)
    (h : V → ℚ) (signs : ∀ v, h v=1 ∨ h v= -1)
    (odd : ∀ v, h (fibreExchange V exclosed v)= -h v)
    (v : V) (path : OriginalChildReach sigma ell V closed v (fibreExchange V exclosed v)) :
    ∃ w : V, Lam ell (orientationDefect sigma ell V closed h w)≠0 := by
  classical
  by_contra none
  push Not at none
  have noFlip (w : V) := (orientationDefect_physical_zero_iff_no_flip sigma beta ell lengths V closed legal h signs w).mp (none w)
  have constant {a b : V} (walk : OriginalChildReach sigma ell V closed a b) : h b=h a := by
    induction walk with
    | refl => rfl
    | snoc past edge ih => exact (noFlip _ _ edge).trans ih
  have equal : h (fibreExchange V exclosed v)=h v := constant path
  rw [odd] at equal
  rcases signs v with hv | hv <;> rw [hv] at equal <;> norm_num at equal

theorem canonical_odd_candidate_nonintertwining (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (beta_nonnegative : 0≤beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (V : Set (OriginalOverlap n)) [Fintype V]
    (closed : OriginalClosed sigma ell V)
    (legal : ∀ v∈V, Subst.IsOverlap ell (originalProjection ell v))
    (NC : ∀ v∈V, ¬Subst.coincident (originalProjection ell v))
    (exclosed : ∀ v∈V, originalExchange v∈V)
    (v : V) (path : OriginalChildReach sigma ell V closed v (fibreExchange V exclosed v)) :
    ¬(∀ x, orientedObservation ell V (sheetSign V exclosed)
        ((sigma.mat.map (Int.castRingHom ℚ)).transpose.mulVec x)=
      originalGraphTransfer sigma ell V closed (orientedObservation ell V (sheetSign V exclosed) x)) := by
  have signs (w : V) : sheetSign V exclosed w=1 ∨ sheetSign V exclosed w= -1 := by
    unfold sheetSign
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨w,nonzero⟩ := exchange_path_forces_physical_defect sigma beta ell lengths V closed legal exclosed
    (sheetSign V exclosed) signs (sheetSign_exchange V exclosed NC) v path
  intro intertwines
  have zero := (orientedObservation_intertwines_iff sigma irreducible beta beta_nonnegative ell lengths V closed
    (sheetSign V exclosed)).mp intertwines w
  apply nonzero
  simp [zero,Lam]

noncomputable def gaugeGraphTransfer (sigma : Subst n) (ell : Fin n → ℝ)
    (V : Set (OriginalOverlap n)) (closed : OriginalClosed sigma ell V)
    (h : V → ℚ) (f : V → ℚ) (v : V) : ℚ :=
  h v*originalGraphTransfer sigma ell V closed (fun t => h t*f t) v

/-- One can always repair the masked observation by changing to a SIGNED
vertex-gauge transfer. That is not the actual positive child-count operator
and must not be mistaken for an additional original dynamical factor. -/
theorem gaugeGraphTransfer_intertwines (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (beta_nonnegative : 0≤beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (V : Set (OriginalOverlap n))
    (closed : OriginalClosed sigma ell V) (h : V → ℚ)
    (signs : ∀ v, h v=1 ∨ h v= -1) (x : Fin n → ℚ) (v : V) :
    gaugeGraphTransfer sigma ell V closed h (orientedObservation ell V h x) v=
      orientedObservation ell V h ((sigma.mat.map (Int.castRingHom ℚ)).transpose.mulVec x) v := by
  have cancel : (fun t : V => h t*orientedObservation ell V h x t)=intervalObservation ell V x := by
    funext t
    change h t*(h t*intervalObservation ell V x t)=_
    rcases signs t with ht | ht <;> rw [ht] <;> ring
  unfold gaugeGraphTransfer
  rw [cancel,← intervalObservation_intertwines sigma irreducible beta beta_nonnegative ell lengths V closed]
  rfl

end PisotSpec
