/- Ravel Project, various models
Dan Rust and Claude's common-matrix S-adic manuscript, Theorem B.
The translation acts on the compact adelic quotient. Its finite
coordinate disappears automatically when the determinant is a unit. -/
import Foundations.Substitutions.AdelicSadic.Remainder
import Foundations.Substitutions.AdelicSadic.PrimeReadback
namespace PisotSpec.AdelicSadic
open MeasureTheory Filter Topology SadicGeomContext Subst Matrix
open Foundations.Substitutions.Geometry
noncomputable section
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- The hypotheses of the manuscript with the unit restriction removed
already supply every field of Family. -/
theorem family_exists (hd : 2 ≤ d) {I : Type*} [Fintype I] [Nonempty I]
    (s : I → Subst d) (M : Matrix (Fin d) (Fin d) ℤ) (common : ∀ i, (s i).mat = M)
    (β : ℝ) (hp : IsPisotPoly M.charpoly β)
    (hir : Irreducible ((M.map (Int.castRingHom ℚ)).charpoly)) :
    M.det ≠ 0 ∧ ∃ ell, ∀ i, (s i).LengthVec β ell := by
  have det : M.det ≠ 0 := by
    intro z
    let A := M.map (Int.castRingHom ℚ)
    have t : A.det = 0 := ((Int.castRingHom ℚ).map_det M).symm.trans (by simp [z])
    have dvd : Polynomial.X - Polynomial.C (0:ℚ) ∣ A.charpoly := by
      rw [Polynomial.dvd_iff_isRoot,Polynomial.IsRoot,Matrix.eval_charpoly]
      simp [Matrix.det_neg,t]
    obtain ⟨q,e⟩ := dvd
    have h : A.charpoly.natDegree = d := by simp [Matrix.charpoly_natDegree_eq_dim]
    have l := Polynomial.natDegree_X_sub_C (0:ℚ)
    rcases hir.isUnit_or_isUnit e with x|y
    · have := Polynomial.natDegree_eq_zero_of_isUnit x; omega
    · rw [e,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) y.ne_zero,l,
        Polynomial.natDegree_eq_zero_of_isUnit y] at h
      omega
  let i := Classical.arbitrary I
  obtain ⟨ell,hs⟩ := Resolution.exists_lengthVec (σ := s i) (by rwa [common]) (by rwa [common])
  exact ⟨det,ell,fun j => ⟨hs.1,fun b => by rw [common,← common i]; exact hs.2 b⟩⟩

def ofCommon (hd : 2 ≤ d) {I : Type*} [Fintype I] [Nonempty I]
    (s : I → Subst d) (M : Matrix (Fin d) (Fin d) ℤ) (common : ∀ i, (s i).mat = M)
    (β : ℝ) (hp : IsPisotPoly M.charpoly β)
    (hir : Irreducible ((M.map (Int.castRingHom ℚ)).charpoly)) : Family d where
  ι := I
  subst := s
  mat := M
  beta := β
  ell := (family_exists hd s M common β hp hir).2.choose
  same_mat := common
  nonsingular := (family_exists hd s M common β hp hir).1
  pisot := hp
  lengths := (family_exists hd s M common β hp hir).2.choose_spec

omit [NeZero d] in
theorem unit_internal (M : Matrix (Fin d) (Fin d) ℤ) (unit : M.det.natAbs = 1) :
    Subsingleton (Internal M) := by
  have nz : M.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  constructor
  intro x y
  apply internal_ext
  intro n
  have sub : Subsingleton (Residue M n) := (Nat.card_eq_one_iff_unique.mp
    (by rw [residue_card M nz,unit,one_pow])).1
  exact Subsingleton.elim _ _

theorem theorem_B (F : Family d) (hd : 2 ≤ d) (σ : ℕ → F.ι) (j : Fin d) :
    let C := canonicalCtx F
    let f := C.codingMap σ hd j
    let g := C.decode σ hd j rfl
    let μ := C.symbolicLaw σ hd j rfl
    Nonempty (ShiftSpace F σ) ∧
    (∀ w : ShiftSpace F σ, DenseRange (fun t : ℤ => iterateShift σ t w)) ∧
    (∀ w : ShiftSpace F σ, ∀ p : ℕ, 0 < p → iterateShift σ p w ≠ w) ∧
    IsProbabilityMeasure μ ∧
    (∀ t, MeasurePreserving (iterateShift σ t) μ μ) ∧
    (∀ ν : Measure (ShiftSpace F σ), IsProbabilityMeasure ν →
      ν.map (iterateShift σ 1) = ν → ν = μ) ∧
    CompactSpace C.GroupSpace ∧ T2Space C.GroupSpace ∧
    (∀ y, DenseRange (fun t : ℤ => C.orbit j t y)) ∧
    (∀ t : ℤ, MeasurePreserving (C.orbit j t) C.haar C.haar) ∧
    Continuous f ∧ Function.Surjective f ∧
    (∀ w t, f (iterateShift σ t w) = C.orbit j t (f w)) ∧
    MeasurePreserving f μ C.haar ∧ MeasurePreserving g C.haar μ ∧
    (g ∘ f =ᵐ[μ] id) ∧ (f ∘ g =ᵐ[C.haar] id) ∧
    (∀ t, g ∘ C.orbit j t =ᵐ[C.haar] iterateShift σ t ∘ g) ∧
    PureDiscreteSpectra (C.shiftProfile σ hd j rfl) ∧
    (∃ r : ShiftSpace F σ → Ambient F.mat, Continuous r ∧ (∀ w, C.project (r w) = f w) ∧
      ∀ w, C.Codes σ w.val (fun t => r (iterateShift σ t w))) ∧
    (∀ w : ShiftSpace F σ, C.reads σ j (f w) w.val ∧ ∃ p, C.Codes σ w.val p) ∧
    (∀ᵐ y ∂C.haar, ∃! w, w ∈ SadicSubshift F σ ∧ C.reads σ j y w) ∧
    (∀ i, C.haar.real (C.domain σ i) = C.frequency i) ∧
    ∃ B : ℝ, ∀ᵐ y ∂C.haar, ∀ i a n,
      |C.visits σ j i a n y - n * C.haar.real (C.domain σ i)| ≤ B := by
  intro C f g μ
  obtain ⟨w,hw⟩ := C.shift_nonempty σ
  have cp := C.coding_preserves σ hd j rfl
  exact ⟨⟨⟨w,hw⟩⟩,C.shift_dense σ,
    fun x p hp e => C.subshift_aperiodic hd σ x.val x.property p hp (congrArg Subtype.val e),
    C.symbolic_probability σ hd j rfl,C.measure_shift σ hd j rfl,
    fun ν _ => C.unique_symbolic σ hd j rfl ν,inferInstance,inferInstance,
    fun y => C.orbit_dense j y,C.move_haar j,C.coding_cont σ hd j,C.coding_onto σ hd j,
    C.coding_equiv σ hd j,cp,C.decode_preserves σ hd j rfl,C.inverse_left σ hd j rfl cp.map_eq,
    (C.decode_ae σ hd j rfl).mono (fun _ h => h.1),C.decode_orbit σ hd j rfl,
    C.shift_pure_discrete σ hd j rfl,C.coding_lift σ hd j,fun x => ⟨C.coding_reads σ hd j x,C.coded σ x.val x.property⟩,
    C.unique_itinerary hd rfl σ j,C.domain_mass σ hd j rfl,C.bounded_remainder σ hd j rfl⟩
end
end PisotSpec.AdelicSadic
