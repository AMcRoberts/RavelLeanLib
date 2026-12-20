/- Ravel Project, various models
Packet exclusions and comparison after restriction to a normal subgroup.
The comparison produces the frame and the correcting character. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SpinDescent
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SphericalWords
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin
open Matrix TraceComparison
variable {G K n I : Type} [Group G] [Field K] [Fintype n] [DecidableEq n]
    [Fintype I] [DecidableEq I]

/-- An Arthur string of length at least two would exhibit a pair of
unitary roots with ratio the residue cardinality. -/
theorem no_string {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (q : ℕ) (large : 1 < q) : x ≠ q * y := by
  intro h
  rw [h,norm_mul,hy,mul_one,Complex.norm_natCast] at hx
  exact (ne_of_gt large) (by exact_mod_cast hx)

/-- A split packet yields a nontrivial commuting projection. Equal
traces on the products would force it to be scalar. -/
theorem no_split [Nonempty n] (ρ σ : G →* Mat n K) (a : I → G)
    (size : Fintype.card I = Fintype.card n * Fintype.card n)
    (full : (TraceComparison.gram (ρ ∘ a)).det ≠ 0)
    (P : Mat n K) (idem : P*P = P) (nz : P ≠ 0) (proper : P ≠ 1)
    (comm : ∀ g, σ g * P = P * σ g) :
    ∃ i j, (ρ (a i*a j)).trace ≠ (σ (a i*a j)).trace := by
  by_contra! eq
  have e : TraceComparison.gram (ρ ∘ a) = TraceComparison.gram (σ ∘ a) := by
    ext i j
    simpa only [TraceComparison.gram,Matrix.of_apply,Function.comp_apply,map_mul] using eq j i
  rw [e] at full
  obtain ⟨c,hc⟩ := centralizer _ size full P (fun i => comm _)
  rw [hc,← map_mul] at idem
  obtain ⟨i⟩ := ‹Nonempty n›
  have ce : c*c = c := by
    simpa [Matrix.scalar_apply] using congrArg (fun X : Mat n K => X i i) idem
  rcases mul_eq_zero.mp (show c * (c-1) = 0 by rw [mul_sub,mul_one,ce,sub_self]) with h|h
  · exact nz (by rw [hc,h,map_zero])
  · exact proper (by rw [hc,sub_eq_zero.mp h,map_one])

def based (σ : G →* Mat n K) (P : (Mat n K)ˣ) : G →* Mat n K where
  toFun g := (↑P⁻¹ : Mat n K) * σ g * P.val
  map_one' := by simp
  map_mul' g h := by simp only [map_mul,Matrix.mul_assoc,Units.mul_inv_cancel_left]

set_option maxHeartbeats 550000 in
theorem restrict_frame [Nonempty n] (ρ σ : G →* Mat n K)
    (H : Subgroup G) (a : I → H)
    (size : Fintype.card I = Fintype.card n * Fintype.card n)
    (full : (TraceComparison.gram (fun i => ρ (a i))).det ≠ 0)
    (tr : ∀ h : H, (ρ h).trace = (σ h).trace) :
    ∃ P : (Mat n K)ˣ, ∀ h ∈ H, based σ P h = ρ h := by
  have same : testsAgree (ρ.comp H.subtype) (σ.comp H.subtype) a id := fun w => tr (testWord a id w)
  obtain ⟨P,_,inter⟩ := (tests_iff_frame (ρ.comp H.subtype) (σ.comp H.subtype) a (id : H → H) size full).mp same
  refine ⟨P,?_⟩
  intro h hh
  have e : σ h * P.val = P.val * ρ h := inter ⟨h,hh⟩
  change (↑P⁻¹ : Mat n K) * σ h * P.val = ρ h
  rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,Units.inv_mul,one_mul]

theorem descend_character [Nonempty n] (ρ σ : G →* Mat n K) (o : n)
    (H : Subgroup G) [H.Normal] (a : I → H)
    (size : Fintype.card I = Fintype.card n * Fintype.card n)
    (full : (TraceComparison.gram (fun i => ρ (a i))).det ≠ 0)
    (tr : ∀ h : H, (ρ h).trace = (σ h).trace)
    (S T : (Mat n K)ˣ) (μ ν : G → K)
    (matchH : ∀ h ∈ H, μ h = ν h)
    (left : ∀ g, (ρ g)ᵀ * S.val * ρ g = μ g • S.val)
    (right : ∀ g, (σ g)ᵀ * T.val * σ g = ν g • T.val) :
    ∃ (P : (Mat n K)ˣ) (θ : G →* K),
      (∀ h ∈ H, θ h = 1) ∧ (∀ g, ν g = θ g^2 * μ g) ∧
      (∀ g, (θ g)⁻¹ • based σ P g = ρ g) := by
  obtain ⟨P,same⟩ := restrict_frame ρ σ H a size full tr
  have law := ratio_eq ρ (based σ P) o H same a size full
  let L := P.valᵀ * T.val * P.val
  have lu : IsUnit L := (((isUnit_transpose _).mpr P.isUnit).mul T.isUnit).mul P.isUnit
  have change (g : G) : (based σ P g)ᵀ * L * based σ P g = ν g • L := by
    have inter : σ g * P.val = P.val * based σ P g := by
      change _ = P.val * ((↑P⁻¹ : Mat n K) * σ g * P.val)
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Units.mul_inv,one_mul]
    have trans : (based σ P g)ᵀ * P.valᵀ = P.valᵀ * (σ g)ᵀ := by
      rw [← transpose_mul,← transpose_mul,inter]
    calc
      _ = (based σ P g)ᵀ * P.valᵀ * T.val * (P.val * based σ P g) := by
        simp only [L,Matrix.mul_assoc]
      _ = P.valᵀ * ((σ g)ᵀ * T.val * σ g) * P.val := by
        rw [trans,← inter]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [right,mul_smul_comm,smul_mul_assoc]
  refine ⟨P,correction ρ (based σ P) o law,
    fun h hh => correction_trivial _ _ _ law h (same h hh),?_,corrected _ _ _ law⟩
  exact square_multiplier ρ (based σ P) o H same a size full law S lu.unit μ ν matchH left change

end Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin
