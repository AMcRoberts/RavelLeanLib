import Foundations.Substitutions.ComponentActions.CoverFibreTransport

/-! Canonical finite information on the ACTUAL geometric fibre. Bijection
preserves its uniform distribution. This is a stationary finite extension,
not an assertion that it is a contracting Poisson boundary. -/
namespace Foundations.Substitutions.ComponentActions.CoverFibreTransport

open Foundations.Substitutions.Geometry

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B]
  [DecidableEq B] [Fintype E] [AddCommGroup Q]
  [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [Countable Q]
  (S : SelfReplicatingTiling T B E Q)

noncomputable def uniformFibreWeight (z : T) (_ : Fibre S z) : ℝ :=
  (S.degree z : ℝ)⁻¹

/-- Collision probability for two independent canonical sheet draws.
The actual finite contact set is used, without numbered sheets. -/
noncomputable def uniformFibreCollision (z : T) : ℝ := by
  let : Fintype (Fibre S z) := (S.cov_finite z).fintype
  exact ∑ r : Fibre S z, (uniformFibreWeight S z r)^2

noncomputable def uniformFibreMass (z : T) : ℝ := by
  letI : Fintype (Fibre S z) := (S.cov_finite z).fintype
  exact ∑ r : Fibre S z, uniformFibreWeight S z r

theorem uniformFibreMass_eq_one (z : T) (positive : 0<S.degree z) :
    uniformFibreMass S z=1 := by
  let : Fintype (Fibre S z) := (S.cov_finite z).fintype
  have card : Fintype.card (Fibre S z)=S.degree z := by
    change Fintype.card (S.cov z)=(S.cov z).ncard
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have degree : (S.degree z : ℝ)≠0 := by exact_mod_cast positive.ne'
  simp [uniformFibreMass, uniformFibreWeight, card, degree]

theorem uniformFibreCollision_eq (z : T) :
    uniformFibreCollision S z = (S.degree z : ℝ)⁻¹ := by
  classical
  let : Fintype (Fibre S z) := (S.cov_finite z).fintype
  have card : Fintype.card (Fibre S z)=S.degree z := by
    change Fintype.card (S.cov z)=(S.cov z).ncard
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  simp only [uniformFibreCollision, uniformFibreWeight, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card]
  by_cases zero : (S.degree z : ℝ)=0
  · simp [zero]
  · field_simp

/-- Pointwise equality of canonical weights at transported contacts. -/
theorem uniformFibreWeight_transport (z : T) (n : ℕ)
    (off : z∈S.Off) (offNext : S.Φ^[n] z∈S.Off) (r : Fibre S z) :
    uniformFibreWeight S (S.Φ^[n] z) (fibreMap S z n r)=
      uniformFibreWeight S z r := by
  unfold uniformFibreWeight
  rw [S.degree_eq_of_off _ _ offNext off]

noncomputable def uniformFibrePushforward (z : T) (n : ℕ)
    (t : Fibre S (S.Φ^[n] z)) : ℝ := by
  classical
  let : Fintype (Fibre S z) := (S.cov_finite z).fintype
  exact ∑ r : Fibre S z, if fibreMap S z n r=t then uniformFibreWeight S z r else 0

/-- Actual probability pushforward, with EVERY preimage summed. The good
point hypothesis supplies bijectivity rather than assuming a sheet action. -/
theorem uniformFibrePushforward_eq (z : T) (n : ℕ) (good : z∈S.goodSet)
    (off : z∈S.Off) (offNext : S.Φ^[n] z∈S.Off)
    (t : Fibre S (S.Φ^[n] z)) :
    uniformFibrePushforward S z n t=uniformFibreWeight S (S.Φ^[n] z) t := by
  classical
  letI : Fintype (Fibre S z) := (S.cov_finite z).fintype
  have bijective := fibreMap_bijective S z n good off offNext
  obtain ⟨r,rfl⟩ := bijective.2 t
  unfold uniformFibrePushforward
  rw [Finset.sum_eq_single r]
  · simpa using (uniformFibreWeight_transport S z n off offNext r).symm
  · intro s _ distinct
    have different : fibreMap S z n s≠fibreMap S z n r := fun same =>
      distinct (bijective.1 same)
    simp only [if_neg different]
  · intro missing
    exact False.elim (missing (Finset.mem_univ r))

theorem uniformFibreCollision_transport (z : T) (n : ℕ)
    (off : z∈S.Off) (offNext : S.Φ^[n] z∈S.Off) :
    uniformFibreCollision S (S.Φ^[n] z)=uniformFibreCollision S z := by
  rw [uniformFibreCollision_eq, uniformFibreCollision_eq,
    S.degree_eq_of_off _ _ offNext off]

theorem uniformFibreCollision_lt_one (z : T) (multiple : 1<S.degree z) :
    uniformFibreCollision S z<1 := by
  rw [uniformFibreCollision_eq]
  have degree : (1 : ℝ)<S.degree z := by exact_mod_cast multiple
  exact (inv_lt_one₀ (lt_trans zero_lt_one degree)).mpr degree

/-- Finite conserved phase cannot be silently treated as a contracting
boundary: its collision probability stays strictly below the Dirac value. -/
theorem regular_uniform_collision_not_tendsto_one (z : T)
    (regular : z∈regularOrbit S) (multiple : 1<S.degree z) :
    ¬Filter.Tendsto (fun n : ℕ => uniformFibreCollision S (S.Φ^[n] z))
      Filter.atTop (nhds 1) := by
  intro tends
  have constant : (fun n : ℕ => uniformFibreCollision S (S.Φ^[n] z))=
      (fun _ : ℕ => uniformFibreCollision S z) := by
    funext n
    exact uniformFibreCollision_transport S z n (by simpa using regular.2 0) (regular.2 n)
  rw [constant] at tends
  have same : uniformFibreCollision S z=1 := tendsto_nhds_unique tendsto_const_nhds tends
  exact (uniformFibreCollision_lt_one S z multiple).ne same

end Foundations.Substitutions.ComponentActions.CoverFibreTransport
