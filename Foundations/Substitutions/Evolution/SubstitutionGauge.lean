import Foundations.Substitutions.Evolution.CausalSectors

/-! # The substitution is a gauge field

The torus shell is the lattice `ℤ^m` modulo `l`. The substitution's charge
group at level `k` is the quotient of addresses by the supercounts
`M^k ℤ^m`; as `k` grows these quotients form the solenoid. A character `ρ`
of the charge group into a gauge group gives each axis the link variable
`ρ(-φ(e_i))`, where `φ` is the charge.

* The field is flat: every plaquette is exactly `1`, so it has zero action.
* The holonomy around a torus cycle along axis `i` is `ρ(-l φ(e_i))`.
* For faithful `ρ` the cycle closes exactly when `l e_i` lies in the
  supercounts, so whether the gauge closes is the substitution's own
  arithmetic.

The plaquette is the plaquette of the public Wilson specification, with
the axis type a parameter.
-/

namespace Foundations.Substitutions.Evolution.SubstitutionGauge

open PisotSpec PisotSpec.Subst Matrix CausalSectors

variable {m : ℕ} {l : ℕ} {G : Type*} [Group G]

/-- Sites of the periodic lattice. -/
abbrev Site (m l : ℕ) := Fin m → ZMod l

/-- Link variables on the periodic lattice. -/
abbrev Config (m l : ℕ) (G : Type*) := Site m l × Fin m → G

/-- The plaquette holonomy in the plane `(i, j)` at `x`. -/
def plaquette (U : Config m l G) (x : Site m l) (i j : Fin m) : G :=
  U (x, i) * (U (x + Pi.single i 1, j) * ((U (x + Pi.single j 1, i))⁻¹ * (U (x, j))⁻¹))

/-- A pure gauge: links are differences of a site gauge. -/
def pureGauge (h : Site m l → G) : Config m l G := fun e => h e.1 * (h (e.1 + Pi.single e.2 1))⁻¹

/-- Pure gauges are flat. -/
theorem plaquette_pure (h : Site m l → G) (x : Site m l) (i j : Fin m) :
    plaquette (pureGauge h) x i j = 1 := by
  unfold plaquette pureGauge
  dsimp only
  rw [add_right_comm x (Pi.single j 1) (Pi.single i 1)]
  group

variable (σ : Subst m) (k : ℕ)

/-- The charge group at level `k`. -/
abbrev Charge := Addr m ⧸ supercounts σ k

/-- The link variable of axis `i` for a character `ρ` of the charge group. -/
def link (ρ : Multiplicative (Charge σ k) →* G) (i : Fin m) : G :=
  ρ (Multiplicative.ofAdd (-(phase σ k (Pi.single i 1))))

/-- The substitution's gauge field on the torus of period `l`. -/
def substGauge (ρ : Multiplicative (Charge σ k) →* G) : Config m l G := fun e => link σ k ρ e.2

variable {σ k}

/-- Character values commute. -/
theorem link_commute (ρ : Multiplicative (Charge σ k) →* G) (i j : Fin m) :
    link σ k ρ i * link σ k ρ j = link σ k ρ j * link σ k ρ i := by
  unfold link
  rw [← map_mul ρ, ← map_mul ρ, mul_comm]

/-- The substitution's gauge field is flat: every plaquette is `1`. -/
theorem substGauge_flat (ρ : Multiplicative (Charge σ k) →* G) (x : Site m l) (i j : Fin m) :
    plaquette (substGauge (l := l) σ k ρ) x i j = 1 := by
  unfold plaquette substGauge
  dsimp only
  rw [← mul_assoc, link_commute ρ i j, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]

/-- The holonomy around the torus cycle along axis `i`. -/
def holonomy (U : Config m l G) (x : Site m l) (i : Fin m) : G :=
  ((List.range l).map fun (t : ℕ) => U (x + (t : ZMod l) • Pi.single i 1, i)).prod

theorem holonomy_eq (ρ : Multiplicative (Charge σ k) →* G) (x : Site m l) (i : Fin m) :
    holonomy (substGauge (l := l) σ k ρ) x i =
      ρ (Multiplicative.ofAdd (-(l • phase σ k (Pi.single i 1)))) := by
  unfold holonomy substGauge
  change ((List.range l).map (fun _ => link σ k ρ i)).prod = _
  rw [List.map_const', List.prod_replicate, List.length_range]
  unfold link
  rw [← map_pow ρ, ← ofAdd_nsmul, neg_nsmul]

/-- Closing: for a faithful character the cycle along axis `i` closes
exactly when `l e_i` is a supercount. -/
theorem closes_iff (ρ : Multiplicative (Charge σ k) →* G) (hρ : Function.Injective ρ)
    (x : Site m l) (i : Fin m) :
    holonomy (substGauge (l := l) σ k ρ) x i = 1 ↔ l • (Pi.single i 1 : Addr m) ∈ supercounts σ k := by
  rw [holonomy_eq, ← map_one ρ]
  constructor
  · intro e
    have e' := hρ e
    rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, neg_eq_zero] at e'
    change l • (QuotientAddGroup.mk (Pi.single i 1) : Charge σ k) = 0 at e'
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at e'
    exact e'
  · intro mem
    congr 1
    rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, neg_eq_zero]
    change l • (QuotientAddGroup.mk (Pi.single i 1) : Charge σ k) = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact mem

end Foundations.Substitutions.Evolution.SubstitutionGauge
