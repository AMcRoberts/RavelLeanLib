/- Ravel Project, various models
The actual arithmetic Frobenius on every fixed field of a finite
quotient. No Frobenius density or unramifiedness assumption. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DetectorFields
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.DetectorFields
open NumberField IdealSeries Surface Filter
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F] [Algebra F Closure]
    {D : Type} [Group D] [Fintype D] (q : Gal(Closure/F) →* D)
    (onto : Function.Surjective q)
    (op : ∀ H : Subgroup D, IsOpen (H.comap q : Set Gal(Closure/F)))
    (H : Subgroup D)

local instance : Algebra (𝓞 F) Closure :=
  ((algebraMap F Closure).comp (algebraMap (𝓞 F) F)).toAlgebra
local instance : IsScalarTower (𝓞 F) F Closure := IsScalarTower.of_algebraMap_eq fun _ => rfl
attribute [local instance] Ideal.Quotient.field

def atPrime (v : PrimeOf F) : Place F := ⟨v.asIdeal,v.isMaximal⟩

def FrobeniusAt (v : PrimeOf F) (g : Gal(Closure/F)) : Prop :=
  ∃ Q : Ideal (IntegersAbove F), Q.IsMaximal ∧ Q.LiesOver v.asIdeal ∧
    ∀ a : IntegersAbove F, ∃ b : IntegersAbove F, b.val = g a.val ∧
      b - a ^ (Nat.card (𝓞 F ⧸ v.asIdeal)) ∈ Q

set_option maxHeartbeats 800000 in
include onto op in
theorem cycle_law :
    letI := number q op H
    ∀ᶠ v : PrimeOf F in cofinite, ∀ g : Gal(Closure/F), FrobeniusAt v g → ∀ n : ℕ, 0 < n →
      CyclicDetector.fixed H (q g ^ n) =
        ∑ d ∈ n.divisors, d * IdealSeries.number (fieldAt q H) v d := by
  let := number q op H
  let r := reading q H onto
  filter_upwards [distinct_reductions (F := F) r (injective q onto op H)] with v hv
  rintro g ⟨Q,m,l,h⟩ n hn
  let k := IntegersAbove F ⧸ Q
  let φ := fun i => (Ideal.Quotient.mk Q).comp (r i)
  have sep : Function.Injective φ := hv Q l
  have base (i : D ⧸ H) (a : 𝓞 F) :
      φ i (algebraMap (𝓞 F) (𝓞 (fieldAt q H)) a) =
        algebraMap (𝓞 F ⧸ v.asIdeal) k (Ideal.Quotient.mk v.asIdeal a) := by
    change Ideal.Quotient.mk Q (reading q H onto i _) = _
    rw [reading_base]
    rfl
  have step (i : D ⧸ H) (a : 𝓞 (fieldAt q H)) :
      φ (q g • i) a = (φ i a) ^ Nat.card (𝓞 F ⧸ v.asIdeal) := by
    obtain ⟨y,hy,mem⟩ := h (r i a)
    have e : r (q g • i) a = y := Subtype.ext
      ((reading_action q onto op H g i a).trans hy.symm)
    change Ideal.Quotient.mk Q (r (q g • i) a) = (Ideal.Quotient.mk Q (r i a)) ^ _
    rw [e,← map_pow,Ideal.Quotient.eq]
    exact mem
  refine Eq.trans ?_ (IdealSeries.fixed_count v φ base sep (dimension q onto op H) (fun i => q g ^ n • i) n hn ?_)
  · unfold CyclicDetector.fixed
    apply congrArg Finset.card
    ext i; simp
  intro i a
  clear hn
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ' (q g),mul_smul,step,ih,← pow_mul,pow_succ]

include onto op in
theorem power_hit (x : D) (bad : Finset (PrimeOf F)) :
    ∃ v : PrimeOf F, v ∉ bad ∧ ∀ g : Gal(Closure/F), FrobeniusAt v g →
      ∃ n : ℕ, IsConj (q g ^ n) x := by
  let : ∀ H : Subgroup D, NumberField (fieldAt q H) := fun H => number q op H
  have all := eventually_all.mpr (fun H => cycle_law q onto op H)
  rw [eventually_cofinite] at all
  obtain ⟨v,hv,d,hd,ne⟩ := CyclicDetector.detects_prime (F := F) (fun H => ↥(fieldAt q H)) x
    (bad ∪ all.toFinset)
  rw [Finset.mem_union,not_or] at hv
  have ok := not_not.mp (show ¬ ¬ _ from fun h => hv.2 (all.mem_toFinset.mpr h))
  refine ⟨v,hv.1,fun g hg => ?_⟩
  by_contra! miss
  exact ne (CyclicDetector.degree_cancel x (q g) miss
    (fun H => IdealSeries.number (fieldAt q H) v) (fun H => ok H g hg) d hd)

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.DetectorFields
