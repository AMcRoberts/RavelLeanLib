/- Ravel Project, various models
Identify the fixed points of a residue power with the full
inertia-degree count, including multiplicities. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ResidueFibres
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.IdealSeries
open NumberField Ideal IsDedekindDomain Finset
open scoped Classical
noncomputable section
attribute [local instance] Ideal.Quotient.field
variable {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]
    (v : PrimeOf F) {I k : Type} [Fintype I] [Field k] [Algebra (𝓞 F ⧸ v.asIdeal) k]
    (φ : I → 𝓞 L →+* k)
    (ext : ∀ i a, φ i (algebraMap (𝓞 F) (𝓞 L) a) =
      algebraMap (𝓞 F ⧸ v.asIdeal) k (Ideal.Quotient.mk v.asIdeal a))
    (inj : Function.Injective φ) (size : Fintype.card I = Module.finrank F L)

include ext inj size in
theorem fibre_full (w : PrimeOf L) (hw : w ∈ above L v) :
    (univ.filter fun i => primeOf v φ ext i = w).card = degree L F w := by
  have h := Finset.sum_fiberwise_of_maps_to (s := univ) (t := above L v)
    (g := primeOf v φ ext) (fun i _ => in_fibre v φ ext i) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_univ,size] at h
  have le := fibre_le v φ ext inj
  exact (Finset.sum_eq_sum_iff_of_le le).mp
    (le_antisymm (Finset.sum_le_sum le) ((degree_sum v L).trans h.ge)) w hw

include ext inj in
theorem fixed_iff (r : I → I) (n : ℕ)
    (power : ∀ i a, φ (r i) a = (φ i a)^(Nat.card (𝓞 F ⧸ v.asIdeal)^n)) (i : I) :
    r i = i ↔ degree L F (primeOf v φ ext i) ∣ n := by
  let w := primeOf v φ ext i
  let f : 𝓞 L ⧸ w.asIdeal →+* k := Ideal.Quotient.lift _ (φ i) (fun _ h => h)
  rw [← fixed_power v w (in_fibre v φ ext i) n]
  constructor
  · intro h y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    apply f.injective
    rw [map_pow]
    exact (power i a).symm.trans (by rw [h]; rfl)
  · intro h
    apply inj
    apply RingHom.ext; intro a
    rw [power]
    have t := congrArg f (h (Ideal.Quotient.mk _ a))
    rw [map_pow] at t
    exact t

include ext inj size in
theorem fixed_count (r : I → I) (n : ℕ) (hn : 0 < n)
    (power : ∀ i a, φ (r i) a = (φ i a)^(Nat.card (𝓞 F ⧸ v.asIdeal)^n)) :
    (univ.filter fun i => r i = i).card = ∑ d ∈ n.divisors, d * number L v d := by
  let w := primeOf v φ ext
  have count (d : ℕ) :
      (∑ i : I, if degree L F (w i) = d then (1:ℕ) else 0) = d * number L v d := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := above L v)
      (g := w) (fun i _ => in_fibre v φ ext i)]
    have eq (P : PrimeOf L) (hP : P ∈ above L v) :
        (∑ i ∈ univ.filter (fun i => w i = P),
          if degree L F (w i) = d then (1:ℕ) else 0) =
          if degree L F P = d then d else 0 := by
      trans ∑ _i ∈ univ.filter (fun i => w i = P), if degree L F P = d then (1:ℕ) else 0
      · exact Finset.sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
      · rw [Finset.sum_const,smul_eq_mul,fibre_full v φ ext inj size P hP]
        split <;> simp_all only [mul_one,mul_zero]
    rw [Finset.sum_congr rfl eq,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
    rfl
  have hit (i : I) : (if r i = i then 1 else 0 : ℕ) =
      ∑ d ∈ n.divisors, if degree L F (w i) = d then 1 else 0 := by
    rw [Finset.sum_ite_eq]
    simp only [Nat.mem_divisors,fixed_iff v φ ext inj r n power,w]
    by_cases hd : degree L F (primeOf v φ ext i) ∣ n <;> simp [hd,hn.ne']
  have h := Finset.sum_congr (s₁ := univ) rfl (fun i _ => hit i)
  rw [Finset.sum_comm] at h
  simp_rw [count] at h
  simpa only [Finset.sum_boole,Nat.cast_id] using h
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.IdealSeries
