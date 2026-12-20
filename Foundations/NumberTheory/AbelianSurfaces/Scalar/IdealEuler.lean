/- Ravel Project, various models
Sieve the ideal series one prime at a time. No prime ideal theorem or
distribution result is used to derive the Euler product. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IdealSeries
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.IdealSeries
open Filter Topology NumberField Ideal IsDedekindDomain
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
abbrev PrimeOf (K : Type) [Field K] := HeightOneSpectrum (𝓞 K)

def clean (S : Finset (PrimeOf K)) (I : Ideal (𝓞 K)) : Prop :=
  ∀ v ∈ S, ¬ v.asIdeal ∣ I

def rest (s : ℝ) (S : Finset (PrimeOf K)) (I : Ideal (𝓞 K)) : ℝ :=
  if clean S I then term K s I else 0

theorem clean_mul (S : Finset (PrimeOf K)) (v : PrimeOf K) (hv : v ∉ S)
    (I : Ideal (𝓞 K)) : clean S (v.asIdeal * I) ↔ clean S I := by
  constructor
  · intro h w hw d
    exact h w hw (dvd_mul_of_dvd_right d _)
  · intro h w hw d
    rcases (Ideal.prime_of_isPrime w.ne_bot w.isPrime).dvd_or_dvd d with l | r
    · have e : v = w := HeightOneSpectrum.ext
        (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.dvd_iff_le.mp l))
      exact hv (e.symm ▸ hw)
    · exact h w hw r

theorem term_mul (s : ℝ) (I J : Ideal (𝓞 K)) :
    term K s (I*J) = term K s I * term K s J := by
  simp only [term,map_mul,Nat.cast_mul,Real.mul_rpow (by positivity : (0:ℝ) ≤ absNorm I)
    (by positivity : (0:ℝ) ≤ absNorm J),mul_inv]

variable {s : ℝ} (hs : 1 < s)
include hs in
theorem sum_rest (S : Finset (PrimeOf K)) : Summable (rest s S) :=
  (summable K hs).indicator {I | clean S I}

include hs in
theorem sieve_step (S : Finset (PrimeOf K)) (v : PrimeOf K) (hv : v ∉ S) :
    ∑' I, rest s (insert v S) I = (1-term K s v.asIdeal) * ∑' I, rest s S I := by
  let f := fun I => rest s S I - rest s (insert v S) I
  let g := fun I => term K s v.asIdeal * rest s S I
  have eq : ∑' I, f I = ∑' I, g I := by
    apply tsum_eq_tsum_of_ne_zero_bij (fun I => v.asIdeal * I.val)
    · intro a b e
      exact Subtype.ext (mul_left_cancel₀ (show v.asIdeal ≠ 0 from v.ne_bot) e)
    · intro I h
      have dv : v.asIdeal ∣ I := by
        by_contra no
        apply h
        have same : clean (insert v S) I ↔ clean S I := by simp [clean,no]
        by_cases hi : clean S I
        · rw [show f I = rest s S I - rest s (insert v S) I from rfl,rest,rest,if_pos hi,if_pos (same.mpr hi),sub_self]
        · simp only [f,rest,if_neg hi,if_neg (mt same.mp hi),sub_self]
      obtain ⟨J,rfl⟩ := dv
      have e : f (v.asIdeal*J) = g J := by
        have bad : ¬clean (insert v S) (v.asIdeal*J) :=
          fun hi => hi _ (Finset.mem_insert_self _ _) (dvd_mul_right _ _)
        simp only [f,g,rest,if_neg bad,sub_zero,clean_mul S v hv,term_mul]
        split <;> simp
      exact ⟨⟨J,fun z => h (e.trans z)⟩,rfl⟩
    · intro I
      have bad : ¬clean (insert v S) (v.asIdeal*I.val) :=
        fun hi => hi _ (Finset.mem_insert_self _ _) (dvd_mul_right _ _)
      simp only [f,g,rest,if_neg bad,sub_zero,clean_mul S v hv,term_mul]
      split <;> simp
  unfold f g at eq
  rw [(sum_rest hs S).tsum_sub (sum_rest hs _),tsum_mul_left] at eq
  linarith

include hs in
theorem sieve (S : Finset (PrimeOf K)) :
    ∑' I, rest s S I = (∏ v ∈ S, (1-term K s v.asIdeal)) * ∑' I, term K s I := by
  induction S using Finset.induction_on with
  | empty => simp [rest,clean]
  | @insert v S hv ih => rw [sieve_step hs _ _ hv,ih,Finset.prod_insert hv,mul_assoc]

include hs in
theorem sieve_limit :
    Tendsto (fun S : Finset (PrimeOf K) => ∑' I, rest s S I) atTop (𝓝 1) := by
  let h (I : Ideal (𝓞 K)) := if I = ⊤ then (1:ℝ) else 0
  have eh : ∑' I, h I = 1 := by simp [h]
  rw [← eh]
  apply tendsto_tsum_of_dominated_convergence (summable K hs)
  · intro I
    apply tendsto_const_nhds.congr'
    by_cases t : I = ⊤
    · subst I
      have hit (S : Finset (PrimeOf K)) : clean S ⊤ := fun v _ d =>
        v.isPrime.ne_top (top_unique (Ideal.dvd_iff_le.mp d))
      exact Eventually.of_forall fun S => by simp [rest,hit,h,term]
    by_cases zero : I = ⊥
    · exact Eventually.of_forall fun S => by
        simp [h,rest,term,zero,Real.zero_rpow (by linarith : s ≠ 0)]
    obtain ⟨P,m,le⟩ := Ideal.ne_top_iff_exists_maximal.mp t
    let v : PrimeOf K := ⟨P,m.isPrime,fun e => zero (bot_unique (e ▸ le))⟩
    filter_upwards [eventually_ge_atTop ({v} : Finset (PrimeOf K))] with S hS
    have fail : ¬clean S I := fun z => z v (hS (Finset.mem_singleton_self _)) (Ideal.dvd_iff_le.mpr le)
    simp [h,t,rest,fail]
  · filter_upwards with S I
    have hn : 0 ≤ term K s I := by unfold term; positivity
    unfold rest
    split <;> simp [Real.norm_of_nonneg hn,hn]

include hs in
theorem euler_product :
    HasProd (fun v : PrimeOf K => (1 - Complex.ofReal (term K s v.asIdeal))⁻¹)
      (dedekindZeta K s) := by
  let z := ∑' I, term K s I
  have nz : z ≠ 0 := by
    intro hz
    have e : (fun S : Finset (PrimeOf K) => ∑' I, rest s S I) = fun _ => 0 := by
      funext S
      rw [sieve hs,show ∑' I, term K s I = 0 from hz,mul_zero]
    have h := sieve_limit (K := K) hs
    rw [e] at h
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)
  have t := (sieve_limit (K := K) hs).inv₀ one_ne_zero
  have ht := (Complex.continuous_ofReal.tendsto _).comp (t.mul_const z)
  rw [inv_one,one_mul] at ht
  rw [zeta K hs]
  apply ht.congr'
  filter_upwards with S
  simp only [Function.comp_apply,sieve hs]
  change (↑(((_ : ℝ)*z)⁻¹ * z) : ℂ) = _
  rw [mul_inv,mul_assoc,inv_mul_cancel₀ nz,mul_one,Complex.ofReal_inv,
    Complex.ofReal_prod]
  simp

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.IdealSeries
