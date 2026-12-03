import Foundations.Substitutions.Dynamics.OriginalHistoryMemory

/-! Equality at the mass-growth rate forces a phase transport equation
on every indexed edge. The equations are compared on literal return
walks, including parallel edges with the same target. -/

namespace Foundations.Substitutions.Dynamics.TwistedReturnHarmonic

open Complex Finset
open Foundations.Substitutions.Dynamics.OriginalHistoryMemory

variable {V E : Type*}

private theorem row_variance (es : Finset E) (p : E → ℝ) (a : E → ℂ) (z : ℂ)
    (hp : ∑ e ∈ es, p e = 1) (hz : ∑ e ∈ es, (p e : ℂ) * a e = z) :
    (∑ e ∈ es, p e * normSq (a e - z)) = (∑ e ∈ es, p e * normSq (a e)) - normSq z := by
  have expand (e : E) :
      p e * normSq (a e - z) =
        p e * normSq (a e) + normSq z * p e - 2 * (((p e : ℂ) * a e) * (starRingEnd ℂ) z).re := by
    rw [Complex.normSq_sub, mul_assoc (p e : ℂ)]
    simp only [Complex.re_ofReal_mul]
    ring
  simp_rw [expand]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp, mul_one,
    ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, hz]
  rw [Complex.mul_conj, Complex.ofReal_re]
  ring

/-- At a vertex of maximal amplitude, every positive-weight edge
transports the peripheral mode with exactly the same phase. -/
private theorem max_row_edges (es : Finset E) (p : E → ℝ) (a : E → ℂ) (z : ℂ)
    (hp : ∑ e ∈ es, p e = 1) (positive : ∀ e ∈ es, 0 < p e)
    (hz : ∑ e ∈ es, (p e : ℂ) * a e = z)
    (hmax : ∀ e ∈ es, normSq (a e) ≤ normSq z) :
    ∀ e ∈ es, a e = z := by
  have hnonneg (e : E) (he : e ∈ es) : 0 ≤ p e * normSq (a e - z) :=
    mul_nonneg (positive e he).le (normSq_nonneg _)
  have hup : (∑ e ∈ es, p e * normSq (a e)) ≤ normSq z := by
    calc
      _ ≤ ∑ e ∈ es, p e * normSq z :=
        Finset.sum_le_sum (fun e he => mul_le_mul_of_nonneg_left (hmax e he) (positive e he).le)
      _ = normSq z := by rw [← Finset.sum_mul, hp, one_mul]
  have hzero : (∑ e ∈ es, p e * normSq (a e - z)) = 0 :=
    le_antisymm (by rw [row_variance es p a z hp hz]; exact sub_nonpos.mpr hup)
      (Finset.sum_nonneg hnonneg)
  intro e he
  have h := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero e he
  exact sub_eq_zero.mp (normSq_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (positive e he).ne'))

/-- A nonzero peripheral mode of a strongly connected positive-weight
graph is nonzero everywhere and satisfies the literal edge equations. -/
theorem peripheral_transport [Fintype V] (out : V → Finset E) (target : E → V)
    (p : V → E → ℝ) (unitPhase : E → ℂ) (eta : ℂ) (f : V → ℂ)
    (nonzero : f ≠ 0)
    (row : ∀ v, ∑ e ∈ out v, p v e = 1)
    (positive : ∀ v e, e ∈ out v → 0 < p v e)
    (unit : ∀ e, normSq (unitPhase e) = 1) (heta : normSq eta = 1)
    (eigen : ∀ v, ∑ e ∈ out v, (p v e : ℂ) * (unitPhase e * f (target e)) = eta * f v)
    (connected : ∀ v w, Relation.ReflTransGen (fun s t => ∃ e ∈ out s, target e = t) v w) :
    (∀ v, f v ≠ 0) ∧ ∀ v e, e ∈ out v → unitPhase e * f (target e) = eta * f v := by
  obtain ⟨v₀, hv₀⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact nonzero (funext h)
  obtain ⟨v, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun s => normSq (f s))
    ⟨v₀, Finset.mem_univ _⟩
  have upper (s : V) : normSq (f s) ≤ normSq (f v) := hmax s (Finset.mem_univ _)
  have topRow (s : V) (hs : normSq (f s) = normSq (f v)) :
      ∀ e ∈ out s, unitPhase e * f (target e) = eta * f s := by
    apply max_row_edges (out s) (p s) (fun e => unitPhase e * f (target e)) (eta * f s)
      (row s) (positive s) (eigen s)
    intro e _
    simpa only [normSq_mul, unit, heta, one_mul, hs] using upper (target e)
  have allMax (s : V) : normSq (f s) = normSq (f v) := by
    have h := connected v s
    induction h with
    | refl => rfl
    | @tail u w _ hstep ih =>
        obtain ⟨e, he, rfl⟩ := hstep
        have hnorm := congrArg normSq (topRow u ih e he)
        simpa only [normSq_mul, unit, heta, one_mul, ih] using hnorm
  have hpos : 0 < normSq (f v) := (normSq_pos.mpr hv₀).trans_le (upper v₀)
  exact ⟨fun s => normSq_pos.mp (by rwa [allMax s]), fun s => topRow s (allMax s)⟩

/-- Literal return products of the same length agree whenever they
transport a single nonzero peripheral mode. -/
theorem peripheral_return_products_eq (source target : E → V)
    (unitPhase : E → ℂ) (eta : ℂ) (f : V → ℂ)
    (edge : ∀ e, unitPhase e * f (target e) = eta * f (source e))
    {v : V} (hv : f v ≠ 0) {u w : List E}
    (hu : Walk source target v u v) (hw : Walk source target v w v)
    (hlen : u.length = w.length) :
    (u.map unitPhase).prod = (w.map unitPhase).prod := by
  have applyWalk {s t : V} {es : List E} (h : Walk source target s es t) :
      (es.map unitPhase).prod * f t = eta ^ es.length * f s := by
    induction h with
    | nil => simp
    | cons e h ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        rw [mul_assoc, ih]
        calc
          _ = eta ^ _ * (unitPhase e * f (target e)) := by ring
          _ = _ := by rw [edge e, pow_succ]; ring
  apply mul_right_cancel₀ hv
  rw [applyWalk hu, applyWalk hw, hlen]

/-- Unequal products on equal-depth returns exclude every conjugate of
the Perron root from the twisted count transfer. The child counts stay
fixed under Galois conjugation. -/
theorem no_perron_conjugate_for_separating_twist {K : Type*}
    [Field K] [Algebra ℚ K] [Normal ℚ K] [Fintype V]
    (source target : E → V) (out : V → Finset E)
    (edgeIn : ∀ e, e ∈ out (source e))
    (phase : E → K) (arch : K →+* ℂ) (b lam : K) (beta : ℝ)
    (dominant : arch b = (beta : ℂ)) (expand : 0 < beta)
    (alg : IsAlgebraic ℚ b) (hroot : Polynomial.aeval lam (minpoly ℚ b) = 0)
    (unit : ∀ (g : K ≃ₐ[ℚ] K) e, normSq (arch (g (phase e))) = 1)
    (mass : V → ℝ) (positive : ∀ v, 0 < mass v)
    (conserve : ∀ v, ∑ e ∈ out v, mass (target e) = beta * mass v)
    (connected : ∀ v w, Relation.ReflTransGen (fun s t => ∃ e ∈ out s, target e = t) v w)
    {v : V} {u w : List E} (hu : Walk source target v u v)
    (hw : Walk source target v w v) (hlen : u.length = w.length)
    (separate : (u.map phase).prod ≠ (w.map phase).prod) :
    ¬ ∃ f : V → K, f ≠ 0 ∧ ∀ v, ∑ e ∈ out v, phase e * f (target e) = lam * f v := by
  rintro ⟨f, hf, heigen⟩
  obtain ⟨g, hg⟩ := minpoly.exists_algEquiv_of_root alg hroot
  let embed := arch.comp g.toRingHom
  have hLam : embed lam = (beta : ℂ) := by
    change arch (g lam) = _
    rw [hg, dominant]
  let z (v : V) : ℂ := embed (f v) / (mass v : ℂ)
  let wt (v : V) (e : E) := mass (target e) / (beta * mass v)
  let theta (e : E) := embed (phase e)
  have hz : z ≠ 0 := by
    intro he
    apply hf
    funext v
    apply embed.injective
    have hh := congrFun he v
    change embed (f v) / (mass v : ℂ) = 0 at hh
    rw [div_eq_zero_iff] at hh
    have hm : (mass v : ℂ) ≠ 0 := by exact_mod_cast (positive v).ne'
    simpa only [Pi.zero_apply, map_zero] using hh.resolve_right hm
  have hrow (v : V) : ∑ e ∈ out v, wt v e = 1 := by
    simp only [wt, ← Finset.sum_div, conserve]
    exact div_self (mul_ne_zero expand.ne' (positive v).ne')
  have hwt (v : V) (e : E) (_ : e ∈ out v) : 0 < wt v e :=
    div_pos (positive _) (mul_pos expand (positive _))
  have huθ (e : E) : normSq (theta e) = 1 := unit g e
  have he (v : V) :
      ∑ e ∈ out v, (wt v e : ℂ) * (theta e * z (target e)) = (1 : ℂ) * z v := by
    have hm (t : V) : (mass t : ℂ) ≠ 0 := by exact_mod_cast (positive t).ne'
    have hb : (beta : ℂ) ≠ 0 := by exact_mod_cast expand.ne'
    have hf' := congrArg embed (heigen v)
    simp only [map_sum, map_mul, hLam] at hf'
    simp only [wt, z, theta, Complex.ofReal_div, Complex.ofReal_mul, one_mul]
    have hterm (e : E) :
        (mass (target e) : ℂ) / ((beta : ℂ) * (mass v : ℂ)) *
          (embed (phase e) * (embed (f (target e)) / (mass (target e) : ℂ))) =
        (embed (phase e) * embed (f (target e))) / ((beta : ℂ) * (mass v : ℂ)) := by
      field_simp [hm, hb]
    simp_rw [hterm]
    rw [← Finset.sum_div, hf']
    field_simp [hm, hb]
  obtain ⟨notZero, transport⟩ :=
    peripheral_transport out target wt theta 1 z hz hrow hwt huθ (by simp) he connected
  have eq := peripheral_return_products_eq source target theta 1 z
    (fun e => transport (source e) e (edgeIn e)) (notZero v) hu hw hlen
  apply separate
  apply embed.injective
  simpa only [map_list_prod, List.map_map, Function.comp_def, theta] using eq

end Foundations.Substitutions.Dynamics.TwistedReturnHarmonic
