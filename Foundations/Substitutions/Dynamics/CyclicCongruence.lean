import Foundations.Substitutions.Dynamics.CongruenceRank

/-! # Multiplicity `p` for a free `ℤ/p`-action (the cyclic step of the `p`-group congruence)

Model a free `ℤ/p`-set as `β × ZMod p`, with `τ` the shift in the second coordinate, over a field `k` of
characteristic `p`. The orbit sum `Φ : (β × ZMod p → k) → (β → k)` has kernel `range (τ − 1)`, and
`(τ − 1)^{p−1} = Σ τⁱ` (from `(X − 1)^p = X^p − 1` in `k[X]`). So `V_j = range (τ − 1)^j` (`j ≤ p`) is a chain with
`V_p = 0` whose graded pieces map onto `β → k` by `φ_j((τ − 1)^j y) = Φ y`, with kernel exactly `V_{j+1}`.

* `cyclic_mul_finrank_le`: for `A` commuting with `τ` and `B` with `Φ A = B Φ`, `p · rank Bᴺ ≤ rank Aᴺ`.

This is the cyclic case of `char(A) ≡ char(B)^{|P|} (mod p)` for a free `p`-group action (the regular deck group
version of Barge's Lemma 20, `CLAUDE_FOLLOWUP` Update 103).
-/

namespace Foundations.Substitutions.Dynamics.CyclicCongruence

open Module LinearMap Polynomial Foundations.Substitutions.Dynamics.CongruenceRank

variable {k β : Type*} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p] [Fintype β] [DecidableEq β]

/-- The shift `(τ f)(b, i) = f(b, i + 1)`. -/
noncomputable def tau : End k (β × ZMod p → k) :=
  LinearMap.funLeft k k (fun x : β × ZMod p => (x.1, x.2 + 1))

/-- The orbit sum. -/
noncomputable def orbitSum : (β × ZMod p → k) →ₗ[k] (β → k) where
  toFun f b := ∑ i : ZMod p, f (b, i)
  map_add' f g := by funext b; simp [Finset.sum_add_distrib]
  map_smul' c f := by funext b; simp [Finset.mul_sum]

theorem tau_pow_apply (n : ℕ) (f : β × ZMod p → k) (x : β × ZMod p) :
    ((tau (k := k) (β := β) (p := p)) ^ n) f x = f (x.1, x.2 + n) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp only [tau, LinearMap.funLeft_apply]
    congr 2
    push_cast
    ring

theorem tau_pow_p : (tau (k := k) (β := β) (p := p)) ^ p = 1 := by
  refine LinearMap.ext fun f => funext fun x => ?_
  rw [tau_pow_apply]
  simp

/-- `(τ − 1)^p = 0` in characteristic `p`. -/
theorem tau_sub_one_pow_p : ((tau (k := k) (β := β) (p := p)) - 1) ^ p = 0 := by
  have h : ((X - 1 : k[X]) ^ p) = X ^ p - 1 := by
    rw [sub_pow_char]
    simp
  have := congrArg (Polynomial.aeval (tau (k := k) (β := β) (p := p))) h
  simp only [map_pow, map_sub, aeval_X, map_one] at this
  rw [this, tau_pow_p, sub_self]

/-- `(τ − 1)^{p−1} = Σ τⁱ` in characteristic `p`. -/
theorem tau_sub_one_pow_pred :
    ((tau (k := k) (β := β) (p := p)) - 1) ^ (p - 1) = ∑ i ∈ Finset.range p, (tau (k := k) (β := β) (p := p)) ^ i := by
  have hX : ((X - 1 : k[X]) ^ (p - 1)) = ∑ i ∈ Finset.range p, (X : k[X]) ^ i := by
    have h1 : ((X - 1 : k[X]) ^ (p - 1)) * (X - 1) = (∑ i ∈ Finset.range p, (X : k[X]) ^ i) * (X - 1) := by
      rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le, sub_pow_char]
      simp
    exact mul_right_cancel₀ (X_sub_C_ne_zero (1 : k)) (by simpa using h1)
  have := congrArg (Polynomial.aeval (tau (k := k) (β := β) (p := p))) hX
  simpa [map_sum] using this

/-- `Φ ∘ (τ − 1) = 0`. -/
theorem orbitSum_tau_sub_one (f : β × ZMod p → k) :
    orbitSum (k := k) (β := β) (p := p) (((tau (k := k) (β := β) (p := p)) - 1) f) = 0 := by
  funext b
  simp only [orbitSum, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, Module.End.one_apply, tau,
    Pi.sub_apply, LinearMap.funLeft_apply, Pi.zero_apply, Function.comp_apply, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun i => f (b, i))

/-- `(τ − 1)^{p−1} f` is the orbit sum, constant along each orbit. -/
theorem tau_sub_one_pow_pred_apply (f : β × ZMod p → k) (x : β × ZMod p) :
    ((((tau (k := k) (β := β) (p := p)) - 1) ^ (p - 1)) f) x = orbitSum (k := k) (β := β) (p := p) f x.1 := by
  rw [tau_sub_one_pow_pred, LinearMap.sum_apply, Finset.sum_apply]
  simp only [tau_pow_apply, orbitSum, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_range (fun i : ℕ => f (x.1, x.2 + (i : ZMod p)))]
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hbij : Function.Bijective (fun i : Fin p => x.2 + ((i : ℕ) : ZMod p)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp [hcard]⟩
    intro i j hij
    have h := add_left_cancel hij
    have := (ZMod.natCast_eq_natCast_iff' i j p).1 h
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at this)
  exact Fintype.sum_bijective (fun i : Fin p => x.2 + ((i : ℕ) : ZMod p)) hbij
    (fun i : Fin p => f (x.1, x.2 + ((i : ℕ) : ZMod p))) (fun j => f (x.1, j)) (fun _ => rfl)

theorem orbitSum_surjective : Function.Surjective (orbitSum (k := k) (β := β) (p := p)) := by
  intro w
  refine ⟨fun x => if x.2 = 0 then w x.1 else 0, ?_⟩
  funext b
  simp [orbitSum]

/-- Functions killed by `τ − 1` are constant along orbits. -/
theorem eq_of_tau_sub_one_eq_zero {f : β × ZMod p → k}
    (hf : ((tau (k := k) (β := β) (p := p)) - 1) f = 0) (b : β) (i : ZMod p) : f (b, i) = f (b, 0) := by
  have hstep : ∀ j : ZMod p, f (b, j + 1) = f (b, j) := by
    intro j
    have := congrFun hf (b, j)
    simpa [tau, sub_eq_zero] using this
  have hnat : ∀ n : ℕ, f (b, (n : ZMod p)) = f (b, 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hstep, ih]
  rw [← ZMod.natCast_zmod_val i]
  exact hnat _

theorem finrank_ker_tau_sub_one_le :
    finrank k (ker ((tau (k := k) (β := β) (p := p)) - 1)) ≤ Fintype.card β := by
  let r : ker ((tau (k := k) (β := β) (p := p)) - 1) →ₗ[k] (β → k) :=
    { toFun := fun f b => (f : β × ZMod p → k) (b, 0)
      map_add' := fun f g => by funext b; rfl
      map_smul' := fun c f => by funext b; rfl }
  have hr : Function.Injective r := by
    intro f g h
    apply Subtype.ext
    funext x
    have hf := eq_of_tau_sub_one_eq_zero (LinearMap.mem_ker.1 f.2) x.1 x.2
    have hg := eq_of_tau_sub_one_eq_zero (LinearMap.mem_ker.1 g.2) x.1 x.2
    have := congrFun h x.1
    simp only [r, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [hf, hg, this]
  have := LinearMap.finrank_le_finrank_of_injective hr
  simpa using this

/-- `ker Φ = range (τ − 1)`. -/
theorem ker_orbitSum_le_range :
    ker (orbitSum (k := k) (β := β) (p := p)) ≤ range ((tau (k := k) (β := β) (p := p)) - 1) := by
  have hle : range ((tau (k := k) (β := β) (p := p)) - 1) ≤ ker (orbitSum (k := k) (β := β) (p := p)) := by
    rintro _ ⟨f, rfl⟩
    exact LinearMap.mem_ker.2 (orbitSum_tau_sub_one f)
  have h1 := ((tau (k := k) (β := β) (p := p)) - 1).finrank_range_add_finrank_ker
  have h2 := (orbitSum (k := k) (β := β) (p := p)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 orbitSum_surjective, finrank_top] at h2
  have h3 := finrank_ker_tau_sub_one_le (k := k) (β := β) (p := p)
  have hdimV : finrank k (β × ZMod p → k) = Fintype.card β * p := by
    simp [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, ZMod.card]
  have hdimW : finrank k (β → k) = Fintype.card β := by simp
  have hge : finrank k (ker (orbitSum (k := k) (β := β) (p := p))) ≤
      finrank k (range ((tau (k := k) (β := β) (p := p)) - 1)) := by omega
  exact (Submodule.eq_of_le_of_finrank_le hle hge).ge

/-- `(τ − 1)` commutes with anything commuting with `τ`. -/
theorem commute_pow_tau_sub_one {A : End k (β × ZMod p → k)}
    (hcomm : A * tau = tau * A) (j : ℕ) :
    A * ((tau (k := k) (β := β) (p := p)) - 1) ^ j = ((tau (k := k) (β := β) (p := p)) - 1) ^ j * A := by
  have h : Commute A ((tau (k := k) (β := β) (p := p)) - 1) := by
    unfold Commute SemiconjBy
    rw [mul_sub, sub_mul, hcomm, mul_one, one_mul]
  exact (h.pow_right j).eq

/-- **Multiplicity `p` for a free `ℤ/p`-action.** -/
theorem cyclic_mul_finrank_le (A : End k (β × ZMod p → k)) (B : End k (β → k))
    (hcomm : A * tau = tau * A) (hint : orbitSum ∘ₗ A = B ∘ₗ orbitSum) (N : ℕ) :
    p * finrank k (range (B ^ N)) ≤ finrank k (range (A ^ N)) := by
  classical
  set T := (tau (k := k) (β := β) (p := p)) - 1 with hT
  let Vc : ℕ → Submodule k (β × ZMod p → k) := fun j => range (T ^ j)
  have hle : ∀ j < p, ker (T ^ j) ≤ ker (orbitSum (k := k) (β := β) (p := p)) := by
    intro j hj v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hpred : (T ^ (p - 1)) v = 0 := by
      have e : p - 1 = (p - 1 - j) + j := by omega
      rw [e, pow_add, Module.End.mul_apply, hv, map_zero]
    funext b
    have := tau_sub_one_pow_pred_apply (k := k) (β := β) (p := p) v (b, 0)
    rw [← hT, hpred] at this
    simpa using this.symm
  let φ : ∀ j, Vc j →ₗ[k] (β → k) := fun j =>
    if h : j < p then ((ker (T ^ j)).liftQ (orbitSum (k := k) (β := β) (p := p)) (hle j h)).comp
      (T ^ j).quotKerEquivRange.symm.toLinearMap else 0
  have hφ : ∀ j (h : j < p) (y : β × ZMod p → k),
      φ j ⟨(T ^ j) y, LinearMap.mem_range_self _ _⟩ = orbitSum (k := k) (β := β) (p := p) y := by
    intro j h y
    simp only [φ, dif_pos h, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    simp
  have hAcomm := commute_pow_tau_sub_one (k := k) (β := β) (p := p) hcomm
  refine mul_finrank_range_pow_le_of_chain A B p Vc (fun j => ?_) (fun j v hv => ?_) φ
    (fun j hj => ?_) (fun j hj v => ?_) (fun j hj v => ?_) N
  · -- monotone
    rintro _ ⟨y, rfl⟩
    exact ⟨T y, by rw [pow_succ, Module.End.mul_apply]⟩
  · -- invariant
    obtain ⟨y, rfl⟩ := hv
    refine ⟨A y, ?_⟩
    rw [← Module.End.mul_apply, ← hAcomm j, Module.End.mul_apply]
  · -- surjective
    intro w
    obtain ⟨y, rfl⟩ := orbitSum_surjective (k := k) (β := β) (p := p) w
    exact ⟨⟨(T ^ j) y, LinearMap.mem_range_self _ _⟩, hφ j hj y⟩
  · -- kernel
    obtain ⟨x, y, hy⟩ := v
    subst hy
    rw [hφ j hj y]
    constructor
    · intro h0
      obtain ⟨z, rfl⟩ := ker_orbitSum_le_range (k := k) (β := β) (p := p) (LinearMap.mem_ker.2 h0)
      exact ⟨z, by rw [pow_succ, Module.End.mul_apply]⟩
    · rintro ⟨z, hz⟩
      -- (T^j) y = (T^j) (T z): the difference is in ker T^j ⊆ ker Φ
      have hdiff : (T ^ j) (y - T z) = 0 := by
        rw [map_sub, ← Module.End.mul_apply, ← pow_succ, hz, sub_self]
      have := hle j hj (LinearMap.mem_ker.2 hdiff)
      rw [LinearMap.mem_ker, map_sub, orbitSum_tau_sub_one, sub_zero] at this
      exact this
  · -- intertwining
    obtain ⟨x, y, hy⟩ := v
    subst hy
    have key : ∀ h1, φ j ⟨A ((T ^ j) y), h1⟩ = φ j ⟨(T ^ j) (A y), LinearMap.mem_range_self _ _⟩ := by
      intro h1
      congr 1
      apply Subtype.ext
      show A ((T ^ j) y) = (T ^ j) (A y)
      rw [← Module.End.mul_apply, hAcomm j, Module.End.mul_apply]
    refine (key _).trans ?_
    rw [hφ j hj, hφ j hj]
    exact LinearMap.congr_fun hint y

section Integer

omit [CharP k p] in
/-- **Integer form.** An integer matrix on `β × ZMod p` that is circulant in the `ZMod p` coordinate, with orbit matrix
`B` (column sums over an orbit), has at least `p · deg f` nonzero eigenvalues for every monic `f ∣ χ_B` with
`p ∤ f(0)`. For a free `ℤ/p` deck action on the letters of a substitution (`A` = ordered letters, `B` = orbits) and
`f` the minimal polynomial of the Perron root: `p · deg λ` unit eigenvalues mod `p` — multiplicity `p`. -/
theorem cyclic_natDegree_le (A : Matrix (β × ZMod p) (β × ZMod p) ℤ) (B : Matrix β β ℤ)
    (hcirc : ∀ b i b' j, A (b, i + 1) (b', j + 1) = A (b, i) (b', j))
    (hsum : ∀ b b' j, ∑ i, A (b, i) (b', j) = B b b')
    (f : ℤ[X]) (hfm : f.Monic) (hf : f ∣ B.charpoly) (hf0 : ¬ (p : ℤ) ∣ f.coeff 0) :
    p * f.natDegree ≤ Fintype.card (β × ZMod p) - A.charpoly.natTrailingDegree := by
  classical
  set c := Int.castRingHom (ZMod p) with hc
  let A' : End (ZMod p) (β × ZMod p → ZMod p) := Matrix.toLin' (A.map c)
  let B' : End (ZMod p) (β → ZMod p) := Matrix.toLin' (B.map c)
  have hcomm : A' * tau = tau * A' := by
    refine LinearMap.ext fun g => funext fun x => ?_
    simp only [A', Module.End.mul_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      tau, LinearMap.funLeft_apply]
    let e : (β × ZMod p) ≃ (β × ZMod p) :=
      { toFun := fun y => (y.1, y.2 + 1), invFun := fun y => (y.1, y.2 - 1),
        left_inv := fun y => by simp, right_inv := fun y => by simp }
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [e, Equiv.coe_fn_mk]
    rw [hcirc x.1 x.2 y.1 y.2]
  have hint : orbitSum ∘ₗ A' = B' ∘ₗ orbitSum := by
    refine LinearMap.ext fun g => funext fun b => ?_
    simp only [A', B', LinearMap.comp_apply, orbitSum, LinearMap.coe_mk, AddHom.coe_mk, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← map_sum, hsum]
  have hdouble := cyclic_mul_finrank_le (k := ZMod p) A' B' hcomm hint
    (finrank (ZMod p) (β × ZMod p → ZMod p))
  rw [finrank_range_pow_finrank] at hdouble
  have hcA : A'.charpoly = A.charpoly.map c := by
    simp only [A', Matrix.charpoly_toLin', Matrix.charpoly_map]
  have hcB : B'.charpoly = B.charpoly.map c := by
    simp only [B', Matrix.charpoly_toLin', Matrix.charpoly_map]
  rw [hcA, Module.finrank_pi] at hdouble
  have hBge := finrank_range_pow_ge B' (Fintype.card (β × ZMod p))
  rw [hcB, Module.finrank_pi] at hBge
  obtain ⟨g, hg⟩ := hf
  have hgm : g.Monic := by
    have hBm := B.charpoly_monic
    rw [hg] at hBm
    exact hfm.of_mul_monic_left hBm
  have hdeg : f.natDegree + g.natDegree = Fintype.card β := by
    rw [← hfm.natDegree_mul hgm, ← hg, Matrix.charpoly_natDegree_eq_dim]
  have hfmap : f.map c ≠ 0 := (hfm.map c).ne_zero
  have hgmap : g.map c ≠ 0 := (hgm.map c).ne_zero
  have htf : (f.map c).natTrailingDegree = 0 := by
    apply Nat.le_zero.1
    apply natTrailingDegree_le_of_ne_zero
    rw [Polynomial.coeff_map, hc, eq_intCast]
    intro h0
    exact hf0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h0)
  have htB : (B.charpoly.map c).natTrailingDegree ≤ g.natDegree := by
    rw [hg, Polynomial.map_mul, natTrailingDegree_mul hfmap hgmap, htf, zero_add]
    exact (natTrailingDegree_le_natDegree _).trans natDegree_map_le
  have htA := natTrailingDegree_le_map c A.charpoly ((A.charpoly_monic.map c).ne_zero)
  have hcardA : A.charpoly.natTrailingDegree ≤ Fintype.card (β × ZMod p) := by
    have := natTrailingDegree_le_natDegree A.charpoly
    rwa [Matrix.charpoly_natDegree_eq_dim] at this
  have hBrank : f.natDegree ≤ finrank (ZMod p) (range (B' ^ Fintype.card (β × ZMod p))) := by omega
  have := Nat.mul_le_mul_left p hBrank
  omega

end Integer

end Foundations.Substitutions.Dynamics.CyclicCongruence
