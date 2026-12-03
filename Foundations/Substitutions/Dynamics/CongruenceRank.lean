import Mathlib

/-! # Lift ≡ form mod p: eventual-rank doubling (Barge's Lemma 20 for every coincidence rank)

Barge (Bull. SMF 143, 2015; arXiv 1301.7094, Lemma 20) proves: a substitution with a fixed-point-free letter
involution commuting with it, whose stretching factor `λ` has degree `d` and odd norm, has eventual rank `≥ 2d`;
the abelianization is `[[X, Y], [Y, X]]` and `X − Y ≡ X + Y (mod 2)`. This file proves the same doubling for every
index `m` and every prime `p ∣ m`, with no group theory: only two integer intertwiners.

Setting (the model's step 18, "congruences between lifts and forms"): `A` is the lift (e.g. the substitution on
ordered `m`-tuples of sheets modulo the stabiliser of the first sheet), `B` the form (the substitution on unordered
`m`-tuples), `ι` the pull-back and `Φ` the push-forward, so `A ι = ι B`, `Φ A = B Φ` and `Φ ι = m`.

* `two_mul_finrank_range_pow_le`: over a field, `ι` injective, `Φ` surjective, `Φ ι = 0` give
  `2 · rank Bᴺ ≤ rank Aᴺ` (`im Aᴺ` contains `ι(im Bᴺ) ⊆ ker Φ` and maps onto `im Bᴺ`).
* `finrank_range_pow_ge`, `finrank_range_pow_finrank`: `rank Aᴺ ≥ dim − natTrailingDegree χ_A`, with equality at
  `N = dim` (the generalised `0`-eigenspace has dimension `natTrailingDegree χ_A`).
* `two_mul_natDegree_le`: integer matrices with `Φ ι = m • 1`, a prime `p ∣ m`, `ι` injective and `Φ` surjective
  mod `p`, and a monic `f ∣ χ_B` with `p ∤ f(0)`: `A` has at least `2 · deg f` nonzero eigenvalues (counted with
  multiplicity), i.e. `2 · deg f ≤ card − natTrailingDegree χ_A`.

With `f` the minimal polynomial of the Perron root of the form and `m` the coincidence rank, `p ∤ f(0) = ±N(λ)` is
automatic for unimodular `λ`.
-/

namespace Foundations.Substitutions.Dynamics.CongruenceRank

open Module LinearMap Polynomial

section Field

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [FiniteDimensional k V] [FiniteDimensional k W]

/-- **Rank doubling.** -/
theorem two_mul_finrank_range_pow_le (A : End k V) (B : End k W) (ι : W →ₗ[k] V) (Φ : V →ₗ[k] W)
    (hι : Function.Injective ι) (hΦ : Function.Surjective Φ) (hΦι : Φ ∘ₗ ι = 0)
    (hA : A ∘ₗ ι = ι ∘ₗ B) (hB : Φ ∘ₗ A = B ∘ₗ Φ) (N : ℕ) :
    2 * finrank k (range (B ^ N)) ≤ finrank k (range (A ^ N)) := by
  have hA' : ∀ x, A (ι x) = ι (B x) := fun x => LinearMap.congr_fun hA x
  have hB' : ∀ v, Φ (A v) = B (Φ v) := fun v => LinearMap.congr_fun hB v
  have hΦι' : ∀ x, Φ (ι x) = 0 := fun x => by simpa using LinearMap.congr_fun hΦι x
  have hAN : ∀ n x, (A ^ n) (ι x) = ι ((B ^ n) x) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, hA', ih]
  have hBN : ∀ n v, Φ ((A ^ n) v) = (B ^ n) (Φ v) := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ n ih => intro v; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hB']
  set R := range (A ^ N) with hR
  let ΦR : R →ₗ[k] W := Φ.domRestrict R
  have hrn := ΦR.finrank_range_add_finrank_ker
  -- the image of `ΦR` contains `im Bᴺ`
  have himg : range (B ^ N) ≤ range ΦR := by
    rintro w ⟨y, rfl⟩
    obtain ⟨v, rfl⟩ := hΦ y
    exact ⟨⟨(A ^ N) v, LinearMap.mem_range_self _ _⟩, by simp [ΦR, hBN]⟩
  -- `ι` embeds `im Bᴺ` into `ker ΦR`
  have hmemR : ∀ w : range (B ^ N), ι w ∈ R := by
    rintro ⟨w, y, rfl⟩
    exact ⟨ι y, hAN N y⟩
  let ψ0 : range (B ^ N) →ₗ[k] R := LinearMap.codRestrict R (ι.domRestrict _) hmemR
  have hmemK : ∀ w : range (B ^ N), ψ0 w ∈ ker ΦR := by
    intro w
    rw [LinearMap.mem_ker]
    exact hΦι' (w : W)
  let ψ : range (B ^ N) →ₗ[k] ker ΦR := LinearMap.codRestrict _ ψ0 hmemK
  have hψ : Function.Injective ψ := by
    intro a b h
    apply Subtype.ext
    apply hι
    have h' := congrArg (fun z : ker ΦR => ((z : R) : V)) h
    exact h'
  have h1 := Submodule.finrank_mono himg
  have h2 := LinearMap.finrank_le_finrank_of_injective hψ
  omega

/-- **Rank multiplication along a filtration.** If `V₀ ⊇ V₁ ⊇ … ⊇ V_n` are `A`-invariant and each `V_j` (`j < n`)
maps onto `W` with kernel exactly `V_{j+1}`, intertwining `A` and `B`, then `n · rank Bᴺ ≤ rank Aᴺ`. For a free action
of a `p`-group (augmentation filtration) this gives multiplicity `|P|`; `n = 2` is the shape of
`two_mul_finrank_range_pow_le`. -/
theorem mul_finrank_range_pow_le_of_chain (A : End k V) (B : End k W) (n : ℕ) (Vc : ℕ → Submodule k V)
    (hmono : ∀ j, Vc (j + 1) ≤ Vc j) (hA : ∀ j, ∀ v ∈ Vc j, A v ∈ Vc j)
    (φ : ∀ j, Vc j →ₗ[k] W) (hsurj : ∀ j < n, Function.Surjective (φ j))
    (hker : ∀ j < n, ∀ v : Vc j, φ j v = 0 ↔ (v : V) ∈ Vc (j + 1))
    (hint : ∀ j < n, ∀ v : Vc j, φ j ⟨A v, hA j v v.2⟩ = B (φ j v)) (N : ℕ) :
    n * finrank k (range (B ^ N)) ≤ finrank k (range (A ^ N)) := by
  set R := range (A ^ N) with hR
  have hApowM : ∀ M j, ∀ v ∈ Vc j, (A ^ M) v ∈ Vc j := by
    intro M j v hv
    induction M with
    | zero => simpa using hv
    | succ M ih => rw [pow_succ', Module.End.mul_apply]; exact hA j _ ih
  have hintpowM : ∀ M, ∀ j < n, ∀ v : Vc j, φ j ⟨(A ^ M) v, hApowM M j v v.2⟩ = (B ^ M) (φ j v) := by
    intro M j hj v
    induction M with
    | zero => simp
    | succ M ih =>
      have e : (⟨(A ^ (M + 1)) v, hApowM (M + 1) j v v.2⟩ : Vc j) =
          ⟨A ((A ^ M) v), hA j _ (hApowM M j v v.2)⟩ := by
        apply Subtype.ext
        simp only [pow_succ', Module.End.mul_apply]
      rw [e, hint j hj ⟨(A ^ M) v, hApowM M j v v.2⟩, ih, pow_succ', Module.End.mul_apply]
  have hApow : ∀ j, ∀ v ∈ Vc j, (A ^ N) v ∈ Vc j := hApowM N
  have hintpow : ∀ j < n, ∀ v : Vc j, φ j ⟨(A ^ N) v, hApow j v v.2⟩ = (B ^ N) (φ j v) := hintpowM N
  have step : ∀ j < n, finrank k ↥(R ⊓ Vc (j + 1)) + finrank k (range (B ^ N)) ≤ finrank k ↥(R ⊓ Vc j) := by
    intro j hj
    let ψ : ↥(R ⊓ Vc j) →ₗ[k] W := (φ j).comp (Submodule.inclusion inf_le_right)
    have hrn := ψ.finrank_range_add_finrank_ker
    have hrange : range (B ^ N) ≤ range ψ := by
      rintro w ⟨y, rfl⟩
      obtain ⟨v, rfl⟩ := hsurj j hj y
      refine ⟨⟨(A ^ N) v, ⟨LinearMap.mem_range_self _ _, hApow j v v.2⟩⟩, ?_⟩
      simp only [ψ, LinearMap.comp_apply]
      rw [← hintpow j hj v]
      rfl
    let ι : ↥(R ⊓ Vc (j + 1)) →ₗ[k] ↥(R ⊓ Vc j) := Submodule.inclusion (inf_le_inf_left _ (hmono j))
    have hιker : ∀ x, ι x ∈ ker ψ := by
      intro x
      rw [LinearMap.mem_ker]
      simp only [ψ, LinearMap.comp_apply]
      exact (hker j hj _).2 x.2.2
    let ι' : ↥(R ⊓ Vc (j + 1)) →ₗ[k] ker ψ := LinearMap.codRestrict _ ι hιker
    have hι'inj : Function.Injective ι' := by
      intro a b h
      have := congrArg (fun z : ker ψ => (((z : ↥(R ⊓ Vc j))) : V)) h
      exact Subtype.ext this
    have h1 := Submodule.finrank_mono hrange
    have h2 := LinearMap.finrank_le_finrank_of_injective hι'inj
    omega
  have tele : ∀ i ≤ n, i * finrank k (range (B ^ N)) ≤ finrank k ↥(R ⊓ Vc (n - i)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h := step (n - (i + 1)) (by omega)
      have e : n - (i + 1) + 1 = n - i := by omega
      rw [e] at h
      have := ih (by omega)
      nlinarith
  have hfin := tele n le_rfl
  have hle : finrank k ↥(R ⊓ Vc (n - n)) ≤ finrank k R := Submodule.finrank_mono inf_le_left
  omega

omit [FiniteDimensional k W] in
/-- The kernel of a power lies in the generalised `0`-eigenspace. -/
theorem finrank_range_pow_ge (A : End k V) (N : ℕ) :
    finrank k V - A.charpoly.natTrailingDegree ≤ finrank k (range (A ^ N)) := by
  have hrn := (A ^ N).finrank_range_add_finrank_ker
  have hle : ker (A ^ N) ≤ A.maxGenEigenspace 0 := by
    have := A.genEigenspace_le_maximal 0 N
    rw [Module.End.genEigenspace_nat] at this
    simpa using this
  have h := Submodule.finrank_mono hle
  rw [LinearMap.finrank_maxGenEigenspace_zero_eq] at h
  omega

omit [FiniteDimensional k W] in
/-- At `N = dim` the kernel of the power is the generalised `0`-eigenspace. -/
theorem finrank_range_pow_finrank (A : End k V) :
    finrank k (range (A ^ finrank k V)) = finrank k V - A.charpoly.natTrailingDegree := by
  have hrn := (A ^ finrank k V).finrank_range_add_finrank_ker
  have heq : A.maxGenEigenspace 0 = ker (A ^ finrank k V) := by
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.genEigenspace_nat,
      zero_smul, sub_zero]
  have h := congrArg (fun S : Submodule k V => finrank k S) heq
  rw [LinearMap.finrank_maxGenEigenspace_zero_eq] at h
  omega

end Field

section Integer

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Reduction can only raise the trailing degree. -/
theorem natTrailingDegree_le_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (q : R[X])
    (hq : q.map φ ≠ 0) : q.natTrailingDegree ≤ (q.map φ).natTrailingDegree := by
  apply natTrailingDegree_le_of_ne_zero
  intro h
  apply mt Polynomial.trailingCoeff_eq_zero.1 hq
  rw [Polynomial.trailingCoeff, Polynomial.coeff_map, h, map_zero]

/-- **Lift ≡ form mod `p` doubles the eventual rank.** -/
theorem two_mul_natDegree_le (p : ℕ) [hp : Fact p.Prime] (A : Matrix α α ℤ) (B : Matrix β β ℤ)
    (ι : Matrix α β ℤ) (Φ : Matrix β α ℤ) (hA : A * ι = ι * B) (hB : Φ * A = B * Φ) (m : ℤ)
    (hΦι : Φ * ι = m • (1 : Matrix β β ℤ)) (hpm : (p : ℤ) ∣ m)
    (hιinj : Function.Injective (ι.map (Int.castRingHom (ZMod p))).mulVec)
    (hΦsurj : Function.Surjective (Φ.map (Int.castRingHom (ZMod p))).mulVec)
    (f : ℤ[X]) (hfm : f.Monic) (hf : f ∣ B.charpoly) (hf0 : ¬ (p : ℤ) ∣ f.coeff 0) :
    2 * f.natDegree ≤ Fintype.card α - A.charpoly.natTrailingDegree := by
  set c := Int.castRingHom (ZMod p) with hc
  let A' := Matrix.toLin' (A.map c)
  let B' := Matrix.toLin' (B.map c)
  let ι' := Matrix.toLin' (ι.map c)
  let Φ' := Matrix.toLin' (Φ.map c)
  have hA' : A' ∘ₗ ι' = ι' ∘ₗ B' := by
    simp only [A', B', ι', ← Matrix.toLin'_mul, ← Matrix.map_mul, hA]
  have hB' : Φ' ∘ₗ A' = B' ∘ₗ Φ' := by
    simp only [A', B', Φ', ← Matrix.toLin'_mul, ← Matrix.map_mul, hB]
  have hm0 : (c m) = 0 := by
    rw [hc, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hpm
  have hΦι' : Φ' ∘ₗ ι' = 0 := by
    simp only [Φ', ι', ← Matrix.toLin'_mul, ← Matrix.map_mul, hΦι]
    have : (m • (1 : Matrix β β ℤ)).map c = 0 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.zero_apply]
      split_ifs <;> simp [hm0]
    rw [this, map_zero]
  have hdouble := two_mul_finrank_range_pow_le A' B' ι' Φ' hιinj hΦsurj hΦι' hA' hB'
    (finrank (ZMod p) (α → ZMod p))
  rw [finrank_range_pow_finrank] at hdouble
  have hcA : A'.charpoly = A.charpoly.map c := by
    simp only [A', Matrix.charpoly_toLin', Matrix.charpoly_map]
  have hcB : B'.charpoly = B.charpoly.map c := by
    simp only [B', Matrix.charpoly_toLin', Matrix.charpoly_map]
  rw [hcA, Module.finrank_pi] at hdouble
  have hBge := finrank_range_pow_ge B' (Fintype.card α)
  rw [hcB, Module.finrank_pi] at hBge
  -- trailing degree of the reduced form polynomial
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
    exact (natTrailingDegree_le_natDegree _).trans (natDegree_map_le)
  have htA := natTrailingDegree_le_map c A.charpoly ((A.charpoly_monic.map c).ne_zero)
  have hcardA : A.charpoly.natTrailingDegree ≤ Fintype.card α := by
    have := natTrailingDegree_le_natDegree A.charpoly
    rwa [Matrix.charpoly_natDegree_eq_dim] at this
  omega

/-- **Fibred form.** `π : α → β` has all fibres of size `m` (pointed tuples over unordered tuples), and `A`, `B`
are lumpable both ways: summing a column of `A` over a fibre gives `B`, and summing a row of `A` over a fibre gives
`B`. For a prime `p ∣ m` and a monic `f ∣ χ_B` with `p ∤ f(0)`, `A` has at least `2 · deg f` nonzero
eigenvalues. -/
theorem two_mul_natDegree_le_of_fibres (π : α → β) (m : ℕ) (hm : 0 < m)
    (hfib : ∀ b, (Finset.univ.filter fun a => π a = b).card = m)
    (p : ℕ) [Fact p.Prime] (hpm : p ∣ m) (A : Matrix α α ℤ) (B : Matrix β β ℤ)
    (hcol : ∀ a b, ∑ a' ∈ Finset.univ.filter (fun a' => π a' = b), A a a' = B (π a) b)
    (hrow : ∀ b a, ∑ a'' ∈ Finset.univ.filter (fun a'' => π a'' = b), A a'' a = B b (π a))
    (f : ℤ[X]) (hfm : f.Monic) (hf : f ∣ B.charpoly) (hf0 : ¬ (p : ℤ) ∣ f.coeff 0) :
    2 * f.natDegree ≤ Fintype.card α - A.charpoly.natTrailingDegree := by
  classical
  have hsurj : ∀ b, ∃ a, π a = b := by
    intro b
    have hc := hfib b
    have hne : (Finset.univ.filter fun a => π a = b).Nonempty := by
      rw [← Finset.card_pos, hc]; exact hm
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, (Finset.mem_filter.1 ha).2⟩
  choose sec hsec using hsurj
  let ι : Matrix α β ℤ := Matrix.of fun a b => if π a = b then 1 else 0
  let Φ : Matrix β α ℤ := Matrix.of fun b a => if π a = b then 1 else 0
  have hA : A * ι = ι * B := by
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [ι, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, hcol a b]
    simp
  have hB : Φ * A = B * Φ := by
    ext b a
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Φ, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, hrow b a]
    simp
  have hΦι : Φ * ι = (m : ℤ) • (1 : Matrix β β ℤ) := by
    ext b b'
    rw [Matrix.mul_apply]
    simp only [Φ, ι, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hbb : b = b'
    · subst hbb
      have hsq : ∀ a, ((if π a = b then (1 : ℤ) else 0) * if π a = b then 1 else 0) =
          if π a = b then 1 else 0 := by
        intro a; split_ifs <;> simp
      rw [Finset.sum_congr rfl fun a _ => hsq a, Finset.sum_boole, if_pos rfl, mul_one, hfib b]
    · rw [if_neg hbb, mul_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with h1 h2 <;> simp_all
  have hpm' : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hpm
  have hιinj : Function.Injective (ι.map (Int.castRingHom (ZMod p))).mulVec := by
    intro w1 w2 h
    funext b
    have := congrFun h (sec b)
    simpa [Matrix.mulVec, dotProduct, ι, hsec, apply_ite] using this
  have hΦsurj : Function.Surjective (Φ.map (Int.castRingHom (ZMod p))).mulVec := by
    intro y
    refine ⟨fun a => if a = sec (π a) then y (π a) else 0, ?_⟩
    funext b
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Φ, Matrix.of_apply]
    rw [Finset.sum_eq_single (sec b)]
    · simp [hsec]
    · intro a _ hab
      by_cases h1 : π a = b
      · subst h1
        simp [hab]
      · simp [h1]
    · simp
  exact two_mul_natDegree_le p A B ι Φ hA hB (m : ℤ) hΦι hpm' hιinj hΦsurj f hfm hf hf0

end Integer

/-- A change of endpoint phases by units cannot give a transfer block
more common divisibility than its eigenvalue. The overlap length vector
can be scaled to have a unit coordinate in a valuation ring. -/
theorem eigenvalue_pow_mem_ideal_of_endpoint_twist {R S : Type*} [CommRing R]
    [Fintype S] [DecidableEq S] (I : Ideal R) (A : Matrix S S R) (len went came : S → R)
    (β : R) (L : ℕ) (eigen : A.mulVec len = β • len)
    (primitiveLen : ∃ s, IsUnit (len s))
    (hw : ∀ s, IsUnit (went s)) (hc : ∀ s, IsUnit (came s))
    (hentry : ∀ s t, went s * (A ^ L) s t * came t ∈ I) : β ^ L ∈ I := by
  have hpow : (A ^ L).mulVec len = β ^ L • len := by
    clear hentry
    induction L with
    | zero => simp
    | succ L ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, eigen, Matrix.mulVec_smul, ih, smul_smul, pow_succ]
        rw [mul_comm β]
  obtain ⟨s, hs⟩ := primitiveLen
  have hA (t : S) : (A ^ L) s t ∈ I :=
    (I.unit_mul_mem_iff_mem (hw s)).mp ((I.mul_unit_mem_iff_mem (hc t)).mp (hentry s t))
  have htotal : ((A ^ L).mulVec len) s ∈ I := by
    simpa only [Matrix.mulVec, dotProduct] using
      I.sum_mem (fun t _ => I.mul_mem_right (len t) (hA t) :
        ∀ t ∈ Finset.univ, (A ^ L) s t * len t ∈ I)
  rw [hpow, Pi.smul_apply, smul_eq_mul] at htotal
  exact (I.mul_unit_mem_iff_mem hs).mp htotal

/-- The two-column identity-frame specialization of Alpöge's Frobenius
minor, with a bit recording a marked occurrence in each history. -/
theorem frobenius_minor_antisym_bit {R : Type*} [CommRing R]
    (w : R) (q : ℕ) (hq : q ≠ 0) (a b : Bool) :
    (w * (if b then 1 else 0) - (w * (if a then 1 else 0)) ^ q) -
      (w * (if a then 1 else 0) - (w * (if b then 1 else 0)) ^ q) =
      (w + w ^ q) * ((if b then 1 else 0) - (if a then 1 else 0)) := by
  cases a <;> cases b <;> simp [zero_pow hq] <;> ring

/-- The squared disagreement of a retained bit has the same value under
every positive power. This lets products of the paired minors keep the same
measured tag while the scalar factors accumulate. -/
theorem bit_disagreement_square_pow {R : Type*} [CommRing R]
    (a b : Bool) (m : ℕ) (hm : m ≠ 0) :
    (((if b then (1 : R) else 0) - (if a then 1 else 0)) ^ 2) ^ m =
      ((if b then (1 : R) else 0) - (if a then 1 else 0)) ^ 2 := by
  cases a <;> cases b <;> simp [zero_pow hm]

/-- In the unnormalized Fischer metric each monomial in the binomial
expansion of a two-column determinant power contributes `(q!)²` to
the squared norm. -/
theorem determinant_power_fischer_norm_sq (q : ℕ) :
    (∑ k ∈ Finset.range (q + 1),
      (Nat.choose q k) ^ 2 * (Nat.factorial k) ^ 2 * (Nat.factorial (q - k)) ^ 2) =
      (q + 1) * (Nat.factorial q) ^ 2 := by
  calc
    _ = ∑ _k ∈ Finset.range (q + 1), (Nat.factorial q) ^ 2 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hle : k ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      calc
        _ = (Nat.choose q k * Nat.factorial k * Nat.factorial (q - k)) ^ 2 := by ring
        _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial hle]
    _ = _ := by simp

/-- The weight contributed by determinant insertions at the preceding
frame ranks. -/
def determinantFrameShift (ranks : ℕ → ℕ) (orders : ℕ → ℤ) (m x : ℕ) : ℤ :=
  ∑ j ∈ Finset.range m, if x < ranks j then orders j else 0

/-- A single terminal weight restricts to each earlier frame, up to a
central determinant shift given by the unused tail of the insertions. -/
theorem determinantFrameShift_prefix (ranks : ℕ → ℕ) (orders : ℕ → ℤ)
    (hmono : Monotone ranks) (i m x : ℕ) (hi : i ≤ m) (hx : x < ranks i) :
    determinantFrameShift ranks orders m x =
      determinantFrameShift ranks orders i x + ∑ j ∈ Finset.Ico i m, orders j := by
  unfold determinantFrameShift
  rw [← Finset.sum_range_add_sum_Ico _ hi]
  congr 1
  refine Finset.sum_congr rfl fun j hj => if_pos ?_
  exact hx.trans_le (hmono (Finset.mem_Ico.mp hj).1)

/-- The modified `sharp` exponent makes one determinant insertion on the
source frame. Restricting the terminal weight and removing the same central
shift on the target gives exactly the zero padding required by `jetMap`. -/
theorem determinantFrameShift_sharp_pad (ranks : ℕ → ℕ) (orders : ℕ → ℤ)
    (hmono : Monotone ranks) (i m x : ℕ) (hi : i < m) (hx : x < ranks (i + 1)) :
    determinantFrameShift ranks orders m x - (∑ j ∈ Finset.Ico (i + 1) m, orders j) =
      if x < ranks i then
        determinantFrameShift ranks orders m x - (∑ j ∈ Finset.Ico i m, orders j) + orders i
      else 0 := by
  by_cases hxi : x < ranks i
  · rw [if_pos hxi]
    calc
      _ = determinantFrameShift ranks orders (i + 1) x := by
        rw [determinantFrameShift_prefix ranks orders hmono (i + 1) m x (by omega) hx,
          add_sub_cancel_right]
      _ = determinantFrameShift ranks orders i x + orders i := by
        simp [determinantFrameShift, Finset.sum_range_succ, hxi]
      _ = _ := by rw [determinantFrameShift_prefix ranks orders hmono i m x hi.le hxi,
          add_sub_cancel_right]
  · rw [if_neg hxi, determinantFrameShift_prefix ranks orders hmono (i + 1) m x (by omega) hx,
      add_sub_cancel_right]
    unfold determinantFrameShift
    exact Finset.sum_eq_zero fun j hj => if_neg fun hjx =>
      hxi (hjx.trans_le (hmono (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))

/-- A determinant twist of this order is trivial on the actual finite
class stabilizer. The archive's `DGam` is a common multiple of these orders. -/
theorem stabilizer_character_pow_eq_one {G U : Type*} [Group G] [Fintype G] [Group U]
    (χ : G →* U) (g : G) (q : ℕ) (hq : Fintype.card G ∣ q) : (χ g) ^ q = 1 := by
  obtain ⟨k, rfl⟩ := hq
  rw [pow_mul, ← map_pow, pow_card_eq_one, map_one, one_pow]

/-- A nonincreasing shift of the bigger weight retains interlacing if
the smaller row receives the trailing coordinate shifts. -/
theorem interlace_shift_trailing (n : ℕ) (big shift : Fin (n + 1) → ℤ) (row : Fin n → ℤ)
    (hshift : Antitone shift)
    (hinter : ∀ i, big i.succ ≤ row i ∧ row i ≤ big i.castSucc) :
    ∀ i, big i.succ + shift i.succ ≤ row i + shift i.succ ∧
      row i + shift i.succ ≤ big i.castSucc + shift i.castSucc := by
  intro i
  have hle : i.castSucc ≤ i.succ := Fin.le_iff_val_le_val.mpr (Nat.le_succ _)
  exact ⟨add_le_add (hinter i).1 le_rfl, add_le_add (hinter i).2 (hshift hle)⟩

/-- Homogeneous coordinates for the exact affine return update. -/
def affineReturnBlock {R S : Type*} [Ring R] [DecidableEq S]
    (A : Matrix S S R) (digit : S → R) : Matrix (Unit ⊕ S) (Unit ⊕ S) R :=
  Matrix.fromBlocks 1 0 (Matrix.of fun i _ => digit i) A

/-- A determinant-one realization at a split place. The last coordinate
balances the determinant and is zero on the native return chart. -/
noncomputable def affineReturnDetOne {R S : Type*} [Field R] [Fintype S] [DecidableEq S]
    (A : Matrix S S R) (digit : S → R) : Matrix ((Unit ⊕ S) ⊕ Unit) ((Unit ⊕ S) ⊕ Unit) R :=
  Matrix.fromBlocks (affineReturnBlock A digit) 0 0 (Matrix.of fun _ _ => A.det⁻¹)

theorem affineReturnDetOne_det {R S : Type*} [Field R] [Fintype S] [DecidableEq S]
    (A : Matrix S S R) (digit : S → R) (hA : A.det ≠ 0) :
    (affineReturnDetOne A digit).det = 1 := by
  rw [affineReturnDetOne, Matrix.det_fromBlocks_zero₁₂, affineReturnBlock,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  simpa [Matrix.det_unique] using mul_inv_cancel₀ hA

theorem affineReturnDetOne_mulVec {R S : Type*} [Field R] [Fintype S] [DecidableEq S]
    (A : Matrix S S R) (digit x : S → R) :
    (affineReturnDetOne A digit).mulVec (Sum.elim (Sum.elim (fun _ : Unit => 1) x) (fun _ : Unit => 0)) =
      Sum.elim (Sum.elim (fun _ : Unit => 1) (digit + A.mulVec x)) (fun _ : Unit => 0) := by
  simp only [affineReturnDetOne, affineReturnBlock, Matrix.fromBlocks_mulVec,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero, add_zero, zero_add]
  ext i
  rcases i with (i | i) | i <;> simp [Matrix.mulVec, dotProduct]

/-- The reflection of the affine chart fixes its anchor and determinant
coordinate. Reflecting its input and output negates the actual return digit,
with the multiplication by the expansion left intact. -/
theorem affineReturnDetOne_sign {R S : Type*} [Field R] [Fintype S] [DecidableEq S]
    (A : Matrix S S R) (digit x : S → R) :
    (affineReturnDetOne A digit).mulVec
        (Sum.elim (Sum.elim (fun _ : Unit => 1) (-x)) (fun _ : Unit => 0)) =
      Sum.elim (Sum.elim (fun _ : Unit => 1) (-((-digit) + A.mulVec x))) (fun _ : Unit => 0) := by
  rw [affineReturnDetOne_mulVec, Matrix.mulVec_neg, neg_add, neg_neg]

section PeriodContent

open scoped nonZeroDivisors Pointwise

/-- The ideal of all evaluations on a set of generators of the common row
lattice scales by the period ratio. This uses the whole row lattice, so a
nonprincipal reference ideal need not be replaced by a chosen row value. -/
theorem period_content_scale {O K I : Type*} [CommRing O] [Field K]
    [Algebra O K] [IsFractionRing O K]
    (rows : Finset I) (reference : I → K) (h : K) :
    FractionalIdeal.spanFinset O rows (fun i => h * reference i) =
      FractionalIdeal.spanSingleton O⁰ h * FractionalIdeal.spanFinset O rows reference := by
  apply FractionalIdeal.coeToSubmodule_injective
  simp only [FractionalIdeal.spanFinset_coe, FractionalIdeal.coe_mul,
    FractionalIdeal.coe_spanSingleton, Submodule.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨h, Set.mem_singleton h, reference i, ⟨i, hi, rfl⟩, rfl⟩
  · rintro ⟨a, ha, b, ⟨i, hi, hbi⟩, hab⟩
    exact ⟨i, hi, by simpa [Set.mem_singleton_iff.mp ha, hbi] using hab⟩

/-- The relative content is the period ratio, even when the reference
content is not principal. -/
theorem period_relative_content {O K I : Type*} [CommRing O]
    [IsDedekindDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
    (rows : Finset I) (reference : I → K) (h : K)
    (href : FractionalIdeal.spanFinset O rows reference ≠ 0) :
    FractionalIdeal.spanFinset O rows (fun i => h * reference i) /
      FractionalIdeal.spanFinset O rows reference = FractionalIdeal.spanSingleton O⁰ h := by
  rw [period_content_scale]
  exact mul_div_cancel_right₀ _ href

end PeriodContent

/-- A Frobenius minor of two evaluations of the same normalized period.
Reference content factors out before measuring the arithmetic discrepancy. -/
theorem frobenius_period_minor {K : Type*} [CommRing K] (σ : K →+* K)
    (a b h : K) (hh : σ h = h) (q : ℕ) :
    a ^ q * σ (h * b) - (h * a) ^ q * σ b =
      (h - h ^ q) * (a ^ q * σ b) := by
  rw [map_mul, hh, mul_pow]
  ring

/-- On the adapted half-frame `w² = p`, taking a p-th power increases
an existing positive order of agreement by two powers of `w`. -/
theorem frobenius_halfFrame_gain {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime)
    (hp3 : 3 ≤ p) (w : R) (hw : w ^ 2 = (p : R)) (k : ℕ) (hk : 0 < k)
    (x y : R) (hxy : w ^ k ∣ x - y) : w ^ (k + 2) ∣ x ^ p - y ^ p := by
  obtain ⟨t, ht⟩ := hxy
  have hx : x = w ^ k * t + y := by rw [← ht, sub_add_cancel]
  rw [hx, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
    add_sub_cancel_right]
  apply Finset.dvd_sum
  intro i hi
  have hi' : i < p := Finset.mem_range.mp hi
  have hd : w ^ k ∣ (w ^ k * t) ^ (i + 1) := by
    rw [pow_succ, mul_left_comm]
    exact dvd_mul_right _ _
  by_cases htop : i + 1 = p
  · have hkp : k + 2 ≤ k * (i + 1) := by
      rw [htop]
      nlinarith
    have hs : w ^ (k + 2) ∣ (w ^ k * t) ^ (i + 1) := by
      rw [mul_pow, ← pow_mul]
      exact (pow_dvd_pow w hkp).trans (dvd_mul_right _ _)
    exact (hs.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  · have hchoose := hp.dvd_choose_self (Nat.succ_ne_zero i : i + 1 ≠ 0) (by omega : i + 1 < p)
    obtain ⟨a, ha⟩ := hchoose
    have hchoose' : w ^ 2 ∣ (p.choose (i + 1) : R) := by
      refine ⟨(a : R), ?_⟩
      rw [hw, ha, Nat.cast_mul]
    rw [pow_add, mul_assoc]
    exact mul_dvd_mul hd (hchoose'.trans (dvd_mul_left _ _))

/-- The relative gain holds for the full fixed Frobenius exponent. -/
theorem frobenius_pow_halfFrame_gain {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime)
    (hp3 : 3 ≤ p) (w : R) (hw : w ^ 2 = (p : R)) (e : ℕ) (x y : R) (hxy : w ∣ x - y) :
    w ^ (1 + 2 * e) ∣ x ^ (p ^ e) - y ^ (p ^ e) := by
  induction e with
  | zero => simpa using hxy
  | succ e ih =>
      rw [pow_succ p, show 1 + 2 * (e + 1) = (1 + 2 * e) + 2 by omega]
      simp only [pow_mul]
      exact frobenius_halfFrame_gain p hp hp3 w hw (1 + 2 * e) (by omega) _ _ ih

/-- Holding the second row of Alpöge's minor fixed isolates the gain of
two source rows that agree at the anchor. The contractions with the
integral frame matrices may be supplied at either column of the minor. -/
theorem relative_frobenius_minor_gain {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime)
    (hp3 : 3 ≤ p) (w : R) (hw : w ^ 2 = (p : R)) (e : ℕ)
    (a₀ b₀ a₁ b₁ row₀ row₁ : R) (h₀ : w ∣ a₀ - b₀) (h₁ : w ∣ a₁ - b₁) :
    w ^ (1 + 2 * e) ∣
      (row₁ * a₀ ^ (p ^ e) - row₀ * a₁ ^ (p ^ e)) -
        (row₁ * b₀ ^ (p ^ e) - row₀ * b₁ ^ (p ^ e)) := by
  rw [show (row₁ * a₀ ^ (p ^ e) - row₀ * a₁ ^ (p ^ e)) -
      (row₁ * b₀ ^ (p ^ e) - row₀ * b₁ ^ (p ^ e)) =
      row₁ * (a₀ ^ (p ^ e) - b₀ ^ (p ^ e)) - row₀ * (a₁ ^ (p ^ e) - b₁ ^ (p ^ e)) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right (frobenius_pow_halfFrame_gain p hp hp3 w hw e _ _ h₀) _)
    (dvd_mul_of_dvd_right (frobenius_pow_halfFrame_gain p hp hp3 w hw e _ _ h₁) _)

/-- The gain is uniform in the integral frame of the first row, and in the
fixed second row, rather than just an identity-frame specialization. -/
theorem relative_frobenius_frame_gain {R S : Type*} [CommRing R] [Fintype S]
    (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (w : R) (hw : w ^ 2 = (p : R)) (e : ℕ)
    (u v fixed : S → R) (M N : S → S → R) (a c : S)
    (hsrc : ∀ i, w ∣ u i - v i) :
    w ^ (1 + 2 * e) ∣
      ((∑ i, fixed i * N i c) * (∑ i, u i * M i a) ^ (p ^ e) -
        (∑ i, fixed i * N i a) * (∑ i, u i * M i c) ^ (p ^ e)) -
      ((∑ i, fixed i * N i c) * (∑ i, v i * M i a) ^ (p ^ e) -
        (∑ i, fixed i * N i a) * (∑ i, v i * M i c) ^ (p ^ e)) := by
  have hcol (j : S) : w ∣ (∑ i, u i * M i j) - (∑ i, v i * M i j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [← sub_mul]
    exact (hsrc i).trans (dvd_mul_right _ _)
  exact relative_frobenius_minor_gain p hp hp3 w hw e _ _ _ _ _ _ (hcol a) (hcol c)

/-- The top transverse character selects the full Frobenius power without
any of the mixed binomial coefficients that can be lost in projection. -/
theorem relative_frobenius_top_coeff {R : Type*} [CommRing R]
    (x y a b w : R) (q : ℕ) :
    (((C x + C (w * y * a) * X : R[X]) ^ q) -
      (C x + C (w * y * b) * X : R[X]) ^ q).coeff q =
        (w * y) ^ q * (a ^ q - b ^ q) := by
  have htop (t : R) : ((C x + C t * X : R[X]) ^ q).coeff q = t ^ q := by
    have hdeg : (C x + C t * X : R[X]).natDegree ≤ 1 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      simp [coeff_X, coeff_C, show i ≠ 0 by omega, show 1 ≠ i by omega]
    simpa [coeff_C_mul_X] using (coeff_pow_of_natDegree_le (m := q) hdeg)
  simp only [coeff_sub, htop, mul_pow]
  ring

/-- A pure source power paired with an arbitrary terminal polynomial has
only the denominator `q+1` in determinant-line projection. The source
binomial coefficients cancel those in the Fischer projection. -/
theorem determinant_projection_pure_source {K : Type*} [Field K] [CharZero K]
    (q : ℕ) (a b : K) (terminal : ℕ → K) :
    (∑ k ∈ Finset.range (q + 1),
      ((-1 : K) ^ k * (Nat.choose q k : K) * a ^ (q - k) * b ^ k * terminal k) /
        (((q + 1 : ℕ) : K) * (Nat.choose q k : K))) =
      (((q + 1 : ℕ) : K)⁻¹) *
        ∑ k ∈ Finset.range (q + 1), (-1 : K) ^ k * a ^ (q - k) * b ^ k * terminal k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hc : (Nat.choose q k : K) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).ne'
  have hq : (((q + 1 : ℕ) : K)) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero q)
  field_simp

/-- In a determinant frame of rank at most `p ^ e`, each factor in the
pure-column projection denominator is one modulo `p`. -/
theorem frobenius_projection_binomial_unit (p : ℕ) [Fact p.Prime]
    (e i : ℕ) (hi : i < p ^ e) : ((p ^ e + i).choose i : ZMod p) = 1 := by
  calc
    _ = ((1 + X : (ZMod p)[X]) ^ (p ^ e + i)).coeff i := (coeff_one_add_X_pow _ _ _).symm
    _ = ((1 + X ^ (p ^ e) : (ZMod p)[X]) * (1 + X) ^ i).coeff i := by
      rw [pow_add, add_pow_char_pow (p := p), one_pow]
    _ = 1 := by
      rw [add_mul, one_mul, coeff_add, coeff_X_pow_mul', if_neg (not_le.mpr hi),
        coeff_one_add_X_pow, Nat.choose_self, Nat.cast_one, add_zero]

/-- `SmallOne` gives this cancellation on ramified inputs. The common scalar
is independent of the residue shift, and the unshifted `sOp` is surjective
on the ramified space. Here the types are those ramified spaces. -/
theorem terminal_residue_transport {K A : Type*} [Field K]
    (S : A → A) (hS : Function.Surjective S) (D : A → A)
    (vac paired shifted : A → K) (c : K) (hc : c ≠ 0)
    (hbase : ∀ x, vac x = c * paired (S x))
    (hshift : ∀ x, vac x = c * shifted (D (S x))) (x : A) :
    shifted (D x) = paired x := by
  obtain ⟨y, rfl⟩ := hS x
  exact mul_left_cancel₀ hc ((hshift y).symm.trans (hbase y))

/-- A single initial residue orbit and the dual terminal probes identify
every finite double-step prefix. The intermediate spaces may change rank.
In the theta chain `act` is `diaAt`, and `commutes` is the exact `hand0`
commutation on the transported ramified spaces. -/
theorem residue_orbit_all_stages {K G : Type*} {V : ℕ → Type*}
    (step : ∀ j, V j → V (j + 1)) (act : ∀ j, G → V j → V j)
    (commutes : ∀ j s x, step j (act j s x) = act (j + 1) s (step j x))
    (probe : ∀ j, G → V j → K) (base : ∀ j, V j → K)
    (dual : ∀ j s x, probe j s (act j s x) = base j x)
    (u : V 0) (s : G) (m : ℕ) :
    let chain := fun x : V 0 => Nat.rec (motive := V) x (fun j v => step j v) m
    chain (act 0 s u) = act m s (chain u) ∧
      probe m s (chain (act 0 s u)) = base m (chain u) := by
  have h (j : ℕ) :
      Nat.rec (motive := V) (act 0 s u) (fun i v => step i v) j =
        act j s (Nat.rec (motive := V) u (fun i v => step i v) j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change step j (Nat.rec (motive := V) (act 0 s u) (fun i v => step i v) j) = _
      rw [ih, commutes]
  exact ⟨h m, (congrArg (probe m s) (h m)).trans (dual _ _ _)⟩

/-- Read a finite Fourier coefficient of the original orbit using the inverse
terminal shifts. The weights are applied once to the same orbit at any depth. -/
theorem residue_coefficient_all_stages {K G : Type*} [CommSemiring K] [Group G]
    {V : ℕ → Type*} (step : ∀ j, V j → V (j + 1)) (act : ∀ j, G → V j → V j)
    (cancel : ∀ j s x, act j s⁻¹ (act j s x) = x)
    (commutes : ∀ j s x, step j (act j s x) = act (j + 1) s (step j x))
    (probe : ∀ j, G → V j → K) (base : ∀ j, V j → K)
    (dual : ∀ j s x, probe j s (act j s x) = base j x)
    (u : V 0) (m : ℕ) (shifts : Finset G) (weight : G → K) :
    let chain := fun x : V 0 => Nat.rec (motive := V) x (fun j v => step j v) m
    (∑ s ∈ shifts, weight s * base m (chain (act 0 s u))) =
      ∑ s ∈ shifts, weight s * probe m s⁻¹ (chain u) := by
  dsimp only
  apply Finset.sum_congr rfl
  intro s _
  have h := (residue_orbit_all_stages step act commutes probe base dual u s m).1
  dsimp only at h
  rw [h]
  congr 1
  simpa only [cancel] using
    (dual m s⁻¹ (act m s (Nat.rec (motive := V) u (fun j v => step j v) m))).symm

/-- The order-two residue coefficient of the actual history sum factors
through its signed occurrence mass. The weights are unchanged when the
sign is applied to the transverse coordinate. -/
theorem occurrence_sign_orbit {R H : Type*} [CommRing R]
    (histories : Finset H) (mass : H → R) (a b : H → Bool) (x w : R) (q : ℕ) :
    (∑ h ∈ histories, mass h *
      (((x + w * (if a h then 1 else 0)) ^ q - (x + w * (if b h then 1 else 0)) ^ q) -
        ((x - w * (if a h then 1 else 0)) ^ q - (x - w * (if b h then 1 else 0)) ^ q))) =
    ((x + w) ^ q - (x - w) ^ q) *
      ∑ h ∈ histories, mass h * ((if a h then 1 else 0) - (if b h then 1 else 0)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  cases a h <;> cases b h <;> simp <;> ring

/-- The two signs have the same anchor. Hence the odd component has the
full relative Frobenius gain without extracting a degree-`p^e` character. -/
theorem occurrence_sign_orbit_gain {R : Type*} [CommRing R]
    (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (w : R) (hw : w ^ 2 = (p : R))
    (e : ℕ) (x : R) : w ^ (1 + 2 * e) ∣ (x + w) ^ (p ^ e) - (x - w) ^ (p ^ e) := by
  apply frobenius_pow_halfFrame_gain p hp hp3 w hw e
  refine ⟨2, ?_⟩
  ring

/-- At odd degree `q > 1`, use terminal polynomial
`b₀ ^ q + q * b₀ * b₁ ^ (q - 1)` in the Fischer projection. Its two
coefficients cancel the corresponding binomial denominators, giving
`-(F.coeff 1 + F.coeff q) / (q + 1)` on the source polynomial `F`.
The primitive linear response and the Frobenius response are both odd. -/
theorem sign_orbit_two_slot_ratio {K : Type*} [Field K] [CharZero K]
    (q : ℕ) (hq : 1 < q) (hodd : Odd q) (w mass : K) :
    let diff := C mass * ((1 + C w * X : K[X]) ^ q - (1 + C (-w) * X) ^ q)
    let ref := C (2 * w * mass) * X
    let read := fun f : K[X] => -(f.coeff 1 + f.coeff q) / (q + 1 : K)
    read diff = ((q : K) + w ^ (q - 1)) * read ref := by
  dsimp only
  have hlin (a : K) : ((1 + C a * X : K[X]) ^ q).coeff 1 = (q : K) * a := by
    have hzero : ((1 + C a * X : K[X]) ^ (q - 1)).coeff 0 = 1 := by
      simp [coeff_zero_eq_eval_zero]
    have h := congrArg (fun f : K[X] => f.coeff 0)
      (Polynomial.derivative_pow (1 + C a * X : K[X]) q)
    simpa [Polynomial.coeff_derivative, mul_coeff_zero, hzero] using h
  have htop : (((1 + C w * X : K[X]) ^ q - (1 + C (-w) * X) ^ q)).coeff q = 2 * w ^ q := by
    have h := relative_frobenius_top_coeff (1 : K) 1 1 (-1) w q
    simpa [hodd.neg_one_pow, two_mul, mul_add] using h
  simp only [coeff_C_mul, coeff_sub, hlin, coeff_X_one, mul_one]
  rw [coeff_X, if_neg (show 1 ≠ q by omega), mul_zero, add_zero]
  rw [← coeff_sub, htop]
  have hwq : w ^ q = w ^ (q - 1) * w := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ q by omega)]
  rw [hwq]
  ring

/-- The gain holds on the whole signed history polynomial. This applies
before choosing any individual coefficient for the column readout. -/
theorem occurrence_sign_polynomial_gain {R : Type*} [CommRing R]
    (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (w : R) (hw : w ^ 2 = (p : R))
    (e : ℕ) (anchor transverse mass : R[X]) :
    C w ^ (1 + 2 * e) ∣ mass *
      ((anchor + C w * transverse) ^ (p ^ e) -
        (anchor - C w * transverse) ^ (p ^ e)) := by
  have hC : (C w : R[X]) ^ 2 = (p : R[X]) := by
    rw [← map_pow, hw, map_natCast]
  refine dvd_mul_of_dvd_right
    (frobenius_pow_halfFrame_gain p hp hp3 (C w) hC e _ _ ?_) _
  exact ⟨2 * transverse, by ring⟩

/-- An equivariant surjective column map remains surjective on the odd
subspace. The preimage is chosen once and then projected at the source. -/
theorem exists_odd_preimage {K V W : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (src : V →ₗ[K] V) (dst : W →ₗ[K] W) (F : V →ₗ[K] W)
    (hsrc : ∀ x, src (src x) = x) (hF : Function.Surjective F)
    (commutes : ∀ x, F (src x) = dst (F x))
    (y : W) (hy : dst y = -y) : ∃ x, src x = -x ∧ F x = y := by
  obtain ⟨x, hx⟩ := hF y
  refine ⟨(2 : K)⁻¹ • (x - src x), ?_, ?_⟩
  · rw [map_smul, map_sub, hsrc, ← smul_neg, neg_sub]
  · rw [map_smul, map_sub, commutes, hx, hy, sub_neg_eq_add, ← two_smul K y,
      smul_smul, inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), one_smul]

/-- On a two-element class orbit the odd extension preserves the prescribed
value on the first class exactly. The fibers can already impose the frame
weight and class-stabilizer invariance. -/
theorem realize_odd_column_on_class {K C : Type*} [Semiring K] [DecidableEq C]
    {V : C → Type*} [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)]
    (D : (∀ c, V c) →ₗ[K] (∀ c, V c)) (flip : C → C)
    (transport : ∀ c, V (flip c) →ₗ[K] V c)
    (hD : ∀ f c, D f c = transport c (f (flip c))) (hinv : ∀ f, D (D f) = f)
    (c : C) (hpair : flip c ≠ c) (v : V c) : ∃ f, D f = -f ∧ f c = v := by
  refine ⟨Pi.single c v - D (Pi.single c v), ?_, ?_⟩
  · rw [map_sub, hinv, neg_sub]
  · have hzero : D (Pi.single c v) c = 0 := by
      rw [hD, Pi.single_eq_of_ne hpair, map_zero]
    simp [hzero]

/-- Dividing the first variation of a `p^e`-th power by its formal
degree leaves a family whose binomial coefficients are all residue units. -/
theorem frobenius_reference_binomial {F : Type*} [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (e i : ℕ) (hi : i < p ^ e) :
    ((p ^ e - 1).choose i : F) = (-1 : F) ^ i := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have hpoly : ((1 + X : F[X]) ^ (p ^ e - 1)) * (1 + X) = 1 + X ^ (p ^ e) := by
    rw [← pow_succ, Nat.sub_add_cancel hq, add_pow_char_pow (p := p), one_pow]
  induction i with
  | zero => simp
  | succ i ih =>
    have h := congrArg (fun f : F[X] => f.coeff (i + 1)) hpoly
    simp only [mul_add, mul_one, coeff_add, coeff_mul_X, coeff_one, Nat.succ_ne_zero,
      coeff_X_pow, if_neg (ne_of_lt hi), if_false, zero_add] at h
    rw [coeff_one_add_X_pow, coeff_one_add_X_pow, ih (by omega)] at h
    rw [pow_succ, mul_neg, mul_one]
    exact eq_neg_of_add_eq_zero_left h

/-- A nonzero residue readout on the positive transverse degrees detects
one primitive first-variation reference in the frames `(x+t*y,y)`.
This is checked over the residue field, so the selected value is a unit
after lifting an integral readout and frame. -/
theorem frobenius_reference_detected {F : Type*} [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (e : ℕ) (frames : Finset F) (hframes : p ^ e ≤ frames.card)
    (read : ℕ → F) (j : ℕ) (hj : j < p ^ e) (hne : read (j + 1) ≠ 0) :
    ∃ t ∈ frames, (∑ i ∈ Finset.range (p ^ e),
      ((p ^ e - 1).choose i : F) * read (i + 1) * t ^ i) ≠ 0 := by
  classical
  let P : F[X] := ∑ i ∈ Finset.range (p ^ e),
    monomial i (((p ^ e - 1).choose i : F) * read (i + 1))
  have hdeg : P.natDegree ≤ p ^ e - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_monomial_le _).trans (Nat.le_pred_of_lt (Finset.mem_range.mp hi))
  have hcoeff : P.coeff j = ((p ^ e - 1).choose j : F) * read (j + 1) := by
    simp [P, finsetSum_coeff, coeff_monomial, hj]
  by_contra! h
  have hP : P = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P frames
    (by simpa [P, eval_finsetSum, eval_monomial] using h)
    (hdeg.trans_lt (show p ^ e - 1 < frames.card by omega))
  rw [hP, coeff_zero, frobenius_reference_binomial p e j hj] at hcoeff
  exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hne) hcoeff.symm

/-- In the adjacent-row minor pencil, `a` is the leading minor and `b`
replaces its last row by the next one. The resulting first-variation
references recover the original extremal product as their top coefficient.
`spectators` contains all other minors of the fixed weight. -/
theorem primitive_reference_recovers_extremal {R : Type*} [CommRing R]
    (m q : ℕ) (hq : 0 < q) (hm : q ≤ m) (a b spectators : R) :
    (C (spectators * a ^ (m - q) * a) *
      ((C b + C a * X : R[X]) ^ (q - 1))).coeff (q - 1) = spectators * a ^ m := by
  have hdeg : (C b + C a * X : R[X]).natDegree ≤ 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    simp only [coeff_add, coeff_C, if_neg (show i ≠ 0 by omega), coeff_C_mul_X,
      if_neg (show i ≠ 1 by omega), add_zero]
  have htop : ((C b + C a * X : R[X]) ^ (q - 1)).coeff (q - 1) = a ^ (q - 1) := by
    simpa [coeff_C_mul_X] using (coeff_pow_of_natDegree_le (m := q - 1) hdeg)
  rw [coeff_C_mul, htop]
  rw [mul_assoc (spectators * a ^ (m - q)), ← pow_succ', Nat.sub_add_cancel hq,
    mul_assoc, ← pow_add, Nat.sub_add_cancel hm]

/-- At a rank-one Hom matrix, `Maps P Q` pins the target covector's
value at the image generator to 1. Reindex the negative pin by `Q ↦ -Q`.
The resulting signed full target average is nonzero for some appended
coordinate, as required by the split-place `SmallOne` calculation. -/
theorem signed_target_average_ne_zero {F K W : Type*} [Field F] [Field K] [CharZero K]
    [AddCommGroup W] [Module F W] (h2 : (2 : F) ≠ 0)
    (χ : AddChar F K) (hχ : χ ≠ 1) (z : W)
    (targets : Finset (W →ₗ[F] F)) (hpos : targets.Nonempty)
    (htargets : ∀ f ∈ targets, f z = 1) :
    ∃ t : F, (∑ f ∈ targets, (χ (f (t • z)) - χ ((-f) (t • z)))) ≠ 0 := by
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.mp hχ
  let t := x / 2
  have ht : t + t = x := by
    dsimp [t]
    field_simp
    ring
  have hdiff : χ t - χ (-t) ≠ 0 := by
    intro he
    have hh := sub_eq_zero.mp he
    apply hx
    calc
      χ x = χ t * χ t := by rw [← ht, AddChar.map_add_eq_mul]
      _ = χ (-t) * χ t := congrArg (fun a => a * χ t) hh
      _ = 1 := by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  refine ⟨t, ?_⟩
  have hsum : (∑ f ∈ targets, (χ (f (t • z)) - χ ((-f) (t • z)))) =
      (targets.card : K) * (χ t - χ (-t)) := by
    rw [← nsmul_eq_mul]
    exact (Finset.sum_congr rfl (fun f hf => by simp [htargets f hf])).trans (Finset.sum_const _)
  rw [hsum]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hpos.card_ne_zero) hdiff

/-- A nontrivial root of prime-to-residue-characteristic order remains
nontrivial on reduction. This checks that the signed local Fourier factor
does not spend any of the gain at the inert valuation. -/
theorem signed_target_phase_reduction_ne_one {O F : Type*} [CommRing O] [IsDomain O]
    [Field F] (red : O →+* F) (n : ℕ) (hn : (n : F) ≠ 0)
    (phase : O) (horder : phase ^ n = 1) (hne : phase ≠ 1) : red phase ≠ 1 := by
  intro hred
  have hmul := geom_sum_mul phase n
  rw [horder, sub_self] at hmul
  have hsum : ∑ i ∈ Finset.range n, phase ^ i = 0 :=
    (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)
  have hz := congrArg red hsum
  exact hn (by simpa [map_sum, map_pow, hred] using hz)

/-- Two prime-to-residue-characteristic torsion phases collapse modulo
the residue field only if their integral phases were already equal. -/
theorem prime_to_residue_phase_reduction_inj {O F : Type*} [CommRing O] [IsDomain O]
    [Field F] (red : O →+* F) (n : ℕ) (hn : (n : F) ≠ 0)
    (a b : Oˣ) (ha : a ^ n = 1) (hb : b ^ n = 1)
    (he : red (a : O) = red (b : O)) : a = b := by
  let z := a * b⁻¹
  have hz : z ^ n = 1 := by
    dsimp [z]
    rw [mul_pow, inv_pow, ha, hb, inv_one, one_mul]
  have hred : red (z : O) = 1 := by
    change red ((a : O) * ((b⁻¹ : Oˣ) : O)) = 1
    rw [map_mul, he, ← map_mul, Units.mul_inv, map_one]
  have hz1 : (z : O) = 1 := by
    by_contra hnz
    apply signed_target_phase_reduction_ne_one red n hn (z : O) _ hnz hred
    exact congrArg Units.val hz
  exact mul_inv_eq_one.mp (Units.ext (by exact hz1 : (z : O) = (1 : Oˣ)))

/-- The dual row of two lowered terminal columns is their difference.
For the stabilizer-weighted class pairing it detects that difference as
soon as the two lowered columns differ at one class. -/
theorem lowered_sign_dual_row_ne_zero {C : Type*} {V : C → Type*}
    [∀ c, NormedAddCommGroup (V c)] [∀ c, InnerProductSpace ℂ (V c)]
    (classes : Finset C) (weight : C → ℝ) (hweight : ∀ c ∈ classes, 0 < weight c)
    (pos neg : ∀ c, V c) (c₀ : C) (hc₀ : c₀ ∈ classes) (hne : pos c₀ ≠ neg c₀) :
    (∑ c ∈ classes, (weight c : ℂ) *
      (inner ℂ (pos c - neg c) (pos c) - inner ℂ (pos c - neg c) (neg c))) ≠ 0 := by
  have hpos : 0 < (∑ c ∈ classes, (weight c : ℂ) *
      (inner ℂ (pos c - neg c) (pos c) - inner ℂ (pos c - neg c) (neg c))).re := by
    simp only [Complex.re_sum, Complex.re_ofReal_mul, ← inner_sub_right]
    refine Finset.sum_pos' (fun c hc => mul_nonneg (hweight c hc).le ?_) ⟨c₀, hc₀, ?_⟩
    · rw [inner_self_eq_norm_sq_to_K]
      simp [pow_two, mul_self_nonneg]
    · exact mul_pos (hweight c₀ hc₀) ((re_inner_self_pos (𝕜 := ℂ)).mpr (sub_ne_zero.mpr hne))
  contrapose! hpos
  rw [hpos, Complex.zero_re]

/-- The complementary-line reflection is the product of the full central
sign and the embedded row central sign. The lowering reads it with the
difference of their homogeneous degrees. -/
theorem terminal_branch_sign {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (low : V →ₗ[K] W) (full row : V →ₗ[K] V) (upper lower : ℕ) (hle : lower ≤ upper)
    (hfull : ∀ v, full v = (-1 : K) ^ upper • v)
    (hrow : ∀ v, low (row v) = (-1 : K) ^ lower • low v) (v : V) :
    low (full (row v)) = (-1 : K) ^ (upper - lower) • low v := by
  rw [hfull, map_smul, hrow, smul_smul]
  have hfactor : (-1 : K) ^ upper * (-1 : K) ^ lower = (-1 : K) ^ (upper - lower) := by
    nth_rw 1 [← Nat.sub_add_cancel hle]
    rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  rw [hfactor]

/-- Move the terminal split sign to the archimedean branching frame using
the rational reflection in the complementary line. `h` is an embedded
row class, so it commutes with the rational reflection. Any off-place
level character is retained explicitly. -/
theorem terminal_rational_reflection_transfer {G K : Type*} [Group G] [Monoid K]
    (f : G → K) (h reflection split off arch : G)
    (hdecomp : reflection = split * off * arch)
    (hcomm : Commute reflection h)
    (hleft : ∀ x, f (reflection⁻¹ * x) = f x)
    (phase : K) (hlevel : ∀ x, f (x * off⁻¹) = phase * f x) :
    f (h * split) = phase * f (h * arch⁻¹) := by
  have heq : reflection⁻¹ * (h * split) = h * arch⁻¹ * off⁻¹ := by
    calc
      reflection⁻¹ * (h * split) = h * (reflection⁻¹ * split) := by
        rw [← mul_assoc, hcomm.inv_left.eq, mul_assoc]
      _ = h * arch⁻¹ * off⁻¹ := by simp [hdecomp, ← mul_assoc]
  rw [← hleft (h * split), heq, hlevel]

/-- A global character trivial on the rational reflection and on its
marked-place component contributes no net sign at the other places.
In particular, an unramified determinant twist cannot switch the sign
when that marked-place determinant is a unit. -/
theorem unramified_twist_preserves_terminal_sign {G U : Type*} [Group G] [CommGroup U]
    (χ : G →* U) (reflection split off arch : G)
    (hdecomp : reflection = split * off * arch) (hrat : χ reflection = 1)
    (hsplit : χ split = 1) : χ off * χ arch = 1 := by
  simpa only [hdecomp, map_mul, hsplit, one_mul] using hrat

/-- At a split place the stabilizer of the last-coordinate covector
admits all unit determinants. One can scale an independent coordinate
and leave the marked covector fixed. -/
theorem terminal_covector_stabilizer_determinants {R : Type*} [CommRing R]
    (n : ℕ) (u : Rˣ) :
    ∃ g : GL (Fin (n + 2)) R, (g : Matrix (Fin (n + 2)) (Fin (n + 2)) R).det = u ∧
      ∀ x : Fin (n + 2) → R,
        ((g : Matrix (Fin (n + 2)) (Fin (n + 2)) R).mulVec x) (Fin.last (n + 1)) =
          x (Fin.last (n + 1)) := by
  classical
  let a : Fin (n + 2) → R := fun i => if i = 0 then (u : R) else 1
  have hd : (Matrix.diagonal a).det = (u : R) := by
    rw [Matrix.det_diagonal]
    simp [a, Finset.prod_ite_eq']
  let g := Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal a) (hd ▸ u.isUnit)
  refine ⟨g, hd, fun x => ?_⟩
  change ((Matrix.diagonal a).mulVec x) (Fin.last (n + 1)) = x (Fin.last (n + 1))
  rw [Matrix.mulVec_diagonal]
  have hlast : Fin.last (n + 1) ≠ (0 : Fin (n + 2)) := by
    intro h
    have := congrArg Fin.val h
    simp at this
  simp [a, hlast]

/-- The unnormalized diamond-character sum keeps the original class
value exactly. At a free starting class only the identity translate of
the one-class seed is visible there. -/
theorem free_diamond_character_column {G K V W : Type*} [Group G] [Fintype G]
    [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : G →* Module.End K V) (χ : G →* Kˣ) (atBase : V →ₗ[K] W) (seed : V)
    (hfree : ∀ g ≠ 1, atBase (ρ g seed) = 0) :
    let column := ∑ g : G, ((χ g : K)⁻¹) • ρ g seed
    (∀ s, ρ s column = (χ s : K) • column) ∧ atBase column = atBase seed := by
  classical
  dsimp only
  constructor
  · intro s
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun g => ?_
    change ((χ g : K)⁻¹) • (ρ s (ρ g seed)) =
      ((χ s : K) * (χ (s * g) : K)⁻¹) • ρ (s * g) seed
    have hc : (χ s : K) * (χ (s * g) : K)⁻¹ = (χ g : K)⁻¹ := by
      rw [map_mul, Units.val_mul, mul_inv_rev, mul_left_comm,
        mul_inv_cancel₀ (χ s).ne_zero, mul_one]
    rw [hc, map_mul, Module.End.mul_apply]
  · simp only [map_sum, map_smul]
    rw [Finset.sum_eq_single (1 : G)]
    · simp
    · intro g _ hne
      rw [hfree g hne, smul_zero]
    · simp

/-- The archive's period-to-Poincaré kernel inclusion can be tested on a
specified subspace of ramified columns, in particular one sign sector.
The comparison does not need the embedding to intertwine the sign. -/
theorem period_nonzero_on_sector_of_kernel_bound {K V W Y Z : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    (period : V →ₗ[K] Y) (embed : V →ₗ[K] W) (poincare : W →ₗ[K] Z)
    (hinj : Function.Injective embed) (hker : ∀ v, period v = 0 → poincare (embed v) = 0)
    (sector : Submodule K V) (hdim : finrank K (LinearMap.ker poincare) < finrank K sector) :
    ∃ v ∈ sector, period v ≠ 0 := by
  by_contra! hz
  let f : sector →ₗ[K] LinearMap.ker poincare :=
    (embed.comp sector.subtype).codRestrict _ fun v => hker v (hz v v.property)
  have hf : Function.Injective f := fun v w hv =>
    Subtype.ext (hinj (congrArg Subtype.val hv))
  exact (not_le_of_gt hdim) (LinearMap.finrank_le_finrank_of_injective hf)

/-- Apply the two retained occurrence choices to the same minor pencil
before summing the recorded masses. Its first coefficient is the primitive
reference multiplied by the formal Frobenius degree and the signed mass. -/
theorem weighted_occurrence_minor_first_variation {R H : Type*} [CommRing R]
    (histories : Finset H) (mass : H → R) (plus minus : H → Bool)
    (pivot anchor w spectators : R) (q : ℕ) :
    let bit := fun a : Bool => if a then (1 : R) else 0
    let shear := fun a => (C anchor + C (w * pivot * bit a) * X : R[X]) ^ q
    (∑ h ∈ histories, C (mass h * spectators) *
      (shear (plus h) - shear (minus h))).coeff 1 =
      ((q : R) * w * (spectators * pivot * anchor ^ (q - 1))) *
        ∑ h ∈ histories, mass h * (bit (plus h) - bit (minus h)) := by
  dsimp only
  have hlin (d : R) : ((C anchor + C d * X : R[X]) ^ q).coeff 1 =
      (q : R) * anchor ^ (q - 1) * d := by
    have h := congrArg (fun f : R[X] => f.coeff 0)
      (Polynomial.derivative_pow (C anchor + C d * X : R[X]) q)
    have hzero : ((C anchor + C d * X : R[X]) ^ (q - 1)).coeff 0 =
        anchor ^ (q - 1) := by simp [coeff_zero_eq_eval_zero]
    simpa [Polynomial.coeff_derivative, mul_coeff_zero, hzero] using h
  rw [Finset.mul_sum]
  simp only [finsetSum_coeff, coeff_C_mul, coeff_sub, hlin]
  refine Finset.sum_congr rfl fun h _ => ?_
  ring

/-- The signed endpoint pencil and the primitive reference have the same
extremal coefficient, up to `2*q*w`. The endpoint uses the two actual
opposite shifts of the marked coordinate. -/
theorem signed_occurrence_endpoint_top {R : Type*} [CommRing R]
    (a b w mass spectators : R) (q : ℕ) (hq : 0 < q) :
    (C (mass * spectators) *
      (((C (b + w * a) + C a * X : R[X]) ^ q) -
        ((C (b - w * a) + C a * X : R[X]) ^ q))).coeff (q - 1) =
      2 * (q : R) * w * mass * spectators * a ^ q := by
  have hcoeff (c : R) : ((C c + C a * X : R[X]) ^ q).coeff (q - 1) =
      a ^ (q - 1) * c * (q : R) := by
    rw [add_comm, add_pow, finsetSum_coeff]
    have hterm (i : ℕ) :
        (((C a * X : R[X]) ^ i) * (C c) ^ (q - i) * (q.choose i : R[X])) =
          C (a ^ i * c ^ (q - i) * (q.choose i : R)) * X ^ i := by
      simp only [mul_pow, map_pow, map_mul, map_natCast]
      ring
    simp only [hterm, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (q - 1)]
    · rw [if_pos rfl, show q - (q - 1) = 1 by omega, pow_one]
      have hc : q.choose (q - 1) = q := by
        rw [Nat.choose_symm (by omega : 1 ≤ q), Nat.choose_one_right]
      rw [hc]
    · intro i _ hi
      simp [Ne.symm hi]
    · intro hi
      exact (hi (Finset.mem_range.mpr (by omega))).elim
  rw [coeff_C_mul, coeff_sub, hcoeff, hcoeff]
  have ha : a ^ q = a ^ (q - 1) * a := by
    rw [← pow_succ, Nat.sub_add_cancel hq]
  rw [ha]
  ring

/-- `StandingNumericalData` gives a gap of at least `margin + 1/2`
between the first two source Harish-Chandra entries. Removing `rho`
spends one unit. This supplies the minor exponent of the pencil. -/
theorem occurrence_minor_gap_from_source_weights (u₀ u₁ v ρ₀ ρ₁ margin q : ℝ)
    (hzero : margin ≤ u₀ - v) (hone : u₁ ≤ v - 1 / 2)
    (hrho : ρ₀ - ρ₁ = 1) (hscale : q + 1 / 2 ≤ margin) :
    q ≤ (u₀ - ρ₀) - (u₁ - ρ₁) := by
  linarith

/-- Exact numerical thresholds for the odd-sector Gram comparison.
The defect bound uses the archive's two diagonal terms, while the
ramified share is the product over the word-prime places. -/
theorem odd_gram_threshold (Γ C₀ x T : ℝ) (f : ℕ)
    (hΓ : 0 < Γ) (hscale : 12 * C₀ ≤ Γ) (hx : x ≤ 1 / 48)
    (hT : 1 < T) (hplaces : 8 * (f : ℝ) ≤ T - 1) :
    (3 / 2 : ℝ) * C₀ / Γ + 3 * x < (1 - 1 / (T - 1)) ^ f / 2 := by
  let z : ℝ := 1 / (T - 1)
  have hden : 0 < T - 1 := sub_pos.mpr hT
  have hz : 0 ≤ z := div_nonneg zero_le_one hden.le
  have hsmall : (f : ℝ) * z ≤ 1 / 8 := by
    dsimp [z]
    rw [mul_one_div, div_le_iff₀ hden]
    linarith
  have hbern : 1 - (f : ℝ) * z ≤ (1 - z) ^ f := by
    cases f with
    | zero => simp
    | succ n =>
      have hf : (1 : ℝ) ≤ (n.succ : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hz1 : -2 ≤ -z := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hf) hz]
      simpa [sub_eq_add_neg] using (one_add_mul_le_pow hz1 n.succ)
  have hscale' : (3 / 2 : ℝ) * C₀ / Γ ≤ 1 / 8 := by
    rw [div_le_iff₀ hΓ]
    linarith
  change (3 / 2 : ℝ) * C₀ / Γ + 3 * x < (1 - z) ^ f / 2
  linarith

/-- Compare with a unit-mass reference using the same extremal readout.
The physical mass is retained, but the Frobenius degree is an exact factor
of the endpoint even for unit mass. -/
theorem unit_reference_endpoint_top_ratio {R : Type*} [CommRing R]
    (a b w mass spectators : R) (q : ℕ) (hq : 0 < q) :
    let endpoint := C (mass * spectators) *
      (((C (b + w * a) + C a * X : R[X]) ^ q) -
        ((C (b - w * a) + C a * X : R[X]) ^ q))
    let reference := C (2 * w) * (C (spectators * a) *
      ((C b + C a * X : R[X]) ^ (q - 1)))
    endpoint.coeff (q - 1) = ((q : R) * mass) * reference.coeff (q - 1) := by
  dsimp only
  have href := primitive_reference_recovers_extremal q q hq le_rfl a b spectators
  simp only [Nat.sub_self, pow_zero, mul_one] at href
  rw [signed_occurrence_endpoint_top a b w mass spectators q hq, coeff_C_mul, href]
  ring

/-- For a higher odd binomial term, dividing by its index cannot spend
all the powers of `p` contributed by the half-frame. For `p ≥ 5`, at
least one power remains after removing the formal Frobenius degree. -/
theorem higher_odd_term_halfFrame_gain (p j v : ℕ) (hp : 5 ≤ p) (hj : 3 ≤ j)
    (hdvd : p ^ v ∣ j) : v + 1 ≤ (j - 1) / 2 := by
  cases v with
  | zero => omega
  | succ n =>
    have hpowers : ∀ n : ℕ, 2 * (n + 1) + 3 ≤ p ^ (n + 1) := by
      intro n
      induction n with
      | zero => simpa using hp
      | succ n ih =>
        rw [show n.succ + 1 = (n + 1) + 1 by omega, pow_succ]
        calc
          2 * ((n + 1) + 1) + 3 ≤ 5 * (2 * (n + 1) + 3) := by omega
          _ ≤ p ^ (n + 1) * p := by
            rw [mul_comm 5]
            exact Nat.mul_le_mul ih hp
    have hbound := (hpowers n).trans (Nat.le_of_dvd (by omega : 0 < j) hdvd)
    omega

end Foundations.Substitutions.Dynamics.CongruenceRank
