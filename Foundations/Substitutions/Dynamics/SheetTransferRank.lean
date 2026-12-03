import Mathlib

/-!
# Sheet transfer: an `m`-sheet cover doubles the eventual rank mod `p`

`f` acts on the cover module `V`, `b` on the base module `W`.
`Q : V → W` folds the sheets and `P : W → V` puts a base vector on every
sheet. Both intertwine the actions, `Q` is onto, `P` is one-to-one, and
`Q ∘ P = m = 0` because the characteristic divides the number of sheets.
Then, for every `k`,

  `2 * finrank (range (b ^ k)) ≤ finrank (range (f ^ k))`.

This generalises Barge's Lemma 20 (Bull. SMF 143, 2015), which is the case
`m = p = 2` with a fixed-point-free involution and odd norm. No involution is
needed here, the number of sheets is arbitrary, and the odd-norm hypothesis
becomes `p ∤ g(0)` in `finrank_range_pow_ge_natDegree`.
-/

namespace SheetTransferRank

open Module LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem pow_intertwine_left (f : V →ₗ[K] V) (b : W →ₗ[K] W) (Q : V →ₗ[K] W)
    (hQf : Q ∘ₗ f = b ∘ₗ Q) (k : ℕ) (v : V) : Q ((f ^ k) v) = (b ^ k) (Q v) := by
  induction k generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
    exact congrArg (b ^ n) (LinearMap.congr_fun hQf v)

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem pow_intertwine_right (f : V →ₗ[K] V) (b : W →ₗ[K] W) (P : W →ₗ[K] V)
    (hPf : f ∘ₗ P = P ∘ₗ b) (k : ℕ) (w : W) : (f ^ k) (P w) = P ((b ^ k) w) := by
  induction k generalizing w with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply]
    rw [show f (P w) = P (b w) from LinearMap.congr_fun hPf w, ih]

omit [FiniteDimensional K W] in
/-- The transfer doubling: the eventual range of the cover action contains the
range of the base action twice, once as the quotient by the fold and once as
the folded-to-zero image of the diagonal. -/
theorem two_mul_finrank_range_pow_le (f : V →ₗ[K] V) (b : W →ₗ[K] W)
    (Q : V →ₗ[K] W) (P : W →ₗ[K] V) (hQ : Function.Surjective Q)
    (hP : Function.Injective P) (hQf : Q ∘ₗ f = b ∘ₗ Q) (hPf : f ∘ₗ P = P ∘ₗ b)
    (hQP : Q ∘ₗ P = 0) (k : ℕ) :
    2 * finrank K (range (b ^ k)) ≤ finrank K (range (f ^ k)) := by
  set E := range (f ^ k)
  set E₀ := range (b ^ k)
  let Q' : E →ₗ[K] W := Q.domRestrict E
  -- the fold maps E onto E₀
  have hrange : range Q' = E₀ := by
    rw [LinearMap.range_domRestrict]
    apply le_antisymm
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨Q v, (pow_intertwine_left f b Q hQf k v).symm⟩
    · rintro _ ⟨w, rfl⟩
      obtain ⟨v, rfl⟩ := hQ w
      exact ⟨(f ^ k) v, ⟨v, rfl⟩, pow_intertwine_left f b Q hQf k v⟩
  -- the diagonal maps E₀ injectively into the folded-to-zero part of E
  let D : E₀ →ₗ[K] LinearMap.ker Q' :=
    { toFun := fun w => ⟨⟨P w, by
          obtain ⟨u, hu⟩ := w.2
          refine ⟨P u, ?_⟩
          rw [pow_intertwine_right f b P hPf k u, hu]⟩, by
          change Q (P w) = 0
          exact LinearMap.congr_fun hQP _⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  have hD : Function.Injective D := by
    intro x y hxy
    apply Subtype.ext
    apply hP
    exact congrArg (fun z : LinearMap.ker Q' => ((z : E) : V)) hxy
  have hrn := LinearMap.finrank_range_add_finrank_ker Q'
  have hle := LinearMap.finrank_le_finrank_of_injective hD
  rw [hrange] at hrn
  omega

/-- The base action keeps every factor of its characteristic polynomial that
is prime to `X` in every power: if `g ∣ charpoly b` and `g(0) ≠ 0` then
`natDegree g ≤ finrank (range (b ^ k))`. -/
theorem finrank_range_pow_ge_natDegree (b : W →ₗ[K] W) {g : Polynomial K}
    (hg : g ∣ b.charpoly) (hg0 : g.coeff 0 ≠ 0) (k : ℕ) :
    g.natDegree ≤ finrank K (range (b ^ k)) := by
  -- ker (b^k) lies in the generalised 0-eigenspace
  have hker : LinearMap.ker (b ^ k) ≤ Module.End.maxGenEigenspace b 0 := by
    intro x hx
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨k, by simpa using hx⟩
  have hkerle : finrank K (LinearMap.ker (b ^ k)) ≤ b.charpoly.natTrailingDegree := by
    rw [← LinearMap.finrank_maxGenEigenspace_zero_eq]
    exact Submodule.finrank_mono hker
  have hrn := LinearMap.finrank_range_add_finrank_ker (b ^ k)
  -- g divides the part of charpoly prime to X
  set t := b.charpoly.natTrailingDegree
  obtain ⟨q, hq⟩ : Polynomial.X ^ t ∣ b.charpoly :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hmonic := b.charpoly_monic
  have hcop : IsCoprime g (Polynomial.X ^ t) := by
    apply IsCoprime.pow_right
    apply IsCoprime.symm
    rw [Polynomial.irreducible_X.coprime_iff_not_dvd, Polynomial.X_dvd_iff]
    exact hg0
  have hgq : g ∣ q := by
    have : g ∣ Polynomial.X ^ t * q := hq ▸ hg
    exact hcop.dvd_of_dvd_mul_left this
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
    exact hmonic.ne_zero hq
  have hdegq : q.natDegree + t = finrank K W := by
    have h1 := congrArg Polynomial.natDegree hq
    rw [LinearMap.charpoly_natDegree, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hq0,
      Polynomial.natDegree_X_pow] at h1
    omega
  have hgdeg : g.natDegree ≤ q.natDegree := Polynomial.natDegree_le_of_dvd hgq hq0
  omega

/-- Barge's Lemma 20 for any number of sheets, over a field. -/
theorem two_mul_natDegree_le (f : V →ₗ[K] V) (b : W →ₗ[K] W)
    (Q : V →ₗ[K] W) (P : W →ₗ[K] V) (hQ : Function.Surjective Q)
    (hP : Function.Injective P) (hQf : Q ∘ₗ f = b ∘ₗ Q) (hPf : f ∘ₗ P = P ∘ₗ b)
    (hQP : Q ∘ₗ P = 0) {g : Polynomial K} (hg : g ∣ b.charpoly) (hg0 : g.coeff 0 ≠ 0)
    (k : ℕ) : 2 * g.natDegree ≤ finrank K (range (f ^ k)) :=
  (Nat.mul_le_mul_left 2 (finrank_range_pow_ge_natDegree b hg hg0 k)).trans
    (two_mul_finrank_range_pow_le f b Q P hQ hP hQf hPf hQP k)

/-! ## From `ZMod p` to `ℚ` -/

/-- Integer vectors that are independent mod `p` are independent over `ℚ`:
clear denominators, divide by the gcd, and reduce mod `p`. -/
theorem linearIndependent_rat_of_zmod {ι n : Type*} [Fintype ι] (p : ℕ) [Fact p.Prime]
    (v : ι → n → ℤ)
    (h : LinearIndependent (ZMod p) (fun i r => ((v i r : ℤ) : ZMod p))) :
    LinearIndependent ℚ (fun i r => ((v i r : ℤ) : ℚ)) := by
  classical
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc
  set d : ℕ := ∏ j, (c j).den with hd_def
  have hd : (d : ℚ) ≠ 0 := by
    have : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (c j).den_nz
    exact_mod_cast this
  let a : ι → ℤ := fun i => (c i).num * ∏ j ∈ Finset.univ.erase i, ((c j).den : ℤ)
  have ha : ∀ i, (a i : ℚ) = c i * d := by
    intro i
    simp only [a, hd_def]
    push_cast
    rw [← Finset.mul_prod_erase Finset.univ (fun j => ((c j).den : ℚ)) (Finset.mem_univ i),
      ← mul_assoc, Rat.mul_den_eq_num]
  have hrel : ∀ r, ∑ i, a i * v i r = 0 := by
    intro r
    have h1 := congrFun hc r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    apply Int.cast_injective (α := ℚ)
    push_cast
    simp_rw [ha]
    calc ∑ i, c i * d * (v i r : ℚ) = d * ∑ i, c i * (v i r : ℚ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h1, mul_zero]
  have hazero : ∀ i, a i = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨b, hb, hg1⟩ := Finset.extract_gcd a (Finset.univ_nonempty_iff.mpr ⟨i₀⟩)
    have hG : Finset.univ.gcd a ≠ 0 := by
      intro hG
      exact hi₀ (Finset.gcd_eq_zero_iff.mp hG i₀ (Finset.mem_univ _))
    have hrelb : ∀ r, ∑ i, b i * v i r = 0 := by
      intro r
      have h2 := hrel r
      simp_rw [hb _ (Finset.mem_univ _), mul_assoc] at h2
      rw [← Finset.mul_sum] at h2
      exact (mul_eq_zero.mp h2).resolve_left hG
    have hmod := h (fun i => (b i : ZMod p)) (by
      ext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have := congrArg (fun z : ℤ => (z : ZMod p)) (hrelb r)
      push_cast at this
      exact this)
    have hdvd : ∀ i ∈ Finset.univ, (p : ℤ) ∣ b i := fun i _ =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hmod i)
    have hp1 : (p : ℤ) ∣ 1 := hg1 ▸ Finset.dvd_gcd hdvd
    have : (p : ℤ) ∣ 1 := hp1
    have hp := (Fact.out : p.Prime)
    have : p ∣ 1 := by exact_mod_cast this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  intro i
  have := ha i
  rw [hazero i, Int.cast_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_right hd

/-- The rank of an integer matrix can only drop under reduction mod `p`. -/
theorem rank_zmod_le_rank_rat {m n : Type*} [Fintype m] [Fintype n] (p : ℕ) [Fact p.Prime]
    (A : Matrix m n ℤ) :
    (A.map (Int.castRingHom (ZMod p))).rank ≤ (A.map (Int.castRingHom ℚ)).rank := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  obtain ⟨κ, a, ha, hspan, hli⟩ :=
    exists_linearIndependent' (ZMod p) (A.map (Int.castRingHom (ZMod p))).col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  rw [← hspan, finrank_span_eq_card hli]
  let w : κ → m → ℤ := fun i r => A r (a i)
  have hq : LinearIndependent ℚ (fun i r => ((w i r : ℤ) : ℚ)) :=
    linearIndependent_rat_of_zmod p w (by
      have heq : (fun i r => ((w i r : ℤ) : ZMod p)) = (A.map (Int.castRingHom (ZMod p))).col ∘ a := by
        ext i r; rfl
      rw [heq]; exact hli)
  rw [← finrank_span_eq_card hq]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨a i, by ext r; simp [w, Matrix.col]⟩

/-! ## The integer theorem: an `m`-sheet cover over a base carrying `g` -/

/-- **Sheet transfer rank.** Integer cover and base matrices `M₁`, `M₀`, a fold
`Q` with a section `R`, a diagonal `P` with a retraction `L`, both
intertwining, and `Q P = m`. If a prime `p` divides `m`, and `g ∣ charpoly M₀`
is monic with `p ∤ g(0)`, then every power of `M₁` has rational rank at least
`2 · deg g`. -/
theorem two_mul_natDegree_le_rank {a₀ a₁ : Type*} [Fintype a₀] [Fintype a₁]
    [DecidableEq a₀] [DecidableEq a₁]
    (M₁ : Matrix a₁ a₁ ℤ) (M₀ : Matrix a₀ a₀ ℤ) (Q : Matrix a₀ a₁ ℤ) (P : Matrix a₁ a₀ ℤ)
    (R : Matrix a₁ a₀ ℤ) (L : Matrix a₀ a₁ ℤ) (hQR : Q * R = 1) (hLP : L * P = 1)
    (hQM : Q * M₁ = M₀ * Q) (hMP : M₁ * P = P * M₀) (m : ℤ) (hQP : Q * P = m • 1)
    (p : ℕ) [Fact p.Prime] (hpm : (p : ℤ) ∣ m)
    {g : Polynomial ℤ} (hgm : g.Monic) (hg : g ∣ M₀.charpoly) (hg0 : ¬ (p : ℤ) ∣ g.coeff 0)
    (k : ℕ) : 2 * g.natDegree ≤ ((M₁ ^ k).map (Int.castRingHom ℚ)).rank := by
  set φ := Int.castRingHom (ZMod p)
  have hφm : φ m = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpm
  have hmain := two_mul_natDegree_le (K := ZMod p)
    (Matrix.toLin' (M₁.map φ)) (Matrix.toLin' (M₀.map φ))
    (Matrix.toLin' (Q.map φ)) (Matrix.toLin' (P.map φ))
    (by
      intro w
      refine ⟨Matrix.toLin' (R.map φ) w, ?_⟩
      rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← Matrix.map_mul, hQR, Matrix.map_one _ (map_zero φ) (map_one φ),
        Matrix.toLin'_one]
      rfl)
    (by
      intro x y hxy
      have := congrArg (Matrix.toLin' (L.map φ)) hxy
      rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← Matrix.map_mul, hLP,
        Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.toLin'_one] at this)
    (by rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Matrix.map_mul, ← Matrix.map_mul, hQM])
    (by rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Matrix.map_mul, ← Matrix.map_mul, hMP])
    (by
      rw [← Matrix.toLin'_mul, ← Matrix.map_mul, hQP]
      have hz : (m • (1 : Matrix a₀ a₀ ℤ)).map φ = 0 := by
        ext x i
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, map_mul]
        rw [hφm, zero_mul]
      rw [hz, map_zero])
    (g := g.map φ)
    (by rw [Matrix.charpoly_toLin', Matrix.charpoly_map]; exact Polynomial.map_dvd φ hg)
    (by
      rw [Polynomial.coeff_map]
      intro h0
      exact hg0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0))
    k
  rw [hgm.natDegree_map] at hmain
  refine hmain.trans (le_of_eq_of_le ?_ (rank_zmod_le_rank_rat p (M₁ ^ k)))
  rw [← Matrix.toLin'_pow, Matrix.map_pow]
  rfl

#print axioms two_mul_natDegree_le_rank

end SheetTransferRank
