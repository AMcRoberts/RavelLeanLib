import Foundations.Substitutions.Dynamics.SupportGeometry
import Foundations.Substitutions.Dynamics.GhostMoment

/-!
# The ghost-height derivative of the boundary identity

For a functional `ψ` with `ψ M = 0` (a ghost charge), weight every start of a letter in a word by
its `ψ`-height. The height-weighted chain `hchain ψ u D` satisfies the `ψ`-derivative of
`bd_chain` (`height_bd_chain`):

`∑ₐ ψₐ • mon eₐ · chain u D a + ∑ₐ (mon eₐ - 1) · hchain ψ u D a
   = ψ(D + ab u) • mon (D + ab u) - ψ(D) • mon D`.

Through the integral Perron projection of a `SplitData` (`projLau`, `mon v ↦ mon (P v)`) and with
`u = σ(b)`, `D = 0`, the right side dies (`ψ M = 0`). This gives the row identity
`ghostRow_vecMul_add`:

`z₀ ᵥ* A_P + w ᵥ* A_H = 0`, with `z₀ a = ψ a • mon (P eₐ)`, `w a = mon (P eₐ) - 1`,
`A_P = projSubLau`, and `A_H a b = projLau (hchain ψ (σ b) 0 a)`.

Consequence (`det_projSubLau_eq_zero_of_height_transfer`): if some integral Laurent matrix `Δ`
transfers the heights, `w ᵥ* A_H = (w ᵥ* Δ) ᵥ* A_P`, then `z₀ + w ᵥ* Δ` is a nonzero left null
vector of `A_P` (its augmentation is `ψ`), so `det A_P = 0` and there is no real trap
(`trapFree_of_height_transfer`). All letter counts, all `q(0) ≠ 0`, no unit or irreducibility
assumption. The letter-level coboundary `det_projSubLau_eq_zero_of_height_coboundary` is the
diagonal case `Δ = diag c` (`height_transfer_of_coboundary`).
-/

namespace PisotSpec.HeightDerivative

open Matrix Subst Polynomial PisotSpec PisotSpec.SplitSlow PisotSpec.SupportGeometry
open NonunitReturnSeparation OrderedSourceRefinement TileChains SlowSpan
open UnmatchedDecay RecurrentLoops LongLoops NoRealTrap

variable {n : ℕ}

/-- Height-weighted chain of a word started at `D`: the start of each letter carries its
`ψ`-height `ψ ⬝ᵥ (start)`. -/
noncomputable def hchain (ψ : Fin n → ℤ) : List (Fin n) → (Fin n → ℤ) → (Fin n → Lau n)
  | [], _ => 0
  | a::u, D => Pi.single a ((ψ ⬝ᵥ D) • mon D) + hchain ψ u (D + Pi.single a 1)

/-- **The `ψ`-derivative of `bd_chain`.** -/
theorem height_bd_chain (ψ : Fin n → ℤ) (u : List (Fin n)) (D : Fin n → ℤ) :
    ∑ a, ψ a • (mon (Pi.single a 1) * chain u D a) +
      ∑ a, (mon (Pi.single a 1) - 1) * hchain ψ u D a =
    (ψ ⬝ᵥ (D + ab u)) • mon (D + ab u) - (ψ ⬝ᵥ D) • mon D := by
  induction u generalizing D with
  | nil => simp [chain, hchain, ab_nil]
  | cons b u ih =>
    have e1 : ∀ a, chain (b :: u) D a =
        (Pi.single b (mon D) : Fin n → Lau n) a + chain u (D + Pi.single b 1) a := fun a => by
      simp [chain]
    have e2 : ∀ a, hchain ψ (b :: u) D a =
        (Pi.single b ((ψ ⬝ᵥ D) • mon D) : Fin n → Lau n) a + hchain ψ u (D + Pi.single b 1) a :=
      fun a => by simp [hchain]
    simp_rw [e1, e2, mul_add, smul_add, Finset.sum_add_distrib]
    have s1 : ∑ a, ψ a • (mon (Pi.single a 1) * (Pi.single b (mon D) : Fin n → Lau n) a) =
        ψ b • mon (D + Pi.single b 1) := by
      rw [Finset.sum_eq_single b]
      · rw [Pi.single_eq_same, mon_mul, add_comm]
      · intro a _ h; rw [Pi.single_eq_of_ne h, mul_zero, smul_zero]
      · simp
    have s2 : ∑ a, (mon (Pi.single a 1) - 1) *
          (Pi.single b ((ψ ⬝ᵥ D) • mon D) : Fin n → Lau n) a =
        (ψ ⬝ᵥ D) • mon (D + Pi.single b 1) - (ψ ⬝ᵥ D) • mon D := by
      rw [Finset.sum_eq_single b]
      · rw [Pi.single_eq_same, mul_smul_comm, sub_mul, mon_mul, one_mul, add_comm (Pi.single b 1) D,
          smul_sub]
      · intro a _ h; rw [Pi.single_eq_of_ne h, mul_zero]
      · simp
    have hd : ψ ⬝ᵥ (D + Pi.single b 1) = ψ ⬝ᵥ D + ψ b := by
      rw [dotProduct_add, dotProduct_single, mul_one]
    have ih' := ih (D + Pi.single b 1)
    rw [hd, add_smul] at ih'
    rw [s1, s2, ab_cons, show D + (Pi.single b 1 + ab u) = D + Pi.single b 1 + ab u by abel]
    calc ψ b • mon (D + Pi.single b 1) +
          ∑ a, ψ a • (mon (Pi.single a 1) * chain u (D + Pi.single b 1) a) +
        ((ψ ⬝ᵥ D) • mon (D + Pi.single b 1) - (ψ ⬝ᵥ D) • mon D +
          ∑ a, (mon (Pi.single a 1) - 1) * hchain ψ u (D + Pi.single b 1) a)
        = (∑ a, ψ a • (mon (Pi.single a 1) * chain u (D + Pi.single b 1) a) +
            ∑ a, (mon (Pi.single a 1) - 1) * hchain ψ u (D + Pi.single b 1) a) +
          ((ψ ⬝ᵥ D) • mon (D + Pi.single b 1) + ψ b • mon (D + Pi.single b 1)) -
          (ψ ⬝ᵥ D) • mon D := by abel
      _ = _ := by rw [ih']; abel

/-- `height_bd_chain` through any ring endomorphism of `Lau n`. -/
theorem height_bd_chain_map (f : Lau n →+* Lau n) (ψ : Fin n → ℤ) (u : List (Fin n))
    (D : Fin n → ℤ) :
    ∑ a, ψ a • (f (mon (Pi.single a 1)) * f (chain u D a)) +
      ∑ a, (f (mon (Pi.single a 1)) - 1) * f (hchain ψ u D a) =
    (ψ ⬝ᵥ (D + ab u)) • f (mon (D + ab u)) - (ψ ⬝ᵥ D) • f (mon D) := by
  have h := congrArg f (height_bd_chain ψ u D)
  simpa only [map_add, map_sum, map_zsmul, map_mul, map_sub, map_one] using h

/-- **Height-weighted projected substitution matrix** `A_H a b = projLau (hchain ψ (σ b) 0 a)`. -/
noncomputable def projHSubLau {sigma : Subst n} (Dsp : SplitData sigma) (ψ : Fin n → ℤ) :
    Matrix (Fin n) (Fin n) (Lau n) :=
  fun a b => Dsp.projLau (hchain ψ (sigma.iter 1 b) 0 a)

/-- The ghost row `z₀ a = ψ a • mon (P eₐ)`. -/
noncomputable def ghostRow {sigma : Subst n} (Dsp : SplitData sigma) (ψ : Fin n → ℤ) :
    Fin n → Lau n :=
  fun a => ψ a • Dsp.projLau (mon (Pi.single a 1))

/-- The projected boundary row `w a = mon (P eₐ) - 1`. -/
noncomputable def bdRow {sigma : Subst n} (Dsp : SplitData sigma) : Fin n → Lau n :=
  fun a => Dsp.projLau (mon (Pi.single a 1)) - 1

theorem ab_iter_one (sigma : Subst n) (b : Fin n) :
    ab (sigma.iter 1 b) = sigma.mat *ᵥ Pi.single b 1 := by
  have h := OrderedResidueSupport.ab_flatMap_iter sigma 1 [b]
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ab_cons, ab_nil, add_zero,
    pow_one] using h

/-- **The ghost-height row identity** `z₀ ᵥ* A_P + w ᵥ* A_H = 0`, for every ghost charge
`ψ M = 0` and every `SplitData`. -/
theorem ghostRow_vecMul_add {sigma : Subst n} (Dsp : SplitData sigma) {ψ : Fin n → ℤ}
    (ψM : ψ ᵥ* sigma.mat = 0) :
    ghostRow Dsp ψ ᵥ* projSubLau Dsp + bdRow Dsp ᵥ* projHSubLau Dsp ψ = 0 := by
  funext b
  have h := height_bd_chain_map Dsp.projLau ψ (sigma.iter 1 b) 0
  have h0 : ψ ⬝ᵥ ab (sigma.iter 1 b) = 0 := by
    rw [ab_iter_one]
    have hb := congrFun ψM b
    simpa [Matrix.vecMul, dotProduct, Matrix.mulVec_single_one] using hb
  rw [zero_add, h0, dotProduct_zero, zero_smul, zero_smul, sub_zero] at h
  simp only [Pi.add_apply, Matrix.vecMul, dotProduct, ghostRow, bdRow, projSubLau, projHSubLau,
    subLau, Pi.zero_apply, smul_mul_assoc]
  exact h

/-- The augmentation `Lau n → ℤ`, `mon v ↦ 1`. -/
noncomputable def aug : Lau n →+* ℤ :=
  (AddMonoidAlgebra.lift ℤ ℤ (Fin n → ℤ) 1).toRingHom

theorem aug_mon (v : Fin n → ℤ) : aug (mon v : Lau n) = 1 := by
  simp [aug, mon, AddMonoidAlgebra.lift_single]

/-- **Height transfer forces `det A_P = 0`.** If an integral Laurent matrix `Δ` satisfies
`w ᵥ* A_H = (w ᵥ* Δ) ᵥ* A_P`, then `z₀ + w ᵥ* Δ` is a left null vector of `A_P` whose
augmentation is `ψ ≠ 0`. -/
theorem det_projSubLau_eq_zero_of_height_transfer {sigma : Subst n} (Dsp : SplitData sigma)
    {ψ : Fin n → ℤ} (hψ : ψ ≠ 0) (ψM : ψ ᵥ* sigma.mat = 0) (Δ : Matrix (Fin n) (Fin n) (Lau n))
    (transfer : bdRow Dsp ᵥ* projHSubLau Dsp ψ = (bdRow Dsp ᵥ* Δ) ᵥ* projSubLau Dsp) :
    (projSubLau Dsp).det = 0 := by
  set y : Fin n → Lau n := ghostRow Dsp ψ + bdRow Dsp ᵥ* Δ with hy
  have hnull : y ᵥ* projSubLau Dsp = 0 := by
    rw [hy, Matrix.add_vecMul, ← transfer]
    exact ghostRow_vecMul_add Dsp ψM
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, ψ a₀ ≠ 0 := Function.ne_iff.mp hψ
  have hya : y a₀ ≠ 0 := by
    intro h0
    have h := congrArg aug h0
    have hw : ∀ c, aug (bdRow Dsp c) = 0 := fun c => by
      simp [bdRow, SplitData.projLau_mon, aug_mon]
    rw [hy] at h
    simp only [Pi.add_apply, ghostRow, Matrix.vecMul, dotProduct, map_add, map_zsmul, map_sum,
      map_mul, hw, zero_mul, Finset.sum_const_zero, add_zero, SplitData.projLau_mon, aug_mon,
      smul_eq_mul, mul_one, map_zero] at h
    exact ha₀ h
  have hmulT : (projSubLau Dsp)ᵀ *ᵥ y = 0 := by rw [Matrix.mulVec_transpose]; exact hnull
  have hdet_smul : (projSubLau Dsp)ᵀ.det • y = 0 := by
    calc (projSubLau Dsp)ᵀ.det • y = ((projSubLau Dsp)ᵀ.det • 1) *ᵥ y := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = ((projSubLau Dsp)ᵀ.adjugate * (projSubLau Dsp)ᵀ) *ᵥ y := by rw [Matrix.adjugate_mul]
      _ = (projSubLau Dsp)ᵀ.adjugate *ᵥ ((projSubLau Dsp)ᵀ *ᵥ y) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmulT, Matrix.mulVec_zero]
  have ha0 := congrFun hdet_smul a₀
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha0
  rw [← Matrix.det_transpose]
  exact (mul_eq_zero.mp ha0).resolve_right hya

/-- **No real trap under a height transfer** (`charpoly M = X q`, `q(0) ≠ 0`, every `p ≥ 1`). -/
theorem trapFree_of_height_transfer {p : ℕ} (hp : 1 ≤ p) {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    {ψ : Fin (p + 1) → ℤ} (hψ : ψ ≠ 0) (ψM : ψ ᵥ* sigma.mat = 0)
    (Δ : Matrix (Fin (p + 1)) (Fin (p + 1)) (Lau (p + 1)))
    (transfer : bdRow Dsp ᵥ* projHSubLau Dsp ψ = (bdRow Dsp ᵥ* Δ) ᵥ* projSubLau Dsp) :
    TrapFree sigma beta ell :=
  no_real_trap_of_projSubLau_det_eq_zero hp pisot lengths Dsp hpq hq0
    (det_projSubLau_eq_zero_of_height_transfer Dsp hψ ψM Δ transfer)

/-- Under a letter-level height coboundary the height-weighted chain is the letter-weighted chain. -/
theorem hchain_of_coboundary (ψ c : Fin n → ℤ) (w : List (Fin n)) (D : Fin n → ℤ)
    (hcob : ∀ (t : ℕ) (ht : t < w.length), ψ ⬝ᵥ (D + ab (w.take t)) = c (w[t])) (a : Fin n) :
    hchain ψ w D a = c a • chain w D a := by
  induction w generalizing D with
  | nil => simp [hchain, chain]
  | cons b u ih =>
    have hc0 : ψ ⬝ᵥ D = c b := by
      have h := hcob 0 (by simp)
      simpa [ab_nil] using h
    have hu : ∀ (t : ℕ) (ht : t < u.length),
        ψ ⬝ᵥ ((D + Pi.single b 1) + ab (u.take t)) = c (u[t]) := by
      intro t ht
      have h := hcob (t + 1) (by simp; omega)
      have hcut : ab ((b :: u).take (t + 1)) = Pi.single b 1 + ab (u.take t) := by
        simp [ab_cons]
      rw [hcut, ← add_assoc] at h
      exact h
    simp only [hchain, chain, Pi.add_apply, smul_add, ih (D + Pi.single b 1) hu, hc0]
    congr 1
    by_cases hab : a = b
    · subst hab; simp
    · simp [Pi.single_eq_of_ne hab]

/-- **The letter-level coboundary is the diagonal height transfer**: if the `ψ`-height of every
start in every `σ(j)` depends only on its letter (`c`), then `Δ = diag c` transfers. -/
theorem height_transfer_of_coboundary {sigma : Subst n} (Dsp : SplitData sigma) (ψ c : Fin n → ℤ)
    (hcob : ∀ (j : Fin n) (t : ℕ) (ht : t < (sigma.iter 1 j).length),
      ψ ⬝ᵥ ab ((sigma.iter 1 j).take t) = c ((sigma.iter 1 j)[t])) :
    bdRow Dsp ᵥ* projHSubLau Dsp ψ =
      (bdRow Dsp ᵥ* Matrix.diagonal (fun a => (c a : Lau n))) ᵥ* projSubLau Dsp := by
  have hdiag : bdRow Dsp ᵥ* Matrix.diagonal (fun a => (c a : Lau n)) =
      fun a => bdRow Dsp a * (c a : Lau n) := funext fun x => Matrix.vecMul_diagonal _ _ x
  rw [hdiag]
  funext b
  simp only [Matrix.vecMul, dotProduct, projHSubLau, projSubLau, subLau]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hchain_of_coboundary ψ c (sigma.iter 1 b) 0 (fun t ht => by rw [zero_add]; exact hcob b t ht),
    map_zsmul, zsmul_eq_mul, ← mul_assoc]

/-! ## Projected cycles and their ghost count

A chain `Γ` is a *projected cycle* when its boundary dies under the Perron projection,
`projLau (bd Γ) = bdRow ⬝ᵥ projChain Γ = 0`. The kernel of `projLau` is spanned by the ghost
binomials `mon ((1 - P) v) - 1` (`sub_projLau_eq`), so a projected cycle is a ghost path and
`GhostMoment.trapFree_of_slow_ghost_paths` applies. For `k = 1` this gives trap freedom from a
single slow projected cycle whose ghost count `aug (z₀ ⬝ᵥ projChain Γ)` is nonzero
(`trapFree_of_slow_projected_cycle`). The ghost row identity shows that inflated chains never have
a ghost count (`aug_ghostRow_dotProduct_mulVec`). -/

/-- `f - projLau f` is a combination of ghost binomials `mon ((1 - P) v) - 1`. -/
theorem sub_projLau_eq {sigma : Subst n} (Dsp : SplitData sigma) (f : Lau n) :
    f - Dsp.projLau f = ∑ v ∈ f.coeff.support,
      (mon ((1 - Dsp.P) *ᵥ v) - 1) * (f.coeff v • mon (Dsp.P *ᵥ v)) := by
  conv_lhs => rw [expand f]
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hv : (1 - Dsp.P) *ᵥ v + Dsp.P *ᵥ v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  rw [Dsp.projLau_single, mul_smul_comm, sub_mul, one_mul, mon_mul, hv, smul_sub]
  simp only [mon, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- **The kernel of the Perron projection is the ghost ideal.** -/
theorem exists_ghost_decomp {sigma : Subst n} (Dsp : SplitData sigma) (f : Lau n)
    (hf : Dsp.projLau f = 0) :
    ∃ (s : Finset (Fin n → ℤ)) (h : (Fin n → ℤ) → Lau n),
      (∀ g ∈ s, (sigma.mat ^ n) *ᵥ g = 0) ∧ f = ∑ g ∈ s, (mon g - 1) * h g := by
  classical
  refine ⟨f.coeff.support.image fun v => (1 - Dsp.P) *ᵥ v,
    fun g => ∑ v ∈ f.coeff.support with (1 - Dsp.P) *ᵥ v = g, f.coeff v • mon (Dsp.P *ᵥ v),
    ?_, ?_⟩
  · intro g hg
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hg
    rw [Matrix.mulVec_mulVec, Dsp.ghost, Matrix.zero_mulVec]
  · have e := sub_projLau_eq Dsp f
    rw [hf, sub_zero] at e
    conv_lhs => rw [e]
    rw [← Finset.sum_fiberwise_of_maps_to (s := f.coeff.support)
      (t := f.coeff.support.image fun v => (1 - Dsp.P) *ᵥ v) (g := fun v => (1 - Dsp.P) *ᵥ v)
      (fun v hv => Finset.mem_image_of_mem _ hv)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [(Finset.mem_filter.mp hv).2]

theorem projLau_bd {sigma : Subst n} (Dsp : SplitData sigma) (Γ : Fin n → Lau n) :
    Dsp.projLau (bd Γ) = bdRow Dsp ⬝ᵥ Dsp.projChain Γ := by
  simp only [bd, map_sum, map_mul, map_sub, map_one, dotProduct, bdRow, SplitData.projChain]

theorem aug_projLau {sigma : Subst n} (Dsp : SplitData sigma) (f : Lau n) :
    aug (Dsp.projLau f) = aug f := by
  conv_lhs => rw [expand f]
  conv_rhs => rw [expand f]
  simp only [map_sum, SplitData.projLau_single]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [aug]

theorem ev_one_eq_aug (f : Lau n) : ev (fun _ => 1) f = (aug f : ℝ) := by
  conv_lhs => rw [expand f]
  conv_rhs => rw [expand f]
  rw [ev_sum, map_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ev_single]
  simp [aug]

/-- **The ghost count is the augmentation of the ghost row**: `aug (z₀ ⬝ᵥ projChain Γ)` is the
`ψ`-weighted net tile count of `Γ`. -/
theorem aug_ghostRow_dotProduct {sigma : Subst n} (Dsp : SplitData sigma) (ψ : Fin n → ℤ)
    (Γ : Fin n → Lau n) :
    ((aug (ghostRow Dsp ψ ⬝ᵥ Dsp.projChain Γ) : ℤ) : ℝ) =
      ∑ b, (ψ b : ℝ) * ev (fun _ => 1) (Γ b) := by
  simp only [dotProduct, ghostRow, SplitData.projChain, map_sum, smul_mul_assoc, map_zsmul,
    map_mul, aug_projLau, aug_mon, one_mul, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    ev_one_eq_aug]

/-- **Inflated chains carry no ghost count**: `aug (z₀ ⬝ᵥ (A_P *ᵥ X)) = 0` for every `X`. -/
theorem aug_ghostRow_dotProduct_mulVec {sigma : Subst n} (Dsp : SplitData sigma)
    {ψ : Fin n → ℤ} (ψM : ψ ᵥ* sigma.mat = 0) (X : Fin n → Lau n) :
    aug (ghostRow Dsp ψ ⬝ᵥ (projSubLau Dsp *ᵥ X)) = 0 := by
  have h := ghostRow_vecMul_add Dsp ψM
  rw [Matrix.dotProduct_mulVec, eq_neg_of_add_eq_zero_left h, neg_dotProduct, map_neg,
    neg_eq_zero]
  simp only [dotProduct, Matrix.vecMul, map_sum, map_mul, bdRow, map_sub, map_one,
    SplitData.projLau_mon, aug_mon, sub_self, zero_mul, Finset.sum_const_zero]

/-- **Trap freedom from slow projected cycles** (any letter count, any singular order). -/
theorem trapFree_of_slow_projected_cycles {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma)
    (seen : ∀ ν : Fin n → ℝ, (∀ D, observedLength ν ((sigma.mat ^ n) *ᵥ D) = 0) →
      (∀ Γ : Fin n → Lau n, bdRow Dsp ⬝ᵥ Dsp.projChain Γ = 0 → Slow sigma ell Γ →
        ∑ b, ν b * ev (fun _ => 1) (Γ b) = 0) →
      ∃ c : ℝ, ν = c • ell) :
    TrapFree sigma beta ell :=
  GhostMoment.trapFree_of_slow_ghost_paths pisot lengths fun ν hν kill =>
    seen ν hν fun Γ hΓ slow => by
      rw [← projLau_bd] at hΓ
      obtain ⟨s, h, hs, e⟩ := exists_ghost_decomp Dsp (bd Γ) hΓ
      exact kill Γ s h hs e slow

/-- An integral left null vector of `M` is a multiple of the split ghost row `ψZ`. -/
theorem eq_smul_psiZ {sigma : Subst n} (Dsp : SplitData sigma) {G₀ ψZ : Fin n → ℤ}
    (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ) {ψ : Fin n → ℤ} (ψM : ψ ᵥ* sigma.mat = 0) :
    ψ = (ψ ⬝ᵥ G₀) • ψZ := by
  have hn : ψ ᵥ* sigma.mat ^ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · funext i; exact absurd i.2 (by omega)
    · have e : sigma.mat ^ n = sigma.mat * sigma.mat ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e, ← Matrix.vecMul_vecMul, ψM, Matrix.zero_vecMul]
  have hP : ψ ᵥ* Dsp.P = 0 := by
    have h1 : Dsp.N • (ψ ᵥ* Dsp.P) = 0 := by
      rw [← Matrix.vecMul_smul, Dsp.perron, ← Matrix.vecMul_vecMul, hn, Matrix.zero_vecMul]
    funext i
    have h2 := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
    exact (mul_eq_zero.mp h2).resolve_left Dsp.N0
  have h3 : ψ = ψ ᵥ* (1 - Dsp.P) := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, hP, sub_zero]
  conv_lhs => rw [h3]
  rw [hQ, Matrix.vecMul_vecMulVec]

/-- **`k = 1`: one slow projected cycle with nonzero ghost count gives trap freedom.**
`charpoly M = X q`, `q(0) ≠ 0`, any letter count, any `q(0)`, no unit or irreducibility
assumption: if `Γ` is slow, `bdRow ⬝ᵥ projChain Γ = 0`, and `aug (z₀ ⬝ᵥ projChain Γ) ≠ 0` for some
integral `ψ` with `ψ M = 0`, there is no real trap. -/
theorem trapFree_of_slow_projected_cycle {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    {ψ : Fin n → ℤ} (ψM : ψ ᵥ* sigma.mat = 0) (Γ : Fin n → Lau n)
    (closed : bdRow Dsp ⬝ᵥ Dsp.projChain Γ = 0) (slow : Slow sigma ell Γ)
    (count : aug (ghostRow Dsp ψ ⬝ᵥ Dsp.projChain Γ) ≠ 0) :
    TrapFree sigma beta ell := by
  have det : sigma.mat.det = 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hpq, Polynomial.coeff_X_mul_zero, mul_zero]
  refine trapFree_of_slow_projected_cycles pisot lengths Dsp fun ν hν kill => ⟨0, ?_⟩
  obtain ⟨G₀, ψZ, c, hQ, -, -, -, hνc⟩ := split_outer_of_k_eq_one Dsp hpq hq0 det ν hν
  have hψ := eq_smul_psiZ Dsp hQ ψM
  have hk := kill Γ closed slow
  have hcount := aug_ghostRow_dotProduct Dsp ψ Γ
  set S : ℝ := ∑ b, (ψZ b : ℝ) * ev (fun _ => 1) (Γ b) with hS
  have hψS : ∑ b, (ψ b : ℝ) * ev (fun _ => 1) (Γ b) = ((ψ ⬝ᵥ G₀ : ℤ) : ℝ) * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    conv_lhs => rw [hψ]
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
    ring
  have hνS : ∑ b, ν b * ev (fun _ => 1) (Γ b) = c * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hνc]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hS0 : S ≠ 0 := by
    intro h0
    apply count
    have : ((aug (ghostRow Dsp ψ ⬝ᵥ Dsp.projChain Γ) : ℤ) : ℝ) = 0 := by
      rw [hcount, hψS, h0, mul_zero]
    exact_mod_cast this
  have hc : c = 0 := by
    rw [hνS] at hk
    exact (mul_eq_zero.mp hk).resolve_right hS0
  rw [hνc, hc, zero_smul, zero_smul]

/-- **The height transfer in reverse**: multiplying the ghost row identity by `adj A_P`,
`det A_P • z₀ = -(w ᵥ* (A_H * adj A_P))`. The rational transfer `Δ = A_H adj(A_P) / det A_P`
always exists, and it reproduces `-z₀` exactly. -/
theorem det_smul_ghostRow {sigma : Subst n} (Dsp : SplitData sigma) {ψ : Fin n → ℤ}
    (ψM : ψ ᵥ* sigma.mat = 0) :
    (projSubLau Dsp).det • ghostRow Dsp ψ =
      -(bdRow Dsp ᵥ* (projHSubLau Dsp ψ * (projSubLau Dsp).adjugate)) := by
  have h2 : ghostRow Dsp ψ ᵥ* projSubLau Dsp = -(bdRow Dsp ᵥ* projHSubLau Dsp ψ) :=
    eq_neg_of_add_eq_zero_left (ghostRow_vecMul_add Dsp ψM)
  calc (projSubLau Dsp).det • ghostRow Dsp ψ
        = ghostRow Dsp ψ ᵥ* ((projSubLau Dsp).det • (1 : Matrix (Fin n) (Fin n) (Lau n))) := by
          rw [Matrix.vecMul_smul, Matrix.vecMul_one]
    _ = ghostRow Dsp ψ ᵥ* (projSubLau Dsp * (projSubLau Dsp).adjugate) := by
          rw [Matrix.mul_adjugate]
    _ = (ghostRow Dsp ψ ᵥ* projSubLau Dsp) ᵥ* (projSubLau Dsp).adjugate := by
          rw [Matrix.vecMul_vecMul]
    _ = _ := by rw [h2, Matrix.neg_vecMul, Matrix.vecMul_vecMul]

/-- A row `η` with `aug η = m₀ ψ` (the reversed trap row) pairs with every chain as `m₀` times
the ghost count: `aug (η ⬝ᵥ Y) = m₀ · aug (z₀ ⬝ᵥ Y)`. -/
theorem aug_dotProduct_eq_mul_ghost {sigma : Subst n} (Dsp : SplitData sigma) {ψ : Fin n → ℤ}
    {m₀ : ℤ} (η : Fin n → Lau n) (hη : ∀ a, aug (η a) = m₀ * ψ a) (Y : Fin n → Lau n) :
    aug (η ⬝ᵥ Y) = m₀ * aug (ghostRow Dsp ψ ⬝ᵥ Y) := by
  simp only [dotProduct, ghostRow, map_sum, map_mul, smul_mul_assoc, map_zsmul,
    SplitData.projLau_mon, aug_mon, one_mul, smul_eq_mul, hη, Finset.mul_sum, mul_assoc]

/-- **Why the reversed image is invalid**: a reversed trap row (`aug η = m₀ ψ`) must vanish on
the slow projected cycles, so one slow projected cycle with nonzero ghost count forces `m₀ = 0`. -/
theorem m₀_eq_zero_of_ghost_count {sigma : Subst n} (Dsp : SplitData sigma) {ψ : Fin n → ℤ}
    {m₀ : ℤ} (η : Fin n → Lau n) (hη : ∀ a, aug (η a) = m₀ * ψ a) (Y : Fin n → Lau n)
    (kill : η ⬝ᵥ Y = 0) (count : aug (ghostRow Dsp ψ ⬝ᵥ Y) ≠ 0) : m₀ = 0 := by
  have h := aug_dotProduct_eq_mul_ghost Dsp η hη Y
  rw [kill, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right count

end PisotSpec.HeightDerivative
