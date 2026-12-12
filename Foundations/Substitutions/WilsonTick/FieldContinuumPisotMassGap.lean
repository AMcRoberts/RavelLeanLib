import ChallengeSpec
import Foundations.Substitutions.WilsonTick.FieldContinuumSingletonCaps
import Foundations.Substitutions.Model.NativeMass
import Foundations.Substitutions.YangMills.SpectralFromDecay
import Foundations.Substitutions.YangMills.GaugeTagged
import Foundations.Substitutions.Dynamics.SadicDynamicsB
import Foundations.Substitutions.Dynamics.SadicDegreeOne
import Foundations.Substitutions.Dynamics.SadicNoTrapPC
import Foundations.Substitutions.WilsonTick.OAILorentzBoost
import Foundations.Substitutions.WilsonTick.OAISpectralSemigroup

/-! Transfer of the Pisot Conjecture mass gap (`PisotMassGap.lean` / `NativeMass.lean`)
to Wilson continuum covariance decay (`FieldContinuumPlacedDecay.lean`) and spectral/continuum
mass gap positivity (`SpectralFromDecay.lean`). -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Topology YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open Foundations.Substitutions.Model
open Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Model.NativeMass
open Foundations.Substitutions.YangMills
open scoped symmDiff

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

/-- Fixed-rate contraction (`κ = exp (-1) < 1`) on placed chart-cap blocks:
from `pisot_chart_caps_iterated_decay`, there exist uniform `(M, depth, δ)` and an explicit
block count `R₀` (uniform in `m, n, N, β ≥ 1`) after which the survivor mass is `≤ exp (-1)`. -/
theorem pisot_placed_decay_contraction_rate
    (σ : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly σ.mat.charpoly lambda)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover))
    (L J : Type*) [Fintype L] [Fintype J] (capSize : ℕ)
    (ε debit : ℝ) (ε0 : 0 < ε) (debit0 : 0 < debit) :
    ∃ (M R₀ depth : ℕ) (δ : ℝ), 0 < M ∧ 0 < R₀ ∧ 0 < δ ∧
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (o : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N o (pisotRefinedCoverEdges σ m E)
        ∃ (B : Finset (PinnedLink N a n)) (F : HeldShellForest B),
          let H := F.frameSupport
          let U := F.onFrameSupport.frame
          NativeChartSurvivorBudget H Chart U (debit * lambda ^ m) ∧
          ∀ (cuts : ℕ → Fin M → Finset (PinnedLink N a n))
            (_ports : ∀ r j, L ≃ ↥(nativeCutReadSupport (cuts r j)))
            (_faces : ∀ r j, J ≃ ↥(pinnedCutInteractions (cuts r j))),
            (∀ r j, cuts r j ⊆ Chart \ H) →
            (∀ r j, (cuts r j).card ≤ capSize) →
            (∀ r i j, i < j → ∀ x ∈ cuts r i, ∀ y ∈ cuts r j, x.1.val + 1 < y.1.val) →
            (∀ r₁ r₂, r₁ < r₂ → ∀ i k, ∀ x ∈ cuts r₁ i, ∀ y ∈ cuts r₂ k, x.1.val + 1 < y.1.val) →
            ∀ {β : ℝ}, 1 ≤ β →
              let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
              ∃ D : ℕ → Finset (PinnedLink N a n),
                (∀ r, D r = ∅ ∨ ∃ i j : Fin M, i < j ∧ D r = cuts r i ∆ cuts r j) ∧
                (∫ z, stageSurvivor β H U D R₀ z ∂μ) ≤ Real.exp (-1) := by
  classical
  have η0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  obtain ⟨M, depth, δ, M0, δ0, decay⟩ := pisot_chart_caps_iterated_decay σ pisot irr lengths a E
    L J capSize (Real.exp (-1)) ε debit η0 ε0 debit0
  let pay := δ * Real.exp (-(2 * (Fintype.card J : ℝ) * ε))
  have pay0 : 0 < pay := mul_pos δ0 (Real.exp_pos _)
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (1 / pay)
  have R₀_pos : 0 < R₀ := by
    by_contra! h
    have h0 : R₀ = 0 := Nat.eq_zero_of_le_zero h
    rw [h0] at hR₀
    simp only [Nat.cast_zero] at hR₀
    have : 0 < 1 / pay := div_pos zero_lt_one pay0
    linarith
  refine ⟨M, R₀, depth, δ, M0, R₀_pos, δ0, fun m hm margin => ?_⟩
  obtain ⟨o, limit, native⟩ := decay m hm margin
  refine ⟨o, limit, fun n N hn hN inside => ?_⟩
  intro Chart
  obtain ⟨B, F, budget, step⟩ := native n N hn hN inside
  refine ⟨B, F, budget, fun cuts ports faces sub card apart seq β β1 => ?_⟩
  obtain ⟨D, hD, bound⟩ := step cuts ports faces sub card apart seq β1 R₀
  refine ⟨D, hD, bound.trans (max_le le_rfl ?_)⟩
  have h1 : 1 < (R₀ : ℝ) * pay := (div_lt_iff₀ pay0).mp hR₀
  have h2 : 1 - (R₀ : ℝ) * pay ≤ 0 := sub_nonpos.mpr h1.le
  exact h2.trans η0.le

/-- Macro-step contraction: if `T` is self-adjoint and its `M₀`-step iterates
`T ^ (M₀ * k)` decay as `C * κ^k` (`0 < κ < 1`), then a single step `T` contracts
by `κ ^ (1 / M₀) = Real.exp (- (-Real.log κ / M₀)) < 1`, giving a positive
spectral mass gap `m_gap = -Real.log κ / M₀ > 0`. -/
theorem contraction_of_macro_step_decay
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (sa : IsSelfAdjoint T)
    {M₀ : ℕ} (hM₀ : 0 < M₀) {κ C : ℝ} (κ0 : 0 < κ) (κ1 : κ < 1) {f : H}
    (decay : ∀ k : ℕ, ‖(T ^ (M₀ * k)) f‖ ≤ C * κ ^ k) :
    0 < -Real.log κ / (M₀ : ℝ) ∧
    ‖T f‖ ≤ Real.exp (-(-Real.log κ / (M₀ : ℝ))) * ‖f‖ := by
  have m_pos : 0 < -Real.log κ / (M₀ : ℝ) := by
    have hlog : Real.log κ < 0 := Real.log_neg κ0 κ1
    have hMpos : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀
    exact div_pos (neg_pos.mpr hlog) hMpos
  refine ⟨m_pos, ?_⟩
  have saM : IsSelfAdjoint (T ^ M₀) := sa.pow M₀
  have decayM : ∀ k : ℕ, ‖((T ^ M₀) ^ k) f‖ ≤ C * κ ^ k := by
    intro k
    rw [← pow_mul]
    exact decay k
  have oneMacro : ‖(T ^ M₀) f‖ ≤ κ * ‖f‖ :=
    contraction_of_decay saM κ0.le decayM
  by_cases hf0 : ‖f‖ = 0
  · have hf : f = 0 := norm_eq_zero.mp hf0
    simp [hf]
  have fpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
  let r := ‖T f‖ / ‖f‖
  have r0 : 0 ≤ r := div_nonneg (norm_nonneg _) fpos.le
  have pow_lower (k : ℕ) : r ^ k * ‖f‖ ≤ ‖(T ^ k) f‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have grow : r * ‖(T ^ k) f‖ ≤ ‖(T ^ (k + 1)) f‖ := by
        by_cases hk0 : ‖(T ^ k) f‖ = 0
        · rw [hk0, mul_zero]
          exact norm_nonneg _
        -- by induction using step_convex, ‖T^(j+1) f‖ / ‖T^j f‖ is nondecreasing
        have mono : ∀ j : ℕ, ‖(T ^ j) f‖ ≠ 0 →
            r * ‖(T ^ j) f‖ ≤ ‖(T ^ (j + 1)) f‖ := by
          intro j
          induction j with
          | zero =>
            intro _
            rw [pow_zero, pow_one]
            change r * ‖(1 : H →L[ℂ] H) f‖ ≤ ‖T f‖
            have h1 : (1 : H →L[ℂ] H) f = f := rfl
            rw [h1]
            simp only [r, div_mul_cancel₀ _ fpos.ne', le_refl]
          | succ j ihj =>
            intro hj1
            have hj0 : ‖(T ^ j) f‖ ≠ 0 := by
              intro h0
              have e : (T ^ (j + 1)) f = T ((T ^ j) f) := by rw [pow_succ']; rfl
              rw [e, norm_eq_zero.mp h0, map_zero, norm_zero] at hj1
              exact hj1 rfl
            have prev := ihj hj0
            have sc := step_convex sa f j
            have hstep : ‖(T ^ (j + 1)) f‖ * (r * ‖(T ^ (j + 1)) f‖) ≤
                ‖(T ^ (j + 1)) f‖ * ‖(T ^ (j + 2)) f‖ := by
              have b := mul_le_mul_of_nonneg_right prev (norm_nonneg ((T ^ (j + 2)) f))
              have d := mul_le_mul_of_nonneg_left sc r0
              nlinarith
            exact le_of_mul_le_mul_left hstep (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hj1))
        exact mono k hk0
      calc r ^ (k + 1) * ‖f‖ = r * (r ^ k * ‖f‖) := by ring
        _ ≤ r * ‖(T ^ k) f‖ := mul_le_mul_of_nonneg_left ih r0
        _ ≤ ‖(T ^ (k + 1)) f‖ := grow
  have rM : r ^ M₀ ≤ κ := by
    have h1 : r ^ M₀ * ‖f‖ ≤ κ * ‖f‖ := (pow_lower M₀).trans oneMacro
    exact le_of_mul_le_mul_right h1 fpos
  have r_le : r ≤ κ ^ ((M₀ : ℝ)⁻¹) := by
    have hMpos : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀
    calc r = (r ^ M₀) ^ ((M₀ : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast r M₀, ← Real.rpow_mul r0,
            mul_inv_cancel₀ hMpos.ne', Real.rpow_one]
      _ ≤ κ ^ ((M₀ : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg r0 _) rM (inv_nonneg.mpr hMpos.le)
  have exp_eq : Real.exp (-(-Real.log κ / (M₀ : ℝ))) = κ ^ ((M₀ : ℝ)⁻¹) := by
    rw [neg_div, neg_neg, div_eq_mul_inv, Real.rpow_def_of_pos κ0]
  rw [exp_eq]
  simpa only [r, div_le_iff₀ fpos] using r_le

/-- Contraction by `exp (-1)` on the closure of the decaying subspace, and the limit form of an
exponential bound at rate `1 / T_step`, via `SpectralFromDecay`. -/
theorem wilson_decaying_closure_contraction_and_limit
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (sa : IsSelfAdjoint T)
    {T_step : ℝ} (hT : 0 < T_step) :
    let m_gap : ℝ := 1 / T_step
    0 < m_gap ∧
    (∀ (K : Set H), K ⊆ closure (decaying T (Real.exp (-1)) : Set H) →
      ∀ f ∈ K, ‖T f‖ ≤ Real.exp (-1) * ‖f‖) ∧
    (∀ {t a b : ℝ} {start finish steps : ℕ → ℝ},
      Tendsto steps atTop (𝓝 t) →
      Tendsto start atTop (𝓝 a) →
      Tendsto finish atTop (𝓝 b) →
      (∀ k, finish k ≤ Real.exp (-m_gap * steps k) * start k) →
      b ≤ Real.exp (-m_gap * t) * a) := by
  intro m_gap
  refine ⟨div_pos zero_lt_one hT, ?_, ?_⟩
  · intro K dense f hf
    exact gap_of_dense sa (Real.exp_pos (-1)).le K dense f hf
  · intro t a b start finish steps hs h₀ h₁ gap
    exact continuum_gap hs h₀ h₁ gap

/-- Packet transfer gap (`NativeMass.massGap_pos`), tagged transfer gap
(`GaugeTagged.pisot_tagged_gap`) and the cap-row Wilson covariance bound for a 4-letter Pisot
substitution. The gaps are those of the substitution transfer packet, not a Yang–Mills mass gap
(see `OAIMassGapEquivalence` for that target). -/
theorem pisot_to_packet_gap_and_covariance_bound
    (σ : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly σ.mat.charpoly lambda)
    (det : σ.mat.det ≠ 0)
    (lengths : σ.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover))
    (L J : Type*) [Fintype L] [Fintype J] (capSize : ℕ)
    (ε debit : ℝ) (ε0 : 0 < ε) (debit0 : 0 < debit)
    :
    letI := nodeFintype pisot det lengths
    letI := Classical.decEq (Node σ lambda ell)
    (∃ _ : Nonempty (packet pisot det lengths).NC,
      0 < massGap (packet pisot det lengths) ∧
      0 < (packet pisot det lengths).neutralGroundEnergy ∧
      (∃ ρ : ℝ, 0 ≤ ρ ∧ 0 < lambda - ρ)) ∧
    (∃ gap : ℝ, 0 < gap ∧
      ∀ {E_hilb : Type*} [NormedAddCommGroup E_hilb] [NormedSpace ℂ E_hilb]
        (link : (packet pisot det lengths).NC → (packet pisot det lengths).NC → E_hilb →L[ℂ] E_hilb),
        (∀ s e v, ‖link s e v‖ ≤ ‖v‖) → ∀ f : (packet pisot det lengths).NC → E_hilb,
          gap * (∑ s, ‖f s‖ ^ 2) ≤
            ∑ s, ‖f s - taggedTransfer (packet pisot det lengths).ncKernel link () f s‖ ^ 2) ∧
    (∃ (M depth : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (origin : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N origin (pisotRefinedCoverEdges σ m E)
        ∃ (S : Finset (PinnedLink N a n)) (F : HeldShellForest S),
          let H := F.frameSupport
          ∀ (_hn : 2 ≤ n.val) (_direction : Flat a)
            (s u : Fin (N+1)) (Src D : Finset (Tile a n))
            (_srcChart : ∀ e ∈ Src, (e.1 e.2 - 0).val + 1 < n.val)
            (_endChart : ∀ e ∈ D, (e.1 e.2 - 0).val + 1 < n.val)
            (_recordSrc : ∀ e ∈ Src, let c := refinedWilsonCoreRoute σ m origin 0 n (s,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (_recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute σ m origin 0 n (u,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (f g : Leaf SUtwo a n → ℝ) (_fb : BM f) (_gb : BM g)
            {Df Dg : ℝ} (_Df0 : 0 ≤ Df) (_Dg0 : 0 ≤ Dg)
            (_fosc : ∀ X Y, |f X-f Y| ≤ Df) (_gosc : ∀ X Y, |g X-g Y| ≤ Dg)
            (_fLocal : ∀ X Y, (∀ e ∈ Src, X e = Y e) → f X = f Y)
            (_gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
            (_fInv : ∀ c X, f (repaint a X c) = f X)
            (_gInv : ∀ c X, g (repaint a X c) = g X),
            let Target := refinedWilsonSliceCoreSupport σ m origin 0 n N u D
            let Source := refinedWilsonSliceCoreSupport σ m origin 0 n N s Src
            ∀ (groups layers t_min : ℕ) (first stop : ℕ → ℕ)
              (dates : ℕ → Fin M → ℕ)
              (caps : ℕ → Fin M → Finset (PinnedLink N a n))
              (_ports : ∀ g j, L ≃ ↥(nativeCutReadSupport (caps g j)))
              (_faces : ∀ g j, J ≃ ↥(pinnedCutInteractions (caps g j))),
              (∀ v ∈ Target, t_min ≤ v.1.val) →
              (∀ r ∈ Target, layers < r.1.val ∧ r.1.val+layers < N) →
              (∀ l ∈ Source, ∀ r ∈ Target, l.1.val+layers < r.1.val) →
              (∀ g < groups, first g ≤ stop g ∧ stop g ≤ layers) →
              (∀ g, g + 1 < groups → stop g ≤ first (g + 1)) →
              (∀ g < groups, ∀ j, 0 < dates g j ∧ dates g j + first g < t_min ∧ t_min ≤ dates g j + stop g) →
              (∀ g < groups, ∀ i j, i < j → dates g i + 1 < dates g j) →
              (∀ g < groups, ∀ j v, v ∈ caps g j → v.1.val = dates g j) →
              (∀ g < groups, ∀ j, caps g j ⊆ Chart \ H) →
              (∀ g < groups, ∀ j, (caps g j).card ≤ capSize) →
              (∀ g < groups, ∀ i j : Fin M, i < j →
                ∀ k, first g ≤ k → k < stop g →
                  (caps g i ∆ caps g j) ∆ nativeFreeLayerCut H Target k ⊆ Chart \ H) →
              (∀ g₁ g₂ k₁ k₂, g₁ < groups → g₂ < groups → g₁ ≠ g₂ →
                first g₁ ≤ k₁ → k₁ < stop g₁ → first g₂ ≤ k₂ → k₂ < stop g₂ →
                ∀ i₁ j₁ i₂ j₂ : Fin M, i₁ < j₁ → i₂ < j₂ →
                  Disjoint ((caps g₁ i₁ ∆ caps g₁ j₁) ∆ nativeFreeLayerCut H Target k₁)
                    ((caps g₂ i₂ ∆ caps g₂ j₂) ∆ nativeFreeLayerCut H Target k₂)) →
              (∀ g < groups, ∀ j e, (Fin.last N, e) ∉ caps g j) →
              (∀ k < layers, ∀ e : Tile a n, (Fin.last N, e) ∉ pinnedContourLayers Target k) →
              1 + debit * lambda^m ≤ δ * (groups : ℝ) + Real.exp (-1) →
              ∀ {β : ℝ}, 1 ≤ β →
                |refinedWilsonCovariance β σ m origin 0 n N s u f g| ≤ (Df*Dg)/2 * Real.exp (-1)) := by
  let _ := nodeFintype pisot det lengths
  let _ := Classical.decEq (Node σ lambda ell)
  have irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly) :=
    PisotSpec.Resolution.rational_irreducible det pisot
  have size4 : (2 : ℕ) ≤ 4 := by decide
  obtain ⟨ne, hgap⟩ := massGap_pos pisot det lengths size4
  obtain ⟨ρ, hρ0, hρgap, _⟩ := transfer_gap pisot det lengths
  have hE := ground_energy_pos pisot det lengths
  have η0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hcov := pisot_target_cap_row_blocks_covariance_bound σ pisot irr lengths a E
    L J capSize (Real.exp (-1)) ε debit η0 ε0 debit0
  exact ⟨⟨ne, hgap, hE, ρ, hρ0, hρgap⟩,
    ⟨_, hE, fun link contract f => native_tagged_gap _ (access pisot det lengths) link contract f⟩,
    hcov⟩

/-- S-adic lift of `pisot_to_packet_gap_and_covariance_bound` to any member of a compatible family. -/
theorem sadic_to_packet_gap_and_covariance_bound
    (F : PisotSpec.SadicCommonMatrix.CompatibleSubstFamily 4)
    (s_idx : F.ι) (det : (F.subst s_idx).mat.det ≠ 0)
    (a : Axis) (E : Finset (Edge Cover))
    (L J : Type*) [Fintype L] [Fintype J] (capSize : ℕ)
    (ε debit : ℝ) (ε0 : 0 < ε) (debit0 : 0 < debit)
    :
    let σ := F.subst s_idx
    have pisot' : PisotSpec.IsPisotPoly σ.mat.charpoly F.beta := by
      rw [F.same_mat s_idx]; exact F.pisot
    letI := nodeFintype pisot' det (F.lengths s_idx)
    letI := Classical.decEq (Node σ F.beta F.ell)
    (∃ _ : Nonempty (packet pisot' det (F.lengths s_idx)).NC,
      0 < massGap (packet pisot' det (F.lengths s_idx)) ∧
      0 < (packet pisot' det (F.lengths s_idx)).neutralGroundEnergy ∧
      (∃ ρ : ℝ, 0 ≤ ρ ∧ 0 < F.beta - ρ)) ∧
    (∃ gap : ℝ, 0 < gap ∧
      ∀ {E_hilb : Type*} [NormedAddCommGroup E_hilb] [NormedSpace ℂ E_hilb]
        (link : (packet pisot' det (F.lengths s_idx)).NC → (packet pisot' det (F.lengths s_idx)).NC → E_hilb →L[ℂ] E_hilb),
        (∀ s e v, ‖link s e v‖ ≤ ‖v‖) → ∀ f : (packet pisot' det (F.lengths s_idx)).NC → E_hilb,
          gap * (∑ s, ‖f s‖ ^ 2) ≤
            ∑ s, ‖f s - taggedTransfer (packet pisot' det (F.lengths s_idx)).ncKernel link () f s‖ ^ 2) ∧
    (∃ (M depth : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (origin : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N origin (pisotRefinedCoverEdges σ m E)
        ∃ (S : Finset (PinnedLink N a n)) (H_forest : HeldShellForest S),
          let H := H_forest.frameSupport
          ∀ (_hn : 2 ≤ n.val) (_direction : Flat a)
            (s u : Fin (N+1)) (Src D : Finset (Tile a n))
            (_srcChart : ∀ e ∈ Src, (e.1 e.2 - 0).val + 1 < n.val)
            (_endChart : ∀ e ∈ D, (e.1 e.2 - 0).val + 1 < n.val)
            (_recordSrc : ∀ e ∈ Src, let c := refinedWilsonCoreRoute σ m origin 0 n (s,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (_recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute σ m origin 0 n (u,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (f g : Leaf SUtwo a n → ℝ) (_fb : BM f) (_gb : BM g)
            {Df Dg : ℝ} (_Df0 : 0 ≤ Df) (_Dg0 : 0 ≤ Dg)
            (_fosc : ∀ X Y, |f X-f Y| ≤ Df) (_gosc : ∀ X Y, |g X-g Y| ≤ Dg)
            (_fLocal : ∀ X Y, (∀ e ∈ Src, X e = Y e) → f X = f Y)
            (_gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
            (_fInv : ∀ c X, f (repaint a X c) = f X)
            (_gInv : ∀ c X, g (repaint a X c) = g X),
            let Target := refinedWilsonSliceCoreSupport σ m origin 0 n N u D
            let Source := refinedWilsonSliceCoreSupport σ m origin 0 n N s Src
            ∀ (groups layers t_min : ℕ) (first stop : ℕ → ℕ)
              (dates : ℕ → Fin M → ℕ)
              (caps : ℕ → Fin M → Finset (PinnedLink N a n))
              (_ports : ∀ g j, L ≃ ↥(nativeCutReadSupport (caps g j)))
              (_faces : ∀ g j, J ≃ ↥(pinnedCutInteractions (caps g j))),
              (∀ v ∈ Target, t_min ≤ v.1.val) →
              (∀ r ∈ Target, layers < r.1.val ∧ r.1.val+layers < N) →
              (∀ l ∈ Source, ∀ r ∈ Target, l.1.val+layers < r.1.val) →
              (∀ g < groups, first g ≤ stop g ∧ stop g ≤ layers) →
              (∀ g, g + 1 < groups → stop g ≤ first (g + 1)) →
              (∀ g < groups, ∀ j, 0 < dates g j ∧ dates g j + first g < t_min ∧ t_min ≤ dates g j + stop g) →
              (∀ g < groups, ∀ i j, i < j → dates g i + 1 < dates g j) →
              (∀ g < groups, ∀ j v, v ∈ caps g j → v.1.val = dates g j) →
              (∀ g < groups, ∀ j, caps g j ⊆ Chart \ H) →
              (∀ g < groups, ∀ j, (caps g j).card ≤ capSize) →
              (∀ g < groups, ∀ i j : Fin M, i < j →
                ∀ k, first g ≤ k → k < stop g →
                  (caps g i ∆ caps g j) ∆ nativeFreeLayerCut H Target k ⊆ Chart \ H) →
              (∀ g₁ g₂ k₁ k₂, g₁ < groups → g₂ < groups → g₁ ≠ g₂ →
                first g₁ ≤ k₁ → k₁ < stop g₁ → first g₂ ≤ k₂ → k₂ < stop g₂ →
                ∀ i₁ j₁ i₂ j₂ : Fin M, i₁ < j₁ → i₂ < j₂ →
                  Disjoint ((caps g₁ i₁ ∆ caps g₁ j₁) ∆ nativeFreeLayerCut H Target k₁)
                    ((caps g₂ i₂ ∆ caps g₂ j₂) ∆ nativeFreeLayerCut H Target k₂)) →
              (∀ g < groups, ∀ j e, (Fin.last N, e) ∉ caps g j) →
              (∀ k < layers, ∀ e : Tile a n, (Fin.last N, e) ∉ pinnedContourLayers Target k) →
              1 + debit * F.beta^m ≤ δ * (groups : ℝ) + Real.exp (-1) →
              ∀ {β : ℝ}, 1 ≤ β →
                |refinedWilsonCovariance β σ m origin 0 n N s u f g| ≤ (Df*Dg)/2 * Real.exp (-1)) := by
  intro σ
  have pisot' : PisotSpec.IsPisotPoly σ.mat.charpoly F.beta := by
    rw [F.same_mat s_idx]; exact F.pisot
  exact pisot_to_packet_gap_and_covariance_bound σ pisot' det (F.lengths s_idx) a E L J capSize ε debit ε0 debit0

/-- 4D height-tiling and bounded-remainder schedule induced by Theorems A(1), B, and C
of `sadic_common_matrix_Rust_Claude.tex` on a placed chart `(Chart, H)` between `Source` and `Target`. -/
structure Sadic4DRowTilingWitness
    {a : Axis} {n : Side} {N : ℕ}
    (Chart H Target Source : Finset (PinnedLink N a n))
    (L J : Type*) [Fintype L] [Fintype J]
    (M capSize : ℕ) (beta : ℝ) (m : ℕ) (debit δ : ℝ) where
  groups : ℕ
  layers : ℕ
  t_min : ℕ
  first : ℕ → ℕ
  stop : ℕ → ℕ
  dates : ℕ → Fin M → ℕ
  caps : ℕ → Fin M → Finset (PinnedLink N a n)
  ports : ∀ g j, L ≃ ↥(nativeCutReadSupport (caps g j))
  faces : ∀ g j, J ≃ ↥(pinnedCutInteractions (caps g j))
  later : ∀ v ∈ Target, t_min ≤ v.1.val
  window : ∀ r ∈ Target, layers < r.1.val ∧ r.1.val + layers < N
  sep : ∀ l ∈ Source, ∀ r ∈ Target, l.1.val + layers < r.1.val
  rangeOK : ∀ g < groups, first g ≤ stop g ∧ stop g ≤ layers
  monoBlock : ∀ g, g + 1 < groups → stop g ≤ first (g + 1)
  datesOK : ∀ g < groups, ∀ j, 0 < dates g j ∧ dates g j + first g < t_min ∧ t_min ≤ dates g j + stop g
  spaced : ∀ g < groups, ∀ i j, i < j → dates g i + 1 < dates g j
  time : ∀ g < groups, ∀ j v, v ∈ caps g j → v.1.val = dates g j
  fit : ∀ g < groups, ∀ j, caps g j ⊆ Chart \ H
  cap : ∀ g < groups, ∀ j, (caps g j).card ≤ capSize
  rowsOK : ∀ g < groups, ∀ i j : Fin M, i < j →
    ∀ k, first g ≤ k → k < stop g →
      (caps g i ∆ caps g j) ∆ nativeFreeLayerCut H Target k ⊆ Chart \ H
  disjointRows : ∀ g₁ g₂ k₁ k₂, g₁ < groups → g₂ < groups → g₁ ≠ g₂ →
    first g₁ ≤ k₁ → k₁ < stop g₁ → first g₂ ≤ k₂ → k₂ < stop g₂ →
    ∀ i₁ j₁ i₂ j₂ : Fin M, i₁ < j₁ → i₂ < j₂ →
      Disjoint ((caps g₁ i₁ ∆ caps g₁ j₁) ∆ nativeFreeLayerCut H Target k₁)
        ((caps g₂ i₂ ∆ caps g₂ j₂) ∆ nativeFreeLayerCut H Target k₂)
  capTerm : ∀ g < groups, ∀ j e, (Fin.last N, e) ∉ caps g j
  layerTerm : ∀ k < layers, ∀ e : Tile a n, (Fin.last N, e) ∉ pinnedContourLayers Target k
  enoughGroups : 1 + debit * beta ^ m ≤ δ * (groups : ℝ) + Real.exp (-1)

/-- Packet gaps, plus the Wilson covariance contraction `≤ (Df*Dg)/2 * exp (-1)` *for every
`Sadic4DRowTilingWitness`*. Whether such witnesses exist has not been established, so the
covariance clause is conditional. -/
theorem sadic_4d_tiling_packet_gap_and_covariance_bound
    (F : PisotSpec.SadicCommonMatrix.CompatibleSubstFamily 4)
    (s_idx : F.ι) (det : (F.subst s_idx).mat.det ≠ 0)
    (a : Axis) (E : Finset (Edge Cover))
    (L J : Type*) [Fintype L] [Fintype J] (capSize : ℕ)
    (ε debit : ℝ) (ε0 : 0 < ε) (debit0 : 0 < debit)
    :
    let σ := F.subst s_idx
    have pisot' : PisotSpec.IsPisotPoly σ.mat.charpoly F.beta := by
      rw [F.same_mat s_idx]; exact F.pisot
    letI := nodeFintype pisot' det (F.lengths s_idx)
    letI := Classical.decEq (Node σ F.beta F.ell)
    (∃ _ : Nonempty (packet pisot' det (F.lengths s_idx)).NC,
      0 < massGap (packet pisot' det (F.lengths s_idx)) ∧
      0 < (packet pisot' det (F.lengths s_idx)).neutralGroundEnergy ∧
      (∃ ρ : ℝ, 0 ≤ ρ ∧ 0 < F.beta - ρ)) ∧
    (∃ gap : ℝ, 0 < gap ∧
      ∀ {E_hilb : Type*} [NormedAddCommGroup E_hilb] [NormedSpace ℂ E_hilb]
        (link : (packet pisot' det (F.lengths s_idx)).NC → (packet pisot' det (F.lengths s_idx)).NC → E_hilb →L[ℂ] E_hilb),
        (∀ s e v, ‖link s e v‖ ≤ ‖v‖) → ∀ f : (packet pisot' det (F.lengths s_idx)).NC → E_hilb,
          gap * (∑ s, ‖f s‖ ^ 2) ≤
            ∑ s, ‖f s - taggedTransfer (packet pisot' det (F.lengths s_idx)).ncKernel link () f s‖ ^ 2) ∧
    (∃ (M depth : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (origin : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N origin (pisotRefinedCoverEdges σ m E)
        ∃ (S : Finset (PinnedLink N a n)) (H_forest : HeldShellForest S),
          let H := H_forest.frameSupport
          ∀ (_hn : 2 ≤ n.val) (_direction : Flat a)
            (s u : Fin (N+1)) (Src D : Finset (Tile a n))
            (_srcChart : ∀ e ∈ Src, (e.1 e.2 - 0).val + 1 < n.val)
            (_endChart : ∀ e ∈ D, (e.1 e.2 - 0).val + 1 < n.val)
            (_recordSrc : ∀ e ∈ Src, let c := refinedWilsonCoreRoute σ m origin 0 n (s,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (_recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute σ m origin 0 n (u,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (f g : Leaf SUtwo a n → ℝ) (_fb : BM f) (_gb : BM g)
            {Df Dg : ℝ} (_Df0 : 0 ≤ Df) (_Dg0 : 0 ≤ Dg)
            (_fosc : ∀ X Y, |f X-f Y| ≤ Df) (_gosc : ∀ X Y, |g X-g Y| ≤ Dg)
            (_fLocal : ∀ X Y, (∀ e ∈ Src, X e = Y e) → f X = f Y)
            (_gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
            (_fInv : ∀ c X, f (repaint a X c) = f X)
            (_gInv : ∀ c X, g (repaint a X c) = g X),
            let Target := refinedWilsonSliceCoreSupport σ m origin 0 n N u D
            let Source := refinedWilsonSliceCoreSupport σ m origin 0 n N s Src
            Sadic4DRowTilingWitness Chart H Target Source L J M capSize F.beta m debit δ →
            ∀ {β : ℝ}, 1 ≤ β →
              |refinedWilsonCovariance β σ m origin 0 n N s u f g| ≤ (Df*Dg)/2 * Real.exp (-1)) := by
  intro σ pisot'
  obtain ⟨h1, h2, M, depth, δ, M0, δ0, hcov⟩ :=
    sadic_to_packet_gap_and_covariance_bound F s_idx det a E L J capSize ε debit ε0 debit0
  refine ⟨h1, h2, M, depth, δ, M0, δ0, fun m hm margin => ?_⟩
  obtain ⟨origin, limit, hnat⟩ := hcov m hm margin
  refine ⟨origin, limit, fun n N hn' hN inside => ?_⟩
  intro Chart
  obtain ⟨S, H_forest, hstep⟩ := hnat n N hn' hN inside
  refine ⟨S, H_forest, ?_⟩
  intro H hn direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb
    Df Dg Df0 Dg0 fosc gosc fLocal gLocal fInv gInv Target Source W β β1
  exact hstep hn direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb
    Df0 Dg0 fosc gosc fLocal gLocal fInv gInv W.groups W.layers W.t_min W.first W.stop
    W.dates W.caps W.ports W.faces W.later W.window W.sep W.rangeOK W.monoBlock W.datesOK
    W.spaced W.time W.fit W.cap W.rowsOK W.disjointRows W.capTerm W.layerTerm W.enoughGroups β1

/-- Non-vacuous cap-block witness (without `disjointRows`) using `pisot_target_cap_blocks_covariance_bound`,
yielding `|refinedWilsonCovariance| ≤ (Df*Dg)/2 * η` whenever the exterior straddler residue vanishes
or is absorbed into `η`. -/
structure Sadic4DCapBlockWitness
    {a : Axis} {n : Side} {N : ℕ}
    (Chart H Target Source : Finset (PinnedLink N a n))
    (L J : Type*) [Fintype L] [Fintype J]
    (M capSize : ℕ) (beta : ℝ) (m : ℕ) (debit δ η : ℝ) where
  groups : ℕ
  layers : ℕ
  t_min : ℕ
  first : ℕ → ℕ
  stop : ℕ → ℕ
  dates : ℕ → Fin M → ℕ
  caps : ℕ → Fin M → Finset (PinnedLink N a n)
  ports : ∀ g j, L ≃ ↥(nativeCutReadSupport (caps g j))
  faces : ∀ g j, J ≃ ↥(pinnedCutInteractions (caps g j))
  later : ∀ v ∈ Target, t_min ≤ v.1.val
  window : ∀ r ∈ Target, layers < r.1.val ∧ r.1.val + layers < N
  sep : ∀ l ∈ Source, ∀ r ∈ Target, l.1.val + layers < r.1.val
  rangeOK : ∀ g < groups, first g ≤ stop g ∧ stop g ≤ layers
  monoBlock : ∀ g, g + 1 < groups → stop g ≤ first (g + 1)
  datesOK : ∀ g < groups, ∀ j, 0 < dates g j ∧ dates g j + first g < t_min ∧ t_min ≤ dates g j + stop g
  spaced : ∀ g < groups, ∀ i j, i < j → dates g i + 1 < dates g j
  time : ∀ g < groups, ∀ j v, v ∈ caps g j → v.1.val = dates g j
  fit : ∀ g < groups, ∀ j, caps g j ⊆ Chart \ H
  cap : ∀ g < groups, ∀ j, (caps g j).card ≤ capSize
  capTerm : ∀ g < groups, ∀ j e, (Fin.last N, e) ∉ caps g j
  layerTerm : ∀ k < layers, ∀ e : Tile a n, (Fin.last N, e) ∉ pinnedContourLayers Target k
  exteriorQuiet : ∀ g < groups, ∀ i j : Fin M, i < j →
    ∀ k, first g ≤ k → k < stop g →
      pinnedCutInteractionsOffMatches (H ∪ (caps g i ∆ caps g j))
        ((caps g i ∆ caps g j) ∆ nativeFreeLayerCut H Target k) = ∅
  enoughGroups : 1 + debit * beta ^ m ≤ δ * (groups : ℝ) + η

/-- Packet gaps, plus the Wilson covariance bound from `pisot_target_cap_blocks_covariance_bound`
*for every `Sadic4DCapBlockWitness`*. Whether such witnesses exist (in particular their
`exteriorQuiet` field) has not been established, so the covariance clause is conditional. -/
theorem sadic_4d_cap_block_packet_gap_and_covariance_bound
    (F : PisotSpec.SadicCommonMatrix.CompatibleSubstFamily 4)
    (s_idx : F.ι) (det : (F.subst s_idx).mat.det ≠ 0)
    (a : Axis) (E : Finset (Edge Cover))
    (L J : Type*) [Fintype L] [Fintype J] (capSize : ℕ)
    (η ε debit : ℝ) (η0 : 0 < η) (ε0 : 0 < ε) (debit0 : 0 < debit)
    :
    let σ := F.subst s_idx
    have pisot' : PisotSpec.IsPisotPoly σ.mat.charpoly F.beta := by
      rw [F.same_mat s_idx]; exact F.pisot
    letI := nodeFintype pisot' det (F.lengths s_idx)
    letI := Classical.decEq (Node σ F.beta F.ell)
    (∃ _ : Nonempty (packet pisot' det (F.lengths s_idx)).NC,
      0 < massGap (packet pisot' det (F.lengths s_idx)) ∧
      0 < (packet pisot' det (F.lengths s_idx)).neutralGroundEnergy ∧
      (∃ ρ : ℝ, 0 ≤ ρ ∧ 0 < F.beta - ρ)) ∧
    (∃ gap : ℝ, 0 < gap ∧
      ∀ {E_hilb : Type*} [NormedAddCommGroup E_hilb] [NormedSpace ℂ E_hilb]
        (link : (packet pisot' det (F.lengths s_idx)).NC → (packet pisot' det (F.lengths s_idx)).NC → E_hilb →L[ℂ] E_hilb),
        (∀ s e v, ‖link s e v‖ ≤ ‖v‖) → ∀ f : (packet pisot' det (F.lengths s_idx)).NC → E_hilb,
          gap * (∑ s, ‖f s‖ ^ 2) ≤
            ∑ s, ‖f s - taggedTransfer (packet pisot' det (F.lengths s_idx)).ncKernel link () f s‖ ^ 2) ∧
    (∃ (M depth : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (origin : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N origin (pisotRefinedCoverEdges σ m E)
        ∃ (S : Finset (PinnedLink N a n)) (H_forest : HeldShellForest S),
          let H := H_forest.frameSupport
          ∀ (_hn : 2 ≤ n.val) (_direction : Flat a)
            (s u : Fin (N+1)) (Src D : Finset (Tile a n))
            (_srcChart : ∀ e ∈ Src, (e.1 e.2 - 0).val + 1 < n.val)
            (_endChart : ∀ e ∈ D, (e.1 e.2 - 0).val + 1 < n.val)
            (_recordSrc : ∀ e ∈ Src, let c := refinedWilsonCoreRoute σ m origin 0 n (s,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (_recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute σ m origin 0 n (u,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (f g : Leaf SUtwo a n → ℝ) (_fb : BM f) (_gb : BM g)
            {Df Dg : ℝ} (Df0 : 0 ≤ Df) (Dg0 : 0 ≤ Dg)
            (_fosc : ∀ X Y, |f X-f Y| ≤ Df) (_gosc : ∀ X Y, |g X-g Y| ≤ Dg)
            (_fLocal : ∀ X Y, (∀ e ∈ Src, X e = Y e) → f X = f Y)
            (_gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
            (_fInv : ∀ c X, f (repaint a X c) = f X)
            (_gInv : ∀ c X, g (repaint a X c) = g X),
            let Target := refinedWilsonSliceCoreSupport σ m origin 0 n N u D
            let Source := refinedWilsonSliceCoreSupport σ m origin 0 n N s Src
            Sadic4DCapBlockWitness Chart H Target Source L J M capSize F.beta m debit δ η →
            ∀ {β : ℝ}, 1 ≤ β →
              |refinedWilsonCovariance β σ m origin 0 n N s u f g| ≤ (Df*Dg)/2 * η) := by
  intro σ pisot'
  let _ := nodeFintype pisot' det (F.lengths s_idx)
  let _ := Classical.decEq (Node σ F.beta F.ell)
  have irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly) :=
    PisotSpec.Resolution.rational_irreducible det pisot'
  have size4 : (2 : ℕ) ≤ 4 := by decide
  obtain ⟨ne, hgap⟩ := massGap_pos pisot' det (F.lengths s_idx) size4
  obtain ⟨ρ, hρ0, hρgap, _⟩ := transfer_gap pisot' det (F.lengths s_idx)
  have hE := ground_energy_pos pisot' det (F.lengths s_idx)
  refine ⟨⟨ne, hgap, hE, ρ, hρ0, hρgap⟩,
    ⟨_, hE, fun link contract f => native_tagged_gap _ (access pisot' det (F.lengths s_idx)) link contract f⟩,
    ?_⟩
  obtain ⟨M, depth, δ, M0, δ0, hcov⟩ := pisot_target_cap_blocks_covariance_bound
    σ pisot' irr (F.lengths s_idx) a E L J capSize η ε debit η0 ε0 debit0
  refine ⟨M, depth, δ, M0, δ0, fun m hm margin => ?_⟩
  obtain ⟨origin, limit, hnat⟩ := hcov m hm margin
  refine ⟨origin, limit, fun n N hn' hN inside => ?_⟩
  intro Chart
  obtain ⟨S, H_forest, hstep⟩ := hnat n N hn' hN inside
  refine ⟨S, H_forest, ?_⟩
  intro H hn direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb
    Df Dg Df0 Dg0 fosc gosc fLocal gLocal fInv gInv Target Source W β β1
  rcases hstep hn direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb
    Df0 Dg0 fosc gosc fLocal gLocal fInv gInv W.groups W.layers W.t_min W.first W.stop
    W.dates W.caps W.ports W.faces W.later W.window W.sep W.rangeOK W.monoBlock W.datesOK
    W.spaced W.time W.fit W.cap W.capTerm W.layerTerm β1 with hle | ⟨last, P, hP, hbound⟩
  · exact hle
  · have hP_zero : ∀ g ∈ Finset.range W.groups, ∀ z,
        nativeFramedExteriorAction β H (P g) (P g ∆ nativeFreeLayerCut H Target (last g))
          H_forest.onFrameSupport.frame z = 0 := by
      intro g hg z
      have hg_lt : g < W.groups := Finset.mem_range.mp hg
      obtain ⟨hfg, hks, _, i, j, hij, hPeq⟩ := hP g hg_lt
      have hquiet := W.exteriorQuiet g hg_lt i j hij (last g) hfg hks
      simp only [nativeFramedExteriorAction, hPeq, hquiet, Finset.sum_empty]
    have hsum_zero : (∑ g ∈ Finset.range W.groups,
        ∫ z, nativeRepairSurvivor β H Target H_forest.onFrameSupport.frame (fun _ => 1) (last g) z *
          |nativeFramedExteriorAction β H (P g) (P g ∆ nativeFreeLayerCut H Target (last g))
            H_forest.onFrameSupport.frame z| ∂wilsonStationaryPairPathLaw (a := a) (n := n) β N) = 0 := by
      refine Finset.sum_eq_zero fun g hg => ?_
      simp [hP_zero g hg]
    rw [hsum_zero, add_zero] at hbound
    have hDfDg : 0 ≤ (Df * Dg) / 2 := div_nonneg (mul_nonneg Df0 Dg0) (by norm_num)
    have heta : 1 + debit * F.beta ^ m - δ * (W.groups : ℝ) ≤ η := by
      linarith [W.enoughGroups]
    exact hbound.trans (mul_le_mul_of_nonneg_left heta hDfDg)

/-- Strictly weaker singleton-chain cap witness: eliminates `L`, `J`, `capSize`,
`ports`, `faces`, `caps`, `dates`, `first`, `stop`, and block-schedule boilerplate
by packaging a single time-separated chain `l : Fin (groups * M) → PinnedLink N a n`
in `Chart \ H` and requiring `pinnedCutInteractionsOffMatches H (nativeFreeLayerCut H Target k) = ∅`. -/
structure Sadic4DSingletonChainWitness
    {a : Axis} {n : Side} {N : ℕ}
    (Chart H Target Source : Finset (PinnedLink N a n))
    (M : ℕ) (beta : ℝ) (m : ℕ) (debit δ η : ℝ) where
  groups : ℕ
  layers : ℕ
  t_min : ℕ
  hK0 : 0 < groups * M
  l : Fin (groups * M) → PinnedLink N a n
  later : ∀ v ∈ Target, t_min ≤ v.1.val
  window : ∀ r ∈ Target, layers < r.1.val ∧ r.1.val + layers < N
  sep : ∀ l ∈ Source, ∀ r ∈ Target, l.1.val + layers < r.1.val
  interior : ∀ k : Fin (groups * M), 0 < (l k).1.val ∧ (l k).1.val < N
  stepMem : ∀ k (hk : k + 1 < groups * M), (l ⟨k, by omega⟩).1.val + 1 < (l ⟨k + 1, hk⟩).1.val
  fit : ∀ k : Fin (groups * M), l k ∈ Chart \ H
  upperBound : (l ⟨groups * M - 1, Nat.sub_lt hK0 Nat.one_pos⟩).1.val < t_min
  lowerBound : t_min ≤ (l ⟨0, hK0⟩).1.val + layers
  layerTerm : ∀ k < layers, ∀ e : Tile a n, (Fin.last N, e) ∉ pinnedContourLayers Target k
  exteriorQuiet : ∀ k < layers, pinnedCutInteractionsOffMatches H (nativeFreeLayerCut H Target k) = ∅
  enoughGroups : 1 + debit * beta ^ m ≤ δ * (groups : ℝ) + η

/-- Packet gaps, plus the Wilson covariance bound from
`pisot_chain_singleton_caps_quiet_covariance_bound` *for every `Sadic4DSingletonChainWitness`*.
Vacuous for real observables: over a frame support, every such witness with at least two caps
has an empty target (`Sadic4DSingletonChainWitness.target_eq_empty`). -/
theorem sadic_4d_singleton_chain_packet_gap_and_covariance_bound
    (F : PisotSpec.SadicCommonMatrix.CompatibleSubstFamily 4)
    (s_idx : F.ι) (det : (F.subst s_idx).mat.det ≠ 0)
    (a : Axis) (E : Finset (Edge Cover))
    (η ε debit : ℝ) (η0 : 0 < η) (ε0 : 0 < ε) (debit0 : 0 < debit)
    :
    let σ := F.subst s_idx
    have pisot' : PisotSpec.IsPisotPoly σ.mat.charpoly F.beta := by
      rw [F.same_mat s_idx]; exact F.pisot
    letI := nodeFintype pisot' det (F.lengths s_idx)
    letI := Classical.decEq (Node σ F.beta F.ell)
    (∃ _ : Nonempty (packet pisot' det (F.lengths s_idx)).NC,
      0 < massGap (packet pisot' det (F.lengths s_idx)) ∧
      0 < (packet pisot' det (F.lengths s_idx)).neutralGroundEnergy ∧
      (∃ ρ : ℝ, 0 ≤ ρ ∧ 0 < F.beta - ρ)) ∧
    (∃ gap : ℝ, 0 < gap ∧
      ∀ {E_hilb : Type*} [NormedAddCommGroup E_hilb] [NormedSpace ℂ E_hilb]
        (link : (packet pisot' det (F.lengths s_idx)).NC → (packet pisot' det (F.lengths s_idx)).NC → E_hilb →L[ℂ] E_hilb),
        (∀ s e v, ‖link s e v‖ ≤ ‖v‖) → ∀ f : (packet pisot' det (F.lengths s_idx)).NC → E_hilb,
          gap * (∑ s, ‖f s‖ ^ 2) ≤
            ∑ s, ‖f s - taggedTransfer (packet pisot' det (F.lengths s_idx)).ncKernel link () f s‖ ^ 2) ∧
    (∃ (M depth : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (origin : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 3 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N origin (pisotRefinedCoverEdges σ m E)
        ∃ (S : Finset (PinnedLink N a n)) (H_forest : HeldShellForest S),
          let H := H_forest.frameSupport
          ∀ (_direction : Flat a)
            (s u : Fin (N+1)) (Src D : Finset (Tile a n))
            (_srcChart : ∀ e ∈ Src, (e.1 e.2 - 0).val + 1 < n.val)
            (_endChart : ∀ e ∈ D, (e.1 e.2 - 0).val + 1 < n.val)
            (_recordSrc : ∀ e ∈ Src, let c := refinedWilsonCoreRoute σ m origin 0 n (s,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (_recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute σ m origin 0 n (u,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (f g : Leaf SUtwo a n → ℝ) (_fb : BM f) (_gb : BM g)
            {Df Dg : ℝ} (Df0 : 0 ≤ Df) (Dg0 : 0 ≤ Dg)
            (_fosc : ∀ X Y, |f X-f Y| ≤ Df) (_gosc : ∀ X Y, |g X-g Y| ≤ Dg)
            (_fLocal : ∀ X Y, (∀ e ∈ Src, X e = Y e) → f X = f Y)
            (_gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
            (_fInv : ∀ c X, f (repaint a X c) = f X)
            (_gInv : ∀ c X, g (repaint a X c) = g X),
            let Target := refinedWilsonSliceCoreSupport σ m origin 0 n N u D
            let Source := refinedWilsonSliceCoreSupport σ m origin 0 n N s Src
            Sadic4DSingletonChainWitness Chart H Target Source M F.beta m debit δ η →
            ∀ {β : ℝ}, 1 ≤ β →
              |refinedWilsonCovariance β σ m origin 0 n N s u f g| ≤ (Df*Dg)/2 * η) := by
  intro σ pisot'
  let _ := nodeFintype pisot' det (F.lengths s_idx)
  let _ := Classical.decEq (Node σ F.beta F.ell)
  have irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly) :=
    PisotSpec.Resolution.rational_irreducible det pisot'
  have size4 : (2 : ℕ) ≤ 4 := by decide
  obtain ⟨ne, hgap⟩ := massGap_pos pisot' det (F.lengths s_idx) size4
  obtain ⟨ρ, hρ0, hρgap, _⟩ := transfer_gap pisot' det (F.lengths s_idx)
  have hE := ground_energy_pos pisot' det (F.lengths s_idx)
  refine ⟨⟨ne, hgap, hE, ρ, hρ0, hρgap⟩,
    ⟨_, hE, fun link contract f => native_tagged_gap _ (access pisot' det (F.lengths s_idx)) link contract f⟩,
    ?_⟩
  obtain ⟨M, depth, δ, M0, δ0, hcov⟩ := pisot_chain_singleton_caps_quiet_covariance_bound
    σ pisot' irr (F.lengths s_idx) a E η ε debit η0 ε0 debit0
  refine ⟨M, depth, δ, M0, δ0, fun m hm margin => ?_⟩
  obtain ⟨origin, limit, hnat⟩ := hcov m hm margin
  refine ⟨origin, limit, fun n N hn3 hN inside => ?_⟩
  intro Chart
  obtain ⟨S, H_forest, hstep⟩ := hnat n N hn3 hN inside
  refine ⟨S, H_forest, ?_⟩
  intro H direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb
    Df Dg Df0 Dg0 fosc gosc fLocal gLocal fInv gInv Target Source W β β1
  have hbound := hstep direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb
    Df0 Dg0 fosc gosc fLocal gLocal fInv gInv W.groups W.layers W.t_min W.hK0 W.l
    W.later W.window W.sep W.interior W.stepMem W.fit W.upperBound W.lowerBound
    W.layerTerm W.exteriorQuiet β1
  have hDfDg : 0 ≤ (Df * Dg) / 2 := div_nonneg (mul_nonneg Df0 Dg0) (by norm_num)
  have heta : 1 + debit * F.beta ^ m - δ * (W.groups : ℝ) ≤ η := by
    linarith [W.enoughGroups]
  exact hbound.trans (mul_le_mul_of_nonneg_left (max_le le_rfl heta) hDfDg)

/-- Column-based singleton witness: replaces `Chart \ H` membership with a single
`(groups * M + 1)`-link time-separated column `p` inside `Chart` at a fixed spatial
tile `e`, using `HeldShellForest.extract_chain_off_frameSupport` to drop at most one
held link in `H`. -/
structure Sadic4DSingletonColumnWitness
    {a : Axis} {n : Side} {N : ℕ}
    (Chart H Target Source : Finset (PinnedLink N a n))
    (M : ℕ) (beta : ℝ) (m : ℕ) (debit δ η : ℝ) where
  groups : ℕ
  layers : ℕ
  t_min : ℕ
  hK0 : 0 < groups * M
  p : Fin (groups * M + 1) → PinnedLink N a n
  later : ∀ v ∈ Target, t_min ≤ v.1.val
  window : ∀ r ∈ Target, layers < r.1.val ∧ r.1.val + layers < N
  sep : ∀ l ∈ Source, ∀ r ∈ Target, l.1.val + layers < r.1.val
  interior : ∀ i : Fin (groups * M + 1), 0 < (p i).1.val ∧ (p i).1.val < N
  sameTile : ∀ i j : Fin (groups * M + 1), (p i).2 = (p j).2
  stepMem : ∀ k (hk : k + 1 < groups * M + 1), (p ⟨k, by omega⟩).1.val + 1 < (p ⟨k + 1, hk⟩).1.val
  fit : ∀ i : Fin (groups * M + 1), p i ∈ Chart
  upperBound : (p ⟨groups * M, Nat.lt_succ_self (groups * M)⟩).1.val < t_min
  lowerBound : t_min ≤ (p ⟨0, Nat.succ_pos (groups * M)⟩).1.val + layers
  layerTerm : ∀ k < layers, ∀ e : Tile a n, (Fin.last N, e) ∉ pinnedContourLayers Target k
  exteriorQuiet : ∀ k < layers, pinnedCutInteractionsOffMatches H (nativeFreeLayerCut H Target k) = ∅
  enoughGroups : 1 + debit * beta ^ m ≤ δ * (groups : ℝ) + η

/-- Packet gaps, plus the Wilson covariance bound from
`pisot_column_singleton_caps_quiet_covariance_bound` *for every `Sadic4DSingletonColumnWitness`*.
Vacuous for real observables: over a frame support, every such witness has an empty target
(`Sadic4DSingletonColumnWitness.target_eq_empty`). -/
theorem sadic_4d_singleton_column_packet_gap_and_covariance_bound
    (F : PisotSpec.SadicCommonMatrix.CompatibleSubstFamily 4)
    (s_idx : F.ι) (det : (F.subst s_idx).mat.det ≠ 0)
    (a : Axis) (E : Finset (Edge Cover))
    (η ε debit : ℝ) (η0 : 0 < η) (ε0 : 0 < ε) (debit0 : 0 < debit)
    :
    let σ := F.subst s_idx
    have pisot' : PisotSpec.IsPisotPoly σ.mat.charpoly F.beta := by
      rw [F.same_mat s_idx]; exact F.pisot
    letI := nodeFintype pisot' det (F.lengths s_idx)
    letI := Classical.decEq (Node σ F.beta F.ell)
    (∃ _ : Nonempty (packet pisot' det (F.lengths s_idx)).NC,
      0 < massGap (packet pisot' det (F.lengths s_idx)) ∧
      0 < (packet pisot' det (F.lengths s_idx)).neutralGroundEnergy ∧
      (∃ ρ : ℝ, 0 ≤ ρ ∧ 0 < F.beta - ρ)) ∧
    (∃ gap : ℝ, 0 < gap ∧
      ∀ {E_hilb : Type*} [NormedAddCommGroup E_hilb] [NormedSpace ℂ E_hilb]
        (link : (packet pisot' det (F.lengths s_idx)).NC → (packet pisot' det (F.lengths s_idx)).NC → E_hilb →L[ℂ] E_hilb),
        (∀ s e v, ‖link s e v‖ ≤ ‖v‖) → ∀ f : (packet pisot' det (F.lengths s_idx)).NC → E_hilb,
          gap * (∑ s, ‖f s‖ ^ 2) ≤
            ∑ s, ‖f s - taggedTransfer (packet pisot' det (F.lengths s_idx)).ncKernel link () f s‖ ^ 2) ∧
    (∃ (M depth : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (origin : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 3 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N origin (pisotRefinedCoverEdges σ m E)
        ∃ (S : Finset (PinnedLink N a n)) (H_forest : HeldShellForest S),
          let H := H_forest.frameSupport
          ∀ (_direction : Flat a)
            (s u : Fin (N+1)) (Src D : Finset (Tile a n))
            (_srcChart : ∀ e ∈ Src, (e.1 e.2 - 0).val + 1 < n.val)
            (_endChart : ∀ e ∈ D, (e.1 e.2 - 0).val + 1 < n.val)
            (_recordSrc : ∀ e ∈ Src, let c := refinedWilsonCoreRoute σ m origin 0 n (s,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (_recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute σ m origin 0 n (u,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (f g : Leaf SUtwo a n → ℝ) (_fb : BM f) (_gb : BM g)
            {Df Dg : ℝ} (Df0 : 0 ≤ Df) (Dg0 : 0 ≤ Dg)
            (_fosc : ∀ X Y, |f X-f Y| ≤ Df) (_gosc : ∀ X Y, |g X-g Y| ≤ Dg)
            (_fLocal : ∀ X Y, (∀ e ∈ Src, X e = Y e) → f X = f Y)
            (_gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
            (_fInv : ∀ c X, f (repaint a X c) = f X)
            (_gInv : ∀ c X, g (repaint a X c) = g X),
            let Target := refinedWilsonSliceCoreSupport σ m origin 0 n N u D
            let Source := refinedWilsonSliceCoreSupport σ m origin 0 n N s Src
            Sadic4DSingletonColumnWitness Chart H Target Source M F.beta m debit δ η →
            ∀ {β : ℝ}, 1 ≤ β →
              |refinedWilsonCovariance β σ m origin 0 n N s u f g| ≤ (Df*Dg)/2 * η) := by
  intro σ pisot'
  let _ := nodeFintype pisot' det (F.lengths s_idx)
  let _ := Classical.decEq (Node σ F.beta F.ell)
  have irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly) :=
    PisotSpec.Resolution.rational_irreducible det pisot'
  have size4 : (2 : ℕ) ≤ 4 := by decide
  obtain ⟨ne, hgap⟩ := massGap_pos pisot' det (F.lengths s_idx) size4
  obtain ⟨ρ, hρ0, hρgap, _⟩ := transfer_gap pisot' det (F.lengths s_idx)
  have hE := ground_energy_pos pisot' det (F.lengths s_idx)
  refine ⟨⟨ne, hgap, hE, ρ, hρ0, hρgap⟩,
    ⟨_, hE, fun link contract f => native_tagged_gap _ (access pisot' det (F.lengths s_idx)) link contract f⟩,
    ?_⟩
  obtain ⟨M, depth, δ, M0, δ0, hcov⟩ := pisot_column_singleton_caps_quiet_covariance_bound
    σ pisot' irr (F.lengths s_idx) a E η ε debit η0 ε0 debit0
  refine ⟨M, depth, δ, M0, δ0, fun m hm margin => ?_⟩
  obtain ⟨origin, limit, hnat⟩ := hcov m hm margin
  refine ⟨origin, limit, fun n N hn3 hN inside => ?_⟩
  intro Chart
  obtain ⟨S, H_forest, hstep⟩ := hnat n N hn3 hN inside
  refine ⟨S, H_forest, ?_⟩
  intro H direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb
    Df Dg Df0 Dg0 fosc gosc fLocal gLocal fInv gInv Target Source W β β1
  have hbound := hstep direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb
    Df0 Dg0 fosc gosc fLocal gLocal fInv gInv W.groups W.layers W.t_min W.hK0 W.p
    W.later W.window W.sep W.interior W.sameTile W.stepMem W.fit W.upperBound W.lowerBound
    W.layerTerm W.exteriorQuiet β1
  have hDfDg : 0 ≤ (Df * Dg) / 2 := div_nonneg (mul_nonneg Df0 Dg0) (by norm_num)
  have heta : 1 + debit * F.beta ^ m - δ * (W.groups : ℝ) ≤ η := by
    linarith [W.enoughGroups]
  exact hbound.trans (mul_le_mul_of_nonneg_left (max_le le_rfl heta) hDfDg)

/-- Combines `sadic_4d_cap_block_packet_gap_and_covariance_bound` (packet and tagged transfer gaps,
and the witness-conditional Wilson covariance bound) with the unconditional S-adic
periodic product Pisot/irreducibility/pure-discrete-spectrum results (`SadicDegreeOne`)
and, with no premise (`SadicNoTrapPC.noTrapProducts`, the PC closure), Theorems A and B for arbitrary directive sequences
`σ : ℕ → F.ι` (`SadicTheoremsAB`, `SadicDynamicsB`). -/
theorem sadic_4d_full_packet_gap_and_covariance_bound
    (F : PisotSpec.SadicCommonMatrix.CompatibleSubstFamily 4)
    (ctx : PisotSpec.SadicCommonMatrix.SadicGeomContext 4 F)
    (s_idx : F.ι) (det : (F.subst s_idx).mat.det ≠ 0)
    (a : Axis) (E : Finset (Edge Cover))
    (L J : Type*) [Fintype L] [Fintype J] (capSize : ℕ)
    (η ε debit : ℝ) (η0 : 0 < η) (ε0 : 0 < ε) (debit0 : 0 < debit)
    :
    let σ := F.subst s_idx
    have pisot' : PisotSpec.IsPisotPoly σ.mat.charpoly F.beta := by
      rw [F.same_mat s_idx]; exact F.pisot
    letI := nodeFintype pisot' det (F.lengths s_idx)
    letI := Classical.decEq (Node σ F.beta F.ell)
    (∃ _ : Nonempty (packet pisot' det (F.lengths s_idx)).NC,
      0 < massGap (packet pisot' det (F.lengths s_idx)) ∧
      0 < (packet pisot' det (F.lengths s_idx)).neutralGroundEnergy ∧
      (∃ ρ : ℝ, 0 ≤ ρ ∧ 0 < F.beta - ρ)) ∧
    (∃ gap : ℝ, 0 < gap ∧
      ∀ {E_hilb : Type*} [NormedAddCommGroup E_hilb] [NormedSpace ℂ E_hilb]
        (link : (packet pisot' det (F.lengths s_idx)).NC → (packet pisot' det (F.lengths s_idx)).NC → E_hilb →L[ℂ] E_hilb),
        (∀ s e v, ‖link s e v‖ ≤ ‖v‖) → ∀ f : (packet pisot' det (F.lengths s_idx)).NC → E_hilb,
          gap * (∑ s, ‖f s‖ ^ 2) ≤
            ∑ s, ‖f s - taggedTransfer (packet pisot' det (F.lengths s_idx)).ncKernel link () f s‖ ^ 2) ∧
    (∃ (M depth : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (origin : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N origin (pisotRefinedCoverEdges σ m E)
        ∃ (S : Finset (PinnedLink N a n)) (H_forest : HeldShellForest S),
          let H := H_forest.frameSupport
          ∀ (_hn : 2 ≤ n.val) (_direction : Flat a)
            (s u : Fin (N+1)) (Src D : Finset (Tile a n))
            (_srcChart : ∀ e ∈ Src, (e.1 e.2 - 0).val + 1 < n.val)
            (_endChart : ∀ e ∈ D, (e.1 e.2 - 0).val + 1 < n.val)
            (_recordSrc : ∀ e ∈ Src, let c := refinedWilsonCoreRoute σ m origin 0 n (s,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (_recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute σ m origin 0 n (u,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (f g : Leaf SUtwo a n → ℝ) (_fb : BM f) (_gb : BM g)
            {Df Dg : ℝ} (Df0 : 0 ≤ Df) (Dg0 : 0 ≤ Dg)
            (_fosc : ∀ X Y, |f X-f Y| ≤ Df) (_gosc : ∀ X Y, |g X-g Y| ≤ Dg)
            (_fLocal : ∀ X Y, (∀ e ∈ Src, X e = Y e) → f X = f Y)
            (_gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
            (_fInv : ∀ c X, f (repaint a X c) = f X)
            (_gInv : ∀ c X, g (repaint a X c) = g X),
            let Target := refinedWilsonSliceCoreSupport σ m origin 0 n N u D
            let Source := refinedWilsonSliceCoreSupport σ m origin 0 n N s Src
            Sadic4DCapBlockWitness Chart H Target Source L J M capSize F.beta m debit δ η →
            ∀ {β : ℝ}, 1 ≤ β →
              |refinedWilsonCovariance β σ m origin 0 n N s u f g| ≤ (Df*Dg)/2 * η) ∧
    (∀ (w : List F.ι) (hw : 0 < w.length),
      PisotSpec.IsPisotPoly (F.mat ^ w.length).charpoly (F.beta ^ w.length) ∧
      Irreducible (((F.mat ^ w.length).map (Int.castRingHom ℚ)).charpoly)) ∧
    (∀ σ_dir : ℕ → F.ι,
      ctx.volumeA σ_dir = 1 ∧
      (∀ z : Fin 4 → ℝ, PisotSpec.SadicCommonMatrix.psiR ctx.v z = 0 →
        ∃ y : Fin 4 → ℤ, (∑ r : Fin 4, y r = 0) ∧
          z - PisotSpec.SadicCommonMatrix.proj ctx.u ctx.v (fun r => (y r : ℝ)) ∈
            ⋃ i : Fin 4, PisotSpec.SadicCommonMatrix.rauzSubtile F σ_dir ctx.u ctx.v ctx.normH i)) := by
  obtain ⟨h1, h2, h3⟩ :=
    sadic_4d_cap_block_packet_gap_and_covariance_bound F s_idx det a E L J capSize η ε debit η0 ε0 debit0
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro w hw
    exact ⟨PisotSpec.SadicCommonMatrix.isPisotPoly_mat_pow F hw,
      PisotSpec.SadicCommonMatrix.irreducible_mat_pow F hw⟩
  · intro σ_dir
    exact ⟨ctx.volumeA_eq_one ctx.noTrapProducts σ_dir, fun _ hz =>
      ctx.rauz_fundamental_domain_cover ctx.noTrapProducts σ_dir hz⟩

/-- OAI `YangMills.WightmanTheory` mass-gap positivity predicate (spectral measure vanishes
on `{p ∈ forwardCone | p ≠ 0 ∧ minkowskiSquare p < Δ²}` for states orthogonal to the vacuum). -/
def OAIWightmanMassGapPos {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ state : H.carrier,
    inner ℂ theory.fields.vacuum.1 state = 0 →
      theory.energyMomentum.projection
        {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧ p ≠ 0 ∧
          YangMills.minkowskiSquare p < Δ ^ 2} state = 0

/-- From `wilson_decaying_closure_contraction_and_limit` (`0 < 1 / T_step`) and Euclidean semigroup
contraction `‖T_E t state‖ ≤ exp(-(1 / T_step) * t) * ‖state‖` on the vacuum-orthogonal
complement, the OAI `WightmanTheory` spectral projection vanishes on the forward-cone
time strip `{p ∈ forwardCone | time p < Δ}` for any `Δ < 1 / T_step`. -/
theorem oai_time_strip_projection_zero
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0)
    {T_step : ℝ} (_hT : 0 < T_step)
    (hdecay : ∀ state : H.carrier, inner ℂ theory.fields.vacuum.1 state = 0 →
      ∀ t : ℝ, 0 ≤ t → ‖oaiEuclideanSemigroup theory t state‖ ≤ Real.exp (-(1 / T_step) * t) * ‖state‖)
    {Δ : ℝ} (hΔ : Δ < 1 / T_step) :
    ∀ state : H.carrier, inner ℂ theory.fields.vacuum.1 state = 0 →
      theory.energyMomentum.projection
        {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧ YangMills.time p < Δ} state = 0 := by
  classical
  intro state hvac
  let S : Set YangMills.Spacetime :=
    {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧ YangMills.time p < Δ}
  have htime_cont : Continuous YangMills.time :=
    (continuous_apply YangMills.timeAxis).comp (PiLp.continuous_ofLp 2 _)
  have hspat_cont : Continuous YangMills.spatial := by
    refine (PiLp.continuous_toLp 2 _).comp ?_
    exact continuous_pi fun i => (continuous_apply i.castSucc).comp (PiLp.continuous_ofLp 2 _)
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet YangMills.forwardCone :=
      isClosed_le hspat_cont.norm htime_cont |>.measurableSet
    have h2 : MeasurableSet {p : YangMills.Spacetime | YangMills.time p < Δ} :=
      isOpen_lt htime_cont continuous_const |>.measurableSet
    exact h1.inter h2
  let μ := theory.energyMomentum.diagonal state
  have hμS_nonneg : 0 ≤ μ.real S := MeasureTheory.measureReal_nonneg
  have hμS_le : ∀ t : ℝ, 0 ≤ t →
      μ.real S ≤ Real.exp (-2 * (1 / T_step - Δ) * t) * ‖state‖ ^ 2 := fun t ht => by
    have hexp_pos : 0 < Real.exp (-2 * t * Δ) := Real.exp_pos _
    have hmono : Real.exp (-2 * t * Δ) * μ.real S ≤
        ∫ p in S, Real.exp (-2 * t * YangMills.time p) ∂μ := by
      have hconst : Real.exp (-2 * t * Δ) * μ.real S = ∫ _p in S, Real.exp (-2 * t * Δ) ∂μ := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
      rw [hconst]
      refine MeasureTheory.setIntegral_mono_on ?_ ((oai_exp_integrable theory hW0 state ht).integrableOn) hS_meas ?_
      · exact MeasureTheory.integrableOn_const (MeasureTheory.measure_ne_top μ S)
      · intro p hp
        exact Real.exp_le_exp.mpr (by nlinarith [hp.2])
    have hfull : ∫ p in S, Real.exp (-2 * t * YangMills.time p) ∂μ ≤
        ∫ p, Real.exp (-2 * t * YangMills.time p) ∂μ :=
      MeasureTheory.setIntegral_le_integral (oai_exp_integrable theory hW0 state ht)
        (Filter.Eventually.of_forall fun p => (Real.exp_pos _).le)
    have hbd : ‖oaiEuclideanSemigroup theory t state‖ ^ 2 ≤ Real.exp (-2 * (1 / T_step) * t) * ‖state‖ ^ 2 := by
      have h1 := hdecay state hvac t ht
      have hsq : ‖oaiEuclideanSemigroup theory t state‖ ^ 2 ≤ (Real.exp (-(1 / T_step) * t) * ‖state‖) ^ 2 := by
        simpa [sq] using mul_self_le_mul_self (norm_nonneg _) h1
      calc ‖oaiEuclideanSemigroup theory t state‖ ^ 2 ≤ Real.exp (-(1 / T_step) * t) ^ 2 * ‖state‖ ^ 2 := by
            simpa [mul_pow] using hsq
        _ = Real.exp (-2 * (1 / T_step) * t) * ‖state‖ ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hprod : Real.exp (-2 * t * Δ) * μ.real S ≤ Real.exp (-2 * (1 / T_step) * t) * ‖state‖ ^ 2 :=
      hmono.trans (hfull.trans ((oai_euclideanSemigroup_norm_sq theory hW0 state ht).symm ▸ hbd))
    rw [← le_div_iff₀' hexp_pos] at hprod
    calc μ.real S ≤ Real.exp (-2 * (1 / T_step) * t) * ‖state‖ ^ 2 / Real.exp (-2 * t * Δ) := hprod
      _ = (Real.exp (-2 * (1 / T_step) * t) / Real.exp (-2 * t * Δ)) * ‖state‖ ^ 2 := by ring
      _ = Real.exp (-2 * (1 / T_step - Δ) * t) * ‖state‖ ^ 2 := by
            rw [← Real.exp_sub]; congr 2; ring
  have hlim : Filter.Tendsto (fun t : ℝ => Real.exp (-2 * (1 / T_step - Δ) * t) * ‖state‖ ^ 2)
      Filter.atTop (nhds 0) := by
    have hneg : -2 * (1 / T_step - Δ) < 0 := by linarith
    have ht1 : Filter.Tendsto (fun t : ℝ => -2 * (1 / T_step - Δ) * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg hneg Filter.tendsto_id
    have ht2 : Filter.Tendsto (fun t : ℝ => Real.exp (-2 * (1 / T_step - Δ) * t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp ht1
    simpa using ht2.mul_const (‖state‖ ^ 2)
  have hμS_zero : μ.real S = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Filter.eventually_atTop.mpr ⟨0, hμS_le⟩)) hμS_nonneg
  let P := theory.energyMomentum.projection S
  have hdiag := theory.energyMomentum.diagonalIdentity hS_meas state
  rw [hμS_zero] at hdiag
  have hinner0 : inner ℂ state (P state) = 0 := by simpa using hdiag.symm
  have hnorm_sq : ‖P state‖ ^ 2 = 0 := by
    have h1 : (‖P state‖ ^ 2 : ℂ) = inner ℂ (P state) (P state) := by
      rw [inner_self_eq_norm_sq_to_K]; rfl
    have h2 : inner ℂ (P state) (P state) = inner ℂ state (P (P state)) := by
      have hsa := theory.energyMomentum.selfAdjoint hS_meas
      have hid := ContinuousLinearMap.adjoint_inner_right P state (P state)
      rw [hsa] at hid
      exact hid.symm
    have h3 : P (P state) = P state := by
      have hinter := theory.energyMomentum.intersection hS_meas hS_meas
      rw [Set.inter_self] at hinter
      exact congrFun (congrArg DFunLike.coe hinter) state
    rw [h3, hinner0] at h2
    have h4 : ((‖P state‖ ^ 2 : ℝ) : ℂ) = 0 := by simpa using h1.trans h2
    exact_mod_cast h4
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)

/-- Connected OAI `WightmanTheory` mass-gap positivity theorem (`OAIWightmanMassGapPos`)
from `wilson_decaying_closure_contraction_and_limit` (`0 < 1 / T_step`), Euclidean contraction, and
Lorentz-boost reduction from the light-cone hyperboloid to the time strip. -/
theorem oai_wightman_mass_gap_pos_of_wilson_decay
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (hW2 : theory.W2)
    {T_step : ℝ} (hT : 0 < T_step)
    (hdecay : ∀ state : H.carrier, inner ℂ theory.fields.vacuum.1 state = 0 →
      ∀ t : ℝ, 0 ≤ t → ‖oaiEuclideanSemigroup theory t state‖ ≤ Real.exp (-(1 / T_step) * t) * ‖state‖) :
    OAIWightmanMassGapPos theory := by
  refine ⟨(1 / T_step) / 2, div_pos (div_pos zero_lt_one hT) zero_lt_two, ?_⟩
  refine oai_wightman_mass_gap_pos_of_time_strip theory hW0 hW2
    (div_pos (div_pos zero_lt_one hT) zero_lt_two) ?_
  exact oai_time_strip_projection_zero theory hW0 hT hdecay
    (half_lt_self (div_pos zero_lt_one hT))

/-- Weakened form of `oai_wightman_mass_gap_pos_of_wilson_decay`: instead of uniform norm-1
contraction on all of `Ω⊥`, it suffices to have asymptotic exponential decay
`‖oaiEuclideanSemigroup theory t u‖ ≤ C * Real.exp (-m * t)` (with `C` allowed to depend on `u`)
for `u` in a subset `D` whose closure contains `Ω⊥`. Self-adjointness and the semigroup power
property (`oaiEuclideanSemigroup_isSelfAdjoint`, `oaiEuclideanSemigroup_pow`) upgrade asymptotic
decay via `SpectralFromDecay.contraction_of_decay` to exact contraction on `D`, which extends to
`Ω⊥` by continuity. -/
theorem oai_wightman_mass_gap_pos_of_dense_asymptotic_decay
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (hW2 : theory.W2)
    {m : ℝ} (hm : 0 < m)
    (D : Set H.carrier)
    (hD_dense : ∀ state : H.carrier, inner ℂ theory.fields.vacuum.1 state = 0 → state ∈ closure D)
    (hdecay : ∀ u ∈ D, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖oaiEuclideanSemigroup theory t u‖ ≤ C * Real.exp (-m * t)) :
    OAIWightmanMassGapPos theory := by
  have hT : 0 < 1 / m := div_pos zero_lt_one hm
  refine oai_wightman_mass_gap_pos_of_wilson_decay theory hW0 hW2 hT ?_
  intro state hvac t ht
  rw [one_div_one_div]
  have hD_contract : ∀ u ∈ D, ‖oaiEuclideanSemigroup theory t u‖ ≤ Real.exp (-m * t) * ‖u‖ := by
    intro u hu
    obtain ⟨C, hC⟩ := hdecay u hu
    have hsa := oaiEuclideanSemigroup_isSelfAdjoint theory hW0 ht
    have hr0 : 0 ≤ Real.exp (-m * t) := (Real.exp_pos _).le
    refine contraction_of_decay hsa hr0 (C := C) ?_
    intro k
    rw [oaiEuclideanSemigroup_pow theory hW0 ht k]
    have hkt := hC ((k : ℝ) * t) (mul_nonneg (Nat.cast_nonneg k) ht)
    refine hkt.trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  obtain ⟨seq, hseqD, hseq_lim⟩ := mem_closure_iff_seq_limit.mp (hD_dense state hvac)
  have hlimL : Filter.Tendsto (fun n => ‖oaiEuclideanSemigroup theory t (seq n)‖)
      Filter.atTop (nhds ‖oaiEuclideanSemigroup theory t state‖) :=
    continuous_norm.continuousAt.tendsto.comp
      ((oaiEuclideanSemigroup theory t).continuous.continuousAt.tendsto.comp hseq_lim)
  have hlimR : Filter.Tendsto (fun n => Real.exp (-m * t) * ‖seq n‖)
      Filter.atTop (nhds (Real.exp (-m * t) * ‖state‖)) :=
    tendsto_const_nhds.mul (continuous_norm.continuousAt.tendsto.comp hseq_lim)
  exact le_of_tendsto_of_tendsto hlimL hlimR
    (Filter.Eventually.of_forall fun n => hD_contract (seq n) (hseqD n))

/-- Further weakening: it suffices to have asymptotic exponential decay of the Euclidean
two-point matrix elements `‖inner ℂ u (oaiEuclideanSemigroup theory t u)‖ ≤ C * Real.exp (-m * t)`
for generating vectors `u ∈ D` whose linear span is dense in `Ω⊥`. Self-adjointness and the
semigroup law convert two-point matrix element decay at `2 * t` into norm decay at `t` with
rate `m / 2`, which extends from `D` to `Submodule.span ℂ D` by the triangle inequality. -/
theorem oai_wightman_mass_gap_pos_of_span_matrix_element_decay
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (hW2 : theory.W2)
    {m : ℝ} (hm : 0 < m)
    (D : Set H.carrier)
    (hD_dense : ∀ state : H.carrier, inner ℂ theory.fields.vacuum.1 state = 0 →
      state ∈ closure (Submodule.span ℂ D : Set H.carrier))
    (hdecay : ∀ u ∈ D, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖inner ℂ u (oaiEuclideanSemigroup theory t u)‖ ≤ C * Real.exp (-m * t)) :
    OAIWightmanMassGapPos theory := by
  refine oai_wightman_mass_gap_pos_of_dense_asymptotic_decay theory hW0 hW2 hm
    (Submodule.span ℂ D : Set H.carrier) hD_dense ?_
  intro v hv
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨C, hC⟩ := hdecay u hu
    refine ⟨Real.sqrt (max C 0), fun t ht => ?_⟩
    have hsq : ‖oaiEuclideanSemigroup theory t u‖ ^ 2 ≤
        (Real.sqrt (max C 0) * Real.exp (-m * t)) ^ 2 := by
      rw [oai_euclideanSemigroup_norm_sq_eq_inner theory hW0 u ht]
      have hre := Complex.re_le_norm (inner ℂ u (oaiEuclideanSemigroup theory (2 * t) u))
      have h2t := hC (2 * t) (by linarith)
      have hmax : C * Real.exp (-m * (2 * t)) ≤ max C 0 * Real.exp (-m * (2 * t)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      refine hre.trans (h2t.trans (hmax.trans_eq ?_))
      rw [mul_pow, Real.sq_sqrt (le_max_right _ _), ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  | zero =>
    refine ⟨0, fun t _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨Cx, hCx⟩ := hx
    obtain ⟨Cy, hCy⟩ := hy
    refine ⟨Cx + Cy, fun t ht => ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hCx t ht) (hCy t ht))
  | smul c x _ hx =>
    obtain ⟨Cx, hCx⟩ := hx
    refine ⟨‖c‖ * Cx, fun t ht => ?_⟩
    rw [map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCx t ht) (norm_nonneg c)

/-- Weakening to centered smeared-field monomials: using `theory.W1` (`cyclicVacuum` and
`denseDomain`), the centered field-monomial states
`u = vector word - ⟪Ω, vector word⟫ • Ω` automatically span a dense subspace of `Ω⊥`.
Hence asymptotic exponential decay of their Euclidean two-point matrix elements
`‖inner ℂ u (oaiEuclideanSemigroup theory t u)‖ ≤ C * Real.exp (-m * t)` implies
`OAIWightmanMassGapPos theory`. -/
theorem oai_wightman_mass_gap_pos_of_field_word_decay
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (hW1 : theory.W1) (hW2 : theory.W2)
    {m : ℝ} (hm : 0 < m)
    (hdecay : ∀ word : List (Labels.carrier × YangMills.TestFunction),
      let u := (theory.fields.vector word).1 -
        inner ℂ theory.fields.vacuum.1 (theory.fields.vector word).1 • theory.fields.vacuum.1
      ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
        ‖inner ℂ u (oaiEuclideanSemigroup theory t u)‖ ≤ C * Real.exp (-m * t)) :
    OAIWightmanMassGapPos theory := by
  let Ω := theory.fields.vacuum.1
  let D : Set H.carrier := Set.range fun word : List (Labels.carrier × YangMills.TestFunction) =>
    (theory.fields.vector word).1 - inner ℂ Ω (theory.fields.vector word).1 • Ω
  refine oai_wightman_mass_gap_pos_of_span_matrix_element_decay theory hW0 hW2 hm D ?_ ?_
  · intro state hvac
    let P_perp : H.carrier → H.carrier := fun v => v - inner ℂ Ω v • Ω
    have hP_cont : Continuous P_perp :=
      continuous_id.sub ((continuous_const.inner continuous_id).smul continuous_const)
    have hP_span : ∀ v ∈ Submodule.span ℂ
        (Set.range fun word : List (Labels.carrier × YangMills.TestFunction) =>
          (theory.fields.vector word).1),
        P_perp v ∈ Submodule.span ℂ D := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨word, rfl⟩
        exact Submodule.subset_span ⟨word, rfl⟩
      | zero =>
        change (0 : H.carrier) - inner ℂ Ω 0 • Ω ∈ Submodule.span ℂ D
        simp
      | add x y _ _ hx hy =>
        have heq : P_perp (x + y) = P_perp x + P_perp y := by
          simp only [P_perp, inner_add_right, add_smul]
          abel
        rw [heq]
        exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        have heq : P_perp (c • x) = c • P_perp x := by
          simp only [P_perp, inner_smul_right, smul_sub, smul_smul]
        rw [heq]
        exact Submodule.smul_mem _ c hx
    have hstate_cl : state ∈ closure (Submodule.span ℂ
        (Set.range fun word : List (Labels.carrier × YangMills.TestFunction) =>
          (theory.fields.vector word).1) : Set H.carrier) := by
      rw [← hW1.domain.cyclicVacuum, hW1.domain.denseDomain.closure_eq]
      trivial
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hstate_cl
    refine mem_closure_iff_seq_limit.mpr ⟨fun n => P_perp (seq n),
      fun n => hP_span (seq n) (hseq_mem n), ?_⟩
    have hP_lim : Filter.Tendsto (fun n => P_perp (seq n)) Filter.atTop (nhds (P_perp state)) :=
      hP_cont.continuousAt.tendsto.comp hseq_lim
    have hP_fix : P_perp state = state := by
      simp [P_perp, Ω, hvac]
    simpa [hP_fix] using hP_lim
  · rintro _ ⟨word, rfl⟩
    exact hdecay word

/-- Connected two-point decay form: using `oai_euclideanSemigroup_connected_inner`,
`OAIWightmanMassGapPos theory` follows from exponential decay of the connected Euclidean
two-point function `‖inner ℂ v (oaiEuclideanSemigroup theory t v) - (‖inner ℂ Ω v‖ ^ 2 : ℂ)‖`
on field-monomial states `v = (theory.fields.vector word).1`. -/
theorem oai_wightman_mass_gap_pos_of_connected_field_word_decay
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (hW1 : theory.W1) (hW2 : theory.W2)
    {m : ℝ} (hm : 0 < m)
    (hdecay : ∀ word : List (Labels.carrier × YangMills.TestFunction),
      let v := (theory.fields.vector word).1
      ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
        ‖inner ℂ v (oaiEuclideanSemigroup theory t v) -
          (‖inner ℂ theory.fields.vacuum.1 v‖ ^ 2 : ℂ)‖ ≤ C * Real.exp (-m * t)) :
    OAIWightmanMassGapPos theory := by
  refine oai_wightman_mass_gap_pos_of_field_word_decay theory hW0 hW1 hW2 hm ?_
  intro word
  obtain ⟨C, hC⟩ := hdecay word
  refine ⟨C, fun t ht => ?_⟩
  rw [oai_euclideanSemigroup_connected_inner theory hW0 hW1 hW2 _ ht]
  exact hC t ht

/-- Fourier-Laplace form of `oai_wightman_mass_gap_pos_of_connected_field_word_decay`:
`OAIWightmanMassGapPos theory` follows from asymptotic exponential decay of the connected
Fourier-Laplace continuation `oaiSpectralLaplace theory v (Complex.I * t)` (whose real-axis
values `oaiSpectralLaplace_real_eq_vacuum` are Wightman vacuum expectations). -/
theorem oai_wightman_mass_gap_pos_of_laplace_decay
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (hW1 : theory.W1) (hW2 : theory.W2)
    {m : ℝ} (hm : 0 < m)
    (hdecay : ∀ word : List (Labels.carrier × YangMills.TestFunction),
      let v := (theory.fields.vector word).1
      ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
        ‖oaiSpectralLaplace theory v (Complex.I * (t : ℂ)) -
          (‖inner ℂ theory.fields.vacuum.1 v‖ ^ 2 : ℂ)‖ ≤ C * Real.exp (-m * t)) :
    OAIWightmanMassGapPos theory := by
  refine oai_wightman_mass_gap_pos_of_connected_field_word_decay theory hW0 hW1 hW2 hm ?_
  intro word
  obtain ⟨C, hC⟩ := hdecay word
  refine ⟨C, fun t ht => ?_⟩
  rw [← oaiSpectralLaplace_imag theory hW0 _ ht]
  exact hC t ht

/-- Instantiation of `oai_wightman_mass_gap_pos_of_wilson_decay` directly on OAI's
`YangMills.JointExistence` hierarchy `T`, discharging `W0` and `W2` from
`T.reconstruction.axioms`. -/
theorem oai_wightman_mass_gap_pos_of_joint_existence
    {g : YangMills.GaugeGroup} (hg : g.IsSimple)
    (hJ : YangMills.JointExistence)
    (p : ℕ → ℕ) (hp : StrictMono p) :
    ∃ (C : YangMills.WilsonFamily g) (q : ℕ → ℕ) (T : YangMills.Hierarchy C),
      T.Properties (p ∘ q) ∧
      (∀ {T_step : ℝ}, 0 < T_step →
        (∀ state : T.H.carrier, inner ℂ T.theory.fields.vacuum.1 state = 0 →
          ∀ t : ℝ, 0 ≤ t → ‖oaiEuclideanSemigroup T.theory t state‖ ≤ Real.exp (-(1 / T_step) * t) * ‖state‖) →
        OAIWightmanMassGapPos T.theory) := by
  obtain ⟨C, _, horders⟩ := hJ g hg
  obtain ⟨q, _, T, hprop⟩ := horders p hp
  refine ⟨C, q, T, hprop, fun {T_step} hT hdecay => ?_⟩
  exact oai_wightman_mass_gap_pos_of_wilson_decay T.theory
    hprop.reconstruction.axioms.w0 hprop.reconstruction.axioms.w2 hT hdecay

/-- Instantiation of `oai_wightman_mass_gap_pos_of_field_word_decay` on OAI's
`YangMills.JointExistence` hierarchy `T`, discharging `W0`, `W1`, and `W2` from
`T.reconstruction.axioms`. -/
theorem oai_wightman_mass_gap_pos_of_joint_existence_field_decay
    {g : YangMills.GaugeGroup} (hg : g.IsSimple)
    (hJ : YangMills.JointExistence)
    (p : ℕ → ℕ) (hp : StrictMono p) :
    ∃ (C : YangMills.WilsonFamily g) (q : ℕ → ℕ) (T : YangMills.Hierarchy C),
      T.Properties (p ∘ q) ∧
      (∀ {m : ℝ}, 0 < m →
        (∀ word : List (T.labels.carrier × YangMills.TestFunction),
          let u := (T.theory.fields.vector word).1 -
            inner ℂ T.theory.fields.vacuum.1 (T.theory.fields.vector word).1 •
              T.theory.fields.vacuum.1
          ∃ C_u : ℝ, ∀ t : ℝ, 0 ≤ t →
            ‖inner ℂ u (oaiEuclideanSemigroup T.theory t u)‖ ≤ C_u * Real.exp (-m * t)) →
        OAIWightmanMassGapPos T.theory) := by
  obtain ⟨C, _, horders⟩ := hJ g hg
  obtain ⟨q, _, T, hprop⟩ := horders p hp
  refine ⟨C, q, T, hprop, fun {m} hm hdecay => ?_⟩
  exact oai_wightman_mass_gap_pos_of_field_word_decay T.theory
    hprop.reconstruction.axioms.w0 hprop.reconstruction.axioms.w1
    hprop.reconstruction.axioms.w2 hm hdecay

/-- Instantiation of `oai_wightman_mass_gap_pos_of_connected_field_word_decay` on
`YangMills.JointExistence`. -/
theorem oai_wightman_mass_gap_pos_of_joint_existence_connected_decay
    {g : YangMills.GaugeGroup} (hg : g.IsSimple)
    (hJ : YangMills.JointExistence)
    (p : ℕ → ℕ) (hp : StrictMono p) :
    ∃ (C : YangMills.WilsonFamily g) (q : ℕ → ℕ) (T : YangMills.Hierarchy C),
      T.Properties (p ∘ q) ∧
      (∀ {m : ℝ}, 0 < m →
        (∀ word : List (T.labels.carrier × YangMills.TestFunction),
          let v := (T.theory.fields.vector word).1
          ∃ C_v : ℝ, ∀ t : ℝ, 0 ≤ t →
            ‖inner ℂ v (oaiEuclideanSemigroup T.theory t v) -
              (‖inner ℂ T.theory.fields.vacuum.1 v‖ ^ 2 : ℂ)‖ ≤ C_v * Real.exp (-m * t)) →
        OAIWightmanMassGapPos T.theory) := by
  obtain ⟨C, _, horders⟩ := hJ g hg
  obtain ⟨q, _, T, hprop⟩ := horders p hp
  refine ⟨C, q, T, hprop, fun {m} hm hdecay => ?_⟩
  exact oai_wightman_mass_gap_pos_of_connected_field_word_decay T.theory
    hprop.reconstruction.axioms.w0 hprop.reconstruction.axioms.w1
    hprop.reconstruction.axioms.w2 hm hdecay

/-- Instantiation of `oai_wightman_mass_gap_pos_of_laplace_decay` directly on
OAI's `YangMills.JointExistence`. -/
theorem oai_wightman_mass_gap_pos_of_joint_existence_laplace_decay
    {g : YangMills.GaugeGroup} (hg : g.IsSimple)
    (hJ : YangMills.JointExistence)
    (p : ℕ → ℕ) (hp : StrictMono p) :
    ∃ (C : YangMills.WilsonFamily g) (q : ℕ → ℕ) (T : YangMills.Hierarchy C),
      T.Properties (p ∘ q) ∧
      (∀ {m : ℝ}, 0 < m →
        (∀ word : List (T.labels.carrier × YangMills.TestFunction),
          let v := (T.theory.fields.vector word).1
          ∃ C_v : ℝ, ∀ t : ℝ, 0 ≤ t →
            ‖oaiSpectralLaplace T.theory v (Complex.I * (t : ℂ)) -
              (‖inner ℂ T.theory.fields.vacuum.1 v‖ ^ 2 : ℂ)‖ ≤ C_v * Real.exp (-m * t)) →
        OAIWightmanMassGapPos T.theory) := by
  obtain ⟨C, _, horders⟩ := hJ g hg
  obtain ⟨q, _, T, hprop⟩ := horders p hp
  refine ⟨C, q, T, hprop, fun {m} hm hdecay => ?_⟩
  exact oai_wightman_mass_gap_pos_of_laplace_decay T.theory
    hprop.reconstruction.axioms.w0 hprop.reconstruction.axioms.w1
    hprop.reconstruction.axioms.w2 hm hdecay

/-- Tag-word version of `oai_wightman_mass_gap_pos_of_joint_existence_connected_decay`:
using `T.reconstruction.covers` (`Surjective (fun a : T.Tag => T.toLabel a.1 a.2)`),
connected Euclidean semigroup decay on `T.Tag`-labeled field words suffices for
`OAIWightmanMassGapPos T.theory`. -/
theorem oai_wightman_mass_gap_pos_of_joint_existence_tag_word_decay
    {g : YangMills.GaugeGroup} (hg : g.IsSimple)
    (hJ : YangMills.JointExistence)
    (p : ℕ → ℕ) (hp : StrictMono p) :
    ∃ (C : YangMills.WilsonFamily g) (q : ℕ → ℕ) (T : YangMills.Hierarchy C),
      T.Properties (p ∘ q) ∧
      (∀ {m : ℝ}, 0 < m →
        (∀ word : List (T.Tag × YangMills.TestFunction),
          let v := (T.theory.fields.vector
            (word.map fun p => (T.toLabel p.1.1 p.1.2, p.2))).1
          ∃ C_v : ℝ, ∀ t : ℝ, 0 ≤ t →
            ‖inner ℂ v (oaiEuclideanSemigroup T.theory t v) -
              (‖inner ℂ T.theory.fields.vacuum.1 v‖ ^ 2 : ℂ)‖ ≤ C_v * Real.exp (-m * t)) →
        OAIWightmanMassGapPos T.theory) := by
  obtain ⟨C, q, T, hprop, hbase⟩ :=
    oai_wightman_mass_gap_pos_of_joint_existence_connected_decay hg hJ p hp
  refine ⟨C, q, T, hprop, fun {m} hm hdecay => ?_⟩
  refine hbase hm fun word => ?_
  let tagWord : List (T.Tag × YangMills.TestFunction) :=
    word.map fun p => (Classical.choose (hprop.reconstruction.covers p.1), p.2)
  have hmap : tagWord.map (fun p => (T.toLabel p.1.1 p.1.2, p.2)) = word := by
    dsimp [tagWord]
    induction word with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, ih]
      exact congrArg (· :: rest) (Prod.ext (Classical.choose_spec (hprop.reconstruction.covers p.1)) rfl)
  simpa [hmap] using hdecay tagWord

/-- Tag-word Fourier-Laplace version of `oai_wightman_mass_gap_pos_of_joint_existence_laplace_decay`. -/
theorem oai_wightman_mass_gap_pos_of_joint_existence_tag_laplace_decay
    {g : YangMills.GaugeGroup} (hg : g.IsSimple)
    (hJ : YangMills.JointExistence)
    (p : ℕ → ℕ) (hp : StrictMono p) :
    ∃ (C : YangMills.WilsonFamily g) (q : ℕ → ℕ) (T : YangMills.Hierarchy C),
      T.Properties (p ∘ q) ∧
      (∀ {m : ℝ}, 0 < m →
        (∀ word : List (T.Tag × YangMills.TestFunction),
          let v := (T.theory.fields.vector
            (word.map fun p => (T.toLabel p.1.1 p.1.2, p.2))).1
          ∃ C_v : ℝ, ∀ t : ℝ, 0 ≤ t →
            ‖oaiSpectralLaplace T.theory v (Complex.I * (t : ℂ)) -
              (‖inner ℂ T.theory.fields.vacuum.1 v‖ ^ 2 : ℂ)‖ ≤ C_v * Real.exp (-m * t)) →
        OAIWightmanMassGapPos T.theory) := by
  obtain ⟨C, q, T, hprop, hbase⟩ :=
    oai_wightman_mass_gap_pos_of_joint_existence_laplace_decay hg hJ p hp
  refine ⟨C, q, T, hprop, fun {m} hm hdecay => ?_⟩
  refine hbase hm fun word => ?_
  let tagWord : List (T.Tag × YangMills.TestFunction) :=
    word.map fun p => (Classical.choose (hprop.reconstruction.covers p.1), p.2)
  have hmap : tagWord.map (fun p => (T.toLabel p.1.1 p.1.2, p.2)) = word := by
    dsimp [tagWord]
    induction word with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, ih]
      exact congrArg (· :: rest) (Prod.ext (Classical.choose_spec (hprop.reconstruction.covers p.1)) rfl)
  simpa [hmap] using hdecay tagWord

/-- Boundary-value identification of the real-axis spectral Laplace transform
`oaiSpectralLaplace T.theory (T.theory.fields.vector word).1 (s : ℂ)` with the
`r → 0+` limit of `T.continuation` smeared against `tensorTest` via `T.reconstruction.boundary`. -/
theorem oai_joint_existence_laplace_real_eq_boundary_limit
    {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}
    (T : YangMills.Hierarchy C) (hR : T.Reconstructed)
    (word : List (T.labels.carrier × YangMills.TestFunction)) (s : ℝ)
    (height : Fin (oaiAdjointWord T.theory word ++
      oaiTransformWord T.theory (T.theory.poincare.pureTranslation (s • oaiTimeUnit)) word).length → ℝ)
    (hheight : StrictMono height) :
    let fullWord := oaiAdjointWord T.theory word ++
      oaiTransformWord T.theory (T.theory.poincare.pureTranslation (s • oaiTimeUnit)) word
    let tags : Fin fullWord.length → T.Tag :=
      fun i => Classical.choose (hR.covers (fullWord.get i).1)
    let tests : Fin fullWord.length → YangMills.TestFunction :=
      fun i => (fullWord.get i).2
    Tendsto (fun r => ∫ x : YangMills.Points fullWord.length,
        T.continuation tags (YangMills.Hierarchy.complexShift r height x)
          (YangMills.Hierarchy.spatialPoints x) *
          YangMills.Hierarchy.tensorTest tests x) (𝓝[>] 0)
      (𝓝 (oaiSpectralLaplace T.theory (T.theory.fields.vector word).1 (s : ℂ))) := by
  intro fullWord tags tests
  rw [oaiSpectralLaplace_real_eq_vacuumExpectation T.theory
    hR.axioms.w0 hR.axioms.w1 hR.axioms.w2 word s]
  have hlabels : (fun i : Fin fullWord.length => T.toLabel (tags i).1 (tags i).2) =
      (fun i : Fin fullWord.length => (fullWord.get i).1) := by
    funext i
    exact Classical.choose_spec (hR.covers (fullWord.get i).1)
  simpa [hlabels, tests] using hR.boundary tags height hheight tests

/-- Analytic-extension criterion for `OAIWightmanMassGapPos T.theory`:
if for every tag-word the `r → 0+` boundary limit of `T.continuation` (from `T.reconstruction.boundary`)
admits an upper-half-plane holomorphic continuation `F : ℂ → ℂ` (continuous up to `ℝ`) whose
imaginary-axis values decay at rate `exp (-m * t)`, then Schwarz reflection uniqueness
(`oaiSpectralLaplace_eq_of_real_eq`) forces `F` to agree with `oaiSpectralLaplace`, yielding
`OAIWightmanMassGapPos T.theory`. -/
theorem oai_wightman_mass_gap_pos_of_joint_existence_analytic_extension_decay
    {g : YangMills.GaugeGroup} (hg : g.IsSimple)
    (hJ : YangMills.JointExistence)
    (p : ℕ → ℕ) (hp : StrictMono p) :
    ∃ (C : YangMills.WilsonFamily g) (q : ℕ → ℕ) (T : YangMills.Hierarchy C),
      T.Properties (p ∘ q) ∧
      (∀ {m : ℝ}, 0 < m →
        (∀ word : List (T.Tag × YangMills.TestFunction),
          let labelWord := word.map fun p => (T.toLabel p.1.1 p.1.2, p.2)
          let v := (T.theory.fields.vector labelWord).1
          ∃ F : ℂ → ℂ,
            ContinuousOn F {z : ℂ | 0 ≤ z.im} ∧
            DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
            (∀ s : ℝ,
              let fullWord := oaiAdjointWord T.theory labelWord ++
                oaiTransformWord T.theory (T.theory.poincare.pureTranslation (s • oaiTimeUnit)) labelWord
              let tests : Fin fullWord.length → YangMills.TestFunction :=
                fun i => (fullWord.get i).2
              ∃ (tags : Fin fullWord.length → T.Tag) (height : Fin fullWord.length → ℝ),
                (∀ i : Fin fullWord.length, T.toLabel (tags i).1 (tags i).2 = (fullWord.get i).1) ∧
                StrictMono height ∧
                Tendsto (fun r => ∫ x : YangMills.Points fullWord.length,
                    T.continuation tags (YangMills.Hierarchy.complexShift r height x)
                      (YangMills.Hierarchy.spatialPoints x) *
                      YangMills.Hierarchy.tensorTest tests x) (𝓝[>] 0)
                  (𝓝 (F (s : ℂ)))) ∧
            ∃ C_v : ℝ, ∀ t : ℝ, 0 ≤ t →
              ‖F (Complex.I * (t : ℂ)) -
                (‖inner ℂ T.theory.fields.vacuum.1 v‖ ^ 2 : ℂ)‖ ≤ C_v * Real.exp (-m * t)) →
        OAIWightmanMassGapPos T.theory) := by
  obtain ⟨C, q, T, hprop, hbase⟩ :=
    oai_wightman_mass_gap_pos_of_joint_existence_tag_laplace_decay hg hJ p hp
  refine ⟨C, q, T, hprop, fun {m} hm hF => ?_⟩
  refine hbase hm fun word => ?_
  dsimp only
  obtain ⟨F, hF_cont, hF_diff, hF_bdy, C_v, hF_decay⟩ := hF word
  let labelWord := word.map fun p => (T.toLabel p.1.1 p.1.2, p.2)
  let v := (T.theory.fields.vector labelWord).1
  have hF_real : ∀ s : ℝ, F (s : ℂ) = oaiSpectralLaplace T.theory v (s : ℂ) := by
    intro s
    obtain ⟨tags, height, hlabels, hheight, hlimF⟩ := hF_bdy s
    let fullWord := oaiAdjointWord T.theory labelWord ++
      oaiTransformWord T.theory (T.theory.poincare.pureTranslation (s • oaiTimeUnit)) labelWord
    let tests : Fin fullWord.length → YangMills.TestFunction := fun i => (fullWord.get i).2
    have hlimL : Tendsto (fun r => ∫ x : YangMills.Points fullWord.length,
        T.continuation tags (YangMills.Hierarchy.complexShift r height x)
          (YangMills.Hierarchy.spatialPoints x) *
          YangMills.Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (oaiSpectralLaplace T.theory v (s : ℂ))) := by
      rw [oaiSpectralLaplace_real_eq_vacuumExpectation T.theory
        hprop.reconstruction.axioms.w0 hprop.reconstruction.axioms.w1
        hprop.reconstruction.axioms.w2 labelWord s]
      have hlabels' : (fun i : Fin fullWord.length => T.toLabel (tags i).1 (tags i).2) =
          (fun i : Fin fullWord.length => (fullWord.get i).1) := funext hlabels
      have hb := hprop.reconstruction.boundary tags height hheight tests
      rw [hlabels'] at hb
      exact hb
    exact tendsto_nhds_unique hlimF hlimL
  have hF_uhp := oaiSpectralLaplace_eq_of_real_eq
    T.theory hprop.reconstruction.axioms.w0 v F hF_cont hF_diff hF_real
  refine ⟨C_v, fun t ht => ?_⟩
  have hIm : 0 ≤ (Complex.I * (t : ℂ)).im := by simp [ht]
  rw [← hF_uhp (Complex.I * (t : ℂ)) hIm]
  exact hF_decay t ht

/-- Shifting the second half (`k ≤ i`) of `complexShift r height x` by `w : ℂ` with
`0 ≤ w.im` preserves membership in `YangMills.Hierarchy.orderedTube n` whenever
`0 < r` and `StrictMono height`. -/
theorem complexShift_add_half_mem_orderedTube
    {n : ℕ} (k : ℕ) {r : ℝ} (hr : 0 < r)
    {height : Fin n → ℝ} (hheight : StrictMono height)
    (x : YangMills.Points n) {w : ℂ} (hw : 0 ≤ w.im) :
    (fun i : Fin n =>
      YangMills.Hierarchy.complexShift r height x i + if k ≤ i.val then w else 0) ∈
      YangMills.Hierarchy.orderedTube n := by
  intro i j hij
  have hlt : r * height i < r * height j := mul_lt_mul_of_pos_left (hheight hij) hr
  have hstep : (if k ≤ i.val then w.im else 0) ≤ (if k ≤ j.val then w.im else 0) := by
    by_cases hi : k ≤ i.val
    · have hj : k ≤ j.val := le_trans hi (Nat.le_of_lt hij)
      simp [hi, hj]
    · by_cases hj : k ≤ j.val
      · simp [hi, hj, hw]
      · simp [hi, hj]
  simpa [YangMills.Hierarchy.complexShift, apply_ite Complex.im] using
    add_lt_add_of_lt_of_le hlt hstep

/-- For any `r > 0` and strictly monotone `height`, shifting the second half (`k ≤ i`)
of `complexShift r height x` by `w` gives a holomorphic function of `w` on the upper
half-plane `{w : ℂ | 0 < w.im}` by `hR.analytic`. -/
theorem differentiableOn_continuation_half_shift
    {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}
    (T : YangMills.Hierarchy C) (hR : T.Reconstructed)
    {n : ℕ} (k : ℕ) (tags : Fin n → T.Tag)
    {r : ℝ} (hr : 0 < r)
    {height : Fin n → ℝ} (hheight : StrictMono height)
    (x : YangMills.Points n) :
    DifferentiableOn ℂ
      (fun w : ℂ => T.continuation tags
        (fun i : Fin n =>
          YangMills.Hierarchy.complexShift r height x i + if k ≤ i.val then w else 0)
        (YangMills.Hierarchy.spatialPoints x))
      {w : ℂ | 0 < w.im} := by
  let φ : ℂ → YangMills.Hierarchy.OPEComplexTimes n := fun w i =>
    YangMills.Hierarchy.complexShift r height x i + if k ≤ i.val then w else 0
  have hφ_diff : Differentiable ℂ φ := by
    refine differentiable_pi.2 fun i => ?_
    by_cases hi : k ≤ i.val
    · simp only [φ, hi, ↓reduceIte]
      exact (differentiable_const _).add differentiable_id
    · simp only [φ, hi, ↓reduceIte]
      exact differentiable_const _
  have hφ_maps : Set.MapsTo φ {w : ℂ | 0 < w.im} (YangMills.Hierarchy.orderedTube n) :=
    fun w hw => complexShift_add_half_mem_orderedTube k hr hheight x (le_of_lt hw)
  exact DifferentiableOn.comp
    (g := fun z => T.continuation tags z (YangMills.Hierarchy.spatialPoints x))
    (f := φ) (hR.analytic tags (YangMills.Hierarchy.spatialPoints x))
    hφ_diff.differentiableOn hφ_maps

/-- From `hprop.wilson` (`C.Converges (p ∘ q) (fun v => T.correlation none (T.project ∘ v))`),
any uniform bound `‖C.smear N ((p ∘ q) k) v t‖ ≤ B` holding eventually in `N` for all
sufficiently large volume indices `k` passes to the continuum unselected correlation
`‖∫ x, t x * T.correlation none (T.project ∘ v) x‖ ≤ B`. -/
theorem oai_unselected_correlation_bound_of_wilson_smear
    {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}
    (T : YangMills.Hierarchy C) (order : ℕ → ℕ)
    (hwilson : C.Converges order (fun v => T.correlation none (T.project ∘ v)))
    {n : ℕ} (v : Fin n → C.Token) (t : YangMills.WilsonFamily.SeparatedTest n)
    {B : ℝ}
    (hbound : ∀ᶠ k : ℕ in Filter.atTop, ∀ᶠ N : ℕ in Filter.atTop,
      ‖C.smear N (order k) v t‖ ≤ B) :
    ‖∫ x : YangMills.Points n, t x * T.correlation none (T.project ∘ v) x‖ ≤ B := by
  obtain ⟨hsuit, row, hrow, hlim⟩ := hwilson n v t
  have hrow_bound : ∀ᶠ k : ℕ in Filter.atTop, ‖row (order k)‖ ≤ B := by
    filter_upwards [hsuit, hbound] with k hksuit hkN
    have htend := (continuous_norm.continuousAt.tendsto.comp (hrow (order k) hksuit))
    exact le_of_tendsto htend hkN
  have hnorm_lim : Filter.Tendsto (fun k => ‖row (order k)‖) Filter.atTop
      (nhds ‖∫ x : YangMills.Points n, t x * T.correlation none (T.project ∘ v) x‖) :=
    continuous_norm.continuousAt.tendsto.comp hlim
  exact le_of_tendsto hnorm_lim hrow_bound

/-- Connected two-block version of `oai_unselected_correlation_bound_of_wilson_smear`:
any bound on the Wilson-lattice connected covariance `C.smear N (order k) v₁₂ t₁₂ -
C.smear N (order k) v₁ t₁ * C.smear N (order k) v₂ t₂` holding eventually in `N` for all
sufficiently large `k` passes to the continuum unselected correlation covariance. -/
theorem oai_unselected_covariance_bound_of_wilson_smear
    {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}
    (T : YangMills.Hierarchy C) (order : ℕ → ℕ)
    (hwilson : C.Converges order (fun v => T.correlation none (T.project ∘ v)))
    {n₁ n₂ n₁₂ : ℕ}
    (v₁ : Fin n₁ → C.Token) (t₁ : YangMills.WilsonFamily.SeparatedTest n₁)
    (v₂ : Fin n₂ → C.Token) (t₂ : YangMills.WilsonFamily.SeparatedTest n₂)
    (v₁₂ : Fin n₁₂ → C.Token) (t₁₂ : YangMills.WilsonFamily.SeparatedTest n₁₂)
    {B : ℝ}
    (hbound : ∀ᶠ k : ℕ in Filter.atTop, ∀ᶠ N : ℕ in Filter.atTop,
      ‖C.smear N (order k) v₁₂ t₁₂ -
        C.smear N (order k) v₁ t₁ * C.smear N (order k) v₂ t₂‖ ≤ B) :
    ‖(∫ x : YangMills.Points n₁₂, t₁₂ x * T.correlation none (T.project ∘ v₁₂) x) -
      (∫ x₁ : YangMills.Points n₁, t₁ x₁ * T.correlation none (T.project ∘ v₁) x₁) *
        (∫ x₂ : YangMills.Points n₂, t₂ x₂ * T.correlation none (T.project ∘ v₂) x₂)‖ ≤ B := by
  obtain ⟨hsuit₁, row₁, hrow₁, hlim₁⟩ := hwilson n₁ v₁ t₁
  obtain ⟨hsuit₂, row₂, hrow₂, hlim₂⟩ := hwilson n₂ v₂ t₂
  obtain ⟨hsuit₁₂, row₁₂, hrow₁₂, hlim₁₂⟩ := hwilson n₁₂ v₁₂ t₁₂
  have hrow_bound : ∀ᶠ k : ℕ in Filter.atTop,
      ‖row₁₂ (order k) - row₁ (order k) * row₂ (order k)‖ ≤ B := by
    filter_upwards [hsuit₁, hsuit₂, hsuit₁₂, hbound] with k hs₁ hs₂ hs₁₂ hkN
    have hsub : Filter.Tendsto
        (fun N => C.smear N (order k) v₁₂ t₁₂ -
          C.smear N (order k) v₁ t₁ * C.smear N (order k) v₂ t₂)
        Filter.atTop (nhds (row₁₂ (order k) - row₁ (order k) * row₂ (order k))) :=
      (hrow₁₂ (order k) hs₁₂).sub ((hrow₁ (order k) hs₁).mul (hrow₂ (order k) hs₂))
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hsub) hkN
  have hnorm_lim : Filter.Tendsto
      (fun k => ‖row₁₂ (order k) - row₁ (order k) * row₂ (order k)‖) Filter.atTop
      (nhds ‖(∫ x : YangMills.Points n₁₂, t₁₂ x * T.correlation none (T.project ∘ v₁₂) x) -
        (∫ x₁ : YangMills.Points n₁, t₁ x₁ * T.correlation none (T.project ∘ v₁) x₁) *
          (∫ x₂ : YangMills.Points n₂, t₂ x₂ * T.correlation none (T.project ∘ v₂) x₂)‖) :=
    continuous_norm.continuousAt.tendsto.comp (hlim₁₂.sub (hlim₁.mul hlim₂))
  exact le_of_tendsto hnorm_lim hrow_bound

/-- Clean wrapper identifying the continuum selected correlation at time-ordered Euclidean
configurations `x` with `T.continuation` at `imaginaryTimes x`, and equating the unselected
correlation at separated configurations with the `T.phaseMeasure` mixture. -/
theorem oai_selected_correlation_eq_continuation_root
    {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}
    (T : YangMills.Hierarchy C) (hR : T.Reconstructed)
    {n : ℕ} (v : Fin n → T.Tag) (x : YangMills.Points n)
    (hx_ord : StrictMono fun i => YangMills.time (x i)) :
    T.correlation (some T.selected) v x =
      T.continuation v (YangMills.Hierarchy.imaginaryTimes x)
        (YangMills.Hierarchy.spatialPoints x) :=
  (hR.root v x hx_ord).symm

/-- Scaling the Euclidean times of a strictly time-ordered configuration `x` by any `z : ℂ`
in the upper half-plane `{z : ℂ | 0 < z.im}` lands in `YangMills.Hierarchy.orderedTube n`.
At `z = Complex.I`, this is `YangMills.Hierarchy.imaginaryTimes x`. -/
theorem complexTimeScale_mem_orderedTube
    {n : ℕ} (x : YangMills.Points n)
    (hx_ord : StrictMono fun i => YangMills.time (x i))
    {z : ℂ} (hz : 0 < z.im) :
    (fun i : Fin n => z * (YangMills.time (x.ofLp i) : ℂ)) ∈
      YangMills.Hierarchy.orderedTube n := by
  intro i j hij
  have hlt : YangMills.time (x.ofLp i) < YangMills.time (x.ofLp j) := hx_ord hij
  simpa [Complex.mul_im] using mul_lt_mul_of_pos_left hlt hz

/-- For any strictly time-ordered `x`, `z ↦ T.continuation v (fun i => z * time (x i)) (spatialPoints x)`
is holomorphic on the entire upper half-plane `{z : ℂ | 0 < z.im}` by `hR.analytic`. -/
theorem differentiableOn_continuation_timeScale
    {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}
    (T : YangMills.Hierarchy C) (hR : T.Reconstructed)
    {n : ℕ} (v : Fin n → T.Tag) (x : YangMills.Points n)
    (hx_ord : StrictMono fun i => YangMills.time (x i)) :
    DifferentiableOn ℂ
      (fun z : ℂ => T.continuation v
        (fun i : Fin n => z * (YangMills.time (x.ofLp i) : ℂ))
        (YangMills.Hierarchy.spatialPoints x))
      {z : ℂ | 0 < z.im} := by
  let ψ : ℂ → YangMills.Hierarchy.OPEComplexTimes n := fun z i =>
    z * (YangMills.time (x.ofLp i) : ℂ)
  have hψ_diff : Differentiable ℂ ψ := by
    refine differentiable_pi.2 fun i => ?_
    exact differentiable_id.mul (differentiable_const _)
  have hψ_maps : Set.MapsTo ψ {z : ℂ | 0 < z.im} (YangMills.Hierarchy.orderedTube n) :=
    fun z hz => complexTimeScale_mem_orderedTube x hx_ord hz
  exact DifferentiableOn.comp
    (g := fun w => T.continuation v w (YangMills.Hierarchy.spatialPoints x))
    (f := ψ) (hR.analytic v (YangMills.Hierarchy.spatialPoints x))
    hψ_diff.differentiableOn hψ_maps

/-- At `z = Complex.I`, the upper-half-plane Wick-rotation continuation
`z ↦ T.continuation v (fun i => z * time (x i)) (spatialPoints x)` evaluates to the
selected Euclidean correlation `T.correlation (some T.selected) v x`. -/
theorem continuation_timeScale_at_I_eq_selected_correlation
    {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}
    (T : YangMills.Hierarchy C) (hR : T.Reconstructed)
    {n : ℕ} (v : Fin n → T.Tag) (x : YangMills.Points n)
    (hx_ord : StrictMono fun i => YangMills.time (x i)) :
    T.continuation v (fun i : Fin n => Complex.I * (YangMills.time (x.ofLp i) : ℂ))
        (YangMills.Hierarchy.spatialPoints x) =
      T.correlation (some T.selected) v x := by
  have himag : (fun i : Fin n => Complex.I * (YangMills.time (x.ofLp i) : ℂ)) =
      YangMills.Hierarchy.imaginaryTimes x := by
    funext i
    simp [YangMills.Hierarchy.imaginaryTimes, mul_comm]
  rw [himag]
  exact hR.root v x hx_ord

/-- Euclidean Schwinger-decay criterion for `OAIWightmanMassGapPos T.theory`:
if for each `T.Tag` word the `r → 0+` boundary limit of `T.continuation` admits an
upper-half-plane continuation `F : ℂ → ℂ` (continuous up to `ℝ`) whose connected
imaginary-axis value `F (I * t) - ‖⟪Ω, v⟫‖²` is represented by a connected Euclidean
Schwinger quantity `S_conn t` decaying as `C_v * exp (-m * t)`, then
`OAIWightmanMassGapPos T.theory`. -/
theorem oai_wightman_mass_gap_pos_of_joint_existence_schwinger_decay
    {g : YangMills.GaugeGroup} (hg : g.IsSimple)
    (hJ : YangMills.JointExistence)
    (p : ℕ → ℕ) (hp : StrictMono p) :
    ∃ (C : YangMills.WilsonFamily g) (q : ℕ → ℕ) (T : YangMills.Hierarchy C),
      T.Properties (p ∘ q) ∧
      (∀ {m : ℝ}, 0 < m →
        (∀ word : List (T.Tag × YangMills.TestFunction),
          let labelWord := word.map fun p => (T.toLabel p.1.1 p.1.2, p.2)
          let v := (T.theory.fields.vector labelWord).1
          ∃ (F : ℂ → ℂ) (S_conn : ℝ → ℂ),
            ContinuousOn F {z : ℂ | 0 ≤ z.im} ∧
            DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
            (∀ s : ℝ,
              let fullWord := oaiAdjointWord T.theory labelWord ++
                oaiTransformWord T.theory (T.theory.poincare.pureTranslation (s • oaiTimeUnit)) labelWord
              let tests : Fin fullWord.length → YangMills.TestFunction :=
                fun i => (fullWord.get i).2
              ∃ (tags : Fin fullWord.length → T.Tag) (height : Fin fullWord.length → ℝ),
                (∀ i : Fin fullWord.length, T.toLabel (tags i).1 (tags i).2 = (fullWord.get i).1) ∧
                StrictMono height ∧
                Tendsto (fun r => ∫ x : YangMills.Points fullWord.length,
                    T.continuation tags (YangMills.Hierarchy.complexShift r height x)
                      (YangMills.Hierarchy.spatialPoints x) *
                      YangMills.Hierarchy.tensorTest tests x) (𝓝[>] 0)
                  (𝓝 (F (s : ℂ)))) ∧
            (∀ t : ℝ, 0 ≤ t →
              F (Complex.I * (t : ℂ)) - (‖inner ℂ T.theory.fields.vacuum.1 v‖ ^ 2 : ℂ) = S_conn t) ∧
            ∃ C_v : ℝ, ∀ t : ℝ, 0 ≤ t → ‖S_conn t‖ ≤ C_v * Real.exp (-m * t)) →
        OAIWightmanMassGapPos T.theory) := by
  obtain ⟨C, q, T, hprop, hbase⟩ :=
    oai_wightman_mass_gap_pos_of_joint_existence_analytic_extension_decay hg hJ p hp
  refine ⟨C, q, T, hprop, fun {m} hm hS => ?_⟩
  refine hbase hm fun word => ?_
  dsimp only
  obtain ⟨F, S_conn, hF_cont, hF_diff, hF_bdy, hF_rep, C_v, hS_decay⟩ := hS word
  refine ⟨F, hF_cont, hF_diff, hF_bdy, C_v, fun t ht => ?_⟩
  rw [hF_rep t ht]
  exact hS_decay t ht

/-- Smeared `T.reconstruction.mixture` identity: for any separated test `t : SeparatedTest n`
and `T.Tag`-word `a`, integrating `t x * T.correlation (some i) a x` against `T.phaseMeasure`
recovers the smeared unselected correlation `∫ x, t x * T.correlation none a x`. -/
theorem oai_smeared_mixture_eq
    {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}
    (T : YangMills.Hierarchy C) (hR : T.Reconstructed)
    {n : ℕ} (a : Fin n → T.Tag) (t : YangMills.WilsonFamily.SeparatedTest n)
    (hint : MeasureTheory.Integrable
      (Function.uncurry fun (i : T.Character) (x : YangMills.Points n) =>
        t x * T.correlation (some i) a x)
      (T.phaseMeasure.prod MeasureTheory.volume)) :
    (∫ i : T.Character, (∫ x : YangMills.Points n, t x * T.correlation (some i) a x)
        ∂T.phaseMeasure) =
      ∫ x : YangMills.Points n, t x * T.correlation none a x := by
  haveI : MeasureTheory.IsProbabilityMeasure T.phaseMeasure := hR.normalized
  have hpt : ∀ x : YangMills.Points n,
      t x * T.correlation none a x =
        ∫ i : T.Character, t x * T.correlation (some i) a x ∂T.phaseMeasure := by
    intro x
    by_cases hx : x ∈ YangMills.WilsonFamily.separated n
    · rw [← hR.mixture a x hx, MeasureTheory.integral_const_mul]
    · have hnot : x ∉ Function.support t :=
        fun h => hx (t.tsupport_subset (subset_closure h))
      have ht0 : t x = 0 := Function.notMem_support.mp hnot
      simp [ht0]
  rw [MeasureTheory.integral_integral_swap hint]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => (hpt x).symm)

/-- Full-support character vanishing: if a continuous nonnegative observable `g : T.Character → ℝ`
has `∫ i, g i ∂T.phaseMeasure = 0`, then `g i = 0` for every character `i` (in particular
`g T.selected = 0`), by `T.reconstruction.fullSupport`. -/
theorem oai_character_eq_zero_of_integral_eq_zero
    {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}
    (T : YangMills.Hierarchy C) (hR : T.Reconstructed)
    (φ : T.Character → ℝ) (hφ_cont : Continuous φ)
    (hφ_nonneg : ∀ i, 0 ≤ φ i)
    (hφ_int : (∫ i, φ i ∂T.phaseMeasure) = 0) :
    ∀ i : T.Character, φ i = 0 := by
  haveI : MeasureTheory.IsProbabilityMeasure T.phaseMeasure := hR.normalized
  haveI : T.phaseMeasure.IsOpenPosMeasure := hR.fullSupport
  have hint : MeasureTheory.Integrable φ T.phaseMeasure := hφ_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace φ)
  have hae : φ =ᵐ[T.phaseMeasure] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall hφ_nonneg) hint).mp hφ_int
  intro i
  by_contra hi
  have hpos : 0 < φ i := lt_of_le_of_ne (hφ_nonneg i) (Ne.symm hi)
  have hU_open : IsOpen {j : T.Character | 0 < φ j} := isOpen_lt continuous_const hφ_cont
  have hU_pos : 0 < T.phaseMeasure {j : T.Character | 0 < φ j} :=
    hU_open.measure_pos T.phaseMeasure ⟨i, hpos⟩
  have hU_zero : T.phaseMeasure {j : T.Character | 0 < φ j} = 0 :=
    MeasureTheory.measure_mono_null (fun j hj => ne_of_gt hj) (MeasureTheory.ae_iff.mp hae)
  exact hU_pos.ne' hU_zero

/-- End-to-end Wilson-to-phase-mixture covariance bound: combining `hprop.wilson`
(`oai_unselected_covariance_bound_of_wilson_smear`) and `hprop.reconstruction.mixture`
(`oai_smeared_mixture_eq`), any bound `≤ B` on the Wilson-lattice connected smear
covariance passes directly to the `T.phaseMeasure`-averaged connected correlation. -/
theorem oai_phase_mixture_covariance_bound_of_wilson_smear
    {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}
    (T : YangMills.Hierarchy C) (order : ℕ → ℕ)
    (hwilson : C.Converges order (fun v => T.correlation none (T.project ∘ v)))
    (hR : T.Reconstructed)
    {n₁ n₂ n₁₂ : ℕ}
    (v₁ : Fin n₁ → C.Token) (t₁ : YangMills.WilsonFamily.SeparatedTest n₁)
    (v₂ : Fin n₂ → C.Token) (t₂ : YangMills.WilsonFamily.SeparatedTest n₂)
    (v₁₂ : Fin n₁₂ → C.Token) (t₁₂ : YangMills.WilsonFamily.SeparatedTest n₁₂)
    (hint₁ : MeasureTheory.Integrable
      (Function.uncurry fun (i : T.Character) (x : YangMills.Points n₁) =>
        t₁ x * T.correlation (some i) (T.project ∘ v₁) x)
      (T.phaseMeasure.prod MeasureTheory.volume))
    (hint₂ : MeasureTheory.Integrable
      (Function.uncurry fun (i : T.Character) (x : YangMills.Points n₂) =>
        t₂ x * T.correlation (some i) (T.project ∘ v₂) x)
      (T.phaseMeasure.prod MeasureTheory.volume))
    (hint₁₂ : MeasureTheory.Integrable
      (Function.uncurry fun (i : T.Character) (x : YangMills.Points n₁₂) =>
        t₁₂ x * T.correlation (some i) (T.project ∘ v₁₂) x)
      (T.phaseMeasure.prod MeasureTheory.volume))
    {B : ℝ}
    (hbound : ∀ᶠ k : ℕ in Filter.atTop, ∀ᶠ N : ℕ in Filter.atTop,
      ‖C.smear N (order k) v₁₂ t₁₂ -
        C.smear N (order k) v₁ t₁ * C.smear N (order k) v₂ t₂‖ ≤ B) :
    ‖(∫ i : T.Character, (∫ x : YangMills.Points n₁₂,
        t₁₂ x * T.correlation (some i) (T.project ∘ v₁₂) x) ∂T.phaseMeasure) -
      (∫ i : T.Character, (∫ x₁ : YangMills.Points n₁,
        t₁ x₁ * T.correlation (some i) (T.project ∘ v₁) x₁) ∂T.phaseMeasure) *
        (∫ i : T.Character, (∫ x₂ : YangMills.Points n₂,
          t₂ x₂ * T.correlation (some i) (T.project ∘ v₂) x₂) ∂T.phaseMeasure)‖ ≤ B := by
  rw [oai_smeared_mixture_eq T hR (T.project ∘ v₁₂) t₁₂ hint₁₂,
      oai_smeared_mixture_eq T hR (T.project ∘ v₁) t₁ hint₁,
      oai_smeared_mixture_eq T hR (T.project ∘ v₂) t₂ hint₂]
  exact oai_unselected_covariance_bound_of_wilson_smear T order hwilson v₁ t₁ v₂ t₂ v₁₂ t₁₂ hbound

/-- Local de-mixing witness via `T.reconstruction.fullSupport`: for any continuous nonnegative
character observable `φ : T.Character → ℝ` with `∫ i, φ i ∂T.phaseMeasure ≤ B` and any
open neighborhood `U` of `T.selected` (or any nonempty open `U`), there exists a character
`i ∈ U` with `φ i ≤ B / (T.phaseMeasure U).toReal`. -/
theorem oai_character_exists_le_of_mixture_le
    {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}
    (T : YangMills.Hierarchy C) (hR : T.Reconstructed)
    (φ : T.Character → ℝ) (hφ_cont : Continuous φ)
    (hφ_nonneg : ∀ i, 0 ≤ φ i)
    {B : ℝ} (hB : (∫ i, φ i ∂T.phaseMeasure) ≤ B)
    {U : Set T.Character} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ i ∈ U, φ i ≤ B / (T.phaseMeasure U).toReal := by
  haveI : MeasureTheory.IsProbabilityMeasure T.phaseMeasure := hR.normalized
  haveI : T.phaseMeasure.IsOpenPosMeasure := hR.fullSupport
  have hint : MeasureTheory.Integrable φ T.phaseMeasure :=
    hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  have hμ_pos : 0 < T.phaseMeasure U := hU_open.measure_pos T.phaseMeasure hU_ne
  have hμ_ne_top : T.phaseMeasure U ≠ ⊤ := MeasureTheory.measure_ne_top T.phaseMeasure U
  have hμ_real_pos : 0 < (T.phaseMeasure U).toReal :=
    ENNReal.toReal_pos hμ_pos.ne' hμ_ne_top
  by_contra h
  push_neg at h
  let c : ℝ := B / (T.phaseMeasure U).toReal
  have hc_int : (∫ _ in U, c ∂T.phaseMeasure) = B := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul,
      MeasureTheory.Measure.real_def, mul_div_cancel₀ B hμ_real_pos.ne']
  have hle : ∫ i in U, φ i ∂T.phaseMeasure ≤ ∫ i, φ i ∂T.phaseMeasure :=
    MeasureTheory.setIntegral_le_integral hint (Filter.Eventually.of_forall hφ_nonneg)
  have hsub_le : ∫ i in U, (φ i - c) ∂T.phaseMeasure ≤ 0 := by
    rw [MeasureTheory.integral_sub hint.integrableOn (MeasureTheory.integrable_const c).integrableOn,
      hc_int]
    linarith
  have hsub_nonneg : 0 ≤ ∫ i in U, (φ i - c) ∂T.phaseMeasure :=
    MeasureTheory.setIntegral_nonneg hU_open.measurableSet fun i hi => sub_nonneg.mpr (h i hi).le
  have hsub_zero : ∫ i in U, (φ i - c) ∂T.phaseMeasure = 0 := le_antisymm hsub_le hsub_nonneg
  have hae : (fun i => φ i - c) =ᵐ[T.phaseMeasure.restrict U] 0 :=
    (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
      (MeasureTheory.ae_restrict_of_forall_mem hU_open.measurableSet fun i hi =>
        sub_nonneg.mpr (h i hi).le)
      (hint.integrableOn.sub (MeasureTheory.integrable_const c).integrableOn)).mp hsub_zero
  have hU_zero : T.phaseMeasure U = 0 := by
    have hae' : ∀ᵐ i ∂T.phaseMeasure, i ∈ U → φ i - c = 0 :=
      (MeasureTheory.ae_restrict_iff' hU_open.measurableSet).mp hae
    have hnull : T.phaseMeasure {i | ¬ (i ∈ U → φ i - c = 0)} = 0 :=
      MeasureTheory.ae_iff.mp hae'
    have hsub_set : U ⊆ {i | ¬ (i ∈ U → φ i - c = 0)} :=
      fun i hi himp => sub_ne_zero.mpr (h i hi).ne' (himp hi)
    exact MeasureTheory.measure_mono_null hsub_set hnull
  exact hμ_pos.ne' hU_zero

/-- Selected-root Euclidean Schwinger-decay criterion for `OAIWightmanMassGapPos T.theory`:
specializes `oai_wightman_mass_gap_pos_of_joint_existence_schwinger_decay` to the case
where the connected imaginary-axis value `F (I * t) - ‖⟪Ω, v⟫‖²` is given by an integral
of `T.continuation` at `imaginaryTimes x` (equated to `T.correlation (some T.selected)`
by `T.reconstruction.root`) against a time-ordered test kernel `κ t`, and that integral
decays at rate `exp (-m * t)`. -/
theorem oai_wightman_mass_gap_pos_of_joint_existence_selected_root_decay
    {g : YangMills.GaugeGroup} (hg : g.IsSimple)
    (hJ : YangMills.JointExistence)
    (p : ℕ → ℕ) (hp : StrictMono p) :
    ∃ (C : YangMills.WilsonFamily g) (q : ℕ → ℕ) (T : YangMills.Hierarchy C),
      T.Properties (p ∘ q) ∧
      (∀ {m : ℝ}, 0 < m →
        (∀ word : List (T.Tag × YangMills.TestFunction),
          let labelWord := word.map fun p => (T.toLabel p.1.1 p.1.2, p.2)
          let v := (T.theory.fields.vector labelWord).1
          ∃ (F : ℂ → ℂ) (n_e : ℕ) (tags_e : Fin n_e → T.Tag)
            (κ : ℝ → YangMills.Points n_e → ℂ),
            ContinuousOn F {z : ℂ | 0 ≤ z.im} ∧
            DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
            (∀ s : ℝ,
              let fullWord := oaiAdjointWord T.theory labelWord ++
                oaiTransformWord T.theory (T.theory.poincare.pureTranslation (s • oaiTimeUnit)) labelWord
              let tests : Fin fullWord.length → YangMills.TestFunction :=
                fun i => (fullWord.get i).2
              ∃ (tags : Fin fullWord.length → T.Tag) (height : Fin fullWord.length → ℝ),
                (∀ i : Fin fullWord.length, T.toLabel (tags i).1 (tags i).2 = (fullWord.get i).1) ∧
                StrictMono height ∧
                Tendsto (fun r => ∫ x : YangMills.Points fullWord.length,
                    T.continuation tags (YangMills.Hierarchy.complexShift r height x)
                      (YangMills.Hierarchy.spatialPoints x) *
                      YangMills.Hierarchy.tensorTest tests x) (𝓝[>] 0)
                  (𝓝 (F (s : ℂ)))) ∧
            (∀ t : ℝ, 0 ≤ t → ∀ x : YangMills.Points n_e,
              κ t x ≠ 0 → StrictMono fun i => YangMills.time (x i)) ∧
            (∀ t : ℝ, 0 ≤ t →
              F (Complex.I * (t : ℂ)) - (‖inner ℂ T.theory.fields.vacuum.1 v‖ ^ 2 : ℂ) =
                ∫ x : YangMills.Points n_e,
                  T.correlation (some T.selected) tags_e x * κ t x) ∧
            ∃ C_v : ℝ, ∀ t : ℝ, 0 ≤ t →
              ‖∫ x : YangMills.Points n_e,
                T.continuation tags_e (YangMills.Hierarchy.imaginaryTimes x)
                  (YangMills.Hierarchy.spatialPoints x) * κ t x‖ ≤
                C_v * Real.exp (-m * t)) →
        OAIWightmanMassGapPos T.theory) := by
  obtain ⟨C, q, T, hprop, hbase⟩ :=
    oai_wightman_mass_gap_pos_of_joint_existence_schwinger_decay hg hJ p hp
  refine ⟨C, q, T, hprop, fun {m} hm hR => ?_⟩
  refine hbase hm fun word => ?_
  dsimp only
  obtain ⟨F, n_e, tags_e, κ, hF_cont, hF_diff, hF_bdy, hκ_ord, hF_rep, C_v, hdecay⟩ := hR word
  let S_conn : ℝ → ℂ := fun t =>
    ∫ x : YangMills.Points n_e, T.correlation (some T.selected) tags_e x * κ t x
  refine ⟨F, S_conn, hF_cont, hF_diff, hF_bdy, hF_rep, C_v, fun t ht => ?_⟩
  have hcongr : S_conn t = ∫ x : YangMills.Points n_e,
      T.continuation tags_e (YangMills.Hierarchy.imaginaryTimes x)
        (YangMills.Hierarchy.spatialPoints x) * κ t x := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : κ t x = 0
    · simp [hx]
    · dsimp only
      rw [oai_selected_correlation_eq_continuation_root T hprop.reconstruction tags_e x (hκ_ord t ht x hx)]
  rw [hcongr]
  exact hdecay t ht

/-- Direct selected-root Euclidean Schwinger-decay criterion for `OAIWightmanMassGapPos T.theory`:
eliminates the auxiliary analytic continuation `F` by using `oaiSpectralLaplace T.theory v`
directly (which is already continuous on `{z : ℂ | 0 ≤ z.im}`, holomorphic on `{z : ℂ | 0 < z.im}`,
and equal on `ℝ` to the `r → 0+` boundary limit of `T.continuation` by
`oai_joint_existence_laplace_real_eq_boundary_limit`). -/
theorem oai_wightman_mass_gap_pos_of_joint_existence_direct_schwinger_decay
    {g : YangMills.GaugeGroup} (hg : g.IsSimple)
    (hJ : YangMills.JointExistence)
    (p : ℕ → ℕ) (hp : StrictMono p) :
    ∃ (C : YangMills.WilsonFamily g) (q : ℕ → ℕ) (T : YangMills.Hierarchy C),
      T.Properties (p ∘ q) ∧
      (∀ {m : ℝ}, 0 < m →
        (∀ word : List (T.Tag × YangMills.TestFunction),
          let labelWord := word.map fun p => (T.toLabel p.1.1 p.1.2, p.2)
          let v := (T.theory.fields.vector labelWord).1
          ∃ (n_e : ℕ) (tags_e : Fin n_e → T.Tag) (κ : ℝ → YangMills.Points n_e → ℂ),
            (∀ t : ℝ, 0 ≤ t → ∀ x : YangMills.Points n_e,
              κ t x ≠ 0 → StrictMono fun i => YangMills.time (x i)) ∧
            (∀ t : ℝ, 0 ≤ t →
              oaiSpectralLaplace T.theory v (Complex.I * (t : ℂ)) -
                (‖inner ℂ T.theory.fields.vacuum.1 v‖ ^ 2 : ℂ) =
                ∫ x : YangMills.Points n_e,
                  T.correlation (some T.selected) tags_e x * κ t x) ∧
            ∃ C_v : ℝ, ∀ t : ℝ, 0 ≤ t →
              ‖∫ x : YangMills.Points n_e,
                T.continuation tags_e (YangMills.Hierarchy.imaginaryTimes x)
                  (YangMills.Hierarchy.spatialPoints x) * κ t x‖ ≤
                C_v * Real.exp (-m * t)) →
        OAIWightmanMassGapPos T.theory) := by
  obtain ⟨C, q, T, hprop, hbase⟩ :=
    oai_wightman_mass_gap_pos_of_joint_existence_tag_laplace_decay hg hJ p hp
  refine ⟨C, q, T, hprop, fun {m} hm hR => ?_⟩
  refine hbase hm fun word => ?_
  dsimp only
  obtain ⟨n_e, tags_e, κ, hκ_ord, hL_rep, C_v, hdecay⟩ := hR word
  refine ⟨C_v, fun t ht => ?_⟩
  rw [hL_rep t ht]
  have hcongr : (∫ x : YangMills.Points n_e,
      T.correlation (some T.selected) tags_e x * κ t x) =
      ∫ x : YangMills.Points n_e,
        T.continuation tags_e (YangMills.Hierarchy.imaginaryTimes x)
          (YangMills.Hierarchy.spatialPoints x) * κ t x := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : κ t x = 0
    · simp [hx]
    · dsimp only
      rw [oai_selected_correlation_eq_continuation_root T hprop.reconstruction tags_e x
        (hκ_ord t ht x hx)]
  rw [hcongr]
  exact hdecay t ht

/-- Unconditional existence of a positive block count `G₀` satisfying the
`Sadic4DSingletonColumnWitness.enoughGroups` threshold `1 + debit * beta ^ m ≤ δ * groups + η`
for all `groups ≥ G₀` whenever `0 < δ` and `0 ≤ η`. -/
theorem sadic_4d_enough_groups_exists
    (debit beta : ℝ) (m : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) :
    ∃ G₀ : ℕ, 0 < G₀ ∧ ∀ groups : ℕ, G₀ ≤ groups →
      1 + debit * beta ^ m ≤ δ * (groups : ℝ) + η := by
  obtain ⟨G₀, hG₀⟩ := exists_nat_gt ((1 + debit * beta ^ m) / δ)
  refine ⟨max G₀ 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right G₀ 1), fun groups hgrp => ?_⟩
  have hG₀_le : (G₀ : ℝ) ≤ (groups : ℝ) := by exact_mod_cast le_trans (le_max_left G₀ 1) hgrp
  have h1 : 1 + debit * beta ^ m < δ * (G₀ : ℝ) := (div_lt_iff₀ hδ).mp hG₀ |>.trans_eq (mul_comm _ _)
  have h2 : δ * (G₀ : ℝ) ≤ δ * (groups : ℝ) := mul_le_mul_of_nonneg_left hG₀_le hδ.le
  linarith

/-- Finite-lattice Wilson-smear covariance criterion for `OAIWightmanMassGapPos T.theory`:
combining `oai_unselected_covariance_bound_of_wilson_smear` (`hprop.wilson`) with
`oai_wightman_mass_gap_pos_of_joint_existence_tag_laplace_decay`, if for each `T.Tag` word
the connected imaginary-axis Laplace value `oaiSpectralLaplace T.theory v (I * t) - ‖⟪Ω, v⟫‖²`
is realized by continuum `T.correlation none` covariance blocks whose finite-lattice
`C.smear` covariances decay at rate `C_v * exp (-m * t)` uniformly in `N` along `(p ∘ q) k`,
then `OAIWightmanMassGapPos T.theory`. -/
theorem oai_wightman_mass_gap_pos_of_joint_existence_wilson_smear_decay
    {g : YangMills.GaugeGroup} (hg : g.IsSimple)
    (hJ : YangMills.JointExistence)
    (p : ℕ → ℕ) (hp : StrictMono p) :
    ∃ (C : YangMills.WilsonFamily g) (q : ℕ → ℕ) (T : YangMills.Hierarchy C),
      T.Properties (p ∘ q) ∧
      (∀ {m : ℝ}, 0 < m →
        (∀ word : List (T.Tag × YangMills.TestFunction),
          let labelWord := word.map fun p => (T.toLabel p.1.1 p.1.2, p.2)
          let v := (T.theory.fields.vector labelWord).1
          ∃ C_v : ℝ, ∀ t : ℝ, 0 ≤ t →
            ∃ (n₁ n₂ n₁₂ : ℕ)
              (v₁ : Fin n₁ → C.Token) (t₁ : YangMills.WilsonFamily.SeparatedTest n₁)
              (v₂ : Fin n₂ → C.Token) (t₂ : YangMills.WilsonFamily.SeparatedTest n₂)
              (v₁₂ : Fin n₁₂ → C.Token) (t₁₂ : YangMills.WilsonFamily.SeparatedTest n₁₂),
              oaiSpectralLaplace T.theory v (Complex.I * (t : ℂ)) -
                (‖inner ℂ T.theory.fields.vacuum.1 v‖ ^ 2 : ℂ) =
                (∫ x : YangMills.Points n₁₂, t₁₂ x * T.correlation none (T.project ∘ v₁₂) x) -
                  (∫ x₁ : YangMills.Points n₁, t₁ x₁ * T.correlation none (T.project ∘ v₁) x₁) *
                    (∫ x₂ : YangMills.Points n₂, t₂ x₂ * T.correlation none (T.project ∘ v₂) x₂) ∧
              (∀ᶠ k : ℕ in Filter.atTop, ∀ᶠ N : ℕ in Filter.atTop,
                ‖C.smear N ((p ∘ q) k) v₁₂ t₁₂ -
                  C.smear N ((p ∘ q) k) v₁ t₁ * C.smear N ((p ∘ q) k) v₂ t₂‖ ≤
                  C_v * Real.exp (-m * t))) →
        OAIWightmanMassGapPos T.theory) := by
  obtain ⟨C, q, T, hprop, hbase⟩ :=
    oai_wightman_mass_gap_pos_of_joint_existence_tag_laplace_decay hg hJ p hp
  refine ⟨C, q, T, hprop, fun {m} hm hW => ?_⟩
  refine hbase hm fun word => ?_
  dsimp only
  obtain ⟨C_v, hC⟩ := hW word
  refine ⟨C_v, fun t ht => ?_⟩
  obtain ⟨n₁, n₂, n₁₂, v₁, t₁, v₂, t₂, v₁₂, t₁₂, hrep, hbound⟩ := hC t ht
  rw [hrep]
  exact oai_unselected_covariance_bound_of_wilson_smear T (p ∘ q) hprop.wilson
    v₁ t₁ v₂ t₂ v₁₂ t₁₂ hbound

/-- Phase-mixture Wilson-smear criterion for `OAIWightmanMassGapPos T.theory`:
combines `oai_phase_mixture_covariance_bound_of_wilson_smear` (`hprop.wilson` +
`hprop.reconstruction.mixture`) with `oai_wightman_mass_gap_pos_of_joint_existence_tag_laplace_decay`
to reduce `OAIWightmanMassGapPos T.theory` to finite-lattice `C.smear` covariance decay
whenever `oaiSpectralLaplace T.theory v (I * t) - ‖⟪Ω, v⟫‖²` is represented by the
`T.phaseMeasure`-averaged connected correlation. -/
theorem oai_wightman_mass_gap_pos_of_joint_existence_phase_mixture_decay
    {g : YangMills.GaugeGroup} (hg : g.IsSimple)
    (hJ : YangMills.JointExistence)
    (p : ℕ → ℕ) (hp : StrictMono p) :
    ∃ (C : YangMills.WilsonFamily g) (q : ℕ → ℕ) (T : YangMills.Hierarchy C),
      T.Properties (p ∘ q) ∧
      (∀ {m : ℝ}, 0 < m →
        (∀ word : List (T.Tag × YangMills.TestFunction),
          let labelWord := word.map fun p => (T.toLabel p.1.1 p.1.2, p.2)
          let v := (T.theory.fields.vector labelWord).1
          ∃ C_v : ℝ, ∀ t : ℝ, 0 ≤ t →
            ∃ (n₁ n₂ n₁₂ : ℕ)
              (v₁ : Fin n₁ → C.Token) (t₁ : YangMills.WilsonFamily.SeparatedTest n₁)
              (v₂ : Fin n₂ → C.Token) (t₂ : YangMills.WilsonFamily.SeparatedTest n₂)
              (v₁₂ : Fin n₁₂ → C.Token) (t₁₂ : YangMills.WilsonFamily.SeparatedTest n₁₂),
              MeasureTheory.Integrable
                (Function.uncurry fun (i : T.Character) (x : YangMills.Points n₁) =>
                  t₁ x * T.correlation (some i) (T.project ∘ v₁) x)
                (T.phaseMeasure.prod MeasureTheory.volume) ∧
              MeasureTheory.Integrable
                (Function.uncurry fun (i : T.Character) (x : YangMills.Points n₂) =>
                  t₂ x * T.correlation (some i) (T.project ∘ v₂) x)
                (T.phaseMeasure.prod MeasureTheory.volume) ∧
              MeasureTheory.Integrable
                (Function.uncurry fun (i : T.Character) (x : YangMills.Points n₁₂) =>
                  t₁₂ x * T.correlation (some i) (T.project ∘ v₁₂) x)
                (T.phaseMeasure.prod MeasureTheory.volume) ∧
              oaiSpectralLaplace T.theory v (Complex.I * (t : ℂ)) -
                (‖inner ℂ T.theory.fields.vacuum.1 v‖ ^ 2 : ℂ) =
                (∫ i : T.Character, (∫ x : YangMills.Points n₁₂,
                    t₁₂ x * T.correlation (some i) (T.project ∘ v₁₂) x) ∂T.phaseMeasure) -
                  (∫ i : T.Character, (∫ x₁ : YangMills.Points n₁,
                    t₁ x₁ * T.correlation (some i) (T.project ∘ v₁) x₁) ∂T.phaseMeasure) *
                    (∫ i : T.Character, (∫ x₂ : YangMills.Points n₂,
                      t₂ x₂ * T.correlation (some i) (T.project ∘ v₂) x₂) ∂T.phaseMeasure) ∧
              (∀ᶠ k : ℕ in Filter.atTop, ∀ᶠ N : ℕ in Filter.atTop,
                ‖C.smear N ((p ∘ q) k) v₁₂ t₁₂ -
                  C.smear N ((p ∘ q) k) v₁ t₁ * C.smear N ((p ∘ q) k) v₂ t₂‖ ≤
                  C_v * Real.exp (-m * t))) →
        OAIWightmanMassGapPos T.theory) := by
  obtain ⟨C, q, T, hprop, hbase⟩ :=
    oai_wightman_mass_gap_pos_of_joint_existence_tag_laplace_decay hg hJ p hp
  refine ⟨C, q, T, hprop, fun {m} hm hW => ?_⟩
  refine hbase hm fun word => ?_
  dsimp only
  obtain ⟨C_v, hC⟩ := hW word
  refine ⟨C_v, fun t ht => ?_⟩
  obtain ⟨n₁, n₂, n₁₂, v₁, t₁, v₂, t₂, v₁₂, t₁₂, hint₁, hint₂, hint₁₂, hrep, hbound⟩ := hC t ht
  rw [hrep]
  exact oai_phase_mixture_covariance_bound_of_wilson_smear T (p ∘ q) hprop.wilson
    hprop.reconstruction v₁ t₁ v₂ t₂ v₁₂ t₁₂ hint₁ hint₂ hint₁₂ hbound

/-- For any strictly time-ordered `x`, `r > 0`, and strictly monotone `height`, the
Wick-rotation + `complexShift` family `z ↦ (fun i => z * time (x i) + I * (r * height i))`
lies in `orderedTube n` for ALL `z` with `0 ≤ z.im`: at `z = 1` it is `complexShift r height x`
(whose `r → 0+` limit gives `vacuumExpectation`), and at `z = I, r → 0+` it is `imaginaryTimes x`
(where `T.continuation` equals `T.correlation (some T.selected)`). -/
theorem complexTimeScale_add_shift_mem_orderedTube
    {n : ℕ} (x : YangMills.Points n)
    (hx_ord : StrictMono fun i => YangMills.time (x i))
    {r : ℝ} (hr : 0 < r)
    {height : Fin n → ℝ} (hheight : StrictMono height)
    {z : ℂ} (hz : 0 ≤ z.im) :
    (fun i : Fin n =>
      z * (YangMills.time (x.ofLp i) : ℂ) + ((r * height i : ℝ) : ℂ) * Complex.I) ∈
      YangMills.Hierarchy.orderedTube n := by
  intro i j hij
  have h1 : z.im * YangMills.time (x.ofLp i) ≤ z.im * YangMills.time (x.ofLp j) :=
    mul_le_mul_of_nonneg_left (hx_ord hij).le hz
  have h2 : r * height i < r * height j := mul_lt_mul_of_pos_left (hheight hij) hr
  simpa [Complex.add_im, Complex.mul_im] using add_lt_add_of_le_of_lt h1 h2

/-- Holomorphicity of `z ↦ T.continuation v (fun i => z * time (x i) + I * (r * height i)) (spatialPoints x)`
on `{z : ℂ | 0 < z.im}` for any strictly time-ordered `x`, `r > 0`, and strictly monotone `height`. -/
theorem differentiableOn_continuation_timeScale_add_shift
    {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}
    (T : YangMills.Hierarchy C) (hR : T.Reconstructed)
    {n : ℕ} (v : Fin n → T.Tag) (x : YangMills.Points n)
    (hx_ord : StrictMono fun i => YangMills.time (x i))
    {r : ℝ} (hr : 0 < r)
    {height : Fin n → ℝ} (hheight : StrictMono height) :
    DifferentiableOn ℂ
      (fun z : ℂ => T.continuation v
        (fun i : Fin n =>
          z * (YangMills.time (x.ofLp i) : ℂ) + ((r * height i : ℝ) : ℂ) * Complex.I)
        (YangMills.Hierarchy.spatialPoints x))
      {z : ℂ | 0 < z.im} := by
  let ψ : ℂ → YangMills.Hierarchy.OPEComplexTimes n := fun z i =>
    z * (YangMills.time (x.ofLp i) : ℂ) + ((r * height i : ℝ) : ℂ) * Complex.I
  have hψ_diff : Differentiable ℂ ψ := by
    refine differentiable_pi.2 fun i => ?_
    exact (differentiable_id.mul (differentiable_const _)).add (differentiable_const _)
  have hψ_maps : Set.MapsTo ψ {z : ℂ | 0 < z.im} (YangMills.Hierarchy.orderedTube n) :=
    fun z hz => complexTimeScale_add_shift_mem_orderedTube x hx_ord hr hheight hz.le
  exact DifferentiableOn.comp
    (g := fun w => T.continuation v w (YangMills.Hierarchy.spatialPoints x))
    (f := ψ) (hR.analytic v (YangMills.Hierarchy.spatialPoints x))
    hψ_diff.differentiableOn hψ_maps

/-- `orderedTube n` is open in `OPEComplexTimes n`. -/
theorem isOpen_orderedTube (n : ℕ) : IsOpen (YangMills.Hierarchy.orderedTube n) := by
  have hEq : YangMills.Hierarchy.orderedTube n =
      ⋂ (i : Fin n) (j : Fin n) (_ : i < j),
        {z : YangMills.Hierarchy.OPEComplexTimes n | (z i).im < (z j).im} := by
    ext z
    simp only [YangMills.Hierarchy.orderedTube, Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
  rw [hEq]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt (Complex.continuous_im.comp (continuous_apply i))
    (Complex.continuous_im.comp (continuous_apply j))

/-- Continuity of `z ↦ T.continuation v (fun i => z * time (x i) + I * (r * height i)) (spatialPoints x)`
on `{z : ℂ | 0 ≤ z.im}` for any strictly time-ordered `x`, `r > 0`, and strictly monotone `height`. -/
theorem continuousOn_continuation_timeScale_add_shift
    {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}
    (T : YangMills.Hierarchy C) (hR : T.Reconstructed)
    {n : ℕ} (v : Fin n → T.Tag) (x : YangMills.Points n)
    (hx_ord : StrictMono fun i => YangMills.time (x i))
    {r : ℝ} (hr : 0 < r)
    {height : Fin n → ℝ} (hheight : StrictMono height) :
    ContinuousOn
      (fun z : ℂ => T.continuation v
        (fun i : Fin n =>
          z * (YangMills.time (x.ofLp i) : ℂ) + ((r * height i : ℝ) : ℂ) * Complex.I)
        (YangMills.Hierarchy.spatialPoints x))
      {z : ℂ | 0 ≤ z.im} := by
  let ψ : ℂ → YangMills.Hierarchy.OPEComplexTimes n := fun z i =>
    z * (YangMills.time (x.ofLp i) : ℂ) + ((r * height i : ℝ) : ℂ) * Complex.I
  have hψ_cont : Continuous ψ := by
    refine continuous_pi fun i => ?_
    exact (continuous_id.mul continuous_const).add continuous_const
  have hψ_maps : Set.MapsTo ψ {z : ℂ | 0 ≤ z.im} (YangMills.Hierarchy.orderedTube n) :=
    fun z hz => complexTimeScale_add_shift_mem_orderedTube x hx_ord hr hheight hz
  have hcont_tube : ContinuousOn
      (fun w => T.continuation v w (YangMills.Hierarchy.spatialPoints x))
      (YangMills.Hierarchy.orderedTube n) :=
    (hR.analytic v (YangMills.Hierarchy.spatialPoints x)).continuousOn
  exact hcont_tube.comp hψ_cont.continuousOn hψ_maps

/-- Atomic de-mixing: if `T.selected` carries positive `T.phaseMeasure` weight, then
any continuous nonnegative character observable `φ : T.Character → ℝ` with
`∫ i, φ i ∂T.phaseMeasure ≤ B` satisfies `φ T.selected ≤ B / (T.phaseMeasure {T.selected}).toReal`. -/
theorem oai_selected_le_of_mixture_le_of_atom
    {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}
    (T : YangMills.Hierarchy C) (hR : T.Reconstructed)
    (hatom : 0 < T.phaseMeasure {T.selected})
    (φ : T.Character → ℝ) (hφ_cont : Continuous φ)
    (hφ_nonneg : ∀ i, 0 ≤ φ i)
    {B : ℝ} (hB : (∫ i, φ i ∂T.phaseMeasure) ≤ B) :
    φ T.selected ≤ B / (T.phaseMeasure {T.selected}).toReal := by
  haveI : MeasureTheory.IsProbabilityMeasure T.phaseMeasure := hR.normalized
  have hint : MeasureTheory.Integrable φ T.phaseMeasure :=
    hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  have hμ_ne_top : T.phaseMeasure {T.selected} ≠ ⊤ :=
    MeasureTheory.measure_ne_top T.phaseMeasure {T.selected}
  have hμ_real_pos : 0 < (T.phaseMeasure {T.selected}).toReal :=
    ENNReal.toReal_pos hatom.ne' hμ_ne_top
  have hsingle : (T.phaseMeasure {T.selected}).toReal * φ T.selected =
      ∫ i in ({T.selected} : Set T.Character), φ i ∂T.phaseMeasure := by
    rw [MeasureTheory.Measure.restrict_singleton, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_dirac, smul_eq_mul]
  have hle : ∫ i in ({T.selected} : Set T.Character), φ i ∂T.phaseMeasure ≤
      ∫ i, φ i ∂T.phaseMeasure :=
    MeasureTheory.setIntegral_le_integral hint (Filter.Eventually.of_forall hφ_nonneg)
  have hmul : (T.phaseMeasure {T.selected}).toReal * φ T.selected ≤ B := by
    linarith [hsingle, hle, hB]
  exact (le_div_iff₀' hμ_real_pos).mpr hmul

/-- Non-atomic Borel–Cantelli de-mixing: if a sequence of continuous nonnegative
character observables `φ n : T.Character → ℝ` satisfies
`∫ i, φ n i ∂T.phaseMeasure ≤ C * Real.exp (-m * n)` with `0 < m`, then for
`T.phaseMeasure`-almost every character `i : T.Character`, `φ n i` is eventually
bounded by `Real.exp (-(m / 2) * n)` (so `∃ C_i, ∀ n, φ n i ≤ C_i * Real.exp (-(m / 2) * n)`).
In particular, for any countable family of observables, there exists a character `i`
on which every observable in the family decays exponentially. -/
theorem oai_ae_exp_decay_of_mixture_exp_decay
    {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}
    (T : YangMills.Hierarchy C) (hR : T.Reconstructed)
    (φ : ℕ → T.Character → ℝ)
    (hφ_cont : ∀ n, Continuous (φ n))
    (hφ_nonneg : ∀ n i, 0 ≤ φ n i)
    {B m : ℝ} (hm : 0 < m)
    (hB : ∀ n : ℕ, (∫ i, φ n i ∂T.phaseMeasure) ≤ B * Real.exp (-m * (n : ℝ))) :
    ∀ᵐ i ∂T.phaseMeasure, ∀ᶠ n : ℕ in Filter.atTop,
      φ n i ≤ Real.exp (-(m / 2) * (n : ℝ)) := by
  haveI : MeasureTheory.IsProbabilityMeasure T.phaseMeasure := hR.normalized
  let A : ℕ → Set T.Character := fun n => {i | Real.exp (-(m / 2) * (n : ℝ)) ≤ φ n i}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_le measurable_const (hφ_cont n).measurable
  have hA_le : ∀ n : ℕ,
      T.phaseMeasure (A n) ≤ ENNReal.ofReal (max B 0 * Real.exp (-(m / 2) * (n : ℝ))) := by
    intro n
    have hint : MeasureTheory.Integrable (φ n) T.phaseMeasure :=
      (hφ_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (ae_of_all T.phaseMeasure (hφ_nonneg n)) hint (Real.exp (-(m / 2) * (n : ℝ)))
    have hpos : 0 < Real.exp (-(m / 2) * (n : ℝ)) := Real.exp_pos _
    have hB_le : ∫ i, φ n i ∂T.phaseMeasure ≤ max B 0 * Real.exp (-m * (n : ℝ)) :=
      (hB n).trans (mul_le_mul_of_nonneg_right (le_max_left B 0) (Real.exp_pos _).le)
    have hreal : (T.phaseMeasure (A n)).toReal ≤ max B 0 * Real.exp (-(m / 2) * (n : ℝ)) := by
      have h1 : Real.exp (-(m / 2) * (n : ℝ)) * (T.phaseMeasure (A n)).toReal ≤
          max B 0 * Real.exp (-m * (n : ℝ)) := by
        simpa [A, MeasureTheory.Measure.real_def] using hmarkov.trans hB_le
      have h2 : Real.exp (-m * (n : ℝ)) =
          Real.exp (-(m / 2) * (n : ℝ)) * Real.exp (-(m / 2) * (n : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h2] at h1
      have h3 : Real.exp (-(m / 2) * (n : ℝ)) * (T.phaseMeasure (A n)).toReal ≤
          Real.exp (-(m / 2) * (n : ℝ)) * (max B 0 * Real.exp (-(m / 2) * (n : ℝ))) := by
        linarith
      exact le_of_mul_le_mul_left h3 hpos
    calc T.phaseMeasure (A n)
        = ENNReal.ofReal (T.phaseMeasure (A n)).toReal :=
          (ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (max B 0 * Real.exp (-(m / 2) * (n : ℝ))) :=
          ENNReal.ofReal_le_ofReal hreal
  have hsum_real : Summable (fun n : ℕ => max B 0 * Real.exp (-(m / 2) * (n : ℝ))) := by
    have hr : Real.exp (-(m / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hr0 : 0 ≤ Real.exp (-(m / 2)) := (Real.exp_pos _).le
    have hgeom : Summable (fun n : ℕ => (Real.exp (-(m / 2))) ^ n) :=
      summable_geometric_of_lt_one hr0 hr
    have heq : (fun n : ℕ => max B 0 * Real.exp (-(m / 2) * (n : ℝ))) =
        (fun n : ℕ => max B 0 * (Real.exp (-(m / 2))) ^ n) := by
      funext n
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    rw [heq]
    exact hgeom.mul_left _
  have hsum_enn : ∑' n : ℕ, T.phaseMeasure (A n) ≠ ⊤ := by
    have h1 : (∑' n : ℕ, T.phaseMeasure (A n)) ≤
        ∑' n : ℕ, ENNReal.ofReal (max B 0 * Real.exp (-(m / 2) * (n : ℝ))) :=
      ENNReal.tsum_le_tsum hA_le
    have h2 : (∑' n : ℕ, ENNReal.ofReal (max B 0 * Real.exp (-(m / 2) * (n : ℝ)))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg (le_max_right B 0) (Real.exp_pos _).le) hsum_real]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top h2 h1
  have hbc := MeasureTheory.ae_eventually_notMem hsum_enn
  filter_upwards [hbc] with i hi
  filter_upwards [hi] with n hn
  by_contra hlt
  push_neg at hlt
  exact hn hlt.le

/-- Hierarchy-level atomic de-mixing Wilson-smear criterion for `OAIWightmanMassGapPos T.theory`. -/
theorem oai_wightman_mass_gap_pos_of_hierarchy_atomic_demixing_decay
    {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}
    (order : ℕ → ℕ) (T : YangMills.Hierarchy C) (hprop : T.Properties order)
    (hatom : 0 < T.phaseMeasure {T.selected})
    {m : ℝ} (hm : 0 < m)
    (hW : ∀ word : List (T.Tag × YangMills.TestFunction),
      let labelWord := word.map fun p => (T.toLabel p.1.1 p.1.2, p.2)
      let v := (T.theory.fields.vector labelWord).1
      ∃ C_v : ℝ, ∀ t : ℝ, 0 ≤ t →
        ∃ (n₁ n₂ n₁₂ : ℕ)
          (v₁ : Fin n₁ → C.Token) (t₁ : YangMills.WilsonFamily.SeparatedTest n₁)
          (v₂ : Fin n₂ → C.Token) (t₂ : YangMills.WilsonFamily.SeparatedTest n₂)
          (v₁₂ : Fin n₁₂ → C.Token) (t₁₂ : YangMills.WilsonFamily.SeparatedTest n₁₂),
          let φ : T.Character → ℂ := fun i =>
            (∫ x : YangMills.Points n₁₂,
                t₁₂ x * T.correlation (some i) (T.project ∘ v₁₂) x) -
              (∫ x₁ : YangMills.Points n₁,
                t₁ x₁ * T.correlation (some i) (T.project ∘ v₁) x₁) *
                (∫ x₂ : YangMills.Points n₂,
                  t₂ x₂ * T.correlation (some i) (T.project ∘ v₂) x₂)
          MeasureTheory.Integrable
            (Function.uncurry fun (i : T.Character) (x : YangMills.Points n₁) =>
              t₁ x * T.correlation (some i) (T.project ∘ v₁) x)
            (T.phaseMeasure.prod MeasureTheory.volume) ∧
          MeasureTheory.Integrable
            (Function.uncurry fun (i : T.Character) (x : YangMills.Points n₂) =>
              t₂ x * T.correlation (some i) (T.project ∘ v₂) x)
            (T.phaseMeasure.prod MeasureTheory.volume) ∧
          MeasureTheory.Integrable
            (Function.uncurry fun (i : T.Character) (x : YangMills.Points n₁₂) =>
              t₁₂ x * T.correlation (some i) (T.project ∘ v₁₂) x)
            (T.phaseMeasure.prod MeasureTheory.volume) ∧
          Continuous (fun i => (φ i).re) ∧
          (∀ i, 0 ≤ (φ i).re) ∧
          (∀ i, (φ i).im = 0) ∧
          (∫ i : T.Character, (∫ x₁ : YangMills.Points n₁,
              t₁ x₁ * T.correlation (some i) (T.project ∘ v₁) x₁) ∂T.phaseMeasure) *
            (∫ i : T.Character, (∫ x₂ : YangMills.Points n₂,
              t₂ x₂ * T.correlation (some i) (T.project ∘ v₂) x₂) ∂T.phaseMeasure) =
            ∫ i : T.Character,
              (∫ x₁ : YangMills.Points n₁,
                t₁ x₁ * T.correlation (some i) (T.project ∘ v₁) x₁) *
                (∫ x₂ : YangMills.Points n₂,
                  t₂ x₂ * T.correlation (some i) (T.project ∘ v₂) x₂) ∂T.phaseMeasure ∧
          oaiSpectralLaplace T.theory v (Complex.I * (t : ℂ)) -
            (‖inner ℂ T.theory.fields.vacuum.1 v‖ ^ 2 : ℂ) =
            φ T.selected ∧
          (∀ᶠ k : ℕ in Filter.atTop, ∀ᶠ N : ℕ in Filter.atTop,
            ‖C.smear N (order k) v₁₂ t₁₂ -
              C.smear N (order k) v₁ t₁ * C.smear N (order k) v₂ t₂‖ ≤
              C_v * Real.exp (-m * t))) :
    OAIWightmanMassGapPos T.theory := by
  haveI : MeasureTheory.IsProbabilityMeasure T.phaseMeasure := hprop.reconstruction.normalized
  refine oai_wightman_mass_gap_pos_of_laplace_decay T.theory
    hprop.reconstruction.axioms.w0 hprop.reconstruction.axioms.w1
    hprop.reconstruction.axioms.w2 hm fun labelWord => ?_
  let tagWord : List (T.Tag × YangMills.TestFunction) :=
    labelWord.map fun p => (Classical.choose (hprop.reconstruction.covers p.1), p.2)
  have hmap : tagWord.map (fun p => (T.toLabel p.1.1 p.1.2, p.2)) = labelWord := by
    dsimp [tagWord]
    induction labelWord with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, ih]
      exact congrArg (· :: rest) (Prod.ext (Classical.choose_spec (hprop.reconstruction.covers p.1)) rfl)
  obtain ⟨C_v, hC⟩ := hW tagWord
  refine ⟨C_v / (T.phaseMeasure {T.selected}).toReal, fun t ht => ?_⟩
  obtain ⟨n₁, n₂, n₁₂, v₁, t₁, v₂, t₂, v₁₂, t₁₂, hint₁, hint₂, hint₁₂,
    hφ_cont, hφ_nonneg, hφ_im, hprod, hrep, hbound⟩ := hC t ht
  let f₁₂ : T.Character → ℂ := fun i =>
    ∫ x : YangMills.Points n₁₂, t₁₂ x * T.correlation (some i) (T.project ∘ v₁₂) x
  let f₁ : T.Character → ℂ := fun i =>
    ∫ x₁ : YangMills.Points n₁, t₁ x₁ * T.correlation (some i) (T.project ∘ v₁) x₁
  let f₂ : T.Character → ℂ := fun i =>
    ∫ x₂ : YangMills.Points n₂, t₂ x₂ * T.correlation (some i) (T.project ∘ v₂) x₂
  have hmix := oai_phase_mixture_covariance_bound_of_wilson_smear T order hprop.wilson
    hprop.reconstruction v₁ t₁ v₂ t₂ v₁₂ t₁₂ hint₁ hint₂ hint₁₂ hbound
  have hint_f₁₂ : MeasureTheory.Integrable f₁₂ T.phaseMeasure := hint₁₂.integral_prod_left
  have hint_prod : MeasureTheory.Integrable (fun i => f₁ i * f₂ i) T.phaseMeasure := by
    have hcont_re : Continuous (fun i => (f₁₂ i - f₁ i * f₂ i).re) := hφ_cont
    have h1 : MeasureTheory.Integrable (fun i => (f₁₂ i - f₁ i * f₂ i).re) T.phaseMeasure :=
      hcont_re.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h2 : (fun i => f₁ i * f₂ i) = (fun i => f₁₂ i - ((f₁₂ i - f₁ i * f₂ i).re : ℂ)) := by
      funext i
      have him : (f₁₂ i - f₁ i * f₂ i).im = 0 := hφ_im i
      simp only [Complex.sub_im, Complex.mul_im] at him
      apply Complex.ext
      · simp
      · simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.mul_im]
        linarith
    rw [h2]
    exact hint_f₁₂.sub h1.ofReal
  have hre_int : (∫ i, (f₁₂ i - f₁ i * f₂ i).re ∂T.phaseMeasure) ≤
      C_v * Real.exp (-m * t) := by
    have h_eq : ((∫ i, (f₁₂ i - f₁ i * f₂ i).re ∂T.phaseMeasure : ℝ) : ℂ) =
        (∫ i, f₁₂ i ∂T.phaseMeasure) - (∫ i, f₁ i ∂T.phaseMeasure) * (∫ i, f₂ i ∂T.phaseMeasure) := by
      rw [hprod, ← MeasureTheory.integral_sub hint_f₁₂ hint_prod]
      have hsub_eq : (fun i => f₁₂ i - f₁ i * f₂ i) =
          (fun i => ((f₁₂ i - f₁ i * f₂ i).re : ℂ)) := by
        funext i
        have him : (f₁₂ i - f₁ i * f₂ i).im = 0 := hφ_im i
        simp only [Complex.sub_im, Complex.mul_im] at him
        apply Complex.ext
        · simp
        · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im]
          linarith
      rw [hsub_eq]
      exact (integral_ofReal (μ := T.phaseMeasure) (f := fun i => (f₁₂ i - f₁ i * f₂ i).re)).symm
    have hnorm : ‖((∫ i, (f₁₂ i - f₁ i * f₂ i).re ∂T.phaseMeasure : ℝ) : ℂ)‖ ≤
        C_v * Real.exp (-m * t) := by
      rw [h_eq]
      exact hmix
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact le_trans (le_abs_self _) hnorm
  have hsel_re := oai_selected_le_of_mixture_le_of_atom T hprop.reconstruction hatom
    (fun i => (f₁₂ i - f₁ i * f₂ i).re) hφ_cont hφ_nonneg hre_int
  rw [← hmap, hrep]
  have hnorm_sel : ‖f₁₂ T.selected - f₁ T.selected * f₂ T.selected‖ =
      (f₁₂ T.selected - f₁ T.selected * f₂ T.selected).re := by
    have him_sel : (f₁₂ T.selected - f₁ T.selected * f₂ T.selected).im = 0 := hφ_im T.selected
    simp only [Complex.sub_im, Complex.mul_im] at him_sel
    have heq : f₁₂ T.selected - f₁ T.selected * f₂ T.selected =
        ((f₁₂ T.selected - f₁ T.selected * f₂ T.selected).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im]
        linarith
    nth_rw 1 [heq]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg T.selected)]
  rw [hnorm_sel]
  simpa [div_mul_eq_mul_div] using hsel_re

/-- Atomic de-mixing Wilson-smear criterion for `OAIWightmanMassGapPos T.theory`:
when `0 < T.phaseMeasure {T.selected}` and the connected `T.Character`-smeared
2-point correlation is real-nonnegative and continuous in `i : T.Character` (with
`T.selected` matching `oaiSpectralLaplace T.theory v (I * t) - ‖⟪Ω, v⟫‖²`),
finite-lattice `C.smear` decay directly implies `OAIWightmanMassGapPos T.theory`
via `hprop.wilson`, `hprop.reconstruction.mixture`, and `oai_selected_le_of_mixture_le_of_atom`. -/
theorem oai_wightman_mass_gap_pos_of_joint_existence_atomic_demixing_decay
    {g : YangMills.GaugeGroup} (hg : g.IsSimple)
    (hJ : YangMills.JointExistence)
    (p : ℕ → ℕ) (hp : StrictMono p) :
    ∃ (C : YangMills.WilsonFamily g) (q : ℕ → ℕ) (T : YangMills.Hierarchy C),
      T.Properties (p ∘ q) ∧
      (0 < T.phaseMeasure {T.selected} →
        ∀ {m : ℝ}, 0 < m →
          (∀ word : List (T.Tag × YangMills.TestFunction),
            let labelWord := word.map fun p => (T.toLabel p.1.1 p.1.2, p.2)
            let v := (T.theory.fields.vector labelWord).1
            ∃ C_v : ℝ, ∀ t : ℝ, 0 ≤ t →
              ∃ (n₁ n₂ n₁₂ : ℕ)
                (v₁ : Fin n₁ → C.Token) (t₁ : YangMills.WilsonFamily.SeparatedTest n₁)
                (v₂ : Fin n₂ → C.Token) (t₂ : YangMills.WilsonFamily.SeparatedTest n₂)
                (v₁₂ : Fin n₁₂ → C.Token) (t₁₂ : YangMills.WilsonFamily.SeparatedTest n₁₂),
                let φ : T.Character → ℂ := fun i =>
                  (∫ x : YangMills.Points n₁₂,
                      t₁₂ x * T.correlation (some i) (T.project ∘ v₁₂) x) -
                    (∫ x₁ : YangMills.Points n₁,
                      t₁ x₁ * T.correlation (some i) (T.project ∘ v₁) x₁) *
                      (∫ x₂ : YangMills.Points n₂,
                        t₂ x₂ * T.correlation (some i) (T.project ∘ v₂) x₂)
                MeasureTheory.Integrable
                  (Function.uncurry fun (i : T.Character) (x : YangMills.Points n₁) =>
                    t₁ x * T.correlation (some i) (T.project ∘ v₁) x)
                  (T.phaseMeasure.prod MeasureTheory.volume) ∧
                MeasureTheory.Integrable
                  (Function.uncurry fun (i : T.Character) (x : YangMills.Points n₂) =>
                    t₂ x * T.correlation (some i) (T.project ∘ v₂) x)
                  (T.phaseMeasure.prod MeasureTheory.volume) ∧
                MeasureTheory.Integrable
                  (Function.uncurry fun (i : T.Character) (x : YangMills.Points n₁₂) =>
                    t₁₂ x * T.correlation (some i) (T.project ∘ v₁₂) x)
                  (T.phaseMeasure.prod MeasureTheory.volume) ∧
                Continuous (fun i => (φ i).re) ∧
                (∀ i, 0 ≤ (φ i).re) ∧
                (∀ i, (φ i).im = 0) ∧
                (∫ i : T.Character, (∫ x₁ : YangMills.Points n₁,
                    t₁ x₁ * T.correlation (some i) (T.project ∘ v₁) x₁) ∂T.phaseMeasure) *
                  (∫ i : T.Character, (∫ x₂ : YangMills.Points n₂,
                    t₂ x₂ * T.correlation (some i) (T.project ∘ v₂) x₂) ∂T.phaseMeasure) =
                  ∫ i : T.Character,
                    (∫ x₁ : YangMills.Points n₁,
                      t₁ x₁ * T.correlation (some i) (T.project ∘ v₁) x₁) *
                      (∫ x₂ : YangMills.Points n₂,
                        t₂ x₂ * T.correlation (some i) (T.project ∘ v₂) x₂) ∂T.phaseMeasure ∧
                oaiSpectralLaplace T.theory v (Complex.I * (t : ℂ)) -
                  (‖inner ℂ T.theory.fields.vacuum.1 v‖ ^ 2 : ℂ) =
                  φ T.selected ∧
                (∀ᶠ k : ℕ in Filter.atTop, ∀ᶠ N : ℕ in Filter.atTop,
                  ‖C.smear N ((p ∘ q) k) v₁₂ t₁₂ -
                    C.smear N ((p ∘ q) k) v₁ t₁ * C.smear N ((p ∘ q) k) v₂ t₂‖ ≤
                    C_v * Real.exp (-m * t))) →
          OAIWightmanMassGapPos T.theory) := by
  obtain ⟨C, _, horders⟩ := hJ g hg
  obtain ⟨q, _, T, hprop⟩ := horders p hp
  exact ⟨C, q, T, hprop, fun hatom {m} hm hW =>
    oai_wightman_mass_gap_pos_of_hierarchy_atomic_demixing_decay (p ∘ q) T hprop hatom hm hW⟩

/-- The OAI Yang–Mills Mass Gap Positivity Challenge Statement:
for every simple compact gauge group `g`, there exists a regular `WilsonFamily g` `C`
such that every volume order `p` refines to `p ∘ q` with a `Hierarchy C` `T`
satisfying `T.Properties (p ∘ q)` (`wilson`, `reconstruction`, `ope`, `nonfree`)
AND `OAIWightmanMassGapPos T.theory`. -/
def OAIYMMassGapChallenge : Prop :=
  ∀ g : YangMills.GaugeGroup, g.IsSimple →
    ∃ C : YangMills.WilsonFamily g,
      YangMills.WilsonRegularity C ∧
      ∀ p : ℕ → ℕ, StrictMono p →
        ∃ q : ℕ → ℕ, StrictMono q ∧
          ∃ T : YangMills.Hierarchy C,
            T.Properties (p ∘ q) ∧ OAIWightmanMassGapPos T.theory

/-- Reduction of `OAIYMMassGapChallenge` to `YangMills.JointExistence` together with
atomic de-mixing (`0 < T.phaseMeasure {T.selected}`) and finite-lattice `C.smear`
exponential decay matching `oaiSpectralLaplace` at `T.selected`.

Superseded. `hJ` is OAI's own theorem (`YangMills.jointExistence`). `hdemix` implies
`OAIConnectedEuclideanDecay` for `T` (this is how the theorem is proved), and that decay is
equivalent to the mass gap (`oai_mass_gap_iff_connected_euclidean_decay`), so `hdemix` is at least
as strong as the conclusion. The atom condition is not implied by OAI's specification. See `oai_ym_mass_gap_challenge_of_admissible_gap` for the exact remaining
obligation. -/
theorem oai_ym_mass_gap_challenge_of_atomic_demixing_decay
    (hJ : YangMills.JointExistence)
    (hdemix : ∀ (g : YangMills.GaugeGroup) (hg : g.IsSimple)
      (p : ℕ → ℕ) (hp : StrictMono p),
      let C := (hJ g hg).choose
      let q := ((hJ g hg).choose_spec.2 p hp).choose
      let T := ((hJ g hg).choose_spec.2 p hp).choose_spec.2.choose
      0 < T.phaseMeasure {T.selected} ∧
      ∃ m : ℝ, 0 < m ∧
        ∀ word : List (T.Tag × YangMills.TestFunction),
          let labelWord := word.map fun p => (T.toLabel p.1.1 p.1.2, p.2)
          let v := (T.theory.fields.vector labelWord).1
          ∃ C_v : ℝ, ∀ t : ℝ, 0 ≤ t →
            ∃ (n₁ n₂ n₁₂ : ℕ)
              (v₁ : Fin n₁ → C.Token) (t₁ : YangMills.WilsonFamily.SeparatedTest n₁)
              (v₂ : Fin n₂ → C.Token) (t₂ : YangMills.WilsonFamily.SeparatedTest n₂)
              (v₁₂ : Fin n₁₂ → C.Token) (t₁₂ : YangMills.WilsonFamily.SeparatedTest n₁₂),
              let φ : T.Character → ℂ := fun i =>
                (∫ x : YangMills.Points n₁₂,
                    t₁₂ x * T.correlation (some i) (T.project ∘ v₁₂) x) -
                  (∫ x₁ : YangMills.Points n₁,
                    t₁ x₁ * T.correlation (some i) (T.project ∘ v₁) x₁) *
                    (∫ x₂ : YangMills.Points n₂,
                      t₂ x₂ * T.correlation (some i) (T.project ∘ v₂) x₂)
              MeasureTheory.Integrable
                (Function.uncurry fun (i : T.Character) (x : YangMills.Points n₁) =>
                  t₁ x * T.correlation (some i) (T.project ∘ v₁) x)
                (T.phaseMeasure.prod MeasureTheory.volume) ∧
              MeasureTheory.Integrable
                (Function.uncurry fun (i : T.Character) (x : YangMills.Points n₂) =>
                  t₂ x * T.correlation (some i) (T.project ∘ v₂) x)
                (T.phaseMeasure.prod MeasureTheory.volume) ∧
              MeasureTheory.Integrable
                (Function.uncurry fun (i : T.Character) (x : YangMills.Points n₁₂) =>
                  t₁₂ x * T.correlation (some i) (T.project ∘ v₁₂) x)
                (T.phaseMeasure.prod MeasureTheory.volume) ∧
              Continuous (fun i => (φ i).re) ∧
              (∀ i, 0 ≤ (φ i).re) ∧
              (∀ i, (φ i).im = 0) ∧
              (∫ i : T.Character, (∫ x₁ : YangMills.Points n₁,
                  t₁ x₁ * T.correlation (some i) (T.project ∘ v₁) x₁) ∂T.phaseMeasure) *
                (∫ i : T.Character, (∫ x₂ : YangMills.Points n₂,
                  t₂ x₂ * T.correlation (some i) (T.project ∘ v₂) x₂) ∂T.phaseMeasure) =
                ∫ i : T.Character,
                  (∫ x₁ : YangMills.Points n₁,
                    t₁ x₁ * T.correlation (some i) (T.project ∘ v₁) x₁) *
                    (∫ x₂ : YangMills.Points n₂,
                      t₂ x₂ * T.correlation (some i) (T.project ∘ v₂) x₂) ∂T.phaseMeasure ∧
              oaiSpectralLaplace T.theory v (Complex.I * (t : ℂ)) -
                (‖inner ℂ T.theory.fields.vacuum.1 v‖ ^ 2 : ℂ) =
                φ T.selected ∧
              (∀ᶠ k : ℕ in Filter.atTop, ∀ᶠ N : ℕ in Filter.atTop,
                ‖C.smear N ((p ∘ q) k) v₁₂ t₁₂ -
                  C.smear N ((p ∘ q) k) v₁ t₁ * C.smear N ((p ∘ q) k) v₂ t₂‖ ≤
                  C_v * Real.exp (-m * t))) :
    OAIYMMassGapChallenge := by
  intro g hg
  refine ⟨(hJ g hg).choose, (hJ g hg).choose_spec.1, fun p hp => ?_⟩
  let q := ((hJ g hg).choose_spec.2 p hp).choose
  let hq_mono := ((hJ g hg).choose_spec.2 p hp).choose_spec.1
  let T := ((hJ g hg).choose_spec.2 p hp).choose_spec.2.choose
  let hprop := ((hJ g hg).choose_spec.2 p hp).choose_spec.2.choose_spec
  refine ⟨q, hq_mono, T, hprop, ?_⟩
  obtain ⟨hatom, m, hm, hW⟩ := hdemix g hg p hp
  exact oai_wightman_mass_gap_pos_of_hierarchy_atomic_demixing_decay (p ∘ q) T hprop hatom hm hW

end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.sadic_4d_cap_block_packet_gap_and_covariance_bound
#print axioms Foundations.Substitutions.WilsonTick.sadic_4d_full_packet_gap_and_covariance_bound
#print axioms Foundations.Substitutions.WilsonTick.oai_time_strip_projection_zero
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_wilson_decay
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_dense_asymptotic_decay
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_span_matrix_element_decay
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_field_word_decay
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_connected_field_word_decay
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_laplace_decay
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_joint_existence
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_joint_existence_field_decay
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_joint_existence_connected_decay
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_joint_existence_laplace_decay
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_joint_existence_tag_word_decay
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_joint_existence_tag_laplace_decay
#print axioms Foundations.Substitutions.WilsonTick.oai_joint_existence_laplace_real_eq_boundary_limit
#print axioms Foundations.Substitutions.WilsonTick.oaiSpectralLaplace_eq_of_real_eq
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_joint_existence_analytic_extension_decay
#print axioms Foundations.Substitutions.WilsonTick.complexShift_add_half_mem_orderedTube
#print axioms Foundations.Substitutions.WilsonTick.differentiableOn_continuation_half_shift
#print axioms Foundations.Substitutions.WilsonTick.oai_unselected_correlation_bound_of_wilson_smear
#print axioms Foundations.Substitutions.WilsonTick.oai_unselected_covariance_bound_of_wilson_smear
#print axioms Foundations.Substitutions.WilsonTick.oai_selected_correlation_eq_continuation_root
#print axioms Foundations.Substitutions.WilsonTick.complexTimeScale_mem_orderedTube
#print axioms Foundations.Substitutions.WilsonTick.differentiableOn_continuation_timeScale
#print axioms Foundations.Substitutions.WilsonTick.continuation_timeScale_at_I_eq_selected_correlation
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_joint_existence_schwinger_decay
#print axioms Foundations.Substitutions.WilsonTick.oai_smeared_mixture_eq
#print axioms Foundations.Substitutions.WilsonTick.oai_character_eq_zero_of_integral_eq_zero
#print axioms Foundations.Substitutions.WilsonTick.oai_phase_mixture_covariance_bound_of_wilson_smear
#print axioms Foundations.Substitutions.WilsonTick.oai_character_exists_le_of_mixture_le
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_joint_existence_selected_root_decay
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_joint_existence_direct_schwinger_decay
#print axioms Foundations.Substitutions.WilsonTick.sadic_4d_enough_groups_exists
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_joint_existence_wilson_smear_decay
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_joint_existence_phase_mixture_decay
#print axioms Foundations.Substitutions.WilsonTick.complexTimeScale_add_shift_mem_orderedTube
#print axioms Foundations.Substitutions.WilsonTick.differentiableOn_continuation_timeScale_add_shift
#print axioms Foundations.Substitutions.WilsonTick.isOpen_orderedTube
#print axioms Foundations.Substitutions.WilsonTick.continuousOn_continuation_timeScale_add_shift
#print axioms Foundations.Substitutions.WilsonTick.oai_selected_le_of_mixture_le_of_atom
#print axioms Foundations.Substitutions.WilsonTick.oai_ae_exp_decay_of_mixture_exp_decay
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_hierarchy_atomic_demixing_decay
#print axioms Foundations.Substitutions.WilsonTick.oai_wightman_mass_gap_pos_of_joint_existence_atomic_demixing_decay
#print axioms Foundations.Substitutions.WilsonTick.oai_ym_mass_gap_challenge_of_atomic_demixing_decay
