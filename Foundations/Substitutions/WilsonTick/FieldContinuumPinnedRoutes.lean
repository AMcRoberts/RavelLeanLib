import Mathlib.Data.Finset.SymmDiff
import Foundations.Substitutions.WilsonTick.FieldContinuumPinnedExchange
import Foundations.Substitutions.WilsonTick.FieldContinuumGaugeOrbit
import Foundations.Substitutions.WilsonTick.FieldContinuumThermalReturn
import Foundations.Substitutions.WilsonTick.MixedPlaquetteExchange

/-! The connected expansion of the original vacuum-normalized Wilson
two-history law at prescribed parent configurations. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open Foundations.Spectral.ReplicaCluster
open scoped BigOperators Quaternion symmDiff
noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

abbrev PinnedLink (N : ℕ) (a : Axis) (n : Side) := Fin (N + 1) × Tile a n

/-- A temporal link, either spatial half-weight, or the terminal vacuum factor. -/
abbrev PinnedInteraction (N : ℕ) (a : Axis) (n : Side) :=
  Unit ⊕ (Fin N × (Tile a n ⊕ SmallFace a n ⊕ SmallFace a n))

private def pinnedFaceLinks (f : SmallFace a n) : Finset (Tile a n) :=
  {(f.1, f.2.val.1), (forward a f.1 f.2.val.1, f.2.val.2),
    (forward a f.1 f.2.val.2, f.2.val.1), (f.1, f.2.val.2)}

def pinnedInteractionSupport : PinnedInteraction N a n → Finset (PinnedLink N a n)
  | .inl _ => Finset.univ.image (fun e : Tile a n => (Fin.last N, e))
  | .inr (j, .inl e) => {(j.castSucc, e), (j.succ, e)}
  | .inr (j, .inr (.inl f)) => (pinnedFaceLinks f).image (fun e => (j.castSucc, e))
  | .inr (j, .inr (.inr f)) => (pinnedFaceLinks f).image (fun e => (j.succ, e))

private def pinnedColoredLeaf (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (η : PinnedLink N a n → Bool)
    (t : Fin (N + 1)) : Leaf SUtwo a n :=
  fun e => if η (t,e) then (pinnedHistoryLink p q (t,e)).2 else (pinnedHistoryLink p q (t,e)).1

private def pinnedReplicaFactor (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (η : PinnedLink N a n → Bool) :
    PinnedInteraction N a n → ℝ
  | .inl _ =>
    top (trans n SUtwo a) (heatR a β) (pinnedColoredLeaf p q η (Fin.last N))
  | .inr (j, .inl e) => Real.exp (-β * SUtwo.price
      (pinnedColoredLeaf p q η j.castSucc e * (pinnedColoredLeaf p q η j.succ e)⁻¹))
  | .inr (j, .inr (.inl f)) =>
    Real.exp ((-β / 2) * SUtwo.price (smallLoop a (pinnedColoredLeaf p q η j.castSucc) f))
  | .inr (j, .inr (.inr f)) =>
    Real.exp ((-β / 2) * SUtwo.price (smallLoop a (pinnedColoredLeaf p q η j.succ) f))

def pinnedPairFactor (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (i : PinnedInteraction N a n)
    (η : PinnedLink N a n → Bool) : ℝ :=
  pinnedReplicaFactor β p q η i * pinnedReplicaFactor β p q (fun v => !η v) i

private theorem pinnedReplicaFactor_eq_of_colored_eq (β : ℝ)
    (p p' : WilsonSlicePair a n) (q q' : Fin N → WilsonSlicePair a n)
    (i : PinnedInteraction N a n) (η θ : PinnedLink N a n → Bool)
    (leaf : ∀ t e, (t,e) ∈ pinnedInteractionSupport i →
      pinnedColoredLeaf p q η t e = pinnedColoredLeaf p' q' θ t e) :
    pinnedReplicaFactor β p q η i = pinnedReplicaFactor β p' q' θ i := by
  have face (t : Fin (N + 1)) (f : SmallFace a n)
      (h : ∀ e ∈ pinnedFaceLinks f, (t,e) ∈ pinnedInteractionSupport i) :
      smallLoop a (pinnedColoredLeaf p q η t) f =
        smallLoop a (pinnedColoredLeaf p' q' θ t) f := by
    unfold smallLoop
    dsimp only
    rw [leaf _ _ (h _ (by simp [pinnedFaceLinks])), leaf _ _ (h _ (by simp [pinnedFaceLinks])),
      leaf _ _ (h _ (by simp [pinnedFaceLinks])), leaf _ _ (h _ (by simp [pinnedFaceLinks]))]
  rcases i with _ | ⟨j,e|f|f⟩
  · change top _ _ (pinnedColoredLeaf p q η _) = top _ _ (pinnedColoredLeaf p' q' θ _)
    congr 1
    funext e
    exact leaf _ _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)
  · simp only [pinnedReplicaFactor]
    rw [leaf _ _ (by simp [pinnedInteractionSupport]), leaf _ _ (by simp [pinnedInteractionSupport])]
  · simp only [pinnedReplicaFactor]
    rw [face _ _ (fun e h => Finset.mem_image.mpr ⟨e,h,rfl⟩)]
  · simp only [pinnedReplicaFactor]
    rw [face _ _ (fun e h => Finset.mem_image.mpr ⟨e,h,rfl⟩)]


private theorem pinnedReplicaFactor_local (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) :
    Local pinnedInteractionSupport (fun i η => pinnedReplicaFactor β p q η i) := by
  intro i η θ he
  apply pinnedReplicaFactor_eq_of_colored_eq
  intro t e ht
  unfold pinnedColoredLeaf
  rw [he _ ht]

theorem pinnedPairFactor_congr_history (β : ℝ)
    (p p' : WilsonSlicePair a n) (q q' : Fin N → WilsonSlicePair a n)
    (i : PinnedInteraction N a n) (η : PinnedLink N a n → Bool)
    (agree : ∀ v ∈ pinnedInteractionSupport i, pinnedHistoryLink p q v = pinnedHistoryLink p' q' v) :
    pinnedPairFactor β p q i η = pinnedPairFactor β p' q' i η := by
  have term (θ : PinnedLink N a n → Bool) :
      pinnedReplicaFactor β p q θ i = pinnedReplicaFactor β p' q' θ i := by
    apply pinnedReplicaFactor_eq_of_colored_eq
    intro t e ht
    unfold pinnedColoredLeaf
    rw [agree _ ht]
  unfold pinnedPairFactor
  rw [term η,term (fun v => !η v)]

private theorem pinnedPairFactor_local (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) :
    Local pinnedInteractionSupport (pinnedPairFactor β p q) := by
  intro i η θ h
  unfold pinnedPairFactor
  exact congrArg₂ (· * ·) (pinnedReplicaFactor_local β p q i η θ h)
    (pinnedReplicaFactor_local β p q i _ _ (fun v hv => congrArg Bool.not (h v hv)))

private theorem pinnedPairFactor_even (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) : Foundations.Spectral.ReplicaCluster.Even (pinnedPairFactor β p q) := by
  intro i η
  simp [pinnedPairFactor, mul_comm]

private theorem pinnedColoredLeaf_exchange (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (hR : Disjoint R (pinnedDisagreement N p)) (η : PinnedLink N a n → Bool)
    (t : Fin (N + 1)) :
    pinnedColoredLeaf p (exchangePinnedHistory R q) η t =
      pinnedColoredLeaf p q (flip R η) t := by
  funext e
  unfold pinnedColoredLeaf
  rw [pinnedHistoryLink_exchange p q R hR]
  cases he : η (t,e) <;> by_cases hr : (t,e) ∈ R <;> simp [Foundations.Spectral.ReplicaCluster.flip, he, hr]

private theorem pinnedReplicaFactor_exchange (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (hR : Disjoint R (pinnedDisagreement N p)) (i : PinnedInteraction N a n)
    (η : PinnedLink N a n → Bool) :
    pinnedReplicaFactor β p (exchangePinnedHistory R q) η i =
      pinnedReplicaFactor β p q (flip R η) i := by
  rcases i with _ | ⟨j,e|f|f⟩ <;>
    simp only [pinnedReplicaFactor, pinnedColoredLeaf_exchange p q R hR]

private theorem pinnedPairFactor_exchange (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (hR : Disjoint R (pinnedDisagreement N p)) (i : PinnedInteraction N a n)
    (η : PinnedLink N a n → Bool) :
    pinnedPairFactor β p (exchangePinnedHistory R q) i η =
      pinnedPairFactor β p q i (flip R η) := by
  unfold pinnedPairFactor
  simp only [pinnedReplicaFactor_exchange β p q R hR]
  congr 2
  funext v
  cases he : η v <;> by_cases hv : v ∈ R <;> simp [Foundations.Spectral.ReplicaCluster.flip,hv,he]

/-- In the native history a second ownership coloring is read by
composing it with the first exchange. -/
theorem pinned_pair_factor_after_exchange (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (safe : Disjoint R (pinnedDisagreement N p)) (i : PinnedInteraction N a n)
    (η : PinnedLink N a n → Bool) :
    pinnedPairFactor β p (exchangePinnedHistory R q) i η =
      pinnedPairFactor β p q i (flip R η) :=
  pinnedPairFactor_exchange β p q R safe i η

private theorem pinnedColorWitness : (Finset.univ : Finset (PinnedLink N a n → Bool)).Nonempty :=
  ⟨fun _ => false, Finset.mem_univ _⟩

/-- Exact minimum of the two-sheet weight over local exchanges. Only
colors on the interaction support can affect its value. -/
def pinnedPairBase (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (i : PinnedInteraction N a n) : ℝ :=
  Finset.univ.inf' pinnedColorWitness (pinnedPairFactor β p q i)

private theorem pinnedPairBase_exchange (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (hR : Disjoint R (pinnedDisagreement N p)) (i : PinnedInteraction N a n) :
    pinnedPairBase β p (exchangePinnedHistory R q) i = pinnedPairBase β p q i := by
  unfold pinnedPairBase
  apply le_antisymm
  · apply Finset.le_inf'
    intro η _
    rw [← flip_twice R η, ← pinnedPairFactor_exchange β p q R hR]
    exact Finset.inf'_le _ (Finset.mem_univ _)
  · apply Finset.le_inf'
    intro η _
    rw [pinnedPairFactor_exchange β p q R hR]
    exact Finset.inf'_le _ (Finset.mem_univ _)

private theorem pinnedColoredLeaf_of_continuous {Z : Type*} [TopologicalSpace Z]
    (p : Z → WilsonSlicePair a n) (q : Z → Fin N → WilsonSlicePair a n)
    (pc : Continuous p) (qc : Continuous q)
    (η : PinnedLink N a n → Bool) (t : Fin (N + 1)) :
    Continuous (fun z => pinnedColoredLeaf (p z) (q z) η t) := by
  have node (i : Fin (N+1)) : Continuous
      (fun z => Fin.cons (α := fun _ => WilsonSlicePair a n) (p z) (q z) i) := by
    induction i using Fin.cases with
    | zero => exact pc
    | succ j => exact (continuous_apply j).comp qc
  apply continuous_pi
  intro e
  unfold pinnedColoredLeaf pinnedHistoryLink
  split_ifs
  · exact (continuous_apply e).comp (node t).snd
  · exact (continuous_apply e).comp (node t).fst

private theorem pinnedReplicaFactor_of_continuous {Z : Type*} [TopologicalSpace Z]
    {β : ℝ} (hβ : 0 ≤ β)
    (p : Z → WilsonSlicePair a n) (q : Z → Fin N → WilsonSlicePair a n)
    (pc : Continuous p) (qc : Continuous q) (η : PinnedLink N a n → Bool)
    (i : PinnedInteraction N a n) :
    Continuous (fun z => pinnedReplicaFactor β (p z) (q z) η i) := by
  have cl := pinnedColoredLeaf_of_continuous p q pc qc η
  rcases i with _ | ⟨j,e|f|f⟩
  · exact (heat_top_continuous hβ).comp (cl _)
  · simp only [pinnedReplicaFactor]
    fun_prop (disch := exact cl _)
  · exact Real.continuous_exp.comp
      (continuous_const.mul (SUtwo.continuous_price.comp ((small_con a f).comp (cl _))))
  · exact Real.continuous_exp.comp
      (continuous_const.mul (SUtwo.continuous_price.comp ((small_con a f).comp (cl _))))

private theorem pinnedPairFactor_joint_continuous {β : ℝ} (hβ : 0 ≤ β)
    (i : PinnedInteraction N a n) (η : PinnedLink N a n → Bool) :
    Continuous (fun z : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) =>
      pinnedPairFactor β z.1 z.2 i η) :=
  (pinnedReplicaFactor_of_continuous hβ _ _ continuous_fst continuous_snd η i).mul
    (pinnedReplicaFactor_of_continuous hβ _ _ continuous_fst continuous_snd (fun v => !η v) i)

private theorem pinnedPairFactor_continuous {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (i : PinnedInteraction N a n) (η : PinnedLink N a n → Bool) :
    Continuous (fun q => pinnedPairFactor β p q i η) :=
  (pinnedReplicaFactor_of_continuous hβ _ _ continuous_const continuous_id η i).mul
    (pinnedReplicaFactor_of_continuous hβ _ _ continuous_const continuous_id (fun v => !η v) i)

private theorem pinnedPairBase_continuous {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (i : PinnedInteraction N a n) :
    Continuous (fun q => pinnedPairBase β p q i) :=
  Continuous.finset_inf'_apply pinnedColorWitness
    (fun η _ => pinnedPairFactor_continuous hβ p i η)

def pinnedSourceNormalizer (β : ℝ) (N : ℕ) (p : WilsonSlicePair a n) : ℝ :=
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  (lam μ k ^ N * h p.1)⁻¹ * (lam μ k ^ N * h p.2)⁻¹

private theorem pinned_history_density_factor_product {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) :
    wilsonHistoryDensity (wilsonDirectPairRow β) p q =
      pinnedSourceNormalizer β N p *
        ∏ i : PinnedInteraction N a n, pinnedPairFactor β p q i (fun _ => false) := by
  rw [pinned_history_density_plaquettes hβ p q]
  unfold pinnedSourceNormalizer
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, pinnedPairFactor, pinnedReplicaFactor,
    pinnedColoredLeaf, Bool.false_eq_true, if_false, Bool.not_false, if_true, pinnedHistoryLink]
  have hx (t : Fin (N + 1)) :
      pinnedColoredLeaf p q (fun _ => false) t =
        (Fin.cons (α := fun _ => WilsonSlicePair a n) p q t).1 := by
    funext e
    rfl
  have hy (t : Fin (N + 1)) :
      pinnedColoredLeaf p q (fun _ => true) t =
        (Fin.cons (α := fun _ => WilsonSlicePair a n) p q t).2 := by
    funext e
    rfl
  simp only [hx, hy, wilsonHistoryEnd, div_eq_mul_inv, Fintype.prod_unique]
  ac_rfl

def pinnedTerminalStencil (N : ℕ) (S : Finset (Tile a n)) : Finset (PinnedLink N a n) :=
  S.image (fun e => (Fin.last N, e))

open Classical in
private theorem pinned_expansion_integrable {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (A : Finset (PinnedInteraction N a n))
    {f : Leaf SUtwo a n → ℝ} (fc : Continuous f) :
    Integrable (fun q => expansionWeight
      (fun i (_ : Bool → Bool) => pinnedPairFactor β p q i (fun _ => false))
      (fun i => pinnedPairBase β p q i) Finset.univ A id *
        (f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2))
      (Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))) := by
  classical
  unfold expansionWeight
  let ν := trans n SUtwo a
  have : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Tile a n => SUtwo.probHaar))
    infer_instance
  let μ := Measure.pi (fun _ : Fin N => ν.prod ν)
  have : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => ν.prod ν))
    exact Measure.pi.instIsProbabilityMeasure _
  have : IsFiniteMeasureOnCompacts μ :=
    ⟨fun K _ => (measure_mono (Set.subset_univ K)).trans_lt (by rw [measure_univ]; exact ENNReal.one_lt_top)⟩
  change Integrable _ μ
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  apply Continuous.mul
  · apply Continuous.mul
    · exact continuous_finsetProd _ fun i _ =>
        (pinnedPairFactor_continuous hβ p i _).sub (pinnedPairBase_continuous hβ p i)
    · exact continuous_finsetProd _ fun i _ => pinnedPairBase_continuous hβ p i
  · have ce : Continuous (fun q : Fin N → WilsonSlicePair a n => wilsonHistoryEnd p q) := by
      unfold wilsonHistoryEnd
      refine Fin.cases ?_ (fun j => ?_) (Fin.last N)
      · simpa only [Fin.cons_zero] using continuous_const
      · simpa only [Fin.cons_succ] using continuous_apply j
    exact (fc.comp ce.fst).sub (fc.comp ce.snd)

open Classical in
/-- With the original two parents prescribed, only connected active
plaquettes contribute to the signed terminal difference. The fixed
normalization and all interactions away from the route are retained. -/
theorem wilson_pinned_connected_read {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n))
    (f : Leaf SUtwo a n → ℝ) (fc : Continuous f)
    (hf : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let g := fun q => f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2
    let w := fun i q => pinnedPairFactor β p q i (fun _ => false)
    let b := fun i q => pinnedPairBase β p q i
    (∫ q, wilsonHistoryDensity (wilsonDirectPairRow β) p q * g q ∂μ) =
      pinnedSourceNormalizer β N p *
        ∑ A ∈ reachedSets pinnedInteractionSupport Finset.univ
          (pinnedDisagreement N p) (pinnedTerminalStencil N S),
          ∫ q, expansionWeight (fun i (_ : Bool → Bool) => w i q) (fun i => b i q)
            Finset.univ A id * g q ∂μ := by
  dsimp only
  simp_rw [pinned_history_density_factor_product hβ p, mul_assoc]
  rw [integral_const_mul]
  congr 1
  apply pinned_reached_integral
  · intro R _
    exact exchangePinnedHistory_preserving R
  · intro i R q hR
    exact pinnedPairBase_exchange β p q R hR i
  · intro i R q hR hS
    rw [pinnedPairFactor_exchange β p q R hR]
    exact flip_interaction pinnedInteractionSupport (pinnedPairFactor β p q)
      (pinnedPairFactor_local β p q) (pinnedPairFactor_even β p q) i R hS _
  · intro R q hR hS
    exact pinnedTerminalRead_exchange p q R hR S
      (fun e he => hS (Finset.mem_image.mpr ⟨e,he,rfl⟩)) f hf
  · intro A _
    exact pinned_expansion_integrable hβ p A fc

private theorem pinned_support_straddles {i : PinnedInteraction N a n} {j : Fin N}
    {u z : PinnedLink N a n} (hu : u ∈ pinnedInteractionSupport i)
    (hz : z ∈ pinnedInteractionSupport i) (lo : u.1.val ≤ j.val) (hi : j.val < z.1.val) :
    ∃ e : Tile a n, i = .inr (j, .inl e) := by
  rcases i with _ | ⟨k,e|f|f⟩
  · obtain ⟨_, _, eu⟩ := Finset.mem_image.mp hu
    obtain ⟨_, _, ez⟩ := Finset.mem_image.mp hz
    have eu' : Fin.last N = u.1 := congrArg Prod.fst eu
    have ez' : Fin.last N = z.1 := congrArg Prod.fst ez
    have eq : u.1 = z.1 := eu'.symm.trans ez'
    rw [eq] at lo
    omega
  · have u' : u = (k.castSucc,e) ∨ u = (k.succ,e) := by
      simpa [pinnedInteractionSupport] using hu
    have z' : z = (k.castSucc,e) ∨ z = (k.succ,e) := by
      simpa [pinnedInteractionSupport] using hz
    rcases u' with rfl|rfl <;> rcases z' with rfl|rfl <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at lo hi
    all_goals try omega
    all_goals
      have h : k = j := Fin.ext (by omega)
      exact ⟨e, by rw [h]⟩
  · obtain ⟨_, _, eu⟩ := Finset.mem_image.mp hu
    obtain ⟨_, _, ez⟩ := Finset.mem_image.mp hz
    have eu' : k.castSucc = u.1 := congrArg Prod.fst eu
    have ez' : k.castSucc = z.1 := congrArg Prod.fst ez
    have eq : u.1 = z.1 := eu'.symm.trans ez'
    rw [eq] at lo
    omega
  · obtain ⟨_, _, eu⟩ := Finset.mem_image.mp hu
    obtain ⟨_, _, ez⟩ := Finset.mem_image.mp hz
    have eu' : k.succ = u.1 := congrArg Prod.fst eu
    have ez' : k.succ = z.1 := congrArg Prod.fst ez
    have eq : u.1 = z.1 := eu'.symm.trans ez'
    rw [eq] at lo
    omega

open Classical in
/-- Any contribution to the signed difference uses at least one active
temporal plaquette at each intervening time cut. -/
theorem wilson_pinned_reached_each_cut (p : WilsonSlicePair a n)
    (S : Finset (Tile a n)) {A : Finset (PinnedInteraction N a n)}
    (hA : A ∈ reachedSets pinnedInteractionSupport Finset.univ
      (pinnedDisagreement N p) (pinnedTerminalStencil N S)) (j : Fin N) :
    ∃ e : Tile a n, (.inr (j, .inl e) : PinnedInteraction N a n) ∈ A := by
  classical
  unfold reachedSets at hA
  obtain ⟨v, hv, hreach⟩ := (Finset.mem_filter.mp hA).2
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hv
  have initial (u : PinnedLink N a n) (hu : u ∈ pinnedDisagreement N p) : u.1.val ≤ j.val := by
    have ht : u.1 = 0 := ((Finset.mem_filter.mp hu).2).1
    simp [ht]
  obtain ⟨i, hi, u, hu, z, hz, hlo, hhi⟩ :=
    reached_crosses_level pinnedInteractionSupport (fun u : PinnedLink N a n => u.1.val)
      j.val initial hreach j.isLt
  obtain ⟨e', rfl⟩ := pinned_support_straddles hu hz hlo hhi
  exact ⟨e', hi⟩

private theorem pinnedPairFactor_pos {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (i : PinnedInteraction N a n) (η : PinnedLink N a n → Bool) :
    0 < pinnedPairFactor β p q i η := by
  have h (θ : PinnedLink N a n → Bool) : 0 < pinnedReplicaFactor β p q θ i := by
    rcases i with _ | ⟨j,e|f|f⟩
    · exact (heat_ground (a := a) (G := SUtwo) (n := n) hβ).weight.pos _
    all_goals exact Real.exp_pos _
  exact mul_pos (h η) (h fun v => !η v)

open Classical in
/-- The fraction of the native interaction expansion whose active
support connects the two recorded stencils. All plaquette supports
are the full physical supports, including those outside a chart. -/
def wilsonPinnedConnectionBetween (β : ℝ) (L D : Finset (PinnedLink N a n))
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) : ℝ :=
  let w := fun i (_ : Bool → Bool) => pinnedPairFactor β p q i (fun _ => false)
  let b := fun i => pinnedPairBase β p q i
  (∑ A ∈ reachedSets pinnedInteractionSupport Finset.univ L D,
      expansionWeight w b Finset.univ A id) /
    ∏ i : PinnedInteraction N a n, w i id

open Classical in
/-- Given the actual history values, the fraction of interaction
expansion weight connected from a parent disagreement to the readout. -/
def wilsonPinnedConnection (β : ℝ) (p : WilsonSlicePair a n) (S : Finset (Tile a n))
    (q : Fin N → WilsonSlicePair a n) : ℝ :=
  let w := fun i (_ : Bool → Bool) => pinnedPairFactor β p q i (fun _ => false)
  let b := fun i => pinnedPairBase β p q i
  (∑ A ∈ reachedSets pinnedInteractionSupport Finset.univ
    (pinnedDisagreement N p) (pinnedTerminalStencil N S),
      expansionWeight w b Finset.univ A id) /
    ∏ i : PinnedInteraction N a n, w i id

theorem wilsonPinnedConnection_bounds {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n)) (q : Fin N → WilsonSlicePair a n) :
    0 ≤ wilsonPinnedConnection β p S q ∧ wilsonPinnedConnection β p S q ≤ 1 := by
  classical
  let w := fun i (_ : Bool → Bool) => pinnedPairFactor β p q i (fun _ => false)
  let b := fun i => pinnedPairBase β p q i
  have hw (i : PinnedInteraction N a n) : 0 < w i id := pinnedPairFactor_pos hβ p q i _
  have hb (i : PinnedInteraction N a n) : 0 ≤ b i :=
    Finset.le_inf' _ _ fun η _ => (pinnedPairFactor_pos hβ p q i η).le
  have hbw (i : PinnedInteraction N a n) : b i ≤ w i id :=
    Finset.inf'_le _ (Finset.mem_univ (fun _ => false))
  have term (A : Finset (PinnedInteraction N a n)) :
      0 ≤ expansionWeight w b Finset.univ A id :=
    expansionWeight_nonneg w b Finset.univ A id hb hbw
  have hd : 0 < ∏ i : PinnedInteraction N a n, w i id :=
    Finset.prod_pos (fun i _ => hw i)
  unfold wilsonPinnedConnection
  dsimp only
  refine ⟨div_nonneg (Finset.sum_nonneg fun A _ => term A) hd.le, ?_⟩
  apply (div_le_one hd).2
  change _ ≤ ∏ i : PinnedInteraction N a n, w i id
  rw [product_expansion w b Finset.univ id]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset _ _
  · exact fun A _ _ => term A

/-- The transfer of a terminal signed read equals its expectation
multiplied by the connection fraction under the original history law. -/
theorem wilson_pinned_connection_identity {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n))
    (f : Leaf SUtwo a n → ℝ) (fc : Continuous f)
    (hf : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let g := fun q => f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2
    let d := wilsonHistoryDensity (wilsonDirectPairRow β) p
    (∫ q, d q * g q ∂μ) = ∫ q, d q * wilsonPinnedConnection β p S q * g q ∂μ := by
  classical
  dsimp only
  rw [wilson_pinned_connected_read hβ p S f fc hf, ← integral_finsetSum]
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q
    rw [pinned_history_density_factor_product hβ p q]
    unfold wilsonPinnedConnection
    dsimp only
    rw [← Finset.sum_mul]
    have hp : 0 < ∏ i : PinnedInteraction N a n, pinnedPairFactor β p q i (fun _ => false) :=
      Finset.prod_pos fun i _ => pinnedPairFactor_pos hβ p q i _
    field_simp [hp.ne']
  · exact fun A _ => pinned_expansion_integrable hβ p A fc

open Classical in
/-- The interactions met by a cut, with the whole support of each
straddling plaquette retained on the two sides. -/
def pinnedCutInteractions (R : Finset (PinnedLink N a n)) :
    Finset (PinnedInteraction N a n) :=
  Finset.univ.filter fun i =>
    (∃ u ∈ pinnedInteractionSupport i, u ∈ R) ∧
    (∃ v ∈ pinnedInteractionSupport i, v ∉ R)


def pinnedInteractionLogCharge (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (i : PinnedInteraction N a n) : ℝ :=
  Real.log (pinnedPairFactor β p q i (fun _ => false)) -
    Real.log (pinnedPairFactor β p q i (Foundations.Spectral.ReplicaCluster.flip R (fun _ => false)))

/-- The signed likelihood charge of an arbitrary licensed contour.
Only interactions that meet both sides are present. -/
def pinnedContourLogAction (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n)) : ℝ :=
  ∑ i ∈ pinnedCutInteractions R, pinnedInteractionLogCharge β p q R i


/-- The original interactions for which both sides of the contour contain
a genuine replica discrepancy. A matched link can still lie in the
geometric support of an interaction without carrying its exchange cost. -/
def pinnedUnmatchedCutInteractions (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n)) :
    Finset (PinnedInteraction N a n) :=
  open Classical in
  (pinnedCutInteractions R).filter fun i =>
    (∃ u ∈ pinnedInteractionSupport i, u ∈ R ∧
      (pinnedHistoryLink p q u).1 ≠ (pinnedHistoryLink p q u).2) ∧
    (∃ v ∈ pinnedInteractionSupport i, v ∉ R ∧
      (pinnedHistoryLink p q v).1 ≠ (pinnedHistoryLink p q v).2)

private theorem pinned_pair_factor_congr_on_disagreement (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (i : PinnedInteraction N a n)
    (η θ : PinnedLink N a n → Bool)
    (agree : ∀ v ∈ pinnedInteractionSupport i,
      (pinnedHistoryLink p q v).1 ≠ (pinnedHistoryLink p q v).2 → η v = θ v) :
    pinnedPairFactor β p q i η = pinnedPairFactor β p q i θ := by
  classical
  have coeff (δ δ' : PinnedLink N a n → Bool)
      (h : ∀ v ∈ pinnedInteractionSupport i,
        (pinnedHistoryLink p q v).1 ≠ (pinnedHistoryLink p q v).2 → δ v = δ' v) :
      pinnedReplicaFactor β p q δ i = pinnedReplicaFactor β p q δ' i := by
    apply pinnedReplicaFactor_eq_of_colored_eq
    intro t e ht
    unfold pinnedColoredLeaf
    by_cases eq : (pinnedHistoryLink p q (t,e)).1 = (pinnedHistoryLink p q (t,e)).2
    · simp [eq]
    · rw [h (t,e) ht eq]
  unfold pinnedPairFactor
  rw [coeff η θ agree,coeff _ _ (fun v hv hv' => congrArg Bool.not (agree v hv hv'))]

/-- An interaction can change the contour likelihood only when it has
unmatched members on both sides. Equal members cancel in the actual
Wilson factors, including at the pinned terminal interaction. -/
theorem pinned_contour_log_action_on_unmatched (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n)) :
    pinnedContourLogAction β p q R =
      ∑ i ∈ pinnedUnmatchedCutInteractions p q R,pinnedInteractionLogCharge β p q R i := by
  classical
  unfold pinnedContourLogAction pinnedUnmatchedCutInteractions
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi no
  have outside := fun (h : _) => no (Finset.mem_filter.mpr ⟨hi,h⟩)
  have eq : pinnedPairFactor β p q i
      (Foundations.Spectral.ReplicaCluster.flip R (fun _ => false)) =
      pinnedPairFactor β p q i (fun _ => false) := by
    by_cases h : ∃ u ∈ pinnedInteractionSupport i, u ∈ R ∧
        (pinnedHistoryLink p q u).1 ≠ (pinnedHistoryLink p q u).2
    · have other (v) (hv : v ∈ pinnedInteractionSupport i)
          (hd : (pinnedHistoryLink p q v).1 ≠ (pinnedHistoryLink p q v).2) : v ∈ R := by
        by_contra nv
        exact outside ⟨h,⟨v,hv,nv,hd⟩⟩
      refine (pinned_pair_factor_congr_on_disagreement β p q i _ (fun _ => !false) ?_).trans ?_
      · intro v hv hd
        simp [Foundations.Spectral.ReplicaCluster.flip,other v hv hd]
      · exact pinnedPairFactor_even β p q i (fun _ => false)
    · apply pinned_pair_factor_congr_on_disagreement
      intro v hv hd
      have nv : v ∉ R := fun mem => h ⟨v,hv,mem,hd⟩
      simp [Foundations.Spectral.ReplicaCluster.flip,nv]
  simp [pinnedInteractionLogCharge,eq]

theorem pinned_contour_joint_log_action_continuous {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) :
    Continuous (fun v : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) =>
      pinnedContourLogAction β v.1 v.2 R) := by
  unfold pinnedContourLogAction pinnedInteractionLogCharge
  apply continuous_finsetSum
  intro i _
  exact ((pinnedPairFactor_joint_continuous hβ i (fun _ => false)).log
    (fun v => (pinnedPairFactor_pos hβ v.1 v.2 i _).ne')).sub
    ((pinnedPairFactor_joint_continuous hβ i (Foundations.Spectral.ReplicaCluster.flip R (fun _ => false))).log
      (fun v => (pinnedPairFactor_pos hβ v.1 v.2 i _).ne'))

theorem pinned_contour_log_action_continuous {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (R : Finset (PinnedLink N a n)) :
    Continuous (fun q => pinnedContourLogAction β p q R) := by
  unfold pinnedContourLogAction pinnedInteractionLogCharge
  apply continuous_finsetSum
  intro i _
  exact ((pinnedPairFactor_continuous hβ p i (fun _ => false)).log
    (fun q => (pinnedPairFactor_pos hβ p q i _).ne')).sub
    ((pinnedPairFactor_continuous hβ p i (Foundations.Spectral.ReplicaCluster.flip R (fun _ => false))).log
      (fun q => (pinnedPairFactor_pos hβ p q i _).ne'))

private theorem pinned_pair_factor_off_contour (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (i : PinnedInteraction N a n) (off : i ∉ pinnedCutInteractions R)
    (η : PinnedLink N a n → Bool) :
    pinnedPairFactor β p q i (Foundations.Spectral.ReplicaCluster.flip R η) =
      pinnedPairFactor β p q i η := by
  classical
  by_cases inside : ∃ u ∈ pinnedInteractionSupport i, u ∈ R
  · have all (u) (hu : u ∈ pinnedInteractionSupport i) : u ∈ R := by
      by_contra h
      exact off (Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside,⟨u,hu,h⟩⟩)
    have eq := pinnedPairFactor_local β p q i (Foundations.Spectral.ReplicaCluster.flip R η)
      (fun u => !η u) (fun u hu => by simp [Foundations.Spectral.ReplicaCluster.flip,all u hu])
    exact eq.trans (pinnedPairFactor_even β p q i η)
  · exact pinnedPairFactor_local β p q i (Foundations.Spectral.ReplicaCluster.flip R η)
      η (fun u hu => by
        have h : u ∉ R := fun hm => inside ⟨u,hu,hm⟩
        simp [Foundations.Spectral.ReplicaCluster.flip,h])

/-- A second exchange preserves the charge of a cut when their straddling
interaction sets are disjoint. The second exchange can still move an
entire plaquette on the first cut. -/
theorem pinned_contour_log_action_other_exchange (β : ℝ)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (R Q : Finset (PinnedLink N a n)) (safe : Disjoint Q (pinnedDisagreement N p))
    (separate : Disjoint (pinnedCutInteractions R) (pinnedCutInteractions Q)) :
    pinnedContourLogAction β p (exchangePinnedHistory Q q) R =
      pinnedContourLogAction β p q R := by
  unfold pinnedContourLogAction
  apply Finset.sum_congr rfl
  intro i hi
  have off : i ∉ pinnedCutInteractions Q := fun h => Finset.disjoint_left.mp separate hi h
  unfold pinnedInteractionLogCharge
  simp_rw [pinnedPairFactor_exchange β p q Q safe,
    pinned_pair_factor_off_contour β p q Q i off]

/-- Repeating the same contour exchange interchanges the two interaction
weights and reverses the signed charge. -/
theorem pinned_contour_log_action_exchange (β : ℝ)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (R : Finset (PinnedLink N a n)) (safe : Disjoint R (pinnedDisagreement N p)) :
    pinnedContourLogAction β p (exchangePinnedHistory R q) R =
      -pinnedContourLogAction β p q R := by
  unfold pinnedContourLogAction
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold pinnedInteractionLogCharge
  simp_rw [pinnedPairFactor_exchange β p q R safe,
    Foundations.Spectral.ReplicaCluster.flip_twice]
  ring

/-- The part of the density that can vary in the exterior. The source
normalization stays here because the initial pair belongs to the exterior. -/
def pinnedExteriorFactor (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n)) : ℝ :=
  pinnedSourceNormalizer β N p *
    ∏ i ∈ Finset.univ.filter (fun i => ¬ pinnedInteractionSupport i ⊆ R),
      pinnedPairFactor β p q i (fun _ => false)

theorem pinned_interior_factor_pos {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (R : Finset (PinnedLink N a n)) :
    0 < ∏ i ∈ Finset.univ.filter (fun i => pinnedInteractionSupport i ⊆ R),
      pinnedPairFactor β p q i (fun _ => false) :=
  Finset.prod_pos fun i _ => pinnedPairFactor_pos hβ p q i _

/-- Fixing the interior removes exactly the factors supported there.
The interior multiplier can be evaluated on any completion of that interior. -/
theorem pinned_history_density_factor_exterior {β : ℝ} (hβ : 0 ≤ β)
    (p p' : WilsonSlicePair a n) (q q' : Fin N → WilsonSlicePair a n)
    (R : Finset (PinnedLink N a n))
    (agree : ∀ v ∈ R, pinnedHistoryLink p q v = pinnedHistoryLink p' q' v) :
    wilsonHistoryDensity (wilsonDirectPairRow β) p q =
      (∏ i ∈ Finset.univ.filter (fun i => pinnedInteractionSupport i ⊆ R),
        pinnedPairFactor β p' q' i (fun _ => false)) * pinnedExteriorFactor β p q R := by
  rw [pinned_history_density_factor_product hβ]
  unfold pinnedExteriorFactor
  have inter :
      (∏ i ∈ Finset.univ.filter (fun i => pinnedInteractionSupport i ⊆ R),
        pinnedPairFactor β p' q' i (fun _ => false)) =
      (∏ i ∈ Finset.univ.filter (fun i => pinnedInteractionSupport i ⊆ R),
        pinnedPairFactor β p q i (fun _ => false)) := by
    apply Finset.prod_congr rfl
    intro i hi
    exact (pinnedPairFactor_congr_history β p p' q q' i _ fun v hv =>
      agree v ((Finset.mem_filter.mp hi).2 hv)).symm
  rw [inter, ← mul_assoc, mul_comm (∏ i ∈ Finset.univ.filter (fun i => pinnedInteractionSupport i ⊆ R),
    pinnedPairFactor β p q i (fun _ => false)), mul_assoc, Finset.prod_filter_mul_prod_filter_not]

/-- Ownership exchange in an open Wilson history changes exactly
the interaction weights on its separating contour. The formula
also records the vacuum contribution when the terminal slice is
only partly exchanged. -/
theorem pinned_contour_log_density {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (R : Finset (PinnedLink N a n)) (hR : Disjoint R (pinnedDisagreement N p)) :
    wilsonHistoryDensity (wilsonDirectPairRow β) p (exchangePinnedHistory R q) =
      Real.exp (-pinnedContourLogAction β p q R) *
        wilsonHistoryDensity (wilsonDirectPairRow β) p q := by
  classical
  let a₀ := fun i => pinnedPairFactor β p q i (fun _ => false)
  let a₁ := fun i => pinnedPairFactor β p q i (Foundations.Spectral.ReplicaCluster.flip R (fun _ => false))
  let C := pinnedCutInteractions R
  have pos₀ (i) : 0 < a₀ i := pinnedPairFactor_pos hβ p q i _
  have pos₁ (i) : 0 < a₁ i := pinnedPairFactor_pos hβ p q i _
  have eq (i) : a₁ i = Real.exp (-(if i ∈ C then Real.log (a₀ i)-Real.log (a₁ i) else 0))*a₀ i := by
    by_cases h : i ∈ C
    · rw [if_pos h,neg_sub,Real.exp_sub,Real.exp_log (pos₁ i),Real.exp_log (pos₀ i),
        div_mul_cancel₀ _ (pos₀ i).ne']
    · rw [if_neg h,neg_zero,Real.exp_zero,one_mul]
      exact pinned_pair_factor_off_contour β p q R i h _
  rw [pinned_history_density_factor_product hβ p, pinned_history_density_factor_product hβ p]
  simp_rw [pinnedPairFactor_exchange β p q R hR]
  change pinnedSourceNormalizer β N p * (∏ i, a₁ i) =
    Real.exp (-pinnedContourLogAction β p q R) * (pinnedSourceNormalizer β N p * ∏ i, a₀ i)
  have e : (∏ i, a₁ i) = Real.exp (-pinnedContourLogAction β p q R) * ∏ i, a₀ i := by
    conv_lhs => rw [Finset.prod_congr rfl fun i _ => eq i]
    rw [Finset.prod_mul_distrib,← Real.exp_sum,Finset.sum_neg_distrib,← Finset.sum_filter]
    have h : (Finset.univ.filter fun i => i ∈ C) = C := by ext; simp
    rw [h]
    rfl
  rw [e]
  ring


/-- Exchange a shaped contour in one common frame of the two
histories and return all exterior links to their original frames. -/
def exchangeTransportedPinnedContour (u : Thread SUtwo a n)
    (R : Finset (PinnedLink N a n)) :
    (Fin N → WilsonSlicePair a n) → Fin N → WilsonSlicePair a n :=
  pinnedStripRepaint u ∘ exchangePinnedHistory R ∘ pinnedStripRepaint u⁻¹

theorem exchange_transported_pinned_contour_preserving (u : Thread SUtwo a n)
    (R : Finset (PinnedLink N a n)) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    MeasurePreserving (exchangeTransportedPinnedContour u R) μ μ :=
  (pinned_strip_repaint_preserving u).comp
    ((exchangePinnedHistory_preserving R).comp (pinned_strip_repaint_preserving u⁻¹))

theorem pinned_repaint_contour_node (u : Thread SUtwo a n)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) (i : Fin (N+1)) :
    Fin.cons (α := fun _ => WilsonSlicePair a n) (pinnedStripRepaintPair u p)
      (pinnedStripRepaint u q) i =
      pinnedStripRepaintPair u (Fin.cons (α := fun _ => WilsonSlicePair a n) p q i) := by
  induction i using Fin.cases <;> rfl

theorem pinned_contour_transported_log_density {β : ℝ} (hβ : 0 ≤ β)
    (u : Thread SUtwo a n) (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (R : Finset (PinnedLink N a n))
    (safe : Disjoint R (pinnedDisagreement N (pinnedStripRepaintPair u⁻¹ p))) :
    wilsonHistoryDensity (wilsonDirectPairRow β) p (exchangeTransportedPinnedContour u R q) =
      Real.exp (-(pinnedContourLogAction β (pinnedStripRepaintPair u⁻¹ p)
        (pinnedStripRepaint u⁻¹ q) R))* wilsonHistoryDensity (wilsonDirectPairRow β) p q := by
  let p' := pinnedStripRepaintPair u⁻¹ p
  let q' := pinnedStripRepaint u⁻¹ q
  let Q := exchangePinnedHistory R q'
  have eq : pinnedStripRepaintPair u p' = p := by
    simp [p',pinnedStripRepaintPair,repaint_split,mul_inv_cancel,repaint_one]
  calc
    _ = wilsonHistoryDensity (wilsonDirectPairRow β) p' Q := by
      change wilsonHistoryDensity (wilsonDirectPairRow β) p (pinnedStripRepaint u Q) = _
      exact (congrArg (fun z => wilsonHistoryDensity (wilsonDirectPairRow β) z
        (pinnedStripRepaint u Q)) eq).symm.trans (pinned_strip_repaint_density hβ u p' Q)
    _ = Real.exp (-pinnedContourLogAction β p' q' R) *
        wilsonHistoryDensity (wilsonDirectPairRow β) p' q' :=
      pinned_contour_log_density hβ p' q' R safe
    _ = _ := by rw [pinned_strip_repaint_density hβ u⁻¹ p q]

theorem pinned_transported_contour_read_exchange (u : Thread SUtwo a n)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (safe : Disjoint R (pinnedDisagreement N (pinnedStripRepaintPair u⁻¹ p)))
    (i : Fin (N+1)) (S : Finset (Tile a n)) (cover : ∀ e ∈ S, (i,e) ∈ R)
    (f : Leaf SUtwo a n → ℝ) (loc : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (inv : ∀ (w : Thread SUtwo a n) X, f (repaint a X w) = f X) :
    let x := Fin.cons (α := fun _ => WilsonSlicePair a n) p q i
    let y := Fin.cons (α := fun _ => WilsonSlicePair a n) p (exchangeTransportedPinnedContour u R q) i
    f y.1 - f y.2 = -(f x.1 - f x.2) := by
  intro x y
  let p' := pinnedStripRepaintPair u⁻¹ p
  let q' := pinnedStripRepaint u⁻¹ q
  let Q := exchangePinnedHistory R q'
  have eq : pinnedStripRepaintPair u p' = p := by
    simp [p',pinnedStripRepaintPair,repaint_split,mul_inv_cancel,repaint_one]
  have ey : y = pinnedStripRepaintPair u
      (Fin.cons (α := fun _ => WilsonSlicePair a n) p' Q i) := by
    unfold y
    change Fin.cons (α := fun _ => WilsonSlicePair a n) p (pinnedStripRepaint u Q) i = _
    rw [← eq,pinned_repaint_contour_node]
  have ex := pinned_repaint_contour_node u⁻¹ p q i
  have odd := pinnedSliceRead_exchange p' q' R safe i S cover f loc
  change f (Fin.cons (α := fun _ => WilsonSlicePair a n) p' Q i).1 -
    f (Fin.cons (α := fun _ => WilsonSlicePair a n) p' Q i).2 =
      -(f (Fin.cons (α := fun _ => WilsonSlicePair a n) p' q' i).1 -
        f (Fin.cons (α := fun _ => WilsonSlicePair a n) p' q' i).2) at odd
  rw [show Fin.cons (α := fun _ => WilsonSlicePair a n) p' q' i =
    pinnedStripRepaintPair u⁻¹ x from ex] at odd
  rw [ey]
  simpa only [pinnedStripRepaintPair,inv] using odd


private def contourSliceExchange (R : Finset (PinnedLink N a n)) (j : Fin N)
    (u : Thread SUtwo a n) (x : WilsonSlicePair a n) : WilsonSlicePair a n :=
  pinnedStripRepaintPair u
    (Replica.exch (Finset.univ.filter fun e => (j.succ,e) ∉ R)
      (pinnedStripRepaintPair u⁻¹ x))

private theorem contour_slice_exchange_continuous (R : Finset (PinnedLink N a n)) (j : Fin N) :
    Continuous (Function.uncurry (contourSliceExchange R j)) := by
  let X := Thread SUtwo a n × WilsonSlicePair a n
  let D := Finset.univ.filter fun e : Tile a n => (j.succ,e) ∉ R
  have h : Continuous (fun z : X => pinnedStripRepaintPair z.1⁻¹ z.2) :=
    (pinned_strip_repaint_pair_continuous (a := a) (n := n)).comp
      (continuous_fst.inv.prodMk continuous_snd)
  have E : Continuous (Replica.exch D : WilsonSlicePair a n → WilsonSlicePair a n) := by
    apply Continuous.prodMk <;> apply continuous_pi <;> intro e
    all_goals
      split_ifs <;> exact (continuous_apply e).comp (by first | exact continuous_fst | exact continuous_snd)
  change Continuous (fun z : X => pinnedStripRepaintPair z.1
    (Replica.exch D (pinnedStripRepaintPair z.1⁻¹ z.2)))
  exact (pinned_strip_repaint_pair_continuous (a := a) (n := n)).comp
    (continuous_fst.prodMk (E.comp h))

private theorem contour_slice_exchange_preserving (R : Finset (PinnedLink N a n)) (j : Fin N)
    (u : Thread SUtwo a n) :
    let ν := trans n SUtwo a
    MeasurePreserving (contourSliceExchange R j u) (ν.prod ν) (ν.prod ν) := by
  intro ν
  have one (w : Thread SUtwo a n) : MeasurePreserving (pinnedStripRepaintPair w)
      (ν.prod ν) (ν.prod ν) := by
    have h : MeasurePreserving (fun X : Leaf SUtwo a n => repaint a X w) ν ν :=
      measurePreserving_pi _ _ fun e : Tile a n =>
        Orient.conj_mp (w e.1) (w (forward a e.1 e.2))
    exact (MeasurePreserving.id ν).prod h
  exact (one u).comp ((Replica.exch_preserving SUtwo.probHaar _).comp (one u⁻¹))

/-- If all exchanged links lie in the free interval, the frame can
be read from the actual held exterior. Conditional Haar, and hence
the reference measure of the full pinned history, is preserved. -/
theorem pinned_contour_selected_frame_preserving (p : WilsonSlicePair a n) (s t : Fin N)
    (R : Finset (PinnedLink N a n))
    (inside : ∀ v ∈ R, s.val < v.1.val ∧ v.1.val ≤ t.val)
    (U : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) →
      Thread SUtwo a n) (Um : Measurable U) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    MeasurePreserving (fun q =>
      exchangeTransportedPinnedContour (U (pinnedTimeStripExterior p s t q)) R q) μ μ := by
  classical
  intro μ
  have h := exterior_selected_pi_preserving ((trans n SUtwo a).prod (trans n SUtwo a)) p s t U Um
    (contourSliceExchange R) (fun j => (contour_slice_exchange_continuous R j).measurable)
    (contour_slice_exchange_preserving R)
  have f (q : Fin N → WilsonSlicePair a n) (j : Fin N) :
      exchangeTransportedPinnedContour (U (pinnedTimeStripExterior p s t q)) R q j =
        if s.val < j.succ.val ∧ j.succ.val ≤ t.val then
          contourSliceExchange R j (U (pinnedTimeStripExterior p s t q)) (q j) else q j := by
    let u := U (pinnedTimeStripExterior p s t q)
    change contourSliceExchange R j u (q j) = _
    by_cases hj : s.val < j.succ.val ∧ j.succ.val ≤ t.val
    · rw [if_pos hj]
    · rw [if_neg hj]
      have notMoved (e : Tile a n) : (j.succ,e) ∉ R := fun he => hj (inside _ he)
      have eq (z : WilsonSlicePair a n) :
          Replica.exch (Finset.univ.filter fun e : Tile a n => (j.succ,e) ∉ R) z = z := by
        apply Prod.ext <;> funext e <;> simp [Replica.exch,notMoved]
      unfold contourSliceExchange
      rw [eq]
      simp [pinnedStripRepaintPair,repaint_split,mul_inv_cancel,repaint_one]
  rw [funext fun q => funext (f q)]
  exact h

theorem pinned_contour_interval_safe (p : WilsonSlicePair a n) (s t : Fin N)
    (R : Finset (PinnedLink N a n)) (inside : ∀ v ∈ R, s.val < v.1.val ∧ v.1.val ≤ t.val) :
    Disjoint R (pinnedDisagreement N p) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hR hd
  have a := (inside v hR).1
  have b := (Finset.mem_filter.mp hd).2.1
  rw [b] at a
  exact Nat.not_lt_zero _ a

/-- The normalized native path density is continuous and strictly
positive, with the pins and cutoff held fixed. -/
theorem pinned_direct_history_density_continuous {β : ℝ} (hβ : 0 ≤ β) (p : WilsonSlicePair a n) :
    Continuous (fun q : Fin N → WilsonSlicePair a n =>
      wilsonHistoryDensity (wilsonDirectPairRow β) p q) := by
  simp_rw [pinned_history_density_factor_product hβ p]
  exact continuous_const.mul (continuous_finsetProd _ fun i _ =>
    pinnedPairFactor_continuous hβ p i (fun _ => false))

theorem pinned_direct_history_density_pos {β : ℝ} (hβ : 0 ≤ β) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) :
    0 < wilsonHistoryDensity (wilsonDirectPairRow β) p q := by
  rw [pinned_history_density_factor_product hβ p q]
  have G := temporal_kernel_ground (a := a) (n := n) hβ
  have h := mul_pos (mul_pos (pow_pos G.lam_pos N) (G.weight.pos p.1))
    (mul_pos (pow_pos G.lam_pos N) (G.weight.pos p.2))
  have norm : 0 < pinnedSourceNormalizer β N p := by
    unfold pinnedSourceNormalizer
    rw [← mul_inv]
    exact inv_pos.mpr h
  exact mul_pos norm (Finset.prod_pos fun i _ => pinnedPairFactor_pos hβ p q i _)

/-- If the terminal membership is constant on the whole slice,
the vacuum factor does not straddle the contour. -/
theorem pinned_vacuum_off_contour (R : Finset (PinnedLink N a n))
    (terminal : (∀ e : Tile a n, (Fin.last N,e) ∈ R) ∨
      (∀ e : Tile a n, (Fin.last N,e) ∉ R)) :
    (Sum.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R := by
  classical
  intro h
  obtain ⟨_,⟨u,hu,ur⟩,⟨v,hv,vr⟩⟩ := Finset.mem_filter.mp h
  unfold pinnedInteractionSupport at hu hv
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hv
  rcases terminal with all|none
  · exact vr (all v)
  · exact none u ur


/-- The stencil itself forms an exchange region when the readout
is interior. No spatial enlargement or terminal strip is needed. -/
def pinnedSliceContour (i : Fin (N+1)) (S : Finset (Tile a n)) :
    Finset (PinnedLink N a n) := S.image (fun e => (i,e))

theorem mem_pinned_slice_contour (i t : Fin (N+1)) (S : Finset (Tile a n)) (e : Tile a n) :
    (t,e) ∈ pinnedSliceContour i S ↔ t = i ∧ e ∈ S := by
  classical
  unfold pinnedSliceContour
  constructor
  · rintro (h : _)
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp h
    rcases Prod.mk.inj eq with ⟨ht,he⟩
    exact ⟨ht.symm,he ▸ hv⟩
  · rintro ⟨rfl,he⟩
    exact Finset.mem_image.mpr ⟨e,he,rfl⟩

theorem pinned_slice_contour_safe (i : Fin (N+1)) (S : Finset (Tile a n)) (hi : i ≠ 0)
    (p : WilsonSlicePair a n) :
    Disjoint (pinnedSliceContour i S) (pinnedDisagreement N p) := by
  classical
  apply Finset.disjoint_left.mpr
  rintro ⟨t,e⟩ hr hd
  have a := (mem_pinned_slice_contour i t S e).mp hr
  have b := (Finset.mem_filter.mp hd).2.1
  exact hi (a.1.symm.trans b)

theorem pinned_slice_contour_no_vacuum (i : Fin (N+1)) (S : Finset (Tile a n))
    (hi : i ≠ Fin.last N) :
    (Sum.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions (pinnedSliceContour i S) :=
  pinned_vacuum_off_contour _ (.inr fun e he =>
    hi ((mem_pinned_slice_contour i (Fin.last N) S e).mp he).1.symm)

theorem pinned_slice_contour_temporal (i : Fin (N+1)) (S : Finset (Tile a n))
    (j : Fin N) (e : Tile a n) :
    (Sum.inr (j, Sum.inl e) : PinnedInteraction N a n) ∈
      pinnedCutInteractions (pinnedSliceContour i S) ↔
      e ∈ S ∧ (j.castSucc = i ∨ j.succ = i) := by
  classical
  have ne : j.castSucc ≠ j.succ := fun h => by
    have p := congrArg Fin.val h
    simp only [Fin.val_castSucc,Fin.val_succ] at p
    omega
  constructor
  · intro h
    obtain ⟨u,hu,hR⟩ := (Finset.mem_filter.mp h).2.1
    change u ∈ ({(j.castSucc,e),(j.succ,e)} : Finset (PinnedLink N a n)) at hu
    rcases Finset.mem_insert.mp hu with e₁|e₂
    · subst u
      have h := (mem_pinned_slice_contour i j.castSucc S e).mp hR
      exact ⟨h.2,Or.inl h.1⟩
    · rw [Finset.mem_singleton] at e₂
      subst u
      have h := (mem_pinned_slice_contour i j.succ S e).mp hR
      exact ⟨h.2,Or.inr h.1⟩
  · rintro ⟨he,h₁|h₂⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨(j.castSucc,e),by simp [pinnedInteractionSupport],(mem_pinned_slice_contour _ _ _ _).mpr ⟨h₁,he⟩⟩,
        ⟨(j.succ,e),by simp [pinnedInteractionSupport],fun hr => ne ?_⟩⟩
      exact h₁.trans ((mem_pinned_slice_contour _ _ _ _).mp hr).1.symm
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨(j.succ,e),by simp [pinnedInteractionSupport],(mem_pinned_slice_contour _ _ _ _).mpr ⟨h₂,he⟩⟩,
        ⟨(j.castSucc,e),by simp [pinnedInteractionSupport],fun hr => ne ?_⟩⟩
      exact ((mem_pinned_slice_contour _ _ _ _).mp hr).1.trans h₂.symm


/-- The spatial faces reached from a readout stencil, before reading
either of the histories. -/
def pinnedStencilFaces (S : Finset (Tile a n)) : Finset (SmallFace a n) :=
  Finset.univ.filter fun f => ∃ e ∈ pinnedFaceLinks f, e ∈ S

def pinnedStencilHalo (S : Finset (Tile a n)) : Finset (Tile a n) :=
  S ∪ (pinnedStencilFaces S).biUnion pinnedFaceLinks

private theorem pinned_slice_contour_spatial_hit (i t : Fin (N+1)) (S : Finset (Tile a n))
    (f : SmallFace a n) (hit : ∃ v ∈ (pinnedFaceLinks f).image (fun e => (t,e)),
      v ∈ pinnedSliceContour i S) : t = i ∧ f ∈ pinnedStencilFaces S := by
  classical
  obtain ⟨v,hv,hr⟩ := hit
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
  have h := (mem_pinned_slice_contour i t S e).mp hr
  exact ⟨h.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,he,h.2⟩⟩

private theorem pinned_small_face_member_in_links (f : SmallFace a n) (k : Fin 4) :
    smallFaceMember f k ∈ pinnedFaceLinks f := by
  classical
  fin_cases k <;> simp [smallFaceMember,pinnedFaceLinks]

/-- Every straddling interaction for a one-slice stencil lies in
one of the two adjacent slabs. The separating set is built from
the actual labeled temporal links and incident spatial faces. -/
theorem pinned_slice_contour_card_bound (i : Fin (N+1)) (S : Finset (Tile a n))
    (j k : Fin N) (left : j.succ = i) (right : k.castSucc = i)
    (terminal : i ≠ Fin.last N) :
    (pinnedCutInteractions (pinnedSliceContour i S)).card ≤
      2*S.card + 2*(pinnedStencilFaces S).card := by
  classical
  let I := PinnedInteraction N a n
  let T (m : Fin N) : Finset I := S.image (fun e => (.inr (m,.inl e) : I))
  let L : Finset I := (pinnedStencilFaces S).image (fun f => (.inr (k,.inr (.inl f)) : I))
  let H : Finset I := (pinnedStencilFaces S).image (fun f => (.inr (j,.inr (.inr f)) : I))
  have sub : pinnedCutInteractions (pinnedSliceContour i S) ⊆ T j ∪ T k ∪ L ∪ H := by
    intro v hv
    rcases v with _ | ⟨m,e|f|f⟩
    · exact False.elim (pinned_slice_contour_no_vacuum i S terminal hv)
    · obtain ⟨he,hm|hm⟩ := (pinned_slice_contour_temporal i S m e).mp hv
      · have eq : m = k := Fin.castSucc_injective _ (hm.trans right.symm)
        subst m
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨e,he,rfl⟩)))
      · have eq : m = j := Fin.succ_injective _ (hm.trans left.symm)
        subst m
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨e,he,rfl⟩)))
    · have hit := pinned_slice_contour_spatial_hit i m.castSucc S f (Finset.mem_filter.mp hv).2.1
      have eq : m = k := Fin.castSucc_injective _ (hit.1.trans right.symm)
      subst m
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f,hit.2,rfl⟩))
    · have hit := pinned_slice_contour_spatial_hit i m.succ S f (Finset.mem_filter.mp hv).2.1
      have eq : m = j := Fin.succ_injective _ (hit.1.trans left.symm)
      subst m
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f,hit.2,rfl⟩)
  have a := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have t₁ : (T j).card ≤ S.card := Finset.card_image_le
  have t₂ : (T k).card ≤ S.card := Finset.card_image_le
  have l₁ : L.card ≤ (pinnedStencilFaces S).card := Finset.card_image_le
  have l₂ : H.card ≤ (pinnedStencilFaces S).card := Finset.card_image_le
  have b := Finset.card_union_le (T j ∪ T k) L
  have c := Finset.card_union_le (T j) (T k)
  omega

/-- Every connected contribution has a straddling interaction on
every cut separating the initial disagreement from the readout. -/
theorem wilson_pinned_reached_between_contour (L D : Finset (PinnedLink N a n)) (R : Finset (PinnedLink N a n))
    (left : L ⊆ R)
    (right : Disjoint D R)
    {A : Finset (PinnedInteraction N a n)}
    (hA : A ∈ reachedSets pinnedInteractionSupport Finset.univ
      L D) :
    ¬ Disjoint A (pinnedCutInteractions R) := by
  classical
  obtain ⟨v, hv, reached⟩ := (Finset.mem_filter.mp hA).2
  let level (u : PinnedLink N a n) : ℕ := if u ∈ R then 0 else 1
  have vout : v ∉ R := fun h => Finset.disjoint_left.mp right hv h
  obtain ⟨i, hi, u, hu, z, hz, hlu, hlz⟩ :=
    reached_crosses_level pinnedInteractionSupport level 0
      (fun _ hw => by simp [level, left hw]) reached (by simp [level, vout])
  have hin : u ∈ R := by simpa [level] using hlu
  have hout : z ∉ R := fun h => by simp [level, h] at hlz
  exact fun hd => Finset.disjoint_left.mp hd hi
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hu, hin⟩, ⟨z, hz, hout⟩⟩)

theorem wilson_pinned_reached_contour (p : WilsonSlicePair a n)
    (S : Finset (Tile a n)) (R : Finset (PinnedLink N a n))
    (left : pinnedDisagreement N p ⊆ R)
    (right : Disjoint (pinnedTerminalStencil N S) R)
    {A : Finset (PinnedInteraction N a n)}
    (hA : A ∈ reachedSets pinnedInteractionSupport Finset.univ
      (pinnedDisagreement N p) (pinnedTerminalStencil N S)) :
    ¬ Disjoint A (pinnedCutInteractions R) :=
  wilson_pinned_reached_between_contour (pinnedDisagreement N p) (pinnedTerminalStencil N S) R left right hA

private theorem pinned_connection_cut_bound {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n)) (q : Fin N → WilsonSlicePair a n)
    (K : Finset (PinnedInteraction N a n))
    (cross : ∀ A ∈ reachedSets pinnedInteractionSupport Finset.univ
      (pinnedDisagreement N p) (pinnedTerminalStencil N S), ¬ Disjoint A K) :
    wilsonPinnedConnection β p S q ≤
      1 - ∏ i ∈ K, pinnedPairBase β p q i / pinnedPairFactor β p q i (fun _ => false) := by
  classical
  let I := (Finset.univ : Finset (PinnedInteraction N a n))
  let w := fun i (_ : Bool → Bool) => pinnedPairFactor β p q i (fun _ => false)
  let b := fun i => pinnedPairBase β p q i
  let W := fun A => expansionWeight w b I A id
  have wp (i) : 0 < w i id := pinnedPairFactor_pos hβ p q i _
  have b0 (i) : 0 ≤ b i :=
    Finset.le_inf' _ _ fun η _ => (pinnedPairFactor_pos hβ p q i η).le
  have bw (i) : b i ≤ w i id := Finset.inf'_le _ (Finset.mem_univ (fun _ => false))
  have miss : I.powerset.filter (fun A => Disjoint A K) = (I \ K).powerset := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨h, d⟩ i hi => Finset.mem_sdiff.mpr
      ⟨h hi, fun hk => Finset.disjoint_left.mp d hi hk⟩,
      fun h => ⟨fun _ hi => (Finset.mem_sdiff.mp (h hi)).1,
        Finset.disjoint_left.mpr fun _ hi => (Finset.mem_sdiff.mp (h hi)).2⟩⟩
  have wmiss (A) (hA : A ∈ (I \ K).powerset) :
      W A = (∏ i ∈ K, b i) * expansionWeight w b (I \ K) A id := by
    have h : K ⊆ I \ A := fun i hi => Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun ha => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hA ha)).2 hi⟩
    have eq : (I \ A) \ K = (I \ K) \ A := by
      ext i
      simp only [Finset.mem_sdiff]
      tauto
    unfold W expansionWeight
    rw [← Finset.prod_sdiff h, eq]
    ring
  have emptyMass : (∑ A ∈ I.powerset.filter (fun A => Disjoint A K), W A) =
      (∏ i ∈ K, b i) * ∏ i ∈ I \ K, w i id := by
    rw [miss, Finset.sum_congr rfl wmiss, ← Finset.mul_sum, ← product_expansion]
  have upper : (∑ A ∈ reachedSets pinnedInteractionSupport I
      (pinnedDisagreement N p) (pinnedTerminalStencil N S), W A) ≤
      (∏ i ∈ I, w i id) - (∏ i ∈ K, b i) * ∏ i ∈ I \ K, w i id := by
    calc
      _ ≤ ∑ A ∈ I.powerset.filter (fun A => ¬ Disjoint A K), W A := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro A hA
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, cross A hA⟩
        · exact fun A _ _ => expansionWeight_nonneg w b I A id b0 bw
      _ = _ := by
        have eq := Finset.sum_filter_add_sum_filter_not I.powerset (fun A => Disjoint A K) W
        rw [emptyMass, ← product_expansion] at eq
        linarith only [eq]
  have kp : K ⊆ I := Finset.subset_univ _
  have prodpos : 0 < ∏ i ∈ I, w i id := Finset.prod_pos fun i _ => wp i
  change _ / (∏ i ∈ I, w i id) ≤ _
  apply (div_le_iff₀ prodpos).2
  refine upper.trans_eq ?_
  rw [Finset.prod_div_distrib]
  change _ = (1 - (∏ i ∈ K, b i) / (∏ i ∈ K, w i id)) * ∏ i ∈ I, w i id
  rw [← Finset.prod_sdiff kp]
  have kpos : 0 < ∏ i ∈ K, w i id := Finset.prod_pos fun i _ => wp i
  field_simp [kpos.ne']

/-- The retained connection is at most one minus the exact common
weight of the interactions on any separating contour. -/
theorem wilson_pinned_contour_coverage {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n)) (q : Fin N → WilsonSlicePair a n)
    (R : Finset (PinnedLink N a n)) (left : pinnedDisagreement N p ⊆ R)
    (right : Disjoint (pinnedTerminalStencil N S) R) :
    wilsonPinnedConnection β p S q ≤
      1 - ∏ i ∈ pinnedCutInteractions R,
        pinnedPairBase β p q i / pinnedPairFactor β p q i (fun _ => false) :=
  pinned_connection_cut_bound hβ p S q _ fun _ hA =>
    wilson_pinned_reached_contour p S R left right hA

/-- A flat cut meets precisely the possible temporal plaquette
contacts. Spatial and vacuum interactions are summed out. -/
theorem wilson_pinned_plaquette_cut_coverage {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n)) (q : Fin N → WilsonSlicePair a n)
    (j : Fin N) :
    wilsonPinnedConnection β p S q ≤
      1 - ∏ e : Tile a n,
        pinnedPairBase β p q (.inr (j, .inl e)) /
          pinnedPairFactor β p q (.inr (j, .inl e)) (fun _ => false) := by
  classical
  let contact (e : Tile a n) : PinnedInteraction N a n := .inr (j, .inl e)
  have inj : Function.Injective contact := fun _ _ h => by simpa [contact] using h
  let K := Finset.univ.image contact
  have h := pinned_connection_cut_bound hβ p S q K (fun A hA d => by
    obtain ⟨e, he⟩ := wilson_pinned_reached_each_cut p S hA j
    exact Finset.disjoint_left.mp d he (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩))
  rwa [Finset.prod_image (fun _ _ _ _ h => inj h)] at h

/-- The local crossing action uses the four actual sides of a
temporal plaquette in the pinned temporal frame. -/
def pinnedPlaquetteCrossing (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (j : Fin N) (e : Tile a n) : ℝ :=
  let x := pinnedHistoryLink p q (j.castSucc, e)
  let y := pinnedHistoryLink p q (j.succ, e)
  SUtwo.price (x.1 * y.2⁻¹) + SUtwo.price (x.2 * y.1⁻¹) -
    (SUtwo.price (x.1 * y.1⁻¹) + SUtwo.price (x.2 * y.2⁻¹))

/-- A cut plaquette has precisely two weights under replica exchange.
Its inactive fraction is the exact minimum of these two weights
divided by the direct one. -/
theorem wilson_pinned_plaquette_common_fraction (β : ℝ)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) (j : Fin N) (e : Tile a n) :
    pinnedPairBase β p q (.inr (j, .inl e)) /
      pinnedPairFactor β p q (.inr (j, .inl e)) (fun _ => false) =
      Real.exp (-max 0 (β * pinnedPlaquetteCrossing p q j e)) := by
  classical
  let l : PinnedLink N a n := (j.castSucc, e)
  let r : PinnedLink N a n := (j.succ, e)
  let x := pinnedHistoryLink p q l
  let y := pinnedHistoryLink p q r
  let u := SUtwo.price (x.1 * y.1⁻¹) + SUtwo.price (x.2 * y.2⁻¹)
  let v := SUtwo.price (x.1 * y.2⁻¹) + SUtwo.price (x.2 * y.1⁻¹)
  let i : PinnedInteraction N a n := .inr (j, .inl e)
  let D := Real.exp (-β * u)
  let C := Real.exp (-β * v)
  have factor (η : PinnedLink N a n → Bool) :
      pinnedPairFactor β p q i η = if η l = η r then D else C := by
    have eq₁ (θ : PinnedLink N a n → Bool) :
        pinnedColoredLeaf p q θ j.castSucc e = if θ l then x.2 else x.1 := rfl
    have eq₂ (θ : PinnedLink N a n → Bool) :
        pinnedColoredLeaf p q θ j.succ e = if θ r then y.2 else y.1 := rfl
    unfold pinnedPairFactor i
    simp only [pinnedReplicaFactor, eq₁, eq₂, ← Real.exp_add]
    cases hl : η l <;> cases hr : η r <;>
      simp [D, C, u, v] <;> ring
  have direct : pinnedPairFactor β p q i (fun _ => false) = D := by simp [factor]
  have ne : l ≠ r := by
    intro h
    have eq := congrArg (fun z : PinnedLink N a n => z.1.val) h
    change j.val = j.val + 1 at eq
    omega
  let η : PinnedLink N a n → Bool := fun z => decide (z = r)
  have crossed : pinnedPairFactor β p q i η = C := by simp [factor, η, ne]
  have base : pinnedPairBase β p q i = min D C := by
    unfold pinnedPairBase
    apply le_antisymm
    · apply le_min
      · rw [← direct]; exact Finset.inf'_le _ (Finset.mem_univ _)
      · rw [← crossed]; exact Finset.inf'_le _ (Finset.mem_univ _)
    · apply Finset.le_inf'
      intro θ _
      by_cases h : θ l = θ r
      · rw [factor, if_pos h]; exact min_le_left _ _
      · rw [factor, if_neg h]; exact min_le_right _ _
  change pinnedPairBase β p q i / pinnedPairFactor β p q i (fun _ => false) = _
  rw [base, direct]
  change min D C / D = Real.exp (-max 0 (β * (v-u)))
  rcases le_total 0 (β * (v-u)) with h | h
  · rw [max_eq_right h, min_eq_right, show C / D = Real.exp (-β * (v - u)) by
        unfold C D
        rw [← Real.exp_sub]
        congr 1
        ring, neg_mul]
    exact Real.exp_le_exp.mpr (by unfold C D at *; linarith only [h])
  · rw [max_eq_left h, min_eq_left, neg_zero, Real.exp_zero, div_self (Real.exp_pos _).ne']
    exact Real.exp_le_exp.mpr (by linarith only [h])

/-- The normalized contour bound for a time cut is its exact
temporal plaquette action, accumulated over the cut. -/
theorem wilson_pinned_plaquette_action_coverage {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n)) (q : Fin N → WilsonSlicePair a n)
    (j : Fin N) :
    wilsonPinnedConnection β p S q ≤
      1 - Real.exp (-(∑ e : Tile a n, max 0 (β * pinnedPlaquetteCrossing p q j e))) := by
  have h := wilson_pinned_plaquette_cut_coverage hβ p S q j
  simpa only [wilson_pinned_plaquette_common_fraction, ← Real.exp_sum, Finset.sum_neg_distrib] using h

/-- A temporal plaquette with an agreeing side carries no crossing
action. The two sides can agree at different spatial links. -/
theorem pinned_plaquette_crossing_zero (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (j : Fin N) (e : Tile a n)
    (same : (pinnedHistoryLink p q (j.castSucc, e)).1 =
              (pinnedHistoryLink p q (j.castSucc, e)).2 ∨
            (pinnedHistoryLink p q (j.succ, e)).1 =
              (pinnedHistoryLink p q (j.succ, e)).2) :
    pinnedPlaquetteCrossing p q j e = 0 := by
  unfold pinnedPlaquetteCrossing
  dsimp only
  rcases same with h | h
  · rw [h, add_comm]
    exact sub_self _
  · rw [h, sub_self]

/-- The active contribution vanishes when the whole cut is covered
by agreeing sides of plaquettes, regardless of which replica side
agrees at each link. -/
theorem wilson_pinned_plaquette_cut_zero {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n)) (q : Fin N → WilsonSlicePair a n)
    (j : Fin N)
    (same : ∀ e : Tile a n,
      (pinnedHistoryLink p q (j.castSucc, e)).1 =
        (pinnedHistoryLink p q (j.castSucc, e)).2 ∨
      (pinnedHistoryLink p q (j.succ, e)).1 =
        (pinnedHistoryLink p q (j.succ, e)).2) :
    wilsonPinnedConnection β p S q = 0 := by
  have h := wilson_pinned_plaquette_action_coverage hβ p S q j
  have hz : ∀ e : Tile a n, pinnedPlaquetteCrossing p q j e = 0 :=
    fun e => pinned_plaquette_crossing_zero p q j e (same e)
  simp only [hz, mul_zero, max_self, Finset.sum_const_zero, neg_zero, Real.exp_zero, sub_self] at h
  exact le_antisymm h (wilsonPinnedConnection_bounds hβ p S q).1

/-- Expanding two disjoint sets of interactions separates their weights
even when the restrictions on their active sets are arbitrary. -/
private theorem expansion_split {I : Type*} [DecidableEq I]
    (u v : Finset I) (d : Disjoint u v) (a b : I → ℝ)
    (P Q : Finset I → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ A ∈ (u ∪ v).powerset.filter (fun A => P (A ∩ u) ∧ Q (A ∩ v)),
      (∏ i ∈ A, a i) * ∏ i ∈ (u ∪ v) \ A, b i) =
    (∑ B ∈ u.powerset.filter P, (∏ i ∈ B, a i) * ∏ i ∈ u \ B, b i) *
    (∑ C ∈ v.powerset.filter Q, (∏ i ∈ C, a i) * ∏ i ∈ v \ C, b i) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product' (u.powerset.filter P) (v.powerset.filter Q)
    (fun B C => ((∏ i ∈ B, a i) * ∏ i ∈ u \ B, b i) *
      ((∏ i ∈ C, a i) * ∏ i ∈ v \ C, b i))]
  symm
  apply Finset.sum_bij (fun x _ => x.1 ∪ x.2)
  · intro x hx
    obtain ⟨⟨hB, hP⟩, ⟨hC, hQ⟩⟩ := (Finset.mem_product.mp hx).imp
      Finset.mem_filter.mp Finset.mem_filter.mp
    have Bu := Finset.mem_powerset.mp hB
    have Cv := Finset.mem_powerset.mp hC
    have eu : (x.1 ∪ x.2) ∩ u = x.1 := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hi, hu⟩ => hi.elim id (fun hv => (Finset.disjoint_left.mp d hu (Cv hv)).elim),
        fun hi => ⟨Or.inl hi, Bu hi⟩⟩
    have ev : (x.1 ∪ x.2) ∩ v = x.2 := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hi, hv⟩ => hi.elim (fun hu => (Finset.disjoint_left.mp d (Bu hu) hv).elim) id,
        fun hi => ⟨Or.inr hi, Cv hi⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset_union Bu Cv),
      by rw [eu, ev]; exact ⟨hP, hQ⟩⟩
  · intro x hx y hy eq
    have subs (z : Finset I × Finset I)
        (hz : z ∈ (u.powerset.filter P) ×ˢ (v.powerset.filter Q)) :
        z.1 ⊆ u ∧ z.2 ⊆ v := by
      obtain ⟨hl, hr⟩ := Finset.mem_product.mp hz
      exact ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hl).1,
        Finset.mem_powerset.mp (Finset.mem_filter.mp hr).1⟩
    have split (z : Finset I × Finset I)
        (hz : z ∈ (u.powerset.filter P) ×ˢ (v.powerset.filter Q)) :
        (z.1 ∪ z.2) ∩ u = z.1 ∧ (z.1 ∪ z.2) ∩ v = z.2 := by
      obtain ⟨Bu, Cv⟩ := subs z hz
      constructor <;> ext i <;> simp only [Finset.mem_inter, Finset.mem_union]
      · exact ⟨fun ⟨hi, hu⟩ => hi.elim id (fun hv => (Finset.disjoint_left.mp d hu (Cv hv)).elim),
          fun hi => ⟨Or.inl hi, Bu hi⟩⟩
      · exact ⟨fun ⟨hi, hv⟩ => hi.elim (fun hu => (Finset.disjoint_left.mp d (Bu hu) hv).elim) id,
          fun hi => ⟨Or.inr hi, Cv hi⟩⟩
    exact Prod.ext ((split x hx).1.symm.trans ((congrArg (· ∩ u) eq).trans (split y hy).1))
      ((split x hx).2.symm.trans ((congrArg (· ∩ v) eq).trans (split y hy).2))
  · intro A hA
    obtain ⟨hs, hu, hv⟩ := Finset.mem_filter.mp hA
    refine ⟨(A ∩ u, A ∩ v), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hu⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hv⟩⟩, ?_⟩
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hs)]
  · intro x hx
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hx
    have Bu := Finset.mem_powerset.mp (Finset.mem_filter.mp hl).1
    have Cv := Finset.mem_powerset.mp (Finset.mem_filter.mp hr).1
    have eq : (u ∪ v) \ (x.1 ∪ x.2) = (u \ x.1) ∪ (v \ x.2) := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
      have hd : i ∈ u → i ∈ v → False := fun hu hv => Finset.disjoint_left.mp d hu hv
      have hb := fun h : i ∈ x.1 => Bu h
      have hc := fun h : i ∈ x.2 => Cv h
      tauto
    rw [eq, Finset.prod_union (d.mono Bu Cv),
      Finset.prod_union (d.mono Finset.sdiff_subset Finset.sdiff_subset)]
    ring


/-- For fixed histories the expansion factors over disjoint plaquette
cuts. The Gibbs history itself has no independence requirement. -/
private theorem disjoint_cut_expansion {I J : Type*} [DecidableEq I] [DecidableEq J]
    (b : I → ℝ) (K : J → Finset I) (s : Finset J) (U : Finset I)
    (sub : ∀ j ∈ s, K j ⊆ U)
    (apart : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Disjoint (K j) (K k)) :
    (∑ A ∈ U.powerset.filter (fun A => ∀ j ∈ s, (A ∩ K j).Nonempty),
        (∏ i ∈ A, (1-b i)) * ∏ i ∈ U \ A, b i) =
      ∏ j ∈ s, (1 - ∏ i ∈ K j, b i) := by
  classical
  have total (V : Finset I) :
      (∑ A ∈ V.powerset, (∏ i ∈ A, (1-b i)) * ∏ i ∈ V \ A, b i) = 1 := by
    rw [← Finset.prod_add]
    simp
  have nonempty_sum (V : Finset I) :
      (∑ A ∈ V.powerset.filter Finset.Nonempty,
        (∏ i ∈ A, (1-b i)) * ∏ i ∈ V \ A, b i) = 1 - ∏ i ∈ V, b i := by
    have eq := Finset.sum_filter_add_sum_filter_not V.powerset Finset.Nonempty
      (fun A => (∏ i ∈ A, (1-b i)) * ∏ i ∈ V \ A, b i)
    have onlyEmpty : (V.powerset.filter (fun A => ¬ A.Nonempty)) = {∅} := by
      ext A
      simp [Finset.not_nonempty_iff_eq_empty, and_iff_right_of_imp (show A = ∅ → A ⊆ V by rintro rfl; simp)]
    rw [onlyEmpty, Finset.sum_singleton, Finset.prod_empty, Finset.sdiff_empty, one_mul, total] at eq
    linarith
  induction s using Finset.induction_on generalizing U with
  | empty => simpa using total U
  | @insert j s hjs ih =>
    have hjU := sub j (Finset.mem_insert_self _ _)
    let V := U \ K j
    have whole : K j ∪ V = U := by
      rw [Finset.union_comm]
      exact Finset.sdiff_union_of_subset hjU
    have sep (k) (hk : k ∈ s) : Disjoint (K j) (K k) :=
      apart j (Finset.mem_insert_self _ _) k (Finset.mem_insert_of_mem hk) (ne_of_mem_of_not_mem hk hjs).symm
    have inner (k) (hk : k ∈ s) : K k ⊆ V := fun i hi =>
      Finset.mem_sdiff.mpr ⟨sub k (Finset.mem_insert_of_mem hk) hi,
        fun hj => Finset.disjoint_left.mp (sep k hk) hj hi⟩
    have d : Disjoint (K j) V := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      (Finset.mem_sdiff.mp h₂).2 h₁
    have Q := expansion_split (K j) V d (fun i => 1-b i) b
      Finset.Nonempty (fun A => ∀ k ∈ s, (A ∩ K k).Nonempty)
    have eq (A : Finset I) (k) (hk : k ∈ s) : (A ∩ V) ∩ K k = A ∩ K k := by
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (inner k hk)]
    have hPred (A : Finset I) :
        (∀ k ∈ s, ((A ∩ V) ∩ K k).Nonempty) ↔ ∀ k ∈ s, (A ∩ K k).Nonempty := by
      constructor <;> intro h k hk <;> simpa only [eq A k hk] using h k hk
    simp_rw [hPred] at Q
    rw [whole, nonempty_sum,
      ih V inner (fun i hi k hk h => apart i (Finset.mem_insert_of_mem hi) k
        (Finset.mem_insert_of_mem hk) h)] at Q
    rw [Finset.prod_insert hjs]
    convert Q using 2
    ext A
    simp only [Finset.mem_filter, Finset.forall_mem_insert]

open Classical in
/-- Fixed disjoint families of interactions can be charged together
whenever every connected contribution meets every family. -/
private theorem pinned_reached_weight_le_disjoint_cuts {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (L D : Finset (PinnedLink N a n)) (q : Fin N → WilsonSlicePair a n)
    (support : PinnedInteraction N a n → Finset (PinnedLink N a n))
    {J : Type*} (cuts : Finset J) (K : J → Finset (PinnedInteraction N a n))
    (apart : ∀ j ∈ cuts, ∀ k ∈ cuts, j ≠ k → Disjoint (K j) (K k))
    (cross : ∀ A ∈ reachedSets support Finset.univ
      L D,
      ∀ j ∈ cuts, (A ∩ K j).Nonempty) :
    (∑ A ∈ reachedSets support Finset.univ L D,
      expansionWeight (fun i (_ : Bool → Bool) => pinnedPairFactor β p q i (fun _ => false))
        (fun i => pinnedPairBase β p q i) Finset.univ A id) /
      (∏ i : PinnedInteraction N a n, pinnedPairFactor β p q i (fun _ => false)) ≤
      ∏ j ∈ cuts, (1 - ∏ i ∈ K j,
        pinnedPairBase β p q i / pinnedPairFactor β p q i (fun _ => false)) := by
  classical
  let I := (Finset.univ : Finset (PinnedInteraction N a n))
  let w := fun i => pinnedPairFactor β p q i (fun _ => false)
  let b := fun i => pinnedPairBase β p q i
  let z := fun i => b i / w i
  have wp (i) : 0 < w i := pinnedPairFactor_pos hβ p q i _
  have b0 (i) : 0 ≤ b i :=
    Finset.le_inf' _ _ fun η _ => (pinnedPairFactor_pos hβ p q i η).le
  have bw (i) : b i ≤ w i := Finset.inf'_le _ (Finset.mem_univ (fun _ => false))
  have normalize (A : Finset (PinnedInteraction N a n)) :
      expansionWeight (fun i (_ : Bool → Bool) => w i) b I A id / (∏ i ∈ I, w i) =
        (∏ i ∈ A, (1-z i)) * ∏ i ∈ I \ A, z i := by
    unfold expansionWeight
    rw [← Finset.prod_sdiff (Finset.subset_univ A), mul_comm (∏ i ∈ I \ A, w i),
      ← div_mul_div_comm, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    change (w i - b i)/w i = 1 - b i / w i
    rw [sub_div, div_self (wp i).ne']
  have sumBound :
      (∑ A ∈ reachedSets support Finset.univ L D,
      expansionWeight (fun i (_ : Bool → Bool) => pinnedPairFactor β p q i (fun _ => false))
        (fun i => pinnedPairBase β p q i) Finset.univ A id) /
      (∏ i : PinnedInteraction N a n, pinnedPairFactor β p q i (fun _ => false)) ≤
        ∑ A ∈ I.powerset.filter (fun A => ∀ j ∈ cuts, (A ∩ K j).Nonempty),
          (∏ i ∈ A, (1-z i)) * ∏ i ∈ I \ A, z i := by
    change (∑ A ∈ reachedSets support I
      L D,
      expansionWeight (fun i (_ : Bool → Bool) => w i) b I A id) / (∏ i ∈ I, w i) ≤ _
    rw [Finset.sum_div]
    simp_rw [normalize]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro A hA
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, cross A hA⟩
    · intro A _ _
      exact mul_nonneg (Finset.prod_nonneg fun i _ =>
        sub_nonneg.mpr ((div_le_one (wp i)).mpr (bw i)))
        (Finset.prod_nonneg fun i _ => div_nonneg (b0 i) (wp i).le)
  have factor := disjoint_cut_expansion z K cuts I (fun _ _ => Finset.subset_univ _) apart
  refine sumBound.trans_eq ?_
  exact factor

open Classical in
/-- Fixed disjoint families of interactions can be charged together
whenever every connected contribution meets every family. -/
theorem wilson_pinned_connection_between_disjoint_cuts {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (L D : Finset (PinnedLink N a n)) (q : Fin N → WilsonSlicePair a n)
    {J : Type*} (cuts : Finset J) (K : J → Finset (PinnedInteraction N a n))
    (apart : ∀ j ∈ cuts, ∀ k ∈ cuts, j ≠ k → Disjoint (K j) (K k))
    (cross : ∀ A ∈ reachedSets pinnedInteractionSupport Finset.univ
      L D,
      ∀ j ∈ cuts, (A ∩ K j).Nonempty) :
    wilsonPinnedConnectionBetween β L D p q ≤
      ∏ j ∈ cuts, (1 - ∏ i ∈ K j,
        pinnedPairBase β p q i / pinnedPairFactor β p q i (fun _ => false)) :=
  pinned_reached_weight_le_disjoint_cuts hβ p L D q pinnedInteractionSupport cuts K apart cross

open Classical in
private theorem pinned_connection_disjoint_cuts {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n)) (q : Fin N → WilsonSlicePair a n)
    {J : Type*} (cuts : Finset J) (K : J → Finset (PinnedInteraction N a n))
    (apart : ∀ j ∈ cuts, ∀ k ∈ cuts, j ≠ k → Disjoint (K j) (K k))
    (cross : ∀ A ∈ reachedSets pinnedInteractionSupport Finset.univ
      (pinnedDisagreement N p) (pinnedTerminalStencil N S),
      ∀ j ∈ cuts, (A ∩ K j).Nonempty) :
    wilsonPinnedConnection β p S q ≤
      ∏ j ∈ cuts, (1 - ∏ i ∈ K j,
        pinnedPairBase β p q i / pinnedPairFactor β p q i (fun _ => false)) :=
  wilson_pinned_connection_between_disjoint_cuts hβ p (pinnedDisagreement N p)
    (pinnedTerminalStencil N S) q cuts K apart cross

/-- A connected discrepancy pays for every separating contour when
their sets of straddling interactions are disjoint. -/
theorem wilson_pinned_connection_between_disjoint_contours {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (L D : Finset (PinnedLink N a n)) (q : Fin N → WilsonSlicePair a n)
    {J : Type*} (cuts : Finset J) (R : J → Finset (PinnedLink N a n))
    (left : ∀ j ∈ cuts, L ⊆ R j)
    (right : ∀ j ∈ cuts, Disjoint D (R j))
    (apart : ∀ j ∈ cuts, ∀ k ∈ cuts, j ≠ k →
      Disjoint (pinnedCutInteractions (R j)) (pinnedCutInteractions (R k))) :
    wilsonPinnedConnectionBetween β L D p q ≤
      ∏ j ∈ cuts, (1 - ∏ i ∈ pinnedCutInteractions (R j),
        pinnedPairBase β p q i / pinnedPairFactor β p q i (fun _ => false)) := by
  classical
  apply wilson_pinned_connection_between_disjoint_cuts hβ p L D q cuts _ apart
  intro A hA j hj
  have cross := wilson_pinned_reached_between_contour L D (R j) (left j hj) (right j hj) hA
  by_contra h
  exact cross (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h))


theorem wilson_pinned_disjoint_contours {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n)) (q : Fin N → WilsonSlicePair a n)
    {J : Type*} (cuts : Finset J) (R : J → Finset (PinnedLink N a n))
    (left : ∀ j ∈ cuts, pinnedDisagreement N p ⊆ R j)
    (right : ∀ j ∈ cuts, Disjoint (pinnedTerminalStencil N S) (R j))
    (apart : ∀ j ∈ cuts, ∀ k ∈ cuts, j ≠ k →
      Disjoint (pinnedCutInteractions (R j)) (pinnedCutInteractions (R k))) :
    wilsonPinnedConnection β p S q ≤
      ∏ j ∈ cuts, (1 - ∏ i ∈ pinnedCutInteractions (R j),
        pinnedPairBase β p q i / pinnedPairFactor β p q i (fun _ => false)) :=
  wilson_pinned_connection_between_disjoint_contours hβ p (pinnedDisagreement N p)
    (pinnedTerminalStencil N S) q cuts R left right apart

/-- Common local weight of a separating contour. Only its
straddling interactions enter the product. -/
def pinnedContourCommonWeight (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n)) : ℝ :=
  ∏ i ∈ pinnedCutInteractions R,
    pinnedPairBase β p q i / pinnedPairFactor β p q i (fun _ => false)

theorem pinned_contour_common_weight_bounds {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n)) :
    0 < pinnedContourCommonWeight β p q R ∧ pinnedContourCommonWeight β p q R ≤ 1 := by
  let K := pinnedCutInteractions R
  have b0 (i : PinnedInteraction N a n) : 0 < pinnedPairBase β p q i := by
    unfold pinnedPairBase
    apply (Finset.lt_inf'_iff _).2
    exact fun η _ => pinnedPairFactor_pos hβ p q i η
  have below (i : PinnedInteraction N a n) : pinnedPairBase β p q i ≤
      pinnedPairFactor β p q i (fun _ => false) := Finset.inf'_le _ (Finset.mem_univ _)
  unfold pinnedContourCommonWeight
  refine ⟨Finset.prod_pos (fun i _ => div_pos (b0 i) (pinnedPairFactor_pos hβ p q i _)),?_⟩
  exact Finset.prod_le_one (fun i _ => (div_pos (b0 i) (pinnedPairFactor_pos hβ p q i _)).le)
    (fun i _ => (div_le_one (pinnedPairFactor_pos hβ p q i _)).2 (below i))

/-- Average signed-log price of the inactive contour factors.
Each cost is nonnegative and defined from the actual Wilson history. -/
def pinnedMeanContourExpense (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) {J : Type*} (cuts : Finset J)
    (R : J → Finset (PinnedLink N a n)) : ℝ :=
  (∑ j ∈ cuts, -Real.log (pinnedContourCommonWeight β p q (R j)))/(cuts.card : ℝ)

theorem pinned_mean_contour_expense_nonneg {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) {J : Type*} (cuts : Finset J)
    (R : J → Finset (PinnedLink N a n)) :
    0 ≤ pinnedMeanContourExpense β p q cuts R := by
  unfold pinnedMeanContourExpense
  exact div_nonneg (Finset.sum_nonneg fun j _ =>
    neg_nonneg.mpr (Real.log_nonpos (pinned_contour_common_weight_bounds hβ p q (R j)).1.le
      (pinned_contour_common_weight_bounds hβ p q (R j)).2)) (Nat.cast_nonneg _)

theorem pinned_mean_contour_expense_continuous {β : ℝ} (hβ : 0 ≤ β)
    {J : Type*} (cuts : Finset J) (R : J → Finset (PinnedLink N a n)) :
    Continuous (fun w : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) =>
      pinnedMeanContourExpense β w.1 w.2 cuts R) := by
  have b (i : PinnedInteraction N a n) :
      Continuous (fun w : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) =>
        pinnedPairBase β w.1 w.2 i) :=
    Continuous.finset_inf'_apply pinnedColorWitness
      (fun η _ => pinnedPairFactor_joint_continuous hβ i η)
  unfold pinnedMeanContourExpense
  apply Continuous.div_const
  apply continuous_finsetSum
  intro j _
  apply Continuous.neg
  apply Continuous.log
  · unfold pinnedContourCommonWeight
    exact continuous_finsetProd _ fun i _ => (b i).div (pinnedPairFactor_joint_continuous hβ i _)
      (fun w => (pinnedPairFactor_pos hβ w.1 w.2 i _).ne')
  · exact fun w => (pinned_contour_common_weight_bounds hβ w.1 w.2 (R j)).1.ne'

/-- Many disjoint separating contours pay a product of losses. The
measured average of their native costs suffices to bound that product. -/
theorem wilson_pinned_connection_le_contour_expense {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n)) (q : Fin N → WilsonSlicePair a n)
    {J : Type*} (cuts : Finset J) (hc : cuts.Nonempty) (R : J → Finset (PinnedLink N a n))
    (left : ∀ j ∈ cuts, pinnedDisagreement N p ⊆ R j)
    (right : ∀ j ∈ cuts, Disjoint (pinnedTerminalStencil N S) (R j))
    (apart : ∀ j ∈ cuts, ∀ k ∈ cuts, j ≠ k →
      Disjoint (pinnedCutInteractions (R j)) (pinnedCutInteractions (R k))) :
    wilsonPinnedConnection β p S q ≤
      Real.exp (-((cuts.card : ℝ)*Real.exp (-pinnedMeanContourExpense β p q cuts R))) := by
  let c := fun j => pinnedContourCommonWeight β p q (R j)
  let a := fun j => -Real.log (c j)
  let M := pinnedMeanContourExpense β p q cuts R
  let L := (cuts.card : ℝ)
  have L0 : 0 < L := by unfold L; exact_mod_cast hc.card_pos
  have cp (j) : 0 < c j ∧ c j ≤ 1 := pinned_contour_common_weight_bounds hβ p q (R j)
  have eq (j) : Real.exp (-a j) = c j := by unfold a; rw [neg_neg,Real.exp_log (cp j).1]
  have Jensen : L*Real.exp (-M) ≤ ∑ j ∈ cuts, c j := by
    have pt (j) : Real.exp (-M)*(1+M-a j) ≤ c j := by
      have t := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (M-a j)) (Real.exp_pos (-M)).le
      rw [← Real.exp_add,show -M+(M-a j) = -a j by ring,eq] at t
      simpa only [add_comm (M-a j),show 1+(M-a j) = 1+M-a j by ring] using t
    have sum := Finset.sum_le_sum fun j (_ : j ∈ cuts) => pt j
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at sum
    have e : M*L = ∑ j ∈ cuts, a j := by
      change ((∑ j ∈ cuts, a j)/L)*L = _
      exact div_mul_cancel₀ _ L0.ne'
    change Real.exp (-M)*(L*(1+M) - ∑ j ∈ cuts, a j) ≤ _ at sum
    rw [← e,show L*(1+M)-M*L = L by ring,mul_comm] at sum
    exact sum
  have h₁ := wilson_pinned_disjoint_contours hβ p S q cuts R left right apart
  change _ ≤ ∏ j ∈ cuts, (1-c j) at h₁
  refine h₁.trans ?_
  calc
    _ ≤ ∏ j ∈ cuts, Real.exp (-c j) := Finset.prod_le_prod
      (fun j _ => sub_nonneg.mpr (cp j).2) (fun j _ => by linarith only [Real.add_one_le_exp (-c j)])
    _ = Real.exp (-(∑ j ∈ cuts, c j)) := by rw [← Real.exp_sum,Finset.sum_neg_distrib]
    _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg Jensen)

/-- The temporal plaquettes at different flat cuts use disjoint
factors in the expansion conditional on the actual histories. -/
theorem wilson_pinned_all_plaquette_cuts {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n)) (q : Fin N → WilsonSlicePair a n)
    (cuts : Finset (Fin N)) :
    wilsonPinnedConnection β p S q ≤
      ∏ j ∈ cuts, (1 - Real.exp (-(∑ e : Tile a n, max 0 (β * pinnedPlaquetteCrossing p q j e)))) := by
  classical
  let K := fun j : Fin N => (Finset.univ : Finset (Tile a n)).image
    (fun e => (Sum.inr (j, Sum.inl e) : PinnedInteraction N a n))
  have apart (j k : Fin N) (ne : j ≠ k) : Disjoint (K j) (K k) := by
    apply Finset.disjoint_left.mpr
    intro i hi hk
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨f, _, eq⟩ := Finset.mem_image.mp hk
    exact ne ((Prod.mk.inj (Sum.inr.inj eq)).1.symm)
  have bound := pinned_connection_disjoint_cuts hβ p S q cuts K
    (fun j _ k _ ne => apart j k ne) (fun A hA j _ => by
      obtain ⟨e, he⟩ := wilson_pinned_reached_each_cut p S hA j
      exact ⟨_, Finset.mem_inter.mpr ⟨he, Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩⟩⟩)
  refine bound.trans_eq ?_
  apply Finset.prod_congr rfl
  intro j _
  unfold K
  rw [Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj (Prod.mk.inj (Sum.inr.inj h)).2)]
  simp only [wilson_pinned_plaquette_common_fraction, ← Real.exp_sum, Finset.sum_neg_distrib]

/-- Sum the common weight of the temporal cuts on this realization. -/
def wilsonPinnedCutScore (β : ℝ) (p : WilsonSlicePair a n)
    (cuts : Finset (Fin N)) (q : Fin N → WilsonSlicePair a n) : ℝ :=
  ∑ j ∈ cuts, ∏ e : Tile a n,
    pinnedPairBase β p q (.inr (j, .inl e)) /
      pinnedPairFactor β p q (.inr (j, .inl e)) (fun _ => false)

theorem wilson_pinned_cut_score_eq (β : ℝ) (p : WilsonSlicePair a n)
    (cuts : Finset (Fin N)) (q : Fin N → WilsonSlicePair a n) :
    wilsonPinnedCutScore β p cuts q =
      ∑ j ∈ cuts, Real.exp (-(∑ e : Tile a n, max 0 (β * pinnedPlaquetteCrossing p q j e))) := by
  simp only [wilsonPinnedCutScore, wilson_pinned_plaquette_common_fraction,
    ← Real.exp_sum, Finset.sum_neg_distrib]

theorem wilson_pinned_connection_exp_score {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n)) (cuts : Finset (Fin N))
    (q : Fin N → WilsonSlicePair a n) :
    wilsonPinnedConnection β p S q ≤ Real.exp (-wilsonPinnedCutScore β p cuts q) := by
  rw [wilson_pinned_cut_score_eq, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine (wilson_pinned_all_plaquette_cuts hβ p S q cuts).trans ?_
  apply Finset.prod_le_prod
  · intro j _
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (Finset.sum_nonneg fun _ _ => le_max_left _ _)))
  · intro j _
    linarith only [Real.add_one_le_exp
      (-Real.exp (-(∑ e : Tile a n, max 0 (β * pinnedPlaquetteCrossing p q j e))))]

theorem pinned_connection_continuous {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n)) : Continuous (wilsonPinnedConnection (N := N) β p S) := by
  classical
  let w := fun i (q : Fin N → WilsonSlicePair a n) =>
    pinnedPairFactor β p q i (fun _ => false)
  let b := fun i (q : Fin N → WilsonSlicePair a n) => pinnedPairBase β p q i
  let num := fun q => ∑ A ∈ reachedSets pinnedInteractionSupport Finset.univ
      (pinnedDisagreement N p) (pinnedTerminalStencil N S),
      (∏ i ∈ A, (w i q - b i q)) * ∏ i ∈ Finset.univ \ A, b i q
  let den := fun q => ∏ i, w i q
  change Continuous (num / den)
  apply Continuous.div
  · exact continuous_finsetSum _ fun A _ =>
      (continuous_finsetProd _ fun i _ =>
        (pinnedPairFactor_continuous hβ p i _).sub (pinnedPairBase_continuous hβ p i)).mul
        (continuous_finsetProd _ fun i _ => pinnedPairBase_continuous hβ p i)
  · exact continuous_finsetProd _ fun i _ => pinnedPairFactor_continuous hβ p i _
  · intro q
    exact (Finset.prod_pos fun i _ => pinnedPairFactor_pos hβ p q i _).ne'

private theorem pinned_readout_abs_bm {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (f : Leaf SUtwo a n → ℝ) (fc : Continuous f) :
    let g := fun q : Fin N → WilsonSlicePair a n =>
      f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2
    let d := wilsonHistoryDensity (wilsonDirectPairRow β) p
    BM (fun q => d q * |g q|) := by
  intro g d
  have fBM : BM f := by
    obtain ⟨C,hC⟩ := (isCompact_univ.image fc.abs).bddAbove
    exact ⟨fc.measurable, C, fun x => hC ⟨x, Set.mem_univ _, rfl⟩⟩
  have gBM : BM (fun x : WilsonSlicePair a n => f x.1-f x.2) :=
    (Replica.bm_comp fBM measurable_fst).sub (Replica.bm_comp fBM measurable_snd)
  have baseBM : BM (fun q => d q * g q) :=
    history_density_bm _ _ (direct_pair_row_bm hβ) _ gBM
  obtain ⟨C,hC⟩ := baseBM.2
  have eq (q) : d q * |g q| = |d q * g q| := by rw [abs_mul, abs_of_nonneg (direct_path_nonneg hβ p q)]
  simp_rw [eq]
  exact ⟨baseBM.1.abs, C, by simpa only [abs_abs] using hC⟩

private theorem pinned_cut_score_continuous {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (cuts : Finset (Fin N)) :
    Continuous (wilsonPinnedCutScore β p cuts) := by
  unfold wilsonPinnedCutScore
  exact continuous_finsetSum _ fun j _ => continuous_finsetProd _ fun e _ =>
    (pinnedPairBase_continuous hβ p _).div (pinnedPairFactor_continuous hβ p _ _)
      (fun q => (pinnedPairFactor_pos hβ p q _ _).ne')

private theorem pinned_read_decay_of_score {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n))
    (score : (Fin N → WilsonSlicePair a n) → ℝ) (sc : Continuous score)
    (score0 : ∀ q, 0 ≤ score q)
    (cap : ∀ q, wilsonPinnedConnection β p S q ≤ Real.exp (-score q))
    (f : Leaf SUtwo a n → ℝ) (fc : Continuous f)
    (hf : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let g := fun q => f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2
    let d := wilsonHistoryDensity (wilsonDirectPairRow β) p
    |∫ q, d q * g q ∂μ| ≤
      ∫ q, d q * |g q| * Real.exp (-score q) ∂μ := by
  intro μ g d
  have absBM : BM (fun q => d q * |g q|) :=
    pinned_readout_abs_bm (N := N) hβ p f fc
  have b : BM (wilsonPinnedConnection (N := N) β p S) := by
    refine ⟨(pinned_connection_continuous (N := N) hβ p S).measurable, 1, fun q => ?_⟩
    rw [abs_of_nonneg (wilsonPinnedConnection_bounds hβ p S q).1]
    exact (wilsonPinnedConnection_bounds hβ p S q).2
  have expBM : BM (fun q => Real.exp (-score q)) := by
    refine ⟨(Real.continuous_exp.comp sc.neg).measurable, 1, fun q => ?_⟩
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact score0 q
  rw [wilson_pinned_connection_identity hβ p S f fc hf]
  refine (abs_integral_le_integral_abs).trans ?_
  have eq (q) : |d q * wilsonPinnedConnection β p S q * g q| =
      (d q * |g q|) * wilsonPinnedConnection β p S q := by
    rw [abs_mul, abs_mul, abs_of_nonneg (direct_path_nonneg hβ p q),
      abs_of_nonneg (wilsonPinnedConnection_bounds hβ p S q).1]
    ring
  change (∫ q, |d q * wilsonPinnedConnection β p S q * g q| ∂μ) ≤ _
  simp_rw [eq]
  exact integral_mono (absBM.mul b).int (absBM.mul expBM).int fun q =>
    mul_le_mul_of_nonneg_left (cap q)
      (mul_nonneg (direct_path_nonneg hβ p q) (abs_nonneg _))

private theorem pinned_read_decay_of_score_tail {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n))
    (score : (Fin N → WilsonSlicePair a n) → ℝ) (sc : Continuous score)
    (score0 : ∀ q, 0 ≤ score q)
    (cap : ∀ q, wilsonPinnedConnection β p S q ≤ Real.exp (-score q))
    (f : Leaf SUtwo a n → ℝ) (fc : Continuous f)
    (hf : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) (s : ℝ) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let g := fun q => f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2
    let d := wilsonHistoryDensity (wilsonDirectPairRow β) p
    let W := fun q => d q * |g q|
    let low := {q | score q < s}
    |∫ q, d q * g q ∂μ| ≤ Real.exp (-s) * (∫ q, W q ∂μ) + ∫ q in low, W q ∂μ := by
  intro μ g d W low
  have wb : BM W := pinned_readout_abs_bm (N := N) hβ p f fc
  have lowm : MeasurableSet low := measurableSet_lt sc.measurable measurable_const
  have expBM : BM (fun q => Real.exp (-score q)) := by
    refine ⟨(Real.continuous_exp.comp sc.neg).measurable, 1, fun q => ?_⟩
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact score0 q
  refine (pinned_read_decay_of_score hβ p S score sc score0 cap f fc hf).trans ?_
  rw [← integral_const_mul, ← integral_indicator lowm,
    ← integral_add (wb.int.const_mul _) (wb.int.indicator lowm)]
  apply integral_mono (wb.mul expBM).int ((wb.int.const_mul _).add (wb.int.indicator lowm))
  intro q
  have w0 : 0 ≤ W q := mul_nonneg (direct_path_nonneg hβ p q) (abs_nonneg _)
  change W q * Real.exp (-score q) ≤
    Real.exp (-s) * W q + low.indicator W q
  by_cases h : q ∈ low
  · rw [Set.indicator_of_mem h]
    have e : Real.exp (-score q) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact score0 q
    exact (mul_le_of_le_one_right w0 e).trans (le_add_of_nonneg_left (by positivity))
  · rw [Set.indicator_of_notMem h, add_zero, mul_comm (Real.exp (-s))]
    change ¬ score q < s at h
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (le_of_not_gt h))) w0


/-- The exact total contribution of a collection of disjoint contours
is the sum of their common fractions. -/
def wilsonPinnedContourScore {J : Type*} (β : ℝ) (p : WilsonSlicePair a n)
    (cuts : Finset J) (R : J → Finset (PinnedLink N a n))
    (q : Fin N → WilsonSlicePair a n) : ℝ :=
  ∑ j ∈ cuts, ∏ i ∈ pinnedCutInteractions (R j),
    pinnedPairBase β p q i / pinnedPairFactor β p q i (fun _ => false)

private theorem pinned_contour_score_continuous {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) {J : Type*} (cuts : Finset J)
    (R : J → Finset (PinnedLink N a n)) :
    Continuous (wilsonPinnedContourScore β p cuts R) :=
  continuous_finsetSum _ fun _j _ => continuous_finsetProd _ fun i _ =>
    (pinnedPairBase_continuous hβ p i).div (pinnedPairFactor_continuous hβ p i _)
      (fun q => (pinnedPairFactor_pos hβ p q i _).ne')

/-- A lower-tail estimate at physical scale for any choice of
disjoint separating contours controls the original Wilson readout. -/
theorem wilson_pinned_read_decay_from_contour_tail {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n))
    {J : Type*} (cuts : Finset J) (R : J → Finset (PinnedLink N a n))
    (left : ∀ j ∈ cuts, pinnedDisagreement N p ⊆ R j)
    (right : ∀ j ∈ cuts, Disjoint (pinnedTerminalStencil N S) (R j))
    (apart : ∀ j ∈ cuts, ∀ k ∈ cuts, j ≠ k →
      Disjoint (pinnedCutInteractions (R j)) (pinnedCutInteractions (R k)))
    (f : Leaf SUtwo a n → ℝ) (fc : Continuous f)
    (hf : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) (s : ℝ) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let g := fun q => f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2
    let d := wilsonHistoryDensity (wilsonDirectPairRow β) p
    let W := fun q => d q * |g q|
    let low := {q | wilsonPinnedContourScore β p cuts R q < s}
    |∫ q, d q * g q ∂μ| ≤ Real.exp (-s) * (∫ q, W q ∂μ) + ∫ q in low, W q ∂μ := by
  let b := fun (q : Fin N → WilsonSlicePair a n) (i : PinnedInteraction N a n) =>
    pinnedPairBase β p q i / pinnedPairFactor β p q i (fun _ => false)
  let c := fun q j => ∏ i ∈ pinnedCutInteractions (R j), b q i
  have bounds (q) (j : J) : 0 ≤ c q j ∧ c q j ≤ 1 := by
    have one (i) : 0 ≤ b q i ∧ b q i ≤ 1 := by
      have w := pinnedPairFactor_pos hβ p q i (fun _ => false)
      exact ⟨div_nonneg (Finset.le_inf' _ _ fun η _ => (pinnedPairFactor_pos hβ p q i η).le)
        w.le, (div_le_one w).mpr (Finset.inf'_le _ (Finset.mem_univ _))⟩
    exact ⟨Finset.prod_nonneg fun i _ => (one i).1,
      Finset.prod_le_one (fun i _ => (one i).1) (fun i _ => (one i).2)⟩
  refine pinned_read_decay_of_score_tail hβ p S (wilsonPinnedContourScore β p cuts R)
    (pinned_contour_score_continuous hβ p cuts R)
    (fun q => Finset.sum_nonneg fun j _ => (bounds q j).1) ?_ f fc hf s
  intro q
  have h := wilson_pinned_disjoint_contours hβ p S q cuts R left right apart
  change wilsonPinnedConnection β p S q ≤ Real.exp (-(∑ j ∈ cuts, c q j))
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine h.trans (Finset.prod_le_prod (fun j _ => sub_nonneg.mpr (bounds q j).2) (fun j _ => ?_))
  linarith only [Real.add_one_le_exp (-c q j)]

/-- The physical-clock input for flat cuts can be checked as a
lower-tail estimate under the readout-weighted native history law. -/
theorem wilson_pinned_read_decay_from_score_tail {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n)) (cuts : Finset (Fin N))
    (f : Leaf SUtwo a n → ℝ) (fc : Continuous f)
    (hf : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) (s : ℝ) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let g := fun q => f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2
    let d := wilsonHistoryDensity (wilsonDirectPairRow β) p
    let W := fun q => d q * |g q|
    let low := {q | wilsonPinnedCutScore β p cuts q < s}
    |∫ q, d q * g q ∂μ| ≤ Real.exp (-s) * (∫ q, W q ∂μ) + ∫ q in low, W q ∂μ :=
  pinned_read_decay_of_score_tail hβ p S (wilsonPinnedCutScore β p cuts)
    (pinned_cut_score_continuous hβ p cuts) (fun q => by
      rw [wilson_pinned_cut_score_eq]
      exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    (wilson_pinned_connection_exp_score hβ p S cuts) f fc hf s

set_option maxHeartbeats 350000 in
/-- The signed readout of the two direct histories is exactly the
difference of the two vacuum-normalized physical predictions. -/
theorem wilson_pinned_read_is_physical_transfer {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) {f : Leaf SUtwo a n → ℝ} (hf : BM f)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X) :
    let ν := trans n SUtwo a
    let μ := Measure.pi (fun _ : Fin N => ν.prod ν)
    let P := ratio ν (heatR a β) (top ν (heatR a β))
    (∫ q, wilsonHistoryDensity (wilsonDirectPairRow β) p q *
      (f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2) ∂μ) =
        (P^[N]) f p.1 - (P^[N]) f p.2 := by
  intro ν μ P
  let g (x : WilsonSlicePair a n) := f x.1 - f x.2
  let T (k : Leaf SUtwo a n → ℝ) x := ∫ y, temporalRow β x y * k y ∂ν
  let Q (k : WilsonSlicePair a n → ℝ) x := ∫ y, wilsonDirectPairRow β x y * k y ∂ν.prod ν
  have gBM : BM g := (Replica.bm_comp hf measurable_fst).sub (Replica.bm_comp hf measurable_snd)
  have Tbm (k : Leaf SUtwo a n → ℝ) (hk : BM k) : BM (T k) := by
    have G := temporal_kernel_ground (a := a) (n := n) hβ
    have eq : T k = ratio ν (fun X Y => Slice.weight a β X Y 1) (top ν (heatR a β)) k := by
      funext x
      unfold T
      simp_rw [temporal_row_ground_density]
      exact integral_rowDensity_mul _ _ _
    rw [eq]
    exact (temporal_kernel_bounds hβ).ratio_bm G.weight hk
  have step (k : Leaf SUtwo a n → ℝ) (hk : BM k) (x : WilsonSlicePair a n) :
      Q (fun y => k y.1-k y.2) x = T k x.1 - T k x.2 := by
    let r₁ := temporalRow β x.1
    let r₂ := temporalRow β x.2
    have row (z : Leaf SUtwo a n) : BM (temporalRow β z) := by
      let k₀ (V W : Leaf SUtwo a n) := Slice.weight a β V W 1
      let h := top ν (heatR a β)
      have er : temporalRow β z = rowDensity ν k₀ h z := funext (temporal_row_ground_density β z)
      rw [er]
      exact (temporal_kernel_bounds (a := a) (n := n) hβ).rowDensity_bm (μ := ν)
        (temporal_kernel_ground (a := a) (n := n) hβ).bm z
    have rb₁ : BM r₁ := row x.1
    have rb₂ : BM r₂ := row x.2
    have u (y : WilsonSlicePair a n) :
        wilsonDirectPairRow β x y * (k y.1-k y.2) =
          (r₁ y.1 * k y.1) * r₂ y.2 - r₁ y.1 * (r₂ y.2 * k y.2) := by
      unfold wilsonDirectPairRow r₁ r₂
      ring
    let D₁ := fun y : WilsonSlicePair a n => (r₁ y.1 * k y.1) * r₂ y.2
    let D₂ := fun y : WilsonSlicePair a n => r₁ y.1 * (r₂ y.2 * k y.2)
    have fstM : Measurable (Prod.fst : WilsonSlicePair a n → Leaf SUtwo a n) := measurable_fst
    have sndM : Measurable (Prod.snd : WilsonSlicePair a n → Leaf SUtwo a n) := measurable_snd
    have d₁ : BM D₁ := (Replica.bm_comp (rb₁.mul hk) fstM).mul (Replica.bm_comp rb₂ sndM)
    have d₂ : BM D₂ := (Replica.bm_comp rb₁ fstM).mul (Replica.bm_comp (rb₂.mul hk) sndM)
    unfold Q
    simp_rw [u]
    rw [integral_sub (f := D₁) (g := D₂) d₁.int d₂.int]
    change (∫ y : WilsonSlicePair a n, (r₁ y.1 * k y.1) * r₂ y.2 ∂ν.prod ν) -
      (∫ y : WilsonSlicePair a n, r₁ y.1 * (r₂ y.2 * k y.2) ∂ν.prod ν) = _
    rw [integral_prod_mul (fun y => r₁ y * k y) r₂, integral_prod_mul r₁ (fun y => r₂ y * k y)]
    have n₁ : (∫ y, r₁ y ∂ν) = 1 := temporal_row_normalized hβ x.1
    have n₂ : (∫ y, r₂ y ∂ν) = 1 := temporal_row_normalized hβ x.2
    rw [n₁, n₂, mul_one, one_mul]
  have iterate (j : ℕ) :
      BM ((T^[j]) f) ∧ ∀ x, (Q^[j]) g x = (T^[j]) f x.1 - (T^[j]) f x.2 := by
    induction j with
    | zero => exact ⟨hf, fun _ => rfl⟩
    | succ j ih =>
      simp only [Function.iterate_succ_apply']
      refine ⟨Tbm _ ih.1, fun x => ?_⟩
      rw [funext ih.2]
      exact step _ ih.1 x
  have e : (T^[N]) f = (P^[N]) f :=
    physical_iter_in_temporal_frame hβ hf inv N
  calc
    _ = (Q^[N]) g p :=
      wilson_history_integral (ν.prod ν) _ (direct_pair_row_bm hβ) g gBM N p
    _ = _ := by rw [(iterate N).2, e]


/-- A score above the physical-clock threshold except for a small
readout-weighted tail yields the directly observable transfer estimate. -/
theorem wilson_pinned_physical_decay_from_contour_tail {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n))
    {J : Type*} (cuts : Finset J) (R : J → Finset (PinnedLink N a n))
    (left : ∀ j ∈ cuts, pinnedDisagreement N p ⊆ R j)
    (right : ∀ j ∈ cuts, Disjoint (pinnedTerminalStencil N S) (R j))
    (apart : ∀ j ∈ cuts, ∀ k ∈ cuts, j ≠ k →
      Disjoint (pinnedCutInteractions (R j)) (pinnedCutInteractions (R k)))
    (f : Leaf SUtwo a n → ℝ) (fc : Continuous f) (fb : BM f)
    (hf : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (s : ℝ) :
    let ν := trans n SUtwo a
    let μ := Measure.pi (fun _ : Fin N => ν.prod ν)
    let P := ratio ν (heatR a β) (top ν (heatR a β))
    let W := fun q => wilsonHistoryDensity (wilsonDirectPairRow β) p q *
      |f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2|
    let low := {q | wilsonPinnedContourScore β p cuts R q < s}
    |(P^[N]) f p.1 - (P^[N]) f p.2| ≤ Real.exp (-s) * (∫ q, W q ∂μ) + ∫ q in low, W q ∂μ := by
  intro ν μ P W low
  have bound := wilson_pinned_read_decay_from_contour_tail
    hβ p S cuts R left right apart f fc hf s
  have eq := wilson_pinned_read_is_physical_transfer (N := N) hβ p fb inv
  exact (congrArg abs eq).symm.le.trans bound

/-- The exchange action of a temporal plaquette is the mixed
quaternion pairing of the two replica disagreements. -/
theorem pinned_plaquette_crossing_inner (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (j : Fin N) (e : Tile a n) :
    let x := pinnedHistoryLink p q (j.castSucc, e)
    let y := pinnedHistoryLink p q (j.succ, e)
    pinnedPlaquetteCrossing p q j e =
      inner ℝ ((Orient.lift x.1 : ℍ[ℝ]) - Orient.lift x.2)
        ((Orient.lift y.1 : ℍ[ℝ]) - Orient.lift y.2) := by
  intro x y
  have price (u v : SUtwo.El) :
      SUtwo.price (u * v⁻¹) = 1 - inner ℝ (Orient.lift u : ℍ[ℝ]) (Orient.lift v) := by
    have h := Bridge.price_Φ (Orient.lift (u * v⁻¹))
    rw [Orient.Φ_lift, Orient.lift_mul, Orient.lift_inv] at h
    rw [h, Quaternion.inner_def]
  change SUtwo.price (x.1 * y.2⁻¹) + SUtwo.price (x.2 * y.1⁻¹) -
    (SUtwo.price (x.1 * y.1⁻¹) + SUtwo.price (x.2 * y.2⁻¹)) = _
  simp only [price, inner_sub_left, inner_sub_right]
  ring

/-- The sum of positive actions inside a collar is bounded by the
product of the thermal squared discrepancies of its two sides. -/
theorem pinned_collar_action_le_thermal {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (j : Fin N) (C : Finset (Tile a n)) :
    let X := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc
    let Y := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.succ
    (∑ e ∈ C, max 0 (β * pinnedPlaquetteCrossing p q j e)) ≤
      Real.sqrt (thermalCollarDistance β C X.1 X.2 * thermalCollarDistance β C Y.1 Y.2) := by
  classical
  intro X Y
  let d (F : WilsonSlicePair a n) (e : Tile a n) :=
    (Orient.lift (F.1 e) : ℍ[ℝ]) - Orient.lift (F.2 e)
  have pairing (e : Tile a n) : pinnedPlaquetteCrossing p q j e = inner ℝ (d X e) (d Y e) :=
    pinned_plaquette_crossing_inner p q j e
  calc
    _ ≤ ∑ e ∈ C, β * (‖d X e‖ * ‖d Y e‖) := by
      apply Finset.sum_le_sum
      intro e _
      rw [pairing]
      exact max_le (by positivity) (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) hβ)
    _ = β * ∑ e ∈ C, ‖d X e‖ * ‖d Y e‖ := by rw [Finset.mul_sum]
    _ ≤ _ := by
      have cs := Finset.sum_mul_sq_le_sq_mul_sq C (fun e => ‖d X e‖) (fun e => ‖d Y e‖)
      apply (Real.le_sqrt (by positivity) (mul_nonneg
        (thermal_collar_distance_nonneg hβ C X.1 X.2)
        (thermal_collar_distance_nonneg hβ C Y.1 Y.2))).2
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left cs (sq_nonneg β)).trans_eq ?_
      unfold thermalCollarDistance d
      ring


/-- Chord of the two link values at an actual pinned history address. -/
def pinnedExchangeChord (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (v : PinnedLink N a n) : ℝ :=
  ‖(Orient.lift (pinnedHistoryLink p q v).2 : ℍ[ℝ]) - (Orient.lift (pinnedHistoryLink p q v).1 : ℍ[ℝ])‖

private def pinnedSpatialCrossingBudget (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (R : Finset (PinnedLink N a n)) (t : Fin (N+1)) (f : SmallFace a n) : ℝ :=
  (∑ k : Fin 4, if (t,smallFaceMember f k) ∈ R then
    pinnedExchangeChord p q (t,smallFaceMember f k) else 0) *
  (∑ k : Fin 4, if (t,smallFaceMember f k) ∈ R then 0 else
    pinnedExchangeChord p q (t,smallFaceMember f k))

private def pinnedSpatialPairAction (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (t : Fin (N+1)) (f : SmallFace a n) : ℝ :=
  let η := Foundations.Spectral.ReplicaCluster.flip R (fun _ => false)
  SUtwo.price (smallLoop a (pinnedColoredLeaf p q η t) f) +
    SUtwo.price (smallLoop a (pinnedColoredLeaf p q (fun v => !(η v)) t) f) -
    SUtwo.price (smallLoop a (pinnedColoredLeaf p q (fun _ => false) t) f) -
    SUtwo.price (smallLoop a (pinnedColoredLeaf p q (fun _ => true) t) f)

private theorem pinned_spatial_pair_action_eq_exchange (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (t : Fin (N+1)) (f : SmallFace a n) :
    let X := pinnedColoredLeaf p q (fun _ => false) t
    let Y := pinnedColoredLeaf p q (fun _ => true) t
    let B : Finset (Tile a n) := Finset.univ.filter fun e => (t,e) ∈ R
    let U := fun e => if e ∈ B then Y e else X e
    let V := fun e => if e ∈ B then X e else Y e
    pinnedSpatialPairAction p q R t f =
      -(SUtwo.price (smallLoop a X f) + SUtwo.price (smallLoop a Y f) -
        SUtwo.price (smallLoop a U f) - SUtwo.price (smallLoop a V f)) := by
  intro X Y B U V
  have bu : U = pinnedColoredLeaf p q (Foundations.Spectral.ReplicaCluster.flip R (fun _ => false)) t := by
    funext e
    have m : e ∈ B ↔ (t,e) ∈ R := by simp [B]
    by_cases he : (t,e) ∈ R
    · simp only [U, if_pos (m.mpr he),Y,pinnedColoredLeaf,Foundations.Spectral.ReplicaCluster.flip,
        if_pos he,Bool.not_false]
    · simp only [U, if_neg (mt m.mp he),X,pinnedColoredLeaf,Foundations.Spectral.ReplicaCluster.flip,if_neg he]
  have bv : V = pinnedColoredLeaf p q
      (fun v => !(Foundations.Spectral.ReplicaCluster.flip R (fun _ => false) v)) t := by
    funext e
    have m : e ∈ B ↔ (t,e) ∈ R := by simp [B]
    by_cases he : (t,e) ∈ R
    · simp only [V, if_pos (m.mpr he),X,pinnedColoredLeaf,Foundations.Spectral.ReplicaCluster.flip,
        if_pos he,Bool.not_false,Bool.not_true]
    · simp only [V, if_neg (mt m.mp he),Y,pinnedColoredLeaf,Foundations.Spectral.ReplicaCluster.flip,
        if_neg he,Bool.not_false]
  unfold pinnedSpatialPairAction
  rw [bu,bv]
  unfold X Y
  ring

set_option maxHeartbeats 1000000 in
private theorem pinned_spatial_pair_action_bound (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (t : Fin (N+1)) (f : SmallFace a n) :
    pinnedSpatialPairAction p q R t f ≤ pinnedSpatialCrossingBudget p q R t f := by
  classical
  let X := pinnedColoredLeaf p q (fun _ => false) t
  let Y := pinnedColoredLeaf p q (fun _ => true) t
  let B : Finset (Tile a n) := Finset.univ.filter fun e => (t,e) ∈ R
  let U := fun e => if e ∈ B then Y e else X e
  let V := fun e => if e ∈ B then X e else Y e
  let ψ := SUtwo.price (smallLoop a X f) + SUtwo.price (smallLoop a Y f) -
    SUtwo.price (smallLoop a U f) - SUtwo.price (smallLoop a V f)
  have eq : pinnedSpatialPairAction p q R t f = -ψ :=
    pinned_spatial_pair_action_eq_exchange p q R t f
  rw [eq]
  calc
    -ψ ≤ |ψ| := neg_le_abs _
    _ ≤ _ := by
      let d := fun e => ‖(Orient.lift (Y e) : ℍ[ℝ]) - (Orient.lift (X e) : ℍ[ℝ])‖
      have eqD (e) : d e = pinnedExchangeChord p q (t,e) := rfl
      have eqB (e) : e ∈ B ↔ (t,e) ∈ R := by simp [B]
      have h : |ψ| ≤
          (∑ k : Fin 4, if smallFaceMember f k ∈ B then d (smallFaceMember f k) else 0) *
          (∑ k : Fin 4, if smallFaceMember f k ∈ B then 0 else d (smallFaceMember f k)) :=
        small_face_exchange_mixed_bound B X Y f
      simp_rw [eqB,eqD] at h
      exact h

private theorem pinned_spatial_pair_action_single_held (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (t : Fin (N+1)) (f : SmallFace a n) (i : Fin 4)
    (held : ∀ k : Fin 4, (t,smallFaceMember f k) ∈ R ↔ k = i) {ρ : ℝ} (ρ0 : 0 < ρ) :
    |pinnedSpatialPairAction p q R t f| ≤
      (1+ρ⁻¹)*pinnedExchangeChord p q (t,smallFaceMember f i)^2 +
        ρ*(SUtwo.price (smallLoop a (pinnedColoredLeaf p q (fun _ => false) t) f) +
        SUtwo.price (smallLoop a (pinnedColoredLeaf p q (fun _ => true) t) f)) := by
  classical
  rw [pinned_spatial_pair_action_eq_exchange,abs_neg]
  let B : Finset (Tile a n) := Finset.univ.filter fun e => (t,e) ∈ R
  let X := pinnedColoredLeaf p q (fun _ => false) t
  let Y := pinnedColoredLeaf p q (fun _ => true) t
  have selected (k : Fin 4) : smallFaceMember f k ∈ B ↔ k = i := by simpa [B] using held k
  have h := small_face_exchange_single_held_weighted_bound B X Y f i selected ρ0
  rw [norm_sub_rev] at h
  exact h

private theorem pinned_spatial_log_charge_left (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (j : Fin N) (f : SmallFace a n) :
    pinnedInteractionLogCharge β p q R (.inr (j,.inr (.inl f))) =
      (β/2)*pinnedSpatialPairAction p q R j.castSucc f := by
  unfold pinnedInteractionLogCharge pinnedPairFactor pinnedReplicaFactor pinnedSpatialPairAction
  simp only [Bool.not_false, Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

private theorem pinned_spatial_log_charge_right (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (j : Fin N) (f : SmallFace a n) :
    pinnedInteractionLogCharge β p q R (.inr (j,.inr (.inr f))) =
      (β/2)*pinnedSpatialPairAction p q R j.succ f := by
  unfold pinnedInteractionLogCharge pinnedPairFactor pinnedReplicaFactor pinnedSpatialPairAction
  simp only [Bool.not_false, Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

private theorem pinned_temporal_log_charge_cases (β : ℝ)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (j : Fin N) (e : Tile a n) :
    pinnedInteractionLogCharge β p q R (.inr (j,.inl e)) = 0 ∨
      pinnedInteractionLogCharge β p q R (.inr (j,.inl e)) = β*pinnedPlaquetteCrossing p q j e := by
  classical
  unfold pinnedInteractionLogCharge pinnedPairFactor pinnedReplicaFactor pinnedColoredLeaf
  simp only [Bool.not_false, if_true,
    Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp]
  by_cases hs : (j.castSucc,e) ∈ R <;> by_cases ht : (j.succ,e) ∈ R
  · left
    simp only [Foundations.Spectral.ReplicaCluster.flip,if_pos hs,if_pos ht, Bool.not_false,
      Bool.not_true,if_true,Bool.false_eq_true,if_false]
    ring
  · right
    simp only [Foundations.Spectral.ReplicaCluster.flip,if_pos hs,if_neg ht, Bool.not_false,
      Bool.not_true,if_true,Bool.false_eq_true,if_false,pinnedPlaquetteCrossing,pinnedHistoryLink]
    ring
  · right
    simp only [Foundations.Spectral.ReplicaCluster.flip,if_neg hs,if_pos ht, Bool.not_false,
      Bool.not_true,if_true,Bool.false_eq_true,if_false,pinnedPlaquetteCrossing,pinnedHistoryLink]
    ring
  · left
    simp only [Foundations.Spectral.ReplicaCluster.flip,if_neg hs,if_neg ht, Bool.not_false,
      if_true,Bool.false_eq_true,if_false]
    ring

/-- A temporal interaction that crosses the actual cut changes to
the two mixed plaquette reads. -/
theorem pinned_temporal_log_charge_of_crossing (β : ℝ)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (R : Finset (PinnedLink N a n)) (j : Fin N) (e : Tile a n)
    (cross : ((j.castSucc,e) ∈ R ↔ (j.succ,e) ∉ R)) :
    pinnedInteractionLogCharge β p q R (.inr (j,.inl e)) = β*pinnedPlaquetteCrossing p q j e := by
  classical
  unfold pinnedInteractionLogCharge pinnedPairFactor pinnedReplicaFactor pinnedColoredLeaf
  simp only [Bool.not_false,if_true,
    Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp]
  by_cases hs : (j.castSucc,e) ∈ R
  · have ht := cross.mp hs
    simp only [Foundations.Spectral.ReplicaCluster.flip,if_pos hs,if_neg ht,Bool.not_false,
      Bool.not_true,if_true,Bool.false_eq_true,if_false,pinnedPlaquetteCrossing,pinnedHistoryLink]
    ring
  · have ht : (j.succ,e) ∈ R := by
      by_contra off
      exact hs (cross.mpr off)
    simp only [Foundations.Spectral.ReplicaCluster.flip,if_neg hs,if_pos ht,Bool.not_false,
      Bool.not_true,if_true,Bool.false_eq_true,if_false,pinnedPlaquetteCrossing,pinnedHistoryLink]
    ring

private theorem pinned_temporal_log_charge_bound {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (j : Fin N) (e : Tile a n) :
    pinnedInteractionLogCharge β p q R (.inr (j,.inl e)) ≤
      β * (pinnedExchangeChord p q (j.castSucc,e) * pinnedExchangeChord p q (j.succ,e)) := by
  classical
  let X := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc
  let Y := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.succ
  let B := β * (pinnedExchangeChord p q (j.castSucc,e) * pinnedExchangeChord p q (j.succ,e))
  have b0 : 0 ≤ B := mul_nonneg hβ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have mixed : β*pinnedPlaquetteCrossing p q j e ≤ B := by
    have h := pinned_plaquette_crossing_inner p q j e
    unfold B pinnedExchangeChord pinnedHistoryLink
    change pinnedPlaquetteCrossing p q j e =
      inner ℝ ((Orient.lift (X.1 e) : ℍ[ℝ]) - Orient.lift (X.2 e))
        ((Orient.lift (Y.1 e) : ℍ[ℝ]) - Orient.lift (Y.2 e)) at h
    rw [h,norm_sub_rev (Orient.lift (X.2 e) : ℍ[ℝ]),norm_sub_rev (Orient.lift (Y.2 e) : ℍ[ℝ])]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) hβ
  rcases pinned_temporal_log_charge_cases β p q R j e with e₀ | e₁
  · rw [e₀]; exact b0
  · rw [e₁]; exact mixed

/-- A full thermal budget for the actual straddling interactions.
The endpoint charge is kept explicitly when the vacuum support is
split. Temporal and spatial charges use local products of chords. -/
def pinnedContourThermalBudget (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n)) : ℝ :=
  ∑ i ∈ pinnedCutInteractions R,
    match i with
    | .inl _ => pinnedInteractionLogCharge β p q R i
    | .inr (j,.inl e) => β*(pinnedExchangeChord p q (j.castSucc,e) *
        pinnedExchangeChord p q (j.succ,e))
    | .inr (j,.inr (.inl f)) => (β/2)*pinnedSpatialCrossingBudget p q R j.castSucc f
    | .inr (j,.inr (.inr f)) => (β/2)*pinnedSpatialCrossingBudget p q R j.succ f


theorem pinned_contour_joint_thermal_budget_continuous {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) :
    Continuous (fun q : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) =>
      pinnedContourThermalBudget β q.1 q.2 R) := by
  classical
  let H := WilsonSlicePair a n × (Fin N → WilsonSlicePair a n)
  have node (i : Fin (N+1)) :
      Continuous (fun q : H => Fin.cons (α := fun _ => WilsonSlicePair a n) q.1 q.2 i) := by
    induction i using Fin.cases with
    | zero => exact continuous_fst
    | succ j => exact (continuous_apply j).comp continuous_snd
  have chord (v : PinnedLink N a n) : Continuous (fun q : H => pinnedExchangeChord q.1 q.2 v) := by
    have lf : Continuous (fun x : SUtwo.El => (Orient.lift x : ℍ[ℝ])) :=
      continuous_subtype_val.comp Orient.lift_cont
    unfold pinnedExchangeChord pinnedHistoryLink
    exact ((lf.comp ((continuous_apply v.2).comp (node v.1).snd)).sub
      (lf.comp ((continuous_apply v.2).comp (node v.1).fst))).norm
  have spatial (t : Fin (N+1)) (f : SmallFace a n) :
      Continuous (fun q : H => pinnedSpatialCrossingBudget q.1 q.2 R t f) := by
    unfold pinnedSpatialCrossingBudget
    apply Continuous.mul <;> apply continuous_finsetSum
    all_goals
      intro k _
      split_ifs <;> first | exact chord _ | exact continuous_const
  unfold pinnedContourThermalBudget
  apply continuous_finsetSum
  intro i _
  rcases i with _ | ⟨j,e|f|f⟩
  · unfold pinnedInteractionLogCharge
    exact ((pinnedPairFactor_joint_continuous hβ _ (fun _ => false)).log
      (fun q => (pinnedPairFactor_pos hβ q.1 q.2 _ _).ne')).sub
      ((pinnedPairFactor_joint_continuous hβ _ (Foundations.Spectral.ReplicaCluster.flip R (fun _ => false))).log
        (fun q => (pinnedPairFactor_pos hβ q.1 q.2 _ _).ne'))
  · exact continuous_const.mul ((chord (j.castSucc,e)).mul (chord (j.succ,e)))
  · exact continuous_const.mul (spatial j.castSucc f)
  · exact continuous_const.mul (spatial j.succ f)

theorem pinned_contour_thermal_budget_continuous {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (R : Finset (PinnedLink N a n)) :
    Continuous (fun q => pinnedContourThermalBudget β p q R) := by
  let g (q : Fin N → WilsonSlicePair a n) := (p,q)
  have hc : Continuous g := continuous_const.prodMk continuous_id
  let F := fun v : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) =>
    pinnedContourThermalBudget β v.1 v.2 R
  have fc : Continuous F := pinned_contour_joint_thermal_budget_continuous hβ R
  change Continuous (F ∘ g)
  exact fc.comp hc

theorem pinned_contour_log_action_le_thermal_budget {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n)) :
    pinnedContourLogAction β p q R ≤ pinnedContourThermalBudget β p q R := by
  unfold pinnedContourLogAction pinnedContourThermalBudget
  apply Finset.sum_le_sum
  intro i _
  rcases i with _ | ⟨j,e|f|f⟩
  · exact le_rfl
  · exact pinned_temporal_log_charge_bound hβ p q R j e
  · rw [pinned_spatial_log_charge_left]
    exact mul_le_mul_of_nonneg_left (pinned_spatial_pair_action_bound p q R j.castSucc f)
      (div_nonneg hβ (by norm_num))
  · rw [pinned_spatial_log_charge_right]
    exact mul_le_mul_of_nonneg_left (pinned_spatial_pair_action_bound p q R j.succ f)
      (div_nonneg hβ (by norm_num))

/-- A vacuum-free contour budget depends only on the full support of
the interactions it straddles. The locality includes both endpoints
of each temporal plaquette and every member of each spatial plaquette. -/
theorem pinned_contour_thermal_budget_congr_history (β : ℝ)
    (p p' : WilsonSlicePair a n) (q q' : Fin N → WilsonSlicePair a n)
    (R : Finset (PinnedLink N a n))
    (vacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R)
    (agree : ∀ k ∈ pinnedCutInteractions R, ∀ v ∈ pinnedInteractionSupport k,
      pinnedHistoryLink p q v = pinnedHistoryLink p' q' v) :
    pinnedContourThermalBudget β p q R = pinnedContourThermalBudget β p' q' R := by
  classical
  have chord (k) (hk : k ∈ pinnedCutInteractions R) (v) (hv : v ∈ pinnedInteractionSupport k) :
      pinnedExchangeChord p q v = pinnedExchangeChord p' q' v := by
    unfold pinnedExchangeChord
    rw [agree k hk v hv]
  have face (f : SmallFace a n) (j : Fin 4) : smallFaceMember f j ∈ pinnedFaceLinks f := by
    fin_cases j <;> simp [smallFaceMember,pinnedFaceLinks]
  unfold pinnedContourThermalBudget
  apply Finset.sum_congr rfl
  intro k hk
  rcases k with v | ⟨j,e|f|f⟩
  · exact False.elim (vacuum (by cases v; exact hk))
  · have a := chord _ hk (j.castSucc,e) (by simp [pinnedInteractionSupport])
    have b := chord _ hk (j.succ,e) (by simp [pinnedInteractionSupport])
    simp only [a,b]
  · have eq (v : Fin 4) := chord _ hk (j.castSucc,smallFaceMember f v)
      (Finset.mem_image.mpr ⟨_,face f v,rfl⟩)
    simp only [pinnedSpatialCrossingBudget,eq]
  · have eq (v : Fin 4) := chord _ hk (j.succ,smallFaceMember f v)
      (Finset.mem_image.mpr ⟨_,face f v,rfl⟩)
    simp only [pinnedSpatialCrossingBudget,eq]

/-- For a cut that leaves the vacuum intact, the very same local
budget pays either sign of the log likelihood. Each link chord is
unchanged when its two histories are swapped. -/
theorem pinned_abs_contour_log_action_le_thermal_budget {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (R : Finset (PinnedLink N a n)) (safe : Disjoint R (pinnedDisagreement N p))
    (vacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R) :
    |pinnedContourLogAction β p q R| ≤ pinnedContourThermalBudget β p q R := by
  have chord (v : PinnedLink N a n) :
      pinnedExchangeChord p (exchangePinnedHistory R q) v = pinnedExchangeChord p q v := by
    unfold pinnedExchangeChord
    rw [pinnedHistoryLink_exchange p q R safe]
    split_ifs
    · exact norm_sub_rev _ _
    · rfl
  have fixed : pinnedContourThermalBudget β p (exchangePinnedHistory R q) R =
      pinnedContourThermalBudget β p q R := by
    unfold pinnedContourThermalBudget
    apply Finset.sum_congr rfl
    intro i hi
    rcases i with v | ⟨j,e|f|f⟩
    · exact False.elim (vacuum (by cases v; exact hi))
    · simp only [chord]
    · simp only [pinnedSpatialCrossingBudget, chord]
    · simp only [pinnedSpatialCrossingBudget, chord]
  apply abs_le.mpr
  refine ⟨?_, pinned_contour_log_action_le_thermal_budget hβ p q R⟩
  have h := pinned_contour_log_action_le_thermal_budget hβ p (exchangePinnedHistory R q) R
  rw [fixed, pinned_contour_log_action_exchange β p q R safe] at h
  linarith

/-- If the rest of the cut agrees on one side at each link, only
the collar contributes to the action of the full cut. -/
theorem pinned_positive_action_le_thermal {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (j : Fin N) (C : Finset (Tile a n)) :
    let X := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc
    let Y := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.succ
    (∀ e ∉ C, X.1 e = X.2 e ∨ Y.1 e = Y.2 e) →
    (∑ e : Tile a n, max 0 (β * pinnedPlaquetteCrossing p q j e)) ≤
      Real.sqrt (thermalCollarDistance β C X.1 X.2 * thermalCollarDistance β C Y.1 Y.2) := by
  classical
  intro X Y off
  have zero (e : Tile a n) (he : e ∉ C) : max 0 (β * pinnedPlaquetteCrossing p q j e) = 0 := by
    have z := pinned_plaquette_crossing_zero p q j e (off e he)
    simp [z]
  have reduce : (∑ e : Tile a n, max 0 (β * pinnedPlaquetteCrossing p q j e)) =
      ∑ e ∈ C, max 0 (β * pinnedPlaquetteCrossing p q j e) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ C) (fun e _ he => zero e he)
  rw [reduce]
  exact pinned_collar_action_le_thermal hβ p q j C

/-- The incoming thermal disagreement and the two actual temporal
plaquette energies bound the budget, with no estimate needed on
the outgoing disagreement. Agreement outside the collar enters
through the actual plaquette contacts of the two histories. -/
theorem pinned_positive_action_from_parent_plaquettes {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (j : Fin N) (C : Finset (Tile a n)) :
    let X := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc
    let Y := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.succ
    let D := thermalCollarDistance β C X.1 X.2
    let E := thermalTemporalCollarAction β C X.1 Y.1 + thermalTemporalCollarAction β C X.2 Y.2
    (∀ e ∉ C, X.1 e = X.2 e ∨ Y.1 e = Y.2 e) →
    (∑ e : Tile a n, max 0 (β * pinnedPlaquetteCrossing p q j e)) ≤
      Real.sqrt (D * (3*D + 6*E)) := by
  intro X Y D E off
  exact (pinned_positive_action_le_thermal hβ p q j C off).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (thermal_child_collar_from_parent_plaquettes hβ C X.1 X.2 Y.1 Y.2)
      (thermal_collar_distance_nonneg hβ C X.1 X.2)))


/-- Pay for the collar with the incoming disagreement and the two
native temporal energies. Keep the exterior action in the budget
so approximate agreement does not require any exact-zero event. -/
def pinnedThermalCutCost (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (j : Fin N) (C : Finset (Tile a n)) : ℝ :=
  let X := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc
  let Y := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.succ
  let D := thermalCollarDistance β C X.1 X.2
  let E := thermalTemporalCollarAction β C X.1 Y.1 + thermalTemporalCollarAction β C X.2 Y.2
  Real.sqrt (D * (3*D + 6*E)) +
    ∑ e ∈ (Finset.univ : Finset (Tile a n)) \ C, max 0 (β * pinnedPlaquetteCrossing p q j e)

theorem pinned_positive_action_le_thermal_cut_cost {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (j : Fin N) (C : Finset (Tile a n)) :
    (∑ e : Tile a n, max 0 (β * pinnedPlaquetteCrossing p q j e)) ≤
      pinnedThermalCutCost β p q j C := by
  classical
  let X := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc
  let Y := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.succ
  have localBound := (pinned_collar_action_le_thermal hβ p q j C).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (thermal_child_collar_from_parent_plaquettes hβ C X.1 X.2 Y.1 Y.2)
      (thermal_collar_distance_nonneg hβ C X.1 X.2)))
  rw [← Finset.sum_sdiff (Finset.subset_univ C), add_comm]
  exact add_le_add localBound le_rfl


/-- Under a fixed incoming frame the contour pays only the
disagreement at the held left slice and the two adjacent actual
temporal plaquette sums on its halo. -/
theorem pinned_slice_contour_budget_from_incoming {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (i : Fin (N+1)) (S : Finset (Tile a n)) (j k : Fin N)
    (left : j.succ = i) (right : k.castSucc = i) (terminal : i ≠ Fin.last N) :
    let H := pinnedStencilHalo S
    let x := Fin.cons (α := fun _ => WilsonSlicePair a n) p q
    let X := x j.castSucc
    let Y := x i
    let Z := x k.succ
    let D := thermalCollarDistance β H X.1 X.2
    let E₁ := thermalTemporalCollarAction β H X.1 Y.1 + thermalTemporalCollarAction β H X.2 Y.2
    let E₂ := thermalTemporalCollarAction β H Y.1 Z.1 + thermalTemporalCollarAction β H Y.2 Z.2
    pinnedContourThermalBudget β p q (pinnedSliceContour i S) ≤
      8 * (2*(S.card : ℝ) + 2*((pinnedStencilFaces S).card : ℝ)) * (13*D + 24*E₁ + 6*E₂) := by
  classical
  intro H x X Y Z D E₁ E₂
  let R := pinnedSliceContour i S
  let K := pinnedCutInteractions R
  let d (t : Fin (N+1)) := thermalCollarDistance β H (x t).1 (x t).2
  let total := d j.castSucc+d i+d k.succ
  have ds (t) : 0 ≤ d t := thermal_collar_distance_nonneg hβ _ _ _
  have t0 : 0 ≤ total := add_nonneg (add_nonneg (ds _) (ds _)) (ds _)
  have one (t e) (he : e ∈ H) : β*pinnedExchangeChord p q (t,e)^2 ≤ d t := by
    unfold d thermalCollarDistance
    have eq : pinnedExchangeChord p q (t,e) = ‖(Orient.lift ((x t).1 e) : ℍ[ℝ]) - Orient.lift ((x t).2 e)‖ :=
      norm_sub_rev _ _
    rw [eq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun e _ => sq_nonneg ‖(Orient.lift ((x t).1 e) : ℍ[ℝ])-Orient.lift ((x t).2 e)‖) he)
      hβ
  have boundSpatial (f : SmallFace a n) (hf : f ∈ pinnedStencilFaces S) :
      (β/2)*pinnedSpatialCrossingBudget p q R i f ≤ 8*d i := by
    let δ := fun k : Fin 4 => pinnedExchangeChord p q (i,smallFaceMember f k)
    have c0 (k) : 0 ≤ δ k := norm_nonneg _
    let l := ∑ k : Fin 4, if (i,smallFaceMember f k) ∈ R then δ k else 0
    let r := ∑ k : Fin 4, if (i,smallFaceMember f k) ∈ R then 0 else δ k
    have l0 : 0 ≤ l := Finset.sum_nonneg fun k _ => by split_ifs <;> first | exact c0 k | exact le_rfl
    have r0 : 0 ≤ r := Finset.sum_nonneg fun k _ => by split_ifs <;> first | exact c0 k | exact le_rfl
    have split : l+r = ∑ k, δ k := by
      unfold l r
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    have square : (∑ k : Fin 4, δ k)^2 ≤ 4*∑ k, (δ k)^2 := by
      simpa [Fintype.card_fin] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := δ)
    have mr : l*r ≤ (∑ k : Fin 4, δ k)^2 := by
      rw [← split]
      nlinarith only [sq_nonneg l,sq_nonneg r,mul_nonneg l0 r0]
    have he (k : Fin 4) : smallFaceMember f k ∈ H :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f,hf,pinned_small_face_member_in_links f k⟩)
    have s : (∑ k : Fin 4, β*(δ k)^2) ≤ 4*d i := by
      calc
        _ ≤ ∑ _k : Fin 4, d i :=
          Finset.sum_le_sum fun k _ => one i (smallFaceMember f k) (he k)
        _ = _ := by simp
    change (β/2)*(l*r) ≤ _
    have m := mul_le_mul_of_nonneg_left (mr.trans square) (div_nonneg hβ (by norm_num : (0:ℝ) ≤ 2))
    rw [← Finset.mul_sum] at s
    linarith only [m,s]
  have boundTemp (t v : Fin (N+1)) (e : Tile a n) (he : e ∈ H) :
      β*(pinnedExchangeChord p q (t,e)*pinnedExchangeChord p q (v,e)) ≤ (d t+d v)/2 := by
    have h := mul_le_mul_of_nonneg_left (show
      2*(pinnedExchangeChord p q (t,e)*pinnedExchangeChord p q (v,e)) ≤
        pinnedExchangeChord p q (t,e)^2+pinnedExchangeChord p q (v,e)^2 by
          nlinarith only [sq_nonneg (pinnedExchangeChord p q (t,e)-pinnedExchangeChord p q (v,e))]) hβ
    linarith only [h,one t e he,one v e he]
  let cost (v : PinnedInteraction N a n) : ℝ :=
    match v with
        | .inl _ => pinnedInteractionLogCharge β p q R v
        | .inr (m,.inl e) => β*(pinnedExchangeChord p q (m.castSucc,e) *
            pinnedExchangeChord p q (m.succ,e))
        | .inr (m,.inr (.inl f)) => (β/2)*pinnedSpatialCrossingBudget p q R m.castSucc f
        | .inr (m,.inr (.inr f)) => (β/2)*pinnedSpatialCrossingBudget p q R m.succ f
  have inside (v : PinnedInteraction N a n) (hv : v ∈ K) : cost v ≤ 8*total := by
    rcases v with _ | ⟨m,e|f|f⟩
    · exact False.elim (pinned_slice_contour_no_vacuum i S terminal hv)
    · obtain ⟨he,hm|hm⟩ := (pinned_slice_contour_temporal i S m e).mp hv
      · have eq : m = k := Fin.castSucc_injective _ (hm.trans right.symm)
        subst m
        have h := boundTemp k.castSucc k.succ e (Finset.mem_union_left _ he)
        rw [right] at h
        change β*(pinnedExchangeChord p q (k.castSucc,e)*pinnedExchangeChord p q (k.succ,e)) ≤ 8*total
        rw [right]
        exact h.trans (show (d i+d k.succ)/2 ≤ 8*(d j.castSucc+d i+d k.succ) by
          linarith only [ds j.castSucc,ds i,ds k.succ])
      · have eq : m = j := Fin.succ_injective _ (hm.trans left.symm)
        subst m
        have h := boundTemp j.castSucc j.succ e (Finset.mem_union_left _ he)
        rw [left] at h
        change β*(pinnedExchangeChord p q (j.castSucc,e)*pinnedExchangeChord p q (j.succ,e)) ≤ 8*total
        rw [left]
        exact h.trans (show (d j.castSucc+d i)/2 ≤ 8*(d j.castSucc+d i+d k.succ) by
          linarith only [ds j.castSucc,ds i,ds k.succ])
    · have hit := pinned_slice_contour_spatial_hit i m.castSucc S f (Finset.mem_filter.mp hv).2.1
      change (β/2)*pinnedSpatialCrossingBudget p q R m.castSucc f ≤ _
      rw [hit.1]
      exact (boundSpatial f hit.2).trans (by unfold total; linarith only [ds j.castSucc,ds k.succ])
    · have hit := pinned_slice_contour_spatial_hit i m.succ S f (Finset.mem_filter.mp hv).2.1
      change (β/2)*pinnedSpatialCrossingBudget p q R m.succ f ≤ _
      rw [hit.1]
      exact (boundSpatial f hit.2).trans (by unfold total; linarith only [ds j.castSucc,ds k.succ])
  have h₁ : d i ≤ 3*D+6*E₁ :=
    thermal_child_collar_from_parent_plaquettes hβ H X.1 X.2 Y.1 Y.2
  have h₂ : d k.succ ≤ 3*d i+6*E₂ :=
    thermal_child_collar_from_parent_plaquettes hβ H Y.1 Y.2 Z.1 Z.2
  have totalBound : total ≤ 13*D+24*E₁+6*E₂ := by
    change D + d i + d k.succ ≤ _
    linarith only [h₁,h₂]
  have card : (K.card : ℝ) ≤ 2*(S.card : ℝ)+2*((pinnedStencilFaces S).card : ℝ) := by
    exact_mod_cast pinned_slice_contour_card_bound i S j k left right terminal
  change (∑ v ∈ K, cost v) ≤ _
  calc
    _ ≤ ∑ v ∈ K, 8*total := Finset.sum_le_sum inside
    _ = (K.card : ℝ) * (8*total) := by simp
    _ ≤ (2*(S.card : ℝ)+2*((pinnedStencilFaces S).card : ℝ)) * (8*total) :=
      mul_le_mul_of_nonneg_right card (by positivity)
    _ ≤ _ := by
      have a := mul_le_mul_of_nonneg_left totalBound
        (show 0 ≤ 8*(2*(S.card : ℝ)+2*((pinnedStencilFaces S).card : ℝ)) by positivity)
      have eq : (2*(S.card : ℝ)+2*((pinnedStencilFaces S).card : ℝ)) * (8*total) =
        (8*(2*(S.card : ℝ)+2*((pinnedStencilFaces S).card : ℝ)))*total := by ring
      rw [eq]
      exact a

/-- The mean of the realized collar budgets gives a lower bound on
the score accumulated across all selected cuts. -/
theorem wilson_pinned_cut_score_ge_thermal_mean {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (cuts : Finset (Fin N)) (hc : cuts.Nonempty) (C : Fin N → Finset (Tile a n)) :
    (cuts.card : ℝ) * Real.exp (-((∑ j ∈ cuts, pinnedThermalCutCost β p q j (C j)) / cuts.card)) ≤
      wilsonPinnedCutScore β p cuts q := by
  let B := fun j => pinnedThermalCutCost β p q j (C j)
  let m : ℝ := cuts.card
  have hm : 0 < m := by
    change 0 < (cuts.card : ℝ)
    exact_mod_cast hc.card_pos
  let avg := (∑ j ∈ cuts, B j) / m
  have mean : m * avg = ∑ j ∈ cuts, B j := by
    dsimp [avg]
    field_simp [hm.ne']
  have point (j : Fin N) : Real.exp (-avg) * (1 + avg - B j) ≤ Real.exp (-B j) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (avg - B j)) (Real.exp_pos (-avg)).le
    rw [← Real.exp_add, show -avg + (avg - B j) = -B j by ring] at h
    linarith only [h]
  have add := Finset.sum_le_sum (s := cuts) fun j _ => point j
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← mean] at add
  have avgScore : m * Real.exp (-avg) ≤ ∑ j ∈ cuts, Real.exp (-B j) := by
    linarith only [add]
  rw [wilson_pinned_cut_score_eq]
  exact avgScore.trans (Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr
    (neg_le_neg (pinned_positive_action_le_thermal_cut_cost hβ p q j (C j))))

/-- A thermal budget on a measurable set of native histories gives
an explicit physical transfer bound with only the complementary
readout-weighted tail remaining. -/
theorem wilson_pinned_physical_decay_from_thermal_cuts {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n))
    (cuts : Finset (Fin N)) (hc : cuts.Nonempty) (C : Fin N → Finset (Tile a n))
    (f : Leaf SUtwo a n → ℝ) (fc : Continuous f) (fb : BM f)
    (hf : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (good : Set (Fin N → WilsonSlicePair a n)) (_goodM : MeasurableSet good)
    (B : ℝ)
    (cap : ∀ q ∈ good, (∑ j ∈ cuts, pinnedThermalCutCost β p q j (C j)) / cuts.card ≤ B) :
    let ν := trans n SUtwo a
    let μ := Measure.pi (fun _ : Fin N => ν.prod ν)
    let P := ratio ν (heatR a β) (top ν (heatR a β))
    let W := fun q => wilsonHistoryDensity (wilsonDirectPairRow β) p q *
      |f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2|
    |(P^[N]) f p.1 - (P^[N]) f p.2| ≤
      Real.exp (-(cuts.card * Real.exp (-B))) * (∫ q, W q ∂μ) + ∫ q in goodᶜ, W q ∂μ := by
  intro ν μ P W
  let s : ℝ := cuts.card * Real.exp (-B)
  have b := wilson_pinned_read_decay_from_score_tail hβ p S cuts f fc hf s
  have e := wilson_pinned_read_is_physical_transfer (N := N) hβ p fb inv
  have mono : {q | wilsonPinnedCutScore β p cuts q < s} ⊆ goodᶜ := by
    intro q hq hg
    have lower := wilson_pinned_cut_score_ge_thermal_mean hβ p q cuts hc C
    have ge : s ≤ wilsonPinnedCutScore β p cuts q :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (cap q hg)))
        (Nat.cast_nonneg _)).trans lower
    exact (not_lt_of_ge ge) hq
  have wb : BM W := pinned_readout_abs_bm (N := N) hβ p f fc
  have w0 (q) : 0 ≤ W q := mul_nonneg (direct_path_nonneg hβ p q) (abs_nonneg _)
  have tail := setIntegral_mono_set (μ := μ) (wb.int.integrableOn (s := goodᶜ))
    (Filter.Eventually.of_forall w0) (Filter.Eventually.of_forall mono)
  exact (congrArg abs e).symm.le.trans (b.trans (add_le_add le_rfl tail))

/-- A spatial plaquette contributes its four indexed slots. A temporal
plaquette contributes its two recorded spatial links. -/
def pinnedInteractionMemberSum (cost : PinnedLink N a n → ℝ) :
    PinnedInteraction N a n → ℝ
  | .inl _ => 0
  | .inr (j,.inl e) => cost (j.castSucc,e) + cost (j.succ,e)
  | .inr (j,.inr (.inl f)) => ∑ k : Fin 4, cost (j.castSucc,smallFaceMember f k)
  | .inr (j,.inr (.inr f)) => ∑ k : Fin 4, cost (j.succ,smallFaceMember f k)

/-- Sum a link cost over the actual straddling interactions. -/
def pinnedContourMemberSum (R : Finset (PinnedLink N a n)) (cost : PinnedLink N a n → ℝ) : ℝ :=
  ∑ k ∈ pinnedCutInteractions R, pinnedInteractionMemberSum cost k

theorem pinned_contour_member_sum_le (R : Finset (PinnedLink N a n))
    (cost budget : PinnedLink N a n → ℝ)
    (le : ∀ k ∈ pinnedCutInteractions R, ∀ v ∈ pinnedInteractionSupport k, cost v ≤ budget v) :
    pinnedContourMemberSum R cost ≤ pinnedContourMemberSum R budget := by
  unfold pinnedContourMemberSum
  apply Finset.sum_le_sum
  intro k hk
  have h := le k hk
  rcases k with _ | ⟨j,e|f|f⟩
  · exact le_rfl
  · exact add_le_add (h (j.castSucc,e) (by simp [pinnedInteractionSupport]))
      (h (j.succ,e) (by simp [pinnedInteractionSupport]))
  all_goals
    apply Finset.sum_le_sum
    intro m _
    exact h _ (Finset.mem_image.mpr ⟨_,pinned_small_face_member_in_links f m,rfl⟩)

theorem pinned_contour_member_sum_zero (R : Finset (PinnedLink N a n))
    (cost : PinnedLink N a n → ℝ)
    (zero : ∀ k ∈ pinnedCutInteractions R, ∀ v ∈ pinnedInteractionSupport k, cost v = 0) :
    pinnedContourMemberSum R cost = 0 := by
  unfold pinnedContourMemberSum
  apply Finset.sum_eq_zero
  intro k hk
  have h := zero k hk
  rcases k with _ | ⟨j,e|f|f⟩
  · rfl
  · change cost (j.castSucc,e) + cost (j.succ,e) = 0
    rw [h (j.castSucc,e) (by simp [pinnedInteractionSupport]),
      h (j.succ,e) (by simp [pinnedInteractionSupport]),add_zero]
  all_goals
    apply Finset.sum_eq_zero
    intro m _
    exact h _ (Finset.mem_image.mpr ⟨_,pinned_small_face_member_in_links f m,rfl⟩)

theorem continuous_pinned_contour_member_sum {X : Type*} [TopologicalSpace X]
    (R : Finset (PinnedLink N a n)) (cost : X → PinnedLink N a n → ℝ)
    (hc : ∀ v, Continuous (fun x => cost x v)) :
    Continuous (fun x => pinnedContourMemberSum R (cost x)) := by
  unfold pinnedContourMemberSum
  apply continuous_finsetSum
  intro k _
  rcases k with _ | ⟨j,e|f|f⟩
  · exact continuous_const
  · exact (hc (j.castSucc,e)).add (hc (j.succ,e))
  · exact continuous_finsetSum _ fun m _ => hc (j.castSucc,smallFaceMember f m)
  · exact continuous_finsetSum _ fun m _ => hc (j.succ,smallFaceMember f m)

/-- The sum of the two original Wilson plaquette prices at a cut
occurrence, before any exchange. The vacuum is accounted for separately. -/
def pinnedPairPlaquettePrice (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) : PinnedInteraction N a n → ℝ
  | .inl _ => 0
  | .inr (j,.inl e) =>
    let x := pinnedHistoryLink p q (j.castSucc,e)
    let y := pinnedHistoryLink p q (j.succ,e)
    SUtwo.price (x.1*y.1⁻¹) + SUtwo.price (x.2*y.2⁻¹)
  | .inr (j,.inr (.inl f)) =>
    SUtwo.price (smallLoop a (pinnedColoredLeaf p q (fun _ => false) j.castSucc) f) +
      SUtwo.price (smallLoop a (pinnedColoredLeaf p q (fun _ => true) j.castSucc) f)
  | .inr (j,.inr (.inr f)) =>
    SUtwo.price (smallLoop a (pinnedColoredLeaf p q (fun _ => false) j.succ) f) +
      SUtwo.price (smallLoop a (pinnedColoredLeaf p q (fun _ => true) j.succ) f)

/-- An ordinary Wilson factor can lower the signed cut action by
at most its original price at full coupling. -/
theorem pinned_log_charge_ge_neg_original_price {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (R : Finset (PinnedLink N a n)) (i : PinnedInteraction N a n) (live : i ≠ .inl ()) :
    -(β*pinnedPairPlaquettePrice p q i) ≤ pinnedInteractionLogCharge β p q R i := by
  rcases i with _|⟨j,e|f|f⟩
  · exact (live rfl).elim
  · rcases pinned_temporal_log_charge_cases β p q R j e with zero|change'
    · rw [zero]
      exact neg_nonpos.mpr (mul_nonneg hβ (add_nonneg (SUtwo.price_range _).1 (SUtwo.price_range _).1))
    · rw [change']
      unfold pinnedPairPlaquettePrice pinnedPlaquetteCrossing
      nlinarith only [mul_nonneg hβ (SUtwo.price_range
        ((pinnedHistoryLink p q (j.castSucc,e)).1*(pinnedHistoryLink p q (j.succ,e)).2⁻¹)).1,
        mul_nonneg hβ (SUtwo.price_range
        ((pinnedHistoryLink p q (j.castSucc,e)).2*(pinnedHistoryLink p q (j.succ,e)).1⁻¹)).1]
  · rw [pinned_spatial_log_charge_left]
    unfold pinnedSpatialPairAction pinnedPairPlaquettePrice
    dsimp only
    generalize pinnedColoredLeaf p q (fun _ => false) j.castSucc = x
    generalize pinnedColoredLeaf p q (fun _ => true) j.castSucc = y
    have nn : ∀ X : Leaf SUtwo a n, 0 ≤ β * SUtwo.price (smallLoop a X f) :=
      fun X => mul_nonneg hβ (SUtwo.price_range _).1
    let color := Foundations.Spectral.ReplicaCluster.flip R (fun _ => false)
    nlinarith only [nn x,nn y,nn (pinnedColoredLeaf p q color j.castSucc),
      nn (pinnedColoredLeaf p q (fun v => !color v) j.castSucc)]
  · rw [pinned_spatial_log_charge_right]
    unfold pinnedSpatialPairAction pinnedPairPlaquettePrice
    dsimp only
    generalize pinnedColoredLeaf p q (fun _ => false) j.succ = x
    generalize pinnedColoredLeaf p q (fun _ => true) j.succ = y
    have nn : ∀ X : Leaf SUtwo a n, 0 ≤ β * SUtwo.price (smallLoop a X f) :=
      fun X => mul_nonneg hβ (SUtwo.price_range _).1
    let color := Foundations.Spectral.ReplicaCluster.flip R (fun _ => false)
    nlinarith only [nn x,nn y,nn (pinnedColoredLeaf p q color j.succ),
      nn (pinnedColoredLeaf p q (fun v => !color v) j.succ)]

private theorem pinned_temporal_single_held_crossing (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (j : Fin N) (e : Tile a n) {ρ : ℝ} (ρ0 : 0 < ρ) :
    let price := pinnedPairPlaquettePrice p q (.inr (j,.inl e))
    let charge := |pinnedPlaquetteCrossing p q j e|
    charge ≤ (1+ρ⁻¹)*(pinnedExchangeChord p q (j.castSucc,e))^2+ρ*price ∧
      charge ≤ (1+ρ⁻¹)*(pinnedExchangeChord p q (j.succ,e))^2+ρ*price := by
  intro price charge
  let x := pinnedHistoryLink p q (j.castSucc,e)
  let y := pinnedHistoryLink p q (j.succ,e)
  have reverse (u v : SUtwo.El) : SUtwo.price (v*u⁻¹) = SUtwo.price (u*v⁻¹) := by
    rw [← SUtwo.price_inv (v*u⁻¹),mul_inv_rev,inv_inv]
  have shape : pinnedPlaquetteCrossing p q j e =
      -(SUtwo.price (x.1*y.1⁻¹)+SUtwo.price (x.2*y.2⁻¹)-
        SUtwo.price (x.2*y.1⁻¹)-SUtwo.price (x.1*y.2⁻¹)) := by
    unfold pinnedPlaquetteCrossing
    change SUtwo.price (x.1*y.2⁻¹)+SUtwo.price (x.2*y.1⁻¹) - _ = _
    ring
  have base := wilson_two_arc_exchange_weighted_bound x.1 x.2 y.1 y.2 ρ0
  have other := wilson_two_arc_exchange_weighted_bound y.1 y.2 x.1 x.2 ρ0
  rw [reverse x.1 y.1,reverse x.2 y.2,reverse x.1 y.2,reverse x.2 y.1] at other
  rw [norm_sub_rev] at base other
  have abs_shape : charge = |SUtwo.price (x.1*y.1⁻¹)+SUtwo.price (x.2*y.2⁻¹)-
      SUtwo.price (x.2*y.1⁻¹)-SUtwo.price (x.1*y.2⁻¹)| := by
    unfold charge
    rw [shape,abs_neg]
  rw [abs_shape]
  constructor
  · change _ ≤ (1+ρ⁻¹)*‖(Orient.lift x.2 : ℍ[ℝ])-Orient.lift x.1‖^2 + _
    unfold price pinnedPairPlaquettePrice
    change _ ≤ _ + ρ*(SUtwo.price (x.1*y.1⁻¹)+SUtwo.price (x.2*y.2⁻¹))
    exact base
  · change _ ≤ (1+ρ⁻¹)*‖(Orient.lift y.2 : ℍ[ℝ])-Orient.lift y.1‖^2 + _
    unfold price pinnedPairPlaquettePrice
    change _ ≤ _ + ρ*(SUtwo.price (x.1*y.1⁻¹)+SUtwo.price (x.2*y.2⁻¹))
    have eq : SUtwo.price (x.1*y.1⁻¹)+SUtwo.price (x.2*y.2⁻¹)-
        SUtwo.price (x.2*y.1⁻¹)-SUtwo.price (x.1*y.2⁻¹) =
        SUtwo.price (x.1*y.1⁻¹)+SUtwo.price (x.2*y.2⁻¹)-
        SUtwo.price (x.1*y.2⁻¹)-SUtwo.price (x.2*y.1⁻¹) := by ring
    rw [eq]
    exact other

/-- The coefficient of the plaquette price in the native history
action. Each row has two spatial half actions and one temporal action. -/
def pinnedInteractionWeight (β : ℝ) : PinnedInteraction N a n → ℝ
  | .inl _ => 0
  | .inr (_,.inl _) => β
  | .inr (_,.inr _) => β/2

/-- The direct entry of a plaquette's two-channel packet is its
original Wilson energy with the native half-weight convention. -/
theorem pinned_direct_log_factor_eq_energy (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (i : PinnedInteraction N a n)
    (live : i ≠ .inl ()) :
    Real.log (pinnedPairFactor β p q i (fun _ => false)) =
      -(pinnedInteractionWeight β i*pinnedPairPlaquettePrice p q i) := by
  rcases i with u|⟨j,e|f|f⟩
  · cases u
    exact (live rfl).elim
  · simp only [pinnedPairFactor,pinnedReplicaFactor,Bool.not_false,← Real.exp_add,Real.log_exp,
      pinnedInteractionWeight,pinnedPairPlaquettePrice,pinnedColoredLeaf,Bool.false_eq_true,if_false,
      if_true]
    ring
  · simp only [pinnedPairFactor,pinnedReplicaFactor,Bool.not_false,← Real.exp_add,Real.log_exp,
      pinnedInteractionWeight,pinnedPairPlaquettePrice]
    ring
  · simp only [pinnedPairFactor,pinnedReplicaFactor,Bool.not_false,← Real.exp_add,Real.log_exp,
      pinnedInteractionWeight,pinnedPairPlaquettePrice]
    ring

theorem pinned_interaction_weight_nonneg {β : ℝ} (hβ : 0 ≤ β) (i : PinnedInteraction N a n) :
    0 ≤ pinnedInteractionWeight β i := by
  rcases i with _ | ⟨_,_|_⟩ <;> simp [pinnedInteractionWeight,hβ,div_nonneg hβ two_pos.le]

set_option maxHeartbeats 1000000 in
/-- The native action at a crossing is paid by the held occurrence
chords and the original plaquette energy. The held slots can have any
pattern around the spatial face. -/
theorem pinned_crossing_held_action_bound {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (R : Finset (PinnedLink N a n)) (i : PinnedInteraction N a n)
    (cross : i ∈ pinnedCutInteractions R) (nonvacuum : i ≠ .inl ()) :
    let w := pinnedInteractionWeight β i
    let D := pinnedInteractionMemberSum (fun v => if v ∈ R then pinnedExchangeChord p q v else 0) i
    |pinnedInteractionLogCharge β p q R i| ≤
      (1+ρ⁻¹)*(w*D^2)+ρ*(w*pinnedPairPlaquettePrice p q i) := by
  classical
  have spatial (t : Fin (N+1)) (f : SmallFace a n) :
      let D := ∑ k : Fin 4, if (t,smallFaceMember f k) ∈ R then
        pinnedExchangeChord p q (t,smallFaceMember f k) else 0
      |pinnedSpatialPairAction p q R t f| ≤
        (1+ρ⁻¹)*D^2 + ρ * (SUtwo.price (smallLoop a (pinnedColoredLeaf p q (fun _ => false) t) f) +
          SUtwo.price (smallLoop a (pinnedColoredLeaf p q (fun _ => true) t) f)) := by
    intro D
    let B : Finset (Tile a n) := Finset.univ.filter fun e => (t,e) ∈ R
    let X := pinnedColoredLeaf p q (fun _ => false) t
    let Y := pinnedColoredLeaf p q (fun _ => true) t
    let U := fun e => if e ∈ B then Y e else X e
    let V := fun e => if e ∈ B then X e else Y e
    let action := SUtwo.price (smallLoop a X f) + SUtwo.price (smallLoop a Y f) -
      SUtwo.price (smallLoop a U f) - SUtwo.price (smallLoop a V f)
    have e : pinnedSpatialPairAction p q R t f = -action :=
      pinned_spatial_pair_action_eq_exchange p q R t f
    rw [e,abs_neg]
    let d (e : Tile a n) := ‖(Orient.lift (Y e) : ℍ[ℝ])-Orient.lift (X e)‖
    have eqB (e : Tile a n) : e ∈ B ↔ (t,e) ∈ R := by simp [B]
    have eqD (e : Tile a n) : d e = pinnedExchangeChord p q (t,e) := rfl
    have m : |action| ≤
        (1+ρ⁻¹)*(∑ k : Fin 4, if smallFaceMember f k ∈ B then d (smallFaceMember f k) else 0)^2 +
          ρ*(SUtwo.price (smallLoop a X f)+SUtwo.price (smallLoop a Y f)) :=
      small_face_exchange_held_weighted_bound B X Y f hρ
    simp_rw [eqB,eqD] at m
    exact m
  intro w D
  rcases i with i | ⟨j,e|f|f⟩
  · cases i
    exact (nonvacuum rfl).elim
  · let I : PinnedInteraction N a n := .inr (j,.inl e)
    let C := pinnedPairPlaquettePrice p q I
    change |pinnedInteractionLogCharge β p q R I| ≤ (1+ρ⁻¹)*(β*D^2)+ρ*(β*C)
    have C0 : 0 ≤ C := add_nonneg (SUtwo.price_range _).1 (SUtwo.price_range _).1
    rcases pinned_temporal_log_charge_cases β p q R j e with h|h
    · rw [h,abs_zero]
      positivity
    rw [h,abs_mul,abs_of_nonneg hβ]
    obtain ⟨_,⟨v,hv,vm⟩,⟨u,hu,um⟩⟩ := Finset.mem_filter.mp cross
    have ends (z : PinnedLink N a n) (hz : z ∈ pinnedInteractionSupport I) :
        z = (j.castSucc,e) ∨ z = (j.succ,e) := by
      simpa [I,pinnedInteractionSupport] using hz
    rcases ends v hv with rfl|rfl
    · have other : (j.succ,e) ∉ R := by
        rcases ends u hu with rfl|rfl
        · exact (um vm).elim
        · exact um
      have eq : D = pinnedExchangeChord p q (j.castSucc,e) := by
        simp only [D,pinnedInteractionMemberSum,if_pos vm,if_neg other,add_zero]
      rw [eq]
      have b := mul_le_mul_of_nonneg_left (pinned_temporal_single_held_crossing p q j e hρ).1 hβ
      exact b.trans_eq (by ring)
    · have other : (j.castSucc,e) ∉ R := by
        rcases ends u hu with rfl|rfl
        · exact um
        · exact (um vm).elim
      have eq : D = pinnedExchangeChord p q (j.succ,e) := by
        simp only [D,pinnedInteractionMemberSum,if_neg other,if_pos vm,zero_add]
      rw [eq]
      have b := mul_le_mul_of_nonneg_left (pinned_temporal_single_held_crossing p q j e hρ).2 hβ
      exact b.trans_eq (by ring)
  · rw [pinned_spatial_log_charge_left,abs_mul,abs_of_nonneg (by positivity : 0 ≤ β/2)]
    have b := mul_le_mul_of_nonneg_left (spatial j.castSucc f) (by positivity : 0 ≤ β/2)
    refine b.trans_eq ?_
    dsimp only [D,w,pinnedInteractionWeight,pinnedInteractionMemberSum,pinnedPairPlaquettePrice]
    ring
  · rw [pinned_spatial_log_charge_right,abs_mul,abs_of_nonneg (by positivity : 0 ≤ β/2)]
    have b := mul_le_mul_of_nonneg_left (spatial j.succ f) (by positivity : 0 ≤ β/2)
    refine b.trans_eq ?_
    dsimp only [D,w,pinnedInteractionWeight,pinnedInteractionMemberSum,pinnedPairPlaquettePrice]
    ring

set_option maxHeartbeats 1000000 in
/-- A cut with one held occurrence on every crossing spatial face is
paid entirely by squared discrepancies on the held collar and the
original two plaquette prices. Every temporal crossing already has
one held occurrence. The free-link gauges require no estimates. -/
theorem pinned_contour_action_le_weighted_held_squares_and_curvature {β ρ : ℝ} (hβ : 0 ≤ β) (ρ0 : 0 < ρ)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (R : Finset (PinnedLink N a n))
    (vacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R)
    (left : ∀ j f, (.inr (j,.inr (.inl f))) ∈ pinnedCutInteractions R →
      ∃ i : Fin 4, ∀ k : Fin 4, (j.castSucc,smallFaceMember f k) ∈ R ↔ k = i)
    (right : ∀ j f, (.inr (j,.inr (.inr f))) ∈ pinnedCutInteractions R →
      ∃ i : Fin 4, ∀ k : Fin 4, (j.succ,smallFaceMember f k) ∈ R ↔ k = i) :
    |pinnedContourLogAction β p q R| ≤
      pinnedContourMemberSum R (fun v => if v ∈ R then ((1+ρ⁻¹)*β)*(pinnedExchangeChord p q v)^2 else 0) +
        (β*ρ) * ∑ k ∈ pinnedCutInteractions R, pinnedPairPlaquettePrice p q k := by
  classical
  let cost := fun v => if v ∈ R then ((1+ρ⁻¹)*β)*(pinnedExchangeChord p q v)^2 else 0
  have c0 (v) : 0 ≤ cost v := by
    unfold cost
    split_ifs <;> positivity
  have paid (t : Fin (N+1)) (f : SmallFace a n) (i : Fin 4)
      (held : ∀ k : Fin 4, (t,smallFaceMember f k) ∈ R ↔ k = i) :
      (β/2)*|pinnedSpatialPairAction p q R t f| ≤
        (∑ k : Fin 4,cost (t,smallFaceMember f k)) +
        (β*ρ)*(SUtwo.price (smallLoop a (pinnedColoredLeaf p q (fun _ => false) t) f)+
          SUtwo.price (smallLoop a (pinnedColoredLeaf p q (fun _ => true) t) f)) := by
    have mem := (held i).2 rfl
    have slot := Finset.single_le_sum (f := fun k : Fin 4 => cost (t,smallFaceMember f k))
      (fun k _ => c0 (t,smallFaceMember f k)) (Finset.mem_univ i)
    simp only [cost,if_pos mem] at slot
    have C := pinned_spatial_pair_action_single_held p q R t f i held ρ0
    have cap := mul_le_mul_of_nonneg_left C (div_nonneg hβ (by norm_num : (0:ℝ) ≤ 2))
    have a0 := (SUtwo.price_range (smallLoop a (pinnedColoredLeaf p q (fun _ => false) t) f)).1
    have b0 := (SUtwo.price_range (smallLoop a (pinnedColoredLeaf p q (fun _ => true) t) f)).1
    nlinarith only [slot,cap,mul_nonneg (mul_nonneg hβ ρ0.le) a0,
      mul_nonneg (mul_nonneg hβ ρ0.le) b0,
      mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 1+ρ⁻¹) hβ) (sq_nonneg (pinnedExchangeChord p q (t,smallFaceMember f i)))]
  change |pinnedContourLogAction β p q R| ≤ pinnedContourMemberSum R cost + _
  unfold pinnedContourLogAction pinnedContourMemberSum
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rcases k with u | ⟨j,e|f|f⟩
  · cases u
    exact (vacuum hk).elim
  · let I : PinnedInteraction N a n := .inr (j,.inl e)
    let C := pinnedPairPlaquettePrice p q I
    change |pinnedInteractionLogCharge β p q R I| ≤ cost (j.castSucc,e)+cost (j.succ,e)+(β*ρ)*C
    have C0 : 0 ≤ C := add_nonneg (SUtwo.price_range _).1 (SUtwo.price_range _).1
    rcases pinned_temporal_log_charge_cases β p q R j e with h|h
    · rw [h,abs_zero]
      exact add_nonneg (add_nonneg (c0 _) (c0 _)) (mul_nonneg (mul_nonneg hβ ρ0.le) C0)
    rw [h,abs_mul,abs_of_nonneg hβ]
    have hit := (Finset.mem_filter.mp hk).2.1
    obtain ⟨v,hv,vm⟩ := hit
    rcases (show v = (j.castSucc,e) ∨ v = (j.succ,e) by
        simpa [I,pinnedInteractionSupport] using hv) with rfl|rfl
    · have B := (pinned_temporal_single_held_crossing p q j e ρ0).1
      exact (mul_le_mul_of_nonneg_left B hβ).trans (by simp only [cost,if_pos vm]; nlinarith only [c0 (j.succ,e)])
    · have B := (pinned_temporal_single_held_crossing p q j e ρ0).2
      exact (mul_le_mul_of_nonneg_left B hβ).trans (by simp only [cost,if_pos vm]; nlinarith only [c0 (j.castSucc,e)])
  · obtain ⟨i,hi⟩ := left j f hk
    rw [pinned_spatial_log_charge_left,abs_mul,abs_of_nonneg (div_nonneg hβ (by norm_num))]
    exact paid j.castSucc f i hi
  · obtain ⟨i,hi⟩ := right j f hk
    rw [pinned_spatial_log_charge_right,abs_mul,abs_of_nonneg (div_nonneg hβ (by norm_num))]
    exact paid j.succ f i hi

/-- Hold the links with both endpoints in the spatial coordinate box
at times in the chosen window. Coordinate sets may cross the torus seam. -/
def pinnedBoxRegion (times : Finset (Fin (N+1))) (box : Flat a → Finset (Per n)) :
    Finset (PinnedLink N a n) :=
  Finset.univ.filter fun v => v.1 ∈ times ∧
    (∀ d, v.2.1 d ∈ box d) ∧ (∀ d, forward a v.2.1 v.2.2 d ∈ box d)

private theorem box_corners_of_two_members (H : Fin 4 → Prop)
    (T A B C D : Prop) (d₀ : A → D → B ∧ C) (d₁ : B → C → A ∧ D)
    (e₀ : H 0 ↔ T ∧ A ∧ B) (e₁ : H 1 ↔ T ∧ B ∧ D)
    (e₂ : H 2 ↔ T ∧ C ∧ D) (e₃ : H 3 ↔ T ∧ A ∧ C)
    (i k : Fin 4) (hne : k ≠ i) (hi : H i) (hk : H k) : ∀ s : Fin 4, H s := by
  have four (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by have := j.isLt; omega
    rcases h with h|h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  let Full := T ∧ A ∧ B ∧ C ∧ D
  have fromAD (ht : T) (ha : A) (hd : D) : Full :=
    ⟨ht,ha,(d₀ ha hd).1,(d₀ ha hd).2,hd⟩
  have fromBC (ht : T) (hb : B) (hc : C) : Full :=
    ⟨ht,(d₁ hb hc).1,hb,hc,(d₁ hb hc).2⟩
  have h01 (p : H 0) (q : H 1) : Full :=
    fromAD (e₀.mp p).1 (e₀.mp p).2.1 (e₁.mp q).2.2
  have h02 (p : H 0) (q : H 2) : Full :=
    fromAD (e₀.mp p).1 (e₀.mp p).2.1 (e₂.mp q).2.2
  have h03 (p : H 0) (q : H 3) : Full :=
    fromBC (e₀.mp p).1 (e₀.mp p).2.2 (e₃.mp q).2.2
  have h12 (p : H 1) (q : H 2) : Full :=
    fromBC (e₁.mp p).1 (e₁.mp p).2.1 (e₂.mp q).2.1
  have h13 (p : H 1) (q : H 3) : Full :=
    fromAD (e₁.mp p).1 (e₃.mp q).2.1 (e₁.mp p).2.2
  have h23 (p : H 2) (q : H 3) : Full :=
    fromAD (e₂.mp p).1 (e₃.mp q).2.1 (e₂.mp p).2.2
  have complete : Full := by
    rcases four i with rfl|rfl|rfl|rfl
    · rcases four k with rfl|rfl|rfl|rfl
      · exact (hne rfl).elim
      · exact h01 hi hk
      · exact h02 hi hk
      · exact h03 hi hk
    · rcases four k with rfl|rfl|rfl|rfl
      · exact h01 hk hi
      · exact (hne rfl).elim
      · exact h12 hi hk
      · exact h13 hi hk
    · rcases four k with rfl|rfl|rfl|rfl
      · exact h02 hk hi
      · exact h12 hk hi
      · exact (hne rfl).elim
      · exact h23 hi hk
    · rcases four k with rfl|rfl|rfl|rfl
      · exact h03 hk hi
      · exact h13 hk hi
      · exact h23 hk hi
      · exact (hne rfl).elim
  obtain ⟨ht,ha,hb,hc,hd⟩ := complete
  intro s
  rcases four s with rfl|rfl|rfl|rfl
  · exact e₀.mpr ⟨ht,ha,hb⟩
  · exact e₁.mpr ⟨ht,hb,hd⟩
  · exact e₂.mpr ⟨ht,hc,hd⟩
  · exact e₃.mpr ⟨ht,ha,hc⟩

set_option maxHeartbeats 900000 in
private theorem pinned_box_straddling_face (times : Finset (Fin (N+1)))
    (box : Flat a → Finset (Per n)) (t : Fin (N+1)) (f : SmallFace a n)
    (touch : ∃ v ∈ (pinnedFaceLinks f).image (fun e => (t,e)), v ∈ pinnedBoxRegion times box)
    (miss : ∃ v ∈ (pinnedFaceLinks f).image (fun e => (t,e)), v ∉ pinnedBoxRegion times box) :
    ∃ i : Fin 4, ∀ k : Fin 4, (t,smallFaceMember f k) ∈ pinnedBoxRegion times box ↔ k = i := by
  classical
  let R : Finset (PinnedLink N a n) := pinnedBoxRegion times box
  let x := f.1
  let b := f.2.val.1
  let c := f.2.val.2
  have bc : b ≠ c := fun h => (ne_of_lt f.2.property) (congrArg Subtype.val h)
  let B := forward a x b
  let C := forward a x c
  let z := forward a B c
  have comm : forward a C b = z := by
    unfold C z B forward
    rw [add_right_comm]
  let inBox (u : Row a n) := ∀ d, u d ∈ box d
  have diag₁ : inBox x → inBox z → inBox B ∧ inBox C := by
    intro h₀ h₁
    constructor <;> intro d
    · by_cases db : d = b
      · subst d
        simpa [z,forward,Pi.single_apply,Ne.symm bc] using h₁ b
      · simpa [B,forward,Pi.single_apply,Ne.symm db] using h₀ d
    · by_cases dc : d = c
      · subst d
        rw [← comm] at h₁
        simpa [forward,Pi.single_apply,bc] using h₁ c
      · simpa [C,forward,Pi.single_apply,Ne.symm dc] using h₀ d
  have diag₂ : inBox B → inBox C → inBox x ∧ inBox z := by
    intro h₀ h₁
    constructor <;> intro d
    · by_cases db : d = b
      · subst d
        simpa [C,forward,Pi.single_apply,Ne.symm bc] using h₁ b
      · simpa [B,forward,Pi.single_apply,Ne.symm db] using h₀ d
    · by_cases dc : d = c
      · subst d
        rw [← comm]
        simpa [forward,Pi.single_apply,bc] using h₁ c
      · simpa [z,forward,Pi.single_apply,Ne.symm dc] using h₀ d
  let H (k : Fin 4) := (t,smallFaceMember f k) ∈ R
  have E₀ : H 0 ↔ t ∈ times ∧ inBox x ∧ inBox B := by simp [H,R,pinnedBoxRegion,smallFaceMember,inBox,x,b,B]
  have E₁ : H 1 ↔ t ∈ times ∧ inBox B ∧ inBox z := by simp [H,R,pinnedBoxRegion,smallFaceMember,inBox,x,b,c,B,z]
  have E₂ : H 2 ↔ t ∈ times ∧ inBox C ∧ inBox z := by
    simp [H,R,pinnedBoxRegion,smallFaceMember,inBox,x,b,c,C,← comm]
  have E₃ : H 3 ↔ t ∈ times ∧ inBox x ∧ inBox C := by simp [H,R,pinnedBoxRegion,smallFaceMember,inBox,x,c,C]
  have occurs {v : PinnedLink N a n} (hv : v ∈ (pinnedFaceLinks f).image (fun e => (t,e))) :
      ∃ i : Fin 4, v = (t,smallFaceMember f i) := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    simp only [pinnedFaceLinks,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  obtain ⟨u,hu,inside⟩ := touch
  obtain ⟨i,rfl⟩ := occurs hu
  obtain ⟨v,hv,outside⟩ := miss
  obtain ⟨o,rfl⟩ := occurs hv
  change H i at inside
  change ¬ H o at outside
  have all (k : Fin 4) (ne : k ≠ i) (inside' : H k) : ∀ s : Fin 4, H s :=
    box_corners_of_two_members H _ _ _ _ _ diag₁ diag₂ E₀ E₁ E₂ E₃ i k ne inside inside'
  refine ⟨i,fun k => ⟨?_,fun h => h.symm ▸ inside⟩⟩
  intro hk
  by_contra ne
  exact outside (all k ne hk o)

/-- A crossing of the native box has one held link. Its signed
action is bounded using that occurrence, with an independently
chosen balance of held discrepancy and exterior curvature. -/
theorem pinned_box_crossing_held_link (times : Finset (Fin (N+1)))
    (box : Flat a → Finset (Per n)) (buffer : Fin.last N ∉ times)
    (i : PinnedInteraction N a n) (hi : i ∈ pinnedCutInteractions (pinnedBoxRegion times box)) :
    let R := pinnedBoxRegion times box
    ∃ v ∈ pinnedInteractionSupport i, v ∈ R ∧
      (∀ u ∈ pinnedInteractionSupport i, u ∈ R → u = v) ∧
      ∀ (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
        (β ρ : ℝ), 0 ≤ β → 0 < ρ →
        |pinnedInteractionLogCharge β p q R i| ≤
          (1+ρ⁻¹)*(β*(pinnedExchangeChord p q v)^2) + ρ*(β*pinnedPairPlaquettePrice p q i) := by
  classical
  intro R
  have touch := (Finset.mem_filter.mp hi).2.1
  have miss := (Finset.mem_filter.mp hi).2.2
  have spatial (s : Fin (N+1)) (f : SmallFace a n)
      (touch : ∃ v ∈ (pinnedFaceLinks f).image (fun e => (s,e)), v ∈ R)
      (miss : ∃ v ∈ (pinnedFaceLinks f).image (fun e => (s,e)), v ∉ R) :
      ∃ r : Fin 4, (s,smallFaceMember f r) ∈ (pinnedFaceLinks f).image (fun e => (s,e)) ∧
        (s,smallFaceMember f r) ∈ R ∧
        (∀ u ∈ (pinnedFaceLinks f).image (fun e => (s,e)), u ∈ R → u = (s,smallFaceMember f r)) ∧
        ∀ (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
          (β ρ : ℝ), 0 ≤ β → 0 < ρ →
          (β/2)*|pinnedSpatialPairAction p q R s f| ≤
            (1+ρ⁻¹)*(β*(pinnedExchangeChord p q (s,smallFaceMember f r))^2)+
            ρ*(β*(SUtwo.price (smallLoop a (pinnedColoredLeaf p q (fun _ => false) s) f)+
              SUtwo.price (smallLoop a (pinnedColoredLeaf p q (fun _ => true) s) f))) := by
    obtain ⟨r,hr⟩ := pinned_box_straddling_face times box s f touch miss
    refine ⟨r,Finset.mem_image.mpr ⟨_,pinned_small_face_member_in_links f r,rfl⟩,(hr r).2 rfl,?_,?_⟩
    · intro u hu huR
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hu
      have slot : ∃ j : Fin 4, e = smallFaceMember f j := by
        simp only [pinnedFaceLinks,Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl|rfl|rfl|rfl
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
        · exact ⟨2,rfl⟩
        · exact ⟨3,rfl⟩
      obtain ⟨j,rfl⟩ := slot
      rw [(hr j).1 huR]
    · intro p q β ρ hβ hρ
      have h := pinned_spatial_pair_action_single_held p q R s f r hr hρ
      have cap := mul_le_mul_of_nonneg_left h (div_nonneg hβ (by norm_num : (0:ℝ) ≤ 2))
      have p0 :=
        add_nonneg (SUtwo.price_range (smallLoop a (pinnedColoredLeaf p q (fun _ => false) s) f)).1
          (SUtwo.price_range (smallLoop a (pinnedColoredLeaf p q (fun _ => true) s) f)).1
      have e0 := mul_nonneg (mul_nonneg hρ.le hβ) p0
      have h0 := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 1+ρ⁻¹) hβ)
        (sq_nonneg (pinnedExchangeChord p q (s,smallFaceMember f r)))
      nlinarith only [cap,e0,h0]
  rcases i with u | ⟨j,e|f|f⟩
  · cases u
    obtain ⟨v,hv,hR⟩ := touch
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hv
    exact (buffer (Finset.mem_filter.mp hR).2.1).elim
  · let i : PinnedInteraction N a n := .inr (j,.inl e)
    let u : PinnedLink N a n := (j.castSucc,e)
    let v : PinnedLink N a n := (j.succ,e)
    have slots (x : PinnedLink N a n) : x ∈ pinnedInteractionSupport i ↔ x = u ∨ x = v := by
      simp [i,pinnedInteractionSupport,u,v]
    obtain ⟨x,hx,hR⟩ := touch
    obtain ⟨y,hy,free⟩ := miss
    have unique (z : PinnedLink N a n) (hz : z ∈ pinnedInteractionSupport i) (mem : z ∈ R) : z = x := by
      rcases (slots x).1 hx with ex|ex <;> rcases (slots z).1 hz with ez|ez
      · exact ez.trans ex.symm
      · rcases (slots y).1 hy with ey|ey
        · exact (free (ey.trans ex.symm ▸ hR)).elim
        · exact (free (ey.trans ez.symm ▸ mem)).elim
      · rcases (slots y).1 hy with ey|ey
        · exact (free (ey.trans ez.symm ▸ mem)).elim
        · exact (free (ey.trans ex.symm ▸ hR)).elim
      · exact ez.trans ex.symm
    refine ⟨x,hx,hR,unique,fun p q β ρ hβ hρ => ?_⟩
    rcases pinned_temporal_log_charge_cases β p q R j e with zero|cross
    · rw [zero,abs_zero]
      have C0 : 0 ≤ pinnedPairPlaquettePrice p q i :=
        add_nonneg (SUtwo.price_range _).1 (SUtwo.price_range _).1
      exact add_nonneg (by positivity) (mul_nonneg hρ.le (mul_nonneg hβ C0))
    · rw [cross,abs_mul,abs_of_nonneg hβ]
      have both := pinned_temporal_single_held_crossing p q j e hρ
      rcases (slots x).1 hx with eq|eq
      · rw [eq]
        exact (mul_le_mul_of_nonneg_left both.1 hβ).trans_eq (by ring)
      · rw [eq]
        exact (mul_le_mul_of_nonneg_left both.2 hβ).trans_eq (by ring)
  · obtain ⟨r,hs,hR,unique,bound⟩ := spatial j.castSucc f touch miss
    refine ⟨(j.castSucc,smallFaceMember f r),hs,hR,unique,?_⟩
    intro p q β ρ hβ hρ
    rw [pinned_spatial_log_charge_left,abs_mul,abs_of_nonneg (div_nonneg hβ (by norm_num))]
    exact bound p q β ρ hβ hρ
  · obtain ⟨r,hs,hR,unique,bound⟩ := spatial j.succ f touch miss
    refine ⟨(j.succ,smallFaceMember f r),hs,hR,unique,?_⟩
    intro p q β ρ hβ hρ
    rw [pinned_spatial_log_charge_right,abs_mul,abs_of_nonneg (div_nonneg hβ (by norm_num))]
    exact bound p q β ρ hβ hρ

/-- A charge is continuous in the unexchanged history with the
particular interaction and contour held fixed. -/
theorem pinned_interaction_joint_log_charge_continuous {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (i : PinnedInteraction N a n) :
    Continuous (fun w : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) =>
      pinnedInteractionLogCharge β w.1 w.2 R i) := by
  unfold pinnedInteractionLogCharge
  exact ((pinnedPairFactor_joint_continuous hβ i (fun _ => false)).log
    (fun w => (pinnedPairFactor_pos hβ w.1 w.2 i _).ne')).sub
    ((pinnedPairFactor_joint_continuous hβ i (Foundations.Spectral.ReplicaCluster.flip R (fun _ => false))).log
      (fun w => (pinnedPairFactor_pos hβ w.1 w.2 i _).ne'))

/-- For a box the one-held-face condition follows from the geometry.
The bound therefore applies to its entire variable lattice cut. -/
theorem pinned_box_contour_action_le_weighted_held_squares_and_curvature {β ρ : ℝ} (hβ : 0 ≤ β) (ρ0 : 0 < ρ)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (times : Finset (Fin (N+1))) (box : Flat a → Finset (Per n))
    (vacuum : Fin.last N ∉ times) :
    let R := pinnedBoxRegion times box
    |pinnedContourLogAction β p q R| ≤
      pinnedContourMemberSum R (fun v => if v ∈ R then ((1+ρ⁻¹)*β)*(pinnedExchangeChord p q v)^2 else 0) +
        (β*ρ) * ∑ k ∈ pinnedCutInteractions R, pinnedPairPlaquettePrice p q k := by
  classical
  intro R
  apply pinned_contour_action_le_weighted_held_squares_and_curvature hβ ρ0 p q R
  · intro h
    obtain ⟨v,hv,vm⟩ := (Finset.mem_filter.mp h).2.1
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    exact vacuum (Finset.mem_filter.mp vm).2.1
  · intro j f hj
    exact pinned_box_straddling_face times box j.castSucc f
      (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2
  · intro j f hj
    exact pinned_box_straddling_face times box j.succ f
      (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2

/-- For a box the one-held-face condition follows from the geometry.
The bound therefore applies to its entire variable lattice cut. -/
theorem pinned_box_contour_action_le_held_squares_and_curvature {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (times : Finset (Fin (N+1))) (box : Flat a → Finset (Per n))
    (vacuum : Fin.last N ∉ times) :
    let R := pinnedBoxRegion times box
    |pinnedContourLogAction β p q R| ≤
      pinnedContourMemberSum R (fun v => if v ∈ R then 2*β*(pinnedExchangeChord p q v)^2 else 0) +
        β * ∑ k ∈ pinnedCutInteractions R, pinnedPairPlaquettePrice p q k := by
  simpa [one_add_one_eq_two] using pinned_box_contour_action_le_weighted_held_squares_and_curvature
    (ρ := 1) hβ zero_lt_one p q times box vacuum

private theorem pinned_spatial_crossing_budget_le_link_squares
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (R : Finset (PinnedLink N a n)) (t : Fin (N+1)) (f : SmallFace a n) :
    pinnedSpatialCrossingBudget p q R t f ≤
      ∑ j : Fin 4, (pinnedExchangeChord p q (t,smallFaceMember f j))^2 := by
  let c := fun j : Fin 4 => pinnedExchangeChord p q (t,smallFaceMember f j)
  let l := ∑ j : Fin 4, if (t,smallFaceMember f j) ∈ R then c j else 0
  let r := ∑ j : Fin 4, if (t,smallFaceMember f j) ∈ R then 0 else c j
  have split : l+r = ∑ j, c j := by
    unfold l r
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  have square : (∑ j : Fin 4, c j)^2 ≤ 4*∑ j, (c j)^2 := by
    simpa [Fintype.card_fin] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := c)
  change l*r ≤ ∑ j, (c j)^2
  rw [← split] at square
  nlinarith only [square,sq_nonneg (l-r)]

/-- Every straddling plaquette is paid by the link estimates on its own
support. The proof keeps occurrence multiplicities and introduces no
factor proportional to the entire contour cardinality. -/
theorem pinned_contour_thermal_budget_from_member_bounds {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (R : Finset (PinnedLink N a n))
    (vacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R)
    (cost : PinnedLink N a n → ℝ)
    (pay : ∀ k ∈ pinnedCutInteractions R, ∀ v ∈ pinnedInteractionSupport k,
      β * ‖(Orient.lift (pinnedHistoryLink p q v).1 : ℍ[ℝ]) -
        Orient.lift (pinnedHistoryLink p q v).2‖^2 ≤ cost v) :
    pinnedContourThermalBudget β p q R ≤ pinnedContourMemberSum R cost/2 := by
  classical
  unfold pinnedContourThermalBudget pinnedContourMemberSum
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro k hk
  have chord (v) (hv : v ∈ pinnedInteractionSupport k) :
      β * pinnedExchangeChord p q v ^ 2 ≤ cost v := by
    unfold pinnedExchangeChord
    rw [norm_sub_rev]
    exact pay k hk v hv
  rcases k with v | ⟨j,e|f|f⟩
  · cases v
    exact False.elim (vacuum hk)
  · have p₁ := chord (j.castSucc,e) (by simp [pinnedInteractionSupport])
    have p₂ := chord (j.succ,e) (by simp [pinnedInteractionSupport])
    let x := pinnedExchangeChord p q (j.castSucc,e)
    let y := pinnedExchangeChord p q (j.succ,e)
    have a := mul_le_mul_of_nonneg_left
      (show 2*(x*y) ≤ x^2 + y^2 by nlinarith only [sq_nonneg (x-y)]) hβ
    change β*(x*y) ≤ (cost (j.castSucc,e)+cost (j.succ,e))/2
    change β*x^2 ≤ _ at p₁
    change β*y^2 ≤ _ at p₂
    nlinarith only [a,p₁,p₂]
  · change (β/2)*pinnedSpatialCrossingBudget p q R j.castSucc f ≤ _
    have b := mul_le_mul_of_nonneg_left
      (pinned_spatial_crossing_budget_le_link_squares p q R j.castSucc f) (div_nonneg hβ two_pos.le)
    have h := Finset.sum_le_sum fun m (_ : m ∈ (Finset.univ : Finset (Fin 4))) =>
      chord (j.castSucc,smallFaceMember f m) (Finset.mem_image.mpr
        ⟨_,pinned_small_face_member_in_links f m,rfl⟩)
    rw [← Finset.mul_sum] at h
    exact b.trans (by dsimp only [pinnedInteractionMemberSum]; linarith only [h])
  · change (β/2)*pinnedSpatialCrossingBudget p q R j.succ f ≤ _
    have b := mul_le_mul_of_nonneg_left
      (pinned_spatial_crossing_budget_le_link_squares p q R j.succ f) (div_nonneg hβ two_pos.le)
    have h := Finset.sum_le_sum fun m (_ : m ∈ (Finset.univ : Finset (Fin 4))) =>
      chord (j.succ,smallFaceMember f m) (Finset.mem_image.mpr
        ⟨_,pinned_small_face_member_in_links f m,rfl⟩)
    rw [← Finset.mul_sum] at h
    exact b.trans (by dsimp only [pinnedInteractionMemberSum]; linarith only [h])


private theorem squared_disagreement_along_path
    (X Y : ℕ → ℍ[ℝ]) (m : ℕ) :
    ‖X m-Y m‖^2 ≤ ((m:ℝ)+1) *
      (‖X 0-Y 0‖^2 + 2*∑ j ∈ Finset.range m,
        (‖X (j+1)-X j‖^2 + ‖Y (j+1)-Y j‖^2)) := by
  let d := fun j => X j-Y j
  let z := fun j => if j = 0 then d 0 else d j-d (j-1)
  have sumZ : (∑ j ∈ Finset.range (m+1), z j) = d m := by
    induction m with
    | zero => simp [z]
    | succ m ih =>
      rw [Finset.sum_range_succ,ih]
      simp [z,add_sub_cancel]
  have increments (j : ℕ) :
      ‖z (j+1)‖^2 ≤ 2*(‖X (j+1)-X j‖^2 + ‖Y (j+1)-Y j‖^2) := by
    let a := ‖X (j+1)-X j‖
    let b := ‖Y (j+1)-Y j‖
    have nh : ‖z (j+1)‖ ≤ a+b := by
      have eq : z (j+1) = (X (j+1)-X j) - (Y (j+1)-Y j) := by
        simp only [z, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, d]
        abel
      rw [eq]
      exact norm_sub_le _ _
    have h := pow_le_pow_left₀ (norm_nonneg _) nh 2
    exact h.trans (by change (a+b)^2 ≤ 2*(a^2+b^2); nlinarith only [sq_nonneg (a-b)])
  have cq := sq_sum_le_card_mul_sum_sq (s := Finset.range (m+1)) (f := fun j => ‖z j‖)
  simp only [Finset.card_range, Nat.cast_add, Nat.cast_one] at cq
  have tz : ‖d m‖^2 ≤ ((m:ℝ)+1)*(∑ j ∈ Finset.range (m+1), ‖z j‖^2) := by
    have tri : ‖d m‖ ≤ ∑ j ∈ Finset.range (m+1), ‖z j‖ := by
      rw [← sumZ]
      exact norm_sum_le _ _
    exact (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans cq
  rw [Finset.sum_range_succ' (f := fun j => ‖z j‖^2)] at tz
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range m) => increments j
  rw [← Finset.mul_sum] at hsum
  refine tz.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa only [z,if_pos rfl,add_comm] using add_le_add_right hsum (‖z 0‖^2)

/-- The shortest direct time path at a given tile has no spatial
segments. It runs in the required direction from the held slice. -/
def pinnedTemporalPath (s t : Fin (N+1)) (k : ℕ) : Fin (N+1) :=
  if s.val ≤ t.val then
    ⟨min (s.val+k) t.val, (Nat.min_le_right ..).trans_lt t.isLt⟩
  else
    ⟨max (s.val-k) t.val, max_lt (lt_of_le_of_lt (Nat.sub_le ..) s.isLt) t.isLt⟩

theorem pinned_temporal_path_zero (s t : Fin (N+1)) : pinnedTemporalPath s t 0 = s := by
  apply Fin.ext
  unfold pinnedTemporalPath
  split_ifs with h
  · simp [min_eq_left h]
  · change max (s.val-0) t.val = s.val
    rw [Nat.sub_zero, max_eq_left (by omega)]

theorem pinned_temporal_path_length (s t : Fin (N+1)) :
    pinnedTemporalPath s t (s.val - t.val + (t.val - s.val)) = t := by
  apply Fin.ext
  unfold pinnedTemporalPath
  split_ifs with h <;> dsimp <;> omega

/-- Before the route ends, each step crosses one temporal plaquette
at the same tile, in one of the two directions. -/
theorem pinned_temporal_path_step (s t : Fin (N+1)) {k : ℕ}
    (hk : k < s.val - t.val + (t.val - s.val)) :
    ∃ j : Fin N,
      (pinnedTemporalPath s t k = j.castSucc ∧ pinnedTemporalPath s t (k+1) = j.succ) ∨
      (pinnedTemporalPath s t k = j.succ ∧ pinnedTemporalPath s t (k+1) = j.castSucc) := by
  unfold pinnedTemporalPath
  by_cases order : s.val ≤ t.val
  · have jN : s.val+k < N := by have ht := t.isLt; omega
    refine ⟨⟨s.val+k,jN⟩,.inl ⟨?_,?_⟩⟩
    all_goals simp only [if_pos order]; apply Fin.ext; dsimp; omega
  · have jN : s.val-(k+1) < N := by have hs := s.isLt; omega
    refine ⟨⟨s.val-(k+1),jN⟩,.inr ⟨?_,?_⟩⟩
    all_goals simp only [if_neg order]; apply Fin.ext; dsimp; omega

private theorem pinned_temporal_link_squared_price (A B : SUtwo.El) :
    ‖(Orient.lift A : ℍ[ℝ]) - Orient.lift B‖^2 = 2*SUtwo.price (A*B⁻¹) := by
  have h := Bridge.price_Φ (Orient.lift (A*B⁻¹))
  rw [Orient.Φ_lift,Orient.lift_mul,Orient.lift_inv] at h
  rw [norm_sub_sq_real,Orient.lift_norm,Orient.lift_norm,Quaternion.inner_def,h]
  ring

/-- The cost of a collar member consists of its held disagreement and
the actual two temporal rows from the held slice to that member.
A backwards path uses the same Wilson plaquette price in reverse. -/
def pinnedTemporalMemberCost (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (s : Fin (N+1)) (v : PinnedLink N a n)
    (anchorCost : Tile a n → ℝ) : ℝ :=
  let m := s.val - v.1.val + (v.1.val - s.val)
  let x := fun k => pinnedHistoryLink p q (pinnedTemporalPath s v.1 k,v.2)
  ((m:ℝ)+1) * (anchorCost v.2 + 4*β*∑ j ∈ Finset.range m,
    (SUtwo.price ((x (j+1)).1 * (x j).1⁻¹) + SUtwo.price ((x (j+1)).2 * (x j).2⁻¹)))

theorem pinned_temporal_member_cost_pays_link {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (s : Fin (N+1)) (v : PinnedLink N a n) (anchorCost : Tile a n → ℝ)
    (held : β * ‖(Orient.lift (pinnedHistoryLink p q (s,v.2)).1 : ℍ[ℝ]) -
      Orient.lift (pinnedHistoryLink p q (s,v.2)).2‖^2 ≤ anchorCost v.2) :
    β * ‖(Orient.lift (pinnedHistoryLink p q v).1 : ℍ[ℝ]) -
      Orient.lift (pinnedHistoryLink p q v).2‖^2 ≤ pinnedTemporalMemberCost β p q s v anchorCost := by
  let m := s.val - v.1.val + (v.1.val - s.val)
  let x := fun k => pinnedHistoryLink p q (pinnedTemporalPath s v.1 k,v.2)
  have a : x 0 = pinnedHistoryLink p q (s,v.2) := by
    unfold x
    rw [pinned_temporal_path_zero]
  have b : x m = pinnedHistoryLink p q v := by
    unfold x m
    rw [pinned_temporal_path_length]
  have weight := squared_disagreement_along_path
    (fun k => (Orient.lift (x k).1 : ℍ[ℝ])) (fun k => (Orient.lift (x k).2 : ℍ[ℝ])) m
  simp only [a,b] at weight
  have step (j : ℕ) :
      ‖(Orient.lift (x (j+1)).1 : ℍ[ℝ]) - Orient.lift (x j).1‖^2 +
        ‖(Orient.lift (x (j+1)).2 : ℍ[ℝ]) - Orient.lift (x j).2‖^2 =
      2*(SUtwo.price ((x (j+1)).1*(x j).1⁻¹) + SUtwo.price ((x (j+1)).2*(x j).2⁻¹)) := by
    rw [pinned_temporal_link_squared_price,pinned_temporal_link_squared_price]
    ring
  simp_rw [step,← Finset.mul_sum] at weight
  have scaled := mul_le_mul_of_nonneg_left weight hβ
  refine scaled.trans ?_
  change _ ≤ ((m:ℝ)+1)*(anchorCost v.2 + 4*β*∑ j ∈ Finset.range m,
    (SUtwo.price ((x (j+1)).1 * (x j).1⁻¹) + SUtwo.price ((x (j+1)).2 * (x j).2⁻¹)))
  calc
    _ = ((m:ℝ)+1)*(β * ‖(Orient.lift (pinnedHistoryLink p q (s,v.2)).1 : ℍ[ℝ]) -
      Orient.lift (pinnedHistoryLink p q (s,v.2)).2‖^2 +
        4*β*∑ j ∈ Finset.range m,
          (SUtwo.price ((x (j+1)).1*(x j).1⁻¹) + SUtwo.price ((x (j+1)).2*(x j).2⁻¹))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add held le_rfl) (by positivity)


/-- On a vacuum-free cut, the held link chords alone pay the interaction
cost. The free member of a temporal plaquette has chord at most two.
For a spatial plaquette, the free members enter only through their
total chord, bounded by twice their number. -/
theorem pinned_contour_thermal_budget_from_held_chords {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (R : Finset (PinnedLink N a n))
    (noVacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R) :
    pinnedContourThermalBudget β p q R ≤
      4 * pinnedContourMemberSum R (fun v => if v ∈ R then
        β * ‖(Orient.lift (pinnedHistoryLink p q v).1 : ℍ[ℝ]) -
          Orient.lift (pinnedHistoryLink p q v).2‖ else 0) := by
  classical
  let c := pinnedExchangeChord p q
  have ch0 (v) : 0 ≤ c v := norm_nonneg _
  have ch2 (v) : c v ≤ 2 := by
    simpa only [c,pinnedExchangeChord,Orient.lift_norm,one_add_one_eq_two] using
      norm_sub_le (Orient.lift (pinnedHistoryLink p q v).2 : ℍ[ℝ])
        (Orient.lift (pinnedHistoryLink p q v).1)
  have eq (v) : ‖(Orient.lift (pinnedHistoryLink p q v).1 : ℍ[ℝ]) -
      Orient.lift (pinnedHistoryLink p q v).2‖ = c v := norm_sub_rev _ _
  simp_rw [eq]
  unfold pinnedContourThermalBudget pinnedContourMemberSum
  rw [Finset.mul_sum]
  have spatial (t : Fin (N+1)) (f : SmallFace a n) :
      (β/2)*pinnedSpatialCrossingBudget p q R t f ≤
        4 * ∑ m : Fin 4, (if (t,smallFaceMember f m) ∈ R then
          β * c (t,smallFaceMember f m) else 0) := by
    let l := ∑ m : Fin 4, if (t,smallFaceMember f m) ∈ R then c (t,smallFaceMember f m) else 0
    let r := ∑ m : Fin 4, if (t,smallFaceMember f m) ∈ R then 0 else c (t,smallFaceMember f m)
    have l0 : 0 ≤ l := Finset.sum_nonneg fun m _ => by
      split_ifs <;> first | exact ch0 _ | exact le_rfl
    have r8 : r ≤ 8 := by
      calc
        _ ≤ ∑ _ : Fin 4, (2:ℝ) := Finset.sum_le_sum fun m _ => by
          split_ifs
          · norm_num
          · exact ch2 _
        _ = _ := by norm_num
    have er : (∑ m : Fin 4, (if (t,smallFaceMember f m) ∈ R then
          β * c (t,smallFaceMember f m) else 0)) = β*l := by
      unfold l
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
    rw [er]
    change (β/2)*(l*r) ≤ _
    have z := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r8 l0)
      (div_nonneg hβ two_pos.le)
    nlinarith only [z]
  apply Finset.sum_le_sum
  intro k hk
  rcases k with v | ⟨j,e|f|f⟩
  · cases v
    exact False.elim (noVacuum hk)
  · let u : PinnedLink N a n := (j.castSucc,e)
    let v : PinnedLink N a n := (j.succ,e)
    obtain ⟨_,⟨l,hl,hlR⟩,_⟩ := Finset.mem_filter.mp hk
    have hv : l = u ∨ l = v := by
      simpa [pinnedInteractionSupport,u,v] using hl
    change β*(c u*c v) ≤
      4*((if u ∈ R then β*c u else 0)+(if v ∈ R then β*c v else 0))
    rcases hv with rfl|rfl
    · rw [if_pos hlR]
      have bound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ch2 v) (ch0 u)) hβ
      by_cases h : v ∈ R
      · rw [if_pos h]
        nlinarith only [bound,mul_nonneg hβ (ch0 u),mul_nonneg hβ (ch0 v)]
      · rw [if_neg h]
        nlinarith only [bound,mul_nonneg hβ (ch0 u)]
    · rw [if_pos hlR]
      have bound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ch2 u) (ch0 v)) hβ
      by_cases h : u ∈ R
      · rw [if_pos h]
        nlinarith only [bound,mul_nonneg hβ (ch0 u),mul_nonneg hβ (ch0 v)]
      · rw [if_neg h]
        nlinarith only [bound,mul_nonneg hβ (ch0 v)]
  · exact spatial j.castSucc f
  · exact spatial j.succ f


/-- Signed attenuation of an exchange, expressed in its native log action. -/
def pinnedSignedContourRatio (x : ℝ) : ℝ :=
  (1 - Real.exp (-x)) / (1 + Real.exp (-x))

theorem pinned_signed_contour_ratio_neg (x : ℝ) :
    pinnedSignedContourRatio (-x) = -pinnedSignedContourRatio x := by
  unfold pinnedSignedContourRatio
  rw [neg_neg,Real.exp_neg]
  have hp := Real.exp_pos x
  have hq : 0 < 1 + (Real.exp x)⁻¹ := by positivity
  field_simp [hp.ne',hq.ne',show (1 : ℝ)+Real.exp x ≠ 0 by positivity]
  ring

theorem abs_pinned_signed_contour_ratio_le (x : ℝ) :
    |pinnedSignedContourRatio x| ≤ 1 - Real.exp (-|x|) := by
  have pos (t : ℝ) (ht : 0 ≤ t) :
      |pinnedSignedContourRatio t| ≤ 1 - Real.exp (-t) := by
    have h : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    have hr := Real.exp_pos (-t)
    unfold pinnedSignedContourRatio
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h) (by positivity)),
      div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) hr.le]
  rcases le_total 0 x with h|h
  · simpa only [abs_of_nonneg h] using pos x h
  · simpa only [abs_of_nonpos h,pinned_signed_contour_ratio_neg,abs_neg] using
      pos (-x) (neg_nonneg.mpr h)

private theorem pinned_signed_contour_ratio_balance (x : ℝ) :
    Real.exp (-x)*(1+pinnedSignedContourRatio x) = 1-pinnedSignedContourRatio x := by
  unfold pinnedSignedContourRatio
  field_simp [show 1+Real.exp (-x) ≠ 0 by positivity]
  ring

private theorem bm_pinned_signed_contour_ratio {P : Type*} [MeasurableSpace P]
    {L : P → ℝ} (h : Measurable L) : BM (fun p => pinnedSignedContourRatio (L p)) := by
  refine ⟨?_,1,fun p => (abs_pinned_signed_contour_ratio_le _).trans (sub_le_self _ (Real.exp_pos _).le)⟩
  unfold pinnedSignedContourRatio
  fun_prop

private theorem pinned_signed_exchange_integral {P : Type*} [MeasurableSpace P] [Nonempty P]
    (μ : Measure P) [IsProbabilityMeasure μ] {T : P → P} (pres : MeasurePreserving T μ μ)
    {d g L : P → ℝ} (db : BM d) (gb : BM g) (Lm : Measurable L)
    (density : ∀ p, d (T p) = Real.exp (-L p)*d p)
    (read : ∀ p, g (T p) = -g p) (action : ∀ p, L (T p) = -L p) :
    (∫ p, d p*g p ∂μ) = ∫ p, d p*g p*pinnedSignedContourRatio (L p) ∂μ := by
  let A := fun p => d p*g p
  let F := fun p => A p - A p*pinnedSignedContourRatio (L p)
  have Ab : BM A := db.mul gb
  have Pb : BM (fun p => A p*pinnedSignedContourRatio (L p)) :=
    Ab.mul (bm_pinned_signed_contour_ratio Lm)
  have Fb : BM F := Ab.sub Pb
  have odd (p) : F (T p) = -F p := by
    dsimp [F,A]
    rw [density,read,action,pinned_signed_contour_ratio_neg]
    have h := pinned_signed_contour_ratio_balance (L p)
    calc
      _ = -(d p*g p)*(Real.exp (-L p)*(1+pinnedSignedContourRatio (L p))) := by ring
      _ = _ := by rw [h]; ring
  have preserve : (∫ p,F (T p) ∂μ) = ∫ p,F p ∂μ := by
    rw [← integral_map pres.measurable.aemeasurable Fb.1.aestronglyMeasurable,pres.map_eq]
  simp_rw [odd,integral_neg] at preserve
  have z : (∫ p,F p ∂μ) = 0 := by linarith only [preserve]
  change (∫ p, A p-A p*pinnedSignedContourRatio (L p) ∂μ) = 0 at z
  rw [integral_sub Ab.int Pb.int] at z
  exact sub_eq_zero.mp z

/-- Exact symmetrization over actual contour exchanges. It uses the
native log actions of the two histories. Each contour exchanges the
terminal read and the other contours preserve its log action. -/
theorem wilson_pinned_signed_contour_product {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n))
    (f : Leaf SUtwo a n → ℝ) (fc : Continuous f)
    (hf : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    {J : Type*} (cuts : Finset J) (R : J → Finset (PinnedLink N a n))
    (safe : ∀ j ∈ cuts, Disjoint (R j) (pinnedDisagreement N p))
    (terminal : ∀ j ∈ cuts, pinnedTerminalStencil N S ⊆ R j)
    (apart : ∀ j ∈ cuts, ∀ k ∈ cuts, j ≠ k →
      Disjoint (pinnedCutInteractions (R j)) (pinnedCutInteractions (R k))) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let g := fun q => f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2
    let d := wilsonHistoryDensity (wilsonDirectPairRow β) p
    (∫ q, d q*g q ∂μ) =
      ∫ q, d q*g q*(∏ j ∈ cuts, pinnedSignedContourRatio (pinnedContourLogAction β p q (R j))) ∂μ := by
  classical
  intro μ g d
  let Q := Fin N → WilsonSlicePair a n
  have vac : IsProbabilityMeasure (trans n SUtwo a) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Tile a n => SUtwo.probHaar))
    infer_instance
  let _ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let L (j : J) (q : Q) := pinnedContourLogAction β p q (R j)
  let w (j : J) (q : Q) := pinnedSignedContourRatio (L j q)
  have db : BM d := pinned_direct_history_density_continuous hβ p |>.measurable |> fun hm => by
    obtain ⟨C,hC⟩ := (isCompact_univ.image (pinned_direct_history_density_continuous hβ p).abs).bddAbove
    exact ⟨hm,C,fun q => hC ⟨q,Set.mem_univ _,rfl⟩⟩
  have gc : Continuous g := by
    have ce : Continuous (fun q : Q => wilsonHistoryEnd p q) := by
      unfold wilsonHistoryEnd
      refine Fin.cases ?_ (fun j => ?_) (Fin.last N)
      · simpa only [Fin.cons_zero] using continuous_const
      · simpa only [Fin.cons_succ] using continuous_apply j
    exact (fc.comp ce.fst).sub (fc.comp ce.snd)
  obtain ⟨C,hC⟩ := (isCompact_univ.image gc.abs).bddAbove
  have gb : BM g := ⟨gc.measurable,C,fun q => hC ⟨q,Set.mem_univ _,rfl⟩⟩
  have Lm (j : J) : Measurable (L j) := (pinned_contour_log_action_continuous hβ p (R j)).measurable
  have wb (K : Finset J) : BM (fun q => ∏ j ∈ K,w j q) := by
    induction K using Finset.induction_on with
    | empty => simpa using (BM.const (X := Q) 1)
    | insert j K hj ih =>
      simpa only [Finset.prod_insert hj] using (bm_pinned_signed_contour_ratio (Lm j)).mul ih
  induction cuts using Finset.induction_on with
  | empty => simp
  | insert j K hj ih =>
    have hj' : j ∈ insert j K := Finset.mem_insert_self _ _
    rw [ih (fun i hi => safe i (Finset.mem_insert_of_mem hi))
      (fun i hi => terminal i (Finset.mem_insert_of_mem hi))
      (fun i hi k hk ne => apart i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_of_mem hk) ne)]
    let T := exchangePinnedHistory (R j)
    let G := fun q => g q * ∏ i ∈ K,w i q
    have hG (q) : G (T q) = -G q := by
      have sign : g (T q) = -g q :=
        pinnedTerminalRead_exchange p q (R j) (safe j hj') S
          (fun e he => terminal j hj' (Finset.mem_image.mpr ⟨e,he,rfl⟩)) f hf
      have unchanged : ∏ i ∈ K,w i (T q) = ∏ i ∈ K,w i q := by
        apply Finset.prod_congr rfl
        intro i hi
        have ne : i ≠ j := fun e => hj (e ▸ hi)
        unfold w L T
        rw [pinned_contour_log_action_other_exchange β p q _ _ (safe j hj')
          (apart i (Finset.mem_insert_of_mem hi) j hj' ne)]
      dsimp only [G]
      rw [sign,unchanged,neg_mul]
    have step := pinned_signed_exchange_integral μ (exchangePinnedHistory_preserving (R j))
      db (gb.mul (wb K)) (Lm j) (pinned_contour_log_density hβ p · (R j) (safe j hj')) hG
      (fun q => pinned_contour_log_action_exchange β p q _ (safe j hj'))
    calc
      _ = ∫ q,d q * G q ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun q => by dsimp [G]; ring
      _ = ∫ q,d q * G q * w j q ∂μ := step
      _ = _ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun q => by simp only [Finset.prod_insert hj]; dsimp [G]; ring

/-- The physical transfer is bounded using the actual log actions of
the terminal exchanges, without minimizing an interaction over colours. -/
theorem wilson_pinned_physical_decay_from_signed_contours {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n))
    (f : Leaf SUtwo a n → ℝ) (fc : Continuous f) (fb : BM f)
    (hf : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    {J : Type*} (cuts : Finset J) (R : J → Finset (PinnedLink N a n))
    (safe : ∀ j ∈ cuts, Disjoint (R j) (pinnedDisagreement N p))
    (terminal : ∀ j ∈ cuts, pinnedTerminalStencil N S ⊆ R j)
    (apart : ∀ j ∈ cuts, ∀ k ∈ cuts, j ≠ k →
      Disjoint (pinnedCutInteractions (R j)) (pinnedCutInteractions (R k))) :
    let ν := trans n SUtwo a
    let μ := Measure.pi (fun _ : Fin N => ν.prod ν)
    let P := ratio ν (heatR a β) (top ν (heatR a β))
    let W := fun q => wilsonHistoryDensity (wilsonDirectPairRow β) p q *
      |f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2|
    |(P^[N]) f p.1 - (P^[N]) f p.2| ≤
      ∫ q, W q * Real.exp (-(∑ j ∈ cuts, Real.exp (-|pinnedContourLogAction β p q (R j)|))) ∂μ := by
  classical
  intro ν μ P W
  let Q := Fin N → WilsonSlicePair a n
  let g := fun q : Q => f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2
  let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
  let L (j : J) (q : Q) := pinnedContourLogAction β p q (R j)
  let w (j : J) (q : Q) := pinnedSignedContourRatio (L j q)
  let K := fun q : Q => ∏ j ∈ cuts,w j q
  let H := fun q : Q => Real.exp (-(∑ j ∈ cuts, Real.exp (-|L j q|)))
  have vac : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Tile a n => SUtwo.probHaar))
    infer_instance
  let _ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have wb : BM W := pinned_readout_abs_bm (N := N) hβ p f fc
  have Lm (j) : Measurable (L j) := (pinned_contour_log_action_continuous hβ p (R j)).measurable
  have Kb : BM K := by
    dsimp [K]
    clear safe apart terminal
    induction cuts using Finset.induction_on with
    | empty => simpa using (BM.const (X := Q) 1)
    | insert j cuts hj ih =>
      simpa only [Finset.prod_insert hj] using (bm_pinned_signed_contour_ratio (Lm j)).mul ih
  have Hb : BM H := by
    refine ⟨Real.measurable_exp.comp (Measurable.neg (Finset.measurable_sum _
      (fun j _ => Real.measurable_exp.comp (Lm j).abs.neg))),1,?_⟩
    intro q
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have upper (q : Q) : |K q| ≤ H q := by
    dsimp [K,H]
    rw [Finset.abs_prod,← Finset.sum_neg_distrib,Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => ?_)
    refine (abs_pinned_signed_contour_ratio_le _).trans ?_
    linarith only [Real.add_one_le_exp (-Real.exp (-|L j q|))]
  have integrable : Integrable (fun q => |d q*g q*K q|) μ := by
    have eq (q : Q) : |d q*g q*K q| = W q * |K q| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (direct_path_nonneg hβ p q)]
    simpa only [eq] using (wb.mul ⟨Kb.1.abs,1,fun q => by
      rw [abs_abs]
      exact (upper q).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)))⟩).int
  rw [← wilson_pinned_read_is_physical_transfer (N := N) hβ p fb inv,
    wilson_pinned_signed_contour_product hβ p S f fc hf cuts R safe terminal apart]
  change |∫ q,d q*g q*K q ∂μ| ≤ ∫ q,W q*H q ∂μ
  refine abs_integral_le_integral_abs.trans (integral_mono integrable (wb.mul Hb).int ?_)
  intro q
  change |d q*g q*K q| ≤ W q*H q
  rw [abs_mul,abs_mul,abs_of_nonneg (direct_path_nonneg hβ p q)]
  exact mul_le_mul_of_nonneg_left (upper q) (mul_nonneg (direct_path_nonneg hβ p q) (abs_nonneg _))

/-- Exchange all slices strictly after the indicated temporal seam. -/
def pinnedTerminalSuffix (j : Fin N) : Finset (PinnedLink N a n) :=
  Finset.univ.filter fun v => j.val < v.1.val

open Classical in
theorem pinned_terminal_suffix_cut_interactions (j : Fin N) :
    pinnedCutInteractions (pinnedTerminalSuffix (a := a) (n := n) j) =
      Finset.univ.image (fun e : Tile a n => (.inr (j,.inl e) : PinnedInteraction N a n)) := by
  classical
  let R := pinnedTerminalSuffix (a := a) (n := n) j
  have mem (v : PinnedLink N a n) : v ∈ R ↔ j.val < v.1.val := by simp [R,pinnedTerminalSuffix]
  ext i
  change i ∈ pinnedCutInteractions R ↔ _
  constructor
  · intro h
    obtain ⟨⟨u,hu,ur⟩,⟨v,hv,vr⟩⟩ := (Finset.mem_filter.mp h).2
    have uq := (mem u).mp ur
    have vq : v.1.val ≤ j.val := Nat.le_of_not_gt (fun h => vr ((mem v).mpr h))
    rcases i with _ | ⟨k,e|f|f⟩
    · have t := Finset.mem_image.mp hv
      obtain ⟨_,_,rfl⟩ := t
      exact (not_le_of_gt j.isLt vq).elim
    · have kt (w : PinnedLink N a n) (hw : w ∈ pinnedInteractionSupport (.inr (k,.inl e))) :
          w.1.val = k.val ∨ w.1.val = k.val+1 := by
        have hp : w = (k.castSucc,e) ∨ w = (k.succ,e) := by
          simpa only [pinnedInteractionSupport,Finset.mem_insert,Finset.mem_singleton] using hw
        rcases hp with rfl|rfl <;> simp
      have eq : k = j := by
        apply Fin.ext
        rcases kt u hu with h₁|h₁ <;> rcases kt v hv with h₂|h₂ <;> omega
      subst k
      exact Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩
    · have tu := Finset.mem_image.mp hu
      have tv := Finset.mem_image.mp hv
      obtain ⟨_,_,rfl⟩ := tu
      obtain ⟨_,_,rfl⟩ := tv
      exact (not_lt_of_ge vq uq).elim
    · have tu := Finset.mem_image.mp hu
      have tv := Finset.mem_image.mp hv
      obtain ⟨_,_,rfl⟩ := tu
      obtain ⟨_,_,rfl⟩ := tv
      exact (not_lt_of_ge vq uq).elim
  · intro hi
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨(j.succ,e),
      by simp [pinnedInteractionSupport],(mem _).mpr (by simp)⟩,
      ⟨(j.castSucc,e),by simp [pinnedInteractionSupport],fun h => by
        have bad := (mem _).mp h
        exact Nat.lt_irrefl _ bad⟩⟩

theorem pinned_terminal_suffix_safe (p : WilsonSlicePair a n) (j : Fin N) :
    Disjoint (pinnedTerminalSuffix j) (pinnedDisagreement N p) := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hd
  have t := (Finset.mem_filter.mp hd).2.1
  have lt : j.val < u.1.val := (Finset.mem_filter.mp hu).2
  rw [t,Fin.val_zero] at lt
  exact Nat.not_lt_zero _ lt

theorem pinned_terminal_suffix_contains_stencil (S : Finset (Tile a n)) (j : Fin N) :
    pinnedTerminalStencil N S ⊆ pinnedTerminalSuffix j := by
  classical
  intro u hu
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩

theorem pinned_terminal_suffix_cuts_disjoint {j k : Fin N} (hne : j ≠ k) :
    Disjoint (pinnedCutInteractions (pinnedTerminalSuffix (a := a) (n := n) j))
      (pinnedCutInteractions (pinnedTerminalSuffix (a := a) (n := n) k)) := by
  classical
  rw [pinned_terminal_suffix_cut_interactions,pinned_terminal_suffix_cut_interactions]
  apply Finset.disjoint_left.mpr
  intro i hj hk
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨f,_,eq⟩ := Finset.mem_image.mp hk
  simp only [Sum.inr.injEq,Prod.mk.injEq,Sum.inl.injEq] at eq
  exact hne eq.1.symm

/-- The suffix does not split the final vacuum interaction. Its action
is exactly the original signed sum over the single seam. -/
theorem pinned_terminal_suffix_log_action (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (j : Fin N) :
    pinnedContourLogAction β p q (pinnedTerminalSuffix j) =
      β * ∑ e : Tile a n,pinnedPlaquetteCrossing p q j e := by
  classical
  rw [pinnedContourLogAction,pinned_terminal_suffix_cut_interactions,
    Finset.sum_image (by intro e _ f _ eq; simpa using eq),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have yes : (j.succ,e) ∈ pinnedTerminalSuffix (a := a) (n := n) j := by
    simp [pinnedTerminalSuffix]
  have no : (j.castSucc,e) ∉ pinnedTerminalSuffix (a := a) (n := n) j := by
    simp [pinnedTerminalSuffix]
  unfold pinnedInteractionLogCharge pinnedPairFactor pinnedReplicaFactor pinnedColoredLeaf
  simp only [Foundations.Spectral.ReplicaCluster.flip,if_neg no,if_pos yes,Bool.not_false,
    Bool.not_true,if_true,Bool.false_eq_true,if_false,
    Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,
    pinnedPlaquetteCrossing,pinnedHistoryLink]
  ring

/-- On the native time seams, the physical attenuation reads the signed
sum of the temporal plaquette exchanges before taking absolute value.
Each seam is an actual terminal exchange. -/
theorem wilson_pinned_physical_decay_from_signed_seams {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n))
    (f : Leaf SUtwo a n → ℝ) (fc : Continuous f) (fb : BM f)
    (hf : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (cuts : Finset (Fin N)) :
    let ν := trans n SUtwo a
    let μ := Measure.pi (fun _ : Fin N => ν.prod ν)
    let P := ratio ν (heatR a β) (top ν (heatR a β))
    let W := fun q => wilsonHistoryDensity (wilsonDirectPairRow β) p q *
      |f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2|
    |(P^[N]) f p.1 - (P^[N]) f p.2| ≤
      ∫ q, W q * Real.exp (-(∑ j ∈ cuts,
        Real.exp (-|β * ∑ e : Tile a n, pinnedPlaquetteCrossing p q j e|))) ∂μ := by
  have h := wilson_pinned_physical_decay_from_signed_contours hβ p S f fc fb hf inv
    cuts (fun j => pinnedTerminalSuffix j)
      (fun j _ => pinned_terminal_suffix_safe p j)
      (fun j _ => pinned_terminal_suffix_contains_stencil S j)
      (fun _ _ _ _ ne => pinned_terminal_suffix_cuts_disjoint ne)
  simpa only [pinned_terminal_suffix_log_action] using h

/-- Native terminal exchanges whose mean absolute signed cost is bounded
give a physical decay bound with the original readout-weighted bad set. -/
theorem wilson_pinned_physical_decay_from_signed_seam_mean {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n))
    (f : Leaf SUtwo a n → ℝ) (fc : Continuous f) (fb : BM f)
    (hf : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (cuts : Finset (Fin N)) (hc : cuts.Nonempty)
    (good : Set (Fin N → WilsonSlicePair a n)) (gm : MeasurableSet good)
    (B : ℝ)
    (cap : ∀ q ∈ good, (∑ j ∈ cuts, |β * ∑ e : Tile a n, pinnedPlaquetteCrossing p q j e|) /
      cuts.card ≤ B) :
    let ν := trans n SUtwo a
    let μ := Measure.pi (fun _ : Fin N => ν.prod ν)
    let P := ratio ν (heatR a β) (top ν (heatR a β))
    let W := fun q => wilsonHistoryDensity (wilsonDirectPairRow β) p q *
      |f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2|
    |(P^[N]) f p.1 - (P^[N]) f p.2| ≤
      Real.exp (-(cuts.card * Real.exp (-B))) * (∫ q, W q ∂μ) + ∫ q in goodᶜ, W q ∂μ := by
  classical
  intro ν μ P W
  let Q := Fin N → WilsonSlicePair a n
  let A (q : Q) (j : Fin N) := |β * ∑ e : Tile a n,pinnedPlaquetteCrossing p q j e|
  let H (q : Q) := Real.exp (-(∑ j ∈ cuts, Real.exp (-A q j)))
  let c := Real.exp (-(cuts.card * Real.exp (-B)))
  have vac : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Tile a n => SUtwo.probHaar))
    infer_instance
  let _ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have wb : BM W := pinned_readout_abs_bm (N := N) hβ p f fc
  have Hm : Continuous H := by
    have Aeq (q : Q) (j : Fin N) : A q j = |pinnedContourLogAction β p q (pinnedTerminalSuffix j)| := by
      simp only [A,pinned_terminal_suffix_log_action]
    simp only [H,Aeq]
    exact Real.continuous_exp.comp (continuous_finsetSum _ fun j _ =>
      Real.continuous_exp.comp (pinned_contour_log_action_continuous hβ p (pinnedTerminalSuffix j)).abs.neg).neg
  have H1 (q : Q) : H q ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))
  have Hb : BM H := ⟨Hm.measurable,1,fun q => by rw [abs_of_pos (Real.exp_pos _)]; exact H1 q⟩
  have on (q : Q) (hq : q ∈ good) : H q ≤ c := by
    have D0 : 0 < (cuts.card : ℝ) := by exact_mod_cast hc.card_pos
    have s : (∑ j ∈ cuts, A q j) ≤ B*cuts.card := (div_le_iff₀ D0).mp (cap q hq)
    have pt (j : Fin N) : Real.exp (-B)*(1+B-A q j) ≤ Real.exp (-A q j) := by
      have z := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (B-A q j)) (Real.exp_pos (-B)).le
      rw [← Real.exp_add,show -B+(B-A q j) = -A q j by ring] at z
      simpa only [show 1+B-A q j = B-A q j+1 by ring] using z
    have sum := Finset.sum_le_sum fun j (_ : j ∈ cuts) => pt j
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at sum
    have e : (cuts.card : ℝ) ≤ cuts.card*(1+B) - ∑ j ∈ cuts,A q j := by
      nlinarith only [s]
    have lower := (mul_le_mul_of_nonneg_left e (Real.exp_pos (-B)).le).trans sum
    exact Real.exp_le_exp.mpr (by linarith only [lower])
  have pos (q : Q) : 0 ≤ W q := mul_nonneg (direct_path_nonneg hβ p q) (abs_nonneg _)
  refine (wilson_pinned_physical_decay_from_signed_seams hβ p S f fc fb hf inv cuts).trans ?_
  change (∫ q,W q * H q ∂μ) ≤ c*(∫ q,W q ∂μ) + ∫ q in goodᶜ,W q ∂μ
  rw [← integral_const_mul,← integral_indicator gm.compl,
    ← integral_add (wb.int.const_mul c) (wb.int.indicator gm.compl)]
  apply integral_mono (wb.mul Hb).int ((wb.int.const_mul c).add (wb.int.indicator gm.compl))
  intro q
  change W q*H q ≤ c*W q+goodᶜ.indicator W q
  by_cases hq : q ∈ good
  · rw [Set.indicator_of_notMem (show q ∉ goodᶜ from not_not_intro hq),add_zero,mul_comm c]
    exact mul_le_mul_of_nonneg_left (on q hq) (pos q)
  · rw [Set.indicator_of_mem (show q ∈ goodᶜ from hq)]
    exact (mul_le_of_le_one_right (pos q) (H1 q)).trans
      (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (pos q)))


private theorem pinned_face_links_eq_index_image (f : SmallFace a n) :
    pinnedFaceLinks f = Finset.univ.image (smallFaceMember f) := by
  classical
  ext e
  constructor
  · intro h
    simp only [pinnedFaceLinks,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h|h|h
    · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,h.symm⟩
    · exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,h.symm⟩
    · exact Finset.mem_image.mpr ⟨2,Finset.mem_univ _,h.symm⟩
    · exact Finset.mem_image.mpr ⟨3,Finset.mem_univ _,h.symm⟩
  · intro h
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
    exact pinned_small_face_member_in_links f k

private theorem pinned_small_face_member_injective (hn : 2 ≤ n.val) (f : SmallFace a n) :
    Function.Injective (smallFaceMember f) := by
  let p := spatialFace a 0 f
  have read (k : Fin 4) :
      Orient.flink p k = (plane a 0 (smallFaceMember f k).1,(smallFaceMember f k).2.val) := by
    obtain ⟨h0,h1,h2,h3⟩ := Orient.flink_vals p
    fin_cases k
    · change Orient.flink p 0 = _
      rw [h0]
      rfl
    · change Orient.flink p 1 = _
      rw [h1]
      simp [p,spatialFace,smallFaceMember,Slice.shift]
    · change Orient.flink p 2 = _
      rw [h2]
      simp [p,spatialFace,smallFaceMember,Slice.shift]
    · change Orient.flink p 3 = _
      rw [h3]
      rfl
  intro j k h
  apply Orient.flink_inj hn p
  rw [read,read,h]

/-- Away from the vacuum interaction, each physical incidence is
counted exactly once. The indexed four-slot charge agrees with the
actual support sum when distinct edges have distinct addresses. -/
theorem pinned_contour_member_sum_eq_support_sum
    (hn : 2 ≤ n.val) (R : Finset (PinnedLink N a n))
    (vacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R)
    (cost : PinnedLink N a n → ℝ) :
    pinnedContourMemberSum R cost =
      ∑ k ∈ pinnedCutInteractions R, ∑ v ∈ pinnedInteractionSupport k,cost v := by
  classical
  have face (f : SmallFace a n) (t : Fin (N+1)) :
      (∑ e ∈ (pinnedFaceLinks f).image (fun x => (t,x)),cost e) =
        ∑ m : Fin 4,cost (t,smallFaceMember f m) := by
    rw [Finset.sum_image (by intro e _ f _ h; exact congrArg Prod.snd h),
      pinned_face_links_eq_index_image,
      Finset.sum_image (by intro j _ k _ h; exact pinned_small_face_member_injective hn f h)]
  unfold pinnedContourMemberSum
  apply Finset.sum_congr rfl
  intro i hi
  rcases i with h|⟨j,e|f|f⟩
  · cases h
    exact (vacuum hi).elim
  · have ne : (j.castSucc,e) ≠ (j.succ,e) := by
      intro eq
      have same := congrArg (fun x : PinnedLink N a n => x.1.val) eq
      simp only [Fin.val_castSucc,Fin.val_succ] at same
      omega
    exact (Finset.sum_pair ne).symm
  · exact (face f j.castSucc).symm
  · exact (face f j.succ).symm

/-- A local plaquette connects its spatial member origins by a signed
coordinate displacement of at most one in each spatial direction.
The vacuum factor is the sole interaction with unrestricted support. -/
theorem pinned_local_interaction_row_displacement
    {k : PinnedInteraction N a n} (hvac : k ≠ .inl ())
    {u v : PinnedLink N a n} (hu : u ∈ pinnedInteractionSupport k)
    (hv : v ∈ pinnedInteractionSupport k) :
    ∃ d : Flat a → ℤ, (∀ i, |d i| ≤ 1) ∧
      v.2.1 = u.2.1 + fun i => (d i : Per n) := by
  classical
  have face (f : SmallFace a n) (e : Tile a n) (he : e ∈ pinnedFaceLinks f) :
      ∃ d : Flat a → ℤ, (∀ i, d i = 0 ∨ d i = 1) ∧
        e.1 = f.1 + fun i => (d i : Per n) := by
    simp only [pinnedFaceLinks,Finset.mem_insert,Finset.mem_singleton] at he
    have origin : ∃ d : Flat a → ℤ, (∀ i, d i = 0 ∨ d i = 1) ∧
        f.1 = f.1 + fun i => (d i : Per n) := ⟨0,fun _ => Or.inl rfl,by funext i; simp⟩
    have shift (p : Flat a) : ∃ d : Flat a → ℤ, (∀ i, d i = 0 ∨ d i = 1) ∧
        forward a f.1 p = f.1 + fun i => (d i : Per n) := by
      refine ⟨Pi.single p 1,fun i => ?_,?_⟩
      · by_cases h : i = p <;> simp [h]
      · funext i
        by_cases h : i = p <;> simp [forward,Pi.single_apply,h]
    rcases he with rfl|rfl|rfl|rfl
    · exact origin
    · exact shift _
    · exact shift _
    · exact origin
  have spatial (f : SmallFace a n) (s : Fin (N+1))
      (hu : u ∈ (pinnedFaceLinks f).image (fun e => (s,e)))
      (hv : v ∈ (pinnedFaceLinks f).image (fun e => (s,e))) :
      ∃ d : Flat a → ℤ, (∀ i, |d i| ≤ 1) ∧ v.2.1 = u.2.1 + fun i => (d i : Per n) := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨e',he',rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨x,hx,X⟩ := face f e he
    obtain ⟨y,hy,Y⟩ := face f e' he'
    refine ⟨y-x,fun i => ?_,?_⟩
    · change |y i-x i| ≤ _
      rcases hx i with h|h <;> rcases hy i with k|k <;> simp [h,k]
    · change e'.1 = e.1 + _
      rw [X,Y]
      funext i
      simp [Int.cast_sub]
  rcases k with _ | ⟨j,e|f|f⟩
  · exact (hvac rfl).elim
  · have a : u = (j.castSucc,e) ∨ u = (j.succ,e) := by
      simpa only [pinnedInteractionSupport,Finset.mem_insert,Finset.mem_singleton] using hu
    have b : v = (j.castSucc,e) ∨ v = (j.succ,e) := by
      simpa only [pinnedInteractionSupport,Finset.mem_insert,Finset.mem_singleton] using hv
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> exact ⟨0,by simp,by funext i; simp⟩
  · exact spatial f j.castSucc hu hv
  · exact spatial f j.succ hu hv

theorem wilson_pinned_connection_between_bounds {β : ℝ} (hβ : 0 ≤ β)
    (L D : Finset (PinnedLink N a n)) (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) :
    0 ≤ wilsonPinnedConnectionBetween β L D p q ∧ wilsonPinnedConnectionBetween β L D p q ≤ 1 := by
  classical
  let w := fun i (_ : Bool → Bool) => pinnedPairFactor β p q i (fun _ => false)
  let b := fun i => pinnedPairBase β p q i
  have hw (i : PinnedInteraction N a n) : 0 < w i id := pinnedPairFactor_pos hβ p q i _
  have hb (i : PinnedInteraction N a n) : 0 ≤ b i :=
    Finset.le_inf' _ _ fun η _ => (pinnedPairFactor_pos hβ p q i η).le
  have hbw (i : PinnedInteraction N a n) : b i ≤ w i id :=
    Finset.inf'_le _ (Finset.mem_univ (fun _ => false))
  have term (A : Finset (PinnedInteraction N a n)) :
      0 ≤ expansionWeight w b Finset.univ A id :=
    expansionWeight_nonneg w b Finset.univ A id hb hbw
  have hd : 0 < ∏ i : PinnedInteraction N a n, w i id := Finset.prod_pos (fun i _ => hw i)
  unfold wilsonPinnedConnectionBetween
  dsimp only
  refine ⟨div_nonneg (Finset.sum_nonneg fun A _ => term A) hd.le, (div_le_one hd).2 ?_⟩
  change _ ≤ ∏ i : PinnedInteraction N a n, w i id
  rw [product_expansion w b Finset.univ id]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset _ _
  · exact fun A _ _ => term A

theorem continuous_wilson_pinned_connection_between {β : ℝ} (hβ : 0 ≤ β)
    (L D : Finset (PinnedLink N a n)) :
    Continuous (fun z : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) =>
      wilsonPinnedConnectionBetween β L D z.1 z.2) := by
  classical
  have baseC (i : PinnedInteraction N a n) :
      Continuous (fun z : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) =>
        pinnedPairBase β z.1 z.2 i) :=
    Continuous.finset_inf'_apply pinnedColorWitness (fun η _ => pinnedPairFactor_joint_continuous hβ i η)
  apply Continuous.div
  · exact continuous_finsetSum _ fun A _ =>
      (continuous_finsetProd _ fun i _ => (pinnedPairFactor_joint_continuous hβ i _).sub (baseC i)).mul
        (continuous_finsetProd _ fun i _ => baseC i)
  · exact continuous_finsetProd _ fun i _ => pinnedPairFactor_joint_continuous hβ i _
  · intro z
    exact (Finset.prod_pos fun i _ => pinnedPairFactor_pos hβ z.1 z.2 i _).ne'

/-- The conditional signed read receives contributions only from
interaction sets connecting the two stencils. The left stamp also
contains the fixed parent disagreements. -/
theorem wilson_pinned_connection_between_identity {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (L D : Finset (PinnedLink N a n))
    (parent : pinnedDisagreement N p ⊆ L)
    (G : (Fin N → WilsonSlicePair a n) → ℝ) (Gb : BM G)
    (odd : ∀ R, Disjoint R L → D ⊆ R → ∀ q, G (exchangePinnedHistory R q) = -G q) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let d := wilsonHistoryDensity (wilsonDirectPairRow β) p
    (∫ q, d q*G q ∂μ) = ∫ q,d q*wilsonPinnedConnectionBetween β L D p q*G q ∂μ := by
  classical
  intro μ d
  let _ : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let I := (Finset.univ : Finset (PinnedInteraction N a n))
  let w := fun i (q : Fin N → WilsonSlicePair a n) => pinnedPairFactor β p q i (fun _ => false)
  let b := fun i (q : Fin N → WilsonSlicePair a n) => pinnedPairBase β p q i
  let sets := reachedSets pinnedInteractionSupport I L D
  let F (A : Finset (PinnedInteraction N a n)) q :=
    (∏ i ∈ A, (w i q-b i q)) * (∏ i ∈ I \ A, b i q)*G q
  have integrable (A) : Integrable (F A) μ := by
    have fc : Continuous (fun q => (∏ i ∈ A, (w i q-b i q)) * (∏ i ∈ I \ A, b i q)) :=
      (continuous_finsetProd _ fun i _ =>
        (pinnedPairFactor_continuous hβ p i _).sub (pinnedPairBase_continuous hβ p i)).mul
        (continuous_finsetProd _ fun i _ => pinnedPairBase_continuous hβ p i)
    obtain ⟨B,cap⟩ := (isCompact_univ.image fc.abs).bddAbove
    have fb : BM (fun q => (∏ i ∈ A, (w i q-b i q)) * (∏ i ∈ I \ A, b i q)) :=
      ⟨fc.measurable,B,fun q => cap ⟨q,Set.mem_univ _,rfl⟩⟩
    exact (fb.mul Gb).int
  have safe {R : Finset (PinnedLink N a n)} (h : Disjoint R L) :
      Disjoint R (pinnedDisagreement N p) := h.mono_right parent
  have half := pinned_reached_integral pinnedInteractionSupport μ w b I L D G exchangePinnedHistory
    (fun R _ => exchangePinnedHistory_preserving R)
    (fun i R q h => pinnedPairBase_exchange β p q R (safe h) i)
    (by
      intro i R q h mask
      unfold w
      rw [pinnedPairFactor_exchange β p q R (safe h)]
      exact flip_interaction pinnedInteractionSupport (pinnedPairFactor β p q)
        (pinnedPairFactor_local β p q) (pinnedPairFactor_even β p q) i R mask _)
    (fun R q h hD => odd R h hD q) (fun A _ => integrable A)
  have eq : (∫ q,d q*G q ∂μ) = pinnedSourceNormalizer β N p*(∑ A ∈ sets, ∫ q,F A q ∂μ) := by
    change (∫ q,wilsonHistoryDensity (wilsonDirectPairRow β) p q*G q ∂μ) = _
    simp_rw [pinned_history_density_factor_product hβ p,mul_assoc]
    rw [integral_const_mul]
    exact congrArg (fun x => pinnedSourceNormalizer β N p * x) half
  rw [eq,← integral_finsetSum sets (fun A _ => integrable A),← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun q => ?_
  have hp : 0 < ∏ i : PinnedInteraction N a n,pinnedPairFactor β p q i (fun _ => false) :=
    Finset.prod_pos fun i _ => pinnedPairFactor_pos hβ p q i _
  change _ = wilsonHistoryDensity (wilsonDirectPairRow β) p q * _ * _
  rw [pinned_history_density_factor_product hβ p q]
  unfold wilsonPinnedConnectionBetween
  dsimp only
  have Unfold : (∑ A ∈ sets,F A q) =
      (∑ A ∈ sets, expansionWeight (fun i (_ : Bool → Bool) => w i q) (fun i => b i q) I A id)*G q := by
    rw [Finset.sum_mul]
    rfl
  rw [Unfold]
  field_simp [hp.ne',I,w]
  ring


theorem continuous_wilson_pinned_contour_score {β : ℝ} (hβ : 0 ≤ β)
    {J : Type*} (cuts : Finset J) (R : J → Finset (PinnedLink N a n)) :
    Continuous (fun z : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) =>
      wilsonPinnedContourScore β z.1 cuts R z.2) := by
  classical
  unfold wilsonPinnedContourScore
  exact continuous_finsetSum _ fun j _ => continuous_finsetProd _ fun i _ =>
    (Continuous.finset_inf'_apply pinnedColorWitness (fun η _ =>
      pinnedPairFactor_joint_continuous hβ i η)).div
        (pinnedPairFactor_joint_continuous hβ i _)
        (fun z => (pinnedPairFactor_pos hβ z.1 z.2 i _).ne')

theorem wilson_pinned_contour_score_nonneg {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    {J : Type*} (cuts : Finset J) (R : J → Finset (PinnedLink N a n)) :
    0 ≤ wilsonPinnedContourScore β p cuts R q :=
  Finset.sum_nonneg fun j _ => (pinned_contour_common_weight_bounds hβ p q (R j)).1.le

/-- A connection between two actual stencils pays the sum of the
common weights of any family of disjoint native separators. -/
theorem wilson_pinned_connection_between_exp_contour_score {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) (L D : Finset (PinnedLink N a n))
    {J : Type*} (cuts : Finset J) (R : J → Finset (PinnedLink N a n))
    (left : ∀ j ∈ cuts, L ⊆ R j) (right : ∀ j ∈ cuts, Disjoint D (R j))
    (apart : ∀ j ∈ cuts, ∀ k ∈ cuts, j ≠ k → Disjoint (pinnedCutInteractions (R j)) (pinnedCutInteractions (R k))) :
    wilsonPinnedConnectionBetween β L D p q ≤ Real.exp (-wilsonPinnedContourScore β p cuts R q) := by
  have h := wilson_pinned_connection_between_disjoint_contours hβ p L D q cuts R left right apart
  change _ ≤ ∏ j ∈ cuts, (1-pinnedContourCommonWeight β p q (R j)) at h
  change _ ≤ Real.exp (-(∑ j ∈ cuts,pinnedContourCommonWeight β p q (R j)))
  rw [← Finset.sum_neg_distrib,Real.exp_sum]
  exact h.trans (Finset.prod_le_prod (fun j _ => sub_nonneg.mpr
    (pinned_contour_common_weight_bounds hβ p q (R j)).2) (fun j _ => by
    linarith only [Real.add_one_le_exp (-pinnedContourCommonWeight β p q (R j))]))

/-- The native interaction support after erasing the occurrences
whose first and second framed values already agree. -/
def pinnedUnmatchedSupport (H : Finset (PinnedLink N a n))
    (i : PinnedInteraction N a n) : Finset (PinnedLink N a n) :=
  pinnedInteractionSupport i \ H

private theorem pinned_pair_factor_local_unmatched (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (H : Finset (PinnedLink N a n))
    (matched : ∀ v ∈ H, (pinnedHistoryLink p q v).1 = (pinnedHistoryLink p q v).2) :
    Local (pinnedUnmatchedSupport H) (pinnedPairFactor β p q) := by
  intro i η θ h
  apply pinned_pair_factor_congr_on_disagreement
  exact fun v hv hd => h v (Finset.mem_sdiff.mpr ⟨hv,fun hm => hd (matched v hm)⟩)

/-- An interaction involving at most one unmatched address has no
active weight. A flip there just exchanges the two entire readings. -/
theorem pinned_pair_base_eq_direct_of_one_unmatched (β : ℝ)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) (H : Finset (PinnedLink N a n))
    (matched : ∀ v ∈ H, (pinnedHistoryLink p q v).1 = (pinnedHistoryLink p q v).2)
    (i : PinnedInteraction N a n) (single : (pinnedUnmatchedSupport H i).card ≤ 1) :
    pinnedPairBase β p q i = pinnedPairFactor β p q i (fun _ => false) := by
  classical
  let J := pinnedUnmatchedSupport H i
  have loc := pinned_pair_factor_local_unmatched β p q H matched
  have equal (η : PinnedLink N a n → Bool) :
      pinnedPairFactor β p q i η = pinnedPairFactor β p q i (fun _ => false) := by
    by_cases h : J.Nonempty
    · obtain ⟨v,hv⟩ := h
      have one (w : PinnedLink N a n) (hw : w ∈ J) : w = v :=
        (Finset.card_le_one.mp single) w hw v hv
      have all : pinnedPairFactor β p q i η = pinnedPairFactor β p q i (fun _ => η v) :=
        loc i η (fun _ => η v) (fun w hw => congrArg η (one w hw))
      cases x : η v
      · simpa only [x] using all
      · rw [all,x]
        exact pinnedPairFactor_even β p q i (fun _ => false)
    · exact loc i η (fun _ => false) (fun w hw => (h ⟨w,hw⟩).elim)
  unfold pinnedPairBase
  exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ _))
    (Finset.le_inf' _ _ fun η _ => (equal η).ge)

open Classical in
/-- Relative to a common frame, only active interactions involving
unmatched occurrences can connect the readout to the source. -/
def wilsonPinnedConnectionOffMatches (β : ℝ) (H L D : Finset (PinnedLink N a n))
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) : ℝ :=
  let w := fun i (_ : Bool → Bool) => pinnedPairFactor β p q i (fun _ => false)
  let b := fun i => pinnedPairBase β p q i
  (∑ A ∈ reachedSets (pinnedUnmatchedSupport H) Finset.univ L D,
      expansionWeight w b Finset.univ A id) /
    ∏ i : PinnedInteraction N a n, w i id

theorem wilson_pinned_connection_off_matches_bounds {β : ℝ} (hβ : 0 ≤ β)
    (H L D : Finset (PinnedLink N a n)) (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) :
    0 ≤ wilsonPinnedConnectionOffMatches β H L D p q ∧ wilsonPinnedConnectionOffMatches β H L D p q ≤ 1 := by
  classical
  let w := fun i (_ : Bool → Bool) => pinnedPairFactor β p q i (fun _ => false)
  let b := fun i => pinnedPairBase β p q i
  have hw (i : PinnedInteraction N a n) : 0 < w i id := pinnedPairFactor_pos hβ p q i _
  have hb (i : PinnedInteraction N a n) : 0 ≤ b i :=
    Finset.le_inf' _ _ fun η _ => (pinnedPairFactor_pos hβ p q i η).le
  have hbw (i : PinnedInteraction N a n) : b i ≤ w i id :=
    Finset.inf'_le _ (Finset.mem_univ (fun _ => false))
  have term (A : Finset (PinnedInteraction N a n)) :
      0 ≤ expansionWeight w b Finset.univ A id :=
    expansionWeight_nonneg w b Finset.univ A id hb hbw
  have hd : 0 < ∏ i : PinnedInteraction N a n, w i id := Finset.prod_pos (fun i _ => hw i)
  unfold wilsonPinnedConnectionOffMatches
  dsimp only
  refine ⟨div_nonneg (Finset.sum_nonneg fun A _ => term A) hd.le, (div_le_one hd).2 ?_⟩
  change _ ≤ ∏ i : PinnedInteraction N a n, w i id
  rw [product_expansion w b Finset.univ id]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset _ _
  · exact fun A _ _ => term A

theorem continuous_wilson_pinned_connection_off_matches {β : ℝ} (hβ : 0 ≤ β)
    (H L D : Finset (PinnedLink N a n)) :
    Continuous (fun z : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) =>
      wilsonPinnedConnectionOffMatches β H L D z.1 z.2) := by
  classical
  have baseC (i : PinnedInteraction N a n) :
      Continuous (fun z : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) =>
        pinnedPairBase β z.1 z.2 i) :=
    Continuous.finset_inf'_apply pinnedColorWitness (fun η _ => pinnedPairFactor_joint_continuous hβ i η)
  apply Continuous.div
  · exact continuous_finsetSum _ fun A _ =>
      (continuous_finsetProd _ fun i _ => (pinnedPairFactor_joint_continuous hβ i _).sub (baseC i)).mul
        (continuous_finsetProd _ fun i _ => baseC i)
  · exact continuous_finsetProd _ fun i _ => pinnedPairFactor_joint_continuous hβ i _
  · intro z
    exact (Finset.prod_pos fun i _ => pinnedPairFactor_pos hβ z.1 z.2 i _).ne'

theorem pinned_source_normalizer_continuous {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) :
    Continuous (pinnedSourceNormalizer (a := a) (n := n) β N) := by
  unfold pinnedSourceNormalizer
  have ground := heat_ground (a := a) (n := n) (G := SUtwo) hβ
  have d (X : Leaf SUtwo a n) : lam (trans n SUtwo a) (heatR a β)^N *
      top (trans n SUtwo a) (heatR a β) X ≠ 0 :=
    (mul_pos (pow_pos ground.lam_pos _) (ground.weight.pos _)).ne'
  have c : Continuous (top (trans n SUtwo a) (heatR a β)) := heat_top_continuous hβ
  exact (((continuous_const.mul (c.comp continuous_fst)).inv₀ (fun p => d p.1)).mul
    ((continuous_const.mul (c.comp continuous_snd)).inv₀ (fun p => d p.2)))

set_option maxHeartbeats 1000000 in
/-- The signed active expansion on the original reference measure
can delete all exactly matched addresses. The frame map may depend
on the sampled history, provided it intertwines the allowed swaps. -/
theorem wilson_pinned_connection_off_matches_integral {β : ℝ} (hβ : 0 ≤ β)
    {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (Z : Ω → WilsonSlicePair a n × (Fin N → WilsonSlicePair a n)) (Zm : Measurable Z)
    (H L D : Finset (PinnedLink N a n))
    (matched : ∀ q, ∀ v ∈ H, (pinnedHistoryLink (Z q).1 (Z q).2 v).1 =
      (pinnedHistoryLink (Z q).1 (Z q).2 v).2)
    (parent : ∀ q, pinnedDisagreement N (Z q).1 ⊆ L)
    (T : Finset (PinnedLink N a n) → Ω → Ω)
    (preserve : ∀ R, Disjoint R L → MeasurePreserving (T R) ν ν)
    (commute : ∀ R, Disjoint R L → ∀ q, Z (T R q) = ((Z q).1,exchangePinnedHistory R (Z q).2))
    (F : Ω → ℝ) (Fb : BM F)
    (odd : ∀ R, Disjoint R L → D ⊆ R → ∀ q, F (T R q) = -F q) :
    let d q := wilsonHistoryDensity (wilsonDirectPairRow β) (Z q).1 (Z q).2
    let C q := wilsonPinnedConnectionOffMatches β H L D (Z q).1 (Z q).2
    (∫ q,d q*F q ∂ν) = ∫ q,d q*(C q*F q) ∂ν := by
  classical
  intro d C
  let I := (Finset.univ : Finset (PinnedInteraction N a n))
  let w i q := pinnedPairFactor β (Z q).1 (Z q).2 i (fun _ => false)
  let b i q := pinnedPairBase β (Z q).1 (Z q).2 i
  let P q := pinnedSourceNormalizer β N (Z q).1
  let G q := P q*F q
  have Pc := pinned_source_normalizer_continuous (a := a) (n := n) hβ N
  obtain ⟨U,upper⟩ := (isCompact_univ.image Pc.abs).bddAbove
  have Gb : BM G := (show BM P from
    ⟨Pc.measurable.comp Zm.fst,U,fun q => upper ⟨(Z q).1,Set.mem_univ _,rfl⟩⟩).mul Fb
  let prod A q := (∏ i ∈ A,(w i q-b i q))*(∏ i ∈ I \ A,b i q)
  have int (A : Finset (PinnedInteraction N a n)) : Integrable (fun q => prod A q*G q) ν := by
    have bc (i : PinnedInteraction N a n) :
        Continuous (fun z : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) =>
          pinnedPairBase β z.1 z.2 i) :=
      Continuous.finset_inf'_apply pinnedColorWitness (fun η _ => pinnedPairFactor_joint_continuous hβ i η)
    let P (z : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n)) :=
      (∏ i ∈ A,(pinnedPairFactor β z.1 z.2 i (fun _ => false)-pinnedPairBase β z.1 z.2 i))*
        (∏ i ∈ I \ A,pinnedPairBase β z.1 z.2 i)
    have Pcont : Continuous P :=
      (continuous_finsetProd _ fun i _ => (pinnedPairFactor_joint_continuous hβ i _).sub (bc i)).mul
        (continuous_finsetProd _ fun i _ => bc i)
    obtain ⟨B,cap⟩ := (isCompact_univ.image Pcont.abs).bddAbove
    have pb : BM (prod A) :=
      ⟨Pcont.measurable.comp Zm,B,fun q => cap ⟨Z q,Set.mem_univ _,rfl⟩⟩
    exact (pb.mul Gb).int
  have reached := pinned_reached_integral (pinnedUnmatchedSupport H) ν w b I L D G T preserve
    (fun i R q h => by
      unfold b
      rw [commute R h q]
      exact pinnedPairBase_exchange β (Z q).1 (Z q).2 R (h.mono_right (parent q)) i)
    (fun i R q h hd => by
      unfold w
      rw [commute R h q,pinnedPairFactor_exchange β _ _ R (h.mono_right (parent q))]
      exact flip_interaction (pinnedUnmatchedSupport H) (pinnedPairFactor β (Z q).1 (Z q).2)
        (pinned_pair_factor_local_unmatched β _ _ H (matched q)) (pinnedPairFactor_even β _ _) i R hd _)
    (fun R q h hD => by unfold G P; rw [commute R h q,odd R h hD q]; simp)
    (fun A _ => int A)
  let sets := reachedSets (pinnedUnmatchedSupport H) I L D
  have density (q : Ω) : d q = P q*∏ i ∈ I,w i q := pinned_history_density_factor_product hβ _ _
  have start (q : Ω) : d q*F q = (∏ i ∈ I,w i q)*G q := by rw [density]; dsimp only [G]; ring
  simp_rw [start]
  rw [reached,← integral_finsetSum sets (fun A _ => int A)]
  apply integral_congr_ae
  refine Eventually.of_forall fun q => ?_
  have finish (q : Ω) : (∑ A ∈ sets,prod A q*G q) = d q*(C q*F q) := by
    have hp : 0 < ∏ i ∈ I,w i q := Finset.prod_pos fun i _ => pinnedPairFactor_pos hβ _ _ _ _
    rw [← Finset.sum_mul,density]
    change _ = P q*(∏ i ∈ I,w i q) * (((∑ A ∈ sets,prod A q)/(∏ i ∈ I,w i q))*F q)
    dsimp only [G]
    field_simp [hp.ne']
  exact finish q

/-- Only a crossing with an unmatched occurrence on both sides
can carry an active route through a separator. -/
def pinnedCutInteractionsOffMatches (H R : Finset (PinnedLink N a n)) :
    Finset (PinnedInteraction N a n) := by
  classical
  exact Finset.univ.filter fun i =>
    (∃ x ∈ pinnedUnmatchedSupport H i, x ∈ R) ∧ (∃ y ∈ pinnedUnmatchedSupport H i, y ∉ R)

theorem pinned_cut_off_matches_subset (H R : Finset (PinnedLink N a n)) :
    pinnedCutInteractionsOffMatches H R ⊆ pinnedCutInteractions R := by
  classical
  intro j hj
  obtain ⟨_,⟨x,hx,hin⟩,⟨y,hy,hout⟩⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,(Finset.mem_sdiff.mp hx).1,hin⟩,
    ⟨y,(Finset.mem_sdiff.mp hy).1,hout⟩⟩

theorem pinned_cut_off_matches_complement (H R : Finset (PinnedLink N a n)) :
    pinnedCutInteractionsOffMatches H (Finset.univ \ (R \ H)) =
      pinnedCutInteractionsOffMatches H R := by
  classical
  ext j
  have mem (v : PinnedLink N a n) (h : v ∈ pinnedUnmatchedSupport H j) :
      v ∈ Finset.univ \ (R \ H) ↔ v ∉ R := by
    have out := (Finset.mem_sdiff.mp h).2
    simp [out]
  constructor <;> intro h
  · obtain ⟨_,⟨x,hx,hin⟩,⟨y,hy,hout⟩⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨y,hy,by
      by_contra h
      exact hout ((mem y hy).mpr h)⟩,⟨x,hx,(mem x hx).mp hin⟩⟩
  · obtain ⟨_,⟨x,hx,hin⟩,⟨y,hy,hout⟩⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨y,hy,(mem y hy).mpr hout⟩,
      ⟨x,hx,fun h => (mem x hx).mp h hin⟩⟩

/-- Common weight when the matched links have been removed from
the active route. Untouched factors have summed to one. -/
def pinnedOffMatchesContourScore {J : Type*} (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (H : Finset (PinnedLink N a n))
    (cuts : Finset J) (R : J → Finset (PinnedLink N a n)) : ℝ :=
  ∑ j ∈ cuts, ∏ i ∈ pinnedCutInteractionsOffMatches H (R j),
    pinnedPairBase β p q i / pinnedPairFactor β p q i (fun _ => false)

theorem pinned_off_matches_contour_score_nonneg {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (H : Finset (PinnedLink N a n)) {J : Type*} (cuts : Finset J)
    (R : J → Finset (PinnedLink N a n)) :
    0 ≤ pinnedOffMatchesContourScore β p q H cuts R := by
  unfold pinnedOffMatchesContourScore
  exact Finset.sum_nonneg fun j _ => Finset.prod_nonneg fun i _ =>
    div_nonneg (Finset.le_inf' _ _ fun η _ => (pinnedPairFactor_pos hβ p q i η).le)
      (pinnedPairFactor_pos hβ p q i _).le

theorem continuous_pinned_off_matches_contour_score {β : ℝ} (hβ : 0 ≤ β)
    (H : Finset (PinnedLink N a n)) {J : Type*} (cuts : Finset J)
    (R : J → Finset (PinnedLink N a n)) :
    Continuous (fun w : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) =>
      pinnedOffMatchesContourScore β w.1 w.2 H cuts R) := by
  unfold pinnedOffMatchesContourScore
  exact continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun i _ =>
    (Continuous.finset_inf'_apply pinnedColorWitness (fun η _ =>
      pinnedPairFactor_joint_continuous hβ i η)).div (pinnedPairFactor_joint_continuous hβ i _)
        (fun w => (pinnedPairFactor_pos hβ w.1 w.2 i _).ne')

/-- The full-cut score is a lower bound on the score with its
matched-only crossings deleted, evaluated in the same frame. -/
theorem pinned_contour_score_le_off_matches {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) (H : Finset (PinnedLink N a n))
    {J : Type*} (cuts : Finset J) (R : J → Finset (PinnedLink N a n)) :
    wilsonPinnedContourScore β p cuts R q ≤ pinnedOffMatchesContourScore β p q H cuts R := by
  classical
  let c i := pinnedPairBase β p q i / pinnedPairFactor β p q i (fun _ => false)
  have c0 (i) : 0 ≤ c i := div_nonneg
    (Finset.le_inf' _ _ (fun η _ => (pinnedPairFactor_pos hβ p q i η).le))
    (pinnedPairFactor_pos hβ p q i _).le
  have c1 (i) : c i ≤ 1 := (div_le_one (pinnedPairFactor_pos hβ p q i _)).mpr
    (Finset.inf'_le _ (Finset.mem_univ (fun _ => false)))
  unfold wilsonPinnedContourScore pinnedOffMatchesContourScore
  exact Finset.sum_le_sum (fun j _ => Finset.prod_le_prod_of_subset_of_le_one
    (pinned_cut_off_matches_subset H (R j)) (fun i _ => c0 i) (fun i _ _ => c1 i))

/-- Each active connection crosses every separating contour using
an interaction that touches unmatched records on both sides. -/
theorem wilson_pinned_connection_off_matches_exp_contour_score {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (H L D : Finset (PinnedLink N a n)) {J : Type*} (cuts : Finset J)
    (R : J → Finset (PinnedLink N a n))
    (left : ∀ j ∈ cuts, L ⊆ R j) (right : ∀ j ∈ cuts, Disjoint D (R j))
    (apart : ∀ j ∈ cuts, ∀ k ∈ cuts, j ≠ k →
      Disjoint (pinnedCutInteractionsOffMatches H (R j)) (pinnedCutInteractionsOffMatches H (R k))) :
    wilsonPinnedConnectionOffMatches β H L D p q ≤
      Real.exp (-pinnedOffMatchesContourScore β p q H cuts R) := by
  classical
  let c i := pinnedPairBase β p q i / pinnedPairFactor β p q i (fun _ => false)
  let K j := pinnedCutInteractionsOffMatches H (R j)
  have c0 (i) : 0 ≤ c i := div_nonneg
    (Finset.le_inf' _ _ (fun η _ => (pinnedPairFactor_pos hβ p q i η).le))
    (pinnedPairFactor_pos hβ p q i _).le
  have c1 (i) : c i ≤ 1 := (div_le_one (pinnedPairFactor_pos hβ p q i _)).mpr
    (Finset.inf'_le _ (Finset.mem_univ (fun _ => false)))
  have pay := pinned_reached_weight_le_disjoint_cuts hβ p L D q (pinnedUnmatchedSupport H) cuts K apart
    (by
      intro A hA j hj
      obtain ⟨v,hv,hr⟩ := (Finset.mem_filter.mp hA).2
      let rank (v : PinnedLink N a n) := if v ∈ R j then 0 else 1
      have outside : v ∉ R j := fun hm => Finset.disjoint_left.mp (right j hj) hv hm
      obtain ⟨i,hi,x,hx,y,hy,hin,hout⟩ :=
        reached_crosses_level (pinnedUnmatchedSupport H) rank 0
          (fun w hw => by simp [rank,left j hj hw]) hr (by simp [rank,outside])
      have on : x ∈ R j := by simpa [rank] using hin
      have off : y ∉ R j := fun hy => by simp [rank,hy] at hout
      exact ⟨i,Finset.mem_inter.mpr ⟨hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,hx,on⟩,⟨y,hy,off⟩⟩⟩⟩)
  change _ ≤ Real.exp (-(∑ j ∈ cuts,∏ i ∈ K j,c i))
  rw [← Finset.sum_neg_distrib,Real.exp_sum]
  exact pay.trans (Finset.prod_le_prod (fun _ _ =>
    sub_nonneg.mpr (Finset.prod_le_one (fun i _ => c0 i) (fun i _ => c1 i)))
    (fun j _ => by linarith only [Real.add_one_le_exp (-(∏ i ∈ K j,c i))]))

/-- A chord used to fund a collar includes only the part off
the already matched forest. -/
def pinnedOffMatchesChord (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (H : Finset (PinnedLink N a n))
    (v : PinnedLink N a n) : ℝ :=
  if v ∈ H then 0 else pinnedExchangeChord p q v

private theorem pinned_off_matches_chord_eq (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (H : Finset (PinnedLink N a n))
    (matched : ∀ v ∈ H, (pinnedHistoryLink p q v).1 = (pinnedHistoryLink p q v).2)
    (v : PinnedLink N a n) :
    pinnedOffMatchesChord p q H v = pinnedExchangeChord p q v := by
  by_cases hv : v ∈ H
  · simp [pinnedOffMatchesChord,pinnedExchangeChord,hv,matched v hv]
  · simp [pinnedOffMatchesChord,hv]

private def pinnedSpatialOffMatchesPairCharge (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (H : Finset (PinnedLink N a n))
    (t : Fin (N+1)) (f : SmallFace a n) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, if i = j then 0 else
    pinnedOffMatchesChord p q H (t,smallFaceMember f i)*
      pinnedOffMatchesChord p q H (t,smallFaceMember f j)

/-- Native plaquettes are paid by products of discrepancies on two
distinct occurrences. The half spatial weights are kept. -/
def pinnedOffMatchesPairCharge (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (H : Finset (PinnedLink N a n)) :
    PinnedInteraction N a n → ℝ
  | .inl _ => 0
  | .inr (j,.inl e) => β *
      (pinnedOffMatchesChord p q H (j.castSucc,e)*pinnedOffMatchesChord p q H (j.succ,e))
  | .inr (j,.inr (.inl f)) => (β/2)*pinnedSpatialOffMatchesPairCharge p q H j.castSucc f
  | .inr (j,.inr (.inr f)) => (β/2)*pinnedSpatialOffMatchesPairCharge p q H j.succ f

private theorem pinned_spatial_crossing_budget_le_off_matches_pair_charge
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (H R : Finset (PinnedLink N a n))
    (matched : ∀ v ∈ H, (pinnedHistoryLink p q v).1 = (pinnedHistoryLink p q v).2)
    (t : Fin (N+1)) (f : SmallFace a n) :
    pinnedSpatialCrossingBudget p q R t f ≤ pinnedSpatialOffMatchesPairCharge p q H t f := by
  unfold pinnedSpatialCrossingBudget pinnedSpatialOffMatchesPairCharge
  simp_rw [pinned_off_matches_chord_eq p q H matched]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases h : (t,smallFaceMember f i) ∈ R ∧ (t,smallFaceMember f j) ∉ R
  · obtain ⟨hi,hj⟩ := h
    have ne : i ≠ j := fun he => hj (he ▸ hi)
    simp only [hi,hj,ne,if_true,if_false,le_refl]
  · have zero :
        ((if (t,smallFaceMember f i) ∈ R then pinnedExchangeChord p q (t,smallFaceMember f i) else 0) *
         (if (t,smallFaceMember f j) ∈ R then 0 else pinnedExchangeChord p q (t,smallFaceMember f j))) = 0 := by
      by_cases hi : (t,smallFaceMember f i) ∈ R
      · have hj := not_not.mp (fun hn => h ⟨hi,hn⟩)
        simp [hi,hj]
      · simp [hi]
    rw [zero]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

private theorem pinned_log_charge_le_off_matches_pair_charge {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (H R : Finset (PinnedLink N a n))
    (matched : ∀ v ∈ H, (pinnedHistoryLink p q v).1 = (pinnedHistoryLink p q v).2)
    (i : PinnedInteraction N a n) (live : i ≠ .inl ()) :
    pinnedInteractionLogCharge β p q R i ≤ pinnedOffMatchesPairCharge β p q H i := by
  rcases i with i | ⟨j,e|f|f⟩
  · cases i
    exact (live rfl).elim
  · simpa only [pinnedOffMatchesPairCharge,pinned_off_matches_chord_eq p q H matched] using
      pinned_temporal_log_charge_bound hβ p q R j e
  · rw [pinned_spatial_log_charge_left]
    exact mul_le_mul_of_nonneg_left
      ((pinned_spatial_pair_action_bound p q R j.castSucc f).trans
        (pinned_spatial_crossing_budget_le_off_matches_pair_charge p q H R matched j.castSucc f))
      (div_nonneg hβ two_pos.le)
  · rw [pinned_spatial_log_charge_right]
    exact mul_le_mul_of_nonneg_left
      ((pinned_spatial_pair_action_bound p q R j.succ f).trans
        (pinned_spatial_crossing_budget_le_off_matches_pair_charge p q H R matched j.succ f))
      (div_nonneg hβ two_pos.le)

/-- The exact minimum over all local colorings is bounded below by
the exponential of the off-tree two-occurrence charge. -/
theorem pinned_pair_fraction_ge_off_matches_charge {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) (H : Finset (PinnedLink N a n))
    (matched : ∀ v ∈ H, (pinnedHistoryLink p q v).1 = (pinnedHistoryLink p q v).2)
    (i : PinnedInteraction N a n) (live : i ≠ .inl ()) :
    Real.exp (-pinnedOffMatchesPairCharge β p q H i) ≤
      pinnedPairBase β p q i / pinnedPairFactor β p q i (fun _ => false) := by
  classical
  let w := pinnedPairFactor β p q i (fun _ => false)
  have w0 : 0 < w := pinnedPairFactor_pos hβ p q i _
  apply (le_div_iff₀ w0).mpr
  unfold pinnedPairBase
  apply Finset.le_inf'
  intro η _
  let R : Finset (PinnedLink N a n) := Finset.univ.filter (fun v => η v = true)
  have mask : flip R (fun _ => false) = η := by
    funext v
    cases h : η v <;> simp [Foundations.Spectral.ReplicaCluster.flip,R,h]
  have charge := pinned_log_charge_le_off_matches_pair_charge hβ p q H R matched i live
  unfold pinnedInteractionLogCharge at charge
  rw [mask] at charge
  have η0 := pinnedPairFactor_pos hβ p q i η
  calc
    _ = Real.exp (-pinnedOffMatchesPairCharge β p q H i+Real.log w) := by
      rw [Real.exp_add,Real.exp_log w0]
    _ ≤ Real.exp (Real.log (pinnedPairFactor β p q i η)) := by
      apply Real.exp_le_exp.mpr
      change Real.log w - Real.log (pinnedPairFactor β p q i η) ≤ _ at charge
      linarith
    _ = _ := Real.exp_log η0

/-- On each actual collar the common weight pays the summed
off-tree two-occurrence charge. -/
theorem pinned_off_matches_contour_score_ge_pair_charges {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) (H : Finset (PinnedLink N a n))
    (matched : ∀ v ∈ H, (pinnedHistoryLink p q v).1 = (pinnedHistoryLink p q v).2)
    {J : Type*} (cuts : Finset J) (R : J → Finset (PinnedLink N a n))
    (vacuum : ∀ j ∈ cuts, (Sum.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractionsOffMatches H (R j)) :
    (∑ j ∈ cuts, Real.exp (-(∑ i ∈ pinnedCutInteractionsOffMatches H (R j),
      pinnedOffMatchesPairCharge β p q H i))) ≤ pinnedOffMatchesContourScore β p q H cuts R := by
  unfold pinnedOffMatchesContourScore
  apply Finset.sum_le_sum
  intro j hj
  rw [← Finset.sum_neg_distrib,Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun i hi =>
    pinned_pair_fraction_ge_off_matches_charge hβ p q H matched i (fun he => vacuum j hj (he ▸ hi)))

private theorem spatial_pairs_le_sq_sum (f : Fin 4 → ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, if i = j then 0 else f i*f j) ≤
      3*(∑ i : Fin 4,f i^2) := by
  simp [Fin.sum_univ_four]
  nlinarith only [
    sq_nonneg (f 0-f 1),sq_nonneg (f 0-f 2),sq_nonneg (f 0-f 3),
    sq_nonneg (f 1-f 2),sq_nonneg (f 1-f 3),sq_nonneg (f 2-f 3)]

/-- Bound the actual two-occurrence charge by assigning its price
to the two physical members. The spatial coefficient counts the
three possible partners of each plaquette slot. -/
theorem pinned_off_matches_pair_charge_le_squared_members {β : ℝ} (hβ : 0 ≤ β)
    (hn : 2 ≤ n.val) (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (H : Finset (PinnedLink N a n)) (i : PinnedInteraction N a n) :
    pinnedOffMatchesPairCharge β p q H i ≤
      (3*β/2)*(∑ v ∈ pinnedInteractionSupport i,pinnedOffMatchesChord p q H v^2) := by
  classical
  let d := pinnedOffMatchesChord p q H
  have h0 : 0 ≤ (3*β/2) := by positivity
  have squareBound (f : SmallFace a n) (t : Fin (N+1)) :
      (β/2)*pinnedSpatialOffMatchesPairCharge p q H t f ≤
        (3*β/2)*(∑ v ∈ (pinnedFaceLinks f).image (fun e => (t,e)), d v^2) := by
    have b := mul_le_mul_of_nonneg_left
      (spatial_pairs_le_sq_sum (fun j => d (t,smallFaceMember f j))) (div_nonneg hβ two_pos.le)
    change (β/2)*pinnedSpatialOffMatchesPairCharge p q H t f ≤
      (β/2)*(3*∑ j : Fin 4,d (t,smallFaceMember f j)^2) at b
    refine b.trans_eq ?_
    rw [Finset.sum_image (by intro e _ f _ h; exact congrArg Prod.snd h),
      pinned_face_links_eq_index_image,
      Finset.sum_image (by intro j _ k _ h; exact pinned_small_face_member_injective hn f h)]
    ring
  rcases i with i | ⟨j,e|f|f⟩
  · cases i
    exact mul_nonneg h0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · let x := d (j.castSucc,e)
    let y := d (j.succ,e)
    have ne : ((j.castSucc,e) : PinnedLink N a n) ≠ (j.succ,e) := by
      intro h
      have time := congrArg (fun v : PinnedLink N a n => v.1.val) h
      simp only [Fin.val_castSucc,Fin.val_succ] at time
      omega
    change β*(x*y) ≤ (3*β/2)*(∑ v ∈ ({(j.castSucc,e),(j.succ,e)} : Finset (PinnedLink N a n)),d v^2)
    rw [Finset.sum_pair ne]
    have h : x*y ≤ (3/2:ℝ)*(x^2+y^2) := by
      nlinarith only [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]
    exact (mul_le_mul_of_nonneg_left h hβ).trans_eq (by ring)
  · exact squareBound f j.castSucc
  · exact squareBound f j.succ


theorem pinned_off_matches_pair_charge_nonneg {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (H : Finset (PinnedLink N a n)) (i : PinnedInteraction N a n) :
    0 ≤ pinnedOffMatchesPairCharge β p q H i := by
  have d (v : PinnedLink N a n) : 0 ≤ pinnedOffMatchesChord p q H v := by
    unfold pinnedOffMatchesChord pinnedExchangeChord
    split_ifs <;> positivity
  have face (t : Fin (N+1)) (f : SmallFace a n) : 0 ≤ pinnedSpatialOffMatchesPairCharge p q H t f := by
    unfold pinnedSpatialOffMatchesPairCharge
    apply Finset.sum_nonneg
    intro k _
    apply Finset.sum_nonneg
    intro l _
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (d _) (d _)
  rcases i with _|⟨j,e|f|f⟩
  · exact le_rfl
  · exact mul_nonneg hβ (mul_nonneg (d _) (d _))
  · exact mul_nonneg (div_nonneg hβ two_pos.le) (face _ _)
  · exact mul_nonneg (div_nonneg hβ two_pos.le) (face _ _)

/-- Charge the actual directed action only on straddlers with
unmatched records on both sides. Interior records of a rebuilt
mask can all swap together, regardless of the mask's volume. -/
theorem pinned_contour_action_le_off_matches_pairs {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (H R : Finset (PinnedLink N a n))
    (matched : ∀ v ∈ H, (pinnedHistoryLink p q v).1 = (pinnedHistoryLink p q v).2)
    (vacuum : (Sum.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractionsOffMatches H R) :
    pinnedContourLogAction β p q R ≤
      ∑ i ∈ pinnedCutInteractionsOffMatches H R,pinnedOffMatchesPairCharge β p q H i := by
  classical
  have sub : pinnedUnmatchedCutInteractions p q R ⊆ pinnedCutInteractionsOffMatches H R := by
    intro i hi
    obtain ⟨_,⟨u,hu,huR,huNe⟩,v,hv,hvR,hvNe⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨u,Finset.mem_sdiff.mpr ⟨hu,fun hh => huNe (matched u hh)⟩,huR⟩,
      ⟨v,Finset.mem_sdiff.mpr ⟨hv,fun hh => hvNe (matched v hh)⟩,hvR⟩⟩
  rw [pinned_contour_log_action_on_unmatched]
  refine (Finset.sum_le_sum (fun i hi =>
    pinned_log_charge_le_off_matches_pair_charge hβ p q H R matched i
      (fun he => vacuum (he ▸ sub hi)))).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _ => pinned_off_matches_pair_charge_nonneg hβ p q H i)


/-- A later edit can exchange the whole support of an earlier
straddling factor modulo exact matches. This leaves the earlier
action unchanged, including when the earlier mask intersects the
later edit. -/
theorem pinned_contour_action_fixed_by_covered_swap
    (β : ℝ) (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (H R D : Finset (PinnedLink N a n)) (safe : Disjoint D (pinnedDisagreement N p))
    (matched : ∀ v ∈ H, (pinnedHistoryLink p q v).1 = (pinnedHistoryLink p q v).2)
    (covers : ∀ i ∈ pinnedCutInteractions R, ∀ v ∈ pinnedInteractionSupport i, v ∉ H → v ∈ D) :
    pinnedContourLogAction β p (exchangePinnedHistory D q) R = pinnedContourLogAction β p q R := by
  unfold pinnedContourLogAction
  apply Finset.sum_congr rfl
  intro i hi
  have eq (η : PinnedLink N a n → Bool) :
      pinnedPairFactor β p (exchangePinnedHistory D q) i η = pinnedPairFactor β p q i η := by
    rw [pinnedPairFactor_exchange β p q D safe]
    refine (pinned_pair_factor_congr_on_disagreement β p q i _ (fun v => !η v) ?_).trans
      (pinnedPairFactor_even β p q i η)
    intro v hv ne
    have inside := covers i hi v hv (fun hh => ne (matched v hh))
    simp [Foundations.Spectral.ReplicaCluster.flip,inside]
  unfold pinnedInteractionLogCharge
  rw [eq,eq]


/-- Repainting and exchanging a later, enclosing cut need only
cover the unmatched support of the earlier active plaquettes.
A geometrically straddling plaquette with a matched side has no
earlier charge to preserve. -/
theorem pinned_contour_action_fixed_by_off_matches_cover
    (β : ℝ) (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (H R D : Finset (PinnedLink N a n)) (safe : Disjoint D (pinnedDisagreement N p))
    (matched : ∀ v ∈ H, (pinnedHistoryLink p q v).1 = (pinnedHistoryLink p q v).2)
    (covers : ∀ i ∈ pinnedCutInteractionsOffMatches H R, pinnedUnmatchedSupport H i ⊆ D) :
    pinnedContourLogAction β p (exchangePinnedHistory D q) R = pinnedContourLogAction β p q R := by
  classical
  let r := exchangePinnedHistory D q
  have same (v : PinnedLink N a n) :
      (pinnedHistoryLink p r v).1 ≠ (pinnedHistoryLink p r v).2 ↔
      (pinnedHistoryLink p q v).1 ≠ (pinnedHistoryLink p q v).2 := by
    simp only [r,pinnedHistoryLink_exchange p q D safe]
    split_ifs
    · exact ⟨Ne.symm,Ne.symm⟩
    · rfl
  have active : pinnedUnmatchedCutInteractions p r R = pinnedUnmatchedCutInteractions p q R := by
    ext i
    simp only [pinnedUnmatchedCutInteractions,Finset.mem_filter,same]
  rw [pinned_contour_log_action_on_unmatched β p _ R,
    pinned_contour_log_action_on_unmatched β p q R,active]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨_,⟨u,hu,huR,une⟩,⟨v,hv,hvR,vne⟩⟩ := Finset.mem_filter.mp hi
  have charged : i ∈ pinnedCutInteractionsOffMatches H R := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,⟨u,Finset.mem_sdiff.mpr ⟨hu,fun hm => une (matched u hm)⟩,huR⟩,
      ⟨v,Finset.mem_sdiff.mpr ⟨hv,fun hm => vne (matched v hm)⟩,hvR⟩⟩
  have eq (η : PinnedLink N a n → Bool) : pinnedPairFactor β p r i η = pinnedPairFactor β p q i η := by
    rw [pinnedPairFactor_exchange β p q D safe]
    refine (pinned_pair_factor_congr_on_disagreement β p q i _ (fun w => !η w) ?_).trans
      (pinnedPairFactor_even β p q i η)
    intro w hw ne
    have inside := covers i charged (Finset.mem_sdiff.mpr ⟨hw,fun h => ne (matched w h)⟩)
    simp [Foundations.Spectral.ReplicaCluster.flip,inside]
  unfold pinnedInteractionLogCharge
  rw [eq,eq]

open Classical in
/-- On each interaction, complementing all unmatched colors leaves
the Wilson factor unchanged. Thus an edit whose difference from
another cut has no off-tree crossing has the same signed action.
The interior changed records can still carry different values. -/
theorem pinned_contour_action_eq_of_off_tree_parity
    (β : ℝ) (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (H R S : Finset (PinnedLink N a n))
    (matched : ∀ v ∈ H, (pinnedHistoryLink p q v).1 = (pinnedHistoryLink p q v).2)
    (quiet : pinnedCutInteractionsOffMatches H (R ∆ S) = ∅) :
    pinnedContourLogAction β p q R = pinnedContourLogAction β p q S := by
  have whole (U : Finset (PinnedLink N a n)) :
      pinnedContourLogAction β p q U = ∑ i : PinnedInteraction N a n,
        pinnedInteractionLogCharge β p q U i := by
    unfold pinnedContourLogAction
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ off
    unfold pinnedInteractionLogCharge
    rw [pinned_pair_factor_off_contour β p q U i off (fun _ => false),sub_self]
  rw [whole R,whole S]
  apply Finset.sum_congr rfl
  intro i _
  unfold pinnedInteractionLogCharge
  congr 2
  rcases Classical.em (∃ v ∈ pinnedUnmatchedSupport H i, v ∈ R ∆ S) with some|none
  · have all (v) (hv : v ∈ pinnedUnmatchedSupport H i) : v ∈ R ∆ S := by
      by_contra h
      have mem : i ∈ pinnedCutInteractionsOffMatches H (R ∆ S) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,some,v,hv,h⟩
      rw [quiet] at mem
      exact Finset.notMem_empty _ mem
    refine (pinned_pair_factor_congr_on_disagreement β p q i _ (fun v => !flip S (fun _ => false) v) ?_).trans
      (pinnedPairFactor_even β p q i _)
    intro v hv ne
    have hx := all v (Finset.mem_sdiff.mpr ⟨hv,fun h => ne (matched v h)⟩)
    rcases Finset.mem_symmDiff.mp hx with ⟨a,b⟩|⟨a,b⟩ <;>
      simp [Foundations.Spectral.ReplicaCluster.flip,a,b]
  · apply pinned_pair_factor_congr_on_disagreement
    intro v hv ne
    have off : v ∉ R ∆ S := fun h =>
      none ⟨v,Finset.mem_sdiff.mpr ⟨hv,fun h => ne (matched v h)⟩,h⟩
    by_cases a : v ∈ R <;> by_cases b : v ∈ S <;>
      simp [Foundations.Spectral.ReplicaCluster.flip,Finset.mem_symmDiff,a,b] at off ⊢

/-- A native interaction keeps its signed log charge when all its
unmatched colors agree with a local representative, up to a full
swap of the two sheets on that interaction. -/
theorem pinned_interaction_log_charge_eq_of_unmatched_colors
    (β : ℝ) {p : WilsonSlicePair a n} {q : Fin N → WilsonSlicePair a n}
    {H R P : Finset (PinnedLink N a n)} (i : PinnedInteraction N a n)
    (matched : ∀ v ∈ H, (pinnedHistoryLink p q v).1 = (pinnedHistoryLink p q v).2)
    (colors : (∀ v ∈ pinnedUnmatchedSupport H i, v ∈ P ↔ v ∈ R) ∨
      (∀ v ∈ pinnedUnmatchedSupport H i, v ∈ P ↔ v ∉ R)) :
    pinnedInteractionLogCharge β p q R i = pinnedInteractionLogCharge β p q P i := by
  classical
  let color (D : Finset (PinnedLink N a n)) := Foundations.Spectral.ReplicaCluster.flip D (fun _ => false)
  have loc := pinned_pair_factor_local_unmatched β p q H matched
  have fact : pinnedPairFactor β p q i (color R) = pinnedPairFactor β p q i (color P) := by
    rcases colors with same|opposite
    · apply loc i (color R) (color P)
      intro v hv
      by_cases h : v ∈ R
      · simp [color,Foundations.Spectral.ReplicaCluster.flip,h,(same v hv).mpr h]
      · have off : v ∉ P := fun e => h ((same v hv).mp e)
        simp [color,Foundations.Spectral.ReplicaCluster.flip,h,off]
    · refine (loc i (color R) (fun v => !color P v) ?_).trans (pinnedPairFactor_even β p q i (color P))
      intro v hv
      by_cases h : v ∈ R
      · have off : v ∉ P := fun e => (opposite v hv).mp e h
        simp [color,Foundations.Spectral.ReplicaCluster.flip,h,off]
      · simp [color,Foundations.Spectral.ReplicaCluster.flip,h,(opposite v hv).mpr h]
  unfold pinnedInteractionLogCharge
  exact congrArg (fun x => _-Real.log x) fact


end
end Foundations.Substitutions.WilsonTick
