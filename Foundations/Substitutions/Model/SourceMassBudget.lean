import Foundations.Substitutions.Model.PacketEscape
import Foundations.Substitutions.Dynamics.SourceChoiceCounting

/-!
# A one-unit counting budget for complete overlap graphs

An independently constructed closed class contributes one unit for its source,
however many paths or closed classes that source owns. A trial potential gives
an upper estimate using one row at a time. The potential and upper estimate
can be supplied before the NC verdict is known.
-/

namespace PisotSpec.SourceMassBudget

open Foundations.Substitutions.Model
open Foundations.Substitutions.Dynamics.SurvivalMass
open Filter
open scoped Topology
noncomputable section
open Classical

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Include zero so a source with empty reachable NC carrier has zero mass. -/
def peak {V : Type*} [Fintype V] (f : V → ℝ) : ℝ :=
  (insert 0 (Finset.univ.image f)).max' (Finset.insert_nonempty _ _)

theorem peak_nonneg {V : Type*} [Fintype V] (f : V → ℝ) : 0 ≤ peak f :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem le_peak {V : Type*} [Fintype V] (f : V → ℝ) (s : V) : f s ≤ peak f :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ s)))

theorem peak_le {V : Type*} [Fintype V] {f : V → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ s, f s ≤ b) : peak f ≤ b := by
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hmem
  · exact hb
  · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hmem
    exact h s

variable (K : Kernel V Unit E)

def surviving (k : ℕ) := peak (K.survival () k)

theorem surviving_le_one (k : ℕ) : surviving K k ≤ 1 :=
  peak_le zero_le_one (K.survival_le_one () k)

theorem surviving_antitone : Antitone (surviving K) := by
  intro n m h
  apply peak_le (peak_nonneg _)
  intro s
  let _ : Nonempty V := ⟨s⟩
  exact (survival_antitone K () n m h s).trans (le_peak _ s)

theorem surviving_of_closed (closed : HasClosedClass K ()) (k : ℕ) : surviving K k = 1 := by
  obtain ⟨T, ⟨v, hv⟩, rows⟩ := closed
  have full : ∀ j, ∀ s ∈ T, K.survival () j s = 1 := by
    intro j
    induction j with
    | zero => intros; rfl
    | succ j ih =>
      intro s hs
      change (∑ e, K.weight s () e * K.survival () j (K.target s () e)) = 1
      rw [← (rows s hs).1]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : K.weight s () e = 0
      · simp [he]
      · rw [ih _ ((rows s hs).2 e (lt_of_le_of_ne (K.nonneg s () e) (Ne.symm he))), mul_one]
  exact le_antisymm (surviving_le_one K k) ((full k v hv) ▸ le_peak (K.survival () k) v)

/-- One-sided defect of a trial potential. All positive-weight emissions
of the chosen source contribute to its local transfer. -/
def residual (f : V → ℝ) : ℝ := peak (fun s => 1 + K.transfer () f s - f s)

theorem unit_le_residual (closed : HasClosedClass K ()) (f : V → ℝ) : 1 ≤ residual K f := by
  obtain ⟨T, hne, rows⟩ := closed
  obtain ⟨s, hs, least⟩ := T.exists_min_image f hne
  have each (e : E) : K.weight s () e * f s ≤ K.weight s () e * f (K.target s () e) := by
    by_cases h : K.weight s () e = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left
        (least _ ((rows s hs).2 e (lt_of_le_of_ne (K.nonneg s () e) (Ne.symm h)))) (K.nonneg s () e)
  have avg := Finset.sum_le_sum (s := Finset.univ) (fun e _ => each e)
  rw [← Finset.sum_mul, (rows s hs).1, one_mul] at avg
  change f s ≤ K.transfer () f s at avg
  have h := le_peak (fun t => 1 + K.transfer () f t - f t) s
  change 1 ≤ peak _
  linarith

theorem exposure_le_trial (f : V → ℝ) (hf : ∀ s, 0 ≤ f s) (k : ℕ) :
    ∀ s, K.exposure () k s ≤ f s + k * residual K f := by
  induction k with
  | zero => intro s; simpa [Kernel.exposure_zero] using hf s
  | succ k ih =>
    intro s
    have hc : 0 ≤ (k : ℝ) * residual K f := mul_nonneg (Nat.cast_nonneg _) (peak_nonneg _)
    have constant := K.transfer_iterate_le_survival () 1 ((k : ℝ) * residual K f)
      (fun _ => (k : ℝ) * residual K f) (fun _ => le_rfl) s
    simp only [Function.iterate_one] at constant
    have hconst := constant.trans (mul_le_of_le_one_right hc (K.survival_le_one () 1 s))
    have inc := K.transfer_mono () ih s
    rw [K.transfer_add] at inc
    have balance := K.transfer_exposure () k s
    have loc := le_peak (fun t => 1 + K.transfer () f t - f t) s
    change 1 + K.transfer () f s - f s ≤ residual K f at loc
    rw [K.exposure_succ, Nat.cast_succ]
    linarith

/-- The finite-depth upper bound has the direction needed for exhaustion.
Only nonnegativity of the trial potential is required. -/
theorem surviving_le_trial (f : V → ℝ) (hf : ∀ s, 0 ≤ f s) {k : ℕ} (hk : 0 < k) :
    surviving K k ≤ residual K f + peak f / k := by
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  apply peak_le (add_nonneg (peak_nonneg _) (div_nonneg (peak_nonneg _) kp.le))
  intro s
  let _ : Nonempty V := ⟨s⟩
  have lower : ∑ _j ∈ Finset.range k, K.survival () k s ≤ K.exposure () k s :=
    Finset.sum_le_sum fun j hj => survival_antitone K () j k (Nat.le_of_lt (Finset.mem_range.mp hj)) s
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at lower
  have budget := exposure_le_trial K f hf k s
  have cap := le_peak f s
  change K.survival () k s ≤ residual K f + peak f / (k : ℝ)
  rw [← sub_le_iff_le_add', le_div_iff₀ kp]
  nlinarith only [lower, budget, cap]

/-- Markov's bound on one physical dwell block can be iterated. Each
source contributes at most one half per block of 2T steps whenever its
nonnegative trial has zero residual and height at most the integer T. -/
theorem dyadic_survival_bound (f : V → ℝ) (hf : ∀ s, 0 ≤ f s) {T : ℕ} (hT : 0 < T)
    (cap : ∀ s, f s ≤ T) (exactDrift : residual K f = 0) (k : ℕ) :
    surviving K k ≤ (1 / 2 : ℝ) ^ (k / (2*T)) := by
  have tp : (0 : ℝ) < T := by exact_mod_cast hT
  have h := surviving_le_trial K f hf (show 0 < 2*T by omega)
  rw [exactDrift,zero_add] at h
  have half : surviving K (2*T) ≤ (1/2 : ℝ) := by
    refine h.trans ((div_le_iff₀ (by positivity : 0 < ((2*T : ℕ) : ℝ))).mpr ?_)
    push_cast
    linarith [peak_le tp.le cap]
  have block (s : V) := (le_peak (K.survival () (2*T)) s).trans half
  apply (surviving_antitone K (show (2*T)*(k/(2*T)) ≤ k from Nat.mul_div_le _ _)).trans
  apply peak_le (by positivity)
  exact K.survival_block_bound () (2*T) (1/2) (by positivity) block (k/(2*T))

def verdict : ℝ := if HasClosedClass K () then 1 else 0

/-- The upper certificate is sharp. On a leaking finite carrier, scaled
finite-horizon exposure gives zero residual. A closed source attains one. -/
theorem exists_exact_trial : ∃ f : V → ℝ, (∀ s, 0 ≤ f s) ∧ residual K f = verdict K := by
  by_cases closed : HasClosedClass K ()
  · refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
    rw [verdict, if_pos closed]
    refine le_antisymm (peak_le zero_le_one fun s => ?_) (unit_le_residual K closed _)
    simp [Kernel.transfer]
  · rw [verdict, if_neg closed]
    cases isEmpty_or_nonempty V with
    | inl empty =>
      exact ⟨fun _ => 0, fun s => isEmptyElim s, le_antisymm
        (peak_le le_rfl (fun s => isEmptyElim s)) (peak_nonneg _)⟩
    | inr ne =>
      have all := not_not.mp (fun h => closed ((closed_class_iff_not_all_reachable K ()).mpr h))
      obtain ⟨h,q,_,hlt,loss⟩ := reachable_gives_uniform_block K () all
      let c : ℝ := (1 - q)⁻¹
      have cp : 0 < c := inv_pos.mpr (sub_pos.mpr hlt)
      have cancel : c * (1 - q) = 1 := inv_mul_cancel₀ (sub_pos.mpr hlt).ne'
      refine ⟨fun s => c * K.exposure () h s,
        fun s => mul_nonneg cp.le (Finset.sum_nonneg fun j _ => K.survival_nonneg () j s), ?_⟩
      apply le_antisymm _ (peak_nonneg _)
      apply peak_le le_rfl
      intro s
      rw [K.transfer_mul_const, K.transfer_exposure]
      have scaled := mul_le_mul_of_nonneg_left (loss s) cp.le
      linarith

theorem verdict_le_surviving (k : ℕ) : verdict K ≤ surviving K k := by
  unfold verdict
  split_ifs with h
  · rw [surviving_of_closed K h]
  · exact peak_nonneg _

theorem verdict_le_residual (f : V → ℝ) : verdict K ≤ residual K f := by
  unfold verdict
  split_ifs with h
  · exact unit_le_residual K h f
  · exact peak_nonneg _

theorem surviving_tendsto : Tendsto (surviving K) atTop (𝓝 (verdict K)) := by
  obtain ⟨f,hf,exactCost⟩ := exists_exact_trial K
  have htail : Tendsto (fun k : ℕ => peak f / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := (tendsto_const_nhds (x := verdict K)).add htail
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall (verdict_le_surviving K)
  · filter_upwards [eventually_gt_atTop 0] with k hk
    rw [← exactCost]
    exact surviving_le_trial K f hf hk

section Family

variable {X : Type*} {Node Edge : X → Type*}
    [∀ x, Fintype (Node x)] [∀ x, Fintype (Edge x)]
    (rows : ∀ x, Kernel (Node x) Unit (Edge x)) (sources : Finset X)

def badSources : Finset X := sources.filter (fun x => HasClosedClass (rows x) ())
def total (k : ℕ) : ℝ := ∑ x ∈ sources, surviving (rows x) k
def totalResidual (trial : ∀ x, Node x → ℝ) : ℝ := ∑ x ∈ sources, residual (rows x) (trial x)

theorem sum_verdict : (∑ x ∈ sources, verdict (rows x)) = ((badSources rows sources).card : ℝ) := by
  simp [verdict, badSources]

theorem total_tendsto : Tendsto (total rows sources) atTop (𝓝 ((badSources rows sources).card : ℝ)) := by
  rw [← sum_verdict]
  exact tendsto_finsetSum _ (fun x _ => surviving_tendsto (rows x))

theorem count_le_total (k : ℕ) : ((badSources rows sources).card : ℝ) ≤ total rows sources k := by
  rw [← sum_verdict]
  exact Finset.sum_le_sum fun x _ => verdict_le_surviving (rows x) k

theorem total_antitone : Antitone (total rows sources) := fun _ _ h =>
  Finset.sum_le_sum fun x _ => surviving_antitone (rows x) h

/-- One whole unit remains for each missing source, regardless of the
number of its closed classes. A strict inequality at one finite depth is
necessary and sufficient for exact exhaustion by a sound construction. -/
theorem one_unit_iff {C : Finset X} (sound : C ⊆ badSources rows sources) :
    C = badSources rows sources ↔ ∃ k, total rows sources k < C.card + (1 : ℝ) := by
  constructor
  · rintro rfl
    exact ((total_tendsto rows sources).eventually_lt_const (by linarith)).exists
  · rintro ⟨k, hk⟩
    apply Finset.eq_of_subset_of_card_le sound
    have h := (count_le_total rows sources k).trans_lt hk
    exact Nat.le_of_lt_succ (show (badSources rows sources).card < C.card + 1 by exact_mod_cast h)

theorem count_le_totalResidual (trial : ∀ x, Node x → ℝ) :
    ((badSources rows sources).card : ℝ) ≤ totalResidual rows sources trial := by
  rw [← sum_verdict]
  exact Finset.sum_le_sum fun x _ => verdict_le_residual (rows x) _

theorem total_le_residual_budget (trial : ∀ x, Node x → ℝ) (pos : ∀ x, ∀ s, 0 ≤ trial x s)
    {k : ℕ} (hk : 0 < k) :
    total rows sources k ≤ totalResidual rows sources trial + (∑ x ∈ sources, peak (trial x)) / k := by
  have h := Finset.sum_le_sum (s := sources) (fun x _ => surviving_le_trial (rows x) (trial x) (pos x) hk)
  simpa [total, totalResidual, Finset.sum_add_distrib, Finset.sum_div] using h

/-- Convert row certificates to a finite depth without evaluating a matrix
power at that depth. Each labelled source occurs exactly once. -/
theorem finite_budget_threshold {C : Finset X} (sound : C ⊆ badSources rows sources)
    (trial : ∀ x, Node x → ℝ) (pos : ∀ x s, 0 ≤ trial x s)
    {k : ℕ} (hk : 0 < k)
    (margin : (∑ x ∈ sources, peak (trial x)) <
      ((C.card : ℝ) + 1 - totalResidual rows sources trial) * k) :
    total rows sources k < (C.card : ℝ) + 1 ∧ C = badSources rows sources := by
  have frac := (div_lt_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)).mpr margin
  have upper := total_le_residual_budget rows sources trial pos hk
  have h : total rows sources k < (C.card : ℝ) + 1 := by linarith
  exact ⟨h,(one_unit_iff rows sources sound).mpr ⟨k,h⟩⟩

/-- A certificate consisting of one-sided row inequalities suffices. -/
theorem exhaustion_of_trial {C : Finset X} (sound : C ⊆ badSources rows sources)
    (trial : ∀ x, Node x → ℝ) (budget : totalResidual rows sources trial < C.card + (1 : ℝ)) :
    C = badSources rows sources := by
  apply Finset.eq_of_subset_of_card_le sound
  have h := (count_le_totalResidual rows sources trial).trans_lt budget
  exact Nat.le_of_lt_succ (show (badSources rows sources).card < C.card + 1 by exact_mod_cast h)

theorem exact_residual_attained : ∃ trial : ∀ x, Node x → ℝ,
    (∀ x s, 0 ≤ trial x s) ∧ totalResidual rows sources trial = ((badSources rows sources).card : ℝ) := by
  choose trial pos eq using fun x => exists_exact_trial (rows x)
  exact ⟨trial,pos,(Finset.sum_congr rfl (fun x _ => eq x)).trans (sum_verdict rows sources)⟩

end Family

namespace Packet

variable {Label V : Type*} [DecidableEq Label] [Fintype V] [DecidableEq V]
    (C : CompletePacket Label V ℝ) (seeds : Finset V)

def step (s t : V) : Prop := ∃ e ∈ C.children s, C.target s e.1 = t

def live : Finset C.NC :=
  Finset.univ.filter fun s => s.val ∈ SourceChoiceCounting.reachable (step C) seeds

theorem live_iff (i : C.NC) : i ∈ live C seeds ↔
    i.val ∈ SourceChoiceCounting.reachable (step C) seeds := by simp [live]

/-- Accept any closed NC component reachable in the full indexed graph.
A seed can reach a coincidence on another branch. -/
def owns : Prop :=
  ∃ T : Finset V, (∀ t ∈ T, C.coincidence t = false) ∧
    (∀ s ∈ T, ∀ t, step C s t → t ∈ T) ∧
    ∃ t ∈ T, t ∈ SourceChoiceCounting.reachable (step C) seeds

theorem positive_iff (i j : C.NC) : 0 < C.neutralSurvival i j ↔ step C i.val j.val :=
  ⟨fun h => C.child_of_full_entry_positive _ _ h, fun h => C.full_entry_positive_of_child _ _ h⟩

theorem positive_stays {i j : C.NC} (hi : i ∈ live C seeds) (hp : 0 < C.neutralSurvival i j) :
    j ∈ live C seeds := (live_iff C seeds j).mpr
  (SourceChoiceCounting.reachable_step _ seeds ((live_iff C seeds i).mp hi) ((positive_iff C i j).mp hp))

/-- Weighted edges to the same state keep their original occurrence count.
The fallback target only occurs with weight zero. -/
def kernel : Kernel (live C seeds) Unit C.NC where
  target i _ j := if h : j ∈ live C seeds then ⟨j,h⟩ else i
  weight i _ j := C.neutralSurvival i.val j
  nonneg i _ j := C.survival_nonnegative i.val j
  row_le i _ := C.survival_substochastic i.val

theorem full_row_iff (i : C.NC) :
    (∑ j : C.NC, C.neutralSurvival i j) = 1 ↔ ∀ t, step C i.val t → C.coincidence t = false := by
  have balance := C.survival_absorption_row i
  constructor
  · intro full t edge
    by_contra coin
    let j : C.Coin := ⟨t,coin⟩
    have pos := C.full_entry_positive_of_child i.val j.val edge
    have lim : survivalMatrix C.system.beta C.mass (fun a b => (C.countMatrix a b : ℝ)) i.val j.val
        ≤ C.absorptionFraction i :=
      Finset.single_le_sum (fun u _ => C.full_entry_nonnegative i.val u.val) (Finset.mem_univ j)
    linarith
  · intro none
    have allzero : C.absorptionFraction i = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      apply le_antisymm _ (C.full_entry_nonnegative i.val j.val)
      by_contra! pos
      exact j.property (none j.val (C.child_of_full_entry_positive i.val j.val pos))
    linarith

theorem kernel_closed_iff_owns : HasClosedClass (kernel C seeds) () ↔ owns C seeds := by
  constructor
  · rintro ⟨S,⟨v,hv⟩,hS⟩
    let node : (live C seeds) → V := fun t => t.val.val
    refine ⟨S.image node, ?_, ?_, node v, Finset.mem_image_of_mem _ hv, (live_iff C seeds _).mp v.property⟩
    · intro t ht
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact i.val.property
    · intro s hs t edge
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      have nc := (full_row_iff C i.val).mp (hS i hi).1 t edge
      let j : C.NC := ⟨t,nc⟩
      have pos := (positive_iff C i.val j).mpr edge
      have member := positive_stays C seeds i.property pos
      have keep := (hS i hi).2 j pos
      have hj : (⟨j,member⟩ : live C seeds) ∈ S := by simpa [kernel,member] using keep
      exact Finset.mem_image_of_mem node hj
  · rintro ⟨T,noncoin,closed,v,hv,hr⟩
    let S := Finset.univ.filter fun s : live C seeds => s.val.val ∈ T
    let j : C.NC := ⟨v,noncoin v hv⟩
    let v' : live C seeds := ⟨j,(live_iff C seeds j).mpr hr⟩
    refine ⟨S,⟨v',Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩,?_⟩
    intro s hs
    have hT : s.val.val ∈ T := (Finset.mem_filter.mp hs).2
    refine ⟨(full_row_iff C _).mpr (fun t e => noncoin t (closed _ hT t e)),?_⟩
    intro t pos
    have edge := (positive_iff C s.val t).mp pos
    have member := positive_stays C seeds s.property pos
    have ht := closed _ hT t.val edge
    simpa [kernel,member,S] using ht

theorem transfer_restrict (f : C.NC → ℝ) (s : live C seeds) :
    (kernel C seeds).transfer () (fun t => f t.val) s =
      ∑ j : C.NC, C.neutralSurvival s.val j * f j := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ live C seeds
  · simp [kernel,hj]
  · have zero : C.neutralSurvival s.val j = 0 := le_antisymm
      (le_of_not_gt fun pos => hj (positive_stays C seeds s.property pos)) (C.survival_nonnegative _ _)
    simp [kernel,zero]

/-- Mass-scaled Poisson inequality. Its left side uses only the original
indexed row and can be checked in the ordered embedding of Q(beta).
The potential Q is in units of overlap length. -/
theorem residual_le_of_mass_rows (Q : C.NC → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (row : ∀ s : live C seeds,
      C.system.beta * C.mass s.val.val +
        (∑ j : C.NC, (C.countMatrix s.val.val j.val : ℝ) * Q j) ≤
      C.system.beta * Q s.val + b * (C.system.beta * C.mass s.val.val)) :
    residual (kernel C seeds) (fun s => Q s.val / C.mass s.val.val) ≤ b := by
  apply peak_le hb
  intro s
  rw [transfer_restrict C seeds (fun t => Q t / C.mass t.val) s]
  have mass := C.mass_positive s.val.val
  have beta : 0 < C.system.beta := lt_trans zero_lt_one C.beta_gt_one
  have sum : (∑ j : C.NC, C.neutralSurvival s.val j * (Q j / C.mass j.val)) =
      (∑ j : C.NC, (C.countMatrix s.val.val j.val : ℝ) * Q j) / (C.system.beta * C.mass s.val.val) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    change (_ * C.mass j.val / (C.system.beta * C.mass s.val.val)) * (Q j / C.mass j.val) = _
    field_simp [beta.ne',mass.ne',(C.mass_positive j.val).ne']
    simp [CompletePacket.ncCountMatrix,mul_comm]
  rw [sum]
  have eqn (S : ℝ) : 1 + S / (C.system.beta * C.mass s.val.val) - Q s.val / C.mass s.val.val =
      (C.system.beta * C.mass s.val.val + S - C.system.beta * Q s.val) /
        (C.system.beta * C.mass s.val.val) := by field_simp
  rw [eqn, div_le_iff₀ (mul_pos beta mass)]
  linarith [row s]

/-- A physical coincidence removes the mass of one entire original tile. -/
theorem coin_mass (j : C.Coin) : C.mass j.val = C.system.length (C.state j.val).plusLabel := by
  have coin := Bool.eq_true_of_not_eq_false j.property
  obtain ⟨label,aligned⟩ := of_decide_eq_true coin
  have left : (C.state j.val).minusLeft = (C.state j.val).plusLeft := sub_eq_zero.mp aligned
  simp [CompletePacket.mass, PairedOccurrenceEnumeration.stateMass,
    PairedOccurrenceEnumeration.intervalOverlap,left,← label,(C.length_positive _).le]

/-- Write the trial as Q_s = B m_s - c_s. The available credit is the
sum from all NC occurrences plus B times the mass of whole coincident tiles.
A local bound against this credit yields zero residual on the entire source. -/
theorem zero_residual_of_credit (B : ℝ) (credit : C.NC → ℝ)
    (funded : ∀ s : live C seeds,
      C.system.beta * (C.mass s.val.val + credit s.val) ≤
        (∑ j : C.NC, (C.countMatrix s.val.val j.val : ℝ) * credit j) +
          B * (∑ j : C.Coin, (C.countMatrix s.val.val j.val : ℝ) *
            C.system.length (C.state j.val).plusLabel)) :
    residual (kernel C seeds) (fun s => (B * C.mass s.val.val - credit s.val) / C.mass s.val.val) = 0 := by
  apply le_antisymm _ (peak_nonneg _)
  apply residual_le_of_mass_rows C seeds (fun j => B * C.mass j.val - credit j) 0 le_rfl
  intro s
  have part := (Fintype.sum_subtype_add_sum_subtype (fun t => C.coincidence t = false)
    (fun t => (C.countMatrix s.val.val t : ℝ) * C.mass t)).trans (C.complete_mass_row s.val.val)
  change (∑ j : C.NC, (C.countMatrix s.val.val j.val : ℝ) * C.mass j.val) +
    (∑ j : C.Coin, (C.countMatrix s.val.val j.val : ℝ) * C.mass j.val) =
      C.system.beta * C.mass s.val.val at part
  simp_rw [← coin_mass C] at funded
  have split : (∑ j : C.NC, (C.countMatrix s.val.val j.val : ℝ) * (B * C.mass j.val - credit j)) =
      B * (∑ j : C.NC, (C.countMatrix s.val.val j.val : ℝ) * C.mass j.val) -
          ∑ j : C.NC, (C.countMatrix s.val.val j.val : ℝ) * credit j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [split]
  nlinarith only [funded s, congrArg (B * ·) part]

end Packet
end
end PisotSpec.SourceMassBudget
