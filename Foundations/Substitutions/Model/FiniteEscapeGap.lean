import Foundations.Substitutions.Dynamics.SurvivalMass

/-! A finite block of strictly positive absorption excludes nonzero
fixed vectors. The proof retains every edge and does not assume a global
Pisot coincidence theorem. -/
namespace Foundations.Substitutions.Model

open Foundations.Substitutions.Dynamics.SurvivalMass

variable {Node Act Edge : Type*} [Fintype Node] [Nonempty Node] [Fintype Edge]

/-- A finite directed path to a row with positive absorption. -/
inductive ReachesAbsorption (K : Kernel Node Act Edge) (a : Act) : Node → Prop
  | atLoss (s : Node) (loss : (∑ e, K.weight s a e) < 1) : ReachesAbsorption K a s
  | previous (s t : Node) (e : Edge) (positive : 0 < K.weight s a e)
      (target : K.target s a e=t) (later : ReachesAbsorption K a t) : ReachesAbsorption K a s

theorem survival_antitone (K : Kernel Node Act Edge) (a : Act) (n m : ℕ) (ordered : n ≤ m)
    (s : Node) : K.survival a m s ≤ K.survival a n s := by
  induction m,ordered using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (K.survival_antitone_step a m s).trans ih

theorem reaches_absorption_has_loss (K : Kernel Node Act Edge) (a : Act) (s : Node)
    (reachable : ReachesAbsorption K a s) : ∃ n, K.survival a n s < 1 := by
  induction reachable with
  | atLoss s loss =>
      refine ⟨1,?_⟩
      simpa [Kernel.survival,Kernel.transfer] using loss
  | previous s t e positive target later ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨n+1,?_⟩
      have each (j : Edge) : K.weight s a j*K.survival a n (K.target s a j) ≤ K.weight s a j := by
        simpa using mul_le_mul_of_nonneg_left (K.survival_le_one a n (K.target s a j)) (K.nonneg s a j)
      have one : K.weight s a e*K.survival a n (K.target s a e) < K.weight s a e := by
        rw [target]
        simpa using mul_lt_mul_of_pos_left hn positive
      have total : (∑ j, K.weight s a j*K.survival a n (K.target s a j)) < ∑ j, K.weight s a j :=
        Finset.sum_lt_sum (fun j _ => each j) ⟨e,Finset.mem_univ _,one⟩
      exact total.trans_le (K.row_le s a)

/-- Finiteness converts independently chosen paths into one common
block and one strictly positive uniform loss. -/
theorem reachable_gives_uniform_block (K : Kernel Node Act Edge) (a : Act)
    (reachable : ∀ s, ReachesAbsorption K a s) :
    ∃ h : ℕ, ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ s, K.survival a h s ≤ q := by
  classical
  choose depth depth_loss using fun s => reaches_absorption_has_loss K a s (reachable s)
  let h := Finset.univ.sup depth
  have below (s : Node) : K.survival a h s < 1 :=
    (survival_antitone K a (depth s) h (Finset.le_sup (Finset.mem_univ s)) s).trans_lt (depth_loss s)
  let q := Finset.univ.sup' Finset.univ_nonempty (fun s => K.survival a h s)
  have qlt : q < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr (fun s _ => below s)
  have qnonnegative : 0 ≤ q := by
    let s := Classical.choice (inferInstance : Nonempty Node)
    exact (K.survival_nonneg a h s).trans (Finset.le_sup' _ (Finset.mem_univ s))
  exact ⟨h,q,qnonnegative,qlt,fun s => Finset.le_sup' _ (Finset.mem_univ s)⟩

theorem fixed_zero_of_block_escape (K : Kernel Node Act Edge) (a : Act)
    (h : ℕ) (q : ℝ) (nonnegative : 0 ≤ q) (strict : q < 1)
    (escape : ∀ s, K.survival a h s ≤ q)
    (f : Node → ℝ) (fixed : K.transfer a f = f) : f=0 := by
  classical
  by_contra nonzero
  obtain ⟨s,_,largest⟩ := Finset.exists_max_image Finset.univ (fun s => |f s|) Finset.univ_nonempty
  have positive : 0 < |f s| := by
    have witness : ∃ t, f t ≠ 0 := by
      by_contra none
      apply nonzero
      funext t
      simpa using not_exists.mp none t
    obtain ⟨t,ht⟩ := witness
    exact lt_of_lt_of_le (abs_pos.mpr ht) (largest t (Finset.mem_univ t))
  have upper (t : Node) : f t ≤ |f s| := (le_abs_self _).trans (largest t (Finset.mem_univ t))
  have lower (t : Node) : -f t ≤ |f s| := (neg_le_abs _).trans (largest t (Finset.mem_univ t))
  have fixedNeg : K.transfer a (fun t => -f t) = fun t => -f t := by
    funext t
    have eq := congrFun fixed t
    simp only [Kernel.transfer, mul_neg, Finset.sum_neg_distrib] at eq ⊢
    rw [eq]
  have iterFixed (n : ℕ) : ((K.transfer a)^[n]) f=f := by
    induction n with
    | zero => rfl
    | succ h ih => rw [Function.iterate_succ_apply',ih,fixed]
  have iterNeg (n : ℕ) : ((K.transfer a)^[n]) (fun t => -f t)=fun t => -f t := by
    induction n with
    | zero => rfl
    | succ h ih => rw [Function.iterate_succ_apply',ih,fixedNeg]
  have up := K.transfer_iterate_le_survival a h |f s| f upper s
  have down := K.transfer_iterate_le_survival a h |f s| (fun t => -f t) lower s
  rw [iterFixed h] at up
  rw [iterNeg h] at down
  have mass := mul_le_mul_of_nonneg_left (escape s) (abs_nonneg (f s))
  have bound : |f s| ≤ |f s| * q := abs_le.mpr ⟨by linarith,by linarith⟩
  exact lt_irrefl (0:ℝ) (by linear_combination bound + mul_pos positive (sub_pos.mpr strict))

/-- The finite survival operator on real node observables. -/
def kernelLinearTransfer (K : Kernel Node Act Edge) (a : Act) : Module.End ℝ (Node → ℝ) where
  toFun := K.transfer a
  map_add' f g := by
    funext s
    exact K.transfer_add a f g s
  map_smul' c f := by
    funext s
    change K.transfer a (fun t => c*f t) s=c*K.transfer a f s
    exact K.transfer_mul_const a c f s

/-- A checked strict block loss makes I-P invertible on the finite
observable carrier. This derives invertibility from the loss certificate. -/
theorem boundary_invertible_of_block_escape (K : Kernel Node Act Edge) (a : Act)
    (h : ℕ) (q : ℝ) (nonnegative : 0 ≤ q) (strict : q < 1)
    (escape : ∀ s, K.survival a h s ≤ q) :
    Function.Bijective ((1 : Module.End ℝ (Node → ℝ)) - kernelLinearTransfer K a) := by
  have injective : Function.Injective ((1 : Module.End ℝ (Node → ℝ)) - kernelLinearTransfer K a) := by
    apply LinearMap.ker_eq_bot.mp
    ext f
    simp only [LinearMap.mem_ker,Submodule.mem_bot]
    constructor
    · intro zero
      have fixed : K.transfer a f=f := by
        have hzero : f-K.transfer a f=0 := zero
        exact (sub_eq_zero.mp hzero).symm
      exact fixed_zero_of_block_escape K a h q nonnegative strict escape f fixed
    · intro zero
      subst f
      exact map_zero _
  exact ⟨injective, (LinearMap.injective_iff_surjective).mp injective⟩

theorem boundary_invertible_of_reachable (K : Kernel Node Act Edge) (a : Act)
    (reachable : ∀ s, ReachesAbsorption K a s) :
    Function.Bijective ((1 : Module.End ℝ (Node → ℝ)) - kernelLinearTransfer K a) := by
  obtain ⟨h,q,hq,hq1,escape⟩ := reachable_gives_uniform_block K a reachable
  exact boundary_invertible_of_block_escape K a h q hq hq1 escape

/-- A closed class retains all positive-weight children and has no
absorption. This is stronger than terminality in a pruned graph. -/
def HasClosedClass (K : Kernel Node Act Edge) (a : Act) : Prop :=
  ∃ S : Finset Node, S.Nonempty ∧ ∀ s∈S,
    (∑ e, K.weight s a e)=1 ∧ ∀ e, 0<K.weight s a e → K.target s a e∈S

theorem closed_class_iff_not_all_reachable (K : Kernel Node Act Edge) (a : Act) :
    HasClosedClass K a ↔ ¬ ∀ s, ReachesAbsorption K a s := by
  classical
  constructor
  · rintro ⟨S,nonempty,closed⟩ all
    obtain ⟨s,hs⟩ := nonempty
    have impossible : ∀ t, ReachesAbsorption K a t → t∈S → False := by
      intro t reach
      induction reach with
      | atLoss t loss =>
        intro member
        rw [(closed t member).1] at loss
        exact (lt_irrefl _) loss
      | previous t u e positive target later ih =>
        intro member
        apply ih
        rw [← target]
        exact (closed t member).2 e positive
    exact impossible s (all s) hs
  · intro notAll
    have witness : ∃ s, ¬ ReachesAbsorption K a s := by simpa using notAll
    let S := Finset.univ.filter (fun s => ¬ ReachesAbsorption K a s)
    have nonempty : S.Nonempty := by
      obtain ⟨s,hs⟩ := witness
      exact ⟨s,by simp [S,hs]⟩
    refine ⟨S,nonempty,?_⟩
    intro s hs
    have bad : ¬ ReachesAbsorption K a s := (Finset.mem_filter.mp hs).2
    constructor
    · apply le_antisymm (K.row_le s a)
      by_contra missing
      have loss : (∑ e, K.weight s a e)<1 := lt_of_not_ge missing
      exact bad (ReachesAbsorption.atLoss s loss)
    · intro e positive
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro later
      exact bad (ReachesAbsorption.previous s (K.target s a e) e positive rfl later)

theorem closed_class_forbids_boundary_surjective (K : Kernel Node Act Edge) (a : Act)
    (closed : HasClosedClass K a) :
    ¬ Function.Surjective ((1 : Module.End ℝ (Node → ℝ)) - kernelLinearTransfer K a) := by
  classical
  obtain ⟨S,nonempty,hS⟩ := closed
  intro surjective
  obtain ⟨f,hf⟩ := surjective (fun _ => 1)
  obtain ⟨s,hs,minimum⟩ := Finset.exists_min_image S f nonempty
  have each (e : Edge) : K.weight s a e*f s ≤ K.weight s a e*f (K.target s a e) := by
    by_cases zero : K.weight s a e=0
    · simp [zero]
    · have positive : 0<K.weight s a e := lt_of_le_of_ne (K.nonneg s a e) (Ne.symm zero)
      exact mul_le_mul_of_nonneg_left (minimum _ ((hS s hs).2 e positive)) positive.le
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun e _ => each e)
  rw [← Finset.sum_mul,(hS s hs).1,one_mul] at sum
  have equation := congrFun hf s
  change f s-K.transfer a f s=1 at equation
  change f s ≤ K.transfer a f s at sum
  linarith

/-- The complete finite graph criterion for invertibility. -/
theorem boundary_bijective_iff_no_closed_class (K : Kernel Node Act Edge) (a : Act) :
    Function.Bijective ((1 : Module.End ℝ (Node → ℝ)) - kernelLinearTransfer K a) ↔
      ¬ HasClosedClass K a := by
  constructor
  · intro bijective closed
    exact closed_class_forbids_boundary_surjective K a closed bijective.2
  · intro noClosed
    have all : ∀ s, ReachesAbsorption K a s := by
      by_contra notAll
      exact noClosed ((closed_class_iff_not_all_reachable K a).mpr notAll)
    exact boundary_invertible_of_reachable K a all

end Foundations.Substitutions.Model
