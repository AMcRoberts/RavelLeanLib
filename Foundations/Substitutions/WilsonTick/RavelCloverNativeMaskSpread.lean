import Foundations.Substitutions.WilsonTick.RavelCloverNativeMaskMaximum

/-! # Filling a torus from one occupied site of a maximizing pattern -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Masks
variable {l : ℕ+} {h : ℕ} {β : ℝ} (haar : Measure g.image) [IsProbabilityMeasure haar]

variable [haar.IsHaarMeasure] {D : ℝ} {d : Directions} {M : Mask l}
variable (hl : l.val = 2*h) (hh : 2 ≤ h) (hb : 0 ≤ β)

include hl hh hb in
theorem fill_time (best : Best haar β D d M) (P : Site l → Prop)
    (along : ∀ x y, (∀ j, j ≠ timeAxis → x j = y j) → P x → P y)
    (start : ∀ x, P x → siteTime x = 0 → M x = true) :
    ∃ T : Mask l, Best haar β D d T ∧ ∀ x, P x → T x = true := by
  have step (k : ℕ) (hk : k < h) :
      ∃ T : Mask l, Best haar β D d T ∧ ∀ x, P x → siteTime x ≤ k → T x = true := by
    induction k with
    | zero => exact ⟨M,best,fun x p t => start x p (Nat.eq_zero_of_le_zero t)⟩
    | succ k ih =>
      obtain ⟨T,q,ok⟩ := ih (by omega)
      let a : Site l := Pi.single timeAxis 1
      refine ⟨_,(q.replicate hl hh hb).shift (-a),?_⟩
      intro x px tx
      let y := x - a
      have py : P y := along x y (fun j hj => by
        simp only [y,a,Pi.sub_apply,Pi.single_eq_of_ne hj,sub_zero]) px
      rw [← sub_eq_add_neg]
      change copy h T y = true
      have sy : siteTime y = (siteTime x + (l.val-1)) % l.val :=
        siteTime_sub_time x (by omega)
      by_cases t : siteTime x = 0
      · rw [t,zero_add,Nat.mod_eq_of_lt (by omega)] at sy
        rw [copy,if_neg (by omega)]
        exact ok _ (along y _ (fun j hj => (reflSite_space y hj).symm) py)
          (by rw [siteTime_refl]; omega)
      · rw [show siteTime x+(l.val-1) = siteTime x-1+l.val by omega,
          Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at sy
        rw [copy,if_pos (by omega)]
        exact ok _ py (by omega)
  obtain ⟨T,q,ok⟩ := step (h-1) (by omega)
  refine ⟨_,q.replicate hl hh hb,fun x p => ?_⟩
  rw [copy]
  split
  · exact ok _ p (by omega)
  · exact ok _ (along x _ (fun j hj => (reflSite_space x hj).symm) p)
      (by rw [siteTime_refl]; omega)

def Covered (haar : Measure g.image) [IsProbabilityMeasure haar]
    (l : ℕ+) (β D : ℝ) (J : Finset Axis) :=
  ∃ (d : Directions) (M : Mask l), Best haar β D d M ∧
    ∀ x, (∀ i, i ∉ J → x i = 0) → M x = true

include hl hh hb in
theorem grow (J : Finset Axis) (a : Axis) (ok : Covered haar l β D J) :
    Covered haar l β D (insert a J) := by
  obtain ⟨d,M,best,start⟩ := ok
  let σ := Equiv.swap timeAxis a
  have eq : σ timeAxis = a := Equiv.swap_apply_left _ _
  let P := fun x : Site l => ∀ i, i ∉ insert a J → permuteSite σ x i = 0
  have along (x y : Site l) (e : ∀ j, j ≠ timeAxis → x j = y j) (p : P x) : P y := by
    intro i hi
    have ne : σ.symm i ≠ timeAxis := fun h =>
      hi (Finset.mem_insert.mpr (Or.inl ((σ.symm_apply_eq.mp h).trans eq)))
    change y (σ.symm i) = 0
    rw [← e _ ne]
    exact p i hi
  have init (x : Site l) (p : P x) (t : siteTime x = 0) :
      (M ∘ permuteSite σ) x = true := by
    apply start
    intro i hi
    by_cases e : i = a
    · rw [e,← eq]
      change x (σ.symm (σ timeAxis)) = 0
      rw [Equiv.symm_apply_apply]
      unfold siteTime at t
      exact (ZMod.natCast_zmod_val (x timeAxis)).symm.trans (by rw [t,Nat.cast_zero])
    exact p _ (fun q => (Finset.mem_insert.mp q).elim e hi)
  obtain ⟨T,q,hq⟩ := fill_time haar hl hh hb (best.perm σ) P along init
  refine ⟨_,_,q.perm σ.symm,fun x h => hq _ ?_⟩
  intro i hi
  change x (σ.symm.symm (σ.symm i)) = 0
  rw [Equiv.symm_symm,Equiv.apply_symm_apply]
  exact h _ hi

include hl hh hb in
theorem mask_maximum (full : ∀ d, score haar β D d (fun _ : Site l => true) ≤ 1)
    (e : Directions) (T : Mask l) : score haar β D e T ≤ 1 := by
  classical
  obtain ⟨⟨d,M⟩,_,b⟩ := Finset.univ.exists_max_image
    (fun q : Directions × Mask l => score haar β D q.1 q.2)
    ⟨(e,T),Finset.mem_univ _⟩
  have best : Best haar β D d M := fun a S => b (a,S) (Finset.mem_univ _)
  by_cases empty : ∀ x, M x = false
  · refine (best e T).trans ?_
    simp [score,weight,term,empty]
  push Not at empty
  obtain ⟨x,hx⟩ := empty
  have cover (J : Finset Axis) : Covered haar l β D J := by
    induction J using Finset.induction_on with
    | empty =>
      refine ⟨d,_,best.shift x,fun y hy => ?_⟩
      have z : y = 0 := funext fun i => hy i (by simp)
      simpa [z] using hx
    | insert a J _ ih => exact grow haar hl hh hb J a ih
  obtain ⟨a,S,q,all⟩ := cover Finset.univ
  have s : S = fun _ => true := funext fun y => all y (by simp)
  exact (q e T).trans (by rw [s]; exact full a)

end Masks

end
end Foundations.Substitutions.WilsonTick.CloverNative
