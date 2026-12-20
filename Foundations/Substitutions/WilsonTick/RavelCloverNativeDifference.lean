import Foundations.Substitutions.WilsonTick.RavelCloverNativeParity

/-! # Clover variation in one direction at arbitrary transverse displacement -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


open CloverSplit
variable {l : ℕ+} {h : ℕ} {β : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (hl : l.val = 2*h) (hh : 3 ≤ h) (hb : 0 ≤ β)

include hl hh hb in
private theorem diff_cs {X Y Z : (PosLink (l := l) h → g.image) → ℝ}
    (cx : Continuous X) (cy : Continuous Y) (cz : Continuous Z) :
    let μ := wilsonLaw g l β haar
    (reflForm μ X Y - reflForm μ X Z)^2 ≤ reflForm μ X X *
      (reflForm μ Y Y - 2*reflForm μ Y Z + reflForm μ Z Z) := by
  intro μ
  let D := fun u => Y u + (-1:ℝ)*Z u
  have cd : Continuous D := cy.add (cz.const_mul _)
  have e : reflForm μ X D = reflForm μ X Y - reflForm μ X Z := by
    unfold reflForm D
    simp only [neg_one_mul,← sub_eq_add_neg,mul_sub]
    exact integral_sub (reflForm_integrable μ cx cy) (reflForm_integrable μ cx cz)
  have q := reflForm_cs hl (by omega) hb haar cx cd
  change (reflForm μ X D + reflForm μ D X)^2 ≤ 4*reflForm μ D D*reflForm μ X X at q
  rw [wilson_reflForm_symm (β := β) hl (by omega) haar cd cx,e,
    show reflForm μ D D = _ from reflForm_expand μ cy cz (-1),
    wilson_reflForm_symm (β := β) hl (by omega) haar cz cy] at q
  linarith only [q]

include hl hh hb in
theorem middle_lower {k m i j : ℕ} (hk : 1 ≤ k) (ki : k ≤ i) (im : i ≤ m)
    (kj : k ≤ j) (jm : j ≤ m) (fit : 2*m+5 ≤ h) :
    let C := cloverF (wilsonLaw g l β haar)
    C (2*m+1) ≤ C (i+j+1) := by
  intro C
  have down (s : ℕ) (lo : 1 ≤ s) (up : s ≤ m) : C (2*m+1) ≤ C (2*s+1) :=
    corr_antitone true haar hl (by omega) hb lo up (by omega)
  let s := (i+j)/2
  by_cases e : i+j = 2*s
  · rw [e]; exact down s (by unfold s; omega) (by omega)
  have f : i+j = 2*s+1 := by unfold s at *; omega
  have q : C (2*s+3) ≤ C (2*s+2) :=
    (parity haar hl hh hb (k := s) (by omega) (by omega)).1
  rw [show i+j+1 = 2*s+2 by omega]
  rw [show 2*s+3=2*(s+1)+1 by omega] at q
  exact (down (s+1) (by omega) (by omega)).trans q

include hl hh hb in
theorem transverse_difference (d : Site l) (hd : d timeAxis = 0)
    {k m i j : ℕ} (hk : 1 ≤ k) (ki : k ≤ i) (im : i ≤ m)
    (kj : k ≤ j) (jm : j ≤ m) (fit : 2*m+5 ≤ h) :
    let μ := wilsonLaw g l β haar
    let C := cloverF μ
    (cloverPair μ (d + tsite l (k+i+1)) 0 - cloverPair μ (d + tsite l (k+j+1)) 0)^2 ≤
      C (2*k+1) * (2*(C (2*k+1) - C (2*m+1))) := by
  intro μ C
  let x := d + tsite l k
  have tx : siteTime x = k := by
    simp only [x,siteTime,Pi.add_apply,hd,zero_add]
    exact siteTime_tsite (by omega)
  let X := placed (h := h) μ x
  let Y := cloverObs (h := h) μ
  have diag : reflForm μ X X = C (2*k+1) := by
    unfold X
    rw [placed_pair hl μ x x (by omega) (by omega) (by omega) (by omega),
      placed_diagonal haar,tx]
  have off (s : ℕ) (lo : k ≤ s) (hi : s ≤ m) :
      reflForm μ X (Y s) = cloverPair μ (d + tsite l (k+s+1)) 0 := by
    have ty : siteTime (tsite l s) = s := siteTime_tsite (by omega)
    have e : d + tsite l (k+s+1) + reflSite (tsite l s) = x := by
      rw [add_assoc]
      unfold x
      congr 1
      funext a
      by_cases ha : a = timeAxis
      · subst a
        simp only [reflSite_tsite,tsite,Pi.add_apply,Pi.single_eq_same]
        push_cast
        ring
      · simp [reflSite_tsite,tsite,ha]
    change reflForm μ (placed (h := h) μ x) (placed μ (tsite l s)) = _
    rw [placed_pair hl μ _ _ (by omega) (by omega) (by omega) (by omega)]
    simpa only [zero_add,e] using clover_pair_shift (β := β) haar
      (d + tsite l (k+s+1)) 0 (reflSite (tsite l s))
  have entry (a b : ℕ) (la : k ≤ a) (ua : a ≤ m) (lb : k ≤ b) (ub : b ≤ m) :
      reflForm μ (Y a) (Y b) = C (a+b+1) :=
    clover_entry haar hl (by omega) (by omega) (by omega) (by omega)
  have q := diff_cs (X := X) (Y := Y i) (Z := Y j) haar hl hh hb
    (placed_cont _ _) (cloverObs_cont _ _) (cloverObs_cont _ _)
  dsimp only at q
  rw [off i ki im,off j kj jm,diag,entry i i ki im ki im,entry i j ki im kj jm,
    entry j j kj jm kj jm,← two_mul i,← two_mul j] at q
  have non : 0 ≤ C (2*k+1) := corr_nonneg true haar hl (by omega) hb hk (by omega)
  have a : C (2*i+1) ≤ C (2*k+1) := corr_antitone true haar hl (by omega) hb hk ki (by omega)
  have b : C (2*j+1) ≤ C (2*k+1) := corr_antitone true haar hl (by omega) hb hk kj (by omega)
  have c : C (2*m+1) ≤ C (i+j+1) := middle_lower haar hl hh hb hk ki im kj jm fit
  exact q.trans (mul_le_mul_of_nonneg_left (by linarith only [a,b,c]) non)

end
end Foundations.Substitutions.WilsonTick.CloverNative
