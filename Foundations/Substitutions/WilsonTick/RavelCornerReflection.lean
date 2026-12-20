import Foundations.Substitutions.WilsonTick.RavelCornerOrbit

/-! # Reflection norms of the signed slices -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}

theorem signedSlice_shift (b : AxisBits) (x z : Site l) (U : Configuration g l) :
    signedSlice b x (shiftConf z U) = signedSlice b (x+z) U := by
  simp only [signedSlice,cornerAction_shift]

theorem signedSlice_cont (b : AxisBits) (x : Site l) :
    Continuous (signedSlice (g := g) b x) :=
  ((cornerAction_cont _ _).add (cornerAction_cont _ _)).div_const _

theorem corner_positive (hl : l.val = 2*h) {x : Site l}
    (lo : 1 ≤ siteTime x) (fit : siteTime x + 2 ≤ h) (b : AxisBits) (d : Directions) :
    plaqPos h (cornerBase x d b,d) := by
  by_cases hb : (timeAxis = d.val.1 ∨ timeAxis = d.val.2) ∧ b timeAxis = true
  · have e : d.val.2 = timeAxis := (hb.1.resolve_left (Ne.symm (directions_fst_ne d))).symm
    have a : siteTime (cornerBase x d b) = siteTime (x - eT l) := by
      simp only [siteTime,cornerBase,if_pos hb,eT,Pi.sub_apply,Pi.single_eq_same]
    refine .inr ⟨e,?_⟩
    change siteTime (cornerBase x d b)+1 < h
    rw [a,siteTime_sub_eT hl lo (by omega)]
    omega
  · have e : siteTime (cornerBase x d b) = siteTime x := by
      simp only [siteTime,cornerBase,if_neg hb,sub_zero]
    unfold plaqPos
    dsimp only
    rw [e]
    by_cases hd : d.val.2 = timeAxis
    · exact .inr ⟨hd,by omega⟩
    · exact .inl ⟨hd,by omega⟩

theorem signedSlice_pos (hl : l.val = 2*h) {x : Site l}
    (lo : 1 ≤ siteTime x) (fit : siteTime x + 2 ≤ h) (b : AxisBits) (U : Configuration g l) :
    signedSlice b x (recon (posPart (h := h) U) 1 1) = signedSlice b x U := by
  have e (c : AxisBits) : cornerAction x c (recon (posPart (h := h) U) 1 1) =
      cornerAction x c U :=
    Finset.sum_congr rfl fun d _ => plaqE_posPart hl (by omega) (corner_positive hl lo fit c d) U
  simp only [signedSlice,e]

theorem link_as_site (U : Configuration g l) :
    mirPart (h := h) U = posPart (reflConf (shiftConf (-eT l) U)) := by
  have eq (x : Site l) : reflS x - Pi.single timeAxis 1 = reflSite x := by
    funext i
    by_cases hi : i = timeAxis
    · subst i; simp [reflS,reflSite]; abel
    · simp [reflS,reflSite,hi]
  funext ⟨⟨x,i⟩,hi⟩
  simp only [mirPart,mirrorOrient,posPart,reflConf,orientAxis,shiftConf,eT,← sub_eq_add_neg]
  by_cases a : i = timeAxis
  · subst i
    simp only [reflLink,reflLinkS]
    rw [← eq]
    simp
  · simp only [reflLink,reflLinkS,if_neg a,eq]

theorem signedSlice_mir (hl : l.val = 2*h) {x : Site l}
    (lo : 1 ≤ siteTime x) (fit : siteTime x + 2 ≤ h) (b : AxisBits) (U : Configuration g l) :
    signedSlice b x (recon (mirPart (h := h) U) 1 1) = signedSlice b (reflSite x) U := by
  have e : reflS x + -eT l = reflSite x := by
    funext i
    by_cases hi : i = timeAxis
    · subst i; simp [reflS,reflSite,eT]; abel
    · simp [reflS,reflSite,eT,hi]
  rw [link_as_site,signedSlice_pos hl lo fit]
  unfold signedSlice
  rw [cornerAction_refl hl (by omega),cornerAction_refl hl (by omega),
    turnBit_invol timeAxis b,cornerAction_shift,cornerAction_shift,e,add_comm]

def signedRead (μ : Measure (Configuration g l)) (b : AxisBits) (x : Site l)
    (X : PosLink (l := l) h → g.image) := signedSlice b x (recon X 1 1) - sliceMean μ

theorem signedRead_cont (μ : Measure (Configuration g l)) (b : AxisBits) (x : Site l) :
    Continuous (signedRead (h := h) μ b x) :=
  ((signedSlice_cont b x).comp (recon_continuous.comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const))).sub continuous_const

def signedPair (μ : Measure (Configuration g l)) (b c : AxisBits) (x y : Site l) :=
  ∫ U, (signedSlice b x U - sliceMean μ) * (signedSlice c y U - sliceMean μ) ∂μ

theorem signed_pair_refl (hl : l.val = 2*h) (μ : Measure (Configuration g l))
    (b c : AxisBits) (x y : Site l) (hx : 1 ≤ siteTime x) (hx' : siteTime x+2 ≤ h)
    (hy : 1 ≤ siteTime y) (hy' : siteTime y+2 ≤ h) :
    reflForm μ (signedRead (h := h) μ b x) (signedRead μ c y) =
      signedPair μ b c x (reflSite y) := by
  simp only [reflForm,signedRead,signedSlice_pos hl hx hx',signedSlice_mir hl hy hy',signedPair]

variable (haar : Measure g.image) [IsProbabilityMeasure haar]

theorem signed_pair_shift (b c : AxisBits) (x y z : Site l) :
    signedPair (wilsonLaw g l β haar) b c (x+z) (y+z) =
      signedPair (wilsonLaw g l β haar) b c x y := by
  let μ := wilsonLaw g l β haar
  have e := wilsonLaw_integral_shift z β haar
    (fun U => (signedSlice b x U - sliceMean μ) * (signedSlice c y U - sliceMean μ))
  simp only [signedSlice_shift] at e
  exact e

variable [haar.IsHaarMeasure]

theorem signed_diagonal (hl : l.val = 2*h) (hh : 2 ≤ h) (b : AxisBits) (x : Site l) :
    signedPair (wilsonLaw g l β haar) b b x (reflSite x) =
      sliceF (wilsonLaw g l β haar) (2*siteTime x+1) := by
  let u := x timeAxis
  let z := x - Pi.single timeAxis u
  let y : Site l := Pi.single timeAxis u
  let w : Site l := Pi.single timeAxis (-1-u)
  have e : w+z = reflSite x := by
    funext i
    by_cases a : i = timeAxis
    · subst i; simp [z,w,u,reflSite]
    · simp [z,w,reflSite,a]
  have f : y+z = x := by unfold y z; abel
  have a := signed_pair_shift (β := β) haar b b y w z
  have c := sliceTwo_shift (β := β) haar y w z
  rw [e,f] at a c
  rw [a,← diagonal_placed (β := β) haar x,c]
  let μ := wilsonLaw g l β haar
  exact axial_orbit (β := β) hl hh haar y w (fun _ a => by simp [y,a])
    (fun _ a => by simp [w,a]) (fun r s => (r-sliceMean μ)*(s-sliceMean μ)) b

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.signed_diagonal
