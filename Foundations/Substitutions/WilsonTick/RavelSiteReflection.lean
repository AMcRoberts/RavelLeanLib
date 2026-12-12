import Foundations.Substitutions.WilsonTick.RavelLatticeReflection

/-!
# Site reflection positivity of the Wilson law

The reflection `t ↦ -t` on the even lattice `l = 2h` fixes the time slices `0` and `h`. Unlike the
link reflection, its planes line up under dyadic refinement (a coarse site plane is a fine site
plane), so it is the reflection that passes to the Wilson solenoid.

Links split into positive (`0 < t < h` spatial, `t < h` temporal), plane (spatial at `t = 0, h`)
and negative ones; the negative links are the reflections of the positive ones. Plaquettes split
into plane plaquettes (spatial at `t = 0, h`), positive ones and their reflections; there are no
crossing plaquettes. So `S = S_plane(Z) + S₊(X, Z) + S₊(Y, Z)` and
`∫ F(X, Z) conj F(Y, Z) dμ = Z⁻¹ ∫ dZ e^{-β S_plane} |∫ dX F e^{-β S₊}|² ≥ 0`.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills

noncomputable section

variable {l : ℕ+} {h : ℕ}

/-- Site reflection `t ↦ -t`. -/
def reflS (x : Site l) : Site l := Function.update x timeAxis (-x timeAxis)

theorem reflS_time (x : Site l) : reflS x timeAxis = -x timeAxis := by simp [reflS]

theorem reflS_space (x : Site l) {i : Axis} (hi : i ≠ timeAxis) : reflS x i = x i := by
  simp [reflS, hi]

theorem reflS_reflS (x : Site l) : reflS (reflS x) = x := by
  funext i
  by_cases hi : i = timeAxis
  · subst hi; simp [reflS]
  · simp [reflS, hi]

theorem reflS_add_space (x : Site l) {i : Axis} (hi : i ≠ timeAxis) :
    reflS (x + Pi.single i 1) = reflS x + Pi.single i 1 := by
  funext k
  by_cases hk : k = timeAxis
  · subst hk; simp [reflS, Pi.single_apply, Ne.symm hi]
  · by_cases hki : k = i
    · subst hki; simp [reflS, hk]
    · simp [reflS, hk, Pi.single_apply, hki]

theorem reflS_add_time (x : Site l) :
    reflS (x + Pi.single timeAxis 1) = reflS x - Pi.single timeAxis 1 := by
  funext k
  by_cases hk : k = timeAxis
  · subst hk; simp [reflS]; ring
  · simp [reflS, hk, Pi.single_apply]

theorem siteTime_reflS (x : Site l) :
    siteTime (reflS x) = if siteTime x = 0 then 0 else (l : ℕ) - siteTime x := by
  split_ifs with h0
  · show (reflS x timeAxis).val = 0
    have : x timeAxis = 0 := (ZMod.val_eq_zero _).mp h0
    rw [reflS_time, this, neg_zero, ZMod.val_zero]
  · show (reflS x timeAxis).val = (l : ℕ) - (x timeAxis).val
    have hv : ¬ x timeAxis = 0 := fun h => h0 (by show (x timeAxis).val = 0; rw [h, ZMod.val_zero])
    rw [reflS_time, ZMod.neg_val, if_neg hv]

/-- A site in a fixed slice is fixed by the reflection. -/
theorem reflS_fixed (hl : (l : ℕ) = 2 * h) {x : Site l}
    (hx : siteTime x = 0 ∨ siteTime x = h) : reflS x = x := by
  funext k
  by_cases hk : k = timeAxis
  · subst hk
    rw [reflS_time]
    apply ZMod.val_injective
    simp only [siteTime] at hx
    rw [ZMod.neg_val]
    split_ifs with h0
    · rw [h0, ZMod.val_zero]
    · have hv : (x timeAxis).val ≠ 0 := fun h => h0 ((ZMod.val_eq_zero _).mp h)
      omega
  · exact reflS_space x hk

variable (h)

/-- Positive links. -/
def linkPosS (e : Site l × Axis) : Prop :=
  (e.2 ≠ timeAxis ∧ 0 < siteTime e.1 ∧ siteTime e.1 < h) ∨
    (e.2 = timeAxis ∧ siteTime e.1 < h)

/-- Links in the fixed planes. -/
def linkPlaneS (e : Site l × Axis) : Prop :=
  e.2 ≠ timeAxis ∧ (siteTime e.1 = 0 ∨ siteTime e.1 = h)

instance (e : Site l × Axis) : Decidable (linkPosS h e) := by unfold linkPosS; infer_instance
instance (e : Site l × Axis) : Decidable (linkPlaneS h e) := by unfold linkPlaneS; infer_instance

variable {h}

/-- Reflection of links; temporal links are reversed. -/
def reflLinkS (e : Site l × Axis) : Site l × Axis :=
  if e.2 = timeAxis then (reflS e.1 - Pi.single timeAxis 1, timeAxis) else (reflS e.1, e.2)

theorem reflLinkS_snd (e : Site l × Axis) : (reflLinkS e).2 = e.2 := by
  unfold reflLinkS; split_ifs with hμ <;> simp [hμ]

theorem reflLinkS_reflLinkS (e : Site l × Axis) : reflLinkS (reflLinkS e) = e := by
  obtain ⟨x, μ⟩ := e
  by_cases hμ : μ = timeAxis
  · subst hμ
    simp only [reflLinkS, if_true]
    have h1 : reflS x - Pi.single timeAxis 1 = reflS (x + Pi.single timeAxis 1) :=
      (reflS_add_time x).symm
    rw [h1, reflS_reflS]; simp
  · simp [reflLinkS, hμ, reflS_reflS]

/-- Time relations of the reflected link. -/
theorem reflLinkS_time_rel (hl : (l : ℕ) = 2 * h) (hh : 0 < h) (e : Site l × Axis) :
    (e.2 = timeAxis → siteTime (reflLinkS e).1 + siteTime e.1 + 1 = 2 * h) ∧
    (e.2 ≠ timeAxis → siteTime e.1 = 0 → siteTime (reflLinkS e).1 = 0) ∧
    (e.2 ≠ timeAxis → siteTime e.1 ≠ 0 → siteTime (reflLinkS e).1 + siteTime e.1 = 2 * h) := by
  have hlt := siteTime_lt e.1
  have hr := siteTime_reflS e.1
  refine ⟨fun hμ => ?_, fun hμ h0 => ?_, fun hμ h0 => ?_⟩
  · simp only [reflLinkS, hμ, if_true]
    rw [siteTime_sub_time _ (by omega), hr]
    split_ifs with h0
    · rw [h0, show 0 + ((l : ℕ) - 1) = 2 * h - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show (l : ℕ) - siteTime e.1 + ((l : ℕ) - 1) = (2 * h - 1 - siteTime e.1) + l by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  · simp only [reflLinkS, hμ, if_false]; rw [hr, if_pos h0]
  · simp only [reflLinkS, hμ, if_false]; rw [hr, if_neg h0]; omega

/-- Reflection swaps positive and negative links. -/
theorem linkPosS_refl (hl : (l : ℕ) = 2 * h) (hh : 0 < h) (e : Site l × Axis) :
    linkPosS h e ↔ (¬ linkPosS h (reflLinkS e) ∧ ¬ linkPlaneS h (reflLinkS e)) := by
  obtain ⟨r1, r2, r3⟩ := reflLinkS_time_rel hl hh e
  have hs := reflLinkS_snd e
  have hlt := siteTime_lt e.1
  rw [hl] at hlt
  unfold linkPosS linkPlaneS
  rw [hs]
  generalize siteTime (reflLinkS e).1 = t' at r1 r2 r3
  by_cases hμ : e.2 = timeAxis
  · have := r1 hμ
    simp only [hμ, ne_eq, not_true_eq_false, false_and, true_and, false_or, not_false_eq_true,
      and_true]
    constructor <;> intro <;> omega
  · simp only [hμ, ne_eq, not_false_eq_true, true_and, false_and, or_false]
    by_cases h0 : siteTime e.1 = 0
    · have := r2 hμ h0; constructor <;> intro <;> omega
    · have := r3 hμ h0; constructor <;> intro <;> omega

/-- Plane links are fixed by the reflection. -/
theorem reflLinkS_plane (hl : (l : ℕ) = 2 * h) {e : Site l × Axis} (hp : linkPlaneS h e) :
    reflLinkS e = e := by
  obtain ⟨hμ, ht⟩ := hp
  simp only [reflLinkS, hμ, if_false, reflS_fixed hl ht]

theorem not_posS_and_plane (e : Site l × Axis) : ¬ (linkPosS h e ∧ linkPlaneS h e) := by
  rintro ⟨hp, hμ, ht⟩
  rcases hp with ⟨_, h1, h2⟩ | ⟨hμ', _⟩
  · omega
  · exact hμ hμ'

variable (h)

abbrev PosLinkS := {e : Site l × Axis // linkPosS h e}
abbrev PlaneLinkS := {e : Site l × Axis // linkPlaneS h e}

variable {h}

theorem linkPosS_of_neg (hl : (l : ℕ) = 2 * h) (hh : 0 < h) {e : Site l × Axis}
    (hp : ¬ linkPosS h e) (hz : ¬ linkPlaneS h e) : linkPosS h (reflLinkS e) := by
  rw [linkPosS_refl hl hh, reflLinkS_reflLinkS]; exact ⟨hp, hz⟩

/-- Plane, positive and mirrored links exhaust all links. -/
def linkIndexS (hl : (l : ℕ) = 2 * h) (hh : 0 < h) :
    (PlaneLinkS (l := l) h ⊕ (PosLinkS (l := l) h ⊕ PosLinkS (l := l) h)) ≃ (Site l × Axis) := by
  classical
  refine Equiv.ofBijective (fun s => match s with
    | .inl z => z.1
    | .inr (.inl p) => p.1
    | .inr (.inr p) => reflLinkS p.1) ⟨?_, ?_⟩
  · rintro (z | p | p) (w | q | q) hpq <;> simp only at hpq
    · exact congrArg Sum.inl (Subtype.ext hpq)
    · exact absurd ⟨q.2, hpq ▸ z.2⟩ (not_posS_and_plane _)
    · exact absurd (hpq ▸ z.2) ((linkPosS_refl hl hh q.1).mp q.2).2
    · exact absurd ⟨p.2, hpq ▸ w.2⟩ (not_posS_and_plane _)
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext hpq)
    · exact absurd (hpq ▸ p.2) ((linkPosS_refl hl hh q.1).mp q.2).1
    · exact absurd (hpq ▸ w.2) ((linkPosS_refl hl hh p.1).mp p.2).2
    · exact absurd (hpq.symm ▸ q.2) ((linkPosS_refl hl hh p.1).mp p.2).1
    · have := congrArg reflLinkS hpq
      rw [reflLinkS_reflLinkS, reflLinkS_reflLinkS] at this
      exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext this)
  · intro e
    by_cases hz : linkPlaneS h e
    · exact ⟨.inl ⟨e, hz⟩, rfl⟩
    · by_cases hp : linkPosS h e
      · exact ⟨.inr (.inl ⟨e, hp⟩), rfl⟩
      · exact ⟨.inr (.inr ⟨reflLinkS e, linkPosS_of_neg hl hh hp hz⟩), reflLinkS_reflLinkS e⟩

section CoordinatesS

open MeasureTheory

variable {g : GaugeGroup} (hl : (l : ℕ) = 2 * h) (hh : 0 < h)
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant]

/-- Mirrored coordinates reverse temporal links. -/
def mirrorOrientS (p : PosLinkS (l := l) h) (A : g.image) : g.image :=
  if p.1.2 = timeAxis then A⁻¹ else A

def planePart (U : Configuration g l) : PlaneLinkS (l := l) h → g.image := fun z => U z.1
def posPartS (U : Configuration g l) : PosLinkS (l := l) h → g.image := fun p => U p.1
def mirPartS (U : Configuration g l) : PosLinkS (l := l) h → g.image :=
  fun p => mirrorOrientS p (U (reflLinkS p.1))

private def orientAllS : (PlaneLinkS (l := l) h ⊕ (PosLinkS (l := l) h ⊕ PosLinkS (l := l) h)) →
    g.image → g.image
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr p) => mirrorOrientS p

private lemma orientAllS_mp (s : PlaneLinkS (l := l) h ⊕ (PosLinkS (l := l) h ⊕ PosLinkS (l := l) h)) :
    MeasurePreserving (orientAllS (g := g) s) haar haar := by
  rcases s with z | p | p
  · exact MeasurePreserving.id _
  · exact MeasurePreserving.id _
  · show MeasurePreserving (mirrorOrientS p) haar haar
    by_cases hμ : p.1.2 = timeAxis
    · rw [show mirrorOrientS (g := g) p = Inv.inv from funext fun A => if_pos hμ]
      exact Measure.measurePreserving_inv haar
    · rw [show mirrorOrientS (g := g) p = id from funext fun A => if_neg hμ]
      exact MeasurePreserving.id _

include hl hh in
/-- **Site coordinates are measure preserving.** -/
theorem coordsS_measurePreserving :
    MeasurePreserving (fun U : Configuration g l =>
        (planePart (h := h) U, (posPartS (h := h) U, mirPartS (h := h) U)))
      (Measure.pi fun _ : Site l × Axis => haar)
      ((Measure.pi fun _ : PlaneLinkS (l := l) h => haar).prod
        ((Measure.pi fun _ : PosLinkS (l := l) h => haar).prod
          (Measure.pi fun _ : PosLinkS (l := l) h => haar))) := by
  set S := PlaneLinkS (l := l) h ⊕ (PosLinkS (l := l) h ⊕ PosLinkS (l := l) h)
  have h1 : MeasurePreserving (fun U : Configuration g l => fun s : S => U (linkIndexS hl hh s))
      (Measure.pi fun _ : Site l × Axis => haar) (Measure.pi fun _ : S => haar) :=
    (measurePreserving_piCongrLeft (fun _ : Site l × Axis => haar) (linkIndexS hl hh)).symm
  have h2 : MeasurePreserving (fun Z : S → g.image => fun s => orientAllS s (Z s))
      (Measure.pi fun _ : S => haar) (Measure.pi fun _ : S => haar) :=
    measurePreserving_pi _ _ fun s => orientAllS_mp haar s
  have h3 := measurePreserving_sumPiEquivProdPi (fun _ : S => haar)
  have h4 : MeasurePreserving
      (Prod.map id (MeasurableEquiv.sumPiEquivProdPi (fun _ : PosLinkS (l := l) h ⊕ PosLinkS (l := l) h =>
        g.image)))
      ((Measure.pi fun _ : PlaneLinkS (l := l) h => haar).prod
        (Measure.pi fun _ : PosLinkS (l := l) h ⊕ PosLinkS (l := l) h => haar))
      ((Measure.pi fun _ : PlaneLinkS (l := l) h => haar).prod
        ((Measure.pi fun _ : PosLinkS (l := l) h => haar).prod
          (Measure.pi fun _ : PosLinkS (l := l) h => haar))) :=
    (MeasurePreserving.id _).prod (measurePreserving_sumPiEquivProdPi _)
  have hcomp := h4.comp (h3.comp (h2.comp h1))
  convert hcomp using 1
  funext U
  rfl

end CoordinatesS

section PlaquettesS

variable {g : GaugeGroup}

/-- Positive coordinates extended by `1`. -/
def extS (Y : PosLinkS (l := l) h → g.image) (e : Site l × Axis) : g.image :=
  if hp : linkPosS h e then Y ⟨e, hp⟩ else 1

/-- Rebuilding a configuration from plane, positive and mirrored coordinates. -/
def reconS (X Y : PosLinkS (l := l) h → g.image) (Z : PlaneLinkS (l := l) h → g.image) :
    Configuration g l := fun e =>
  if hp : linkPosS h e then X ⟨e, hp⟩
  else if hz : linkPlaneS h e then Z ⟨e, hz⟩
  else orientAxis e.2 (extS Y (reflLinkS e))

variable (hl : (l : ℕ) = 2 * h) (hh : 0 < h)

include hl hh in
theorem reconS_coords (U : Configuration g l) :
    reconS (posPartS (h := h) U) (mirPartS (h := h) U) (planePart (h := h) U) = U := by
  funext e
  unfold reconS
  by_cases hp : linkPosS h e
  · rw [dif_pos hp]; rfl
  · rw [dif_neg hp]
    by_cases hz : linkPlaneS h e
    · rw [dif_pos hz]; rfl
    · rw [dif_neg hz]
      have hq := linkPosS_of_neg hl hh hp hz
      simp only [extS, dif_pos hq, mirPartS, mirrorOrientS, orientAxis, reflLinkS_reflLinkS,
        reflLinkS_snd]
      split_ifs <;> simp

variable {X Y : PosLinkS (l := l) h → g.image} {Z : PlaneLinkS (l := l) h → g.image}

theorem reconS_pos {e : Site l × Axis} (hp : linkPosS h e) : reconS X Y Z e = X ⟨e, hp⟩ := by
  simp only [reconS, dif_pos hp]

theorem reconS_plane {e : Site l × Axis} (hz : linkPlaneS h e) : reconS X Y Z e = Z ⟨e, hz⟩ := by
  have hp : ¬ linkPosS h e := fun hp => not_posS_and_plane e ⟨hp, hz⟩
  simp only [reconS, dif_neg hp, dif_pos hz]

/-- Positive or plane. -/
def PZ (h : ℕ) (e : Site l × Axis) : Prop := linkPosS h e ∨ linkPlaneS h e

theorem reconS_PZ {e : Site l × Axis} (he : PZ h e) : reconS X Y Z e = reconS X 1 Z e := by
  rcases he with hp | hz
  · rw [reconS_pos hp, reconS_pos hp]
  · rw [reconS_plane hz, reconS_plane hz]

include hl hh in
theorem reconS_reflPZ {e : Site l × Axis} (he : PZ h e) :
    reconS X Y Z (reflLinkS e) = orientAxis e.2 (reconS Y 1 Z e) := by
  rcases he with hp | hz
  · have hn := (linkPosS_refl hl hh e).mp hp
    simp only [reconS, dif_neg hn.1, dif_neg hn.2, dif_pos hp, reflLinkS_snd, reflLinkS_reflLinkS,
      extS]
  · rw [reflLinkS_plane hl hz, reconS_plane hz, reconS_plane hz]
    simp [orientAxis, hz.1]

variable (h) in
/-- Positive plaquettes. -/
def plaqPosS (p : Site l × Directions) : Prop :=
  (p.2.val.2 ≠ timeAxis ∧ 0 < siteTime p.1 ∧ siteTime p.1 < h) ∨
    (p.2.val.2 = timeAxis ∧ siteTime p.1 < h)

variable (h) in
/-- Plane plaquettes. -/
def plaqPlaneS (p : Site l × Directions) : Prop :=
  p.2.val.2 ≠ timeAxis ∧ (siteTime p.1 = 0 ∨ siteTime p.1 = h)

instance (p : Site l × Directions) : Decidable (plaqPosS h p) := by unfold plaqPosS; infer_instance
instance (p : Site l × Directions) : Decidable (plaqPlaneS h p) := by
  unfold plaqPlaneS; infer_instance

/-- Reflection of plaquettes. -/
def reflPlaqS (p : Site l × Directions) : Site l × Directions :=
  if p.2.val.2 = timeAxis then (reflS p.1 - Pi.single timeAxis 1, p.2) else (reflS p.1, p.2)

theorem reflPlaqS_eq_link (p : Site l × Directions) :
    (reflPlaqS p).1 = (reflLinkS (p.1, p.2.val.2)).1 := by
  unfold reflPlaqS reflLinkS; split_ifs <;> rfl

theorem reflPlaqS_reflPlaqS (p : Site l × Directions) : reflPlaqS (reflPlaqS p) = p := by
  have := reflLinkS_reflLinkS (p.1, p.2.val.2)
  obtain ⟨x, d⟩ := p
  unfold reflPlaqS reflLinkS at *
  by_cases hd : d.val.2 = timeAxis
  · simp only [hd, if_true, Prod.mk.injEq] at this ⊢
    exact ⟨this.1, trivial⟩
  · simp only [hd, if_false, Prod.mk.injEq] at this ⊢
    exact ⟨this.1, trivial⟩

include hl hh in
theorem plaqPosS_refl (p : Site l × Directions) :
    plaqPosS h (reflPlaqS p) ↔ (¬ plaqPosS h p ∧ ¬ plaqPlaneS h p) := by
  obtain ⟨r1, r2, r3⟩ := reflLinkS_time_rel hl hh (p.1, p.2.val.2)
  have ht : siteTime (reflPlaqS p).1 = siteTime (reflLinkS (p.1, p.2.val.2)).1 := by
    rw [reflPlaqS_eq_link]
  have hd : (reflPlaqS p).2 = p.2 := by unfold reflPlaqS; split_ifs <;> rfl
  have hlt := siteTime_lt p.1
  rw [hl] at hlt
  unfold plaqPosS plaqPlaneS
  rw [hd, ht]
  simp only at r1 r2 r3
  generalize siteTime (reflLinkS (p.1, p.2.val.2)).1 = t' at r1 r2 r3 ⊢
  by_cases hμ : p.2.val.2 = timeAxis
  · have := r1 hμ
    simp only [hμ, ne_eq, not_true_eq_false, false_and, true_and, false_or, not_false_eq_true,
      and_true]
    constructor <;> intro <;> omega
  · simp only [hμ, ne_eq, not_false_eq_true, true_and, false_and, or_false]
    by_cases h0 : siteTime p.1 = 0
    · have := r2 hμ h0; constructor <;> intro <;> omega
    · have := r3 hμ h0; constructor <;> intro <;> omega

theorem not_plaqPosS_and_plane (p : Site l × Directions) : ¬ (plaqPosS h p ∧ plaqPlaneS h p) := by
  rintro ⟨hp, hμ, ht⟩
  rcases hp with ⟨_, h1, h2⟩ | ⟨hμ', _⟩
  · omega
  · exact hμ hμ'

include hl in
theorem plaqPosS_links {p : Site l × Directions} (hp : plaqPosS h p) :
    PZ h (p.1, p.2.val.1) ∧ PZ h (p.1 + Pi.single p.2.val.1 1, p.2.val.2) ∧
      PZ h (p.1 + Pi.single p.2.val.2 1, p.2.val.1) ∧ PZ h (p.1, p.2.val.2) := by
  have hi := directions_fst_ne p.2
  have hlt := siteTime_lt p.1
  rw [hl] at hlt
  unfold plaqPosS at hp
  unfold PZ linkPosS linkPlaneS
  simp only
  rw [siteTime_add_space _ hi]
  rcases hp with ⟨hj, h0, ht⟩ | ⟨hj, ht⟩
  · rw [siteTime_add_space _ hj]
    exact ⟨.inl (.inl ⟨hi, h0, ht⟩), .inl (.inl ⟨hj, h0, ht⟩), .inl (.inl ⟨hi, h0, ht⟩),
      .inl (.inl ⟨hj, h0, ht⟩)⟩
  · rw [hj, siteTime_add_time, hl, Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, .inl (.inr ⟨rfl, ht⟩), ?_, .inl (.inr ⟨rfl, ht⟩)⟩
    · by_cases h0 : siteTime p.1 = 0
      · exact .inr ⟨hi, .inl h0⟩
      · exact .inl (.inl ⟨hi, by omega, ht⟩)
    · by_cases h1 : siteTime p.1 + 1 = h
      · exact .inr ⟨hi, .inr h1⟩
      · exact .inl (.inl ⟨hi, by omega, by omega⟩)

theorem plaqPlaneS_links {p : Site l × Directions} (hz : plaqPlaneS h p) :
    linkPlaneS h (p.1, p.2.val.1) ∧ linkPlaneS h (p.1 + Pi.single p.2.val.1 1, p.2.val.2) ∧
      linkPlaneS h (p.1 + Pi.single p.2.val.2 1, p.2.val.1) ∧ linkPlaneS h (p.1, p.2.val.2) := by
  have hi := directions_fst_ne p.2
  obtain ⟨hj, ht⟩ := hz
  unfold linkPlaneS
  simp only
  rw [siteTime_add_space _ hi, siteTime_add_space _ hj]
  exact ⟨⟨hi, ht⟩, ⟨hj, ht⟩, ⟨hi, ht⟩, ⟨hj, ht⟩⟩

include hl in
theorem plaqEnergyS_pos (X Y : PosLinkS (l := l) h → g.image) (Z : PlaneLinkS (l := l) h → g.image)
    {p : Site l × Directions} (hp : plaqPosS h p) :
    plaqEnergy p.1 p.2 (reconS X Y Z) = plaqEnergy p.1 p.2 (reconS X 1 Z) := by
  obtain ⟨l1, l2, l3, l4⟩ := plaqPosS_links hl hp
  apply plaqEnergy_congr
  simp only [plaquette, reconS_PZ l1, reconS_PZ l2, reconS_PZ l3, reconS_PZ l4]

theorem plaqEnergyS_plane (X Y : PosLinkS (l := l) h → g.image) (Z : PlaneLinkS (l := l) h → g.image)
    {p : Site l × Directions} (hz : plaqPlaneS h p) :
    plaqEnergy p.1 p.2 (reconS X Y Z) = plaqEnergy p.1 p.2 (reconS 1 1 Z) := by
  obtain ⟨l1, l2, l3, l4⟩ := plaqPlaneS_links hz
  apply plaqEnergy_congr
  simp only [plaquette, reconS_plane l1, reconS_plane l2, reconS_plane l3, reconS_plane l4]

include hl hh in
/-- Reflected positive plaquettes see the mirrored coordinates and the same plane. -/
theorem plaqEnergyS_refl (X Y : PosLinkS (l := l) h → g.image) (Z : PlaneLinkS (l := l) h → g.image)
    {p : Site l × Directions} (hp : plaqPosS h p) :
    plaqEnergy (reflPlaqS p).1 (reflPlaqS p).2 (reconS X Y Z) =
      plaqEnergy p.1 p.2 (reconS Y 1 Z) := by
  obtain ⟨l1, l2, l3, l4⟩ := plaqPosS_links hl hp
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  have hi : i ≠ timeAxis := directions_fst_ne ⟨(i, j), hij⟩
  simp only at l1 l2 l3 l4
  have q1 := reconS_reflPZ hl hh (X := X) (Y := Y) (Z := Z) l1
  have q2 := reconS_reflPZ hl hh (X := X) (Y := Y) (Z := Z) l2
  have q3 := reconS_reflPZ hl hh (X := X) (Y := Y) (Z := Z) l3
  have q4 := reconS_reflPZ hl hh (X := X) (Y := Y) (Z := Z) l4
  by_cases hj : j = timeAxis
  · subst hj
    have k1 : reflLinkS (x, i) = (reflS x - Pi.single timeAxis 1 + Pi.single timeAxis 1, i) := by
      simp [reflLinkS, hi]
    have k2 : reflLinkS (x + Pi.single i 1, timeAxis) =
        (reflS x - Pi.single timeAxis 1 + Pi.single i 1, timeAxis) := by
      simp only [reflLinkS, if_true, reflS_add_space _ hi]; abel_nf
    have k3 : reflLinkS (x + Pi.single timeAxis 1, i) = (reflS x - Pi.single timeAxis 1, i) := by
      simp [reflLinkS, hi, reflS_add_time]
    have k4 : reflLinkS (x, timeAxis) = (reflS x - Pi.single timeAxis 1, timeAxis) := by
      simp [reflLinkS]
    rw [k1] at q1; rw [k2] at q2; rw [k3] at q3; rw [k4] at q4
    simp only [orientAxis, hi, if_false, if_true] at q1 q2 q3 q4
    rw [show reflPlaqS (x, (⟨(i, timeAxis), hij⟩ : Directions)) =
        (reflS x - Pi.single timeAxis 1, ⟨(i, timeAxis), hij⟩) from if_pos rfl]
    unfold plaqEnergy
    simp only [plaquette]
    rw [q1, q2, q3, q4]
    set a := reconS Y 1 Z (x, i)
    set b := reconS Y 1 Z (x + Pi.single i 1, timeAxis)
    set c := reconS Y 1 Z (x + Pi.single timeAxis 1, i)
    set d := reconS Y 1 Z (x, timeAxis)
    congr 2
    have := trace_re_conj_inv d (a * (b * (c⁻¹ * d⁻¹)))
    rw [show c * (b⁻¹ * (a⁻¹ * d⁻¹⁻¹)) = d⁻¹ * (a * (b * (c⁻¹ * d⁻¹)))⁻¹ * d by group]
    exact this
  · have k1 : reflLinkS (x, i) = (reflS x, i) := by simp [reflLinkS, hi]
    have k2 : reflLinkS (x + Pi.single i 1, j) = (reflS x + Pi.single i 1, j) := by
      simp [reflLinkS, hj, reflS_add_space _ hi]
    have k3 : reflLinkS (x + Pi.single j 1, i) = (reflS x + Pi.single j 1, i) := by
      simp [reflLinkS, hi, reflS_add_space _ hj]
    have k4 : reflLinkS (x, j) = (reflS x, j) := by simp [reflLinkS, hj]
    rw [k1] at q1; rw [k2] at q2; rw [k3] at q3; rw [k4] at q4
    simp only [orientAxis, hi, hj, if_false] at q1 q2 q3 q4
    rw [show reflPlaqS (x, (⟨(i, j), hij⟩ : Directions)) = (reflS x, ⟨(i, j), hij⟩) from if_neg hj]
    apply plaqEnergy_congr
    simp only [plaquette]
    rw [q1, q2, q3, q4]

/-- Positive energy. -/
def posES (X : PosLinkS (l := l) h → g.image) (Z : PlaneLinkS (l := l) h → g.image) : ℝ :=
  ∑ p : Site l × Directions, if plaqPosS h p then plaqEnergy p.1 p.2 (reconS X 1 Z) else 0

/-- Plane energy. -/
def planeES (Z : PlaneLinkS (l := l) h → g.image) : ℝ :=
  ∑ p : Site l × Directions, if plaqPlaneS h p then plaqEnergy p.1 p.2 (reconS 1 1 Z) else 0

include hl hh in
/-- **Site energy decomposition.** -/
theorem wilsonEnergy_reconS (X Y : PosLinkS (l := l) h → g.image)
    (Z : PlaneLinkS (l := l) h → g.image) :
    wilsonEnergy (reconS X Y Z) = planeES Z + posES X Z + posES Y Z := by
  classical
  set f := fun p : Site l × Directions => plaqEnergy p.1 p.2 (reconS X Y Z) with hf
  have hW : wilsonEnergy (reconS X Y Z) = ∑ p, f p := rfl
  have hsplit : ∀ p, f p = ((if plaqPlaneS h p then f p else 0) + (if plaqPosS h p then f p else 0))
      + (if ¬ plaqPosS h p ∧ ¬ plaqPlaneS h p then f p else 0) := by
    intro p
    have := not_plaqPosS_and_plane (h := h) p
    by_cases h1 : plaqPosS h p <;> by_cases h2 : plaqPlaneS h p <;> simp_all
  have hplane : ∑ p, (if plaqPlaneS h p then f p else 0) = planeES Z := by
    unfold planeES
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hz
    · exact plaqEnergyS_plane X Y Z hz
    · rfl
  have hpos : ∑ p, (if plaqPosS h p then f p else 0) = posES X Z := by
    unfold posES
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · exact plaqEnergyS_pos hl X Y Z hp
    · rfl
  have hneg : ∑ p, (if ¬ plaqPosS h p ∧ ¬ plaqPlaneS h p then f p else 0) = posES Y Z := by
    rw [← Equiv.sum_comp (Function.Involutive.toPerm _ reflPlaqS_reflPlaqS)]
    unfold posES
    refine Finset.sum_congr rfl fun p _ => ?_
    show (if ¬ plaqPosS h (reflPlaqS p) ∧ ¬ plaqPlaneS h (reflPlaqS p) then f (reflPlaqS p)
      else 0) = _
    have hiff : (¬ plaqPosS h (reflPlaqS p) ∧ ¬ plaqPlaneS h (reflPlaqS p)) ↔ plaqPosS h p := by
      rw [← plaqPosS_refl hl hh (reflPlaqS p), reflPlaqS_reflPlaqS]
    by_cases hp : plaqPosS h p
    · rw [if_pos (hiff.mpr hp), if_pos hp]
      exact plaqEnergyS_refl hl hh X Y Z hp
    · rw [if_neg (mt hiff.mp hp), if_neg hp]
  rw [hW, Finset.sum_congr rfl (fun p _ => hsplit p), Finset.sum_add_distrib,
    Finset.sum_add_distrib, hplane, hpos, hneg]

end PlaquettesS

section FinalS

open MeasureTheory Filter

variable {g : GaugeGroup}

theorem reconS_continuous :
    Continuous fun q : (PlaneLinkS (l := l) h → g.image) ×
      ((PosLinkS (l := l) h → g.image) × (PosLinkS (l := l) h → g.image)) =>
        reconS q.2.1 q.2.2 q.1 := by
  refine continuous_pi fun e => ?_
  have hY : Continuous fun q : (PlaneLinkS (l := l) h → g.image) ×
      ((PosLinkS (l := l) h → g.image) × (PosLinkS (l := l) h → g.image)) => q.2.2 :=
    continuous_snd.comp continuous_snd
  by_cases hp : linkPosS h e
  · simp only [reconS, dif_pos hp]
    exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
  · by_cases hz : linkPlaneS h e
    · simp only [reconS, dif_neg hp, dif_pos hz]
      exact (continuous_apply _).comp continuous_fst
    · simp only [reconS, dif_neg hp, dif_neg hz, orientAxis, extS]
      split_ifs
      all_goals first
        | exact ((continuous_apply _).comp hY).inv
        | exact (continuous_apply _).comp hY
        | exact continuous_const

private lemma bdd_intS {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {f : Ω → ℂ} (hf : Measurable f) (C : ℝ) (hC : ∀ ω, ‖f ω‖ ≤ C) : Integrable f ν :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable (Eventually.of_forall hC)

/-- **Site reflection positivity of the Wilson law.** For every compact gauge group, `β ≥ 0`, and
every bounded measurable observable `F` of the positive links together with the plane links,
`0 ≤ Re E[F(X, Z) · conj F(Y, Z)]`, where `Y` are the mirrored negative links. -/
theorem wilson_site_reflection_positive (hl : (l : ℕ) = 2 * h) (hh : 0 < h) {β : ℝ} (hβ : 0 ≤ β)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (F : (PosLinkS (l := l) h → g.image) × (PlaneLinkS (l := l) h → g.image) → ℂ)
    (hFm : Measurable F) {BF : ℝ} (hBF : 0 ≤ BF) (hFb : ∀ q, ‖F q‖ ≤ BF) :
    0 ≤ (∫ U, F (posPartS U, planePart U) * starRingEnd ℂ (F (mirPartS U, planePart U))
      ∂wilsonLaw g l β haar).re := by
  have := compact_haar_invInvariant haar
  set Zp := wilsonPartition l β haar
  have hZ : 0 < Zp := wilsonPartition_pos l β haar
  rw [integral_wilsonLaw_complex]
  set Ψ : (PlaneLinkS (l := l) h → g.image) ×
      ((PosLinkS (l := l) h → g.image) × (PosLinkS (l := l) h → g.image)) → ℂ := fun q =>
    (((Real.exp (-β * wilsonEnergy (reconS q.2.1 q.2.2 q.1)) / Zp : ℝ)) : ℂ) *
      (F (q.2.1, q.1) * starRingEnd ℂ (F (q.2.2, q.1))) with hΨ
  have hconj : Measurable (starRingEnd ℂ : ℂ → ℂ) := Complex.continuous_conj.measurable
  have hΨm : Measurable Ψ :=
    (Complex.measurable_ofReal.comp ((Real.continuous_exp.comp
      (continuous_const.mul (wilsonEnergy_continuous.comp reconS_continuous))).div_const _).measurable).mul
      ((hFm.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
        (hconj.comp (hFm.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))))
  have hΨb : ∀ q, ‖Ψ q‖ ≤ Zp⁻¹ * (BF * BF) := by
    intro q
    simp only [hΨ, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have he : Real.exp (-β * wilsonEnergy (reconS q.2.1 q.2.2 q.1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [wilsonEnergy_nonneg (reconS q.2.1 q.2.2 q.1)])
    rw [abs_of_pos (div_pos (Real.exp_pos _) hZ)]
    refine mul_le_mul ?_ (mul_le_mul (hFb _) (hFb _) (norm_nonneg _) hBF) (by positivity)
      (by positivity)
    rw [div_eq_mul_inv]
    calc Real.exp _ * Zp⁻¹ ≤ 1 * Zp⁻¹ := mul_le_mul_of_nonneg_right he (inv_nonneg.mpr hZ.le)
      _ = Zp⁻¹ := one_mul _
  have hmp := coordsS_measurePreserving hl hh haar
  have h1 := integral_map (μ := Measure.pi fun _ : Site l × Axis => haar)
    hmp.measurable.aemeasurable hΨm.aestronglyMeasurable
  rw [hmp.map_eq] at h1
  -- the factorized form
  set a : (PlaneLinkS (l := l) h → g.image) → (PosLinkS (l := l) h → g.image) → ℂ := fun Z X =>
    F (X, Z) * ((Real.exp (-β * posES X Z) : ℝ) : ℂ) with ha
  set c : (PlaneLinkS (l := l) h → g.image) → ℝ := fun Z => Real.exp (-β * planeES Z) / Zp with hc
  have hpt : ∀ Z X Y, Ψ (Z, (X, Y)) = (c Z : ℂ) * (a Z X * starRingEnd ℂ (a Z Y)) := by
    intro Z X Y
    simp only [hΨ, ha, hc]
    rw [wilsonEnergy_reconS hl hh,
      show -β * (planeES Z + posES X Z + posES Y Z) =
        -β * planeES Z + -β * posES X Z + -β * posES Y Z by ring,
      Real.exp_add, Real.exp_add, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have key : ∫ U, (((Real.exp (-β * wilsonEnergy U) / Zp : ℝ)) : ℂ) *
      (F (posPartS U, planePart U) * starRingEnd ℂ (F (mirPartS U, planePart U)))
        ∂(Measure.pi fun _ : Site l × Axis => haar) =
      ((∫ Z, c Z * Complex.normSq (∫ X, a Z X ∂(Measure.pi fun _ : PosLinkS (l := l) h => haar))
        ∂(Measure.pi fun _ : PlaneLinkS (l := l) h => haar) : ℝ) : ℂ) := by
    calc _ = ∫ U, Ψ (planePart U, (posPartS U, mirPartS U))
          ∂(Measure.pi fun _ : Site l × Axis => haar) := by
          refine integral_congr_ae (Eventually.of_forall fun U => ?_)
          simp only [hΨ, reconS_coords hl hh U]
      _ = _ := h1.symm
      _ = ∫ Z, ∫ XY, Ψ (Z, XY) ∂((Measure.pi fun _ : PosLinkS (l := l) h => haar).prod
            (Measure.pi fun _ : PosLinkS (l := l) h => haar))
            ∂(Measure.pi fun _ : PlaneLinkS (l := l) h => haar) :=
          integral_prod _ (bdd_intS hΨm _ hΨb)
      _ = ∫ Z, ((c Z * Complex.normSq (∫ X, a Z X ∂(Measure.pi fun _ : PosLinkS (l := l) h => haar))
            : ℝ) : ℂ) ∂(Measure.pi fun _ : PlaneLinkS (l := l) h => haar) := by
          refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
          have e1 : (fun XY : (PosLinkS (l := l) h → g.image) × (PosLinkS (l := l) h → g.image) =>
              Ψ (Z, XY)) = fun XY => (c Z : ℂ) * (a Z XY.1 * starRingEnd ℂ (a Z XY.2)) :=
            funext fun XY => hpt Z XY.1 XY.2
          simp only
          rw [e1, integral_const_mul,
            integral_prod_mul (fun X => a Z X) (fun Y => starRingEnd ℂ (a Z Y)), integral_conj,
            Complex.mul_conj]
          push_cast
          ring
      _ = _ := integral_ofReal
  rw [key, Complex.ofReal_re]
  refine integral_nonneg fun Z => mul_nonneg ?_ (Complex.normSq_nonneg _)
  exact div_nonneg (Real.exp_pos _).le hZ.le

/-- The reflected configuration. -/
def reflConf (U : Configuration g l) : Configuration g l := fun e => orientAxis e.2 (U (reflLinkS e))

theorem reflConf_continuous : Continuous (reflConf (g := g) (l := l)) := by
  refine continuous_pi fun e => ?_
  unfold reflConf orientAxis
  split_ifs
  · exact (continuous_apply _).inv
  · exact continuous_apply _

variable (h) in
/-- Observables depending only on positive and plane links. -/
def PZLocal (G : Configuration g l → ℂ) : Prop :=
  ∀ U V : Configuration g l, (∀ e, PZ h e → U e = V e) → G U = G V

/-- **Site reflection positivity, configuration form.** -/
theorem wilson_site_rp_conf (hl : (l : ℕ) = 2 * h) (hh : 0 < h) {β : ℝ} (hβ : 0 ≤ β)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    {G : Configuration g l → ℂ} (hG : Continuous G) (hloc : PZLocal h G) :
    0 ≤ (∫ U, G U * starRingEnd ℂ (G (reflConf U)) ∂wilsonLaw g l β haar).re := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hG.continuousOn
  set F : (PosLinkS (l := l) h → g.image) × (PlaneLinkS (l := l) h → g.image) → ℂ :=
    fun q => G (reconS q.1 1 q.2) with hF
  have hFc : Continuous F :=
    hG.comp (reconS_continuous.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const)))
  have hRP := wilson_site_reflection_positive hl hh hβ haar F hFc.measurable (BF := max C 0)
    (le_max_right _ _) (fun q => (hC _ trivial).trans (le_max_left _ _))
  have e1 : ∀ U, F (posPartS U, planePart U) = G U := fun U => by
    refine hloc _ _ fun e he => ?_
    rcases he with hp | hz
    · rw [reconS_pos hp]; rfl
    · rw [reconS_plane hz]; rfl
  have e2 : ∀ U, F (mirPartS U, planePart U) = G (reflConf U) := fun U => by
    refine hloc _ _ fun e he => ?_
    rcases he with hp | hz
    · rw [reconS_pos hp]; rfl
    · rw [reconS_plane hz]
      show U e = orientAxis e.2 (U (reflLinkS e))
      rw [reflLinkS_plane hl hz]
      simp [orientAxis, hz.1]
  simp_rw [e1, e2] at hRP
  exact hRP

end FinalS

end

end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.wilson_site_reflection_positive
#print axioms Foundations.Substitutions.WilsonTick.wilson_site_rp_conf
