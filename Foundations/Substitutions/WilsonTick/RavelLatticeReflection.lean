import Foundations.Substitutions.WilsonTick.RavelReflectionAbstract
import Foundations.Substitutions.WilsonTick.RavelWilsonDecoupling
import Foundations.Substitutions.WilsonTick.RavelWilsonTranslation

/-!
# Time reflection on the even periodic lattice

The lattice `Site l = Axis → ZMod l` with `l = 2h`. Time is the last axis. The reflection
`θ` sends time `t` to `-1 - t`, fixing the planes between time slices `h-1 | h` and `2h-1 | 0`.

Main result: `wilson_reflection_positive`. For every compact gauge group, `β ≥ 0`, `h ≥ 2`, and
every bounded measurable observable `F` of the positive-time links,
`0 ≤ Re E_β[F · conj (ΘF)]` under the public `wilsonLaw`.

Route (Osterwalder–Seiler, fully constructive):
* `linkIndex` and `coords_measurePreserving`: the links split as positive, mirrored and crossing,
  and the Haar prior factors accordingly;
* `wilsonEnergy_recon`: `S = S₊(X) + S₊(Y) + S×(X, Y, V)`, where the negative plaquettes are
  the reflections of the positive ones (`plaqEnergy_refl`);
* `recon_gauge`: the crossing variables `W W'⁻¹` are a gauge transform away from `1`, so
  `hcross_identity` makes the crossing energy a sum of `tr (X Y⁻¹)`, i.e. a real inner product;
* `reflection_positive_abstract` (kernel positivity of `exp ⟨a X, a Y⟩`) finishes.

Haar right invariance and inversion invariance on compact groups come from uniqueness
(`compact_haar_rightInvariant`, `compact_haar_invInvariant`).
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills

noncomputable section

variable {l : ℕ+}

/-- Time coordinate of a site, as a natural number in `[0, l)`. -/
def siteTime (x : Site l) : ℕ := (x timeAxis).val

theorem siteTime_lt (x : Site l) : siteTime x < l := ZMod.val_lt _

/-- Time reflection of sites: `t ↦ -1 - t`. -/
def reflSite (x : Site l) : Site l := Function.update x timeAxis (-1 - x timeAxis)

theorem reflSite_time (x : Site l) : reflSite x timeAxis = -1 - x timeAxis := by
  simp [reflSite]

theorem reflSite_space (x : Site l) {i : Axis} (hi : i ≠ timeAxis) : reflSite x i = x i := by
  simp [reflSite, hi]

theorem reflSite_reflSite (x : Site l) : reflSite (reflSite x) = x := by
  funext i
  by_cases hi : i = timeAxis
  · subst hi; simp [reflSite]
  · simp [reflSite, hi]

/-- `val (-1 - a) = l - 1 - val a`. -/
theorem val_neg_one_sub (a : ZMod l) : ((-1 - a : ZMod l)).val = (l : ℕ) - 1 - a.val := by
  have ha := ZMod.val_lt a
  have hcast : (((l : ℕ) - 1 - a.val : ℕ) : ZMod l) = -1 - a := by
    have h1 : (1 : ℕ) + a.val ≤ l := by omega
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_val,
      ZMod.cast_id', id, Nat.cast_one]
    ring
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem siteTime_refl (x : Site l) : siteTime (reflSite x) = (l : ℕ) - 1 - siteTime x := by
  simp only [siteTime, reflSite_time, val_neg_one_sub]

/-- Spatial translation commutes with the reflection. -/
theorem reflSite_add_space (x : Site l) {i : Axis} (hi : i ≠ timeAxis) :
    reflSite (x + Pi.single i 1) = reflSite x + Pi.single i 1 := by
  funext k
  by_cases hk : k = timeAxis
  · subst hk; simp [reflSite, Pi.single_apply, Ne.symm hi]
  · by_cases hki : k = i
    · subst hki; simp [reflSite, hk]
    · simp [reflSite, hk, Pi.single_apply, hki]

/-- Time translation is reversed by the reflection. -/
theorem reflSite_add_time (x : Site l) :
    reflSite (x + Pi.single timeAxis 1) = reflSite x - Pi.single timeAxis 1 := by
  funext k
  by_cases hk : k = timeAxis
  · subst hk; simp [reflSite]; ring
  · simp [reflSite, hk, Pi.single_apply]

/-- Time of the next site in time. -/
theorem siteTime_add_time (x : Site l) :
    siteTime (x + Pi.single timeAxis 1) = (siteTime x + 1) % l := by
  simp only [siteTime, Pi.add_apply, Pi.single_eq_same]
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]

/-- Time of the previous site in time. -/
theorem siteTime_sub_time (x : Site l) (hl : 2 ≤ (l : ℕ)) :
    siteTime (x - Pi.single timeAxis 1) = (siteTime x + (l - 1)) % l := by
  have hlt := siteTime_lt x
  have hcast : ((x - Pi.single timeAxis 1 : Site l)) timeAxis =
      (((siteTime x + (l - 1)) : ℕ) : ZMod l) := by
    simp only [Pi.sub_apply, Pi.single_eq_same, siteTime]
    rw [Nat.cast_add, Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_val,
      ZMod.cast_id', id, Nat.cast_one]
    ring
  simp only [siteTime] at hcast ⊢
  rw [hcast, ZMod.val_natCast]

variable (h : ℕ)

/-- Positive-half links. -/
def linkPos (e : Site l × Axis) : Prop :=
  (e.2 ≠ timeAxis ∧ siteTime e.1 < h) ∨ (e.2 = timeAxis ∧ siteTime e.1 + 1 < h)

/-- Links crossing a reflection plane (temporal links from `h-1` and from `2h-1`). -/
def linkCross (e : Site l × Axis) : Prop :=
  e.2 = timeAxis ∧ (siteTime e.1 + 1 = h ∨ siteTime e.1 + 1 = 2 * h)

instance (e : Site l × Axis) : Decidable (linkPos h e) := by unfold linkPos; infer_instance
instance (e : Site l × Axis) : Decidable (linkCross h e) := by unfold linkCross; infer_instance

/-- Reflection of links; temporal links are reversed, so they land on the previous site. -/
def reflLink (e : Site l × Axis) : Site l × Axis :=
  if e.2 = timeAxis then (reflSite e.1 - Pi.single timeAxis 1, timeAxis) else (reflSite e.1, e.2)

variable {h}

theorem reflLink_reflLink (e : Site l × Axis) : reflLink (reflLink e) = e := by
  obtain ⟨x, μ⟩ := e
  by_cases hμ : μ = timeAxis
  · subst hμ
    simp only [reflLink, if_true]
    have : reflSite (reflSite x - Pi.single timeAxis 1) - Pi.single timeAxis 1 = x := by
      have h1 : reflSite x - Pi.single timeAxis 1 = reflSite (x + Pi.single timeAxis 1) :=
        (reflSite_add_time x).symm
      rw [h1, reflSite_reflSite]; simp
    rw [this]
  · simp [reflLink, hμ, reflSite_reflSite]

/-- Time of a reflected link's base site. -/
theorem reflLink_time (hl : (l : ℕ) = 2 * h) (hh : 0 < h) (e : Site l × Axis) :
    siteTime (reflLink e).1 =
      if e.2 = timeAxis then (if siteTime e.1 + 1 < 2 * h then 2 * h - 2 - siteTime e.1 else 2 * h - 1)
      else 2 * h - 1 - siteTime e.1 := by
  have hlt := siteTime_lt e.1
  by_cases hμ : e.2 = timeAxis
  · simp only [reflLink, hμ, if_true]
    rw [siteTime_sub_time _ (by omega), siteTime_refl, hl]
    split_ifs with hc
    · rw [show 2 * h - 1 - siteTime e.1 + (2 * h - 1) = (2 * h - 2 - siteTime e.1) + 2 * h by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [show 2 * h - 1 - siteTime e.1 + (2 * h - 1) = 2 * h - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · simp only [reflLink, hμ, if_false, siteTime_refl, hl]

theorem reflLink_snd (e : Site l × Axis) : (reflLink e).2 = e.2 := by
  unfold reflLink; split_ifs with hμ <;> simp [hμ]

/-- The reflected time, as a linear relation. -/
theorem reflLink_time_rel (hl : (l : ℕ) = 2 * h) (hh : 0 < h) (e : Site l × Axis) :
    (e.2 = timeAxis → siteTime e.1 + 1 < 2 * h → siteTime (reflLink e).1 + siteTime e.1 + 2 = 2 * h) ∧
    (e.2 = timeAxis → siteTime e.1 + 1 = 2 * h → siteTime (reflLink e).1 = 2 * h - 1) ∧
    (e.2 ≠ timeAxis → siteTime (reflLink e).1 + siteTime e.1 + 1 = 2 * h) := by
  have ht := reflLink_time hl hh e
  have hlt := siteTime_lt e.1
  rw [hl] at hlt
  refine ⟨fun hμ hc => ?_, fun hμ hc => ?_, fun hμ => ?_⟩
  · rw [ht, if_pos hμ, if_pos hc]; omega
  · rw [ht, if_pos hμ, if_neg (by omega)]
  · rw [ht, if_neg hμ]; omega

/-- Reflection maps positive links to non-positive, non-crossing links and back. -/
theorem linkPos_refl (hl : (l : ℕ) = 2 * h) (hh : 0 < h) (e : Site l × Axis) :
    linkPos h e ↔ (¬ linkPos h (reflLink e) ∧ ¬ linkCross h (reflLink e)) := by
  obtain ⟨r1, r2, r3⟩ := reflLink_time_rel hl hh e
  have hs := reflLink_snd e
  have hlt := siteTime_lt e.1
  rw [hl] at hlt
  unfold linkPos linkCross
  rw [hs]
  by_cases hμ : e.2 = timeAxis
  · have hlt' : siteTime e.1 + 1 < 2 * h ∨ siteTime e.1 + 1 = 2 * h := by omega
    rcases hlt' with hc | hc
    · have := r1 hμ hc; simp only [hμ, ne_eq, not_true_eq_false, false_and, true_and, false_or]
      omega
    · have := r2 hμ hc; simp only [hμ, ne_eq, not_true_eq_false, false_and, true_and, false_or]
      omega
  · have := r3 hμ; simp only [hμ, ne_eq, not_false_eq_true, true_and, false_and, or_false, and_true]
    constructor <;> intro <;> omega

theorem linkCross_refl (hl : (l : ℕ) = 2 * h) (hh : 0 < h) (e : Site l × Axis) :
    linkCross h e ↔ linkCross h (reflLink e) := by
  obtain ⟨r1, r2, r3⟩ := reflLink_time_rel hl hh e
  have hs := reflLink_snd e
  have hlt := siteTime_lt e.1
  rw [hl] at hlt
  unfold linkCross
  rw [hs]
  by_cases hμ : e.2 = timeAxis
  · have hlt' : siteTime e.1 + 1 < 2 * h ∨ siteTime e.1 + 1 = 2 * h := by omega
    rcases hlt' with hc | hc
    · have := r1 hμ hc; simp only [hμ, true_and]; omega
    · have := r2 hμ hc; simp only [hμ, true_and]; omega
  · simp only [hμ, false_and]

theorem not_pos_and_cross (e : Site l × Axis) : ¬ (linkPos h e ∧ linkCross h e) := by
  rintro ⟨hp, hc⟩
  unfold linkPos linkCross at *
  rcases hc with ⟨hμ, hc⟩
  rcases hp with ⟨hμ', _⟩ | ⟨_, hp⟩
  · exact hμ' hμ
  · omega

variable (h)

/-- Positive links. -/
abbrev PosLink := {e : Site l × Axis // linkPos h e}
/-- Crossing links. -/
abbrev CrossLink := {e : Site l × Axis // linkCross h e}

variable {h}

/-- The reflection of a negative link is positive. -/
theorem linkPos_reflLink_of_neg (hl : (l : ℕ) = 2 * h) (hh : 0 < h) {e : Site l × Axis}
    (hp : ¬ linkPos h e) (hc : ¬ linkCross h e) : linkPos h (reflLink e) := by
  rw [linkPos_refl hl hh, reflLink_reflLink]; exact ⟨hp, hc⟩

/-- Positive links, mirrored positive links and crossing links exhaust all links. -/
def linkIndex (hl : (l : ℕ) = 2 * h) (hh : 0 < h) :
    (PosLink (l := l) h ⊕ (PosLink (l := l) h ⊕ CrossLink (l := l) h)) ≃ (Site l × Axis) := by
  classical
  refine Equiv.ofBijective (fun s => match s with
    | .inl p => p.1
    | .inr (.inl p) => reflLink p.1
    | .inr (.inr c) => c.1) ⟨?_, ?_⟩
  · rintro (p | p | c) (q | q | d) hpq <;> simp only at hpq
    · exact congrArg Sum.inl (Subtype.ext hpq)
    · exact absurd (hpq ▸ p.2) ((linkPos_refl hl hh q.1).mp q.2).1
    · exact absurd ⟨p.2, hpq ▸ d.2⟩ (not_pos_and_cross _)
    · exact absurd (hpq ▸ q.2) ((linkPos_refl hl hh p.1).mp p.2).1
    · have := congrArg reflLink hpq
      rw [reflLink_reflLink, reflLink_reflLink] at this
      exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext this)
    · exact absurd ⟨p.2, (linkCross_refl hl hh p.1).mpr (hpq ▸ d.2)⟩ (not_pos_and_cross _)
    · exact absurd ⟨q.2, hpq ▸ c.2⟩ (not_pos_and_cross _)
    · exact absurd ⟨q.2, (linkCross_refl hl hh q.1).mpr (hpq ▸ c.2)⟩ (not_pos_and_cross _)
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hpq)
  · intro e
    by_cases hp : linkPos h e
    · exact ⟨.inl ⟨e, hp⟩, rfl⟩
    · by_cases hc : linkCross h e
      · exact ⟨.inr (.inr ⟨e, hc⟩), rfl⟩
      · exact ⟨.inr (.inl ⟨reflLink e, linkPos_reflLink_of_neg hl hh hp hc⟩), reflLink_reflLink e⟩

theorem linkIndex_inl (hl : (l : ℕ) = 2 * h) (hh : 0 < h) (p : PosLink (l := l) h) :
    linkIndex hl hh (.inl p) = p.1 := rfl
theorem linkIndex_inr_inl (hl : (l : ℕ) = 2 * h) (hh : 0 < h) (p : PosLink (l := l) h) :
    linkIndex hl hh (.inr (.inl p)) = reflLink p.1 := rfl
theorem linkIndex_inr_inr (hl : (l : ℕ) = 2 * h) (hh : 0 < h) (c : CrossLink (l := l) h) :
    linkIndex hl hh (.inr (.inr c)) = c.1 := rfl

theorem siteTime_add_space (x : Site l) {i : Axis} (hi : i ≠ timeAxis) :
    siteTime (x + Pi.single i 1) = siteTime x := by
  simp [siteTime, Pi.single_apply, Ne.symm hi]

/-- On the plane `h-1 | h`, the reflected-and-shifted site is the site itself. -/
theorem reflSite_sub_time_of_plane1 (hl : (l : ℕ) = 2 * h) (hh : 0 < h) {x : Site l}
    (hx : siteTime x + 1 = h) : reflSite x - Pi.single timeAxis 1 = x := by
  funext k
  by_cases hk : k = timeAxis
  · subst hk
    simp only [Pi.sub_apply, Pi.single_eq_same, reflSite_time]
    apply ZMod.val_injective
    have h1 := val_neg_one_sub (x timeAxis)
    have hlt := siteTime_lt x
    have hcast : (-1 - x timeAxis - 1 : ZMod l) = ((((l : ℕ) - 2 - siteTime x : ℕ)) : ZMod l) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, siteTime,
        ZMod.natCast_val, ZMod.cast_id', id]
      push_cast; ring
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    simp only [siteTime] at hx ⊢
    omega
  · simp [reflSite, hk, Pi.single_apply]

/-- On the plane `2h-1 | 0`, the reflected site is the next site in time. -/
theorem reflSite_of_plane2 (hl : (l : ℕ) = 2 * h) {x : Site l}
    (hx : siteTime x + 1 = 2 * h) : reflSite x = x + Pi.single timeAxis 1 := by
  funext k
  by_cases hk : k = timeAxis
  · subst hk
    simp only [Pi.add_apply, Pi.single_eq_same, reflSite_time]
    apply ZMod.val_injective
    rw [val_neg_one_sub, ZMod.val_add, ZMod.val_one_eq_one_mod]
    simp only [siteTime] at hx
    rw [Nat.add_mod_mod, show (x timeAxis).val + 1 = (l : ℕ) by omega, Nat.mod_self]
    omega
  · simp [reflSite, hk, Pi.single_apply]

section Coordinates

open MeasureTheory

variable {g : GaugeGroup} (hl : (l : ℕ) = 2 * h) (hh : 0 < h)
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant]

/-- Mirrored coordinates reverse temporal links. -/
def mirrorOrient (p : PosLink (l := l) h) (A : g.image) : g.image :=
  if p.1.2 = timeAxis then A⁻¹ else A

/-- Crossing coordinates are oriented from the positive to the negative half. -/
def crossOrient (c : CrossLink (l := l) h) (A : g.image) : g.image :=
  if siteTime c.1.1 + 1 = h then A else A⁻¹

/-- Positive-half coordinates. -/
def posPart (U : Configuration g l) : PosLink (l := l) h → g.image := fun p => U p.1
/-- Mirrored negative-half coordinates. -/
def mirPart (U : Configuration g l) : PosLink (l := l) h → g.image :=
  fun p => mirrorOrient p (U (reflLink p.1))
/-- Crossing coordinates. -/
def crossPart (U : Configuration g l) : CrossLink (l := l) h → g.image :=
  fun c => crossOrient c (U c.1)

private def orientAll : (PosLink (l := l) h ⊕ (PosLink (l := l) h ⊕ CrossLink (l := l) h)) →
    g.image → g.image
  | .inl _ => id
  | .inr (.inl p) => mirrorOrient p
  | .inr (.inr c) => crossOrient c

private lemma orientAll_mp (s : PosLink (l := l) h ⊕ (PosLink (l := l) h ⊕ CrossLink (l := l) h)) :
    MeasurePreserving (orientAll (g := g) s) haar haar := by
  rcases s with p | p | c
  · exact MeasurePreserving.id _
  · show MeasurePreserving (mirrorOrient p) haar haar
    by_cases hμ : p.1.2 = timeAxis
    · rw [show mirrorOrient (g := g) p = Inv.inv from funext fun A => if_pos hμ]
      exact Measure.measurePreserving_inv haar
    · rw [show mirrorOrient (g := g) p = id from funext fun A => if_neg hμ]
      exact MeasurePreserving.id _
  · show MeasurePreserving (crossOrient c) haar haar
    by_cases hc : siteTime c.1.1 + 1 = h
    · rw [show crossOrient (g := g) c = id from funext fun A => if_pos hc]
      exact MeasurePreserving.id _
    · rw [show crossOrient (g := g) c = Inv.inv from funext fun A => if_neg hc]
      exact Measure.measurePreserving_inv haar

include hl hh in
/-- **The coordinate change is measure preserving.** -/
theorem coords_measurePreserving :
    MeasurePreserving (fun U : Configuration g l => (posPart (h := h) U, (mirPart (h := h) U, crossPart (h := h) U)))
      (Measure.pi fun _ : Site l × Axis => haar)
      ((Measure.pi fun _ : PosLink (l := l) h => haar).prod
        ((Measure.pi fun _ : PosLink (l := l) h => haar).prod
          (Measure.pi fun _ : CrossLink (l := l) h => haar))) := by
  set S := PosLink (l := l) h ⊕ (PosLink (l := l) h ⊕ CrossLink (l := l) h)
  have h1 : MeasurePreserving (fun U : Configuration g l => fun s : S => U (linkIndex hl hh s))
      (Measure.pi fun _ : Site l × Axis => haar) (Measure.pi fun _ : S => haar) :=
    (measurePreserving_piCongrLeft (fun _ : Site l × Axis => haar) (linkIndex hl hh)).symm
  have h2 : MeasurePreserving (fun Z : S → g.image => fun s => orientAll s (Z s))
      (Measure.pi fun _ : S => haar) (Measure.pi fun _ : S => haar) :=
    measurePreserving_pi _ _ fun s => orientAll_mp haar s
  have h3 := measurePreserving_sumPiEquivProdPi (fun _ : S => haar)
  have h4 : MeasurePreserving
      (Prod.map id (MeasurableEquiv.sumPiEquivProdPi (fun _ : PosLink (l := l) h ⊕ CrossLink (l := l) h =>
        g.image)))
      ((Measure.pi fun _ : PosLink (l := l) h => haar).prod
        (Measure.pi fun _ : PosLink (l := l) h ⊕ CrossLink (l := l) h => haar))
      ((Measure.pi fun _ : PosLink (l := l) h => haar).prod
        ((Measure.pi fun _ : PosLink (l := l) h => haar).prod
          (Measure.pi fun _ : CrossLink (l := l) h => haar))) :=
    (MeasurePreserving.id _).prod (measurePreserving_sumPiEquivProdPi _)
  have hcomp := h4.comp (h3.comp (h2.comp h1))
  convert hcomp using 1
  funext U
  rfl

end Coordinates

section Plaquettes

variable {g : GaugeGroup}

theorem directions_fst_ne (d : Directions) : d.val.1 ≠ timeAxis := by
  have := d.2; intro h1; rw [h1] at this
  exact absurd this (not_lt.mpr (Fin.le_last _))

variable (h)

/-- Positive plaquettes: all four links positive. -/
def plaqPos (p : Site l × Directions) : Prop :=
  (p.2.val.2 ≠ timeAxis ∧ siteTime p.1 < h) ∨ (p.2.val.2 = timeAxis ∧ siteTime p.1 + 1 < h)

/-- Crossing plaquettes: temporal plaquettes on a reflection plane. -/
def plaqCross (p : Site l × Directions) : Prop :=
  p.2.val.2 = timeAxis ∧ (siteTime p.1 + 1 = h ∨ siteTime p.1 + 1 = 2 * h)

instance (p : Site l × Directions) : Decidable (plaqPos h p) := by unfold plaqPos; infer_instance
instance (p : Site l × Directions) : Decidable (plaqCross h p) := by unfold plaqCross; infer_instance

/-- Reflection of plaquettes. -/
def reflPlaq (p : Site l × Directions) : Site l × Directions :=
  if p.2.val.2 = timeAxis then (reflSite p.1 - Pi.single timeAxis 1, p.2) else (reflSite p.1, p.2)

variable {h}

theorem reflPlaq_eq_link (p : Site l × Directions) :
    (reflPlaq p).1 = (reflLink (p.1, p.2.val.2)).1 := by
  unfold reflPlaq reflLink; split_ifs <;> rfl

theorem reflPlaq_reflPlaq (p : Site l × Directions) : reflPlaq (reflPlaq p) = p := by
  have := reflLink_reflLink (p.1, p.2.val.2)
  obtain ⟨x, d⟩ := p
  unfold reflPlaq reflLink at *
  by_cases hd : d.val.2 = timeAxis
  · simp only [hd, if_true, Prod.mk.injEq] at this ⊢
    exact ⟨this.1, trivial⟩
  · simp only [hd, if_false, Prod.mk.injEq] at this ⊢
    exact ⟨this.1, trivial⟩

/-- Negative plaquettes reflect to positive ones. -/
theorem plaqPos_refl (hl : (l : ℕ) = 2 * h) (hh : 0 < h) (p : Site l × Directions) :
    plaqPos h (reflPlaq p) ↔ (¬ plaqPos h p ∧ ¬ plaqCross h p) := by
  obtain ⟨r1, r2, r3⟩ := reflLink_time_rel hl hh (p.1, p.2.val.2)
  have ht : siteTime (reflPlaq p).1 = siteTime (reflLink (p.1, p.2.val.2)).1 := by
    rw [reflPlaq_eq_link]
  have hd : (reflPlaq p).2 = p.2 := by unfold reflPlaq; split_ifs <;> rfl
  have hlt := siteTime_lt p.1
  rw [hl] at hlt
  unfold plaqPos plaqCross
  rw [hd, ht]
  simp only at r1 r2 r3
  generalize siteTime (reflLink (p.1, p.2.val.2)).1 = t' at r1 r2 r3 ⊢
  by_cases hμ : p.2.val.2 = timeAxis
  · have hlt' : siteTime p.1 + 1 < 2 * h ∨ siteTime p.1 + 1 = 2 * h := by omega
    rcases hlt' with hc | hc
    · have := r1 hμ hc; simp only [hμ, ne_eq, not_true_eq_false, false_and, true_and, false_or]
      constructor <;> intro <;> omega
    · have := r2 hμ hc; simp only [hμ, ne_eq, not_true_eq_false, false_and, true_and, false_or]
      constructor <;> intro <;> omega
  · have := r3 hμ
    simp only [hμ, ne_eq, not_false_eq_true, true_and, false_and, or_false, and_true]
    constructor <;> intro <;> omega

theorem plaqPos_links (hl : (l : ℕ) = 2 * h) {p : Site l × Directions} (hp : plaqPos h p) :
    linkPos h (p.1, p.2.val.1) ∧ linkPos h (p.1 + Pi.single p.2.val.1 1, p.2.val.2) ∧
      linkPos h (p.1 + Pi.single p.2.val.2 1, p.2.val.1) ∧ linkPos h (p.1, p.2.val.2) := by
  have hi := directions_fst_ne p.2
  have hlt := siteTime_lt p.1
  rw [hl] at hlt
  unfold plaqPos at hp
  unfold linkPos
  simp only
  rw [siteTime_add_space _ hi]
  rcases hp with ⟨hj, ht⟩ | ⟨hj, ht⟩
  · rw [siteTime_add_space _ hj]
    exact ⟨.inl ⟨hi, ht⟩, .inl ⟨hj, ht⟩, .inl ⟨hi, ht⟩, .inl ⟨hj, ht⟩⟩
  · rw [hj, siteTime_add_time, hl, Nat.mod_eq_of_lt (by omega)]
    exact ⟨.inl ⟨hi, by omega⟩, .inr ⟨rfl, ht⟩, .inl ⟨hi, by omega⟩, .inr ⟨rfl, ht⟩⟩

/-- Trace of a conjugated inverse. -/
theorem trace_re_conj_inv (A B : g.image) :
    (gmat (A⁻¹ * B⁻¹ * A)).trace.re = (gmat B).trace.re := by
  have hinv : ∀ C : g.image, gmat C⁻¹ = star (gmat C) := fun C => rfl
  have hAA : gmat A * gmat A⁻¹ = 1 := by
    show gmat (A * A⁻¹) = 1
    rw [mul_inv_cancel]; rfl
  show (gmat A⁻¹ * gmat B⁻¹ * gmat A).trace.re = _
  rw [Matrix.trace_mul_cycle, hAA, one_mul, hinv, Matrix.star_eq_conjTranspose,
    Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem not_plaqPos_and_cross (p : Site l × Directions) : ¬ (plaqPos h p ∧ plaqCross h p) := by
  rintro ⟨hp, hc⟩
  unfold plaqPos plaqCross at *
  rcases hc with ⟨hμ, hc⟩
  rcases hp with ⟨hμ', _⟩ | ⟨_, hp⟩
  · exact hμ' hμ
  · omega

/-- Positive coordinates extended to all links. -/
def ext (Z : PosLink (l := l) h → g.image) (e : Site l × Axis) : g.image :=
  if hp : linkPos h e then Z ⟨e, hp⟩ else 1

/-- Reverse temporal links. -/
def orientAxis (μ : Axis) (A : g.image) : g.image := if μ = timeAxis then A⁻¹ else A

variable (hl : (l : ℕ) = 2 * h) (hh : 0 < h)

/-- Rebuilding a configuration from its coordinates. -/
def recon (X Y : PosLink (l := l) h → g.image) (V : CrossLink (l := l) h → g.image) :
    Configuration g l := fun e =>
  if hp : linkPos h e then X ⟨e, hp⟩
  else if hc : linkCross h e then crossOrient ⟨e, hc⟩ (V ⟨e, hc⟩)
  else orientAxis e.2 (ext Y (reflLink e))

include hl hh in
theorem recon_coords (U : Configuration g l) :
    recon (posPart (h := h) U) (mirPart (h := h) U) (crossPart (h := h) U) = U := by
  funext e
  unfold recon
  by_cases hp : linkPos h e
  · rw [dif_pos hp]; rfl
  · rw [dif_neg hp]
    by_cases hc : linkCross h e
    · rw [dif_pos hc]
      simp only [crossPart, crossOrient]
      split_ifs <;> simp
    · rw [dif_neg hc]
      have hq := linkPos_reflLink_of_neg hl hh hp hc
      simp only [ext, dif_pos hq, mirPart, mirrorOrient, orientAxis, reflLink_reflLink, reflLink_snd]
      split_ifs <;> simp

theorem recon_pos {X Y : PosLink (l := l) h → g.image} {V : CrossLink (l := l) h → g.image} {e : Site l × Axis} (hp : linkPos h e) :
    recon X Y V e = ext X e := by
  simp only [recon, ext, dif_pos hp]

theorem recon_neg {X Y : PosLink (l := l) h → g.image} {V : CrossLink (l := l) h → g.image} {e : Site l × Axis} (hp : ¬ linkPos h e) (hc : ¬ linkCross h e) :
    recon X Y V e = orientAxis e.2 (ext Y (reflLink e)) := by
  simp only [recon, dif_neg hp, dif_neg hc]

/-- Positive-half energy. -/
def posEnergy (X : PosLink (l := l) h → g.image) : ℝ :=
  ∑ p : Site l × Directions, if plaqPos h p then plaqEnergy p.1 p.2 (recon X 1 1) else 0

/-- Crossing energy. -/
def crossEnergy (X Y : PosLink (l := l) h → g.image) (V : CrossLink (l := l) h → g.image) : ℝ :=
  ∑ p : Site l × Directions, if plaqCross h p then plaqEnergy p.1 p.2 (recon X Y V) else 0

theorem recon_posLink {X Y : PosLink (l := l) h → g.image} {V : CrossLink (l := l) h → g.image}
    {e : Site l × Axis} (hp : linkPos h e) : recon X Y V e = X ⟨e, hp⟩ := by
  simp only [recon, dif_pos hp]

include hl hh in
theorem recon_reflLink {X Y : PosLink (l := l) h → g.image} {V : CrossLink (l := l) h → g.image}
    {e : Site l × Axis} (hp : linkPos h e) :
    recon X Y V (reflLink e) = orientAxis e.2 (Y ⟨e, hp⟩) := by
  have hn := (linkPos_refl hl hh e).mp hp
  rw [recon_neg hn.1 hn.2, reflLink_snd, reflLink_reflLink]
  simp only [ext, dif_pos hp]

theorem plaqEnergy_congr {x x' : Site l} {d : Directions} {U U' : Configuration g l}
    (h : plaquette U x d.val.1 d.val.2 = plaquette U' x' d.val.1 d.val.2) :
    plaqEnergy x d U = plaqEnergy x' d U' := by
  unfold plaqEnergy; rw [h]

include hl in
/-- Positive plaquettes only see the positive coordinates. -/
theorem plaqEnergy_pos (X Y : PosLink (l := l) h → g.image) (V : CrossLink (l := l) h → g.image)
    {p : Site l × Directions} (hp : plaqPos h p) :
    plaqEnergy p.1 p.2 (recon X Y V) = plaqEnergy p.1 p.2 (recon X 1 1) := by
  obtain ⟨l1, l2, l3, l4⟩ := plaqPos_links hl hp
  apply plaqEnergy_congr
  simp only [plaquette, recon_posLink l1, recon_posLink l2, recon_posLink l3, recon_posLink l4]

include hl hh in
/-- Reflected positive plaquettes see the mirrored coordinates. -/
theorem plaqEnergy_refl (X Y : PosLink (l := l) h → g.image) (V : CrossLink (l := l) h → g.image)
    {p : Site l × Directions} (hp : plaqPos h p) :
    plaqEnergy (reflPlaq p).1 (reflPlaq p).2 (recon X Y V) = plaqEnergy p.1 p.2 (recon Y 1 1) := by
  obtain ⟨l1, l2, l3, l4⟩ := plaqPos_links hl hp
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  have hi : i ≠ timeAxis := directions_fst_ne ⟨(i, j), hij⟩
  simp only at l1 l2 l3 l4
  have q1 := recon_reflLink hl hh (X := X) (Y := Y) (V := V) l1
  have q2 := recon_reflLink hl hh (X := X) (Y := Y) (V := V) l2
  have q3 := recon_reflLink hl hh (X := X) (Y := Y) (V := V) l3
  have q4 := recon_reflLink hl hh (X := X) (Y := Y) (V := V) l4
  have p1 := recon_posLink (X := Y) (Y := 1) (V := 1) l1
  have p2 := recon_posLink (X := Y) (Y := 1) (V := 1) l2
  have p3 := recon_posLink (X := Y) (Y := 1) (V := 1) l3
  have p4 := recon_posLink (X := Y) (Y := 1) (V := 1) l4
  set a := Y ⟨(x, i), l1⟩
  set b := Y ⟨(x + Pi.single i 1, j), l2⟩
  set c := Y ⟨(x + Pi.single j 1, i), l3⟩
  set d := Y ⟨(x, j), l4⟩
  by_cases hj : j = timeAxis
  · subst hj
    have k1 : reflLink (x, i) = (reflSite x - Pi.single timeAxis 1 + Pi.single timeAxis 1, i) := by
      simp [reflLink, hi]
    have k2 : reflLink (x + Pi.single i 1, timeAxis) =
        (reflSite x - Pi.single timeAxis 1 + Pi.single i 1, timeAxis) := by
      simp only [reflLink, if_true, reflSite_add_space _ hi]; abel_nf
    have k3 : reflLink (x + Pi.single timeAxis 1, i) = (reflSite x - Pi.single timeAxis 1, i) := by
      simp [reflLink, hi, reflSite_add_time]
    have k4 : reflLink (x, timeAxis) = (reflSite x - Pi.single timeAxis 1, timeAxis) := by
      simp [reflLink]
    rw [k1] at q1; rw [k2] at q2; rw [k3] at q3; rw [k4] at q4
    simp only [orientAxis, hi, if_false, if_true] at q1 q2 q3 q4
    rw [show reflPlaq (x, (⟨(i, timeAxis), hij⟩ : Directions)) =
        (reflSite x - Pi.single timeAxis 1, ⟨(i, timeAxis), hij⟩) from if_pos rfl]
    unfold plaqEnergy
    simp only [plaquette]
    rw [q1, q2, q3, q4, p1, p2, p3, p4]
    congr 2
    have := trace_re_conj_inv d (a * (b * (c⁻¹ * d⁻¹)))
    rw [show c * (b⁻¹ * (a⁻¹ * d⁻¹⁻¹)) = d⁻¹ * (a * (b * (c⁻¹ * d⁻¹)))⁻¹ * d by group]
    exact this
  · have k1 : reflLink (x, i) = (reflSite x, i) := by simp [reflLink, hi]
    have k2 : reflLink (x + Pi.single i 1, j) = (reflSite x + Pi.single i 1, j) := by
      simp [reflLink, hj, reflSite_add_space _ hi]
    have k3 : reflLink (x + Pi.single j 1, i) = (reflSite x + Pi.single j 1, i) := by
      simp [reflLink, hi, reflSite_add_space _ hj]
    have k4 : reflLink (x, j) = (reflSite x, j) := by simp [reflLink, hj]
    rw [k1] at q1; rw [k2] at q2; rw [k3] at q3; rw [k4] at q4
    simp only [orientAxis, hi, hj, if_false] at q1 q2 q3 q4
    rw [show reflPlaq (x, (⟨(i, j), hij⟩ : Directions)) = (reflSite x, ⟨(i, j), hij⟩) from if_neg hj]
    apply plaqEnergy_congr
    simp only [plaquette]
    rw [q1, q2, q3, q4, p1, p2, p3, p4]

include hl hh in
/-- **Energy decomposition.** -/
theorem wilsonEnergy_recon (X Y : PosLink (l := l) h → g.image) (V : CrossLink (l := l) h → g.image) :
    wilsonEnergy (recon X Y V) = posEnergy X + posEnergy Y + crossEnergy X Y V := by
  classical
  set f := fun p : Site l × Directions => plaqEnergy p.1 p.2 (recon X Y V) with hf
  have hW : wilsonEnergy (recon X Y V) = ∑ p, f p := rfl
  have hsplit : ∀ p, f p = ((if plaqPos h p then f p else 0) + (if plaqCross h p then f p else 0))
      + (if ¬ plaqPos h p ∧ ¬ plaqCross h p then f p else 0) := by
    intro p
    have := not_plaqPos_and_cross (h := h) p
    by_cases h1 : plaqPos h p <;> by_cases h2 : plaqCross h p <;> simp_all
  have hpos : ∑ p, (if plaqPos h p then f p else 0) = posEnergy X := by
    unfold posEnergy
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · exact plaqEnergy_pos hl X Y V hp
    · rfl
  have hneg : ∑ p, (if ¬ plaqPos h p ∧ ¬ plaqCross h p then f p else 0) = posEnergy Y := by
    rw [← Equiv.sum_comp (Function.Involutive.toPerm _ reflPlaq_reflPlaq)]
    unfold posEnergy
    refine Finset.sum_congr rfl fun p _ => ?_
    show (if ¬ plaqPos h (reflPlaq p) ∧ ¬ plaqCross h (reflPlaq p) then f (reflPlaq p) else 0) = _
    have hiff : (¬ plaqPos h (reflPlaq p) ∧ ¬ plaqCross h (reflPlaq p)) ↔ plaqPos h p := by
      rw [← plaqPos_refl hl hh (reflPlaq p), reflPlaq_reflPlaq]
    by_cases hp : plaqPos h p
    · rw [if_pos (hiff.mpr hp), if_pos hp]
      exact plaqEnergy_refl hl hh X Y V hp
    · rw [if_neg (mt hiff.mp hp), if_neg hp]
  rw [hW, Finset.sum_congr rfl (fun p _ => hsplit p), Finset.sum_add_distrib,
    Finset.sum_add_distrib, hpos, hneg]
  unfold crossEnergy
  ring

end Plaquettes

section Gauge

variable {g : GaugeGroup}

/-- Crossing coordinates extended by `1`. -/
def crossExt (W : CrossLink (l := l) h → g.image) (e : Site l × Axis) : g.image :=
  if hc : linkCross h e then W ⟨e, hc⟩ else 1

/-- Gauge transformation of the positive half, driven by crossing variables at boundary sites. -/
def posGauge (W : CrossLink (l := l) h → g.image) (s : Site l) : g.image :=
  if siteTime s + 1 = h then crossExt W (s, timeAxis)
  else if siteTime s = 0 then crossExt W (s - Pi.single timeAxis 1, timeAxis) else 1

/-- Gauge action on configurations. -/
def gaugeAct (t : Site l → g.image) (U : Configuration g l) : Configuration g l :=
  fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹

/-- Gauge transformation of the whole lattice: `W` on the positive half, `W'` mirrored. -/
def fullGauge (W W' : CrossLink (l := l) h → g.image) (s : Site l) : g.image :=
  if siteTime s < h then posGauge W s else posGauge W' (reflSite s)

/-- The gauge action on positive coordinates. -/
def gam (W : CrossLink (l := l) h → g.image) (X : PosLink (l := l) h → g.image) :
    PosLink (l := l) h → g.image :=
  fun p => posGauge W p.1.1 * X p * (posGauge W (p.1.1 + Pi.single p.1.2 1))⁻¹

theorem siteTime_end (x : Site l) (μ : Axis) :
    siteTime (x + Pi.single μ 1) = if μ = timeAxis then (siteTime x + 1) % l else siteTime x := by
  split_ifs with hμ
  · subst hμ; exact siteTime_add_time x
  · exact siteTime_add_space x hμ

variable (hl : (l : ℕ) = 2 * h) (hh : 2 ≤ h)

include hl hh in
/-- **Gauge identity**: the transformed coordinates rebuild a gauge transform of the
configuration with trivial crossing links. -/
theorem recon_gauge (W W' : CrossLink (l := l) h → g.image) (X Y : PosLink (l := l) h → g.image) :
    recon (gam W X) (gam W' Y) (W * W'⁻¹) = gaugeAct (fullGauge W W') (recon X Y 1) := by
  have hh0 : 0 < h := by omega
  funext ⟨x, μ⟩
  have hlt := siteTime_lt x
  rw [hl] at hlt
  have hend := siteTime_end x μ
  simp only [gaugeAct]
  by_cases hp : linkPos h (x, μ)
  · rw [recon_posLink hp, recon_posLink hp]
    have ht : siteTime x < h ∧ siteTime (x + Pi.single μ 1) < h := by
      unfold linkPos at hp; simp only at hp
      by_cases hμ : μ = timeAxis
      · subst hμ
        simp only [ne_eq, not_true_eq_false, false_and, true_and, false_or, ↓reduceIte] at hp hend
        rw [Nat.mod_eq_of_lt (by omega)] at hend; omega
      · simp only [hμ, ne_eq, not_false_eq_true, true_and, false_and, or_false, ↓reduceIte] at hp hend
        omega
    simp only [gam, fullGauge, if_pos ht.1, if_pos ht.2]
  · by_cases hc : linkCross h (x, μ)
    · simp only [recon, dif_neg hp, dif_pos hc]
      have hc2 := hc
      obtain ⟨hμ, hc'⟩ := hc2
      simp only at hμ hc'
      subst hμ
      simp only [↓reduceIte] at hend
      rcases hc' with h1 | h2
      · have hcr : crossOrient (g := g) ⟨(x, timeAxis), hc⟩ = id := funext fun A => if_pos h1
        have hx : reflSite (x + Pi.single timeAxis 1) = x := by
          rw [reflSite_add_time, reflSite_sub_time_of_plane1 hl hh0 h1]
        have ht2 : ¬ siteTime (x + Pi.single timeAxis 1) < h := by
          rw [hend, Nat.mod_eq_of_lt (by omega)]; omega
        simp only [hcr, id, fullGauge, if_pos (show siteTime x < h by omega), if_neg ht2, hx,
          posGauge, if_pos h1, crossExt, dif_pos hc, Pi.mul_apply, Pi.inv_apply, Pi.one_apply,
          mul_one]
      · have hcr : crossOrient (g := g) ⟨(x, timeAxis), hc⟩ = Inv.inv :=
          funext fun A => if_neg (by simp only; omega)
        have hx : reflSite x = x + Pi.single timeAxis 1 := reflSite_of_plane2 hl h2
        have ht0 : siteTime (x + Pi.single timeAxis 1) = 0 := by
          rw [hend, show siteTime x + 1 = (l : ℕ) by omega, Nat.mod_self]
        have hsub : x + Pi.single timeAxis 1 - Pi.single timeAxis 1 = x := add_sub_cancel_right _ _
        simp only [hcr, fullGauge, if_neg (show ¬ siteTime x < h by omega), hx, posGauge, ht0,
          if_neg (show ¬ (0 + 1 = h) by omega),
          if_true, hsub, crossExt, dif_pos hc, Pi.mul_apply, Pi.inv_apply, Pi.one_apply,
          show (0 : ℕ) < h from hh0]
        group
    · rw [recon_neg hp hc, recon_neg hp hc]
      have hq := linkPos_reflLink_of_neg hl hh0 hp hc
      simp only [ext, dif_pos hq, gam]
      generalize Y ⟨reflLink (x, μ), hq⟩ = yv
      have ht : ¬ siteTime x < h ∧ ¬ siteTime (x + Pi.single μ 1) < h := by
        unfold linkPos at hp
        unfold linkCross at hc
        simp only at hp hc
        by_cases hμ : μ = timeAxis
        · subst hμ
          simp only [ne_eq, not_true_eq_false, false_and, true_and, false_or, ↓reduceIte] at hp hc hend
          rw [Nat.mod_eq_of_lt (by omega)] at hend
          omega
        · simp only [hμ, ne_eq, not_false_eq_true, true_and, false_and, or_false, ↓reduceIte] at hp hc hend
          omega
      simp only [fullGauge, if_neg ht.1, if_neg ht.2]
      by_cases hμ : μ = timeAxis
      · subst hμ
        have k : reflLink (x, timeAxis) = (reflSite x - Pi.single timeAxis 1, timeAxis) := by
          simp [reflLink]
        rw [k]
        simp only [orientAxis, if_true, sub_add_cancel, reflSite_add_time]
        group
      · have k : reflLink (x, μ) = (reflSite x, μ) := by simp [reflLink, hμ]
        rw [k]
        simp only [orientAxis, hμ, if_false, reflSite_add_space _ hμ]

theorem plaqEnergy_gauge (x : Site l) (d : Directions) (t : Site l → g.image) (U : Configuration g l) :
    plaqEnergy x d (gaugeAct t U) = plaqEnergy x d U := by
  have := plaqTrace_invariant d x t U
  unfold plaqTrace at this
  unfold plaqEnergy gaugeAct
  rw [this]

include hl hh in
theorem posEnergy_gam (W : CrossLink (l := l) h → g.image) (X : PosLink (l := l) h → g.image) :
    posEnergy (gam W X) = posEnergy X := by
  have hh0 : 0 < h := by omega
  unfold posEnergy
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with hp
  · rw [← plaqEnergy_pos hl (gam W X) (gam 1 1) (W * 1⁻¹) hp, recon_gauge hl hh W 1 X 1,
      plaqEnergy_gauge]
  · rfl

include hl hh in
theorem crossEnergy_gauge (W W' : CrossLink (l := l) h → g.image) (X Y : PosLink (l := l) h → g.image) :
    crossEnergy (gam W X) (gam W' Y) (W * W'⁻¹) = crossEnergy X Y 1 := by
  unfold crossEnergy
  rw [recon_gauge hl hh W W' X Y]
  simp only [plaqEnergy_gauge]

/-- Real inner product of two matrices' entries. -/
def entryPair (A B : g.image) : ℝ :=
  ∑ a, ∑ b, ((gmat A a b).re * (gmat B a b).re + (gmat A a b).im * (gmat B a b).im)

theorem entryPair_comm (A B : g.image) : entryPair A B = entryPair B A := by
  unfold entryPair
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem trace_re_mul_inv (A B : g.image) : (gmat (A * B⁻¹)).trace.re = entryPair A B := by
  show (gmat A * star (gmat B)).trace.re = _
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, entryPair]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem crossOrient_one (c : CrossLink (l := l) h) : crossOrient c (1 : g.image) = 1 := by
  unfold crossOrient; split_ifs <;> simp

theorem recon_cross_one {X Y : PosLink (l := l) h → g.image} {e : Site l × Axis}
    (hc : linkCross h e) : recon X Y 1 e = 1 := by
  have hp : ¬ linkPos h e := fun hp => not_pos_and_cross e ⟨hp, hc⟩
  simp only [recon, dif_neg hp, dif_pos hc, Pi.one_apply, crossOrient_one]

/-- The positive spatial link of a crossing plaquette. -/
def bLink (p : Site l × Directions) : Site l × Axis :=
  if siteTime p.1 + 1 = h then (p.1, p.2.val.1) else (p.1 + Pi.single timeAxis 1, p.2.val.1)

include hl hh in
/-- **Crossing plaquettes with trivial crossing links** are traces `tr (X Y⁻¹)`. -/
theorem plaqEnergy_cross (X Y : PosLink (l := l) h → g.image) {p : Site l × Directions}
    (hp : plaqCross h p) :
    plaqEnergy p.1 p.2 (recon X Y 1) =
      1 - entryPair (ext X (bLink (h := h) p)) (ext Y (bLink (h := h) p)) / ((g.n + 1 : ℕ) : ℝ) := by
  have hh0 : 0 < h := by omega
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  have hi : i ≠ timeAxis := directions_fst_ne ⟨(i, j), hij⟩
  obtain ⟨hj, hpl⟩ := hp
  simp only at hj hpl
  subst hj
  have hlt := siteTime_lt x
  have hci : linkCross h (x + Pi.single i 1, timeAxis) := by
    refine ⟨rfl, ?_⟩; simp only; rw [siteTime_add_space _ hi]; exact hpl
  have hcT : linkCross h (x, timeAxis) := ⟨rfl, hpl⟩
  unfold plaqEnergy
  simp only [plaquette, recon_cross_one hci, recon_cross_one hcT, inv_one, mul_one, one_mul]
  rcases hpl with h1 | h2
  · have hb : bLink (h := h) (x, (⟨(i, timeAxis), hij⟩ : Directions)) = (x, i) := if_pos h1
    have hpx : linkPos h (x, i) := .inl ⟨hi, by simp only; omega⟩
    have hx : reflSite x = x + Pi.single timeAxis 1 :=
      sub_eq_iff_eq_add.mp (reflSite_sub_time_of_plane1 hl hh0 h1)
    have q := recon_reflLink hl hh0 (X := X) (Y := Y) (V := 1) hpx
    rw [show reflLink (x, i) = (x + Pi.single timeAxis 1, i) by simp [reflLink, hi, hx]] at q
    simp only [orientAxis, hi, if_false] at q
    rw [hb, q, recon_posLink hpx, trace_re_mul_inv]
    simp only [ext, dif_pos hpx]
  · have hb : bLink (h := h) (x, (⟨(i, timeAxis), hij⟩ : Directions)) =
        (x + Pi.single timeAxis 1, i) := if_neg (by simp only; omega)
    have ht0 : siteTime (x + Pi.single timeAxis 1) = 0 := by
      rw [siteTime_add_time, show siteTime x + 1 = (l : ℕ) by omega, Nat.mod_self]
    have hpz : linkPos h (x + Pi.single timeAxis 1, i) := .inl ⟨hi, by simp only; omega⟩
    have hx : reflSite (x + Pi.single timeAxis 1) = x := by
      rw [← reflSite_of_plane2 hl h2, reflSite_reflSite]
    have q := recon_reflLink hl hh0 (X := X) (Y := Y) (V := 1) hpz
    rw [show reflLink (x + Pi.single timeAxis 1, i) = (x, i) by simp [reflLink, hi, hx]] at q
    simp only [orientAxis, hi, if_false] at q
    rw [hb, q, recon_posLink hpz, trace_re_mul_inv, entryPair_comm]
    simp only [ext, dif_pos hpz]

end Gauge

section Assembly

open MeasureTheory Filter

/-- Haar probability measures on compact groups are right invariant. -/
theorem compact_haar_rightInvariant {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  constructor
  intro a
  haveI : IsProbabilityMeasure (μ.map (· * a)) :=
    ⟨by rw [Measure.map_apply (measurable_mul_const a) MeasurableSet.univ]; simp⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Haar probability measures on compact groups are inversion invariant. -/
theorem compact_haar_invInvariant {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] : μ.IsInvInvariant := by
  have := compact_haar_rightInvariant μ
  have : IsProbabilityMeasure μ.inv := ⟨by rw [Measure.inv_apply, Set.inv_univ, measure_univ]⟩
  have : μ.inv.IsHaarMeasure := { }
  exact ⟨Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

variable {g : GaugeGroup}

/-- Complex observables against the Wilson law. -/
theorem integral_wilsonLaw_complex (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (F : Configuration g l → ℂ) :
    ∫ U, F U ∂wilsonLaw g l β haar =
      ∫ U, (((Real.exp (-β * wilsonEnergy U) / wilsonPartition l β haar : ℝ)) : ℂ) * F U
        ∂(Measure.pi fun _ : Site l × Axis => haar) := by
  have hmeas : Measurable fun U : Configuration g l =>
      (Real.exp (-β * wilsonEnergy U) / wilsonPartition l β haar).toNNReal :=
    ((Real.continuous_exp.comp (continuous_const.mul wilsonEnergy_continuous)).div_const _
      |>.measurable).real_toNNReal
  change ∫ U, F U ∂((Measure.pi fun _ => haar).withDensity fun U =>
    ((Real.exp (-β * wilsonEnergy U) / wilsonPartition l β haar).toNNReal : ENNReal)) = _
  rw [integral_withDensity_eq_integral_smul hmeas]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [NNReal.smul_def, Complex.real_smul]
  rw [Real.coe_toNNReal _ (div_pos (Real.exp_pos _) (wilsonPartition_pos l β haar)).le]

theorem ext_continuous (e : Site l × Axis) :
    Continuous fun X : PosLink (l := l) h → g.image => ext X e := by
  unfold ext; split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem recon_continuous :
    Continuous fun q : ((PosLink (l := l) h → g.image) × (PosLink (l := l) h → g.image)) ×
      (CrossLink (l := l) h → g.image) => recon q.1.1 q.1.2 q.2 := by
  refine continuous_pi fun e => ?_
  by_cases hp : linkPos h e
  · simp only [recon, dif_pos hp]
    exact (continuous_apply _).comp (continuous_fst.comp continuous_fst)
  · by_cases hc : linkCross h e
    · simp only [recon, dif_neg hp, dif_pos hc, crossOrient]
      split_ifs
      · exact (continuous_apply _).comp continuous_snd
      · exact ((continuous_apply _).comp continuous_snd).inv
    · simp only [recon, dif_neg hp, dif_neg hc, orientAxis]
      have : Continuous fun q : ((PosLink (l := l) h → g.image) × (PosLink (l := l) h → g.image)) ×
          (CrossLink (l := l) h → g.image) => ext q.1.2 (reflLink e) :=
        (ext_continuous (reflLink e)).comp (continuous_snd.comp continuous_fst)
      split_ifs
      · exact this.inv
      · exact this

theorem posEnergy_continuous : Continuous (posEnergy (l := l) (h := h) (g := g)) := by
  unfold posEnergy
  refine continuous_finsetSum _ fun p _ => ?_
  split_ifs
  · exact (plaqEnergy_continuous p.1 p.2).comp (recon_continuous.comp
      ((continuous_id.prodMk continuous_const).prodMk continuous_const))
  · exact continuous_const

theorem crossEnergy_continuous :
    Continuous fun q : ((PosLink (l := l) h → g.image) × (PosLink (l := l) h → g.image)) ×
      (CrossLink (l := l) h → g.image) => crossEnergy q.1.1 q.1.2 q.2 := by
  refine continuous_finsetSum _ fun p _ => ?_
  split_ifs
  · exact (plaqEnergy_continuous p.1 p.2).comp recon_continuous
  · exact continuous_const

theorem plaqEnergy_le_two (x : Site l) (d : Directions) (U : Configuration g l) :
    plaqEnergy x d U ≤ 2 := by
  have hb := plaqTrace_norm_le d x U
  have h1 := Complex.abs_re_le_norm (plaqTrace d x U)
  have h2 := neg_abs_le (plaqTrace d x U).re
  have hm : (0 : ℝ) < ((g.n + 1 : ℕ) : ℝ) := by positivity
  show 1 - (plaqTrace d x U).re / ((g.n + 1 : ℕ) : ℝ) ≤ 2
  have : -1 ≤ (plaqTrace d x U).re / ((g.n + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hm]; push_cast at hb ⊢; linarith
  linarith

theorem sum_ite_bounds (s : Site l × Directions → Prop) [DecidablePred s]
    (f : Site l × Directions → ℝ) (h0 : ∀ p, 0 ≤ f p) (h2 : ∀ p, f p ≤ 2) :
    0 ≤ ∑ p, (if s p then f p else 0) ∧
      ∑ p, (if s p then f p else 0) ≤ Fintype.card (Site l × Directions) * 2 := by
  refine ⟨Finset.sum_nonneg fun p _ => ?_, ?_⟩
  · split_ifs
    · exact h0 p
    · exact le_rfl
  · calc ∑ p, (if s p then f p else 0) ≤ ∑ _p : Site l × Directions, (2 : ℝ) :=
          Finset.sum_le_sum fun p _ => by
            split_ifs
            · exact h2 p
            · norm_num
      _ = Fintype.card (Site l × Directions) * 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem posEnergy_bounds (X : PosLink (l := l) h → g.image) :
    0 ≤ posEnergy X ∧ posEnergy X ≤ Fintype.card (Site l × Directions) * 2 :=
  sum_ite_bounds _ _ (fun p => plaqEnergy_nonneg _ _ _) (fun p => plaqEnergy_le_two _ _ _)

theorem crossEnergy_bounds (X Y : PosLink (l := l) h → g.image) (V : CrossLink (l := l) h → g.image) :
    0 ≤ crossEnergy X Y V ∧ crossEnergy X Y V ≤ Fintype.card (Site l × Directions) * 2 :=
  sum_ite_bounds _ _ (fun p => plaqEnergy_nonneg _ _ _) (fun p => plaqEnergy_le_two _ _ _)

variable (h) in
/-- Number of crossing plaquettes. -/
def crossCount : ℝ := ∑ p : Site l × Directions, if plaqCross h p then (1 : ℝ) else 0

theorem crossCount_bounds :
    0 ≤ crossCount (l := l) h ∧ crossCount (l := l) h ≤ Fintype.card (Site l × Directions) * 2 :=
  sum_ite_bounds _ _ (fun _ => zero_le_one) (fun _ => by norm_num)

/-- Feature index: crossing plaquette, matrix entry, real or imaginary part. -/
abbrev FeatIdx (l : ℕ+) (g : GaugeGroup) :=
  (Site l × Directions) × (Fin (g.n + 1) × Fin (g.n + 1)) × Bool

/-- Real features of the boundary links. -/
def feat (X : PosLink (l := l) h → g.image) (i : FeatIdx l g) : ℝ :=
  if plaqCross h i.1 then
    (if i.2.2 then (gmat (ext X (bLink (h := h) i.1)) i.2.1.1 i.2.1.2).re
      else (gmat (ext X (bLink (h := h) i.1)) i.2.1.1 i.2.1.2).im)
  else 0

theorem feat_sum (X Y : PosLink (l := l) h → g.image) :
    ∑ i, feat X i * feat Y i =
      ∑ p : Site l × Directions,
        if plaqCross h p then entryPair (ext X (bLink (h := h) p)) (ext Y (bLink (h := h) p)) else 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : plaqCross h p
  · simp only [feat, if_pos hp, Fintype.sum_prod_type, Fintype.sum_bool, if_true,
      Bool.false_eq_true, if_false, entryPair]
  · simp [feat, hp]

theorem feat_bound (X : PosLink (l := l) h → g.image) (i : FeatIdx l g) : |feat X i| ≤ 1 := by
  have he := entry_norm_bound_of_unitary
    ((ext X (bLink (h := h) i.1) : UnitaryRepresentation g.n)).2 i.2.1.1 i.2.1.2
  unfold feat
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans he
  · exact (Complex.abs_im_le_norm _).trans he
  · simp

theorem feat_continuous (i : FeatIdx l g) :
    Continuous fun X : PosLink (l := l) h → g.image => feat X i := by
  have hm : Continuous fun A : g.image => gmat A :=
    continuous_subtype_val.comp continuous_subtype_val
  have he : Continuous fun X : PosLink (l := l) h → g.image =>
      gmat (ext X (bLink (h := h) i.1)) i.2.1.1 i.2.1.2 :=
    (continuous_apply _).comp ((continuous_apply _).comp (hm.comp (ext_continuous _)))
  unfold feat
  split_ifs
  · exact Complex.continuous_re.comp he
  · exact Complex.continuous_im.comp he
  · exact continuous_const

theorem posGauge_continuous (s : Site l) :
    Continuous fun W : CrossLink (l := l) h → g.image => posGauge W s := by
  have hx : ∀ e : Site l × Axis, Continuous fun W : CrossLink (l := l) h → g.image => crossExt W e := by
    intro e; unfold crossExt; split_ifs
    · exact continuous_apply _
    · exact continuous_const
  unfold posGauge; split_ifs
  · exact hx _
  · exact hx _
  · exact continuous_const

theorem gam_continuous :
    Continuous fun q : (PosLink (l := l) h → g.image) × (CrossLink (l := l) h → g.image) =>
      gam q.2 q.1 := by
  refine continuous_pi fun p => ?_
  exact (((posGauge_continuous _).comp continuous_snd).mul
    ((continuous_apply p).comp continuous_fst)).mul
    (((posGauge_continuous _).comp continuous_snd).inv)

theorem gam_measurePreserving (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] (W : CrossLink (l := l) h → g.image) :
    MeasurePreserving (gam W) (Measure.pi fun _ : PosLink (l := l) h => haar)
      (Measure.pi fun _ : PosLink (l := l) h => haar) := by
  haveI := compact_haar_rightInvariant haar
  exact measurePreserving_pi _ _ fun p =>
    (measurePreserving_mul_right haar _).comp (measurePreserving_mul_left haar _)

end Assembly

section Final

open MeasureTheory Filter

variable {g : GaugeGroup}

/-- **The crossing identity** required by the abstract theorem. -/
theorem hcross_identity (hl : (l : ℕ) = 2 * h) (hh : 2 ≤ h) (β : ℝ)
    (W W' : CrossLink (l := l) h → g.image) (X Y : PosLink (l := l) h → g.image) :
    β * crossEnergy (gam W X) (gam W' Y) (W * W'⁻¹) - β * crossCount (l := l) h =
      -(β / ((g.n + 1 : ℕ) : ℝ) * ∑ i, feat X i * feat Y i) := by
  rw [crossEnergy_gauge hl hh, feat_sum]
  unfold crossEnergy crossCount
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : plaqCross h p
  · rw [if_pos hp, if_pos hp, if_pos hp, plaqEnergy_cross hl hh X Y hp]
    have hm : (0 : ℝ) < ((g.n + 1 : ℕ) : ℝ) := by positivity
    field_simp
    ring
  · simp [hp]

private lemma bdd_int {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {f : Ω → ℂ} (hf : Measurable f) (C : ℝ) (hC : ∀ ω, ‖f ω‖ ≤ C) : Integrable f ν :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable (Eventually.of_forall hC)

def boundaryFeatureRead (haar : Measure g.image) (β : ℝ)
    (F : (PosLink (l := l) h → g.image) → ℂ) (X : PosLink (l := l) h → g.image) :=
  (∫ W, F (gam W X) ∂(Measure.pi fun _ : CrossLink (l := l) h => haar)) *
    ((Real.exp (-(β * posEnergy X)) : ℝ) : ℂ)

def boundaryPower (haar : Measure g.image) (β : ℝ)
    (F : (PosLink (l := l) h → g.image) → ℂ) (m : ℕ) :=
  featurePower (Measure.pi fun _ : PosLink (l := l) h => haar) feat
    (boundaryFeatureRead haar β F) m

theorem boundaryPower_nonneg (haar : Measure g.image) (β : ℝ)
    (F : (PosLink (l := l) h → g.image) → ℂ) (m : ℕ) : 0 ≤ boundaryPower haar β F m :=
  featurePower_nonneg _ _ _ _

theorem wilson_reflection_floor (hl : (l : ℕ) = 2 * h) (hh : 2 ≤ h) {β : ℝ} (hβ : 0 ≤ β)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (F : (PosLink (l := l) h → g.image) → ℂ) (hFm : Measurable F) {BF : ℝ} (hBF : 0 ≤ BF)
    (hFb : ∀ X, ‖F X‖ ≤ BF) (m : ℕ) :
    Real.exp (-β * crossCount (l := l) h) / wilsonPartition l β haar *
      ((β / ((g.n + 1 : ℕ) : ℝ))^m / m.factorial * boundaryPower haar β F m) ≤ (∫ U, F (posPart U) * starRingEnd ℂ (F (mirPart U)) ∂wilsonLaw g l β haar).re := by
  have hh0 : 0 < h := by omega
  have := compact_haar_rightInvariant haar
  have := compact_haar_invInvariant haar
  set N : ℝ := (Fintype.card (Site l × Directions) : ℝ)
  set Z := wilsonPartition l β haar
  have hZ : 0 < Z := wilsonPartition_pos l β haar
  set K := crossCount (l := l) h
  set mR : ℝ := ((g.n + 1 : ℕ) : ℝ)
  -- The abstract theorem.
  have habs : (β/mR)^m / m.factorial * boundaryPower haar β F m ≤ (∫ X, ∫ Y, ∫ V, F X * starRingEnd ℂ (F Y) *
      ((Real.exp (-(β * posEnergy X + β * posEnergy Y + (β * crossEnergy X Y V - β * K))) : ℝ) : ℂ)
        ∂(Measure.pi fun _ : CrossLink (l := l) h => haar)
        ∂(Measure.pi fun _ : PosLink (l := l) h => haar)
        ∂(Measure.pi fun _ : PosLink (l := l) h => haar)).re := by
    refine reflection_floor_abstract (μG := haar) (ι := FeatIdx l g) gam gam_continuous.measurable
      (gam_measurePreserving haar) (fun X => β * posEnergy X)
      (continuous_const.mul posEnergy_continuous).measurable (Bp := β * (N * 2)) ?_ ?_
      (fun X Y V => β * crossEnergy X Y V - β * K)
      ((continuous_const.mul crossEnergy_continuous).sub continuous_const).measurable
      (Bc := β * (N * 2)) ?_ feat (fun i => (feat_continuous i).measurable) (Ba := 1) feat_bound
      (c := β / mR) (div_nonneg hβ (by positivity)) (fun W W' X Y => hcross_identity hl hh β W W' X Y)
      F hFm hBF hFb m
    · intro X
      obtain ⟨h0, h2⟩ := posEnergy_bounds X
      rw [abs_of_nonneg (mul_nonneg hβ h0)]
      exact mul_le_mul_of_nonneg_left h2 hβ
    · intro W X
      simp only [posEnergy_gam hl hh]
    · intro X Y V
      obtain ⟨c0, c2⟩ := crossEnergy_bounds X Y V
      obtain ⟨k0, k2⟩ := crossCount_bounds (l := l) (h := h)
      have a1 := mul_nonneg hβ c0
      have a2 := mul_le_mul_of_nonneg_left c2 hβ
      have b1 := mul_nonneg hβ k0
      have b2 := mul_le_mul_of_nonneg_left k2 hβ
      rw [abs_le]; constructor <;> linarith
  -- The law as a prior integral, transported to coordinates.
  rw [integral_wilsonLaw_complex]
  set κ : ℝ := Real.exp (-β * K) / Z
  set Ψ : (PosLink (l := l) h → g.image) × ((PosLink (l := l) h → g.image) ×
      (CrossLink (l := l) h → g.image)) → ℂ := fun q =>
    (((Real.exp (-β * wilsonEnergy (recon q.1 q.2.1 q.2.2)) / Z : ℝ)) : ℂ) *
      (F q.1 * starRingEnd ℂ (F q.2.1)) with hΨ
  have hrc : Continuous fun q : (PosLink (l := l) h → g.image) × ((PosLink (l := l) h → g.image) ×
      (CrossLink (l := l) h → g.image)) => recon q.1 q.2.1 q.2.2 :=
    recon_continuous.comp ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))
  have hconj : Measurable (starRingEnd ℂ : ℂ → ℂ) := Complex.continuous_conj.measurable
  have hΨm : Measurable Ψ :=
    (Complex.measurable_ofReal.comp ((Real.continuous_exp.comp
      (continuous_const.mul (wilsonEnergy_continuous.comp hrc))).div_const _).measurable).mul
      ((hFm.comp measurable_fst).mul (hconj.comp (hFm.comp (measurable_fst.comp measurable_snd))))
  have hΨb : ∀ q, ‖Ψ q‖ ≤ Z⁻¹ * (BF * BF) := by
    intro q
    simp only [hΨ, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have he : Real.exp (-β * wilsonEnergy (recon q.1 q.2.1 q.2.2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [wilsonEnergy_nonneg (recon q.1 q.2.1 q.2.2)])
    rw [abs_of_pos (div_pos (Real.exp_pos _) hZ)]
    refine mul_le_mul ?_ (mul_le_mul (hFb _) (hFb _) (norm_nonneg _) hBF) (by positivity)
      (by positivity)
    rw [div_eq_mul_inv]
    calc Real.exp _ * Z⁻¹ ≤ 1 * Z⁻¹ := mul_le_mul_of_nonneg_right he (inv_nonneg.mpr hZ.le)
      _ = Z⁻¹ := one_mul _
  have hmp := coords_measurePreserving hl hh0 haar
  have h1 := integral_map (μ := Measure.pi fun _ : Site l × Axis => haar)
    hmp.measurable.aemeasurable hΨm.aestronglyMeasurable
  rw [hmp.map_eq] at h1
  have hpt : ∀ X Y V, Ψ (X, (Y, V)) = (κ : ℂ) * (F X * starRingEnd ℂ (F Y) *
      ((Real.exp (-(β * posEnergy X + β * posEnergy Y + (β * crossEnergy X Y V - β * K))) : ℝ) : ℂ)) := by
    intro X Y V
    simp only [hΨ, κ]
    rw [wilsonEnergy_recon hl hh0,
      show -β * (posEnergy X + posEnergy Y + crossEnergy X Y V) =
        -β * K + -(β * posEnergy X + β * posEnergy Y + (β * crossEnergy X Y V - β * K)) by ring,
      Real.exp_add]
    push_cast
    ring
  have key : ∫ U, (((Real.exp (-β * wilsonEnergy U) / Z : ℝ)) : ℂ) *
      (F (posPart U) * starRingEnd ℂ (F (mirPart U))) ∂(Measure.pi fun _ : Site l × Axis => haar) =
      (κ : ℂ) * ∫ X, ∫ Y, ∫ V, F X * starRingEnd ℂ (F Y) *
        ((Real.exp (-(β * posEnergy X + β * posEnergy Y + (β * crossEnergy X Y V - β * K))) : ℝ) : ℂ)
        ∂(Measure.pi fun _ : CrossLink (l := l) h => haar)
        ∂(Measure.pi fun _ : PosLink (l := l) h => haar)
        ∂(Measure.pi fun _ : PosLink (l := l) h => haar) := by
    calc _ = ∫ U, Ψ (posPart U, (mirPart U, crossPart U))
          ∂(Measure.pi fun _ : Site l × Axis => haar) := by
          refine integral_congr_ae (Eventually.of_forall fun U => ?_)
          simp only [hΨ, recon_coords hl hh0 U]
      _ = _ := h1.symm
      _ = ∫ X, ∫ Y, ∫ V, Ψ (X, (Y, V)) ∂(Measure.pi fun _ : CrossLink (l := l) h => haar)
            ∂(Measure.pi fun _ : PosLink (l := l) h => haar)
            ∂(Measure.pi fun _ : PosLink (l := l) h => haar) := by
          rw [integral_prod _ (bdd_int hΨm _ hΨb)]
          refine integral_congr_ae (Eventually.of_forall fun X => ?_)
          exact integral_prod _ (bdd_int (hΨm.comp (measurable_const.prodMk measurable_id)) _
            fun q => hΨb _)
      _ = _ := by
          simp_rw [hpt, integral_const_mul]
  rw [key, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left habs (div_pos (Real.exp_pos _) hZ).le

/-- **Reflection positivity of the Wilson lattice law** (Osterwalder–Seiler), for every compact
gauge group, every coupling `β ≥ 0`, and every bounded measurable observable `F` of the
positive-time half. The reflected observable is `F` of the mirrored links. -/
theorem wilson_reflection_positive (hl : (l : ℕ) = 2 * h) (hh : 2 ≤ h) {β : ℝ} (hβ : 0 ≤ β)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (F : (PosLink (l := l) h → g.image) → ℂ) (hFm : Measurable F) {BF : ℝ} (hBF : 0 ≤ BF)
    (hFb : ∀ X, ‖F X‖ ≤ BF) :
    0 ≤ (∫ U, F (posPart U) * starRingEnd ℂ (F (mirPart U)) ∂wilsonLaw g l β haar).re := by
  have hp := wilsonPartition_pos l β haar
  exact (mul_nonneg (div_pos (Real.exp_pos _) hp).le
    (mul_nonneg (by positivity) (boundaryPower_nonneg haar β F 0))).trans
      (wilson_reflection_floor hl hh hβ haar F hFm hBF hFb 0)

end Final

section Family

open MeasureTheory

variable {g : GaugeGroup}

theorem ravel_lattice_even (slope : ℝ) (N p : ℕ) :
    (((ravelWilsonFamily g slope).period p * (ravelWilsonFamily g slope).denominator N : ℕ+) : ℕ) =
      2 * ((p + 1) * (N + 2)) := by
  show (2 * p + 2) * (N + 2) = 2 * ((p + 1) * (N + 2)); ring

/-- **Reflection positivity for our Wilson family**, at every mesh, volume and nonnegative slope. -/
theorem ravel_reflection_positive {slope : ℝ} (hs : 0 ≤ slope) (N p : ℕ)
    (F : (PosLink (l := (ravelWilsonFamily g slope).period p * (ravelWilsonFamily g slope).denominator N)
      ((p + 1) * (N + 2)) → g.image) → ℂ) (hFm : Measurable F) {BF : ℝ} (hBF : 0 ≤ BF)
    (hFb : ∀ X, ‖F X‖ ≤ BF) :
    0 ≤ (∫ U, F (posPart U) * starRingEnd ℂ (F (mirPart U))
      ∂wilsonLaw g ((ravelWilsonFamily g slope).period p * (ravelWilsonFamily g slope).denominator N)
        ((ravelWilsonFamily g slope).beta N p) (ravelWilsonFamily g slope).haar).re := by
  have := (ravelWilsonFamily g slope).probability
  have := (ravelWilsonFamily g slope).invariantHaar
  have hβ : 0 ≤ (ravelWilsonFamily g slope).beta N p := by
    show 0 ≤ slope * Real.log ((N : ℝ) + 2)
    exact mul_nonneg hs (Real.log_nonneg (by linarith [N.cast_nonneg (α := ℝ)]))
  exact wilson_reflection_positive (ravel_lattice_even slope N p) (by nlinarith) hβ _ F hFm hBF hFb

end Family






end

end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.wilson_reflection_positive
#print axioms Foundations.Substitutions.WilsonTick.ravel_reflection_positive
