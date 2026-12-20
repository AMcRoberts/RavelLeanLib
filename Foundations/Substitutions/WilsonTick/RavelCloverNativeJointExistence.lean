import Foundations.Substitutions.WilsonTick.RavelCloverNativePhaseExpansion

/-! # The independent Wilson route to joint existence

`selection` and `alternatives` are unconditional within the native construction.
`joint_of_completion` states the open obligations as inputs. It does not postulate
joint existence or use a solution to it. The mass-gap question is separate.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open Bands.Wordwise
open UV.Recut.SpectralBalance
open CloverSplit (nested)
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ} {c : ℝ}

/-- Data on one and the same refinement. In particular the pair kernel and
energy law cannot be taken from two independently selected subsequences. -/
structure Row (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (hm : StrictMono m)
    (F : ℕ → ℝ → ℝ) where
  kernel : Points 2 → ℂ
  timeRead : ℝ → ℝ
  spectrum : Measure ℝ
  answers : Answers
  order : StrictMono o
  pair : TwoPoint g slope m o hm F kernel timeRead spectrum
  recover : Recovering g slope m o answers
  pairs : ∀ v : Fin 2 → Bands.Token, ∀ t : WilsonFamily.SeparatedTest 2,
    NoSlice v ∨ apartTime t ∨ Eighth t →
    Bands.ReadLimit g slope m o v (Bands.Wordwise.extend answers v) t
  mobile : ∀ d, ∀ w : Fin d → Bands.Token, ∀ t : WilsonFamily.SeparatedTest d,
    MobileAdmitted g slope o w t →
    Bands.ReadLimit g slope m o w (Bands.Wordwise.extend answers w) t
  words : (model g slope m hm).Converges o (fun v => Bands.Wordwise.extend answers v) ∨
    MobileFailure g slope m o

/-- The choice of mesh is made before receiving the volume order. -/
theorem selection (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
      WilsonRegularity (model g slope m hm) ∧ Mesh g slope m F ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        Nonempty (Row g slope m (p ∘ q) hm F) := by
  obtain ⟨m,hm,F,_,_,_,reg,mesh,_,vol⟩ :=
    mobile_construction hg hs (fun _ => History.vacant g slope) (0 : Recut.Tables)
  refine ⟨m,hm,F,reg,mesh,fun p hp => ?_⟩
  obtain ⟨q,hq,K,G,ρ,_,_,_,D,pair,_,_,recover,pairs,mobile,words,_⟩ := vol p hp
  exact ⟨q,hq,⟨K,G,ρ,D,hp.comp hq,pair,recover,pairs,mobile,words⟩⟩

namespace Row
variable (S : Row g slope m o hm F)

def Wilson : Prop :=
  (model g slope m hm).Converges o (fun v => Bands.Wordwise.extend S.answers v)

def Calibrated (c : ℝ) : Prop :=
  0 < c ∧ UVRead (fun t => c^2 * S.timeRead t) (target g)

def Realized (c : ℝ) : Prop :=
  ∃ T : Hierarchy (model g slope m hm), T.Reconstructed ∧ PhaseEstimates T ∧
    Identifies T S.answers S.spectrum c

def Decline : Prop :=
  ∀ C > (0:ℝ), ∀ i, ∃ n ≥ i, ∀ᶠ a in nested, ∀ j, eligible C n j →
    rowValue g slope (m a.2) (o a.1) (j+1) < rowValue g slope (m a.2) (o a.1) j

def Flat : Prop :=
  (∀ t : ℝ, 0 < t → S.timeRead t = 0) ∧
    ∀ x y, genericPair x → genericPair y → S.kernel x = S.kernel y

theorem flat_of_zero (zero : ∀ t : ℝ, 0 < t → S.timeRead t = 0) : S.Flat := by
  refine ⟨zero,?_⟩
  intro x y hx hy
  by_contra ne
  have h := (S.pair.variation x y hx hy ne).2 1 2 one_pos (by norm_num)
  rw [zero 1 one_pos,zero 2 (by norm_num)] at h
  exact lt_irrefl _ h

theorem scale (hg : g.IsSimple) (hs : 0 < slope)
    (law : ∃ A : ℝ, 0 < A ∧ UVRead S.timeRead A) :
    ∃ c : ℝ, S.Calibrated c := by
  obtain ⟨A,ap,h⟩ := law
  have q := UV.direct (UV.trace_shape hg hs S.pair.axial S.pair.spectral) h
  obtain ⟨c,cp,_,out⟩ := UV.calibrate hg hs S.pair.axial S.pair.spectral
    (mul_pos squareFraction_pos (div_pos ap (by norm_num))) q
  exact ⟨c,cp,out⟩

/-- A second route to the same calibration using the accumulated excess
on the actual tilted law. -/
theorem scale_of_excess (hg : g.IsSimple) (hs : 0 < slope)
    (nz : S.spectrum ≠ 0) {i : ℕ} (fit : UV.Recut.radius i ≤ traceRadius)
    (pay : Summable (fun j => excess S.spectrum (i+j))) : ∃ c : ℝ, S.Calibrated c := by
  obtain ⟨A,h,p,b⟩ := paid_positive hg hs S.pair.axial S.pair.spectral nz fit pay
  exact S.scale hg hs ⟨A,p.trans_le b,h⟩

theorem finish (hg : g.IsSimple) (words : S.Wilson)
    (cal : S.Calibrated c) (realized : S.Realized c) :
    ∃ T : Hierarchy (model g slope m hm), T.Properties o := by
  obtain ⟨T,recon,pure,matched⟩ := realized
  exact ⟨T,properties hg S.pair.spectral words recon (expansion T recon pure) matched cal.2⟩

/-- Every exceptional branch records the stronger conclusion that failed.
A mobile witness by itself does not refute convergence, and a declining
interval does not refute a positive trace coefficient. -/
def Unfinished : Prop :=
  (MobileFailure g slope m o ∧ ¬ S.Wilson) ∨
  (S.Wilson ∧ ¬ (∃ c, S.Calibrated c) ∧ (S.Flat ∨ Decline (g := g) (slope := slope)
    (m := m) (o := o))) ∨
  (S.Wilson ∧ (∃ c, S.Calibrated c) ∧ ¬ ∃ c, S.Calibrated c ∧ S.Realized c)

theorem alternatives (hg : g.IsSimple) (hs : 0 < slope) :
    (∃ T : Hierarchy (model g slope m hm), T.Properties o) ∨ S.Unfinished := by
  by_cases words : S.Wilson
  · by_cases ready : ∃ c, S.Calibrated c ∧ S.Realized c
    · obtain ⟨c,h,r⟩ := ready
      exact Or.inl (S.finish hg words h r)
    right
    by_cases cal : ∃ c, S.Calibrated c
    · exact Or.inr (Or.inr ⟨words,cal,ready⟩)
    refine Or.inr (Or.inl ⟨words,cal,?_⟩)
    rcases alternative hg hs S.pair.axial S.pair.spectral with ok|zero|decline
    · exact (cal (S.scale hg hs ok)).elim
    · exact Or.inl (S.flat_of_zero zero)
    exact Or.inr decline
  exact Or.inr (Or.inl ⟨S.words.resolve_left words,words⟩)

end Row

/-- The native selection with failures localized after the choice of order. -/
theorem ordered_alternatives (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
      WilsonRegularity (model g slope m hm) ∧ Mesh g slope m F ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ S : Row g slope m (p ∘ q) hm F,
        (∃ T : Hierarchy (model g slope m hm), T.Properties (p ∘ q)) ∨ S.Unfinished := by
  obtain ⟨m,hm,F,reg,mesh,choose⟩ := selection hg hs
  refine ⟨m,hm,F,reg,mesh,fun p hp => ?_⟩
  obtain ⟨q,hq,⟨row⟩⟩ := choose p hp
  exact ⟨q,hq,row,row.alternatives hg hs⟩

/-- Open construction tasks on a single row. Each implication is needed
only on its corresponding branch. -/
structure Completion (S : Row g slope m o hm F) : Prop where
  words : MobileFailure g slope m o → S.Wilson
  flat : S.Wilson → S.Flat → ∃ c, S.Calibrated c
  drift : S.Wilson → Row.Decline (g := g) (slope := slope) (m := m) (o := o) →
    ∃ c, S.Calibrated c
  build : S.Wilson → (∃ c, S.Calibrated c) → ∃ c, S.Calibrated c ∧ S.Realized c

theorem complete_row (hg : g.IsSimple) (hs : 0 < slope) (S : Row g slope m o hm F)
    (done : Completion S) : ∃ T : Hierarchy (model g slope m hm), T.Properties o := by
  rcases S.alternatives hg hs with ok|⟨loss,no⟩|⟨all,no,flat|fall⟩|⟨all,cal,no⟩
  · exact ok
  · exact (no (done.words loss)).elim
  · exact (no (done.flat all flat)).elim
  · exact (no (done.drift all fall)).elim
  exact (no (done.build all cal)).elim

/-- This asks for decay of signed test integrals only where the native
selection leaves a pinned witness. The order of the filters distinguishes
a fixed volume from a volume subsequence. -/
def TailControl (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (v : Letters (n+1)) (t : WilsonFamily.SeparatedTest (n+1)),
    Pinned g slope m o v t → Candidate (promote ∘ v) t →
    (∀ h : n+1 = 2, Contact (h ▸ v) (h ▸ t)) →
    ∀ ε : ℝ, 0 < ε →
      (∀ p, (family g slope).suitable p t → ∀ᶠ K in atTop, ∀ᶠ j in atTop,
        ‖quotientTail g slope v t 1 K (m j) p‖ ≤ ε) ∧
      (∀ᶠ K in atTop, ∀ u : Points (n+1) → ℂ, Continuous u → (∀ x, ‖u x‖ ≤ 1) →
        ∀ᶠ l in atTop, ∀ᶠ j in atTop, ‖quotientTail g slope v t u K (m j) (o l)‖ ≤ ε)

theorem tail_exclusion (control : TailControl g slope m o) :
    ¬ MobileFailure g slope m o := by
  rintro ⟨n,pos,v,t,pinned,⟨ε,ep,loss⟩,_,_,candidate,_,_,contact,_⟩
  obtain ⟨fixed,across⟩ := control n pos v t pinned candidate contact ε ep
  rcases loss with ⟨p,fit,many⟩|many
  · obtain ⟨_,high,low⟩ := (many.and_eventually (fixed p fit)).exists
    obtain ⟨_,large,small⟩ := (high.and_eventually low).exists
    exact large.not_ge small
  obtain ⟨_,⟨u,c,b,high,_⟩,low⟩ := (many.and_eventually across).exists
  obtain ⟨_,large,small⟩ := (high.and_eventually (low u c b)).exists
  obtain ⟨_,up,down⟩ := (large.and_eventually small).exists
  exact up.not_ge down

namespace Row
variable (S : Row g slope m o hm F)

/-- There are several ways into the coefficient argument. One can compare
the unnormalized rows, bound the total loss, or sum the signed moments. -/
def Prices : Prop :=
  (∃ i, UV.Recut.radius i ≤ traceRadius ∧
    Summable (fun j => excess S.spectrum (i+j))) ∨
  (∃ i, UV.Recut.radius i ≤ traceRadius ∧ ∃ B : ℝ,
    Tendsto (signedTotal S.spectrum i) atTop (𝓝 B)) ∨
  (∃ i, UV.Recut.radius i ≤ traceRadius ∧ ∃ C ≥ (0:ℝ),
    ∀ n ≥ i, reach g slope m o C n)

def VisiblePair : Prop :=
  ∃ x y, genericPair x ∧ genericPair y ∧ S.kernel x ≠ S.kernel y

theorem spectrum_nonzero (visible : S.VisiblePair) : S.spectrum ≠ 0 := by
  obtain ⟨x,y,hx,hy,ne⟩ := visible
  have h := (S.pair.variation x y hx hy ne).1
  intro zero
  rw [zero,Measure.coe_zero,Pi.zero_apply] at h
  exact lt_irrefl _ h

theorem calibration_of_prices (hg : g.IsSimple) (hs : 0 < slope)
    (visible : S.VisiblePair ∨ anchored g slope m o) (control : S.Prices) :
    ∃ c : ℝ, S.Calibrated c := by
  have nz : S.spectrum ≠ 0 := visible.elim S.spectrum_nonzero
    (anchor_iff hg hs S.pair.axial S.pair.spectral).mp
  rcases control with ⟨i,fit,sum⟩|⟨i,fit,B,law⟩|⟨i,fit,C,cp,advance⟩
  · exact S.scale_of_excess hg hs nz fit sum
  · obtain ⟨A,ap,h,_⟩ := positive_of_balance hg hs S.pair.axial S.pair.spectral fit law
    exact S.scale hg hs ⟨A,ap,h⟩
  obtain ⟨A,law,lo,hi⟩ := row_positive hg hs S.pair.axial S.pair.spectral
    ((anchor_iff hg hs S.pair.axial S.pair.spectral).mpr nz) cp fit advance
  exact S.scale hg hs ⟨A,lo.trans_le hi,law⟩

/-- Unproved estimates and realization data. The first two implications
are needed only in the exceptional cases of the native construction. -/
structure Estimates : Prop where
  tails : MobileFailure g slope m o → TailControl g slope m o
  visible : S.Wilson → S.VisiblePair ∨ anchored g slope m o
  prices : S.Wilson → Decline (g := g) (slope := slope) (m := m) (o := o) → S.Prices
  realization : S.Wilson → (∃ c, S.Calibrated c) → ∃ c, S.Calibrated c ∧ S.Realized c

theorem discharge (hg : g.IsSimple) (hs : 0 < slope) (h : S.Estimates) : Completion S where
  words bad := (tail_exclusion (h.tails bad) bad).elim
  flat all f := by
    obtain ⟨cut,_,_,_,eq,_⟩ := S.pair.spectral
    have nz : S.spectrum ≠ 0 := (h.visible all).elim S.spectrum_nonzero
      (anchor_iff hg hs S.pair.axial S.pair.spectral).mp
    have pos := read_pos cut nz zero_lt_one
    rw [← eq 1 zero_lt_one,f.1 1 zero_lt_one] at pos
    exact (lt_irrefl _ pos).elim
  drift all bad := S.calibration_of_prices hg hs (h.visible all) (h.prices all bad)
  build := h.realization

end Row

/-- It suffices to complete one selected mesh per group, with a possibly
different further subsequence for each prescribed volume sequence. -/
theorem joint_of_estimates
    (input : ∀ g : GaugeGroup, g.IsSimple → ∃ slope : ℝ, 0 < slope ∧
      ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
      WilsonRegularity (model g slope m hm) ∧ Mesh g slope m F ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ S : Row g slope m (p ∘ q) hm F, S.Estimates) :
    JointExistence := by
  intro g hg
  obtain ⟨slope,hs,m,hm,F,reg,_,orders⟩ := input g hg
  refine ⟨model g slope m hm,reg,fun p hp => ?_⟩
  obtain ⟨q,hq,S,est⟩ := orders p hp
  exact ⟨q,hq,complete_row hg hs S (S.discharge hg hs est)⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.selection
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.ordered_alternatives
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.joint_of_estimates

