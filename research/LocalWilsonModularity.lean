import research.LocalWilsonCoherence
import research.LocalWilsonExtension
import research.LocalWilsonSignal

/-! The arithmetic test that separated the one-component population,
now evaluated at the actual two endpoints on a single local history.
Spectrum retains the complete finite survival statement at this level. -/
namespace Foundations.Logic.Survival.ExactWilson.Local
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime
open MultiPrime.Support SpinHistory
open Foundations.Substitutions.Evolution LorentzChart HistorySupport
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly Waiting Horizon
open PisotSpec.AdelicSadic AlgebraicGeometry CategoryTheory
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad)
    {F : Family 4} (O : Observer F) (s : F.ι) (k : ℕ) (y : Event 3)
open BoundaryClock CausalSectors Filter Topology
universe v
variable (ν : History.Law) (i : ℕ) (births : Finset ℕ)
    (n : ℕ) (x : Slots ν i births) (j l : ℕ)

def Reception (seed : Chart A) (bad : Finset (Surface.Place ℚ)) : Prop :=
  let S := schedule (frames seed) bad
  let m := j+1+l
  let t := shiftSeq S ν i births n
  let N := (n+m)
  let B := sectionsAt S O s k y ν i births n m
  ActivePair S O s k y ν i births n x j l ∧ Signal S O s k y ν i births n x j l ∧
    Nonempty (Carrier.Level t N B S 0) ∧ Spectrum.{v} seed bad t N B

theorem received (seed : Chart A) (bad : Finset (Surface.Place ℚ))
    (test : detects bad (schedule (frames seed) bad j))
    (base : arrived O s k (index ν i births x) y)
    (seen : heard O s k (index ν i births x + j) y) :
    Reception.{v} O s k y ν i births n x j l seed bad := by
  let S := schedule (frames seed) bad
  have both := occupy S O s k y ν i births n x j l test base seen
  have pair := companion_action S O s k y ν i births n x j l both
  obtain ⟨initial,all⟩ := local_survival.{v} O s k y ν i births n (j+1+l) seed bad
  exact ⟨pair,mixed_signal S O s k y ν i births n x j l test pair,
    initial.mpr ⟨x,base⟩,all⟩

def Window (seed : Chart A) (bad : Finset (Surface.Place ℚ)) : Prop :=
  let r := index ν i births x + j
  ∃ U : Finset (Addr 4), ∃ cut : ConvexCut U,
    let P := recut O U cut
    word P = word O ∧
    ∃ h : available P r, ∀ᶠ K in atTop,
      let a := receive P r h
      let start := event P s K a.enter
      let finish := event P s K a
      spatial finish = spatial start ∧ time start < time finish ∧
      arrived P s K r start ∧ ¬ heard P s K r start ∧ heard P s K r finish ∧
      (∀ depth tail : ℕ,
        Reception.{v} P s K finish ν i births depth x j tail seed bad)

theorem observed_window (seed : Chart A) (bad : Finset (Surface.Place ℚ))
    (test : detects bad (schedule (frames seed) bad j)) :
    Window.{v} O s ν i births x j seed bad := by
  let r := index ν i births x + j
  obtain ⟨U,cut,same,cover,delay⟩ := delayed_window O r
  let P := recut O U cut
  have last : available P r := cover _ le_rfl
  have first : available P (index ν i births x) := cover _ (Nat.le_add_right _ _)
  refine ⟨U,cut,same,last,?_⟩
  refine (causal_prefix P s).mono ?_
  intro K past a start finish
  obtain ⟨space,lt,arrival,no,seen⟩ := endpoints_distinct P s r last delay K
  have anchor : arrived P s K (index ν i births x) finish :=
    arrived_of_heard P s K _ (past _ _ first last (Nat.le_add_right _ _))
  exact ⟨space,lt,arrival,no,seen,fun depth tail =>
    received P s K finish ν i births depth x j tail seed bad test anchor seen⟩

/-- A single separating test and residue work at all Wilson depths.
Every local window has the same word, including the given Adelic point,
and all three spherical slots are tested on its full active span. -/
theorem local_wilson_comparison (seed : Chart A) {p : ℕ} [Fact p.Prime]
    (torsion : Surface.FirstLevel A p) (bad : Finset (Surface.Place ℚ)) :
    ¬ Surface.allComparisons A torsion.basis ∨
    (∃ v, ¬ Surface.commonSpin ℚ A torsion bad v) ∨
    let S := schedule (frames seed) bad
    ∃ j h : ℕ, detects bad (S j) ∧ PadicInt.toZModPow h (S j).value ≠ 0 ∧
      ∀ (law : History.Law) (a : ℕ) (bs : Finset ℕ) (u : Slots law a bs),
        Window.{v} O s law a bs u j seed bad := by
  rcases finite_place torsion bad seed with no|no|⟨test,digit,hit,nz⟩
  · exact Or.inl no
  · exact Or.inr (Or.inl no)
  exact Or.inr (Or.inr ⟨test,digit,hit,nz,fun law a bs u =>
    observed_window O s law a bs u test seed bad hit⟩)

#print axioms received
#print axioms observed_window
#print axioms local_wilson_comparison

/-- The observation horizon for a finite population is the furthest
response index plus the last scheduled offset. An empty prefix still
observes the incoming port. -/
def horizon (m : ℕ) := Finset.univ.sup (index ν i births) + (m-1)

theorem all_visible (t : ℕ → GroupAt) (b m : ℕ) (reach : ∀ j ≤ m-1, heard O s k (b+j) y) :
    ∀ w : Record D t n m, visible D t n O s k y b m w := by
  induction m with
  | zero =>
    intro w
    exact arrived_of_heard O s k b (reach 0 le_rfl)
  | succ m ih =>
    intro w
    have prior := ih (fun j hj => reach j (hj.trans (Nat.sub_le m 1)))
    change Option (Fibre D t n m) × Record D t n m at w
    obtain ⟨_|a,w⟩ := w
    · exact prior w
    exact ⟨prior w,reach m le_rfl⟩

def AtHorizon (m : ℕ) (seed : Chart A) (bad : Finset (Surface.Place ℚ)) : Prop :=
  let S := schedule (frames seed) bad
  let t := towerSeq S ν i births
  let B := sectionsAt S O s k y ν i births n m
  let N := (n+m)
  let T := shiftSeq S ν i births n
  (∀ u : Slots ν i births, ∀ w : Record S t n m,
    visible S t n O s k y (index ν i births u) m w) ∧
  (∀ u : Slots ν i births, ∀ a l : ℕ, a+1+l = m → detects bad (S a) →
    ActivePair S O s k y ν i births n u a l ∧ Signal S O s k y ν i births n u a l) ∧
  (Nonempty (Carrier.Level T N B S 0) ↔ births.Nonempty) ∧
  (let restrict := back S O s k y t n (index ν i births)
   CompleteSurvival.{0,v} restrict ∧ ∀ q, stableImage restrict q = Set.univ) ∧
  (∀ z : Event 3, z-y ∈ forwardCone → ∀ a : Thread (Carrier.down T N B S),
    ∃ b : Thread (Carrier.down T N (sectionsAt S O s k z ν i births n m) S),
      ∀ q (p : Fin q), ((b.val q).val p).val = ((a.val q).val p).val) ∧
  Spectrum.{v} seed bad T N B

theorem all_readings (m : ℕ) (seed : Chart A) (bad : Finset (Surface.Place ℚ))
    (reach : ∀ b ≤ horizon ν i births m, heard O s k b y) :
    AtHorizon.{v} O s k y ν i births n m seed bad := by
  unfold AtHorizon
  intro S t B N T
  have access (u : Slots ν i births) (a : ℕ) (ha : a ≤ m-1) :
      heard O s k (index ν i births u+a) y :=
    reach _ (Nat.add_le_add (Finset.le_sup (f := index ν i births) (Finset.mem_univ u)) ha)
  have start (u : Slots ν i births) : arrived O s k (index ν i births u) y :=
    arrived_of_heard O s k _ (access u 0 (Nat.zero_le _))
  obtain ⟨init,spec⟩ := local_survival.{v} O s k y ν i births n m seed bad
  obtain ⟨full,_,stable,_⟩ := histories.{v} S O s k y t n (index ν i births)
  refine ⟨fun u => all_visible S O s k y n t (index ν i births u) m (access u),?_,?_,
    ⟨full,stable⟩,fun z future a =>
      keep_thread S O s k y t n (routeAt S ν i births n) (index ν i births) m future a,spec⟩
  · intro u a l eq test
    have le : a ≤ m-1 := Nat.le_sub_one_of_lt (eq ▸ (Nat.lt_succ_of_le (Nat.le_refl a)).trans_le (Nat.le_add_right _ l))
    have occ := occupy S O s k y ν i births n u a l test (start u) (access u a le)
    have pair := companion_action S O s k y ν i births n u a l occ
    exact ⟨pair,mixed_signal S O s k y ν i births n u a l test pair⟩
  refine init.trans ⟨fun ⟨u,_⟩ => ⟨u.1.val,u.1.property⟩,?_⟩
  rintro ⟨b,hb⟩
  let u : Slots ν i births := ⟨⟨b,hb⟩,Horizon.slot ν i b 0⟩
  exact ⟨u,start u⟩

/-- One window for every birth, every offset and every scheduled
interaction in the finite prefix. Its decoded word is unchanged. -/
theorem shared_window (m : ℕ) (seed : Chart A) (bad : Finset (Surface.Place ℚ)) :
    let r := horizon ν i births m
    ∃ U : Finset (Addr 4), ∃ cut : ConvexCut U, let P := recut O U cut
      word P = word O ∧ ∃ h : available P r, ∀ᶠ K in atTop,
        let a := receive P r h
        let start := event P s K a.enter
        let finish := event P s K a
        spatial finish = spatial start ∧ time start < time finish ∧
        ¬ heard P s K r start ∧ heard P s K r finish ∧
        ∀ N : ℕ, AtHorizon.{v} P s K finish ν i births N m seed bad := by
  intro r
  obtain ⟨U,cut,same,cover,delay⟩ := delayed_window O r
  let P := recut O U cut
  let last := cover r le_rfl
  refine ⟨U,cut,same,last,?_⟩
  refine (causal_prefix P s).mono ?_
  intro K past a start finish
  obtain ⟨space,lt,_,no,seen⟩ := endpoints_distinct P s r last delay K
  have reach (b : ℕ) (le : b ≤ r) : heard P s K b finish :=
    past b r (cover b le) last le
  exact ⟨space,lt,no,seen,fun N => all_readings P s K finish ν i births N m seed bad reach⟩

#print axioms all_visible
#print axioms all_readings
#print axioms shared_window

/-- One observation schedule for every finite test prefix. The
spatial site and the local consumption date of each earlier port are
unchanged by growth. -/
theorem observer_history (seed : Chart A) (bad : Finset (Surface.Place ℚ))
    (start : O.seed ∈ O.domain) :
    (∀ h, word (through O h) = word O) ∧
    (∀ h q : ℕ, ∀ le : h ≤ q, ∀ b : ℕ, ∀ hb : b ≤ h, ∀ K,
      event (through O h) s K (receive (through O h) b (through_available O start h b hb)) =
      event (through O q) s K (receive (through O q) b
        (through_available O start q b (hb.trans le)))) ∧
    ∀ᶠ K in atTop, ∀ m : ℕ, let r := horizon ν i births m
      let P := through O r
      let last := receive P r (through_available O start r r le_rfl)
      ∀ N : ℕ,
        AtHorizon.{v} P s K (event P s K last) ν i births N m seed bad := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro h q le b hb K
    have eq := fixed_date O le (x := site O (b+1)) (through_available O start h b hb).2
    let put (d : ℝ) : Event 3 := WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin 4 => ℝ)
      (spatial (frame F s (real (chart (F.subst s) K 0 (site O (b+1)))))).ofLp
      (F.beta^K * d))
    exact congrArg put eq.symm
  refine (uniform_prefix s).mono ?_
  intro K past m r P last N
  exact all_readings P s K (event P s K last) ν i births N m seed bad
    (fun b le => past P b r (through_available O start r b le)
      (through_available O start r r le_rfl) le)

#print axioms observer_history
end
end Foundations.Logic.Survival.ExactWilson.Local
