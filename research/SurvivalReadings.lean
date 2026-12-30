import research.CausalCylinderSlotQuadrature
import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVRaw
import Foundations.Substitutions.WilsonTick.RavelCloverNativePopulation
import research.FiniteSurvivalSlots
import research.CausalCylinderEvolution
import research.CausalCylinderFullPopulation
import research.CausalCylinderSourceFrames
import research.CausalCylinderHorizon

namespace Foundations.Logic.Survival.WilsonSlots
open PisotSpec PisotSpec.Subst PisotSpec.IntrinsicTiling TileChains
open Foundations.Substitutions.Evolution FaceOracle
open Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Waiting.ReturnPair Waiting.ReturnPair.HistorySlots
open UV.Recut _root_.YangMills Bands Bands.Wordwise WordBudget
open _root_.NativePisotInterface.Singular.Past.Wilson Repoint Waiting
open scoped Classical InnerProductSpace NNReal
noncomputable section

section Signed
variable (g : GaugeGroup) (s : ℝ) {d : ℕ} (v : Letters d)
    (t : WilsonFamily.SeparatedTest d) (N p : ℕ)

/-- The complex value at a site before grouping or taking any norm. -/
def signedTail (a : ℕ) (x : Sites g s N p d) : ℂ :=
  if (a : ℝ) < ‖Wordwise.entry g s v N p x‖ then
    contribution g s v t N p x else 0

theorem splitEntry (a : ℕ) (x : Sites g s N p d) :
    signedTail g s v t N p a x =
      contribution g s v t N p x -
        Recut.testWeights g s t N p x * clip g s v a N p x := by
  unfold signedTail clip contribution
  by_cases h : (a : ℝ) < ‖Wordwise.entry g s v N p x‖
  · rw [if_pos h,if_neg h.not_ge,mul_zero,sub_zero]
  · rw [if_neg h,if_pos (le_of_not_gt h),sub_self]

variable {J : Type} [Fintype J] (e : J ≃ Sites g s N p d)

/-- A single placement bijection transports the complex high part and every
grouped bill. Cutoffs, mesh, volume and grouping are independent inputs. -/
theorem signedReadings (a b : ℕ) (u : Points d → ℂ)
    (f : Sites g s N p d → Sites g s N p d) :
    highPart g s v t u a N p =
      ∑ j, u (locate (family g s) N p (e j)) * signedTail g s v t N p a (e j) ∧
    WordBudget.bill (WordBudget.band g s v t a b N p) f =
      ∑ y, ‖(∑ j with f (e j) = y, signedTail g s v t N p b (e j)) -
        (∑ j with f (e j) = y, signedTail g s v t N p a (e j))‖ := by
  constructor
  · symm
    apply Fintype.sum_equiv e
    intro j
    rw [signedTail,mul_ite,mul_zero]
  · unfold WordBudget.bill
    apply Finset.sum_congr rfl
    intro y _
    apply congrArg norm
    rw [← Finset.sum_sub_distrib,Finset.sum_filter,Finset.sum_filter]
    symm
    apply Fintype.sum_equiv e
    intro j
    rw [splitEntry,splitEntry,sub_sub_sub_cancel_left,WordBudget.band,mul_sub]
end Signed

open Filter

/-- A test reads one mesh. Its word length, signs and both cutoffs are local
to the test. The grouping predicate ranges over every admissible placement. -/
structure Reading where
  arity : ℕ
  word : Letters arity
  test : WilsonFamily.SeparatedTest arity
  multiplier : Points arity → ℂ
  lower : ℕ
  upper : ℕ
  sample : ℕ → ℕ
  second : ℕ → ℕ
  normalization : ℝ
  compare : ℂ → (ℝ → ℝ → Prop) → ℝ → ℂ → Prop

def Reading.eval (R : Reading) (g : GaugeGroup) (s : ℝ) (m o : ℕ → ℕ)
    (ν : History.Law) (z : ℕ × ℕ) : Prop :=
  let N := m z.2
  let p := o z.1
  let h := R.sample z.2
  R.compare (highPart g s R.word R.test R.multiplier R.lower N p)
    (Grouped g s R.word R.test R.lower R.upper N p)
    (relativeReserve ν h) (atProbe g s R.normalization m o z h (R.second z.2))

/-- The first move names a placement map. The reply checks either the bill
or one site. All site charges are summed in their original groups. -/
def acceptsGrouping {g : GaugeGroup} {s : ℝ} {N p d : ℕ}
    (v : Letters d) (t : WilsonFamily.SeparatedTest d) (a b : ℕ) (δ ε : ℝ)
    (f : Sites g s N p d → Sites g s N p d) (check : Option (Sites g s N p d)) : Prop :=
  let charge := WordBudget.band g s v t a b N p
  let pos := locate (family g s) N p (d := d)
  match check with
  | none => WordBudget.bill charge f ≤ ε
  | some x => charge x ≠ 0 → pos (f x) ∈ tsupport t ∧ dist (pos x) (pos (f x)) < δ

theorem groupingDecision (g : GaugeGroup) (s : ℝ) {d : ℕ}
    (v : Letters d) (t : WilsonFamily.SeparatedTest d) (a b N p : ℕ) (δ ε : ℝ) :
    let X := Sites g s N p d
    let ok := acceptsGrouping (g := g) (s := s) (N := N) (p := p) v t a b δ ε
    (Grouped g s v t a b N p δ ε ∧ ∃ f : X → X, ∀ c, ok f c) ∨
    (¬ Grouped g s v t a b N p δ ε ∧
      ∃ reply : (X → X) → Option X, ∀ f, ¬ ok f (reply f)) := by
  intro X ok
  let : Nonempty (X → X) := ⟨id⟩
  obtain ⟨maps,onto⟩ := exists_surjective_nat (X → X)
  obtain ⟨checks,cover⟩ := exists_surjective_nat (Option X)
  let payoff : Set Baire := {w | ok (maps (w 0)) (checks (w 1))}
  have game : Determined payoff := by
    apply finite_determined 2
    intro σ τ σ' τ' h
    change ok (maps (play σ τ 0)) (checks (play σ τ 1)) ↔
      ok (maps (play σ' τ' 0)) (checks (play σ' τ' 1))
    rw [show play σ τ 0 = play σ' τ' 0 from h 0,
      show play σ τ 1 = play σ' τ' 1 from h 1]
  rcases game with ⟨σ,win⟩ | ⟨τ,win⟩
  · have all (c : Option X) : ok (maps (σ [])) c := by
      obtain ⟨n,rfl⟩ := cover c
      exact win (fun _ => n)
    exact .inl ⟨⟨_,fun x => all (some x),all none⟩,_,all⟩
  · choose code decode using onto
    let reply (f : X → X) := checks (τ [code f])
    have fails (f : X → X) : ¬ ok f (reply f) := by
      have lose : ¬ ok (maps (code f)) (checks (τ [code f])) := win (fun _ => code f)
      rw [decode] at lose
      exact lose
    refine .inr ⟨?_,reply,fails⟩
    rintro ⟨f,locality,budget⟩
    apply fails f
    cases reply f with
    | none => exact budget
    | some x => exact locality x

section Mesh
variable (read : ℕ → ℕ × ℕ → Prop)

def answers (k : ℕ) (z : ℕ × ℕ) : Fin k → Bool :=
  fun j => decide (read j.val z)

/-- A level retains only simultaneous answers occurring arbitrarily late
in the original volume-then-mesh order. -/
abbrev Recurring (k : ℕ) :=
  {w : Fin k → Bool // ∃ᶠ z in CloverSplit.nested, answers read k z = w}

def restrictAnswers (k : ℕ) (w : Recurring read (k+1)) : Recurring read k :=
  ⟨fun j => w.val j.castSucc, w.property.mono fun _ eq =>
    funext fun j => congrFun eq j.castSucc⟩

theorem lateAnswers (k : ℕ) :
    ∀ᶠ z in CloverSplit.nested, ∃ w : Recurring read k, w.val = answers read k z := by
  have all : ∀ᶠ z in CloverSplit.nested, ∀ w : Fin k → Bool,
      answers read k z = w → ∃ᶠ y in CloverSplit.nested, answers read k y = w := by
    apply eventually_all.mpr
    intro w
    by_cases h : ∃ᶠ y in CloverSplit.nested, answers read k y = w
    · exact Eventually.of_forall fun _ _ => h
    · exact (not_frequently.mp h).mono fun _ no eq => False.elim (no eq)
  exact all.mono fun z h => ⟨⟨_,h _ rfl⟩,rfl⟩

theorem extendAnswer (k : ℕ) : Function.Surjective (restrictAnswers read k) := by
  intro w
  have occur := frequently_exists.mp (show ∃ᶠ z in CloverSplit.nested,
      ∃ v : Fin (k+1) → Bool, answers read (k+1) z = v ∧ answers read k z = w.val from
    w.property.mono fun z h => ⟨_,rfl,h⟩)
  obtain ⟨v,hv⟩ := occur
  obtain ⟨z,full,old⟩ := hv.exists
  refine ⟨⟨v,hv.mono fun _ h => h.1⟩,Subtype.ext ?_⟩
  funext j
  exact (congrFun full j.castSucc).symm.trans (congrFun old j)

/-- Every sufficiently late finite record is represented on a surviving
thread. The thread can depend on the record. -/
theorem mesh_survival :
    Nonempty (Thread (restrictAnswers read)) ∧
    ∀ k, ∀ᶠ z in CloverSplit.nested, ∃ b : Thread (restrictAnswers read),
      (b.val k).val = answers read k z := by
  let : ∀ k, Nonempty (Recurring read k) := fun k => by
    obtain ⟨_,w,_⟩ := (lateAnswers read k).exists
    exact ⟨w⟩
  obtain ⟨⟨b,hb⟩,survives,_,_,_⟩ :=
    finite_compatibilist_survival.{0,0} (restrictAnswers read)
  refine ⟨⟨⟨b,hb⟩⟩,fun k => ?_⟩
  filter_upwards [lateAnswers read k] with z hz
  obtain ⟨w,eq⟩ := hz
  have stable : w ∈ stableImage (restrictAnswers read) k := by
    intro j
    induction j with
    | zero =>
      obtain ⟨u,hu⟩ := extendAnswer read k w
      refine ⟨w,?_⟩
      have step := project_comp (restrictAnswers read) (le_refl k) (Nat.le_succ k) u
      rw [project_next,hu] at step
      exact step.symm
    | succ j ih =>
      obtain ⟨v,hv⟩ := ih
      obtain ⟨u,hu⟩ := extendAnswer read _ v
      refine ⟨u,?_⟩
      rw [project_comp _ (Nat.le_add_right k j) (Nat.le_succ _),project_next,hu,hv]
  obtain ⟨t,ht⟩ := (survives k w).mpr stable
  exact ⟨t,(congrArg Subtype.val ht).trans eq⟩

/-- Retain the entire filter of meshes realizing longer and longer prefixes. -/
def branch (b : Thread (restrictAnswers read)) :=
  ⨅ k, CloverSplit.nested ⊓
    Filter.principal {z | answers read k z = (b.val k).val}

theorem commonMesh (b : Thread (restrictAnswers read)) :
    (branch read b).NeBot ∧ branch read b ≤ CloverSplit.nested ∧
      ∀ k, ∀ᶠ z in branch read b, answers read k z = (b.val k).val := by
  let F (k : ℕ) := CloverSplit.nested ⊓
    Filter.principal {z | answers read k z = (b.val k).val}
  have live (k : ℕ) : NeBot (F k) := frequently_iff_neBot.mp (b.val k).property
  have down : Antitone F := by
    apply antitone_nat_of_succ_le
    intro k
    apply inf_le_inf_left
    apply principal_mono.mpr
    intro z hz
    change answers read (k+1) z = (b.val (k+1)).val at hz
    change answers read k z = (b.val k).val
    rw [← b.property k]
    exact funext fun j => congrFun hz j.castSucc
  exact ⟨iInf_neBot_of_directed' down.directed_ge live,(iInf_le F 0).trans inf_le_left,
    fun k => le_principal_iff.mp ((iInf_le F k).trans inf_le_right)⟩
/-- Each ultrafilter refining the two original orders selects exactly one
thread of joint answers, including the signs of the grouped readings. -/
theorem mesh_partition (V : Ultrafilter (ℕ × ℕ)) (fine : (V : Filter (ℕ × ℕ)) ≤ CloverSplit.nested) :
    ∃! b : Thread (restrictAnswers read), (V : Filter (ℕ × ℕ)) ≤ branch read b := by
  let Cells := fun k => {w : Recurring read k //
    ∀ᶠ z in V, answers read k z = w.val}
  let : ∀ k, Finite (Cells k) := fun k => inferInstanceAs
    (Finite {w : Recurring read k // ∀ᶠ z in V, answers read k z = w.val})
  let : ∀ k, Nonempty (Cells k) := fun k => by
    obtain ⟨w,h⟩ := Ultrafilter.eventually_exists_iff.mp
      (show ∀ᶠ z in V, ∃ w : Recurring read k, w.val = answers read k z from
        (lateAnswers read k).filter_mono fine)
    exact ⟨⟨w,h.mono fun _ h' => h'.symm⟩⟩
  let drop : ∀ k, Cells (k+1) → Cells k := fun k w =>
    ⟨restrictAnswers read k w.val, w.property.mono fun _ h =>
      funext fun j => congrFun h j.castSucc⟩
  obtain ⟨a,ha⟩ := (finite_compatibilist_survival.{0,0} drop).1
  let b : Thread (restrictAnswers read) :=
    ⟨fun k => (a k).val,fun k => congrArg Subtype.val (ha k)⟩
  refine ⟨b,le_iInf (fun k => le_inf fine (le_principal_iff.mpr (a k).property)),?_⟩
  intro c hc
  apply Subtype.ext
  funext k
  apply Subtype.ext
  obtain ⟨_,h₁,h₂⟩ := ((((commonMesh read c).2.2 k).filter_mono hc).and (a k).property).exists
  exact h₁.symm.trans h₂

theorem full_order :
    (⨆ b : Thread (restrictAnswers read), branch read b) = CloverSplit.nested := by
  refine le_antisymm (iSup_le fun b => (commonMesh read b).2.1) ?_
  apply le_iff_ultrafilter.mpr
  intro V fine
  obtain ⟨b,h,_⟩ := mesh_partition read V fine
  exact h.trans (le_iSup (branch read) b)

end Mesh

open CrossTime MeasureTheory Topology

/-- Select a genuine increasing sequence from an entire surviving record.
At each stage all decisions so far hold at the very same index. -/
theorem selectedSigns {I : Type} [Countable I] [Nonempty I] (test : I → ℕ → Prop) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ result : I → Bool,
      ∀ i, ∀ᶠ j in atTop, decide (test i (r j)) = result i := by
  obtain ⟨enum,onto⟩ := exists_surjective_nat I
  let read := fun j (z : ℕ × ℕ) => test (enum j) z.2
  obtain ⟨⟨b⟩,_⟩ := mesh_survival read
  obtain ⟨live,fine,agree⟩ := commonMesh read b
  have far := CloverSplit.nested_mesh.mono_left fine
  have witness (k : ℕ) : ∃ z : ℕ × ℕ, k ≤ z.2 ∧
      ∀ i : Fin (k+1), answers read (i.val+1) z = (b.val (i.val+1)).val := by
    have joint := eventually_all.mpr (fun i : Fin (k+1) => agree (i.val+1))
    exact ((far.eventually_ge_atTop k).and joint).exists
  choose z large simultaneous using witness
  obtain ⟨φ,hφ,mono⟩ := strictMono_subseq_of_id_le (u := fun k => (z k).2) large
  choose index lookup using onto
  refine ⟨_,mono,fun i => (b.val (index i+1)).val (Fin.last (index i)),?_⟩
  intro i
  filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop (index i)] with j hj
  have eq := congrFun (simultaneous (φ j) ⟨index i,Nat.lt_succ_of_le hj⟩) (Fin.last (index i))
  simpa only [answers,read,Fin.val_last,lookup,Function.comp_apply] using eq

/-- All signed tests in a catalogue use one mesh. Each test reads the full
complex high part and the grouping predicate on that mesh. -/
structure SignedTest where
  arity : ℕ
  word : Letters arity
  test : WilsonFamily.SeparatedTest arity
  multiplier : Points arity → ℂ
  accept : ℂ → (ℝ → ℝ → Prop) → Prop

def SignedTest.atMesh (T : SignedTest) (g : GaugeGroup) (s : ℝ) (a b N p : ℕ) : Prop :=
  T.accept (highPart g s T.word T.test T.multiplier a N p)
    (Grouped g s T.word T.test a b N p)

abbrev Query := (ℕ × Option ℕ) ⊕ (ℕ × ℚ)

def queries : ℕ → Query := Classical.choose (exists_surjective_nat Query)

/-- Interleave all signed observations with the exact rational cuts of the
same row at the integer dilations used by the energy uniqueness theorem. -/
def observe (tests : ℕ → Reading) (g : GaugeGroup) (s : ℝ) (m o : ℕ → ℕ)
    (ν : History.Law) (G : ℝ → ℝ) (j : ℕ) (z : ℕ × ℕ) :=
  match queries j with
  | .inl (i,vol) => (tests i).eval g s m (fun l => vol.getD (o l)) ν z
  | .inr (n,q) => (q : ℝ) < UV.blowup G ((n:ℝ)+1) (radius z.2)

/-- The same branch decides the moving volume and every fixed box. -/
theorem signedDecision (tests : ℕ → Reading) (g : GaugeGroup) (s : ℝ) (m o : ℕ → ℕ)
    (ν : History.Law) (G : ℝ → ℝ)
    (b : Thread (restrictAnswers (observe tests g s m o ν G))) (i : ℕ) (vol : Option ℕ) :
    let L := branch (observe tests g s m o ν G) b
    ∃ answer : Bool, ∀ᶠ z in L,
      decide ((tests i).eval g s m (fun l => vol.getD (o l)) ν z) = answer := by
  intro L
  have onto : Function.Surjective queries := Classical.choose_spec (exists_surjective_nat Query)
  obtain ⟨j,hj⟩ := onto (.inl (i,vol))
  refine ⟨(b.val (j+1)).val (Fin.last j),?_⟩
  filter_upwards [(commonMesh _ b).2.2 (j+1)] with z hz
  simpa only [answers,Fin.val_last,observe,hj] using congrFun hz (Fin.last j)

/-- One finite cut suffices for the actual signed answer, and on the stable
image its value is uniquely determined on every surviving history. -/
theorem signedFactor (tests : ℕ → Reading) (g : GaugeGroup) (s : ℝ) (m o : ℕ → ℕ)
    (ν : History.Law) (G : ℝ → ℝ) (i : ℕ) (vol : Option ℕ) :
    let read := observe tests g s m o ν G
    ∃ k, ∃! f : stableImage (restrictAnswers read) k → Bool,
      ∀ b : Thread (restrictAnswers read), ∀ᶠ z in branch read b,
        decide ((tests i).eval g s m (fun l => vol.getD (o l)) ν z) = f (atCut k b) := by
  intro read
  have onto : Function.Surjective queries := Classical.choose_spec (exists_surjective_nat Query)
  obtain ⟨j,hj⟩ := onto (.inl (i,vol))
  let obs (b : Thread (restrictAnswers read)) := (b.val (j+1)).val (Fin.last j)
  have localObs (b c : Thread (restrictAnswers read))
      (eq : ∀ k ≤ j+1, b.val k = c.val k) : obs b = obs c :=
    congrArg (fun x : Recurring read (j+1) => x.val (Fin.last j)) (eq _ le_rfl)
  let : ∀ k, Nonempty (Recurring read k) := fun k => by
    obtain ⟨_,w,_⟩ := (lateAnswers read k).exists
    exact ⟨w⟩
  obtain ⟨f,hf,unique⟩ := (observation_factors (j+1) obs).mp localObs
  have hit (b : Thread (restrictAnswers read)) : ∀ᶠ z in branch read b,
      decide ((tests i).eval g s m (fun l => vol.getD (o l)) ν z) = obs b := by
    filter_upwards [(commonMesh read b).2.2 (j+1)] with z hz
    simpa only [obs,answers,Fin.val_last,read,observe,hj] using congrFun hz (Fin.last j)
  refine ⟨j+1,f,fun b => ?_,fun h hh => unique h (fun b => ?_)⟩
  · rw [hf]
    exact hit b
  · let : NeBot (branch read b) := (commonMesh read b).1
    obtain ⟨_,firstEq,secondEq⟩ := ((hh b).and (hit b)).exists
    exact firstEq.symm.trans secondEq

theorem branchRead (tests : ℕ → Reading) (g : GaugeGroup) (s : ℝ) (m o : ℕ → ℕ)
    (ν : History.Law) (G : ℝ → ℝ)
    (b : Thread (restrictAnswers (observe tests g s m o ν G))) (n : ℕ) :
    let L := branch (observe tests g s m o ν G) b
    ∀ q : ℚ, (∀ᶠ z in L, (q : ℝ) < UV.blowup G ((n:ℝ)+1) (radius z.2)) ∨
      ∀ᶠ z in L, UV.blowup G ((n:ℝ)+1) (radius z.2) ≤ (q : ℝ) := by
  intro L q
  have onto : Function.Surjective queries := Classical.choose_spec (exists_surjective_nat Query)
  obtain ⟨j,hj⟩ := onto (.inr (n,q))
  have hit := (commonMesh _ b).2.2 (j+1)
  have cut : ∀ᶠ z in L, decide ((q : ℝ) < UV.blowup G ((n:ℝ)+1) (radius z.2)) =
      (b.val (j+1)).val (Fin.last j) := by
    filter_upwards [hit] with z hz
    have atj := congrFun hz (Fin.last j)
    simpa only [answers,Fin.val_last,observe,hj] using atj
  cases e : (b.val (j+1)).val (Fin.last j) with
  | false => exact Or.inr (cut.mono fun _ h => le_of_not_gt (of_decide_eq_false (h.trans e)))
  | true => exact Or.inl (cut.mono fun _ h => of_decide_eq_true (h.trans e))

section Population
open Waiting.ATG CategoryTheory Opposite
variable (ν : History.Law) (i : ℕ)

/-- A choice of surviving birth indices at the actual cut. The empty choice
is legitimate even when no old index survives. -/
abbrev Marks (k : ℕ) := ↥(free ν i k).powerset

def back (k : ℕ) (s : Marks ν i (k+1)) : Marks ν i k :=
  ⟨s.val.filter (· ≤ k),Finset.mem_powerset.mpr (by
    intro j hj
    obtain ⟨mem,born⟩ := Finset.mem_filter.mp hj
    exact earlier ν i born (r := 1) (Finset.mem_powerset.mp s.property mem))⟩

theorem back_mem {k m : ℕ} (h : k ≤ m) (s : Marks ν i m) (j : ℕ) :
    j ∈ (project (back ν i) h s).val ↔ j ∈ s.val ∧ j ≤ k := by
  induction m,h using Nat.le_induction with
  | base =>
    unfold project
    rw [show (homOfLE (le_refl k)).op = 𝟙 (op k) from Subsingleton.elim _ _,
        (diagram (back ν i)).map_id]
    exact (and_iff_left_of_imp fun hj =>
      (free_iff.mp (Finset.mem_powerset.mp s.property hj)).1).symm
  | succ m le ih =>
    rw [project_comp _ le (Nat.le_succ m),project_next,ih]
    change j ∈ s.val.filter (· ≤ m) ∧ j ≤ k ↔ _
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans le⟩,h.2⟩⟩

def persists (k j : ℕ) := ∃ b : Thread (back ν i), j ∈ (b.val k).val

/-- An entire set of old indices must still be free at the same later cut. -/
theorem mark_image (k r : ℕ) (s : Marks ν i k) :
    s ∈ Set.range (project (back ν i) (Nat.le_add_right k r)) ↔
      ∀ j ∈ s.val, ¬ caught ν i j (k+r) := by
  constructor
  · rintro ⟨y,rfl⟩ j hj
    have h := ((back_mem ν i (Nat.le_add_right k r) y j).mp hj).1
    exact (free_iff.mp (Finset.mem_powerset.mp y.property h)).2
  · intro keep
    have born (j) (h : j ∈ s.val) := (free_iff.mp (Finset.mem_powerset.mp s.property h)).1
    let lift : Marks ν i (k+r) := ⟨s.val,Finset.mem_powerset.mpr fun j h =>
      free_iff.mpr ⟨(born j h).trans (Nat.le_add_right _ _),keep j h⟩⟩
    refine ⟨lift,Subtype.ext ?_⟩
    ext j
    rw [back_mem]
    exact ⟨fun h => h.1,fun h => ⟨h,born j h⟩⟩

/-- At every starting cut one later finite observation decides simultaneous
extension for every subset of that cut's population. -/
theorem simultaneous_marks (k : ℕ) :
    ∃ n, ∀ r ≥ n, ∀ s : Marks ν i k,
      (∃ b : Thread (back ν i), b.val k = s) ↔
      ∀ j ∈ s.val, ¬ caught ν i j (k+r+1) := by
  let : ∀ t, Nonempty (Marks ν i t) :=
    fun _ => ⟨⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩⟩
  obtain ⟨_,extend,stable,_,_⟩ := finite_compatibilist_survival.{0,0} (back ν i)
  obtain ⟨n,settled⟩ := stable k
  refine ⟨n,fun r hr s => ?_⟩
  rw [extend,← settled (r+1) (Nat.le_succ_of_le hr),mark_image,Nat.add_assoc]
/-- One stabilization time works for all the birth indices present at k.
The populations at subsequent cuts still admit all their new births. -/
theorem settled_marks (k : ℕ) :
    ∃ n, ∀ r ≥ n, ∀ j ≤ k, persists ν i k j ↔ ¬ caught ν i j (k+r) := by
  obtain ⟨n,all⟩ := simultaneous_marks ν i k
  refine ⟨n+1,?_⟩
  rintro (_|r) hr j hj
  · exact False.elim (Nat.not_succ_le_zero _ hr)
  have test := all r (Nat.le_of_succ_le_succ hr)
  constructor
  · rintro ⟨b,mem⟩
    exact (test (b.val k)).mp ⟨b,rfl⟩ j mem
  · intro miss
    have member : j ∈ free ν i k :=
      free_iff.mpr ⟨hj,fun hit => miss (ReCut.carry (Nat.le_add_right k (r+1)) hit)⟩
    let singleton : Marks ν i k :=
      ⟨{j},Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr member)⟩
    have keep (l : ℕ) (h : l ∈ singleton.val) : ¬ caught ν i l (k+r+1) := by
      have eq : l = j := Finset.mem_singleton.mp h
      rw [eq]
      exact miss
    obtain ⟨b,hb⟩ := (test singleton).mpr keep
    refine ⟨b,?_⟩
    rw [hb]
    exact Finset.mem_singleton_self j

def residual (k : ℕ) :=
  Matrix.diagonal fun j : ↥((geometry ν i k).X []) =>
    if persists ν i k j.val then (1 : ℝ) else 0

theorem account_population (k : ℕ) :
    let M := (geometry ν i k).capacity
    ∃ n, ∀ r ≥ n, (∑ j ∈ Finset.range r, (M (j+1) - M j)) + residual ν i k = 1 := by
  intro M
  obtain ⟨n,settle⟩ := settled_marks ν i k
  have empty : M 0 = 0 := by
    rw [show M 0 = _ from capacity_formula ν i k 0]
    have none (j : ↥((geometry ν i k).X [])) : ¬ caught ν i j.val (k+0) :=
      (free_iff.mp (show j.val ∈ free ν i k from j.property)).2
    simp only [none,if_false,Matrix.diagonal_zero]
  refine ⟨n,fun r hr => ?_⟩
  rw [Finset.sum_range_sub,empty,sub_zero,show M r = _ from capacity_formula ν i k r]
  ext a b
  by_cases eq : a = b
  · subst b
    have born := (free_iff.mp (show a.val ∈ free ν i k from a.property)).1
    rw [Matrix.add_apply,residual,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq,settle r hr _ born]
    by_cases hit : caught ν i a.val (k+r)
    · rw [if_pos hit,if_neg (not_not.mpr hit),add_zero]
    · rw [if_neg hit,if_pos hit,zero_add]
  · rw [Matrix.add_apply,residual,Matrix.diagonal_apply_ne _ eq,
      Matrix.diagonal_apply_ne _ eq,Matrix.one_apply_ne eq,zero_add]
/-- Every birth in a finite price prefix uses the same final observation depth.
The price includes both the exited and permanently retained contributions. -/
theorem population_trace (N : ℕ) :
    ∃ n, ∀ r ≥ n, ∀ k < N,
      (((geometry ν i k).sat 0).card : ℝ) =
        ((geometry ν i k).capacity r).trace + (residual ν i k).trace := by
  choose depth settle using account_population ν i
  refine ⟨(Finset.range N).sup depth,fun r hr k hk => ?_⟩
  have eq := settle k r ((Finset.le_sup (f := depth) (Finset.mem_range.mpr hk)).trans hr)
  have empty : (geometry ν i k).capacity 0 = 0 := by
    rw [capacity_formula]
    have none (j : ↥((geometry ν i k).X [])) : ¬ caught ν i j.val (k+0) :=
      (free_iff.mp (show j.val ∈ free ν i k from j.property)).2
    simp only [none,if_false,Matrix.diagonal_zero]
  rw [Finset.sum_range_sub,empty,sub_zero] at eq
  have same : (geometry ν i k).sat 0 = (geometry ν i k).X [] := by
    ext j
    rw [surviving]
    exact (at_mark ν i j k).symm
  rw [same,← Matrix.trace_add,eq,Matrix.trace_one,Fintype.card_coe]

/-- A retained birth is a concrete witness of singularity at every depth. -/
theorem permanent_mark (k : ℕ) :
    (∃ j, persists ν i k j) ↔ ∀ r, ((geometry ν i k).capacity r).det = 0 := by
  rw [persistent_iff]
  obtain ⟨n,fixed⟩ := settled_marks ν i k
  constructor
  · rintro ⟨j,b,h⟩
    have born := (free_iff.mp (Finset.mem_powerset.mp (b.val k).property h)).1
    refine ⟨j,born,fun r hit => ?_⟩
    exact (fixed (n+r) (Nat.le_add_right _ _) j born).mp ⟨b,h⟩
      (ReCut.carry (Nat.add_le_add_left (Nat.le_add_left _ _) k) hit)
  · rintro ⟨j,born,miss⟩
    exact ⟨j,(fixed n le_rfl j born).mpr (miss n)⟩
open ReCut Survivor
open UV.Recut.SpectralBalance

/-- The exact cost of every birth includes the entire interval for a
permanent survivor. Extended nonnegative sums retain divergent totals. -/
theorem entire_wait :
    (∑' k, ENNReal.ofReal (tick (i+k) * count ν i k)) =
      (∑' k, ENNReal.ofReal (waitingBefore ν i k + released ν i k)) +
      ∑' j, if persists ν i j j then ENNReal.ofReal (radius (i+j)) else 0 := by
  let charge (j k : ℕ) := if j ∈ exits ν i k then ENNReal.ofReal (duration ν i j) else 0
  have columnCost (k : ℕ) :
      (∑' j, charge j k) = ENNReal.ofReal (waitingBefore ν i k + released ν i k) := by
    rw [tsum_eq_sum (s := exits ν i k) (fun j hj => if_neg hj),← exit_block,
      ENNReal.ofReal_sum_of_nonneg (fun j _ => show 0 ≤ duration ν i j from tsum_nonneg (interval_nn ν i j))]
    exact Finset.sum_congr rfl fun j hj => if_pos hj
  have birthCost (j : ℕ) :
      ENNReal.ofReal (duration ν i j) = (∑' k, charge j k) +
        if persists ν i j j then ENNReal.ofReal (radius (i+j)) else 0 := by
    obtain ⟨n,stable⟩ := settled_marks ν i j
    by_cases live : persists ν i j j
    · have never (k : ℕ) : ¬ caught ν i j k := fun h =>
        (stable (n+k) (Nat.le_add_right _ _) j le_rfl).mp live
          (carry ((Nat.le_add_left k n).trans (Nat.le_add_left _ j)) h)
      have zero (k : ℕ) : charge j k = 0 :=
        if_neg (fun h => never (k+1) (exits_iff.mp h).2)
      simp only [duration_unpaid never,zero,tsum_zero,zero_add,if_pos live]
    · have caughtAt : caught ν i j (j+n) :=
        not_not.mp fun miss => live ((stable n le_rfl j le_rfl).mpr miss)
      obtain ⟨k,⟨_,old,now⟩,_⟩ := owner caughtAt
      have hk := exits_iff.mpr ⟨old,now⟩
      have zero (l : ℕ) (ne : l ≠ k) : charge j l = 0 :=
        if_neg (fun h => Finset.disjoint_left.mp (disjoint_exits ν i ne) h hk)
      rw [if_neg live,add_zero,tsum_eq_single k zero,show charge j k = _ from if_pos hk]
  calc
    _ = ∑' k, ∑' j, ENNReal.ofReal (interval ν i j k) := by
      apply tsum_congr
      intro k
      have row := row_sum ν i k
      rw [← row.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun j => interval_nn ν i j k) row.summable]
    _ = ∑' j, ENNReal.ofReal (duration ν i j) := by
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun j =>
        (ENNReal.ofReal_tsum_of_nonneg (interval_nn ν i j) (column ν i j)).symm
    _ = _ := by
      simp_rw [birthCost]
      rw [ENNReal.tsum_add,ENNReal.tsum_comm]
      simp_rw [columnCost]

/-- The union of all surviving birth histories itself survives. -/
theorem maximal_births (ν : History.Law) (i : ℕ) :
    ∃! b : Thread (back ν i), ∀ k j, j ∈ (b.val k).val ↔ persists ν i k j := by
  let all : ∀ k, Marks ν i k := fun k =>
    ⟨(free ν i k).filter (persists ν i k),Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  have mem (k j : ℕ) : j ∈ (all k).val ↔ persists ν i k j := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => ?_⟩
    obtain ⟨b,hb⟩ := h
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp (b.val k).property hb,⟨b,hb⟩⟩
  have ok : IsThread (back ν i) all := by
    intro k
    apply Subtype.ext
    ext j
    change j ∈ (all (k+1)).val.filter (· ≤ k) ↔ _
    rw [Finset.mem_filter,mem,mem]
    constructor
    · rintro ⟨⟨b,h⟩,le⟩
      refine ⟨b,?_⟩
      rw [← b.property k]
      exact Finset.mem_filter.mpr ⟨h,le⟩
    · rintro ⟨b,h⟩
      rw [← b.property k] at h
      obtain ⟨old,born⟩ := Finset.mem_filter.mp h
      exact ⟨⟨b,old⟩,born⟩
  refine ⟨⟨all,ok⟩,mem,fun c hc => ?_⟩
  apply Subtype.ext
  funext k
  exact Subtype.ext (Finset.ext fun j => (hc k j).trans (mem k j).symm)

/-- Charge the first N cohorts at a shared depth r, retaining every
permanent birth. Both indices are free to increase independently. -/
def carriedCost (z : ℕ × ℕ) : ENNReal :=
  ∑ d ∈ Finset.range z.1, ENNReal.ofReal
    (tick (i+d) * (((geometry ν i d).capacity z.2).trace + (residual ν i d).trace))

theorem carried_mono : Monotone (carriedCost ν i) := by
  intro x y le
  have order (d : ℕ) : ((geometry ν i d).capacity x.2).trace ≤
      ((geometry ν i d).capacity y.2).trace := by
    rw [capacity_formula,capacity_formula,Matrix.trace_diagonal,Matrix.trace_diagonal]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : caught ν i j.val (d+x.2)
    · rw [if_pos h,if_pos (carry (Nat.add_le_add_left le.2 d) h)]
    · rw [if_neg h]
      split
      · exact zero_le_one
      · exact le_rfl
  unfold carriedCost
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono le.1) (fun _ _ _ => bot_le))
  exact Finset.sum_le_sum fun d _ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (add_le_add_left (order d) _) (tick_pos _).le)

theorem full_wait :
    Tendsto (carriedCost ν i) atTop
      (𝓝 ((∑' k, ENNReal.ofReal (waitingBefore ν i k + released ν i k)) +
        ∑' j, if persists ν i j j then ENNReal.ofReal (radius (i+j)) else 0)) := by
  let cutTotal (N : ℕ) := ∑ d ∈ Finset.range N, ENNReal.ofReal (tick (i+d) * count ν i d)
  have fixed (N : ℕ) : ∃ n, ∀ r ≥ n, carriedCost ν i (N,r) = cutTotal N := by
    obtain ⟨n,stable⟩ := population_trace ν i N
    refine ⟨n,fun r hr => Finset.sum_congr rfl ?_⟩
    intro d hd
    rw [count_eq,stable r hr d (Finset.mem_range.mp hd)]
  have same : (⨆ z, carriedCost ν i z) = ⨆ N, cutTotal N := by
    apply le_antisymm
    · apply iSup_le
      intro z
      obtain ⟨n,h⟩ := fixed z.1
      apply le_trans _ (le_iSup cutTotal z.1)
      rw [← h (max n z.2) (le_max_left _ _)]
      exact carried_mono ν i (show z ≤ (z.1,max n z.2) from ⟨le_rfl,le_max_right _ _⟩)
    · apply iSup_le
      intro N
      obtain ⟨n,h⟩ := fixed N
      rw [← h n le_rfl]
      exact le_iSup (carriedCost ν i) (N,n)
  rw [← entire_wait,ENNReal.tsum_eq_iSup_nat]
  change Tendsto (carriedCost ν i) atTop (𝓝 (⨆ N, cutTotal N))
  rw [← same]
  exact tendsto_atTop_iSup (carried_mono ν i)

end Population

/-- A request refers to indices of the same selected mesh and volume sequence. -/
structure Request where
  signed : SignedTest
  lower : ℕ
  upper : ℕ
  mesh : ℕ
  volume : ℕ
  distance : ℝ

/-- The same map and the same reply work for every budget. -/
abbrev Certificate (g : GaugeGroup) (s : ℝ) (m o : ℕ → ℕ) (R : Request) :=
  let X := Sites g s (m R.mesh) (o R.volume) R.signed.arity
  let ok := acceptsGrouping (g := g) (s := s) (N := m R.mesh) (p := o R.volume)
    R.signed.word R.signed.test R.lower R.upper R.distance
  {pair : (X → X) × ((X → X) → Option X) // ∀ ε : ℝ,
    (∀ c, ok ε pair.1 c) ∨ (∀ f, ¬ ok ε f (pair.2 f))}

private theorem finiteChoices {X : Type} [Finite X] (ok : ℝ → (X → X) → Option X → Prop) :
    Finite {pair : (X → X) × ((X → X) → Option X) // ∀ ε : ℝ,
      (∀ c, ok ε pair.1 c) ∨ (∀ f, ¬ ok ε f (pair.2 f))} := by
  infer_instance

theorem finiteCertificate (g : GaugeGroup) (s : ℝ) (m o : ℕ → ℕ) (R : Request) :
    Finite (Certificate g s m o R) := by
  let X := Sites g s (m R.mesh) (o R.volume) R.signed.arity
  let : Finite X := Finite.of_fintype (Sites g s (m R.mesh) (o R.volume) R.signed.arity)
  exact finiteChoices (X := X) (acceptsGrouping (g := g) (s := s) (N := m R.mesh)
    (p := o R.volume) R.signed.word R.signed.test R.lower R.upper R.distance)

theorem hasCertificate (g : GaugeGroup) (s : ℝ) (m o : ℕ → ℕ) (R : Request) :
    Nonempty (Certificate g s m o R) := by
  let X := Sites g s (m R.mesh) (o R.volume) R.signed.arity
  let ok := acceptsGrouping (g := g) (s := s) (N := m R.mesh) (p := o R.volume)
    R.signed.word R.signed.test R.lower R.upper R.distance
  let cost := WordBudget.bill (WordBudget.band g s R.signed.word R.signed.test
    R.lower R.upper (m R.mesh) (o R.volume))
  let legal (f : X → X) := ∀ y, ok 0 f (some y)
  let maps := Finset.univ.filter legal
  have chooseMap : ∃ f : X → X, ∀ h, legal h → legal f ∧ cost f ≤ cost h := by
    by_cases existsMap : maps.Nonempty
    · obtain ⟨f,hf,best⟩ := Finset.exists_min_image maps cost existsMap
      exact ⟨f,fun h hh => ⟨(Finset.mem_filter.mp hf).2,
        best h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)⟩⟩
    exact ⟨id,fun h hh => (existsMap ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩⟩).elim⟩
  obtain ⟨f,best⟩ := chooseMap
  have counter (h : X → X) : ∃ c, ∀ ε, (¬ ∀ z, ok ε f z) → ¬ ok ε h c := by
    by_cases valid : legal h
    · obtain ⟨good,cheap⟩ := best h valid
      refine ⟨none,fun ε fail pay => fail ?_⟩
      rintro (_|y)
      · exact cheap.trans pay
      · exact good y
    obtain ⟨y,hy⟩ := not_forall.mp valid
    exact ⟨some y,fun _ _ => hy⟩
  choose reply loses using counter
  refine ⟨⟨(f,reply),fun ε => ?_⟩⟩
  exact or_iff_not_imp_left.mpr (fun h z => loses z ε h)

/-- A table chooses once for each possible nonempty set of valid responses.
Its size depends only on the grid and the number of insertions. -/
abbrev Responses (X : Type) := (X → X) × ((X → X) → Option X)
abbrev TableOf (X : Type) :=
  ∀ A : {s : Set (Responses X) // s.Nonempty}, ↥A.val

theorem finiteTable (X : Type) [Finite X] : Finite (TableOf X) := by
  unfold TableOf Responses
  infer_instance

def anyTable (X : Type) : TableOf X :=
  fun A => ⟨A.property.choose,A.property.choose_spec⟩

def gridIndex : ℕ × ℕ × ℕ ≃ ℕ :=
  (Equiv.prodCongr (Equiv.refl ℕ) Nat.pairEquiv).trans Nat.pairEquiv

abbrev gridTable (g : GaugeGroup) (s : ℝ) (m o : ℕ → ℕ) (z : ℕ × ℕ × ℕ) :=
  TableOf (Sites g s (m z.2.1) (o z.2.2) z.1)

def useTable (g : GaugeGroup) (s : ℝ) (m o : ℕ → ℕ) (R : Request)
    (T : gridTable g s m o (R.signed.arity,R.mesh,R.volume)) :
    Certificate g s m o R := by
  let X := Sites g s (m R.mesh) (o R.volume) R.signed.arity
  let ok := acceptsGrouping (g := g) (s := s) (N := m R.mesh) (p := o R.volume)
    R.signed.word R.signed.test R.lower R.upper R.distance
  let acceptable : Set (Responses X) := {pair | ∀ ε : ℝ,
    (∀ c, ok ε pair.1 c) ∨ (∀ f, ¬ ok ε f (pair.2 f))}
  let a := Classical.choice (hasCertificate g s m o R)
  exact T ⟨acceptable,a.val,a.property⟩

/-- The selected placement's actual bill decides every budget simultaneously. -/
theorem allBudgets (g : GaugeGroup) (s : ℝ) (m o : ℕ → ℕ) (R : Request)
    (c : Certificate g s m o R) (ε : ℝ) :
    Grouped g s R.signed.word R.signed.test R.lower R.upper
        (m R.mesh) (o R.volume) R.distance ε ↔
      ∀ j, acceptsGrouping (g := g) (s := s) (N := m R.mesh) (p := o R.volume)
        R.signed.word R.signed.test R.lower R.upper R.distance ε c.val.1 j := by
  constructor
  · rintro ⟨f,near,cost⟩
    rcases c.property ε with good | fail
    · exact good
    apply False.elim
    apply fail f
    cases c.val.2 f with
    | none => exact cost
    | some j => exact near j
  · intro good
    exact ⟨c.val.1,fun j => good (some j),good none⟩

/-- The placement may vary between threads. Its bill is fixed whenever
any placement is geometrically admissible. Positive radii always admit one. -/
theorem commonBill (g : GaugeGroup) (s : ℝ) (m o : ℕ → ℕ) (R : Request) :
    let wins := Grouped g s R.signed.word R.signed.test R.lower R.upper
      (m R.mesh) (o R.volume) R.distance
    let cost := WordBudget.bill (WordBudget.band g s R.signed.word R.signed.test
      R.lower R.upper (m R.mesh) (o R.volume))
    (R.distance ≤ 0 ∧ ∀ ε, ¬ wins ε) ∨
      ∃! price : ℝ, (∀ ε, wins ε ↔ price ≤ ε) ∧
        ∀ c : Certificate g s m o R, cost c.val.1 = price := by
  intro wins cost
  by_cases feasible : ∃ ε, wins ε
  · right
    obtain ⟨initial,ok⟩ := feasible
    have exactCost (c : Certificate g s m o R) (ε : ℝ) :
        wins ε ↔ cost c.val.1 ≤ ε := by
      constructor
      · intro h
        exact (allBudgets g s m o R c ε).mp h none
      · intro h
        exact ⟨c.val.1,fun x => (allBudgets g s m o R c initial).mp ok (some x),h⟩
    let c := Classical.choice (hasCertificate g s m o R)
    refine ⟨cost c.val.1,⟨exactCost c,fun d => ?_⟩,fun price data => (data.2 c).symm⟩
    exact le_antisymm ((exactCost d _).mp ((exactCost c _).mpr le_rfl))
      ((exactCost c _).mp ((exactCost d _).mpr le_rfl))
  · left
    refine ⟨le_of_not_gt fun pos => feasible ?_,fun ε h => feasible ⟨ε,h⟩⟩
    refine ⟨cost id,id,?_,le_rfl⟩
    intro x active
    refine ⟨?_,by rw [id_eq,dist_self]; exact pos⟩
    by_contra outside
    have zero : Recut.testWeights g s R.signed.test (m R.mesh) (o R.volume) x = 0 :=
      mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport outside)
    apply active
    rw [WordBudget.band,zero,zero_mul]

/-- Ask the original signed question and every rational cut of the
grouping bill. The same choice of mesh records all of them. -/
abbrev BillQuery := ℕ × ℕ × ℕ × Option (ℕ × ℚ)

def ask (catalogue : ℕ → SignedTest) (g : GaugeGroup) (s : ℝ)
    (q : BillQuery) (N P : ℕ) : Prop :=
  let T := catalogue q.1
  match q.2.2.2 with
  | none => T.atMesh g s q.2.1 q.2.2.1 N P
  | some (l,budget) => Grouped g s T.word T.test q.2.1 q.2.2.1 N P (radius l) budget

/-- An exact common price after refinement, followed by the limit as the
allowed displacement shrinks. The comparisons also cover radii between cuts. -/
def BillProfile (g : GaugeGroup) (s : ℝ) (m o : ℕ → ℕ) (T : SignedTest) (a b : ℕ) :=
  let wins := fun z : ℕ × ℕ => Grouped g s T.word T.test a b (m z.2) (o z.1)
  ∃ cost : ℕ → ℕ × ℕ → ℝ, ∃ row : ℕ → ℝ, ∃ P : ℝ,
    (∀ l z ε, wins z (radius l) ε ↔ cost l z ≤ ε) ∧
    (∀ l, Tendsto (cost l) CloverSplit.nested (𝓝 (row l))) ∧
    Monotone row ∧ 0 ≤ P ∧ Tendsto row atTop (𝓝 P) ∧
    (∀ ε > P, ∀ δ > (0:ℝ), ∀ᶠ z in CloverSplit.nested, wins z δ ε) ∧
    (∀ ε < P, ∃ δ > (0:ℝ), ∀ᶠ z in CloverSplit.nested, ¬ wins z δ ε)

private theorem priceProfile (g : GaugeGroup) (s : ℝ) {m o : ℕ → ℕ}
    (hm : StrictMono m) (ho : StrictMono o) (T : SignedTest) (a b : ℕ)
    (votes : ∀ l (q : ℚ), ∃ answer : Bool, ∀ᶠ z in CloverSplit.nested,
      decide (Grouped g s T.word T.test a b (m z.2) (o z.1) (radius l) q) = answer) :
    BillProfile g s m o T a b := by
  let W := fun z : ℕ × ℕ => Grouped g s T.word T.test a b (m z.2) (o z.1)
  let Z := fun z : ℕ × ℕ => WordBudget.band g s T.word T.test a b (m z.2) (o z.1)
  have finite (l : ℕ) (z : ℕ × ℕ) :
      ∃ c : ℝ, (∀ ε, W z (radius l) ε ↔ c ≤ ε) ∧ 0 ≤ c ∧ c ≤ ∑ x, ‖Z z x‖ := by
    let R : Request := ⟨T,a,b,z.2,z.1,radius l⟩
    obtain ⟨c,⟨law,_⟩,_⟩ := (commonBill g s m o R).resolve_left
      (fun h => (radius_positive l).not_ge h.1)
    refine ⟨c,law,?_,?_⟩
    · obtain ⟨f,_,paid⟩ := (law c).mpr le_rfl
      exact (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans paid
    · apply (law _).mp
      refine ⟨id,?_,?_⟩
      · intro x active
        refine ⟨?_,by rw [id_eq,dist_self]; exact radius_positive l⟩
        by_contra outside
        have zero : Recut.testWeights g s T.test (m z.2) (o z.1) x = 0 :=
          mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport outside)
        apply active
        change WordBudget.band g s T.word T.test a b (m z.2) (o z.1) x = 0
        rw [WordBudget.band,zero,zero_mul]
      · change WordBudget.bill (Z z) id ≤ _
        simp only [WordBudget.bill,id_eq,Finset.filter_eq',Finset.mem_univ,if_true,
          Finset.sum_singleton,le_refl]
  choose cost data using finite
  obtain ⟨B,_,cap⟩ := WordBudget.band_bound g s hm ho T.word T.test a b
  have limits (l) : ∃ c ∈ Set.Icc (0:ℝ) B, Tendsto (cost l) CloverSplit.nested (𝓝 c) := by
    let V := Ultrafilter.of CloverSplit.nested
    have sub : (V : Filter (ℕ × ℕ)) ≤ CloverSplit.nested := Ultrafilter.of_le _
    obtain ⟨c,mem,hit⟩ := isCompact_Icc.ultrafilter_le_nhds (V.map (cost l))
      (show (V.map (cost l) : Filter ℝ) ≤ Filter.principal (Set.Icc (0:ℝ) B) from
        le_principal_iff.mpr (eventually_map.mpr (sub (cap.mono fun z hz =>
          ⟨(data l z).2.1,(data l z).2.2.trans hz⟩))))
    have along : Tendsto (cost l) (V : Filter (ℕ × ℕ)) (𝓝 c) := hit
    have split (q : ℚ) :
        (∀ᶠ z in CloverSplit.nested, cost l z ≤ q) ∨
        (∀ᶠ z in CloverSplit.nested, (q:ℝ) < cost l z) := by
      obtain ⟨answer,freeze⟩ := votes l q
      cases h : answer with
      | true => exact .inl (freeze.mono fun z eq => ((data l z).1 _).mp
          (of_decide_eq_true (eq.trans h)))
      | false => exact .inr (freeze.mono fun z eq => lt_of_not_ge fun le =>
          of_decide_eq_false (eq.trans h) (((data l z).1 _).mpr le))
    refine ⟨c,mem,tendsto_order.mpr ⟨?_,?_⟩⟩
    · intro x hx
      obtain ⟨q,xq,qc⟩ := exists_rat_btwn hx
      rcases split q with low|high
      · obtain ⟨_,lt,le⟩ := ((along.eventually (lt_mem_nhds qc)).and (low.filter_mono sub)).exists
        exact (lt.not_ge le).elim
      exact high.mono fun _ h => xq.trans h
    · intro x hx
      obtain ⟨q,cq,qx⟩ := exists_rat_btwn hx
      rcases split q with low|high
      · exact low.mono fun _ h => h.trans_lt qx
      obtain ⟨_,lt,gt⟩ := ((along.eventually (gt_mem_nhds cq)).and (high.filter_mono sub)).exists
      exact (lt_asymm lt gt).elim
  choose row mem converges using limits
  have relax {z : ℕ × ℕ} {r t ε : ℝ} (le : r ≤ t) (win : W z r ε) : W z t ε := by
    obtain ⟨f,h,bill⟩ := win
    exact ⟨f,fun x hx => ⟨(h x hx).1,(h x hx).2.trans_le le⟩,bill⟩
  have mono : Monotone row := by
    intro l k lk
    apply le_of_tendsto_of_tendsto (converges l) (converges k)
    exact Eventually.of_forall fun z => ((data l z).1 _).mp
      (relax (radius_anti lk) (((data k z).1 _).mpr le_rfl))
  have bounded : BddAbove (Set.range row) := ⟨B,by rintro _ ⟨l,rfl⟩; exact (mem l).2⟩
  have top := tendsto_atTop_ciSup mono bounded
  refine ⟨cost,row,⨆ k, row k,fun l z => (data l z).1,converges,mono,
    (mem 0).1.trans (le_ciSup bounded 0),top,?_,?_⟩
  · intro ε above δ pos
    obtain ⟨l,small⟩ := (radius_small.eventually (gt_mem_nhds pos)).exists
    exact ((converges l).eventually (gt_mem_nhds ((le_ciSup bounded l).trans_lt above))).mono
      fun z h => relax small.le (((data l z).1 _).mpr h.le)
  · intro ε below
    obtain ⟨l,large⟩ := (top.eventually (lt_mem_nhds below)).exists
    refine ⟨radius l,radius_positive l,?_⟩
    exact ((converges l).eventually (lt_mem_nhds large)).mono fun z h win =>
      h.not_ge (((data l z).1 _).mp win)

/-- One threshold for the whole cutoff tail. Below the threshold a single
cofinal sequence of cutoff pairs witnesses failure for every smaller budget. -/
def TailPrice (g : GaugeGroup) (s : ℝ) (m o : ℕ → ℕ) (T : SignedTest) :=
  let win := fun a b (z : ℕ × ℕ) => Grouped g s T.word T.test a b (m z.2) (o z.1)
  ∃ P : ENNReal, ∃ path : ℕ → ℕ × ℕ, Tendsto path atTop atTop ∧
    (∀ ε : ℝ, P < ENNReal.ofReal ε →
      ∃ k, ∀ a ≥ k, ∀ b ≥ k, ∀ δ > (0:ℝ), ∀ᶠ z in CloverSplit.nested, win a b z δ ε) ∧
    (∀ ε : ℝ, ENNReal.ofReal ε < P →
      ∀ᶠ n in atTop, ∃ δ > (0:ℝ), ∀ᶠ z in CloverSplit.nested,
        ¬ win (path n).1 (path n).2 z δ ε) ∧
    (P = 0 ↔ GroupedBands g s m o T.word T.test)

private theorem tailPrice {g : GaugeGroup} {s : ℝ} {m o : ℕ → ℕ} {T : SignedTest}
    (profiles : ∀ a b, BillProfile g s m o T a b) : TailPrice g s m o T := by
  let win := fun a b (z : ℕ × ℕ) => Grouped g s T.word T.test a b (m z.2) (o z.1)
  have prices (z : ℕ × ℕ) :
      ∃ x : ℝ, (∀ ε > x, ∀ δ > (0:ℝ), ∀ᶠ w in CloverSplit.nested, win z.1 z.2 w δ ε) ∧
        (∀ ε < x, ∃ δ > (0:ℝ), ∀ᶠ w in CloverSplit.nested, ¬ win z.1 z.2 w δ ε) := by
    obtain ⟨_,_,x,_,_,_,_,_,yes,no⟩ := profiles z.1 z.2
    exact ⟨x,yes,no⟩
  choose cost law using prices
  let value := fun z => ENNReal.ofReal (cost z)
  let P := limsup value atTop
  obtain ⟨path,hit,cofinal⟩ := exists_seq_tendsto_limsup (u := value) (f := atTop)
  have large (ε : ℝ) (h : P < ENNReal.ofReal ε) :
      ∃ k, ∀ a ≥ k, ∀ b ≥ k, ∀ δ > (0:ℝ), ∀ᶠ z in CloverSplit.nested, win a b z δ ε := by
    obtain ⟨k,tail⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt h)
    refine ⟨max k.1 k.2,fun a ha b hb => ?_⟩
    have lt := tail (a,b) ⟨(le_max_left _ _).trans ha,(le_max_right _ _).trans hb⟩
    exact (law (a,b)).1 ε (ENNReal.ofReal_lt_ofReal_iff'.mp lt).1
  have small (ε : ℝ) (h : ENNReal.ofReal ε < P) :
      ∀ᶠ n in atTop, ∃ δ > (0:ℝ), ∀ᶠ z in CloverSplit.nested,
        ¬ win (path n).1 (path n).2 z δ ε :=
    (hit.eventually (lt_mem_nhds h)).mono fun n lt =>
      (law (path n)).2 ε (ENNReal.ofReal_lt_ofReal_iff'.mp lt).1
  refine ⟨P,path,cofinal,large,small,?_⟩
  constructor
  · intro zero ε pos
    exact large ε (zero ▸ ENNReal.ofReal_pos.mpr pos)
  · intro grouped
    by_contra nz
    obtain ⟨ε,_,ep,lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr nz)
    obtain ⟨k,yes⟩ := grouped ε (ENNReal.ofReal_pos.mp ep)
    obtain ⟨n,⟨δ,dp,miss⟩,past⟩ :=
      ((small ε lt).and (cofinal.eventually_ge_atTop (k,k))).exists
    obtain ⟨_,bad,good⟩ := (miss.and (yes _ past.1 _ past.2 _ dp)).exists
    exact bad good

section Dates
open ReCut Survivor
variable (ν : History.Law) (i j : ℕ)

/-- Either a permanent birth, or the actual edge on which it exits. -/
def ValidExit : Option ℕ → Prop
  | none => persists ν i j j
  | some k => j ∈ exits ν i k

abbrev ExitAt := {e : Option ℕ // ValidExit ν i j e}

theorem never_exits : persists ν i j j ↔ ∀ k, ¬ caught ν i j k := by
  obtain ⟨n,h⟩ := settled_marks ν i j
  constructor
  · intro live k hit
    exact (h (n+k) (Nat.le_add_right n k) j le_rfl).mp live
      (carry ((Nat.le_add_left k n).trans (Nat.le_add_left _ j)) hit)
  · intro miss
    exact (h n le_rfl j le_rfl).mpr (miss _)

theorem hasExitAt : Nonempty (ExitAt ν i j) := by
  by_cases live : persists ν i j j
  · exact ⟨⟨none,live⟩⟩
  obtain ⟨k,hit⟩ := not_forall.mp (mt (never_exits ν i j).mpr live)
  obtain ⟨l,⟨_,before,after⟩,_⟩ := owner (not_not.mp hit)
  exact ⟨⟨some l,exits_iff.mpr ⟨before,after⟩⟩⟩

theorem oneExitAt : Subsingleton (ExitAt ν i j) := by
  constructor
  rintro ⟨_|k,h⟩ ⟨_|l,u⟩
  · rfl
  · exact False.elim ((never_exits ν i j).mp h (l+1) (exits_iff.mp u).2)
  · exact False.elim ((never_exits ν i j).mp u (k+1) (exits_iff.mp h).2)
  · have eq : k = l := by
      by_contra ne
      exact Finset.disjoint_left.mp (disjoint_exits ν i ne) h u
    exact Subtype.ext (congrArg some eq)

def endRadius (e : ExitAt ν i j) : ℝ :=
  match e.val with
  | none => 0
  | some k => radius (i+k+1)

theorem exit_reading (e : ExitAt ν i j) :
    duration ν i j = radius (i+j) - endRadius ν i j e := by
  rcases e with ⟨_|k,h⟩
  · rw [duration_unpaid ((never_exits ν i j).mp h)]
    exact (sub_zero _).symm
  · exact duration_exit (show j ∈ exits ν i k from h)
end Dates

/-- Only the exits at this finite edge are recorded. No decision about the
future of a birth belongs to the input level. -/
abbrev EdgeAt (ν : History.Law) (i k : ℕ) :=
  {s : Finset ℕ // ∀ j, j ∈ s ↔ ¬ caught ν i j k ∧ caught ν i j (k+1)}

def edgeNow (ν : History.Law) (i k : ℕ) : EdgeAt ν i k :=
  ⟨ReCut.exits ν i k,fun _ => ReCut.exits_iff⟩

theorem edge_unique (ν : History.Law) (i k : ℕ) : Subsingleton (EdgeAt ν i k) :=
  ⟨fun a b => Subtype.ext (Finset.ext fun j => (a.property j).trans (b.property j).symm)⟩

section Trace
variable {ρ : Measure ℝ} (hn : ρ (Set.Iio 0) = 0) (x : TraceSpace ρ)

/-- The ambient space can be infinite dimensional. The admissible vector
at a given time has at most one value by the fourth-power identity. -/
abbrev TraceAt (t : Times) :=
  {y : TraceSpace ρ // UV.fourthPower (evolve hn t.property.le x) y}

theorem trace_single (t : Times) : Subsingleton (TraceAt hn x t) :=
  ⟨fun a b => Subtype.ext (UV.fourth_unique a.property b.property)⟩

def denseTime (j : ℕ) : Times := ⟨(j:ℝ)+1+1,show 0 < (j:ℝ)+1+1 by positivity⟩

variable (g : GaugeGroup) (s : ℝ) (m o : ℕ → ℕ) (ν : History.Law) (i : ℕ)

abbrev StageAt (j : ℕ) :=
  (gridTable g s m o (gridIndex.symm j) × EdgeAt ν i j) × TraceAt hn x (probes j) × TraceAt hn x (denseTime j)

abbrev Stage (k : ℕ) := ∀ j : Fin (k+1), StageAt hn x g s m o ν i j.val

def restrictStage (k : ℕ) (a : Stage hn x g s m o ν i (k+1)) :
    Stage hn x g s m o ν i k := fun j => a j.castSucc


/-- All requests, including arbitrary real tests and both cutoffs, are
answered by the same thread. No test list enters the inverse system. -/
def readTable (b : Thread (restrictStage hn x g s m o ν i)) (z : ℕ × ℕ × ℕ) :
    gridTable g s m o z := by
  let n := gridIndex z
  have T : gridTable g s m o (gridIndex.symm (gridIndex z)) :=
    (b.val n (Fin.last n)).1.1
  rw [Equiv.symm_apply_apply] at T
  exact T

def response (b : Thread (restrictStage hn x g s m o ν i)) (R : Request) :
    Certificate g s m o R :=
  useTable g s m o R (readTable hn x g s m o ν i b _)

/-- Restriction preserves every registered placement, reply and sample. -/
theorem stage_onto (k : ℕ) (witness : Stage hn x g s m o ν i (k+1)) :
    Function.Surjective (restrictStage hn x g s m o ν i k) := by
  intro a
  let F := StageAt hn x g s m o ν i
  refine ⟨Fin.snoc (α := fun j : Fin (k+2) => F j.val) a
    (witness (Fin.last (k+1))),?_⟩
  funext j
  exact Fin.snoc_castSucc (α := fun j : Fin (k+2) => F j.val) _ _ j

/-- Read an exit from all finite edges of the realized thread. -/
theorem thread_duration (b : Thread (restrictStage hn x g s m o ν i)) (j : ℕ) :
    ∃! e : ExitAt ν i j,
      (∀ k, e.val = some k ↔ j ∈ (b.val k (Fin.last k)).1.2.val) ∧
      Survivor.duration ν i j = radius (i+j) - endRadius ν i j e := by
  have atEdge (k) : j ∈ (b.val k (Fin.last k)).1.2.val ↔ j ∈ ReCut.exits ν i k :=
    ((b.val k (Fin.last k)).1.2.property j).trans ReCut.exits_iff.symm
  by_cases hits : ∃ k, j ∈ (b.val k (Fin.last k)).1.2.val
  · obtain ⟨k,hk⟩ := hits
    have hit := (atEdge k).mp hk
    let e : ExitAt ν i j := ⟨some k,hit⟩
    refine ⟨e,⟨?_,exit_reading ν i j e⟩,fun z _ => (oneExitAt ν i j).elim z e⟩
    intro l
    change some k = some l ↔ _
    rw [Option.some.injEq]
    refine ⟨fun eq => eq ▸ hk,fun hl => ?_⟩
    by_contra ne
    exact Finset.disjoint_left.mp (ReCut.disjoint_exits ν i ne) hit ((atEdge l).mp hl)
  · have live : persists ν i j j := by
      apply (never_exits ν i j).mpr
      intro t h
      obtain ⟨k,⟨_,before,after⟩,_⟩ := ReCut.owner h
      exact hits ⟨k,(atEdge k).mpr (ReCut.exits_iff.mpr ⟨before,after⟩)⟩
    let e : ExitAt ν i j := ⟨none,live⟩
    refine ⟨e,⟨?_,exit_reading ν i j e⟩,fun z _ => (oneExitAt ν i j).elim z e⟩
    exact fun k => ⟨(fun h => by cases h),fun h => False.elim (hits ⟨k,h⟩)⟩

end Trace

/-- The two finite coefficient lists are interpreted on the same Wilson grid. -/
def meshGram (g : GaugeGroup) (s : ℝ) (f h : ℕ →₀ ℂ) (N P : ℕ) :=
  let idx := (grid g s).index
  ∑ a : ↥f.support, ∑ b : ↥h.support, star (f a.val) * h b.val *
    Repoint.cross (moved ((grid g s).frame (idx a.val).1) (idx a.val).2)
      (moved ((grid g s).frame (idx b.val).1) (idx b.val).2) N P

section Start
open ReCut Survivor
/-- Permanent births form a suffix, at every starting cut. -/
theorem lasting_suffix (ν : History.Law) (i : ℕ) :
    (∃ d, ∀ r, ((Waiting.ATG.geometry ν i d).capacity r).det = 0) ↔
      ∀ᶠ b in atTop, duration ν i b = radius (i+b) := by
  constructor
  · rintro ⟨d,singular⟩
    obtain ⟨a,_,never⟩ := (Waiting.ATG.persistent_iff ν i d).mp singular
    filter_upwards [eventually_ge_atTop a] with b ab
    apply duration_unpaid
    intro k hit
    obtain ⟨h,hk,le,rest⟩ := hit
    have bk := le.trans hk.le
    have old : a ∈ free ν i k :=
      free_iff.mpr ⟨ab.trans bk,fun h => never k (carry (Nat.le_add_left _ _) h)⟩
    obtain ⟨_,_,cols,_⟩ := ReturnPair.age_columns ν i k
    rw [cols,Finset.mem_Icc] at old
    have live : b ∈ free ν i k := by
      rw [cols,Finset.mem_Icc]
      exact ⟨old.1.trans ab,bk⟩
    exact (free_iff.mp live).2 ⟨h,hk,le,rest⟩
  · intro h
    obtain ⟨b,full⟩ := h.exists
    refine ⟨b,(permanent_mark ν i b).mp ⟨b,(never_exits ν i b).mpr ?_⟩⟩
    intro k paid
    obtain ⟨t,⟨_,before,after⟩,_⟩ := owner paid
    rw [duration_exit (exits_iff.mpr ⟨before,after⟩)] at full
    exact (sub_lt_self _ (radius_positive _)).ne full

variable {g : GaugeGroup} {s : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
    {F : ℕ → ℝ → ℝ} {S : Row g s m o hm F} {A : History.Family g s}
    {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record A W S row base rows)

theorem sameStart (k : ℕ) :
    (∃ d, ∀ r, ((Waiting.ATG.geometry K.law k d).capacity r).det = 0) ↔
    ∃ d, ∀ r, ((Waiting.ATG.geometry K.law 0 d).capacity r).det = 0 := by
  rw [lasting_suffix,lasting_suffix]
  have shift := Horizon.shift_duration K k
  have move :
      (∀ᶠ b in atTop, duration K.law 0 b = radius (0+b)) ↔
      (∀ᶠ b in atTop, duration K.law 0 (b+k) = radius (0+(b+k))) := by
    conv => lhs; rw [← map_add_atTop_eq_nat k, eventually_map]
  rw [move]
  apply eventually_congr
  filter_upwards [shift] with b eq
  change duration K.law 0 (b+k) = duration K.law k b at eq
  rw [eq,Nat.zero_add,Nat.add_comm b k]

theorem lastExit (ν : History.Law) (i : ℕ)
    (h : ∀ᶠ b in atTop, duration ν i b = radius (i+b)) :
    ∃ T, ∀ k ≥ T, exits ν i k = ∅ := by
  obtain ⟨b,full⟩ := eventually_atTop.mp h
  let edge (j : ℕ) := if existsExit : ∃ t, j ∈ exits ν i t then Nat.find existsExit else 0
  refine ⟨(Finset.range b).sup edge + 1,fun k hk => Finset.eq_empty_of_forall_notMem ?_⟩
  intro j hit
  by_cases late : b ≤ j
  · have eq := full j late
    rw [duration_exit hit] at eq
    exact (sub_lt_self _ (radius_positive _)).ne eq
  · have early : edge j < k := (Finset.le_sup (f := edge)
      (Finset.mem_range.mpr (lt_of_not_ge late))).trans_lt hk
    have first : j ∈ exits ν i (edge j) := by
      have ex : ∃ t, j ∈ exits ν i t := ⟨k,hit⟩
      rw [show edge j = Nat.find ex from dif_pos ex]
      exact Nat.find_spec ex
    exact Finset.disjoint_left.mp (disjoint_exits ν i early.ne) first hit
end Start

section Physical
open SpaceTime SpaceTime.Connected SpaceTime.Source

/-- Recover both the state and the norm of every physical superposition
from the vacuum and the single smeared trace readings. -/
def probeValues {H : HilbertSpace} {T : TranslationAction H} (P : Probe T)
    (v : H.carrier) : (Source.Index →₀ ℂ) →ₗ[ℂ] ℂ :=
  (innerSL ℂ v).toLinearMap.comp (Finsupp.linearCombination ℂ (sample P))

theorem probeClosure {H : HilbertSpace} {T : TranslationAction H} (P : Probe T)
    (v w : H.carrier) (c : ℂ) :
    let F := probeValues P v + star c • probeValues P w
    IsLUB (readings (H := H) (sample P) F) ‖v + c • w‖ ∧
      recover (H := H) (sample P) F = v + c • w ∧
      ∀ z, ⟪v + c • w,Finsupp.linearCombination ℂ (sample P) z⟫_ℂ = F z := by
  intro F
  have exactValue (z) : ⟪v + c • w,Finsupp.linearCombination ℂ (sample P) z⟫_ℂ = F z := by
    rw [inner_add_left,inner_smul_left]
    rfl
  have read (j) : F (Finsupp.single j 1) = ⟪v + c • w,sample P j⟫_ℂ := by
    rw [← exactValue,Finsupp.linearCombination_single,one_smul]
  have lub := Saturated.attained (P := P) (v+c • w) F read
  exact ⟨lub,recover_unique (H := H) (sample_dense P) (fun j =>
    (recover_at (sample_dense P) lub j).trans (read j)),exactValue⟩

variable {g : GaugeGroup} {s : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
    {F : ℕ → ℝ → ℝ} {S : Row g s m o hm F} {A : History.Family g s}
    {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
    {K : Record (allWords (grid g s) A) W S row base rows}

def NativeClosure (B : Action (grid g s) A K) (Q : Translation B)
    (simple : g.IsSimple) (hs : 0 < s) :=
  let R := SpaceTime.translations (SpaceTime.native B Q)
  let P := probeData B Q simple hs
  ‖P.vacuum‖ = 1 ∧
  (∀ x, (∀ p, (dynamics R).operator p x = x) → ∃ c : ℂ, c • P.vacuum = x) ∧
  (Frequency.joint (dynamics R)).projection (YangMills.time ⁻¹' Set.Iio 0) = 0 ∧
  DenseRange (Finsupp.linearCombination ℂ (sample P)) ∧
  (∀ f, ⟪P.vacuum,P.single f⟫_ℂ = 0) ∧
  (∀ f, Continuous (fun h => P.single (Foundations.Substitutions.YangMills.Spectral.testMove h f))) ∧
  ∀ v w : (space R).carrier, ∀ c : ℂ,
    let G := probeValues P v + star c • probeValues P w
    IsLUB (readings (H := space R) (sample P) G) ‖v+c • w‖ ∧
      recover (H := space R) (sample P) G = v+c • w ∧
      ∀ z, ⟪v+c • w,Finsupp.linearCombination ℂ (sample P) z⟫_ℂ = G z

theorem nativeClosure (B : Action (grid g s) A K) (Q : Translation B)
    (simple : g.IsSimple) (hs : 0 < s) : NativeClosure B Q simple hs := by
  unfold NativeClosure
  intro R P
  exact ⟨unit_norm R,Connected.unique R,Frequency.no_negative B Q hs,sample_dense P,
    P.centered,continuous_letter B Q simple hs,probeClosure P⟩
end Physical

namespace Fine
open NativePisotInterface.Singular.Past.Wilson.Orbit.Cells.Refinement
variable (g : GaugeGroup) (s : ℝ)

/-- An index fixes the arity, mesh and volume. The entries retain every site
and every label of the original family. -/
abbrev Grid := ℕ × ℕ × ℕ
abbrev Values (z : Grid) :=
  (Fin z.1 → Bands.Token) → Sites g s z.2.1 z.2.2 z.1 → ℂ

abbrev ConfigStream (g : GaugeGroup) :=
  NativePisotInterface.Singular.Past.Wilson.Orbit.Cells.Refinement.Field g

def population {n : ℕ} (w : stdSimplex ℝ (Fin n)) (V : Fin n → ConfigStream g)
    (z : Grid) : FiniteRow g s z.2.1 z.2.2 n :=
  ⟨w,fun b => restrict g s z.2.1 z.2.2 (V b)⟩

/-- Only finite sums, products, the UV cell maximum and the original
trace coefficient are used to evaluate the entire retained row. -/
def evaluate {n : ℕ} (w : stdSimplex ℝ (Fin n)) (V : Fin n → ConfigStream g)
    (z : Grid) : Values g s z :=
  fun v x => (∏ i, FiniteRow.original (traceNormalization g s z.2.1) (v i)) *
    (population g s w V z).word 1 v x

theorem evaluate_word {n : ℕ} (w : stdSimplex ℝ (Fin n)) (V : Fin n → ConfigStream g)
    (z : Grid) (v : Fin z.1 → Bands.Token) (x : Sites g s z.2.1 z.2.2 z.1) :
    evaluate g s w V z v x =
      (population g s w V z).word (traceNormalization g s z.2.1) v x :=
  ((population g s w V z).factor_word _ v x).symm

/-- The finite tests identifying a population with the native source.
They are taken on the same field configurations as every word. -/
def recordsUV {n : ℕ} (w : stdSimplex ℝ (Fin n)) (V : Fin n → ConfigStream g) (z : Grid) :=
  let R := population g s w V z
  R.partition = wilsonPartition (ravelLattice g s z.2.1 z.2.2)
    ((ravelWilsonFamily g s).beta z.2.1 z.2.2) (ravelWilsonFamily g s).haar ∧
  R.center = sliceMean (nativeLaw g s z.2.1 z.2.2) ∧
  ∀ k ∈ UVCells.slots z.2.1, R.pair (2*k+1) = CloverNative.raw g s z.2.1 z.2.2 (2*k+1)

def agrees {n : ℕ} (w : stdSimplex ℝ (Fin n)) (V : Fin n → ConfigStream g) (z : Grid) :=
  recordsUV g s w V z ∧
  ∀ a : Letters z.1, ∀ x : Sites g s z.2.1 z.2.2 z.1,
    evaluate g s w V z (basis ∘ a) x =
      (family g s).finiteMoment z.2.1 z.2.2 (basis ∘ a) x

theorem evaluate_eq (hs : 0 < s) {n : ℕ} {w : stdSimplex ℝ (Fin n)} {V : Fin n → ConfigStream g}
    (z : Grid) (data : recordsUV g s w V z) (v : Fin z.1 → Bands.Token)
    (x : Sites g s z.2.1 z.2.2 z.1) :
    evaluate g s w V z v x =
      ∑ b, ((w.val b * Orbit.Cells.Refinement.density g s z.2.1 z.2.2 (V b) : ℝ) : ℂ) *
        ∏ j, (family g s).insertion z.2.1 z.2.2 (v j) (x j)
          (restrict g s z.2.1 z.2.2 (V b)) := by
  let R := population g s w V z
  have amp : R.amplitude = CloverNative.scale g s z.2.1 z.2.2 := by
    rw [FiniteRow.amplitude,UVCells.peak_congr data.2.2]
    rfl
  rw [evaluate_word,FiniteRow.word]
  refine Finset.sum_congr rfl fun b _ => ?_
  have wt : R.mass b = w.val b * Orbit.Cells.Refinement.density g s z.2.1 z.2.2 (V b) := by
    rw [FiniteRow.mass,data.1,Orbit.Cells.Refinement.density,← mul_div_assoc]
    rfl
  refine congrArg₂ (· * ·) (congrArg Complex.ofReal wt) (Finset.prod_congr rfl fun i _ => ?_)
  change R.insert _ (v i) (x i) b = _
  rcases hv : v i with ((a|c)|c)
  · cases a with
    | plaquette => rfl
    | zeroInDegree => rfl
    | trace => rw [FiniteRow.insert,data.2.1]; rfl
  · rw [FiniteRow.insert,data.2.1]
    rfl
  · rw [FiniteRow.insert,amp,data.2.1,← factor_at g s hs.le]
    simp only [family,cloverFamily,Complex.ofReal_mul,mul_assoc]
    exact mul_left_comm _ _ _

abbrev RowsAt (k : ℕ) := ∀ j : Fin (k+1), Values g s (gridIndex.symm j.val)

/-- The UV slots and the finite word basis use one population. The quadrature is shared within a cut. -/
abbrev Level (k : ℕ) := {rows : RowsAt g s k //
  ∃ n, ∃ w : stdSimplex ℝ (Fin n), ∃ V : Fin n → NativePisotInterface.Singular.Past.Wilson.Orbit.Cells.Refinement.Field g,
    ∀ j : Fin (k+1), agrees g s w V (gridIndex.symm j.val) ∧
      rows j = evaluate g s w V (gridIndex.symm j.val)}

def forgetGrid (k : ℕ) (a : Level g s (k+1)) : Level g s k := by
  refine ⟨fun j => a.val j.castSucc,?_⟩
  obtain ⟨n,w,V,h⟩ := a.property
  exact ⟨n,w,V,fun j => h j.castSucc⟩

theorem populated (hs : 0 < s) (k : ℕ) : Nonempty (Level g s k) := by
  let idx := fun j : Fin (k+1) => gridIndex.symm j.val
  let m := fun j => (idx j).2.1
  let o := fun j => (idx j).2.2
  let I := fun j => Letters (idx j).1 × Sites g s (m j) (o j) (idx j).1
  let J := fun j => Option (↥(UVCells.slots (m j))) ⊕ I j
  let μ := fun j => sliceMean (nativeLaw g s (m j) (o j))
  let F (j) (U : Configuration g (ravelLattice g s (m j) (o j))) : J j → ℂ
    | .inl none => (cloverEnergy 0 U : ℂ)
    | .inl (some h) => (((cloverEnergy 0 U - μ j) *
        (cloverEnergy (tsite _ (2*h.val+1)) U - μ j) : ℝ) : ℂ)
    | .inr q => ∏ i, (family g s).insertion (m j) (o j) (basis (q.1 i)) (q.2 i) U
  have cont (j) : Continuous (F j) := by
    apply continuous_pi
    rintro ((_ | h) | q)
    · exact Complex.continuous_ofReal.comp (clover_cont _)
    · exact Complex.continuous_ofReal.comp
        (((clover_cont _).sub continuous_const).mul ((clover_cont _).sub continuous_const))
    · exact continuous_finsetProd _ fun i _ =>
        (regular g hs).continuous (m j) (o j) (basis (q.1 i)) (q.2 i)
  obtain ⟨n,w,V,data⟩ := together g s m o J F cont
  refine ⟨⟨fun j => evaluate g s w V (idx j),n,w,V,fun j => ?_⟩⟩
  let R := population g s w V (idx j)
  obtain ⟨mass,test⟩ := data j
  have z : R.partition = wilsonPartition (ravelLattice g s (m j) (o j))
      ((ravelWilsonFamily g s).beta (m j) (o j)) (ravelWilsonFamily g s).haar := by
    let : IsProbabilityMeasure (ravelWilsonFamily g s).haar := (ravelWilsonFamily g s).probability
    simp only [Orbit.Cells.Refinement.density,← mul_div_assoc,← Finset.sum_div] at mass
    exact ((div_eq_iff (wilsonPartition_pos _ _ _).ne').mp mass).trans (one_mul _)
  have wt (b) : R.mass b = w.val b * Orbit.Cells.Refinement.density g s (m j) (o j) (V b) := by
    rw [FiniteRow.mass,z,Orbit.Cells.Refinement.density,← mul_div_assoc]
    rfl
  have mean : R.center = μ j := by
    have eq := test (.inl none)
    simp only [F,integral_complex_ofReal,native_mean,Complex.ofReal_mul] at eq
    apply Complex.ofReal_injective
    rw [FiniteRow.center,Complex.ofReal_sum]
    simp only [wt,Complex.ofReal_mul]
    exact eq.symm
  have recUV : recordsUV g s w V (idx j) := by
    refine ⟨z,mean,fun h hh => ?_⟩
    have eq := test (.inl (some ⟨h,hh⟩))
    simp only [F,integral_complex_ofReal] at eq
    apply Complex.ofReal_injective
    change (R.pair (2*h+1) : ℂ) = _
    rw [FiniteRow.pair,mean,Complex.ofReal_sum]
    simp only [wt,Complex.ofReal_mul]
    simp only [Complex.ofReal_mul] at eq
    exact eq.symm
  refine ⟨⟨recUV,fun a x => ?_⟩,rfl⟩
  rw [evaluate_eq g s hs _ recUV]
  exact (test (.inr (a,x))).symm

theorem exactValues (hs : 0 < s) {n : ℕ} {w : stdSimplex ℝ (Fin n)} {V : Fin n → NativePisotInterface.Singular.Past.Wilson.Orbit.Cells.Refinement.Field g}
    (z : Grid) (h : agrees g s w V z) (v : Fin z.1 → Bands.Token)
    (x : Sites g s z.2.1 z.2.2 z.1) :
    evaluate g s w V z v x = (family g s).finiteMoment z.2.1 z.2.2 v x := by
  let U := fun b => restrict g s z.2.1 z.2.2 (V b)
  have products (b : Fin n) :
      (∏ i, (family g s).insertion z.2.1 z.2.2 (v i) (x i) (U b)) =
        ∑ a : Letters z.1, Bands.weight v a *
          ∏ i, (family g s).insertion z.2.1 z.2.2 (basis (a i)) (x i) (U b) := by
    calc
      _ = ∏ i, ∑ l, coeff (v i) l * (family g s).insertion z.2.1 z.2.2 (basis l) (x i) (U b) :=
        Finset.prod_congr rfl fun _ _ => Bands.expand s _ _ _ _ _
      _ = _ := by
        rw [Fintype.prod_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
  rw [Bands.expand_moment (g := g) hs]
  simp_rw [← h.2]
  simp_rw [evaluate_eq g s hs z h.1]
  unfold U at products
  simp_rw [products,Finset.mul_sum,Function.comp_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem level_exact (hs : 0 < s) {k} (a : Level g s k) (j : Fin (k+1)) :
    let z := gridIndex.symm j.val
    ∀ v x, a.val j v x = (family g s).finiteMoment z.2.1 z.2.2 v x := by
  obtain ⟨_,w,V,h⟩ := a.property
  intro z v x
  rw [(h j).2]
  exact exactValues g s hs z (h j).1 v x

/-- One finite population per prefix. Even when the next prefix chooses
new configurations, the partition, center, UV table and all signed word
entries at every retained grid agree. -/
theorem finite_prefix (k : ℕ) (a : Level g s k) :
    ∃ n, ∃ w : stdSimplex ℝ (Fin n), ∃ V : Fin n → ConfigStream g,
      ∀ j : Fin (k+1), let z := gridIndex.symm j.val
        let R := population g s w V z
        recordsUV g s w V z ∧
        R.amplitude = CloverNative.scale g s z.2.1 z.2.2 ∧
        (∀ v x, a.val j v x = R.word (traceNormalization g s z.2.1) v x) ∧
        (∀ i : Fin (k+1), ∀ b, let y := gridIndex.symm i.val
          let T := population g s w V y
          R.mass b * R.partition *
            Real.exp (-(ravelWilsonFamily g s).beta y.2.1 y.2.2 * wilsonEnergy (T.field b)) =
          T.mass b * T.partition *
            Real.exp (-(ravelWilsonFamily g s).beta z.2.1 z.2.2 * wilsonEnergy (R.field b))) := by
  obtain ⟨n,w,V,h⟩ := a.property
  refine ⟨n,w,V,fun j => ?_⟩
  intro z R
  obtain ⟨⟨recUV,_⟩,val⟩ := h j
  refine ⟨recUV,?_,fun v x => ?_,?_⟩
  · rw [FiniteRow.amplitude,UVCells.peak_congr recUV.2.2]
    rfl
  · exact (congrFun (congrFun val v) x).trans (evaluate_word g s w V z v x)
  · intro i b y T
    rw [FiniteRow.mass,FiniteRow.mass,div_mul_cancel₀ _ R.partition_pos.ne',
      div_mul_cancel₀ _ T.partition_pos.ne',FiniteRow.charge,FiniteRow.charge]
    exact mul_right_comm _ _ _

theorem uniqueLevel (hs : 0 < s) (k : ℕ) : Subsingleton (Level g s k) := by
  constructor
  intro a b
  apply Subtype.ext
  funext j v x
  exact (level_exact g s hs a j v x).trans (level_exact g s hs b j v x).symm

theorem survive (hs : 0 < s) :
    ∃! b : Thread (forgetGrid g s), ∀ k j,
      let z := gridIndex.symm (j : Fin (k+1)).val
      ∀ v x, (b.val k).val j v x = (family g s).finiteMoment z.2.1 z.2.2 v x := by
  let : ∀ k, Nonempty (Level g s k) := populated g s hs
  let : ∀ k, Finite (Level g s k) := fun k =>
    Finite.of_injective (fun _ => ()) (fun _ _ _ => (uniqueLevel g s hs k).elim _ _)
  obtain ⟨⟨a,ha⟩,_,_,_,_⟩ := finite_compatibilist_survival.{0,0} (forgetGrid g s)
  exact ⟨⟨a,ha⟩,fun k => level_exact g s hs (a k),
    fun b _ => Subtype.ext (funext fun k => (uniqueLevel g s hs k).elim _ _)⟩


/-- Number of rows through the first occurrence of (d,N,p), inclusive. -/
def rowsNeeded (d N p : ℕ) := Nat.pair d (Nat.pair N p) + 1

theorem contains_iff (d N p k : ℕ) :
    (∃! j : Fin (k+1), gridIndex.symm j.val = (d,N,p)) ↔ rowsNeeded d N p ≤ k+1 := by
  change _ ↔ gridIndex (d,N,p) + 1 ≤ k+1
  constructor
  · rintro ⟨j,h,_⟩
    rw [← h,Equiv.apply_symm_apply]
    exact j.isLt
  · intro h
    refine ⟨⟨gridIndex (d,N,p),h⟩,gridIndex.symm_apply_apply _,?_⟩
    intro j eq
    apply Fin.ext
    exact gridIndex.symm.injective (eq.trans (gridIndex.symm_apply_apply _).symm)

theorem block_iff (D M P k : ℕ) :
    (∀ d ≤ D, ∀ N ≤ M, ∀ p ≤ P, ∃! j : Fin (k+1), gridIndex.symm j.val = (d,N,p)) ↔
      rowsNeeded D M P ≤ k+1 := by
  constructor
  · intro all
    exact (contains_iff D M P k).mp (all D le_rfl M le_rfl P le_rfl)
  · intro fit d hd N hN p hp
    have mono (a b c e : ℕ) (ac : a ≤ c) (be : b ≤ e) : Nat.pair a b ≤ Nat.pair c e := by
      have l : StrictMono (fun x => Nat.pair x b) := fun _ _ => Nat.pair_lt_pair_left b
      have r : StrictMono (Nat.pair c) := fun _ _ => Nat.pair_lt_pair_right c
      exact (l.monotone ac).trans (r.monotone be)
    apply (contains_iff d N p k).mpr
    exact (Nat.succ_le_succ (mono _ _ _ _ hd (mono _ _ _ _ hN hp))).trans fit

/-- Every finite table extends, and projecting any later table gives it
back. This includes the first table containing the requested entry. -/
theorem noDelay (hs : 0 < s) (k : ℕ) (a : Level g s k) :
    (∃! b : Thread (forgetGrid g s), b.val k = a) ∧
    ∀ r (c : Level g s (k+r)), project (forgetGrid g s) (Nat.le_add_right k r) c = a := by
  let : ∀ n, Nonempty (Level g s n) := populated g s hs
  let : ∀ n, Finite (Level g s n) := fun n =>
    Finite.of_injective (fun _ => ()) (fun _ _ _ => (uniqueLevel g s hs n).elim _ _)
  obtain ⟨⟨w,hw⟩,extend,stable,_,_⟩ := finite_compatibilist_survival.{0,0} (forgetGrid g s)
  have fixed (r : ℕ) (c : Level g s (k+r)) :
      project (forgetGrid g s) (Nat.le_add_right k r) c = a := (uniqueLevel g s hs k).elim _ _
  obtain ⟨d,image⟩ := stable k
  have mem : a ∈ stableImage (forgetGrid g s) k := by
    rw [← image d le_rfl]
    exact ⟨w (k+d),fixed d _⟩
  obtain ⟨b,hb⟩ := (extend k a).mpr mem
  exact ⟨⟨b,hb,fun c _ => Subtype.ext (funext fun j => (uniqueLevel g s hs j).elim _ _)⟩,fixed⟩

def moments (z : Grid) : Values g s z :=
  fun v x => (family g s).finiteMoment z.2.1 z.2.2 v x

def read (b : Thread (forgetGrid g s)) (z : Grid) : Values g s z :=
  (congrArg (Values g s) (gridIndex.symm_apply_apply z)).mp
    ((b.val (gridIndex z)).val (Fin.last (gridIndex z)))

theorem read_eq (hs : 0 < s) (b : Thread (forgetGrid g s)) (z : Grid) :
    read g s b z = moments g s z := by
  have atLast : (b.val (gridIndex z)).val (Fin.last (gridIndex z)) =
      moments g s (gridIndex.symm (gridIndex z)) :=
    funext fun v => funext fun x => level_exact g s hs _ _ v x
  have transport (a c : Grid) (e : a = c) :
      (congrArg (Values g s) e).mp (moments g s a) = moments g s c := by
    subst c
    rfl
  rw [read,atLast]
  exact transport _ _ (gridIndex.symm_apply_apply z)

def smear (b : Thread (forgetGrid g s)) (N p : ℕ) {d : ℕ}
    (v : Fin d → Bands.Token) (t : WilsonFamily.SeparatedTest d) :=
  ((family g s).mesh N : ℂ) ^ (4*d) *
    ∑ z : Sites g s N p d, t (locate (family g s) N p z) * read g s b (d,N,p) v z

theorem readSmear (hs : 0 < s) (b : Thread (forgetGrid g s)) (N p : ℕ) {d : ℕ}
    (v : Fin d → Bands.Token) (t : WilsonFamily.SeparatedTest d) :
    smear g s b N p v t = (family g s).smear N p v t := by
  rw [smear,read_eq g s hs]
  rfl

/-- Transport from any earlier grid uses the same field and exact density
ratio for every factor in the word. -/
theorem transported (hs : 0 < s) (b : Thread (forgetGrid g s)) (M q N p : ℕ)
    {d : ℕ} (v : Fin d → Bands.Token) (x : Sites g s N p d) :
    read g s b (d,N,p) v x =
      ∫ V, (jointWeight g s M q V : ℂ) * ((step g s M q N p V : ℂ) *
        ∏ j, (family g s).insertion N p (v j) (x j) (restrict g s N p V)) ∂prior g s := by
  let F := fun U : Configuration g (ravelLattice g s N p) =>
    ∏ j, (family g s).insertion N p (v j) (x j) U
  have cont : Continuous F := continuous_finsetProd _ fun j _ =>
    (regular g hs).continuous N p (v j) (x j)
  rw [read_eq g s hs]
  refine (pull g s N p F cont).trans ?_
  apply integral_congr_ae
  filter_upwards with V
  rw [jointWeight_eq,← mul_assoc,← Complex.ofReal_mul,carry]

/-- All arities and both slot orders read the unmodified Wilson family.
The centered observables use the same prior with spatial and temporal
contributions combined before integration. -/
def FullReadings (b : Thread (forgetGrid g s)) :=
  ∀ (N p d : ℕ) (v : Fin d → Bands.Token) (t : WilsonFamily.SeparatedTest d),
    smear g s b N p v t = (family g s).smear N p v t ∧
    (∀ M q (x : Sites g s N p d), read g s b (d,N,p) v x =
      ∫ V, (jointWeight g s M q V : ℂ) * ((step g s M q N p V : ℂ) *
        ∏ j, (family g s).insertion N p (v j) (x j) (restrict g s N p V)) ∂prior g s) ∧
    ∀ J : Type, ∀ inst : Fintype J, ∀ e : J ≃ Fin d,
      @slotSmear g (family g s) N p d J inst e v t = smear g s b N p v t ∧
      (∫ V, @Orbit.Cells.Refinement.combined d J inst g s N p e v t V ∂prior g s) =
        smear g s b N p (Orbit.center ∘ v) t

set_option maxHeartbeats 600000 in
theorem fullReadings (hs : 0 < s) : ∃! b : Thread (forgetGrid g s), FullReadings g s b := by
  obtain ⟨b,_,unique⟩ := survive g s hs
  refine ⟨b,?_,fun c _ => unique c (fun k => level_exact g s hs (c.val k))⟩
  intro N p d v t
  refine ⟨readSmear g s hs b N p v t,fun M q => transported g s hs b M q N p v,?_⟩
  intro J inst e
  refine ⟨(smear_exact (family g s) N p e v t).trans (readSmear g s hs b N p v t).symm,?_⟩
  rw [readSmear g s hs]
  exact Orbit.Cells.Refinement.combined_integral (g := g) hs N p e v t
def axialReading (b : Thread (forgetGrid g s)) (c : ℝ) (N p k : ℕ) :=
  (read g s b (2,N,p) (CloverNative.labels c) ![tsite (ravelLattice g s N p) k,0]).re

/-- A level numbered k has k+1 entries. A grid first appears at its
pairing index, independently of its labels, test and displacement. -/
def entry {k : ℕ} (a : Level g s k) (z : Grid) (present : gridIndex z ≤ k) :
    Values g s z :=
  (congrArg (Values g s) (gridIndex.symm_apply_apply z)).mp
    (a.val ⟨gridIndex z,Nat.lt_succ_of_le present⟩)

theorem entry_exact (hs : 0 < s) {k : ℕ} (a : Level g s k) (z : Grid)
    (present : gridIndex z ≤ k) : entry g s a z present = moments g s z := by
  let j : Fin (k+1) := ⟨gridIndex z,Nat.lt_succ_of_le present⟩
  have value : a.val j = moments g s (gridIndex.symm (gridIndex z)) :=
    funext fun v => funext fun x => level_exact g s hs a j v x
  have transport (u v : Grid) (e : u = v) :
      (congrArg (Values g s) e).mp (moments g s u) = moments g s v := by
    subst v
    rfl
  unfold entry
  rw [show a.val ⟨gridIndex z,Nat.lt_succ_of_le present⟩ = _ from value]
  exact transport _ _ (gridIndex.symm_apply_apply z)

theorem factor_exact (hs : 0 ≤ s) (N p : ℕ) :
    CloverNative.factor g s N p * traceNormalization g s N = CloverNative.scale g s N p :=
  CloverNative.factor_at g s hs N p

theorem raw_axial (hs : 0 ≤ s) (N p k : ℕ) (c : ℝ) :
    CloverNative.axial g s c N p k = moment g s c N p k := by
  rw [moment_read,CloverNative.axial_at g s hs]

theorem axial_table (hs : 0 < s) (N p extra : ℕ)
    (a : Level g s (gridIndex (2,N,p) + extra)) (j : ℕ) (c : ℝ) :
    (entry g s a (2,N,p) (Nat.le_add_right _ extra) (CloverNative.labels c)
      ![tsite (ravelLattice g s N p) j,0]).re = moment g s c N p j := by
  rw [entry_exact g s hs]
  exact raw_axial g s hs.le N p j c

theorem axial_read (hs : 0 < s) (b : Thread (forgetGrid g s)) (N p k : ℕ) (c : ℝ) :
    axialReading g s b c N p k = moment g s c N p k := by
  rw [axialReading,read_eq g s hs]
  exact raw_axial g s hs.le N p k c

def samplePair (b : Thread (forgetGrid g s)) (c : ℝ) (m o : ℕ → ℕ)
    (z : ℕ × ℕ) (j l : ℕ) :=
  axialReading g s b c (m z.2) (o z.1)
    (oddAddress (m z.2) (probes j).val + oddAddress (m z.2) (probes l).val + 2)

def reserve (b : Thread (forgetGrid g s)) (m o : ℕ → ℕ) (h : ℕ) (z : ℕ × ℕ) :=
  (1 + samplePair g s b 1 m o z h h)⁻¹ / zoomWeight (radius h)

def reflected (b : Thread (forgetGrid g s)) (T U : History.Track g s) (N p : ℕ) :=
  read g s b (T.arity + U.arity,N,p) (fun _ => .inr 1)
    (CloverNative.join (CloverNative.advance (T.sites N p) 1) (U.sites N p))

theorem reflected_exact (hs : 0 < s) (b : Thread (forgetGrid g s))
    (T U : History.Track g s) (N p : ℕ) :
    reflected g s b T U N p = Repoint.cross T U N p := by
  rw [reflected,read_eq g s hs]
  rfl

def gridGram (history : Thread (forgetGrid g s)) (f h : ℕ →₀ ℂ) (N P : ℕ) :=
  let idx := (grid g s).index
  ∑ a : ↥f.support, ∑ b : ↥h.support, star (f a.val) * h b.val *
    reflected g s history (moved ((grid g s).frame (idx a.val).1) (idx a.val).2)
      (moved ((grid g s).frame (idx b.val).1) (idx b.val).2) N P

theorem gridGram_exact (hs : 0 < s) (history : Thread (forgetGrid g s))
    (f h : ℕ →₀ ℂ) (N p : ℕ) :
    gridGram g s history f h N p = meshGram g s f h N p := by
  simp only [gridGram,reflected_exact g s hs,meshGram]

/-- All intervening signed changes are read on the same field history.
The word, test, mesh, volume and arity can change at every step. -/
theorem changes (hs : 0 < s) (history : Thread (forgetGrid g s))
    (ν : History.Law) (i H : ℕ) (m o d : ℕ → ℕ) (v : ∀ j, Fin (d j) → Bands.Token)
    (t : ∀ j, WilsonFamily.SeparatedTest (d j)) :
    let readAt := fun j => smear g s history (m j) (o j) (v j) (t j)
    let diff := fun j => readAt (j+1) - readAt j
    (∑ j ∈ free ν i H, diff j) +
        (∑ k ∈ Finset.range H, ∑ j ∈ ReCut.exits ν i k, diff j) =
      (family g s).smear (m (H+1)) (o (H+1)) (v (H+1)) (t (H+1)) -
        (family g s).smear (m 0) (o 0) (v 0) (t 0) := by
  intro readAt diff
  rw [Population.all_births]
  exact (Finset.sum_range_sub readAt (H+1)).trans
    (congrArg₂ (· - ·) (readSmear g s hs history _ _ _ _) (readSmear g s hs history _ _ _ _))
/-- Evaluate the complete test on the table containing the grid, with any
number of further rows. This keeps the whole product inside the moment. -/
def tableSmear (b : Thread (forgetGrid g s)) (N p : ℕ) {d : ℕ}
    (v : Fin d → Bands.Token) (t : WilsonFamily.SeparatedTest d) (extra : ℕ) :=
  ((family g s).mesh N : ℂ) ^ (4*d) *
    ∑ z : Sites g s N p d, t (locate (family g s) N p z) *
      entry g s (b.val (gridIndex (d,N,p) + extra)) (d,N,p)
        (Nat.le_add_right _ extra) v z

theorem table_value (hs : 0 < s) (b : Thread (forgetGrid g s)) (N p : ℕ) {d : ℕ}
    (v : Fin d → Bands.Token) (t : WilsonFamily.SeparatedTest d) :
    tableSmear g s b N p v t = fun _ => smear g s b N p v t := by
  funext extra
  rw [tableSmear,entry_exact g s hs,smear,read_eq g s hs]

/-- The table index can be eliminated by equality at the first row
containing the grid, simultaneously for all labels and all arities. -/
theorem table_limit (hs : 0 < s) (b : Thread (forgetGrid g s)) (N p : ℕ) {d : ℕ}
    (v : Fin d → Bands.Token) (t : WilsonFamily.SeparatedTest d) :
    Tendsto (tableSmear g s b N p v t) atTop (𝓝 ((family g s).smear N p v t)) := by
  rw [table_value g s hs,readSmear g s hs]
  exact tendsto_const_nhds

/-- Along each strictly increasing mesh sequence the very same history
carries a convergent one-insertion reading with arbitrarily late changes.
The choice of extra table rows can vary independently at each mesh. -/
theorem movingMesh (hs : 0 < s) (b : Thread (forgetGrid g s)) {m : ℕ → ℕ}
    (hm : StrictMono m) (p : ℕ) (f : Fin 1 → Directions) :
    let v := Orbit.center ∘ (basis ∘ (plaq ∘ f))
    ∃ t : WilsonFamily.SeparatedTest 1, (family g s).suitable p t ∧
      ∃ z : ℂ, ∀ extra : ℕ → ℕ,
        let value := fun j => tableSmear g s b (m j) p v t (extra j)
        Tendsto value atTop (𝓝 z) ∧ ∃ᶠ j in atTop, value j ≠ value (j+1) := by
  intro v
  obtain ⟨t,fit,changes⟩ := native_changes hm g hs f p
  obtain ⟨_,row,mesh,_⟩ := plaquette_orders hm g hs strictMono_id f t
  refine ⟨t,fit,row p,?_⟩
  intro extra value
  have same (j : ℕ) : value j =
      (Orbit.meshModel g s m hm).smear j p (basis ∘ (plaq ∘ f)) t := by
    unfold value
    rw [table_value g s hs, readSmear g s hs]
    rfl
  refine ⟨(mesh p fit).congr fun j => (same j).symm,?_⟩
  exact changes.mono fun j h eq => h ((same j).symm.trans (eq.trans (same (j+1))))

/-- The two original Wilson orders, with free choice of the number of
extra rows at every single mesh. The row is independent of this choice. -/
def Orders (b : Thread (forgetGrid g s)) (m o : ℕ → ℕ) {d : ℕ}
    (v : Fin d → Bands.Token) (t : WilsonFamily.SeparatedTest d) (value : ℂ) :=
  (∀ᶠ l in atTop, (family g s).suitable (o l) t) ∧
  ∃ row : ℕ → ℂ,
    (∀ p, (family g s).suitable p t → ∀ extra : ℕ → ℕ,
      Tendsto (fun j => tableSmear g s b (m j) p v t (extra j)) atTop (𝓝 (row p))) ∧
    Tendsto (fun l => row (o l)) atTop (𝓝 value)

def SelectedOrders (b : Thread (forgetGrid g s)) (m o : ℕ → ℕ) (D : Answers) :=
  (∀ d, d ≤ 2 → ∀ (v : Fin d → Bands.Token) (t : WilsonFamily.SeparatedTest d),
    Orders g s b m o (Orbit.center ∘ v) t
      (∫ x, t x * Wordwise.extend (Orbit.centeredAnswers D) v x)) ∧
  (∀ (v : Fin 2 → Bands.Token) (t : WilsonFamily.SeparatedTest 2),
    NoSlice v ∨ apartTime t ∨ Eighth t →
      Orders g s b m o v t (∫ x, t x * Wordwise.extend D v x)) ∧
  (∀ d (v : Fin d → Bands.Token) (t : WilsonFamily.SeparatedTest d),
    LocalWord g s v t →
      (∫ x, t x * Wordwise.extend D v x) =
        (∑ a, Bands.weight v a * bareValue g a) * (∫ x, t x) ∧
      Orders g s b m o v t ((∑ a, Bands.weight v a * bareValue g a) * (∫ x, t x))) ∧
  ∀ d (v : Fin d → Bands.Token) (t : WilsonFamily.SeparatedTest d),
    let J := Finset.univ.filter (fun a : Letters d => LocalPieces g s a t)
    (∀ a ∈ J, (∫ x, t x * D d a x) = 0) ∧
    ∀ p, (family g s).suitable p t → ∀ extra : ℕ → ℕ,
      Tendsto (fun j => tableSmear g s b (m j) p v t (extra j) -
        ∑ a ∈ Jᶜ, Bands.weight v a *
          tableSmear g s b (m j) p (basis ∘ a) t (extra j)) atTop (𝓝 0)

set_option maxHeartbeats 600000 in
theorem selectedOrders (simple : g.IsSimple) (hs : 0 < s)
    (b : Thread (forgetGrid g s)) {m o r : ℕ → ℕ} {hm : StrictMono m}
    {F : ℕ → ℝ → ℝ} (S : Row g s m o hm F) (hr : StrictMono r) :
    SelectedOrders g s b (m ∘ r) o S.answers := by
  have useRow {d : ℕ} {v : Fin d → Bands.Token} {t : WilsonFamily.SeparatedTest d}
      {G : Points d → ℂ} (data : ReadLimit g s m o v G t) :
      Orders g s b (m ∘ r) o v t (∫ x, t x * G x) := by
    obtain ⟨_,fit,row,mesh,outer⟩ := data
    refine ⟨fit,row,?_,outer⟩
    intro p hp extra
    apply ((mesh p hp).comp hr.tendsto_atTop).congr
    intro j
    rw [table_value g s hs,readSmear g s hs]
    rfl
  refine ⟨fun _ le v t => useRow (Orbit.low_words S le v t),
    fun v t ok => useRow (S.pairs v t ok),?_,?_⟩
  · intro d v t ok
    obtain ⟨orders,value⟩ := local_word S simple hs v ok
    exact ⟨value,value ▸ useRow orders⟩
  intro d v t J
  have localAt (a : Letters d) (ha : a ∈ J) : LocalPieces g s a t :=
    (Finset.mem_filter.mp ha).2
  refine ⟨fun a ha => pieces_selected S simple hs (localAt a ha),?_⟩
  intro p hp extra
  have base := remove_pieces simple hs v hp J localAt
  apply (base.comp (hm.comp hr).tendsto_atTop).congr
  intro j
  simp only [Function.comp_apply,table_value g s hs,readSmear g s hs,full]

/-- The moment of the two indexed words is the matrix entry of the
recording on that grid. No positivity of the trace normalization is used. -/
theorem reflected_record (hs : 0 < s) (b : Thread (forgetGrid g s))
    (T : History.Family g s) (N p : ℕ) (i j : ℕ) (hi : i+1 < N) (hj : j+1 < N)
    (left : CloverNative.Fits g s N p ((T i).sites N p))
    (right : CloverNative.Fits g s N p ((T j).sites N p)) :
    reflected g s b (T i) (T j) N p =
      (History.decode (History.wilson (History.source T) N p) (i+1) (j+1) : ℂ) := by
  let x := (T i).sites N p
  let y := (T j).sites N p
  let z := CloverNative.join (CloverNative.advance x 1) y
  have room : 3 ≤ (p+1)*(N+2) :=
    (Nat.add_le_add_right (lt_of_le_of_lt (Nat.zero_le _) hi) 2).trans
      (le_mul_of_one_le_left (Nat.zero_le _) (Nat.succ_pos _))
  have fieldValue : CloverNative.moment g s N p z =
      ((∫ U, CloverNative.field g s N p z U ∂CloverNative.law g s N p : ℝ) : ℂ) := by
    unfold CloverNative.moment WilsonFamily.finiteMoment
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with U
    unfold CloverNative.field
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    change (CloverNative.factor g s N p : ℂ) * (1 * ((traceNormalization g s N *
      (cloverEnergy (z l) U - sliceMean (CloverNative.law g s N p)) : ℝ) : ℂ)) = _
    rw [one_mul,← Complex.ofReal_mul,← mul_assoc,factor_exact g s hs.le]
  rw [reflected_exact g s hs,(History.records_wilson (History.source T) N p).read _ hi _ hj]
  change CloverNative.moment g s N p z = (CloverNative.plane g s N p
    (CloverNative.field g s N p (CloverNative.advance x 1))
    (CloverNative.field g s N p (CloverNative.advance y 1)) : ℂ)
  rw [fieldValue,plane_eq (field_cont _ _ _ _ _) (field_cont _ _ _ _ _)
    (field_local room left.next_inside) (field_local room right.next_inside)]
  exact congrArg Complex.ofReal (integral_congr_ae
    (Eventually.of_forall (field_join room _ right)))

/-- At every grid the scale vanishes or all probe sites lie in the plane.
The declaration requires no mesh cutoff. -/
theorem probe_fits (N p : ℕ) :
    CloverNative.scale g s N p = 0 ∨
      ∀ i, CloverNative.Fits g s N p ((axisTrack g s (probes i)).sites N p) := by
  rcases le_or_gt N 2 with small | room
  · left
    have noSlot : ¬ (UVCells.slots N).Nonempty := by
      rintro ⟨i,hi⟩
      have step := (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
      have radiusHalf : traceRadius < 1/2 := by
        have lower : (2:ℝ) < Real.exp 1 := by
          simpa only [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0)
        rw [traceRadius,Real.exp_neg,one_div,inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
        exact lower
      have n : (N:ℝ) ≤ 2 := by exact_mod_cast small
      have short : oddScale traceRadius N < 1 := by
        rw [oddScale,Nat.floor_lt (div_nonneg (mul_nonneg radius_pos.le (by positivity)) zero_le_two),Nat.cast_one]
        calc
          traceRadius * ((N:ℝ)+2) / 2 < 1/2 * ((N:ℝ)+2) / 2 :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_right radiusHalf
              (by positivity)) (by norm_num)
          _ ≤ 1/2 * ((2:ℝ)+2) / 2 := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add_left n 2) (by norm_num)) (by norm_num)
          _ = 1 := by norm_num
      exact short.not_ge step
    have z : CloverNative.envelope g s N p ≤ 0 :=
      le_of_not_gt fun h => noSlot (UVCells.nonempty h)
    rw [CloverNative.scale,Real.sqrt_eq_zero_of_nonpos z,inv_zero]
  right
  intro i
  let u := oddAddress N (probes i).val
  have maxTime : (probes i).val ≤ 1/2 := by
    have bound : radius i ≤ 1 := by
      simpa only [radius,Nat.cast_zero,zero_add,inv_one] using radius_anti (Nat.zero_le i)
    exact div_le_div_of_nonneg_right bound (by norm_num : (0:ℝ) ≤ 2)
  have inside : u ≤ N := by
    have e : (2:ℝ) < N := by exact_mod_cast room
    have bnd : (u : ℝ) < (N : ℝ)+1 := calc
      (u : ℝ) ≤ (probes i).val * ((N : ℝ)+2) + 1 :=
        (oddScale_bounds (probes i).property.le N).2
      _ ≤ 1/2 * ((N : ℝ)+2) + 1 := add_le_add_left
        (mul_le_mul_of_nonneg_right maxTime (by positivity)) _
      _ = ((N:ℝ)+4)/2 := by ring
      _ = ((N:ℝ)+2)/2 + 1 := by ring
      _ < (N:ℝ)+1 := by
        apply add_lt_add_left
        rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2),mul_two]
        exact add_lt_add_right e _
    exact Nat.le_of_lt_succ (by exact_mod_cast bnd)
  have total : N+2 ≤ (p+1)*(N+2) := le_mul_of_one_le_left (Nat.zero_le _) (Nat.succ_pos _)
  have upper := (Nat.add_le_add_right inside 2).trans total
  have valid : u < (ravelLattice g s N p).val := by
    rw [show (ravelLattice g s N p).val = _ from ravel_lattice_even (g := g) s N p]
    exact (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) upper).trans_le
      (le_mul_of_one_le_left (Nat.zero_le _) (by decide))
  intro a
  have single : a = (0 : Fin 1) := Subsingleton.elim _ _
  rw [single,probe_site,siteTime,tsite,Pi.single_eq_same,ZMod.val_natCast_of_lt valid]
  exact ⟨Nat.succ_pos _,upper⟩

/-- Read the same probe before and after recording it in the finite law. -/
theorem probe_record (hs : 0 < s) (b : Thread (forgetGrid g s))
    (A : History.Family g s) (N p i j : ℕ)
    (hi : 2*i+1 < N) (hj : 2*j+1 < N) :
    samplePair g s b 1 id id (p,N) i j =
      History.decode (History.wilson (History.source (sourceWords A)) N p) (2*i+1) (2*j+1) := by
  rcases probe_fits g s N p with zero | inside
  · have info := History.records_wilson (History.source (sourceWords A)) N p
    have vanishes : (History.source (sourceWords A) N p (2*i+1) :
        Configuration g (ravelLattice g s N p) → ℝ) = fun _ => 0 := by
      funext U
      change CloverNative.field g s N p
        (CloverNative.advance ((sourceWords A (2*i)).sites N p) 1) U = 0
      rw [sourceWords,Assembly.even,CloverNative.field]
      exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 1)) (by rw [zero,zero_mul])
    rw [info.read _ hi _ hj,History.kernel,vanishes]
    simp only [samplePair,id_eq,axial_read g s hs,moment_read,CloverNative.read,zero,
      zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,CloverNative.plane,
      planeBilinear,halfAmplitude,integral_zero]
  have fit (h) : CloverNative.Fits g s N p ((sourceWords A (2*h)).sites N p) := by
    rw [sourceWords,Assembly.even]
    exact inside h
  have decoded := reflected_record g s hs b (sourceWords A) N p (2*i) (2*j) hi hj (fit i) (fit j)
  rw [reflected_exact g s hs,sourceWords,Assembly.even,Assembly.even] at decoded
  let l := ravelLattice g s N p
  let u := oddAddress N (probes i).val
  let v := oddAddress N (probes j).val
  let W := ravelWilsonFamily g s
  have : IsProbabilityMeasure W.haar := W.probability
  have shift : tsite l (u+v+2) + reflSite (tsite l v) = tsite l u + tsite l 1 := by
    funext a
    by_cases ha : a = timeAxis
    · subst a
      simp only [Pi.add_apply,tsite,Pi.single_eq_same,reflSite_time]
      push_cast
      ring
    simp [Pi.add_apply,reflSite_space _ ha,tsite,ha]
  let x := (axisTrack g s (probes i)).sites N p
  let y := (axisTrack g s (probes j)).sites N p
  let z := CloverNative.join (CloverNative.advance x 1) y
  have pairEq : CloverNative.moment g s N p z =
      (CloverNative.pair g s N p (reflSite (y (0 : Fin 1))) (x (0 : Fin 1)+tsite l 1) : ℂ) := by
    change (family g s).finiteMoment N p (CloverNative.labels 1) z =
      (CloverNative.pair g s N p (z 1) (z 0) : ℂ)
    rw [weighted_moment,clover_moment]
    simp only [one_mul,← Complex.ofReal_mul,← Complex.ofReal_pow,cloverRead,CloverNative.pair]
    rw [← mul_assoc,← mul_pow,factor_exact g s hs.le]
  unfold x y at pairEq
  rw [probe_site,probe_site] at pairEq
  have swap := clover_pair_shift (β := W.beta N p) W.haar 0 (tsite l (u+v+2))
    (reflSite (tsite l v))
  rw [zero_add,shift] at swap
  change axialReading g s b 1 N p (u+v+2) = _
  rw [axial_read g s hs,moment_read,one_pow,one_mul]
  apply Complex.ofReal_injective
  exact (congrArg Complex.ofReal (congrArg (CloverNative.scale g s N p ^ 2 * ·) swap.symm)).trans
    (pairEq.symm.trans decoded)

/-- A missing index zeros the entire row and column of the finite recording. -/
theorem blank_entry (T : History.Schedule g s) (N p i j : ℕ)
    (missing : ¬ (i < N ∧ j < N)) :
    History.entry (History.wilson T N p) i j = 0 := by
  let W := ravelWilsonFamily g s
  have : IsProbabilityMeasure W.haar := W.probability
  let μ := History.prior W.haar (ravelLattice g s N p) ((p+1)*(N+2))
  let f := fun k => History.amplitude W.haar ((p+1)*(N+2)) (W.beta N p) (T N p k)
  change History.entry (History.observation μ f N) i j = 0
  rw [History.entry,History.observation,ProbabilityMeasure.toMeasure_map,integral_map
    (History.encode_cont μ f N).measurable.aemeasurable
    (History.product i j).continuous.aestronglyMeasurable]
  change (∫ x, History.coord μ f N i x * History.coord μ f N j x
    ∂(History.weighted μ f N : Measure (History.Plane g s N p))) = 0
  by_cases live : i < N
  · have gone : ¬ j < N := fun h => missing ⟨live,h⟩
    simp only [History.coord,if_neg gone,mul_zero,integral_zero]
  simp only [History.coord,if_neg live,zero_mul,integral_zero]

/-- The whole signed probe matrix computed from the same table, without
choosing a history family or a volume order. -/
def probeGram (b : Thread (forgetGrid g s)) (N p i j : ℕ) :=
  let u := samplePair g s b 1 id id (p,N)
  let w := fun h => Real.sqrt (History.budget (2*h+1) / (1 + u h h))
  if 2*i+1 < N ∧ 2*j+1 < N then w i * w j * u i j else 0

def recordedGram (ν : History.Law) (i j : ℕ) :=
  History.entry ν (2*i+1) (2*j+1)

theorem gram_value (hs : 0 < s) (b : Thread (forgetGrid g s))
    (A : History.Family g s) (N p : ℕ) :
    probeGram g s b N p =
      recordedGram (History.wilson (History.source (sourceWords A)) N p) := by
  let T := History.source (sourceWords A)
  let ν := History.wilson T N p
  let info := History.records_wilson T N p
  have diagonal (h : ℕ) (hh : 2*h+1 < N) :
      History.budget (2*h+1) / (1 + samplePair g s b 1 id id (p,N) h h) =
        History.slack ν (2*h+1) := by
    rw [probe_record g s hs b A N p h h hh hh,info.read _ hh _ hh]
    have nz : 1 + History.kernel T N p (2*h+1) (2*h+1) ≠ 0 := by
      intro e
      have law := info.balance hh
      rw [e,mul_zero] at law
      exact (History.budget_pos _).ne law
    exact (div_eq_iff nz).mpr (info.balance hh).symm
  funext i j
  unfold probeGram recordedGram
  dsimp only
  split
  · next both =>
    obtain ⟨hi,hj⟩ := both
    rw [diagonal i hi,diagonal j hj,probe_record g s hs b A N p i j hi hj,
      History.decode,mul_div_cancel₀ _ (mul_pos (Real.sqrt_pos.mpr (info.finite _ hi))
        (Real.sqrt_pos.mpr (info.finite _ hj))).ne']
  next missing => exact (blank_entry g s T N p _ _ missing).symm

/-- The mesh and volume limits of the signed matrix are taken on the
same record as the reserve. Every pair of indices is retained. -/
theorem gram_orders (hs : 0 < s) (b : Thread (forgetGrid g s))
    {m o r : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record A W S row base rows) (hr : StrictMono r) :
    (∀ p, Tendsto (fun j => probeGram g s b (m (r j)) p)
      atTop (𝓝 (recordedGram (row p)))) ∧
    Tendsto (fun l => recordedGram (row (o l))) atTop (𝓝 (recordedGram K.law)) ∧
    ∀ i j, Tendsto (fun l => History.decode (row (o l)) (2*i+1) (2*j+1))
      atTop (𝓝 (S.timeRead ((probes i).val+(probes j).val))) := by
  refine ⟨fun p => ?_,tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    History.entry_limit K.built.recorded.vol (2*i+1) (2*j+1),?_⟩
  · simp_rw [gram_value g s hs b A]
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      History.entry_limit ((K.built.recorded.mesh p).comp hr.tendsto_atTop) (2*i+1) (2*j+1)
  intro i j
  rw [← K.gram i j]
  exact History.decode_limit K.built.recorded.vol (live_slot K i) (live_slot K j)

/-- Each stored probe has exactly the remaining fraction of its budget.
The grid, probe and volume can vary together within the displayed range. -/
theorem reserve_value (hs : 0 < s) (b : Thread (forgetGrid g s))
    (A : History.Family g s) (N p h : ℕ) (stored : 2*h+1 < N) :
    reserve g s b id id h (p,N) =
      relativeReserve (History.wilson (History.source (sourceWords A)) N p) h := by
  let info := History.records_wilson (History.source (sourceWords A)) N p
  rw [reserve,probe_record g s hs b A N p h h stored stored,relativeReserve,
    reserveRatio,info.read _ stored _ stored,← info.balance stored]
  rw [div_eq_mul_inv _ (History.slack _ _ * _),mul_inv,← mul_assoc,
    mul_inv_cancel₀ (info.finite _ stored).ne',one_mul]

/-- Exact value at every probe, including coordinates beyond the recording.
An absent coordinate has zero recorded moment and its whole budget left. -/
theorem reserve_table (hs : 0 < s) (b : Thread (forgetGrid g s))
    (A : History.Family g s) (N p h : ℕ) :
    relativeReserve (History.wilson (History.source (sourceWords A)) N p) h =
      if 2*h+1 < N then reserve g s b id id h (p,N) else (zoomWeight (radius h))⁻¹ := by
  split
  · next stored => exact (reserve_value g s hs b A N p h stored).symm
  next missing =>
    have blank := blank_entry g s (History.source (sourceWords A)) N p (2*h+1) (2*h+1)
      (fun both => missing both.1)
    rw [relativeReserve,reserveRatio,History.slack,blank,sub_zero,
      div_self (History.budget_pos _).ne',one_div]

/-- Both orders for the whole reserve function in the product topology.
The mesh limit uses the recorded row at that volume, including volume zero. -/
theorem reserve_orders (hs : 0 < s) (b : Thread (forgetGrid g s))
    {m o r : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record A W S row base rows) (hr : StrictMono r) :
    (∀ p : ℕ, Tendsto (fun j h => reserve g s b (m ∘ r) id h (p,j))
      atTop (𝓝 (relativeReserve (row p)))) ∧
    Tendsto (fun l => relativeReserve (row (o l))) atTop (𝓝 (relativeReserve K.law)) := by
  have go := (hm.comp hr).tendsto_atTop
  constructor
  · intro p
    apply tendsto_pi_nhds.mpr
    intro h
    have lim := ((History.slack_limit ((K.built.recorded.mesh p).comp hr.tendsto_atTop)
      (2*h+1)).div_const (History.budget (2*h+1))).div_const (zoomWeight (radius h))
    apply lim.congr'
    filter_upwards [go.eventually_gt_atTop (2*h+1)] with j stored
    exact (reserve_value g s hs b A (m (r j)) p h stored).symm
  exact tendsto_pi_nhds.mpr fun h =>
    ((History.slack_limit K.built.recorded.vol (2*h+1)).div_const
      (History.budget (2*h+1))).div_const (zoomWeight (radius h))

open UV.Recut.SpectralBalance

/-- Compare neighboring diagonal readings at every refinement of birth j.
Both comparisons include equality on the unpaid side. -/
def retained (ν : History.Law) (k j : ℕ) :=
  ∀ h ≥ j, let n := k+h
    let x := recordedGram ν n n
    let y := recordedGram ν (n+1) (n+1)
    let u := History.budget (2*n+1) - x
    let v := History.budget (2*(n+1)+1) - y
    x ≤ radius h * u ∨ y*u ≤ Real.exp (threshold (k+j+1) * tick n) * x * v

section Fork
variable {g : GaugeGroup} {s : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
    {F : ℕ → ℝ → ℝ} {S : Row g s m o hm F} {A : History.Family g s}
    {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record A W S row base rows)

/-- No diagonal probe exhausts its recording budget. The permanent marks
are computed from the recorded entries without any division. -/
theorem gram_marks :
    (∀ i, recordedGram K.law i i < History.budget (2*i+1)) ∧
    (∀ k j, persists K.law k j j ↔ retained K.law k j) ∧
    (∀ k d, (∀ r, ((Waiting.ATG.geometry K.law k d).capacity r).det = 0) ↔
      ∃ j ≤ d, retained K.law k j) := by
  have mass (n : ℕ) : Assembly.size K.law n =
      recordedGram K.law n n / History.slack K.law (2*n+1) := by
    rw [size_eq K,← sample_time K,sample_mass K]
    rfl
  have keep (k j : ℕ) : persists K.law k j j ↔ retained K.law k j := by
    have pay (h : ℕ) :
        (radius h < Assembly.size K.law (k+h) ∧
         Real.exp (threshold (k+j+1)*tick (k+h))*Assembly.size K.law (k+h) <
           Assembly.size K.law (k+h+1)) ↔
        (radius h * History.slack K.law (2*(k+h)+1) < recordedGram K.law (k+h) (k+h) ∧
         Real.exp (threshold (k+j+1)*tick (k+h))*recordedGram K.law (k+h) (k+h) *
           History.slack K.law (2*(k+h+1)+1) <
           recordedGram K.law (k+h+1) (k+h+1) * History.slack K.law (2*(k+h)+1)) := by
      rw [mass,mass,lt_div_iff₀ (live_slot K _),← mul_div_assoc,
        div_lt_div_iff₀ (live_slot K _) (live_slot K _)]
    rw [never_exits]
    constructor
    · intro never h jh
      have miss := fun both => never (h+1) ⟨h,Nat.lt_succ_self h,jh,(pay h).mpr both⟩
      exact or_iff_not_imp_left.mpr fun openGate =>
        le_of_not_gt fun gain => miss ⟨lt_of_not_ge openGate,gain⟩
    · rintro stay n ⟨h,_,jh,hit⟩
      obtain ⟨gate,gain⟩ := (pay h).mp hit
      exact (stay h jh).elim gate.not_ge gain.not_ge
  refine ⟨fun i => sub_pos.mp (live_slot K i),keep,?_⟩
  intro k d
  rw [Waiting.ATG.persistent_iff]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  rw [← keep,never_exits]
  exact ⟨fun later n hit => later n (ReCut.carry (Nat.le_add_left n d) hit),
    fun never r => never (d+r)⟩

/-- A zero in the selected probe kernel forces the entire zero spectrum
branch. A nonzero spectrum gives positive entries on every fixed probe
pair along the same refinement, even before decoding the limit. -/
theorem probe_fork (hs : 0 < s) (b : Thread (forgetGrid g s))
    {r : ℕ → ℕ} (hr : StrictMono r) :
    (S.spectrum = 0 ∧ S.Flat ∧ (∀ i j, recordedGram K.law i j = 0) ∧
      (∀ i, relativeReserve K.law i = (zoomWeight (radius i))⁻¹) ∧
      (∀ k j, persists K.law k j j) ∧
      ∀ k d n, (Waiting.ATG.geometry K.law k d).capacity n = 0) ∨
    (S.spectrum ≠ 0 ∧ ∀ i j, 0 < recordedGram K.law i j ∧
      ∀ᶠ z : ℕ × ℕ in CloverSplit.nested, 0 < probeGram g s b (m (r z.2)) (o z.1) i j) := by
  obtain ⟨cut,_,_,_,law,_⟩ := S.pair.spectral
  have signal (i j : ℕ) : recordedGram K.law i j =
      S.timeRead ((probes i).val+(probes j).val) *
      (Real.sqrt (History.slack K.law (2*i+1)) * Real.sqrt (History.slack K.law (2*j+1))) := by
    rw [← K.gram i j,History.decode,div_mul_cancel₀ _
      (mul_pos (Real.sqrt_pos.mpr (live_slot K i)) (Real.sqrt_pos.mpr (live_slot K j))).ne']
    rfl
  by_cases zero : S.spectrum = 0
  · have silent (t : ℝ) (ht : 0 < t) : S.timeRead t = 0 := by
      rw [law t ht,zero,energyRead,integral_zero_measure]
    have blank (i j : ℕ) : recordedGram K.law i j = 0 := by
      rw [signal,silent _ (add_pos (probes i).property (probes j).property),zero_mul]
    have never (k j n : ℕ) : ¬ caught K.law k j n := by
      rintro ⟨h,_,_,gate,_⟩
      rw [size_eq K,silent _ (radius_positive _)] at gate
      exact gate.not_ge (radius_positive h).le
    refine Or.inl ⟨zero,S.flat_of_zero silent,blank,?_,
      fun k j => (never_exits K.law k j).mpr (never k j),?_⟩
    · intro i
      have none := blank i i
      unfold recordedGram at none
      rw [relativeReserve,reserveRatio,History.slack,none,sub_zero,
        div_self (History.budget_pos _).ne',one_div]
    intro k d n
    rw [Waiting.ATG.capacity_formula]
    simp only [never,if_false,Matrix.diagonal_zero]
  right
  refine ⟨zero,?_⟩
  intro i j
  have pos : 0 < recordedGram K.law i j := by
    have tp : 0 < (probes i).val + (probes j).val := add_pos (probes i).property (probes j).property
    rw [signal,law _ tp]
    exact mul_pos (SpectralBalance.read_pos cut zero tp)
      (mul_pos (Real.sqrt_pos.mpr (live_slot K i)) (Real.sqrt_pos.mpr (live_slot K j)))
  refine ⟨pos,?_⟩
  obtain ⟨mesh,outer,_⟩ := gram_orders g s hs b K hr
  have lim := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp outer i) j
  apply eventually_curry_iff.mpr
  filter_upwards [lim.eventually (lt_mem_nhds pos)] with l live
  exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (mesh (o l)) i) j).eventually
    (lt_mem_nhds live)
end Fork

end Fine

section IndexedSurvival
open UV.Recut.SpectralBalance
variable {n : ℕ} {U V : ℕ → List (Fin n)} (e : ∀ h, ab (U h) = ab (V h))
    (seq : List (Rule n))

/-- Follow one horizon through all later refinements of this table thread. -/
def horizonThread (b : Thread (restrictTable e seq)) (h : ℕ) :
    Thread (forget (e h) seq) :=
  ⟨fun r a => b.val (h+r) ⟨h,Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
    ⟨a.val,by omega⟩,by
      intro r
      funext a j
      exact (column_singleton _ _ j).elim _ _⟩

/-- Read the signed displacement of an entire row before counting any exits. -/
def slotFront (b : Thread (restrictTable e seq)) (x y : Fin n) (i k : ℕ) :=
  let read := fun h => recordedBill (e h) seq (horizonThread e seq b h) 0 y
    (ReturnPair.price x i)
  (read (k+1) - read k) / tick (i+k) + ((k+1:ℕ) : ℝ)

theorem signedDepth {x y : Fin n} (ne : x ≠ y) (i k p : ℕ) :
    SlowSpan.ev (ReturnPair.price x i) (signedRow x y k p y) =
      ((p:ℝ) - ((k+1:ℕ):ℝ)) * tick (i+k) := by
  rw [signedRow,Pi.sub_apply,Finset.sum_apply,Finset.sum_apply,
    SlowSpan.ev_sub,SlowSpan.ev_sum,SlowSpan.ev_sum]
  simp only [cell_price ne,Finset.sum_const,Finset.card_range,nsmul_eq_mul,sub_mul]

/-- Recover the integer frontier from the actual indexed partner readings. -/
theorem slotFront_exact (b : Thread (restrictTable e seq)) (x y : Fin n) (ne : x ≠ y)
    (ν : History.Law) (i : ℕ) (fit : radius i ≤ traceRadius)
    (root : ∀ h, netSheet x y ν i fit h = chain (U h) 0 - chain (V h) 0) (k : ℕ) :
    slotFront e seq b x y i k = (frontier ν i fit k : ℝ) := by
  have atH (h : ℕ) : recordedBill (e h) seq (horizonThread e seq b h) 0 y
      (ReturnPair.price x i) =
      SlowSpan.ev (ReturnPair.price x i) (netSheet x y ν i fit h y) := by
    rw [bill_on_thread,HistorySlots.bill_exact]
    have base : HistorySlots.difference (Ravel.CA.rule []) (U h) (V h) =
        netSheet x y ν i fit h := by
      rw [root,HistorySlots.difference]
      simp [show (Ravel.CA.rule ([] : List (Rule n))).img = (fun j => [j]) from rfl]
    rw [← base]
    rfl
  have step : netSheet x y ν i fit (k+1) - netSheet x y ν i fit k =
      signedRow x y k (frontier ν i fit k) := by
    rw [netSheet,Finset.sum_range_succ,netSheet,add_sub_cancel_left]
  unfold slotFront
  dsimp only
  rw [atH,atH,← SlowSpan.ev_sub,← Pi.sub_apply,step,signedDepth ne,
    mul_div_cancel_right₀ _ (tick_pos _).ne',sub_add_cancel]
open UnmatchedDecay in
def finiteBill {k : ℕ} (a : Table e seq k) (h : Fin (k+1)) (y : Fin n)
    (cost : (Fin n → ℤ) → ℝ) :=
  let τ := ruleAt seq 0
  ∑ l ∈ (matched τ (e h.val))ᶜ,
    (SlowSpan.ev cost (tl (readSlot τ (U h.val) l) y) -
      SlowSpan.ev cost (tl (readSlot τ (V h.val)
        (a h 0 (place τ (U h.val) l)).val.2) y))

theorem finiteBill_eq (b : Thread (restrictTable e seq)) {k : ℕ}
    (a : Table e seq k) (h : Fin (k+1)) (y : Fin n) (cost : (Fin n → ℤ) → ℝ) :
    finiteBill e seq a h y cost =
      recordedBill (e h.val) seq (horizonThread e seq b h.val) 0 y cost := by
  unfold finiteBill recordedBill
  apply Finset.sum_congr rfl
  intro l _
  have pair := (column_singleton (e h.val) (ruleAt seq 0) (place (ruleAt seq 0) (U h.val) l)).elim
    (a h 0 _) ((horizonThread e seq b h.val).val 0 (Fin.last 0) _)
  unfold recordedPartner
  rw [pair]

/-- Read both adjacent horizons from one finite assignment. -/
def finiteFront (x y : Fin n) (i k : ℕ) (a : Table e seq (k+1)) :=
  (finiteBill e seq a (Fin.last (k+1)) y (ReturnPair.price x i) -
    finiteBill e seq a (Fin.last k).castSucc y (ReturnPair.price x i)) /
    tick (i+k) + ((k+1:ℕ) : ℝ)

theorem finiteFront_eq (b : Thread (restrictTable e seq)) (x y : Fin n) (i k : ℕ)
    (a : Table e seq (k+1)) :
    finiteFront e seq x y i k a = slotFront e seq b x y i k := by
  rw [finiteFront,finiteBill_eq e seq b,finiteBill_eq e seq b]
  rfl

/-- Read the entire price prefix using only this table and its restrictions.
At each step the fresh birth contributes one additional unit of population. -/
def finitePrice (x y : Fin n) (i : ℕ) : (k : ℕ) → Table e seq k → ℝ
  | 0, _ => tick i
  | k+1, a =>
    finitePrice x y i k (restrictTable e seq k a) +
      tick (i+(k+1)) * (((k+1 - ⌊finiteFront e seq x y i k a⌋₊ : ℕ) : ℝ) + 1)
end IndexedSurvival



set_option maxHeartbeats 1600000 in
/-- Select the same Wilson record for the mesh, the reserve and the time samples.
Only the group and its simplicity come from the outer challenge statement. -/
theorem joint_readings (g : GaugeGroup) (simple : g.IsSimple) :
    ∃ s : ℝ, ∃ hs : 0 < s, ∀ A : History.Family g s, ∀ W : Recut.Tables,
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
    ∃ row base : ℕ → History.Law, ∃ rows : Bands.Rows,
    WilsonRegularity (model g s m hm) ∧ Mesh g s m F ∧
    ∃ history : Thread (Fine.forgetGrid g s), Fine.FullReadings g s history ∧
    (∀ b, Fine.FullReadings g s b → b = history) ∧
    (∀ k (a : Fine.Level g s k),
      (∃! b : Thread (Fine.forgetGrid g s), b.val k = a) ∧
      ∀ r (c : Fine.Level g s (k+r)), project (Fine.forgetGrid g s) (Nat.le_add_right k r) c = a) ∧
    (∀ d N p extra (a : Fine.Level g s (gridIndex (d,N,p) + extra)),
      Fine.entry g s a (d,N,p) (Nat.le_add_right _ extra) = Fine.read g s history (d,N,p)) ∧
    (∀ N p extra (a : Fine.Level g s (gridIndex (2,N,p) + extra)) j c,
      (Fine.entry g s a (2,N,p) (Nat.le_add_right _ extra) (CloverNative.labels c)
        ![tsite (ravelLattice g s N p) j,0]).re = moment g s c N p j) ∧
    (∀ T U N P, Fine.reflected g s history T U N P = Repoint.cross T U N P) ∧
    (∀ f h N P, Fine.gridGram g s history f h N P = meshGram g s f h N P) ∧
    (∀ N p d (v : Fin d → Bands.Token) (t : WilsonFamily.SeparatedTest d),
      Tendsto (Fine.tableSmear g s history N p v t) atTop
        (𝓝 ((family g s).smear N p v t))) ∧
    ∀ catalogue : ℕ → SignedTest,
    ∃ r : ℕ → ℕ, ∃ hr : StrictMono r,
    WilsonRegularity (model g s (m ∘ r) (hm.comp hr)) ∧
    ∃ fixed : ℕ × ℕ × ℕ × ℕ → Bool,
    (∀ i a b p, ∀ᶠ j in atTop,
      decide ((catalogue i).atMesh g s a b (m (r j)) p) = fixed (i,a,b,p)) ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
    (∀ i a b, ∃ value : Bool,
      (∀ᶠ l in atTop, fixed (i,a,b,p (q l)) = value) ∧
      ∀ᶠ z in CloverSplit.nested,
        decide ((catalogue i).atMesh g s a b (m (r z.2)) (p (q z.1))) = value) ∧
    (∀ j a b, BillProfile g s (m ∘ r) (p ∘ q) (catalogue j) a b) ∧
    (∀ j, TailPrice g s (m ∘ r) (p ∘ q) (catalogue j)) ∧
    ∃ S : Row g s m (p ∘ q) hm F,
    ∃ K : Record (allWords (grid g s) A) W S row base rows,
    ∃ B : Action (grid g s) A K, ∃ Q : Translation B,
    NativeClosure B Q simple hs ∧
    Fine.SelectedOrders g s history (m ∘ r) (p ∘ q) S.answers ∧
    (∀ N P, Fine.probeGram g s history N P =
      Fine.recordedGram (History.wilson (History.source (sourceWords (allWords (grid g s) A))) N P)) ∧
    ((∀ P, Tendsto (fun j => Fine.probeGram g s history (m (r j)) P) atTop
      (𝓝 (Fine.recordedGram (row P)))) ∧
      Tendsto (fun l => Fine.recordedGram (row (p (q l)))) atTop (𝓝 (Fine.recordedGram K.law)) ∧
      ∀ a b, Tendsto (fun l => History.decode (row (p (q l))) (2*a+1) (2*b+1))
        atTop (𝓝 (S.timeRead ((probes a).val+(probes b).val)))) ∧
    (∀ N P h, relativeReserve (History.wilson
      (History.source (sourceWords (allWords (grid g s) A))) N P) h =
      if 2*h+1 < N then Fine.reserve g s history id id h (P,N) else (zoomWeight (radius h))⁻¹) ∧
    ((∀ P : ℕ, Tendsto (fun j h => Fine.reserve g s history (m ∘ r) id h (P,j))
      atTop (𝓝 (relativeReserve (row P)))) ∧
      Tendsto (fun l => relativeReserve (row (p (q l)))) atTop (𝓝 (relativeReserve K.law))) ∧
    (∀ a, Fine.recordedGram K.law a a < History.budget (2*a+1)) ∧
    (∀ k j, persists K.law k j j ↔ Fine.retained K.law k j) ∧
    (∀ k d, (∀ n, ((Waiting.ATG.geometry K.law k d).capacity n).det = 0) ↔
      ∃ j ≤ d, Fine.retained K.law k j) ∧
    (∀ k, (∃ j, Fine.retained K.law k j) ↔ Integrable (fun E : ℝ => E) S.spectrum) ∧
    ((S.spectrum = 0 ∧ S.Flat ∧ (∀ a b, Fine.recordedGram K.law a b = 0) ∧
      (∀ a, relativeReserve K.law a = (zoomWeight (radius a))⁻¹) ∧
      (∀ k j, persists K.law k j j) ∧
      ∀ k d n, (Waiting.ATG.geometry K.law k d).capacity n = 0) ∨
    (S.spectrum ≠ 0 ∧ ∀ a b, 0 < Fine.recordedGram K.law a b ∧
      ∀ᶠ z : ℕ × ℕ in CloverSplit.nested,
        0 < Fine.probeGram g s history (m (r z.2)) (p (q z.1)) a b)) ∧
    ∃ i : ℕ, ∃ fit : radius i ≤ traceRadius,
    (∀ H (d : ℕ → ℕ) (v : ∀ j, Fin (d j) → Bands.Token)
        (t : ∀ j, WilsonFamily.SeparatedTest (d j)),
      let value := fun j => Fine.smear g s history (m (r j)) (p (q j)) (v j) (t j)
      let diff := fun j => value (j+1) - value j
      (∑ j ∈ free K.law i H, diff j) +
        (∑ k ∈ Finset.range H, ∑ j ∈ ReCut.exits K.law i k, diff j) =
        (family g s).smear (m (r (H+1))) (p (q (H+1))) (v (H+1)) (t (H+1)) -
          (family g s).smear (m (r 0)) (p (q 0)) (v 0) (t 0)) ∧
    (∀ k, ∃! b : Thread (back K.law k),
      (∀ d j, j ∈ (b.val d).val ↔ persists K.law k d j) ∧
      (∑' d, ENNReal.ofReal (SpectralBalance.tick (k+d) * Waiting.count K.law k d)) =
        (∑' d, ENNReal.ofReal (Survivor.waitingBefore K.law k d + Survivor.released K.law k d)) +
          ∑' j, if j ∈ (b.val j).val then ENNReal.ofReal (radius (k+j)) else 0) ∧
    (∀ k, Tendsto (carriedCost K.law k) atTop
      (𝓝 ((∑' d, ENNReal.ofReal (Survivor.waitingBefore K.law k d + Survivor.released K.law k d)) +
        ∑' j, if persists K.law k j j then ENNReal.ofReal (radius (k+j)) else 0))) ∧
    (∀ k d, let M := (Waiting.ATG.geometry K.law k d).capacity
            ∃ n, ∀ r ≥ n, (∑ j ∈ Finset.range r, (M (j+1) - M j)) + residual K.law k d = 1) ∧
    (∀ k N, ∃ n, ∀ r ≥ n,
      Waiting.ATG.price K.law k N =
        (∑ d ∈ Finset.range N, SpectralBalance.tick (k+d) *
          ((Waiting.ATG.geometry K.law k d).capacity r).trace) +
        ∑ d ∈ Finset.range N, SpectralBalance.tick (k+d) * (residual K.law k d).trace) ∧
    (∀ k,
      (∑' d, ENNReal.ofReal (SpectralBalance.tick (k+d) * (Waiting.ATG.census K.law k d : ℝ))) =
      (∑' d, ENNReal.ofReal (Survivor.waitingBefore K.law k d + Survivor.released K.law k d)) +
      ∑' j, if persists K.law k j j then ENNReal.ofReal (radius (k+j)) else 0) ∧
    (∀ k, Summable (fun d => SpectralBalance.tick (k+d) *
      ((Waiting.ATG.geometry K.law k d).capacity 1).trace) ∧
      ∀ d, (∑ j : ↥((Waiting.ATG.geometry K.law k d).X []),
        (radius (k+j.val) - radius (k+d)) * (Waiting.ATG.geometry K.law k d).capacity 1 j j) =
          Survivor.waitingBefore K.law k d) ∧
    ((Integrable (fun E : ℝ => E) S.spectrum ∧ UVRead S.timeRead 0 ∧
        Tendsto (relativeReserve K.law) atTop atTop ∧
        ∀ k,
          (∃ d j, persists K.law k d j) ∧
          (∀ᶠ d in atTop, Survivor.waitingBefore K.law k d = 0 ∧
            residual K.law k d = 1 ∧ ∀ r, (Waiting.ATG.geometry K.law k d).capacity r = 0) ∧
          Summable (Survivor.waitingBefore K.law k) ∧
          Tendsto (Waiting.ATG.price K.law k) atTop atTop) ∨
      (¬ Integrable (fun E : ℝ => E) S.spectrum ∧
        ((∃ c, S.Calibrated c ∧ (∀ y, S.Calibrated y → y = c) ∧
            (∀ terms : List (ℂ × Hierarchy.Track),
              ¬ (fun t => ((c^2 * S.timeRead t : ℝ) : ℂ)) =ᶠ[Wick.past] Hierarchy.wickProfile terms) ∧
            ∃ x ≥ (1:ℝ), Tendsto (relativeReserve K.law) atTop (𝓝 x) ∧
              c = Real.sqrt (target g * x) ∧
              ∀ μ : Measure ℝ, UV.LimitMeasure S.timeRead μ →
                ∀ t : ℝ, 0 < t → energyRead μ t = x⁻¹ / t^8) ∨
          ∀ k,
            Tendsto (fun N => ∑ d ∈ Finset.range N, Survivor.waitingBefore K.law k d) atTop atTop ∧
            Tendsto (Waiting.ATG.price K.law k) atTop atTop) ∧
        ∀ k N, ∃ n, ∀ r ≥ n, ∀ d < N,
          (Waiting.ATG.geometry K.law k d).capacity r = 1 ∧ residual K.law k d = 0)) ∧
    (∀ d (v : Letters d) (t : WilsonFamily.SeparatedTest d)
        (u : Points d → ℂ) (c : Continuous u) (a b : ℕ),
      let w := rotate t u c
      let diff := fun P => rows ⟨d,v,a⟩ w P - rows ⟨d,v,b⟩ w P
      (∀ P, inBox P w → Tendsto (fun j =>
        highPart g s v t u b (m (r j)) P - highPart g s v t u a (m (r j)) P)
        atTop (𝓝 (diff P))) ∧
      (Tendsto (fun j => diff (p (q j))) atTop
        (𝓝 ((∫ x, w x * K.densities ⟨d,v,a⟩ x) - (∫ x, w x * K.densities ⟨d,v,b⟩ x)))) ∧
      Tendsto (fun z : ℕ × ℕ =>
        highPart g s v t u b (m (r z.2)) (p (q z.1)) -
        highPart g s v t u a (m (r z.2)) (p (q z.1)))
        CloverSplit.nested (𝓝 (∫ x, w x * (K.densities ⟨d,v,a⟩ x - K.densities ⟨d,v,b⟩ x)))) ∧
    (∀ j l,
      (∀ a b, Tendsto (fun z : ℕ × ℕ =>
        Repoint.cross (shift ((grid g s).frame a) (A j))
          (shift ((grid g s).frame b) (A l)) (m (r z.2)) (p (q z.1)))
        CloverSplit.nested (𝓝 (History.decode K.law (Repoint.slot (address g s a j)+1)
          (Repoint.slot (address g s b l)+1) : ℂ))) ∨
      ∃ k ∈ ({j,l} : Finset ℕ), (A k).arity ≠ 1 ∧ ∀ a : ℕ × ℕ → Moves,
        Tendsto (fun z : ℕ × ℕ =>
          (Repoint.cross (shift ((grid g s).frame (a z)) (A k))
            (shift ((grid g s).frame (a z)) (A k)) (m (r z.2)) (p (q z.1))).re)
          CloverSplit.nested atTop) ∧
    (∀ j l (a : Fin j → Moves) (b : Fin l → Moves)
        (ij : Fin j → ℕ) (il : Fin l → ℕ) (f : Fin j → ℂ) (h : Fin l → ℂ),
      Tendsto (fun z : ℕ × ℕ => ∑ x, ∑ y, star (f x) * h y *
        Repoint.cross (moved ((grid g s).frame (a x)) (ij x))
          (moved ((grid g s).frame (b y)) (il y)) (m (r z.2)) (p (q z.1)))
        CloverSplit.nested
        (𝓝 ⟪∑ x, f x • includeAt B (a x) (CrossTime.probe B.E.cut (ij x)),
            ∑ y, h y • includeAt B (b y) (CrossTime.probe B.E.cut (il y))⟫_ℂ)) ∧
    (∃ x : TraceSpace S.spectrum, ∃ Y Z : ℕ → TraceSpace S.spectrum,
      (let f := restrictStage B.E.hn x g s (m ∘ r) (p ∘ q) K.law i;
        Nonempty (Thread f) ∧
        (∀ k r, Set.range (project f (Nat.le_add_right k r)) = Set.univ) ∧
        (∀ R : Request,
          let k := gridIndex (R.signed.arity,R.mesh,R.volume)
          ∃! read : stableImage f k → Certificate g s (m ∘ r) (p ∘ q) R,
            ∀ b : Thread f, read (atCut k b) =
              response B.E.hn x g s (m ∘ r) (p ∘ q) K.law i b R) ∧
        (∀ N (askAt : (Fin N → ℕ) → Request × ℝ),
          let payoff : Set Baire := {w |
            let (R,ε) := askAt (fun j => w j.val)
            Grouped g s R.signed.word R.signed.test R.lower R.upper
              (m (r R.mesh)) (p (q R.volume)) R.distance ε}
          Determined payoff) ∧
        (∀ R : Request,
          let wins := Grouped g s R.signed.word R.signed.test R.lower R.upper
            (m (r R.mesh)) (p (q R.volume)) R.distance
          let cost := WordBudget.bill (WordBudget.band g s R.signed.word R.signed.test
            R.lower R.upper (m (r R.mesh)) (p (q R.volume)))
          (R.distance ≤ 0 ∧ ∀ ε, ¬ wins ε) ∨
          ∃! price : ℝ, (∀ ε, wins ε ↔ price ≤ ε) ∧ ∀ w : Thread f,
            cost (response B.E.hn x g s (m ∘ r) (p ∘ q) K.law i w R).val.1 = price) ∧
        (∀ k (a : Stage B.E.hn x g s (m ∘ r) (p ∘ q) K.law i k),
          ∃ b : Thread f, b.val k = a) ∧
        ∀ b : Thread f,
          (∀ R : Request, let c := response B.E.hn x g s (m ∘ r) (p ∘ q) K.law i b R;
                          ∀ ε, Grouped g s R.signed.word R.signed.test R.lower R.upper
                              (m (r R.mesh)) (p (q R.volume)) R.distance ε ↔
                            ∀ j, acceptsGrouping (g := g) (s := s) (N := m (r R.mesh))
                              (p := p (q R.volume)) R.signed.word R.signed.test R.lower R.upper
                              R.distance ε c.val.1 j) ∧
          (∀ k (j : Fin (k+1)), (b.val k j).2.1.val = Y j.val ∧
            (b.val k j).2.2.val = Z j.val) ∧
          ∀ j, ∃! e : ExitAt K.law i j,
            (∀ k, e.val = some k ↔ j ∈ (b.val k (Fin.last k)).1.2.val) ∧
            Survivor.duration K.law i j = radius (i+j) - endRadius K.law i j e) ∧
      ‖x‖^2 = (∫ E, UV.inverseMass E ∂S.spectrum) ∧
      Tendsto (fun t : Set.Ici (0:ℝ) => evolve B.E.hn t.property x)
        (𝓝 (⟨0,Set.mem_Ici.mpr le_rfl⟩ : Set.Ici (0:ℝ))) (𝓝 x) ∧
      (∀ a t (v w : sectorSpace B),
        ⟪Q.op a t v,w⟫_ℂ = ⟪v,Q.op (-a) (-t) w⟫_ℂ) ∧
      (∀ a (t u : Times),
        timeTube S.spectrum ![-(t.val:ℂ)*Complex.I,(u.val:ℂ)*Complex.I] =
          ⟪includeAt B a (traceState B.E.cut t.property),
            includeAt B a (traceState B.E.cut u.property)⟫_ℂ) ∧
      DifferentiableOn ℂ (timeTube S.spectrum) (Hierarchy.orderedTube 2) ∧
      (∀ a (f : SchwartzMap ℝ ℂ),
        Tendsto (fun h => ∫ t, (if hp : 0 < h then
          ⟪includeAt B a (traceState B.E.cut (half_pos hp)),
            Q.op 0 (-(2*Real.pi*t)) (includeAt B a (traceState B.E.cut (half_pos hp)))⟫_ℂ
          else 0) * f t) (𝓝[>] 0) (𝓝 (timeBoundary S.spectrum f))) ∧
      DenseRange (Finsupp.linearCombination ℂ (fun j =>
        includeAt B ((grid g s).index j).1 (Z ((grid g s).index j).2))) ∧
      (∀ a t h v, Q.op a t (damp B h v) = damp B h (Q.op a t v)) ∧
      (∀ v : sectorSpace B, ∀ a : ℝ≥0 → Moves, ∀ u : ℝ≥0 → ℝ,
        Tendsto (fun h => dist (damp B h (Q.op (a h) (u h) v)) (Q.op (a h) (u h) v))
          (𝓝 0) (𝓝 0)) ∧
      (∃ coeff : sectorSpace B → ℕ → ℕ →₀ ℂ,
        (∀ v, Tendsto (fun j => Finsupp.linearCombination ℂ (CrossTime.points B) (coeff v j))
          atTop (𝓝 v)) ∧
        ∀ v w, Tendsto (fun z : ℕ × (ℕ × ℕ) =>
          Fine.gridGram g s history (coeff v z.1) (coeff w z.1) (m (r z.2.2)) (p (q z.2.1)))
          ((atTop : Filter ℕ).curry CloverSplit.nested) (𝓝 ⟪v,w⟫_ℂ)) ∧
      (∀ n (a : Fin n → Moves) (index : Fin n → ℕ) (coeff : Fin n → ℂ),
        ∃! v : sectorSpace B, ∀ b j,
          Tendsto (fun z : ℕ × ℕ => ∑ l, star (coeff l) *
            Repoint.cross (moved ((grid g s).frame (a l)) (index l))
              (moved ((grid g s).frame b) j) (m (r z.2)) (p (q z.1)))
            CloverSplit.nested (𝓝 ⟪v,includeAt B b (Z j)⟫_ℂ)) ∧
      (∀ a t, ∃! U : sectorSpace B →ₗᵢ[ℂ] sectorSpace B,
        ∀ j, U (includeAt B ((grid g s).index j).1 (Z ((grid g s).index j).2)) =
          includeAt B (((grid g s).index j).1+a)
            (RealTime.act t (Z ((grid g s).index j).2))) ∧
      (∀ j, UV.fourthPower (evolve B.E.hn (denseTime j).property.le x) (Z j)) ∧
      (∀ j, UV.fourthPower (evolve B.E.hn (probes j).property.le x) (Y j)) ∧
      ∀ a j l, ⟪includeAt B a (Y j), includeAt B a (Y l)⟫_ℂ =
        (History.decode K.law (2*j+1) (2*l+1) : ℂ) ∧
        Tendsto (fun z => (atProbe g s 1 (m ∘ r) (p ∘ q) z j l : ℂ))
          CloverSplit.nested (𝓝 ⟪includeAt B a (Y j),includeAt B a (Y l)⟫_ℂ)) ∧
    (∀ h, Tendsto (Fine.reserve g s history (m ∘ r) (p ∘ q) h)
      CloverSplit.nested (𝓝 (relativeReserve K.law h))) ∧
    (∀ c j l, Tendsto (fun z => Fine.samplePair g s history c (m ∘ r) (p ∘ q) z j l)
      CloverSplit.nested (𝓝 (c^2 * History.decode K.law (2*j+1) (2*l+1)))) ∧
    (∀ c j l, Tendsto (fun z => atProbe g s c (m ∘ r) (p ∘ q) z j l)
      CloverSplit.nested (𝓝 (c^2 * History.decode K.law (2*j+1) (2*l+1)))) ∧
    (∀ a time c t, ∀ tp : 0 < t, t < 1 →
      Tendsto (fun z : ℕ × ℕ =>
        moment g s c (m (r z.2)) (p (q z.1)) (oddAddress (m (r z.2)) t))
        CloverSplit.nested
        (𝓝 (c^2 * ‖Q.op a time (includeAt B 0 (traceState B.E.cut (half_pos tp)))‖^2))) ∧
    (∀ a time h, zoomWeight (radius h) * ‖Q.op a time
      (includeAt B 0 (traceState B.E.cut (half_pos (radius_positive h))))‖^2 =
      diagonal K.law h) ∧
    (∀ d (v : Letters d) (t : WilsonFamily.SeparatedTest d) a b N P δ ε,
      let X := Sites g s (m (r N)) P d
      let ok := acceptsGrouping (g := g) (s := s) (N := m (r N)) (p := P) v t a b δ ε
      (Grouped g s v t a b (m (r N)) P δ ε ∧ ∃ f : X → X, ∀ c, ok f c) ∨
      (¬ Grouped g s v t a b (m (r N)) P δ ε ∧
        ∃ reply : (X → X) → Option X, ∀ f, ¬ ok f (reply f))) ∧
    (∀ tests : ℕ → Reading,
      let read := observe tests g s (m ∘ r) (p ∘ q) K.law S.timeRead
      (∀ j (vol : Option ℕ), ∃ k, ∃! f : stableImage (restrictAnswers read) k → Bool,
        ∀ b : Thread (restrictAnswers read), ∀ᶠ z in branch read b,
          decide ((tests j).eval g s (m ∘ r) (fun l => vol.getD (p (q l))) K.law z) =
            f (atCut k b)) ∧
      Nonempty (Thread (restrictAnswers read)) ∧
      ((⨆ b : Thread (restrictAnswers read), branch read b) = CloverSplit.nested) ∧
      (∀ V : Ultrafilter (ℕ × ℕ), (V : Filter (ℕ × ℕ)) ≤ CloverSplit.nested →
        ∃! b : Thread (restrictAnswers read), (V : Filter (ℕ × ℕ)) ≤ branch read b) ∧
      (∀ k, ∀ᶠ z in CloverSplit.nested, ∃ b : Thread (restrictAnswers read),
        (b.val k).val = answers read k z) ∧
      ∀ b : Thread (restrictAnswers read),
        let L := branch read b
        L.NeBot ∧ L ≤ CloverSplit.nested ∧
        (∀ k, ∀ᶠ z in L, answers read k z = (b.val k).val) ∧
        (∀ j (vol : Option ℕ), ∃ answer : Bool, ∀ᶠ z in L,
          decide ((tests j).eval g s (m ∘ r) (fun l => vol.getD (p (q l))) K.law z) = answer) ∧
        ∃ μ : Measure ℝ,
          (∀ V : Ultrafilter (ℕ × ℕ), (V : Filter (ℕ × ℕ)) ≤ L →
            UV.Physical S.timeRead (V.map (radius ∘ Prod.snd)) μ) ∧
          (∀ t : ℝ, 0 < t → Tendsto (fun z => UV.blowup S.timeRead t (radius z.2))
            L (𝓝 (energyRead μ t))) ∧
          ((μ = 0 ∧ energyRead μ 1 = 0 ∧ Tendsto (relativeReserve K.law ∘ Prod.snd) L atTop) ∨
           (μ ≠ 0 ∧ 0 < energyRead μ 1 ∧ 1 ≤ (energyRead μ 1)⁻¹ ∧
            (∀ terms : List (ℂ × Hierarchy.Track),
              ¬ S.timeRead =ᶠ[Wick.past] (fun t => (Hierarchy.wickProfile terms t).re)) ∧
            (∀ k d,
              let M := (Waiting.ATG.geometry K.law k d).capacity
              ∃ n, (M n).det ≠ 0 ∧
                (∑ j ∈ Finset.range n, (M (j+1) - M j)) = 1) ∧
            Tendsto (relativeReserve K.law ∘ Prod.snd)
            L (𝓝 (energyRead μ 1)⁻¹)))) ∧
    (let x : Fin 2 := 0
     let y : Fin 2 := 1
     ∃ U V : ℕ → List (Fin 2), ∃ e : ∀ h, ab (U h) = ab (V h),
      (∀ h, netSheet x y K.law i fit h = chain (U h) 0 - chain (V h) 0) ∧
      ∀ seq : List (Rule 2), ∃ b : Thread (restrictTable e seq),
        (∀ k, stableImage (restrictTable e seq) k = {b.val k}) ∧
        (∀ h, slotFront e seq b x y i h = (frontier K.law i fit h : ℝ)) ∧
        (∀ k (a : Table e seq k),
          finitePrice e seq x y i k a = Waiting.ATG.price K.law i (k+1)) ∧
        ((⨆ k, ENNReal.ofReal (finitePrice e seq x y i k (b.val k))) =
          (∑' d, ENNReal.ofReal (Survivor.waitingBefore K.law i d + Survivor.released K.law i d)) +
          ∑' j, if persists K.law i j j then ENNReal.ofReal (radius (i+j)) else 0) ∧
        (∀ k r, ∀ a : Table e seq (k+r+1),
          (Waiting.ATG.geometry K.law i k).capacity (r+1) =
            Matrix.diagonal fun j : ↥((Waiting.ATG.geometry K.law i k).X []) =>
              if (j.val : ℝ) < finiteFront e seq x y i (k+r) a then 1 else 0) ∧
        (∀ k, ∃ n, ∀ r ≥ n, ∀ a : Table e seq (k+r+1), ∀ s : Marks K.law i k,
          (∃ w : Thread (back K.law i), w.val k = s) ↔
          ∀ j ∈ s.val, finiteFront e seq x y i (k+r) a ≤ (j : ℝ)) ∧
        (∀ k (h r : Fin (k+1)) (N p : ℕ),
          let τ := ruleAt seq r.val
          let d := ((U h.val).flatMap τ.img).length
          let l := indexSlots τ (U h.val) (d := d) rfl
          let right := indexSlots τ (V h.val) (same_width τ (e h.val)).symm
          (∀ v : Fin d → Bands.Token, ∀ t : WilsonFamily.SeparatedTest d,
            slotSmear (family g s) N p l v t = Fine.smear g s history N p v t ∧
            slotSmear (family g s) N p right v t = Fine.smear g s history N p v t) ∧
          ∀ (v : Letters d) (t : WilsonFamily.SeparatedTest d),
            (∀ j, right (b.val k h r (place τ (U h.val) j)).val.2 = l j) ∧
            slotSmear (family g s) N p l (basis ∘ v) t =
              slotSmear (family g s) N p right (basis ∘ v) t ∧
            (let z := Equiv.arrowCongr l (Equiv.refl (Site (ravelLattice g s N p)))
             ∀ a b (u : Points d → ℂ) (f : Sites g s N p d → Sites g s N p d),
               highPart g s v t u a N p =
                 ∑ j, u (locate (family g s) N p (z j)) * signedTail g s v t N p a (z j) ∧
               WordBudget.bill (WordBudget.band g s v t a b N p) f =
                 ∑ y, ‖(∑ j with f (z j) = y, signedTail g s v t N p b (z j)) -
                   (∑ j with f (z j) = y, signedTail g s v t N p a (z j))‖)) ∧
        (∀ a b, History.decode K.law (2*a+1) (2*b+1) =
          S.timeRead ((probes a).val + (probes b).val)) ∧
        (∀ h, relativeReserve K.law h =
          (1 + S.timeRead (radius h))⁻¹ / zoomWeight (radius h)) ∧
        (∀ h k, accounted (ruleAt seq k) (e h)) ∧
        ∀ k (a : Table e seq k) (h : Fin (k+1)),
          relativeReserve K.law (i+h.val) =
            (zoomWeight (radius (i+h.val)) +
              if size K.law (i+h.val) = 0 then 0 else
                Real.exp (finiteBill e seq a h y (weightedPrice x y i) +
                  (∑ j ∈ Finset.range h.val, edges K.law i fit j) +
                  logReading K.law i))⁻¹) := by
  let s := target g
  have hs : 0 < s := Wick.amplitude_positive simple
  refine ⟨s,hs,?_⟩
  intro A W
  obtain ⟨m,hm,F,row,base,rows,reg,mesh,pick⟩ := translated_selection simple hs A W
  obtain ⟨history,readings,uniqueHistory⟩ := Fine.fullReadings g s hs
  refine ⟨m,hm,F,row,base,rows,reg,mesh,history,readings,uniqueHistory,
    Fine.noDelay g s hs,
    (fun d N p extra a => (Fine.entry_exact g s hs a (d,N,p) (Nat.le_add_right _ extra)).trans
      (Fine.read_eq g s hs history _).symm),
    Fine.axial_table g s hs,Fine.reflected_exact g s hs history,Fine.gridGram_exact g s hs history,
    (fun N p _ => Fine.table_limit g s hs history N p),?_⟩
  intro catalogue
  obtain ⟨r,hr,meshVote,freeze⟩ := selectedSigns (fun w : BillQuery × ℕ => fun j =>
    ask catalogue g s w.1 (m j) w.2)
  let fixed := fun w : ℕ × ℕ × ℕ × ℕ =>
    meshVote ((w.1,w.2.1,w.2.2.1,none),w.2.2.2)
  refine ⟨r,hr,refineWilsonMesh_regular (regular g hs) (hm.comp hr),fixed,
    fun i a b p => freeze ((i,a,b,none),p),?_⟩
  intro p hp
  obtain ⟨u,hu,outer,settled⟩ := selectedSigns (fun w : BillQuery => fun l =>
    meshVote (w,p l) = true)
  obtain ⟨v,hv,S,K,B,Q,fourth,placed⟩ := pick (p ∘ u) (hp.comp hu)
  let q := u ∘ v
  have hq := hu.comp hv
  have volume (w : BillQuery) : ∀ᶠ l in atTop, meshVote (w,p (q l)) = outer w := by
    filter_upwards [hv.tendsto_atTop.eventually (settled w)] with l hl
    cases e : outer w with
    | true => exact @of_decide_eq_true _ (Classical.propDecidable _) (hl.trans e)
    | false => exact Bool.eq_false_iff.mpr (@of_decide_eq_false _ (Classical.propDecidable _) (hl.trans e))
  have votes (w : BillQuery) : ∀ᶠ z in CloverSplit.nested,
      decide (ask catalogue g s w (m (r z.2)) (p (q z.1))) = outer w := by
    apply eventually_curry_iff.mpr
    filter_upwards [volume w] with l hl
    exact (freeze (w,p (q l))).mono fun _ h => h.trans hl
  let i := ⌈Real.exp 1⌉₊
  have fit : radius i ≤ traceRadius := by
    rw [radius,traceRadius,Real.exp_neg]
    exact (inv_anti₀ (Real.exp_pos 1)) ((Nat.le_ceil _).trans
      (le_add_of_nonneg_right zero_le_one))
  have refined : Tendsto (fun z : ℕ × ℕ => (z.1,r z.2)) CloverSplit.nested CloverSplit.nested := by
    intro D hD
    rw [Filter.mem_map,← eventually_mem_set,eventually_curry_iff]
    exact (eventually_curry_iff.mp (eventually_mem_set.mpr hD)).mono
      fun _ h => hr.tendsto_atTop.eventually h
  have laws := K.built.recorded.limit.comp refined
  have growing := (hm.comp hr).tendsto_atTop.comp CloverSplit.nested_mesh
  have finePair (c : ℝ) (j l : ℕ) :
      Tendsto (fun z => Fine.samplePair g s history c (m ∘ r) (p ∘ q) z j l)
        CloverSplit.nested (𝓝 (c^2 * History.decode K.law (2*j+1) (2*l+1))) := by
    apply ((History.decode_limit laws (live_slot K j) (live_slot K l)).const_mul (c^2)).congr'
    filter_upwards [growing.eventually_gt_atTop (2*j+1),growing.eventually_gt_atTop (2*l+1)]
      with z hj hl
    let N := m (r z.2)
    let P := p (q z.1)
    have exactPair := Fine.probe_record g s hs history (allWords (grid g s) A) N P j l hj hl
    refine (congrArg (c^2 * ·) exactPair.symm).trans ?_
    simp only [Fine.samplePair,Function.comp_apply,id_eq,Fine.axial_read g s hs,
      moment_read,one_pow,one_mul,N,P]
  have atPair (c : ℝ) (j l : ℕ) :
      Tendsto (fun z => atProbe g s c (m ∘ r) (p ∘ q) z j l)
        CloverSplit.nested (𝓝 (c^2 * History.decode K.law (2*j+1) (2*l+1))) := by
    apply (finePair c j l).congr
    intro z
    exact Fine.axial_read g s hs history (m (r z.2)) (p (q z.1))
      (oddAddress (m (r z.2)) (probes j).val + oddAddress (m (r z.2)) (probes l).val + 2) c
  have singular (k : ℕ) :
      (∃ d, ∀ r, ((Waiting.ATG.geometry K.law k d).capacity r).det = 0) ↔
        Integrable (fun E : ℝ => E) S.spectrum :=
    (sameStart K k).trans ((sameStart K i).symm.trans (Waiting.ATG.singular_moment K hs fit))
  obtain ⟨liveGram,marks,detector⟩ := Fine.gram_marks K
  have retainedTest (k : ℕ) :
      (∃ j, Fine.retained K.law k j) ↔ Integrable (fun E : ℝ => E) S.spectrum := by
    rw [← singular k]
    constructor
    · rintro ⟨j,h⟩
      exact ⟨j,(detector k j).mpr ⟨j,le_rfl,h⟩⟩
    rintro ⟨d,hd⟩
    obtain ⟨j,_,h⟩ := (detector k d).mp hd
    exact ⟨j,h⟩
  have moveBudget (k : ℕ) :
      BddAbove (Set.range (Waiting.ATG.price K.law k)) ↔
        BddAbove (Set.range (Waiting.ATG.price K.law i)) :=
    (Horizon.price_start K k).symm.trans (Horizon.price_start K i)
  have rising (k) : Monotone (Waiting.ATG.price K.law k) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Waiting.ATG.price,Waiting.ATG.price,Finset.sum_range_succ]
    exact le_add_of_nonneg_right (mul_nonneg (SpectralBalance.tick_pos _).le (Nat.cast_nonneg _))
  have profiles (j a b : ℕ) : BillProfile g s (m ∘ r) (p ∘ q) (catalogue j) a b := by
    apply priceProfile g s (hm.comp hr) (hp.comp hq)
    exact fun l y => ⟨_,votes (j,a,b,some (l,y))⟩
  refine ⟨q,hq,?_,profiles,fun j => tailPrice (profiles j),S,K,B,Q,nativeClosure B Q simple hs,
    Fine.selectedOrders g s simple hs history S hr,
    Fine.gram_value g s hs history _,Fine.gram_orders g s hs history K hr,Fine.reserve_table g s hs history _,
    Fine.reserve_orders g s hs history K hr,liveGram,marks,detector,retainedTest,
    Fine.probe_fork K hs history hr,i,fit,
    (fun H => Fine.changes g s hs history K.law i H (m ∘ r) (p ∘ q)),?_,full_wait K.law,account_population K.law,?_,?_,
    fun k => ⟨(Waiting.ATG.total_exits K.law k).1,Waiting.ATG.previous_charges K.law k⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,translated_diagonal K B Q,
      (fun _ w t a b N P => groupingDecision g s w t a b (m (r N)) P),?_,?_⟩
  · intro j a b
    exact ⟨outer (j,a,b,none),volume (j,a,b,none),votes (j,a,b,none)⟩
  · intro k
    obtain ⟨b,h,unique⟩ := maximal_births K.law k
    refine ⟨b,⟨h,?_⟩,fun w data => unique w data.1⟩
    simp_rw [h]
    exact entire_wait K.law k
  · intro k N
    obtain ⟨n,atDepth⟩ := population_trace K.law k N
    refine ⟨n,fun r hr => ?_⟩
    rw [Waiting.ATG.price,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [ReturnPair.census_count,Waiting.ATG.count_eq,atDepth r hr d (Finset.mem_range.mp hd),mul_add]
  · intro k
    have counts (d) : (Waiting.ATG.census K.law k d : ℝ) = Waiting.count K.law k d := by
      exact ReturnPair.census_count K.law k d
    simp_rw [counts]
    exact entire_wait K.law k
  · by_cases finite : Integrable (fun E : ℝ => E) S.spectrum
    · left
      have vanish := Waiting.ATG.zero_of_persistent K hs fit
        ((Waiting.ATG.singular_moment K hs fit).mpr finite)
      refine ⟨finite,vanish,(clock_zero K).mp ((diagonal_law K simple hs 0).mpr vanish),?_⟩
      intro k
      obtain ⟨d,birth⟩ := (retainedTest k).mpr finite
      have h := (detector k d).mpr ⟨d,le_rfl,birth⟩
      obtain ⟨T,stop⟩ := lastExit K.law k ((lasting_suffix K.law k).mp ⟨d,h⟩)
      have none (l) (hl : T ≤ l) : Survivor.waitingBefore K.law k l = 0 := by
        rw [Survivor.waitingBefore,stop l hl,Finset.sum_empty]
      refine ⟨⟨d,d,(marks k d).mpr birth⟩,?_,?_,?_⟩
      · filter_upwards [eventually_ge_atTop T] with l hl
        have empty (r) : (Waiting.ATG.geometry K.law k l).capacity r = 0 := by
          have miss (j : ↥((Waiting.ATG.geometry K.law k l).X [])) :
              ¬ caught K.law k j.val (l+r) := by
            intro hit
            obtain ⟨t,⟨_,old,now⟩,_⟩ := ReCut.owner hit
            have start := (free_iff.mp (show j.val ∈ free K.law k l from j.property)).2
            have late := le_of_not_gt (fun early : t < l => start (ReCut.carry early now))
            have exit := ReCut.exits_iff.mpr ⟨old,now⟩
            rw [stop t (hl.trans late)] at exit
            exact Finset.notMem_empty _ exit
          rw [Waiting.ATG.capacity_formula]
          simp only [miss,if_false,Matrix.diagonal_zero]
        obtain ⟨n,eq⟩ := account_population K.law k l
        have last := eq n le_rfl
        rw [Finset.sum_range_sub,empty,empty,sub_zero,zero_add] at last
        exact ⟨none l hl,last,empty⟩
      · exact summable_of_ne_finset_zero (s := Finset.range T)
          (fun l out => none l (le_of_not_gt (fun early => out (Finset.mem_range.mpr early))))
      · exact tendsto_atTop_atTop_of_monotone' (rising k)
          (fun bound => ((Waiting.ATG.raw_payment K simple hs fit).mp ((moveBudget k).mp bound)).1 vanish)
    · right
      have clears (k d : ℕ) :
          ∃ n, ((Waiting.ATG.geometry K.law k d).capacity n).det ≠ 0 := by
        by_contra none
        exact finite ((singular k).mp
          ⟨d,fun n => not_not.mp (fun ne => none ⟨n,ne⟩)⟩)
      refine ⟨finite,?_,?_⟩
      · by_cases paid : ∃ k, Summable (Survivor.waitingBefore K.law k)
        · left
          obtain ⟨k,delay⟩ := paid
          have owners := (Waiting.ATG.clears K.law k).mp (clears k)
          have durations := (Survivor.by_owner owners).mpr delay
          have budget := (ReturnPair.price_count K.law k).mpr ((Survivor.swap K.law k).mpr durations)
          obtain ⟨B0,pass⟩ := (Waiting.ATG.grid_iff K hs fit).mp ((moveBudget k).mp budget)
          obtain ⟨a,law,lo,hi⟩ := Passage.positive simple hs S.pair.axial S.pair.spectral fit pass
          have pos := lo.trans_le hi
          have clock := (diagonal_law K simple hs a).mpr law
          have limit := (clock_limit K pos).mp clock
          have scale := (record_calibration K simple hs pos clock _).mpr rfl
          refine ⟨_,scale,fun y hy => (record_calibration K simple hs pos clock y).mp hy,
            ?_,a⁻¹,reserve_floor K simple hs limit,limit,?_,?_⟩
          · intro terms
            apply Wick.excludes (Wick.amplitude_positive simple).ne' _ terms
            apply ((Complex.continuous_ofReal.tendsto _).comp scale.2).congr
            intro t
            rw [Function.comp_apply,Complex.real_smul,← Complex.ofReal_mul]
            rfl
          · rw [div_eq_mul_inv]
          · rintro μ ⟨V,fine,physical⟩
            rw [inv_inv]
            exact (UV.universal_law simple hs S.pair.axial S.pair.spectral).mp law V fine μ physical
        · right
          intro k
          have no : ¬ Summable (Survivor.waitingBefore K.law k) :=
            fun delay => paid ⟨k,delay⟩
          constructor
          · apply tendsto_atTop_atTop_of_monotone'
            · apply monotone_nat_of_le_succ
              intro n
              rw [Finset.sum_range_succ]
              exact le_add_of_nonneg_right (Survivor.before_nn _ _ _)
            · rintro ⟨M,cap⟩
              exact no (summable_of_sum_range_le (Survivor.before_nn K.law k)
                (c := M) fun n => cap (Set.mem_range_self n))
          · apply tendsto_atTop_atTop_of_monotone' (rising k)
            intro bound
            have durations := (Survivor.swap K.law k).mp ((ReturnPair.price_count K.law k).mp bound)
            exact no ((Survivor.by_owner ((Waiting.ATG.clears K.law k).mp (clears k))).mp durations)
      intro k N
      choose depth ok using clears k
      refine ⟨(Finset.range N).sup depth,fun r hr d hd => ?_⟩
      have le := (Finset.le_sup (f := depth) (Finset.mem_range.mpr hd)).trans hr
      refine ⟨Waiting.ATG.paid_identity K.law k d _ (ok d) r le,?_⟩
      have gone (j : ℕ) : ¬ persists K.law k d j := fun h =>
        ok d ((permanent_mark K.law k d).mp ⟨j,h⟩ (depth d))
      simp only [residual,gone,if_false,Matrix.diagonal_zero]
  · intro d v t u c a b w diff
    obtain ⟨ia,ma,oa⟩ := (K.clipped d v a).2 w
    obtain ⟨ib,mb,ob⟩ := (K.clipped d v b).2 w
    have meshDiff (P) (box : inBox P w) :
        Tendsto (fun j => highPart g s v t u b (m (r j)) P -
          highPart g s v t u a (m (r j)) P) atTop (𝓝 (diff P)) := by
      apply (((ma P box).sub (mb P box)).comp hr.tendsto_atTop).congr
      intro j
      rw [high_eq g s v t u c,high_eq g s v t u c,sub_sub_sub_cancel_left]
      rfl
    refine ⟨meshDiff,oa.sub ob,?_⟩
    simp_rw [mul_sub]
    rw [integral_sub ia ib]
    intro D hD
    obtain ⟨O,sub,opn,mem⟩ := mem_nhds_iff.mp hD
    rw [Filter.mem_map,← eventually_mem_set,eventually_curry_iff]
    filter_upwards [box_eventually w (hp.comp hq),
      (oa.sub ob).eventually (opn.mem_nhds mem)] with l box hit
    exact (meshDiff (p (q l)) box).eventually (mem_of_superset (opn.mem_nhds hit) sub)
  · intro j l
    have escape (k : ℕ) (dead : ¬ liveWord K k) (a : ℕ × ℕ → Moves) :
        Tendsto (fun z : ℕ × ℕ =>
          (Repoint.cross (shift ((grid g s).frame (a z)) (A k))
            (shift ((grid g s).frame (a z)) (A k)) (m (r z.2)) (p (q z.1))).re)
          CloverSplit.nested atTop := by
      have div := ((word_alternative K hs k).resolve_left dead).2 (fun _ => 0)
      apply (div.comp refined).congr
      intro z
      rw [Function.comp_apply,Repoint.cross_shift hs,Repoint.cross_shift hs]
      rfl
    by_cases hj : liveWord K j
    · by_cases hl : liveWord K l
      · left
        intro a b
        simpa only [Function.comp_def,q] using (placed j l hj hl a b).comp refined
      exact Or.inr ⟨l,by simp,((word_alternative K hs l).resolve_left hl).1,escape l hl⟩
    exact Or.inr ⟨j,by simp,((word_alternative K hs j).resolve_left hj).1,escape j hj⟩
  · intro j l a b ij il f h
    simpa only [Function.comp_def,q] using (mixed_words B hs a b ij il f h).comp refined
  · have energy := UV.critical_energy simple hs S.pair.axial S.pair.spectral
    let x := UV.source energy
    let Y (j : ℕ) := traceState B.E.cut (probes j).property
    let Z (j : ℕ) := CrossTime.probe B.E.cut j
    have hy (j : ℕ) : UV.fourthPower (evolve B.E.hn (probes j).property.le x) (Y j) :=
      UV.source_trace energy B.E.cut B.E.hn (probes j).property
    have hz (j : ℕ) : UV.fourthPower (evolve B.E.hn (denseTime j).property.le x) (Z j) :=
      UV.source_trace energy B.E.cut B.E.hn (denseTime j).property
    refine ⟨x,Y,Z,?_,UV.source_norm energy,?_,?_,?_,B.E.analytic,
      real_time_boundary B Q,points_dense B,physical_commutes B hs Q,undamped_time B hs Q,
      ?_,?_,?_,hz,hy,?_⟩
    · intro f
      let : ∀ j, Finite (StageAt B.E.hn x g s (m ∘ r) (p ∘ q) K.law i j) := by
        intro j
        let T := StageAt B.E.hn x g s (m ∘ r) (p ∘ q) K.law i j
        have inj : Function.Injective (fun w : T => w.1.1) := by
          intro a b eq
          exact Prod.ext (Prod.ext eq ((edge_unique K.law i j).elim _ _)) (Prod.ext
            ((trace_single B.E.hn x (probes j)).elim a.2.1 b.2.1)
            ((trace_single B.E.hn x (denseTime j)).elim a.2.2 b.2.2))
        let z := gridIndex.symm j
        let X := Sites g s (m (r z.2.1)) (p (q z.2.2)) z.1
        let : Finite X := Finite.of_fintype X
        let : Finite (gridTable g s (m ∘ r) (p ∘ q) (gridIndex.symm j)) := finiteTable X
        exact Finite.of_injective _ inj
      let : ∀ k, Nonempty (Stage B.E.hn x g s (m ∘ r) (p ∘ q) K.law i k) := fun k =>
        ⟨fun j => ⟨⟨anyTable _,
          edgeNow K.law i j.val⟩,
          ⟨Y j.val,hy j.val⟩,⟨Z j.val,hz j.val⟩⟩⟩
      obtain ⟨⟨b,hb⟩,extend,stabilize,determine,factor⟩ :=
        finite_compatibilist_survival.{0,0} f
      have onto : ∀ j, Function.Surjective (f j) :=
        fun j => stage_onto B.E.hn x g s (m ∘ r) (p ∘ q) K.law i j (b (j+1))
      have full (k n : ℕ) : Set.range (project f (Nat.le_add_right k n)) = Set.univ := by
        apply Set.eq_univ_of_forall
        intro a
        induction n with
        | zero =>
          obtain ⟨y,hy'⟩ := onto k a
          refine ⟨a,?_⟩
          have step := project_comp f (le_refl k) (Nat.le_succ k) y
          rw [project_next,hy'] at step
          exact step.symm
        | succ n ih =>
          obtain ⟨y,hy'⟩ := ih
          obtain ⟨z,hz'⟩ := onto _ y
          refine ⟨z,?_⟩
          rw [project_comp _ (Nat.le_add_right k n) (Nat.le_succ _),project_next,hz',hy']
      have stable (k : ℕ) : stableImage f k = Set.univ := by
        obtain ⟨d,eq⟩ := stabilize k
        exact (eq d le_rfl).symm.trans (full k d)
      refine ⟨⟨⟨b,hb⟩⟩,full,?_,?_,?_,?_,fun w => ⟨
        (fun R => allBudgets g s (m ∘ r) (p ∘ q) R
          (response B.E.hn x g s (m ∘ r) (p ∘ q) K.law i w R)),
        fun k j => ⟨
        UV.fourth_unique (w.val k j).2.1.property (hy j.val),
        UV.fourth_unique (w.val k j).2.2.property (hz j.val)⟩,
        thread_duration B.E.hn x g s (m ∘ r) (p ∘ q) K.law i w⟩⟩
      · intro R k
        let obs := fun w : Thread f =>
          response B.E.hn x g s (m ∘ r) (p ∘ q) K.law i w R
        apply (factor _ k obs).mp
        intro a b same
        have h := same k le_rfl
        unfold obs response readTable
        dsimp only
        unfold k at h
        rw [h]
      · intro N askAt payoff
        apply determine N payoff
        intro σ τ σ' τ' same
        have eq : (fun j : Fin N => play σ τ j.val) = (fun j : Fin N => play σ' τ' j.val) :=
          funext same
        unfold payoff
        rw [Set.mem_ofPred_eq,Set.mem_ofPred_eq,eq]
      · intro R wins cost
        rcases commonBill g s (m ∘ r) (p ∘ q) R with failed | ⟨price,⟨law,uniform⟩,_⟩
        · exact Or.inl failed
        right
        refine ⟨price,⟨law,fun w => uniform _⟩,fun y data => ?_⟩
        exact (data.2 ⟨b,hb⟩).symm.trans (uniform _)
      intro k a
      exact (extend k a).mpr ((stable k).symm ▸ Set.mem_univ a)
    · exact UV.evolve_limit B.E.hn x (r := fun t : Set.Ici (0:ℝ) => t.val)
        (fun t => t.property) (continuous_subtype_val.tendsto (⟨0,Set.mem_Ici.mpr le_rfl⟩ : Set.Ici (0:ℝ)))
    · intro a t v w
      have eq := (Q.op a t).inner_map_map v (Q.op (-a) (-t) w)
      rw [Q.add,neg_add_cancel,neg_add_cancel,Q.zero] at eq
      exact eq
    · intro a t u
      rw [(includeAt B a).inner_map_map,B.E.root _ _ t.property u.property,B.E.U.inner_map_map]
    · let spanMap := Finsupp.linearCombination ℂ (CrossTime.points B)
      have represent (v : sectorSpace B) : ∃ f : ℕ → ℕ →₀ ℂ,
          Tendsto (fun j => spanMap (f j)) atTop (𝓝 v) := by
        obtain ⟨seq,inRange,lim⟩ := mem_closure_iff_seq_limit.mp ((points_dense B) v)
        choose coeff hc using inRange
        exact ⟨coeff,lim.congr fun j => (hc j).symm⟩
      choose coeff recover using represent
      refine ⟨coeff,recover,?_⟩
      intro v w
      have sums (f : ℕ →₀ ℂ) :
          (∑ a : ↥f.support, f a.val • CrossTime.points B a.val) = spanMap f := by
        simp only [spanMap,Finsupp.linearCombination_apply,Finsupp.sum]
        exact Finset.sum_coe_sort f.support (fun i => f i • CrossTime.points B i)
      have finite (f h : ℕ →₀ ℂ) :
          Tendsto (fun z : ℕ × ℕ => Fine.gridGram g s history f h (m (r z.2)) (p (q z.1)))
            CloverSplit.nested (𝓝 ⟪spanMap f,spanMap h⟫_ℂ) := by
        rw [← sums f,← sums h]
        let idx := (grid g s).index
        have hlim := (mixed_words B hs
          (fun a : ↥f.support => (idx a.val).1) (fun b : ↥h.support => (idx b.val).1)
          (fun a => (idx a.val).2) (fun b => (idx b.val).2)
          (fun a => f a.val) (fun b => h b.val)).comp refined
        simpa only [Function.comp_def,q,Fine.gridGram_exact g s hs,meshGram,idx,CrossTime.points] using hlim
      intro D hD
      obtain ⟨O,sub,opn,mem⟩ := mem_nhds_iff.mp hD
      rw [Filter.mem_map,← eventually_mem_set,eventually_curry_iff]
      have lim : Tendsto (fun j => ⟪spanMap (coeff v j),spanMap (coeff w j)⟫_ℂ)
          atTop (𝓝 ⟪v,w⟫_ℂ) := (recover v).inner (recover w)
      filter_upwards [lim.eventually (opn.mem_nhds mem)] with n hn
      exact (finite (coeff v n) (coeff w n)).eventually (mem_of_superset (opn.mem_nhds hn) sub)
    · intro n a index coeff
      let y := ∑ l, coeff l • includeAt B (a l) (Z (index l))
      have observed (b : Moves) (j : ℕ) :
          Tendsto (fun z : ℕ × ℕ => ∑ l, star (coeff l) *
            Repoint.cross (moved ((grid g s).frame (a l)) (index l))
              (moved ((grid g s).frame b) j) (m (r z.2)) (p (q z.1)))
            CloverSplit.nested (𝓝 ⟪y,includeAt B b (Z j)⟫_ℂ) := by
        have h := (mixed_words B hs a (fun _ : Unit => b) index (fun _ => j)
          coeff (fun _ => 1)).comp refined
        simpa only [Function.comp_def,q,Fintype.sum_unique,mul_one,one_smul,y,Z] using h
      refine ⟨y,observed,?_⟩
      intro v hv
      have eq (k : ℕ) : ⟪v,CrossTime.points B k⟫_ℂ = ⟪y,CrossTime.points B k⟫_ℂ :=
        tendsto_nhds_unique (hv ((grid g s).index k).1 ((grid g s).index k).2)
          (observed _ _)
      apply ext_inner_right ℂ
      intro w
      refine (points_dense B).induction_on (p := fun z => ⟪v,z⟫_ℂ = ⟪y,z⟫_ℂ) w
        (isClosed_eq (innerSL ℂ v).continuous (innerSL ℂ y).continuous) ?_
      intro c
      simp only [Finsupp.linearCombination_apply,Finsupp.sum,inner_sum,inner_smul_right,eq]
    · intro a t
      refine ⟨(Q.op a t).toLinearIsometry,fun j => Q.placed a t _ _,?_⟩
      intro U observed
      have same (j : ℕ) : U (CrossTime.points B j) =
          (Q.op a t).toLinearIsometry (CrossTime.points B j) :=
        (observed j).trans (Q.placed a t _ _).symm
      apply LinearIsometry.ext
      exact ext_on_points B U (Q.op a t).toLinearIsometry same
    intro a j l
    have pair : ⟪includeAt B a (Y j),includeAt B a (Y l)⟫_ℂ =
        (History.decode K.law (2*j+1) (2*l+1) : ℂ) := by
      rw [(includeAt B a).inner_map_map,K.gram]
      have h := B.E.gram _ _ (probes j).property (probes l).property
      rw [B.E.U.inner_map_map] at h
      exact h
    refine ⟨pair,?_⟩
    rw [pair]
    have realLimit := atPair 1 j l
    rw [one_pow,one_mul] at realLimit
    exact (Complex.continuous_ofReal.tendsto _).comp realLimit
  · intro h
    have lim := ((History.slack_limit laws (2*h+1)).div_const (History.budget (2*h+1))).div_const
      (zoomWeight (radius h))
    apply lim.congr'
    filter_upwards [growing.eventually_gt_atTop (2*h+1)] with z stored
    exact (Fine.reserve_value g s hs history (allWords (grid g s) A)
      (m (r z.2)) (p (q z.1)) h stored).symm
  · exact finePair
  · exact atPair
  · intro a time c t tp small
    simpa only [Function.comp_def,q] using (fourth a time c t tp small).comp refined
  · intro tests read
    obtain ⟨has,covers⟩ := mesh_survival read
    refine ⟨signedFactor tests g s (m ∘ r) (p ∘ q) K.law S.timeRead,has,full_order read,mesh_partition read,covers,?_⟩
    intro b
    obtain ⟨live,fine,together⟩ := commonMesh read b
    let L := branch read b
    let : NeBot L := live
    have far : Tendsto Prod.snd L atTop := CloverSplit.nested_mesh.mono_left fine
    have rad : Tendsto (radius ∘ Prod.snd) L (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨radius_small.comp far,
        Eventually.of_forall fun z => radius_positive z.2⟩
    let U := Ultrafilter.of L
    have sub : (U : Filter (ℕ × ℕ)) ≤ L := Ultrafilter.of_le L
    obtain ⟨μ,physical⟩ := UV.physical_measure (U := U.map (radius ∘ Prod.snd))
      simple hs S.pair.axial S.pair.spectral (rad.mono_left sub)
    have whole (n : ℕ) :
        Tendsto (fun z => UV.blowup S.timeRead ((n:ℝ)+1) (radius z.2))
          L (𝓝 (energyRead μ ((n:ℝ)+1))) := by
      have value := physical.2.2.2.2 ((n:ℝ)+1) (by positivity)
      change Tendsto _ (Filter.map (radius ∘ Prod.snd) (U : Filter (ℕ × ℕ))) _ at value
      rw [tendsto_map'_iff] at value
      have cuts := branchRead tests g s (m ∘ r) (p ∘ q) K.law S.timeRead b n
      apply tendsto_order.mpr
      constructor
      · intro a ha
        obtain ⟨r,ar,rv⟩ := exists_rat_btwn ha
        rcases cuts r with yes|no
        · exact yes.mono fun _ h => ar.trans h
        obtain ⟨_,lt,le⟩ := ((value.eventually (lt_mem_nhds rv)).and (no.filter_mono sub)).exists
        exact False.elim ((not_lt.mpr le) lt)
      · intro a ha
        obtain ⟨r,vr,ra⟩ := exists_rat_btwn ha
        rcases cuts r with yes|no
        · obtain ⟨_,lt,gt⟩ := ((value.eventually (gt_mem_nhds vr)).and (yes.filter_mono sub)).exists
          exact False.elim (lt_asymm lt gt)
        exact no.mono fun _ h => h.trans_lt ra
    have common (V : Ultrafilter (ℕ × ℕ)) (refined : (V : Filter (ℕ × ℕ)) ≤ L) :
        UV.Physical S.timeRead (V.map (radius ∘ Prod.snd)) μ := by
      obtain ⟨ν,vphys⟩ := UV.physical_measure (U := V.map (radius ∘ Prod.snd))
        simple hs S.pair.axial S.pair.spectral (rad.mono_left refined)
      have same : ν = μ := by
        apply CloverSplit.energy_ext vphys.2.2.1 physical.2.2.1 vphys.2.1 physical.2.1
        intro n
        have value := vphys.2.2.2.2 ((n:ℝ)+1) (by positivity)
        change Tendsto _ (Filter.map (radius ∘ Prod.snd) (V : Filter (ℕ × ℕ))) _ at value
        rw [tendsto_map'_iff] at value
        exact tendsto_nhds_unique value ((whole n).mono_left refined)
      exact same ▸ vphys
    have allTimes (t : ℝ) (tp : 0 < t) :
        Tendsto (fun z => UV.blowup S.timeRead t (radius z.2)) L (𝓝 (energyRead μ t)) := by
      apply (tendsto_iff_ultrafilter _ _ _).mpr
      intro V refined
      exact tendsto_map'_iff.mp ((common V refined).2.2.2.2 t tp)
    refine ⟨live,fine,together,signedDecision tests g s (m ∘ r) (p ∘ q) K.law S.timeRead b,
      μ,common,allTimes,?_⟩
    have nonzero := UV.limit_nonzero (show UV.LimitMeasure S.timeRead μ from
      ⟨U.map (radius ∘ Prod.snd),rad.mono_left sub,physical⟩)
    have unit : Tendsto (fun z : ℕ × ℕ => diagonal K.law z.2) L (𝓝 (energyRead μ 1)) := by
      simpa only [Nat.cast_zero,zero_add,UV.blowup,one_mul,exact_diagonal K] using whole 0
    have sum := (weight_zero.comp rad).add unit
    rw [zero_add] at sum
    have fits := (radius_small.comp far).eventually (gt_mem_nhds radius_pos)
    by_cases zero : energyRead μ 1 = 0
    · left
      have nil : μ = 0 := not_not.mp fun h => (nonzero.mp h).ne' zero
      refine ⟨nil,zero,?_⟩
      rw [zero] at sum
      have pos : ∀ᶠ z in L, 0 < zoomWeight (radius z.2) + diagonal K.law z.2 := by
        filter_upwards [fits] with z hz
        have h := zoomWeight_pos (radius_positive z.2) (hz.trans radius_lt)
        have live := div_pos (live_slot K z.2) (History.budget_pos (2*z.2+1))
        exact pos_of_mul_pos_right ((fourth_balance K z.2).symm ▸ h)
          (show 0 ≤ reserveRatio K.law z.2 from live.le)
      apply (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨sum,pos⟩)).congr'
      filter_upwards [fits] with z hz
      exact (reciprocal K z.2 hz.le).symm
    · right
      have pos : 0 < energyRead μ 1 := lt_of_le_of_ne
        (integral_nonneg fun _ => (Real.exp_pos _).le) (Ne.symm zero)
      have cap := physical.2.2.2.1 1 one_pos
      rw [one_pow,one_mul] at cap
      have signal : ¬ UVRead S.timeRead 0 := by
        intro gone
        have nil : Tendsto (fun z : ℕ × ℕ => diagonal K.law z.2) L (𝓝 0) := by
          apply (gone.comp rad).congr
          intro z
          exact (exact_diagonal K z.2).symm
        exact zero (tendsto_nhds_unique unit nil)
      refine ⟨nonzero.mpr pos,pos,(one_le_inv₀ pos).mpr cap,?_,?_,?_⟩
      · intro terms agree
        exact signal (LogTrace.wick_decay
          (fun _ h => (limit_order S.pair.axial hs h le_rfl).1)
          (fun _ hx _ _ le => (limit_order S.pair.axial hs hx le).2)
          (fun _ h ht => limit_cap S.pair.axial h ht simple hs) agree)
      · intro k d M
        have clears : ∃ n, (M n).det ≠ 0 := by
          by_contra none
          have finite := (singular k).mp ⟨d,fun n => not_not.mp (fun ne => none ⟨n,ne⟩)⟩
          exact signal (Waiting.ATG.zero_of_persistent K hs fit ((singular i).mpr finite))
        obtain ⟨n,det⟩ := clears
        exact ⟨n,det,Waiting.ATG.exact_payment K.law k d n det⟩
      apply (sum.inv₀ zero).congr'
      filter_upwards [fits] with z hz
      exact (reciprocal K z.2 hz.le).symm
  intro x y
  have ne : x ≠ y := by decide
  choose U V e data using fun H => slot_reserve K x y ne i hs fit H
  refine ⟨U,V,e,fun h => (data h).2.1,fun seq => ?_⟩
  let : ∀ k, Nonempty (Table e seq k) :=
    fun _ => ⟨fun h _ j => Classical.choice (inhabited_column (e h.val) _ j)⟩
  obtain ⟨⟨b,hb⟩,extendsAt,_,_,_⟩ :=
    finite_compatibilist_survival.{0,0} (restrictTable e seq)
  let table : Thread (restrictTable e seq) := ⟨b,hb⟩
  have front := slotFront_exact e seq table x y ne K.law i fit (fun h => (data h).2.1)
  have cost (k : ℕ) : ∀ a : Table e seq k,
      finitePrice e seq x y i k a = Waiting.ATG.price K.law i (k+1) := by
    induction k with
    | zero =>
      intro a
      have initial : ¬ caught K.law i 0 0 := by
        rintro ⟨t,h,_⟩
        exact Nat.not_lt_zero t h
      rw [finitePrice,Waiting.ATG.price,Finset.sum_range_one,ReturnPair.census_count]
      rw [Waiting.count,Nat.zero_add,Finset.sum_range_one,Waiting.live,if_neg initial,Nat.add_zero,mul_one]
    | succ k ih =>
      intro a
      have next : Waiting.ATG.price K.law i (k+1+1) =
          Waiting.ATG.price K.law i (k+1) +
            SpectralBalance.tick (i+(k+1)) * Waiting.count K.law i (k+1) := by
        rw [Waiting.ATG.price,Finset.sum_range_succ,ReturnPair.census_count]
        rfl
      rw [finitePrice,ih,next,finiteFront_eq e seq table,front,Nat.floor_natCast,
        actual_count i K hs fit]
  refine ⟨table,?_,front,cost,?_,?_,?_,?_,?_,?_,fun h => (data h).1 seq,?_⟩
  · intro k
    ext z
    rw [Set.mem_singleton_iff,← extendsAt]
    constructor
    · intro _
      funext h r j
      exact (column_singleton (e h.val) _ j).elim _ _
    · rintro rfl
      exact ⟨⟨b,hb⟩,rfl⟩
  · rw [← entire_wait,ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1)]
    apply iSup_congr
    intro k
    rw [cost,Waiting.ATG.price,ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro d _
      rw [ReturnPair.census_count]
    · intro d _
      exact mul_nonneg (SpectralBalance.tick_pos _).le (Nat.cast_nonneg _)
  · intro k r a
    rw [Waiting.ATG.capacity_formula]
    apply congrArg Matrix.diagonal
    funext j
    have born := (free_iff.mp (show j.val ∈ free K.law i k from j.property)).1
    simp only [← Nat.add_assoc,frontier_matches i K hs fit,
      and_iff_right (born.trans (Nat.le_add_right k r)),finiteFront_eq e seq table,front,Nat.cast_lt]
  · intro k
    obtain ⟨n,atCut⟩ := simultaneous_marks K.law i k
    refine ⟨n,fun r hr a marks => ?_⟩
    rw [atCut r hr]
    apply forall_congr'
    intro j
    apply forall_congr'
    intro mem
    have born := (free_iff.mp (Finset.mem_powerset.mp marks.property mem)).1
    rw [finiteFront_eq e seq table,frontier_matches i K hs fit, and_iff_right (born.trans (Nat.le_add_right k r)),
      front,not_lt,Nat.cast_le]
  · intro k h r N p τ d l right
    have both (v : Fin d → Bands.Token) (t : WilsonFamily.SeparatedTest d) :=
      (readings N p d v t).2.2
    refine ⟨fun v t => ⟨(both v t _ _ l).1,(both v t _ _ right).1⟩,?_⟩
    intro v t
    refine ⟨?_,(both _ t _ _ l).1.trans (both _ t _ _ right).1.symm,
      signedReadings g s v t N p _⟩
    intro j
    have pos := congrArg Fin.val (b k h r (place τ (U h.val) j)).property.2
    exact Fin.ext pos
  · exact K.gram
  · intro h
    rw [relativeReserve,reserveRatio,← sample_time K h]
    congr 1
    have q := sample_budget K h
    have nz : 1 + recorded K.law h h ≠ 0 := by
      intro vanish
      rw [vanish,mul_zero] at q
      exact (History.budget_pos _).ne q
    apply (div_eq_iff (History.budget_pos _).ne').mpr
    rw [← q,← mul_assoc, mul_comm _ (History.slack _ _),mul_assoc,inv_mul_cancel₀ nz,mul_one]
  · intro k a h
    rw [finiteBill_eq e seq table,bill_on_thread]
    exact (data h.val).2.2

#print axioms splitEntry
#print axioms signedReadings
#print axioms lateAnswers
#print axioms extendAnswer
#print axioms mesh_survival
#print axioms commonMesh
#print axioms mesh_partition
#print axioms full_order
#print axioms groupingDecision
#print axioms signedFactor
#print axioms signedDecision
#print axioms branchRead
#print axioms selectedSigns
#print axioms back_mem
#print axioms settled_marks
#print axioms account_population
#print axioms population_trace
#print axioms permanent_mark
#print axioms entire_wait
#print axioms maximal_births
#print axioms carried_mono
#print axioms full_wait
#print axioms finiteChoices
#print axioms finiteCertificate
#print axioms hasCertificate
#print axioms finiteTable
#print axioms allBudgets
#print axioms commonBill
#print axioms priceProfile
#print axioms tailPrice
#print axioms never_exits
#print axioms hasExitAt
#print axioms oneExitAt
#print axioms exit_reading
#print axioms trace_single
#print axioms edge_unique
#print axioms stage_onto
#print axioms thread_duration
#print axioms lasting_suffix
#print axioms sameStart
#print axioms lastExit
#print axioms probeClosure
#print axioms nativeClosure
#print axioms signedDepth
#print axioms slotFront_exact
#print axioms finiteBill_eq
#print axioms finiteFront_eq
#print axioms mark_image
#print axioms simultaneous_marks
#print axioms Fine.populated
#print axioms Fine.finite_prefix
#print axioms Fine.evaluate_eq
#print axioms Fine.exactValues
#print axioms Fine.survive
#print axioms Fine.read_eq
#print axioms Fine.readSmear
#print axioms Fine.transported
#print axioms Fine.fullReadings
#print axioms Fine.contains_iff
#print axioms Fine.block_iff
#print axioms Fine.noDelay
#print axioms Fine.entry_exact
#print axioms Fine.factor_exact
#print axioms Fine.raw_axial
#print axioms Fine.axial_table
#print axioms Fine.axial_read
#print axioms Fine.reflected_exact
#print axioms Fine.gridGram_exact
#print axioms Fine.changes
#print axioms Fine.table_value
#print axioms Fine.table_limit
#print axioms Fine.movingMesh
#print axioms Fine.selectedOrders
#print axioms Fine.reflected_record
#print axioms Fine.probe_fits
#print axioms Fine.probe_record
#print axioms Fine.blank_entry
#print axioms Fine.gram_value
#print axioms Fine.gram_orders
#print axioms Fine.reserve_value
#print axioms Fine.reserve_table
#print axioms Fine.reserve_orders
#print axioms Fine.gram_marks
#print axioms Fine.probe_fork
#print axioms joint_readings
end
end Foundations.Logic.Survival.WilsonSlots
