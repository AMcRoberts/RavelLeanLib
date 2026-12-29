import research.LocalWilsonPopulation

/-! Local Wilson observations and simultaneous surface readings. A depth
of the substitution, a width of the Hecke word, a local history horizon
and a residue precision have separate indices throughout. -/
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
open SheetSelection Filter Waiting.ReCut
universe v
variable (ν : History.Law) (i : ℕ) (births : Finset ℕ) (n m : ℕ)

/-- The step number is the index of the actual Wilson response on row
(b,b+j) with offset r. Its local time is the time of the decoded port. -/
def index (x : Slots ν i births) := x.1.val + x.2.val

theorem response_index (x : Slots ν i births) (j : ℕ) :
    Horizon.response ν i (x.1.val,x.1.val+j) x.2.val =
      if x.1.val ∈ exits ν i (index ν i births x + j) then (1:ℚ) else 0 := by
  unfold Horizon.response index
  simp only [Nat.le_add_right, true_and,Nat.add_right_comm x.1.val j x.2.val]

abbrev towerSeq := towers D (births.sup (width ν i))
def routeAt (x : Slots ν i births) : Paths (towerSeq D ν i births) n :=
  route D ν i x.1.val (births.sup (width ν i)) x.2.val n

abbrev IndexAt := Active D O s k y (towerSeq D ν i births) n (index ν i births) m
abbrev shiftSeq := ordered D (towerSeq D ν i births) n
abbrev sectionsAt :=
  family D O s k y (towerSeq D ν i births) n (routeAt D ν i births n) (index ν i births) m

theorem first_level :
    let t := shiftSeq D ν i births n
    let N := (n+m)
    let B := sectionsAt D O s k y ν i births n m
    Nonempty (Carrier.Level t N B D 0) ↔ ∃ x : Slots ν i births, arrived O s k (index ν i births x) y := by
  intro t N B
  rw [← population_iff D O s k y (towerSeq D ν i births) n (index ν i births) m]
  constructor
  · rintro ⟨z⟩
    obtain ⟨f,hf,nz,_⟩ := z.property.1
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
    by_contra void
    let _ : IsEmpty (IndexAt D O s k y ν i births n m) := ⟨fun a => void ⟨a⟩⟩
    exact nz (hc.symm.trans (Fintype.sum_empty _))
  rintro ⟨x⟩
  have live : adelic (level t N) (B x).val ≠ 0 :=
    nonzero D O s k y _ n (routeAt D ν i births n) (index ν i births) m x
  have nz : B x ≠ 0 := fun e => live (by rw [e,Submodule.coe_zero,map_zero])
  exact ⟨⟨fun j => Fin.elim0 j,⟨B x,Submodule.subset_span (Set.mem_range_self x),nz,
    fun j => Fin.elim0 j⟩,fun j => Fin.elim0 j⟩⟩

def Occupied (x : Slots ν i births) (j l : ℕ) : Prop :=
  let t := towerSeq D ν i births
  let r := j+1+l
  let L := level (shiftSeq D ν i births n) ((n+r))
  let B := sectionsAt D O s k y ν i births n r
  ∀ a : Fibre D t n j, ∃ u w : IndexAt D O s k y ν i births n r,
    u.val.1 = x ∧ w.val.1 = x ∧ adelic L (B u).val ≠ 0 ∧ adelic L (B w).val ≠ 0 ∧
    (∀ g, adelic L (B u).val g = adelic (level t n) (population D ν i births n x).val g) ∧
    (∀ g, adelic L (B w).val g = adelic L (B u).val (g*(1,step D t n j a))) ∧
    (∀ g, adelic L (B u).val g ≠ 0 → adelic L (B w).val g = 0) ∧
    B w ∉ Submodule.span ℂ {B u}

theorem occupy (x : Slots ν i births) (j l : ℕ) (test : detects bad (D j))
    (anchor : arrived O s k (index ν i births x) y)
    (reached : heard O s k (index ν i births x + j) y) :
    Occupied D O s k y ν i births n x j l := by
  unfold Occupied
  intro t r L B a
  obtain ⟨u,w,hu,hw,nzu,nzw,eq,dis,ind⟩ := pair_at D O s k y t n
    (routeAt D ν i births n) (index ν i births) x j l a anchor reached ⟨test.1,test.2.1⟩
  refine ⟨u,w,congrArg Prod.fst hu,congrArg Prod.fst hw,nzu,nzw,?_,eq,dis,ind⟩
  intro g
  unfold B sectionsAt
  rw [evaluation,hu]
  change adelic (level t n) (population D ν i births n x).val
    (g * (1,advance D t n r (idle D t n r))) = _
  rw [idle_move,show ((1 : Arch ℚ),(1 : GroupAt)) = (1 : Global ℚ) from rfl,mul_one]

/-- The same local cut contains the two disjoint components of each
detected interaction, for every sheet and all subsequent horizons. -/
theorem companion_at_consumption (x : Slots ν i births) (j l : ℕ)
    (test : detects bad (D j)) :
    ∀ᶠ K in atTop, ∀ _first : available O (index ν i births x),
      ∀ last : available O (index ν i births x+j),
      Occupied D O s K (event O s K (receive O (index ν i births x+j) last))
        ν i births n x j l := by
  refine (causal_prefix O s).mono ?_
  intro K past first last
  have anchor := arrived_of_heard O s K _ (past _ _ first last (Nat.le_add_right _ _))
  exact occupy D O s K _ ν i births n x j l test anchor (heard_at_consumption O s K _ last)

def Spectrum (seed : Chart A) (bad : Finset (Surface.Place ℚ))
    (t : ℕ → GroupAt) (N : ℕ) {J : Type} [Fintype J] (B : J → MultiPrime.Lift t N) : Prop :=
    let S := schedule (frames seed) bad
    let cutMap := Carrier.down t N B S
    CompleteSurvival.{0,v} cutMap ∧
    (∀ j, Set.Subsingleton (stableImage cutMap j)) ∧
    ∃ a : Thread (cut S t), ∃ C : Modes.Count B (actionRow S t N a), ∃ M : ℕ,
      let c := unitMultiplicity C
      exactTransfer C c ∧
      (∀ q ≥ M, (Nonempty (Carrier.Level t N B S q) ↔ 0 < c) ∧
        ∀ z : Carrier.Level t N B S q, ∃! h : Thread cutMap, h.val q = z) ∧
      ((0 < c ∧ ∃! h : Thread cutMap, ∃ f ∈ space B, adelic (level t N) f.val ≠ 0 ∧
        (∃ J, realizes (level t N) f.val J ∧ constituentReadings A bad t N J) ∧
        refinedMatch A bad t N f ∧ jointScalars A bad ∧
        (∀ q (u : Fin q), Carrier.eigen t N (S u.val) f (((h.val q).val u).val)) ∧
        ∃ w : J → ℂ, ∑ x, w x • B x = f) ∨
       (c = 0 ∧ (∃! q, FirstEmpty (Carrier.Level t N B S) q) ∧
         ∀ q, stableImage cutMap q = ∅))

theorem spectral_lift (seed : Chart A) (bad : Finset (Surface.Place ℚ))
    (t : ℕ → GroupAt) (N : ℕ) {J : Type} [Fintype J] (B : J → MultiPrime.Lift t N) :
    Spectrum.{v} seed bad t N B := by
  unfold Spectrum
  intro S cutMap
  obtain ⟨a⟩ := (joint_survival S t).1
  obtain ⟨full,⟨C⟩,⟨M,settled⟩,one,outcome⟩ := Carrier.complete_modes.{v} t N B S a
  refine ⟨full,one,a,C,M,?_⟩
  intro c
  have root : c = Modes.multiplicity B (actionRow S t N a) := C.root
  rw [root]
  refine ⟨exactTransfer_count C,settled,?_⟩
  rcases outcome with ⟨pos,h,⟨f,hf,nz,⟨J,rep⟩,hit,labels⟩,_⟩|absent
  · have actual := (refined_eq seed bad t N f).mp hit
    exact Or.inl ⟨pos,h,⟨f,hf,nz,⟨J,rep,on_generator bad t N f actual J rep⟩,actual,
      joint_scalars bad t N f nz actual,labels,(Submodule.mem_span_range_iff_exists_fun ℂ).mp hf⟩,
      fun _ _ => Subsingleton.elim _ _⟩
  exact Or.inr absent

theorem local_survival (seed : Chart A) (bad : Finset (Surface.Place ℚ)) :
    let S := schedule (frames seed) bad
    let t := shiftSeq S ν i births n
    let N := (n+m)
    let B := sectionsAt S O s k y ν i births n m
    (Nonempty (Carrier.Level t N B S 0) ↔ ∃ x : Slots ν i births, arrived O s k (index ν i births x) y) ∧
    Spectrum.{v} seed bad t N B := by
  intro S t N B
  exact ⟨first_level S O s k y ν i births n m,spectral_lift seed bad t N B⟩

#print axioms spectral_lift
#print axioms response_index
#print axioms first_level
#print axioms occupy
#print axioms companion_at_consumption
#print axioms local_survival
end
end Foundations.Logic.Survival.ExactWilson.Local
