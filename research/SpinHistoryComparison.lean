import research.SpinHistory
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeSeparation

/-! One Wilson address history over the full collection of Tate frames.
The observation horizon is shared by all primes and all later cuts. -/
namespace Foundations.Logic.Survival.ExactWilson.SpinHistory
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly
open Waiting Waiting.Horizon Waiting.ReCut UV.Recut
open Foundations.NumberTheory.AbelianSurfaces.ATG
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime
open NativePisotInterface.Singular.Past.Wilson Repoint CrossTime
open AlgebraicGeometry CategoryTheory Filter
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad)

abbrev towers (d : ℕ) := spinTowers D d

def route (ν : History.Law) (i b d r : ℕ) : ∀ n, Paths (towers D d) n
  | 0 => ()
  | n+1 => (some (address (D n).place ν i b d r),route ν i b d r n)

def addressed (ν : History.Law) (i b d r : ℕ) : Thread (cut D (towers D d)) :=
  ⟨fun n => record D (towers D d) (route D ν i b d r n),
    fun _ => Prod.ext rfl (Subsingleton.elim _ _)⟩

theorem unique_address (ν : History.Law) (i b d r : ℕ) :
    ∃! a : Thread (cut D (towers D d)), ∀ n, (a.val n).1 = route D ν i b d r n := by
  refine ⟨addressed D ν i b d r,fun _ => rfl,?_⟩
  intro a ha
  apply Subtype.ext
  funext n
  exact Prod.ext (ha n) (Subsingleton.elim _ _)

theorem all_labels (ν : History.Law) (i : ℕ) (births : Finset ℕ) :
    let d := births.sup (width ν i)
    ∃ T : ℕ, ∀ N ≥ T, ∀ b ∈ births, ∀ k,
      (∀ r, finiteAddress (D k).place ν i b d N r = address (D k).place ν i b d r) ∧
      (∀ r s, column principalFour (towers D d k) (finiteAddress (D k).place ν i b d N r) =
        column principalFour (towers D d k) (finiteAddress (D k).place ν i b d N s) ↔
        SameColumn ν i b r s) := by
  intro d
  obtain ⟨T,all⟩ := eventually_atTop.mp ((eventually_all_finset births).mpr
    (fun b _ => width_stable ν i b))
  refine ⟨T,?_⟩
  intro N seen b hb k
  have eq (r) : finiteAddress (D k).place ν i b d N r = address (D k).place ν i b d r := by
    rw [finiteAddress,all N seen b hb]
    rfl
  refine ⟨eq,?_⟩
  intro r s
  rw [eq,eq]
  exact exact_labels (D k).place ν i b d (Finset.le_sup hb) r s

theorem route_eq (ν : History.Law) (i b d r s : ℕ) (fits : width ν i b ≤ d) (n : ℕ) :
    route D ν i b d r (n+1) = route D ν i b d s (n+1) ↔ SameColumn ν i b r s := by
  have eq (k) : address (D k).place ν i b d r = address (D k).place ν i b d s ↔
      SameColumn ν i b r s := by
    rw [← exact_labels (D k).place ν i b d fits, (column_injective _ _).eq_iff]
  constructor
  · intro h
    have e := congrArg (Prod.fst (α := Option (Cosets (towers D d n)))
      (β := Paths (towers D d) n)) h
    exact (eq n).mp (Option.some.inj e)
  intro h
  have all (m) : route D ν i b d r m = route D ν i b d s m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [route,route,(eq m).mpr h,ih]
  exact all (n+1)

/-- Use the very same infinite address for the finite test at every word
length. A failed test is witnessed by a spin or middle row of that history.
The statement concerns the source Hecke action on the grouped sections. -/
theorem history_test (seed : Chart A) (bad : Finset (Surface.Place ℚ))
    (ν : History.Law) (i b d r : ℕ) :
    let S := schedule (frames seed) bad
    let t := towers S d
    let a := addressed S ν i b d r
    ∀ n, let B := evaluate t n
      (adelic (level t n) (thetaTranslate (move t n) (a.val n).1).val ≠ 0) ∧
      ∃ N : ℕ, ∃ plan : List (Probe × Source),
        plan.length ≤ Fintype.card (Word n) ∧
        (∀ z ∈ plan, z.1.1 < N ∧ (S z.1.1).slot ≠ 0 ∧ observed S a z.1 z.2 = 1) ∧
        (∀ f ∈ SheetSelection.space B, (∀ k < N, matchesAt (S k) f) ↔ allMatch A bad f) ∧
        ((∃ c : Word n → ℂ, let f := ∑ j, c j • B j
          adelic principalFour f.val ≠ 0 ∧ (∃ J, realizes principalFour f.val J) ∧
          allMatch A bad f ∧
          adelic principalFour f.val = ∑ y : Paths t n, c (chosen t n y) •
            adelic (level t n) (thetaTranslate (move t n) y).val) ∨
         (∀ f ∈ SheetSelection.space B, f ≠ 0 → ∃ z ∈ plan, observed S a z.1 f ≠ 0)) := by
  intro S t a n B
  obtain ⟨h,_,N,plan,size,pivots,tests,_,outcome⟩ :=
    joint_lift (frames seed) bad t n (a.val n).1
  have same : observed S h = observed S a :=
    (observed_eq S h).trans (observed_eq S a).symm
  rw [same] at pivots outcome
  refine ⟨thetaTranslate_nonzero _ _,N,plan,size,?_,fun f hf =>
    (tests f hf).trans (all_frames bad seed f),?_⟩
  · intro z hz
    obtain ⟨small,_,one⟩ := pivots z hz
    refine ⟨small,central_free bad S z.1 z.2 ?_,one⟩
    rw [← observed_eq S a,one]
    exact one_ne_zero
  rcases outcome with ⟨c,live,rep,eq,expansion⟩|absent
  · exact Or.inl ⟨c,live,rep,(all_frames bad seed _).mp eq,expansion⟩
  exact Or.inr absent

open ArithmeticDiagram

/-- All three genuine operators at the whole product level, for every
available frame. The same projection is used for every cut and birth. -/
def refinedMatch (A : Surface.Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] (bad : Finset (Surface.Place ℚ))
    (t : ℕ → GroupAt) (n : ℕ) (f : MultiPrime.Lift t n) : Prop :=
  ∀ (p : Nat.Primes) (basis : MultiPrime.Frame A p) (v : Surface.Away ℚ p.val bad) (j : Fin 3),
    sectionHecke (level t n) (heckeElement ℚ p.val bad (v,j)) f.val =
      Surface.readback bad (Radial.system (Surface.spinFactor A basis bad)) (v,j) • f.val

theorem refined_eq (seed : Chart A) (bad : Finset (Surface.Place ℚ))
    (t : ℕ → GroupAt) (n : ℕ) (f : MultiPrime.Lift t n) :
    joint (schedule (frames seed) bad) t n f ↔ refinedMatch A bad t n f := by
  let good (c : Chart A) := ∀ (v : Surface.Away ℚ c.p.val bad) (j : Fin 3),
    sectionHecke (level t n) (heckeElement ℚ c.p.val bad (v,j)) f.val =
      Surface.readback bad (Radial.system (Surface.spinFactor A c.basis bad)) (v,j) • f.val
  constructor
  · intro h p basis
    have all (i : ℕ) : good (frames seed i) := by
      intro v j
      obtain ⟨k,hk⟩ := covers (frames seed) i v j
      let eig (a : Datum A bad) :=
        sectionHecke (level t n) a.op f.val = a.target • f.val
      have e : eig ((frames seed i).atPlace v j) := (congrArg eig hk).mp (h k)
      unfold eig at e
      rw [Datum.readback] at e
      exact e
    have someFrame : Nonempty (MultiPrime.Frame A p) := ⟨basis⟩
    have eq : frames seed p.val = ⟨p,Classical.choice someFrame⟩ := by
      rw [frames,dif_pos p.property]
      change atPrime seed p = _
      rw [atPrime,dif_pos someFrame]
    rw [(frame_independent bad p basis (Classical.choice someFrame)).2.2]
    exact (congrArg good eq).mp (all p.val)
  intro h k
  let a := schedule (frames seed) bad k
  rw [Datum.readback]
  exact h a.p a.basis a.place a.slot

abbrev Slots (ν : History.Law) (i : ℕ) (births : Finset ℕ) :=
  Σ b : ↥births, Fin (width ν i b.val)

def population (ν : History.Law) (i : ℕ) (births : Finset ℕ) (n : ℕ)
    (x : Slots ν i births) : MultiPrime.Lift (towers D (births.sup (width ν i))) n :=
  translated _ n (route D ν i x.1.val (births.sup (width ν i)) x.2.val n)

theorem population_cut (ν : History.Law) (i : ℕ) (births : Finset ℕ) (n : ℕ)
    (b : ↥births) (r : ℕ) :
    let d := births.sup (width ν i)
    population D ν i births n ⟨b,Horizon.slot ν i b.val r⟩ =
      translated (towers D d) n ((addressed D ν i b.val d r).val n).1 := by
  intro d
  have eq : route D ν i b.val d (Horizon.slot ν i b.val r).val n =
      route D ν i b.val d r n := by
    cases n with
    | zero => rfl
    | succ k =>
      apply (route_eq D ν i b.val d _ r (Finset.le_sup b.property) k).mpr
      rw [← profile_eq,← Horizon.slot_eq,Fin.ext_iff]
      exact min_eq_left (min_le_right _ _)
  exact congrArg (translated (towers D d) n) eq

def Projected (A : Surface.Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (bad : Finset (Surface.Place ℚ)) (t : ℕ → GroupAt) (n : ℕ)
    {I : Type} [Fintype I] (B : I → MultiPrime.Lift t n)
    (P : Module.End ℂ (MultiPrime.Lift t n)) (x : I) : Prop :=
  let f := P (B x)
  adelic (level t n) f.val ≠ 0 ∧ (∃ J, realizes (level t n) f.val J) ∧
    refinedMatch A bad t n f ∧ ∃ c : I → ℂ, f = ∑ y, c y • B y

/-- At a fixed common level, all sufficiently deep finite tests of the
realized eigenvalues decide nonvanishing of the projection. Each accepted
packet has a unique continuation. Its eigenvalues are read on one nonzero
projected section simultaneously at every precision. -/
theorem shared_projection (seed : Chart A) (bad : Finset (Surface.Place ℚ))
    (ν : History.Law) (i : ℕ) (births : Finset ℕ) (n : ℕ) :
    let d := births.sup (width ν i)
    let S := schedule (frames seed) bad
    let t := towers S d
    let B := population S ν i births n
    ∃ (M : ℕ) (plan : List (Probe × MultiPrime.Lift t n)),
      plan.length ≤ Fintype.card (Slots ν i births) ∧
      ∀ (b : ↥births) (r : ℕ), let a := addressed S ν i b.val d r
        let R := actionRow S t n a
        let P := SheetSelection.run R plan
        let X := translated t n (a.val n).1
        adelic (level t n) X.val ≠ 0 ∧
        refinedMatch A bad t n (P X) ∧
        P X + ((corrections R plan).map (fun z => R z.1 X • z.2)).sum = X ∧
        (∀ m ≥ M, (Nonempty (Carrier.Level t n B S m) ↔ ∃ x, Projected A bad t n B P x) ∧
          ∀ z : Carrier.Level t n B S m, ∃! h : Thread (Carrier.down t n B S), h.val m = z) ∧
        ((∃! h : Thread (Carrier.down t n B S), ∃ x, Projected A bad t n B P x ∧
          ∀ m (j : Fin m), Carrier.eigen t n (S j.val) (P (B x)) (((h.val m).val j).val)) ∨
         ∃ m, IsEmpty (Carrier.Level t n B S m)) := by
  intro d S t B
  let a₀ := addressed S ν i 0 d 0
  obtain ⟨plan,size,_,image,fix⟩ := SheetSelection.select (actionRow S t n a₀) Finset.univ B
    (fun x h => (h (Finset.mem_univ x)).elim)
  obtain ⟨M,stable⟩ := Carrier.stabilization t n B S
  refine ⟨M,plan,size,?_⟩
  intro b r a R P X
  have eq : actionRow S t n a₀ = R := by
    funext z
    apply LinearMap.ext
    intro f
    exact (action_eq S t n a₀ z f).trans (action_eq S t n a z f).symm
  rw [eq] at image fix
  have hit (x : Slots ν i births) : P (B x) ∈ SheetSelection.space B ∧ joint S t n (P (B x)) := by
    have mem : P (B x) ∈ SheetSelection.space (P ∘ B) :=
      Submodule.subset_span (Set.mem_range_self (f := P ∘ B) x)
    obtain ⟨inside,rows⟩ := (image _).mp mem
    exact ⟨inside,(joint_eq S t n a _).mp rows⟩
  have live : Carrier.Realized t n B S ↔ ∃ x, Projected A bad t n B P x := by
    constructor
    · rintro ⟨f,hf,nz,_,all⟩
      have fixed : P f = f := fix f hf fun z _ => (joint_eq S t n a f).mpr all z.1
      have someLive : ∃ x, P (B x) ≠ 0 := by
        by_contra! dead
        have sub : SheetSelection.space B ≤ LinearMap.ker P :=
          Submodule.span_le.mpr (by rintro _ ⟨x,rfl⟩; exact dead x)
        have zero : f = 0 := fixed.symm.trans (sub hf)
        exact nz (by rw [zero,Submodule.coe_zero,map_zero])
      obtain ⟨x,hx⟩ := someLive
      have ne : (P (B x)).val ≠ 0 := fun zero => hx (Subtype.ext zero)
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hit x).1
      exact ⟨x,fun zero => ne (adelic_injective _ (zero.trans (map_zero _).symm)),
        section_constituent _ _ ne,(refined_eq seed bad t n _).mp (hit x).2,c,hc.symm⟩
    rintro ⟨x,nz,rep,_,_⟩
    exact ⟨P (B x),(hit x).1,nz,rep,(hit x).2⟩
  have inPop : B ⟨b,Horizon.slot ν i b.val r⟩ = X := population_cut S ν i births n b r
  have localHit : joint S t n (P X) := by
    rw [← inPop]
    exact (hit _).2
  refine ⟨thetaTranslate_nonzero _ _,(refined_eq seed bad t n _).mp localHit,
    correction_sum R X plan,fun m hm =>
      ⟨(stable m hm).1.trans live,(stable m hm).2⟩,?_⟩
  rcases Carrier.survival t n B S with ⟨h,⟨f,hf,nz,rep,full,_⟩,_⟩|empty
  · obtain ⟨x,hx⟩ := live.mp ⟨f,hf,nz,rep,full⟩
    left
    refine ⟨h,⟨x,hx,?_⟩,fun _ _ => Subsingleton.elim _ _⟩
    intro m j
    rw [Carrier.exact_value]
    exact Subtype.ext ((hit x).2 j.val)
  exact Or.inr empty

#print axioms unique_address
#print axioms all_labels
#print axioms route_eq
#print axioms history_test
#print axioms refined_eq
#print axioms population_cut
#print axioms shared_projection

/-- An actual translated theta section supplies the first carrier. -/
theorem initial_level (ν : History.Law) (i : ℕ) (births : Finset ℕ) (n : ℕ) :
    let t := towers D (births.sup (width ν i))
    let B := population D ν i births n
    Nonempty (Carrier.Level t n B D 0) ↔ births.Nonempty := by
  intro t B
  constructor
  · rintro ⟨z⟩
    obtain ⟨f,hf,nz,_⟩ := z.property.1
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
    by_contra none
    have void : IsEmpty (Slots ν i births) :=
      ⟨fun x => none ⟨x.1.val,x.1.property⟩⟩
    exact nz (hc.symm.trans (Fintype.sum_empty _))
  rintro ⟨b,hb⟩
  let x : Slots ν i births := ⟨⟨b,hb⟩,Horizon.slot ν i b 0⟩
  have nz : B x ≠ 0 := by
    have live : adelic (level t n) (B x).val ≠ 0 := thetaTranslate_nonzero _ _
    intro e
    exact live (by rw [e,Submodule.coe_zero,map_zero])
  exact ⟨⟨fun j => Fin.elim0 j,
    ⟨B x,Submodule.subset_span (Set.mem_range_self x),nz,fun j => Fin.elim0 j⟩,
    fun j => Fin.elim0 j⟩⟩

universe v
attribute [local instance] Modes.dimSpace
open Polynomial SheetSelection
section Transfer
variable {V I T : Type} [AddCommGroup V] [Module ℂ V] [Fintype I]
  {B : I → V} {R : T → V →ₗ[ℂ] ℂ}

def unitMultiplicity (C : Modes.Count B R) := C.P.charpoly.rootMultiplicity 1
def exactTransfer (C : Modes.Count B R) (c : ℕ) : Prop :=
  ∀ K : ℕ, ∀ x : space B, (C.P^(K+1)) x = C.P x ∧
    LinearMap.trace ℂ (space B) (C.P^(K+1)) = (c : ℂ)
theorem exactTransfer_count (C : Modes.Count B R) : exactTransfer C (Modes.multiplicity B R) :=
  Modes.exact_gap B R C
end Transfer

/-- At an empty level each nonzero combination fails an actual spin or
middle test, even allowing every integral lift of its finite residue. -/
theorem finite_failure (ν : History.Law) (i : ℕ) (births : Finset ℕ) (n m : ℕ) :
    let t := towers D (births.sup (width ν i))
    let B := population D ν i births n
    IsEmpty (Carrier.Level t n B D m) ↔
      ∀ f ∈ space B, f ≠ 0 → ∃ j : Fin m, (D j.val).slot ≠ 0 ∧
        ∀ z : Carrier.ScalarAt (D j.val),
          PadicInt.toZModPow m z = PadicInt.toZModPow m (D j.val).value →
          ¬ Carrier.eigen t n (D j.val) f z := by
  intro t B
  have central (a : Datum A bad) (zero : a.slot = 0) (f) (hf : f ∈ space B) :
      Carrier.eigen t n a f a.value := by
    apply Subtype.ext
    change sectionHecke (level t n) a.op f.val = a.target • f.val
    induction hf using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨x,rfl⟩ := hm
      unfold Datum.op Datum.target Datum.value
      rw [zero]
      exact SurfaceMatch.translated_central A a.basis bad (move t n)
        (route D ν i x.1.val (births.sup (width ν i)) x.2.val n) a.place
    | zero => rw [Submodule.coe_zero,map_zero,smul_zero]
    | add x y _ _ hx hy => rw [Submodule.coe_add,map_add,hx,hy,smul_add]
    | smul c x _ hx => rw [Submodule.coe_smul_of_tower,map_smul,hx,smul_comm]
  constructor
  · intro empty f hf nz
    by_contra miss
    have chooseVal (j : Fin m) : ∃ z : Carrier.ScalarAt (D j.val),
        PadicInt.toZModPow m z = PadicInt.toZModPow m (D j.val).value ∧
          Carrier.eigen t n (D j.val) f z := by
      by_cases h : (D j.val).slot = 0
      · exact ⟨_,rfl,central (D j.val) h f hf⟩
      by_contra no
      exact miss ⟨j,h,fun z eq eigen => no ⟨z,eq,eigen⟩⟩
    choose z hz using chooseVal
    exact empty.false ⟨fun j => ⟨z j,f,hf,nz,(hz j).2⟩,
      ⟨f,hf,nz,fun j => (hz j).2⟩,fun j => (hz j).1⟩
  intro failAt
  constructor
  intro z
  obtain ⟨f,hf,nz,hit⟩ := z.property.1
  obtain ⟨j,_,miss⟩ := failAt f hf nz
  exact miss _ (z.property.2 j) (hit j)

/-- At a shared place the actual Hecke operator has one scalar on
the nonzero section, even across different coefficient primes. -/
def jointScalars (A : Surface.Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] (bad : Finset (Surface.Place ℚ)) : Prop :=
  ∀ x y : Datum A bad, x.place.val = y.place.val → x.slot = y.slot →
    x.target = y.target

theorem joint_scalars (bad : Finset (Surface.Place ℚ)) (t : ℕ → GroupAt) (n : ℕ)
    (f : MultiPrime.Lift t n) (live : adelic (level t n) f.val ≠ 0)
    (hit : refinedMatch A bad t n f) : jointScalars A bad := by
  have act (x : Datum A bad) : sectionHecke (level t n) x.op f.val = x.target • f.val := by
    rw [Datum.readback]
    exact hit x.p x.basis x.place x.slot
  intro x y same j
  have op : x.op = y.op := by
    obtain ⟨p,bp,⟨v,hv⟩,l⟩ := x
    obtain ⟨q,bq,⟨w,hw⟩,k⟩ := y
    change v = w at same
    change l = k at j
    subst w
    subst k
    rfl
  have e := act x
  rw [op] at e
  have zero : (x.target - y.target) • f.val = 0 :=
    (_root_.sub_smul x.target y.target f.val).trans (sub_eq_zero.mpr (e.symm.trans (act y)))
  exact sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right
    (fun z => live (by rw [z,map_zero])))

/-- Evaluate the surface operators on the single quotient generator
using the full double coset, at all coefficient primes. -/
def constituentReadings (A : Surface.Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] (bad : Finset (Surface.Place ℚ))
    (t : ℕ → GroupAt) (n : ℕ) (J : Ideal (Operators ℂ (Global ℚ))) : Prop :=
  J.mkQ 1 ≠ 0 ∧ ∀ x : Datum A bad,
    let L := level t n
    (∑ j : Sheets L x.op, atom ℂ ((1 : Arch ℚ),(Quotient.out j).val * x.op)) • J.mkQ 1 =
      (algebraMap ℂ (Operators ℂ (Global ℚ)) x.target) • J.mkQ 1

theorem on_generator (bad : Finset (Surface.Place ℚ)) (t : ℕ → GroupAt) (n : ℕ)
    (f : MultiPrime.Lift t n) (hit : refinedMatch A bad t n f)
    (J : Ideal (Operators ℂ (Global ℚ))) (rep : realizes (level t n) f.val J) :
    constituentReadings A bad t n J := by
  let L := level t n
  refine ⟨rep.2.2.1,?_⟩
  intro x
  have cover : Function.Bijective (fun j : Sheets L x.op =>
      (QuotientGroup.mk (Quotient.out j) : Sheets L x.op)) := by
    rw [show (fun j : Sheets L x.op => (QuotientGroup.mk (Quotient.out j) : Sheets L x.op)) =
      id from funext fun _ => Quotient.out_eq' _]
    exact Function.bijective_id
  apply rep.2.2.2.2.2 x.op (fun j : Sheets L x.op => Quotient.out j) cover x.target
  rw [Datum.readback]
  exact hit x.p x.basis x.place x.slot

/-- Exact count of the mode retained on each shared Wilson span. The
polynomial and the transfer powers refer to the projection acting on
sections. No choice of a basis of independent Wilson slots is required. -/
theorem wilson_exact_gap (seed : Chart A) (bad : Finset (Surface.Place ℚ))
    (ν : History.Law) (i : ℕ) (births : Finset ℕ) (n b r : ℕ) :
    let S := schedule (frames seed) bad
    let d := births.sup (width ν i)
    let t := towers S d
    let B := population S ν i births n
    let R := actionRow S t n (addressed S ν i b d r)
    let F := Carrier.down t n B S
    CompleteSurvival.{0,v} F ∧
    (∀ b' r', R = actionRow S t n (addressed S ν i b' d r')) ∧
    (∀ k, Set.Subsingleton (stableImage F k)) ∧
    ∃ (C : Modes.Count B R) (M : ℕ),
      let c := unitMultiplicity C
      exactTransfer C c ∧
      (∀ m ≥ M, (Nonempty (Carrier.Level t n B S m) ↔ 0 < c) ∧
        ∀ z : Carrier.Level t n B S m, ∃! h : Thread F, h.val m = z) ∧
      ((0 < c ∧ ∃! h : Thread F, ∃ f ∈ space B,
        adelic (level t n) f.val ≠ 0 ∧
        (∃ J, realizes (level t n) f.val J ∧ constituentReadings A bad t n J) ∧
        refinedMatch A bad t n f ∧ jointScalars A bad ∧
        (∀ m (j : Fin m), Carrier.eigen t n (S j.val) f (((h.val m).val j).val)) ∧
        (∃ u : Slots ν i births → ℂ, ∑ x, u x • B x = f) ∧
        SheetSelection.run R C.plan f = f) ∨
       (c = 0 ∧ (∃! m, FirstEmpty (Carrier.Level t n B S) m ∧
         (0 < m ↔ births.Nonempty) ∧
         ∀ f ∈ space B, f ≠ 0 → ∃ j : Fin m, (S j.val).slot ≠ 0 ∧
           ∀ z : Carrier.ScalarAt (S j.val),
             PadicInt.toZModPow m z = PadicInt.toZModPow m (S j.val).value →
             ¬ Carrier.eigen t n (S j.val) f z) ∧
         (∀ k, stableImage F k = ∅) ∧
         Module.finrank ℂ (LinearMap.range (Modes.tests B R C.plan)) =
           Module.finrank ℂ (space B))) := by
  intro S d t B R F
  obtain ⟨full,⟨C⟩,⟨M,cutoff⟩,one,split⟩ :=
    Carrier.complete_modes.{v} t n B S (addressed S ν i b d r)
  refine ⟨full,?_,one,C,M,?_⟩
  · intro b' r'
    funext z
    apply LinearMap.ext
    intro f
    exact (action_eq S t n _ z f).trans (action_eq S t n _ z f).symm
  intro c
  have root : c = Modes.multiplicity B R := C.root
  rw [root]
  refine ⟨exactTransfer_count C,cutoff,?_⟩
  rcases split with ⟨pos,h,⟨f,hf,live,rep,hit,vals⟩,_⟩|⟨zero,⟨m,first,uniq⟩,void⟩
  · have fixed : C.P ⟨f,hf⟩ = ⟨f,hf⟩ :=
      (C.fixed_iff _).mpr ((joint_eq S t n (addressed S ν i b d r) f).mpr hit)
    have self : SheetSelection.run R C.plan f = f :=
      (C.step ⟨f,hf⟩).symm.trans (congrArg Subtype.val fixed)
    have actual := (refined_eq seed bad t n f).mp hit
    obtain ⟨J,hJ⟩ := rep
    exact Or.inl ⟨pos,h,⟨f,hf,live,⟨J,hJ,on_generator bad t n f actual J hJ⟩,actual,
      joint_scalars bad t n f live actual,vals,
      (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf,self⟩,fun _ _ => Subsingleton.elim _ _⟩
  right
  have rank := C.balance
  rw [zero,zero_add] at rank
  refine ⟨zero,⟨m,⟨first,?_,(finite_failure S ν i births n m).mp (first.2 m le_rfl)⟩,fun k hk => uniq k hk.1⟩,void,rank⟩
  have initial : Nonempty (Carrier.Level t n B S 0) ↔ births.Nonempty := initial_level S ν i births n
  rw [← initial]
  refine ⟨first.1 0,?_⟩
  intro live
  exact lt_of_not_ge fun le => live.elim (first.2 0 le).false

#print axioms initial_level
#print axioms finite_failure
#print axioms joint_scalars
#print axioms on_generator
#print axioms wilson_exact_gap

open MultiPrime.Support

def wordClass (d : ℕ) : ℕ → Component
  | 0 => 1
  | n+1 => component (towers D d n) * wordClass d n

theorem route_class (ν : History.Law) (i b d r n : ℕ) :
    component (move (towers D d) n (route D ν i b d r n)) = wordClass D d n := by
  induction n with
  | zero => exact component.map_one
  | succ n ih =>
    rw [move_component]
    exact congrArg (component (towers D d n) * ·) ih

theorem population_empty (k h : ℕ) (test : detects bad (D k))
    (digit : PadicInt.toZModPow h (D k).value ≠ 0)
    (ν : History.Law) (i : ℕ) (births : Finset ℕ) (n : ℕ) :
    let d := births.sup (width ν i)
    let t := towers D d
    let B := population D ν i births n
    ∀ m ≥ max (k+1) h, IsEmpty (Carrier.Level t n B D m) := by
  intro d t B
  let x : Slots ν i births → Paths t n := fun y => route D ν i y.1.val d y.2.val n
  exact empty_after bad D k h test digit t n x (wordClass D d n)
    (fun y => route_class D ν i y.1.val d y.2.val n)

variable {p : ℕ} [Fact p.Prime]

/-- The two arithmetic conclusions of finite_survival_modularity force
a single detecting spin slot, independently of the Wilson population.
The very same slot and digit work simultaneously at every word depth. -/
theorem scalar_wilson_alternative (seed : Chart A) (torsion : Surface.FirstLevel A p)
    (bad : Finset (Surface.Place ℚ)) :
    ¬ Surface.allComparisons A torsion.basis ∨
    (∃ v, ¬ Surface.commonSpin ℚ A torsion bad v) ∨
    let S := schedule (frames seed) bad
    ∃ k h : ℕ, detects bad (S k) ∧ PadicInt.toZModPow h (S k).value ≠ 0 ∧
    ∀ (ν : History.Law) (i : ℕ) (births : Finset ℕ) (n b r : ℕ),
      let d := births.sup (width ν i)
      let t := towers S d
      let B := population S ν i births n
      let R := actionRow S t n (addressed S ν i b d r)
      let F := Carrier.down t n B S
      CompleteSurvival.{0,v} F ∧
      (∀ m ≥ max (k+1) h, IsEmpty (Carrier.Level t n B S m)) ∧
      (∀ j, stableImage F j = ∅) ∧
      (∃! m, FirstEmpty (Carrier.Level t n B S) m ∧ m ≤ max (k+1) h ∧
        (0 < m ↔ births.Nonempty)) ∧
      Modes.multiplicity B R = 0 ∧
      (∀ C : Modes.Count B R, unitMultiplicity C = 0 ∧ exactTransfer C 0 ∧
        Module.finrank ℂ (LinearMap.range (Modes.tests B R C.plan)) =
          Module.finrank ℂ (space B)) ∧
      (∀ f ∈ space B, refinedMatch A bad t n f → f = 0) := by
  rcases finite_place torsion bad seed with failA|failB|⟨k,h,test,digit⟩
  · exact Or.inl failA
  · exact Or.inr (Or.inl failB)
  right
  right
  intro S
  refine ⟨k,h,test,digit,?_⟩
  intro ν i births n b r d t B R F
  have dead : ∀ m ≥ max (k+1) h, IsEmpty (Carrier.Level t n B S m) :=
    population_empty S k h test digit ν i births n
  have noThread (a : Thread F) : False := (dead _ le_rfl).false (a.val _)
  obtain ⟨full,_,_,C,M,_,_,outcome⟩ := wilson_exact_gap.{v} seed bad ν i births n b r
  rcases outcome with ⟨_,a,_⟩|⟨zero,⟨m,⟨first,pos,_⟩,_⟩,void,_⟩
  · exact (noThread a).elim
  have rank : Modes.multiplicity B R = 0 := C.root.symm.trans zero
  have cap : m ≤ max (k+1) h := le_of_not_gt fun lt =>
    (first.1 _ lt).elim (dead _ le_rfl).false
  refine ⟨full,dead,void,⟨m,⟨first,cap,pos⟩,?_⟩,rank,?_,?_⟩
  · intro j other
    rcases lt_trichotomy j m with lt|eq|lt
    · exact ((first.1 j lt).elim (other.1.2 j le_rfl).false).elim
    · exact eq
    exact ((other.1.1 m lt).elim (first.2 m le_rfl).false).elim
  · intro C'
    have bal := C'.balance
    have transfer := exactTransfer_count C'
    rw [rank,zero_add] at bal
    rw [rank] at transfer
    exact ⟨C'.root.trans rank,transfer,bal⟩
  intro f hf hit
  by_contra nz
  exact (dead _ le_rfl).false (Carrier.pack t n B S f hf nz
    ((refined_eq seed bad t n f).mpr hit) _)

/-- The scalar modularity conclusions cannot all be carried by this
population, even at a single chosen coefficient prime. This quantifies
over the original finite Wilson lifts and every ordering of towers. -/
theorem no_scalar_wilson_lift (torsion : Surface.FirstLevel A p)
    (ν : History.Law) (i : ℕ) (births : Finset ℕ) (n : ℕ) :
    let d := births.sup (width ν i)
    let t := towers D d
    let B := population D ν i births n
    ¬ (Surface.allComparisons A torsion.basis ∧
      (∀ v, Surface.commonSpin ℚ A torsion bad v) ∧
      ∃ f ∈ space B, adelic (level t n) f.val ≠ 0 ∧
        ∀ v : Surface.Away ℚ p bad, sectionHecke (level t n) (ThetaTest.symbol v false) f.val =
          spinValue torsion bad v • f.val) := by
  intro d t B
  rintro ⟨comp,spin,f,hf,live,eig⟩
  rcases separating_place torsion bad with no|⟨v,no⟩|⟨v,flip,ne⟩
  · exact no comp
  · exact no (spin v)
  let x : Slots ν i births → Paths t n := fun y => route D ν i y.1.val d y.2.val n
  have nz : f ≠ 0 := fun h => live (by rw [h,Submodule.coe_zero,map_zero])
  exact ne (scalar_zero v t n x (wordClass D d n) flip
    (fun y => route_class D ν i y.1.val d y.2.val n) f hf nz _ (eig v))

#print axioms no_scalar_wilson_lift
#print axioms route_class
#print axioms population_empty
#print axioms scalar_wilson_alternative

/-- At the same compact open level an eigenfunction with the required
nonzero spin value has an occupied companion sheet at every live argument.
Its two values cannot both come from a single Wilson multiplier class. -/
theorem companion_sheet (torsion : Surface.FirstLevel A p)
    (bad : Finset (Surface.Place ℚ)) :
    ¬ Surface.allComparisons A torsion.basis ∨
    (∃ w, ¬ Surface.commonSpin ℚ A torsion bad w) ∨
    ∃ v : Surface.Away ℚ p bad, ChangesClass v ∧ spinValue torsion bad v ≠ 0 ∧
      ∀ (t : ℕ → GroupAt) (n : ℕ) (f : MultiPrime.Lift t n),
        let L := level t n
        let s := ThetaTest.symbol v false
        sectionHecke L s f.val = spinValue torsion bad v • f.val →
        ∀ g, adelic L f.val g ≠ 0 →
        ∃ j : Sheets L s, let g' := g * (1,(Quotient.out j).val * s)
          adelic L f.val g' ≠ 0 ∧ ∀ u, supported u g → ¬ supported u g' := by
  rcases separating_place torsion bad with no|no|⟨v,flip,nz⟩
  · exact Or.inl no
  · exact Or.inr (Or.inl no)
  refine Or.inr (Or.inr ⟨v,flip,nz,?_⟩)
  intro t n f L s eig g live
  have full : Function.Bijective (fun j : Sheets L s =>
      (QuotientGroup.mk (Quotient.out j) : Sheets L s)) := by
    rw [show (fun j : Sheets L s => (QuotientGroup.mk (Quotient.out j) : Sheets L s)) = id from
      funext fun _ => Quotient.out_eq' _]
    exact Function.bijective_id
  have hit : adelic L (sectionHecke L s f.val) g ≠ 0 := by
    rw [eig,map_smul,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero nz live
  rw [section_translation L s _ full,Finset.sum_apply] at hit
  obtain ⟨j,_,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hit
  refine ⟨j,?_⟩
  intro g'
  refine ⟨ne,?_⟩
  intro u here there
  obtain ⟨q,pos,e⟩ := same_arch here there
  have sub : L ≤ principalFour := inf_le_left
  rw [map_mul,level_one _ (sub (Quotient.out j).property),_root_.one_mul (component s)] at e
  exact flip.2 (residue_one v flip.1 q pos e)

#print axioms companion_sheet
end
end Foundations.Logic.Survival.ExactWilson.SpinHistory
