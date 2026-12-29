import research.WilsonStableCarrier

/-! The finite-adelic right module of a generator. A section supplies
a simple quotient of its own cyclic submodule. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.Collective
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram SheetSelection
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
abbrev Readings := Global ℚ → ℂ

def finiteRight : GroupAt →* Module.End ℂ Readings :=
  (rightRegular (Global ℚ)).comp
    { toFun := fun a => (1,a)
      map_one' := rfl
      map_mul' := fun _ _ => Prod.ext (one_mul _).symm rfl }

def cyclic (v : Readings) := space (fun a => finiteRight a v)

theorem cyclic_self (v : Readings) : v ∈ cyclic v := by
  apply Submodule.subset_span
  refine ⟨1,?_⟩
  exact congrArg (fun T : Module.End ℂ Readings => T v) (map_one finiteRight)

private theorem orbit_le {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (π : G →* Module.End ℂ V) {v w : V} (h : w ∈ space (fun a => π a v)) :
    space (fun a => π a w) ≤ space (fun a => π a v) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  let U := space (fun g => π g v)
  have stable : U ≤ U.comap (π a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    change π a (π b v) ∈ U
    have eq : π (a*b) v = π a (π b v) := by rw [map_mul,Module.End.mul_apply]
    exact Submodule.subset_span (Set.mem_range.mpr ⟨a*b,eq⟩)
  exact stable h

theorem cyclic_le {v w : Readings} (h : w ∈ cyclic v) : cyclic w ≤ cyclic v :=
  orbit_le finiteRight h

variable (A : Surface.Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (bad : Finset (Surface.Place ℚ)) (t : ℕ → GroupAt) (N : ℕ)
local notation "V₀" => MultiPrime.Lift t N

def reading : V₀ →ₗ[ℂ] Readings :=
  (adelic (level t N)).comp (analyticSections (level t N)).subtype

def inModule (v : Readings) : Submodule ℂ V₀ :=
  (cyclic v).comap (reading t N)

private theorem cover (L : Subgroup GroupAt) (u : GroupAt) :
    Function.Bijective (fun j : Sheets L u =>
      (QuotientGroup.mk (Quotient.out j) : Sheets L u)) := by
  rw [show (fun j : Sheets L u => (QuotientGroup.mk (Quotient.out j) : Sheets L u)) =
    id from funext fun _ => Quotient.out_eq' _]
  exact Function.bijective_id

theorem module_stable (v : Readings) : HeckeStable A bad t N (inModule t N v) := by
  intro a f hf
  change adelic (level t N) (sectionHecke (level t N) a.op f.val) ∈ cyclic v
  rw [section_translation _ _ _ (cover _ _)]
  apply Submodule.sum_mem
  intro j _
  exact cyclic_le (v := v) (w := reading t N f) hf
    (Submodule.subset_span (Set.mem_range_self ((Quotient.out j).val * a.op)))

/-- A constituent for the finite part alone, retaining the action of
all the prescribed Hecke sums on one nonzero class. -/
def OccursIn (v : Readings) : Prop :=
  ∃ w : Readings, cyclic w ≤ cyclic v ∧ w ≠ 0 ∧
    ∃ J : Ideal (Operators ℂ GroupAt), Betti.relations finiteRight w ≤ J ∧
      IsSimpleModule (Operators ℂ GroupAt) (Constituent J) ∧ J.mkQ 1 ≠ 0 ∧
      (∀ k : level t N, atom ℂ k.val • J.mkQ 1 = J.mkQ 1) ∧
      ∀ x : Datum A bad,
        (∑ j : Sheets (level t N) x.op, atom ℂ ((Quotient.out j).val * x.op)) • J.mkQ 1 =
          (algebraMap ℂ (Operators ℂ GroupAt) x.target) • J.mkQ 1

theorem occurs_in {v : Readings} {f : V₀} (mem : f ∈ inModule t N v)
    (live : adelic (level t N) f.val ≠ 0) (hit : refinedMatch A bad t N f) :
    OccursIn A bad t N v := by
  let w := adelic (level t N) f.val
  obtain ⟨J,le,simple,one⟩ := simple_quotient finiteRight w live
  refine ⟨w,cyclic_le mem,live,J,le,simple,one,?_,?_⟩
  · intro k
    have eq := operator_relation finiteRight w le (atom ℂ k.val) 1 (by
      rw [atom,MonoidAlgebra.lift_of,map_one,Module.End.one_apply]
      exact funext fun g => (adelic_laws (level t N) f.val).2.1 g k.val k.property)
    exact eq.trans (one_smul _ _)
  intro x
  refine eigen_quotient finiteRight w le (fun j : Sheets (level t N) x.op => (Quotient.out j).val * x.op) x.target ?_
  have eq : sectionHecke (level t N) x.op f.val = x.target • f.val := by
    rw [Datum.readback]
    exact hit x.p x.basis x.place x.slot
  exact (section_translation (level t N) x.op _ (cover _ _) f.val).symm.trans
    (by rw [eq,map_smul])

open Foundations.Substitutions.Evolution HistorySupport LorentzChart
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly Waiting Horizon
open PisotSpec.AdelicSadic
variable (seed : Chart A) {F : Family 4} (O : Observer F) (s : F.ι) (k : ℕ) (y : Event 3)
    (ν : History.Law) (i : ℕ) (bs : Finset ℕ) (n m : ℕ)
local notation "S" => schedule (frames seed) bad
local notation "Θ" => adelic principalFour thetaBase.val

theorem population_cyclic (D : ℕ → Datum A bad) :
    space (sectionsAt D O s k y ν i bs n m) ≤ inModule (shiftSeq D ν i bs n) (n+m) Θ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  change adelic (level (shiftSeq D ν i bs n) (n+m)) (sectionsAt D O s k y ν i bs n m z).val ∈ cyclic Θ
  apply Submodule.subset_span
  let t₀ := towerSeq D ν i bs
  exact ⟨advance D t₀ n m z.val.2 * move t₀ n (routeAt D ν i bs n z.val.1),
    funext fun g => (lift_eval D t₀ n (routeAt D ν i bs n) m z.val g).symm⟩

theorem theta_hull :
    let t₀ := shiftSeq S ν i bs n
    heckeHull A bad t₀ (n+m) (sectionsAt S O s k y ν i bs n m) ≤ inModule t₀ (n+m) Θ := by
  intro t₀
  exact (hull_le A bad t₀ (n+m) _ (module_stable A bad t₀ (n+m) Θ)).mpr
    (population_cyclic A bad O s k y ν i bs n m S)

theorem matched_theta {f : MultiPrime.Lift (shiftSeq S ν i bs n) (n+m)}
    (h : Matched seed bad (shiftSeq S ν i bs n) (n+m) (sectionsAt S O s k y ν i bs n m) f) :
    OccursIn A bad (shiftSeq S ν i bs n) (n+m) Θ :=
  occurs_in A bad _ _ (population_cyclic A bad O s k y ν i bs n m S h.1) h.2.1 h.2.2.1

#print axioms cyclic_self
#print axioms cyclic_le
#print axioms module_stable
#print axioms occurs_in
#print axioms population_cyclic
#print axioms theta_hull
#print axioms matched_theta
end
end Foundations.Logic.Survival.ExactWilson.Local.Collective
