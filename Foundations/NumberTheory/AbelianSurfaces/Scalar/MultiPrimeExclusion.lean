import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeOccurrence
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeHistory

/-! Regression for the coupled carrier. The previous bookkeeping thread
exists at every stage. Its opposite translate alone never qualifies when
the spin equation at its own place enters the test list. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Carrier
open Betti Betti.ThetaTest Betti.SpinSheets CategoryTheory AlgebraicGeometry
open Foundations.Logic.Survival (Thread)
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] primeFact finiteCosets finer

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)}

theorem single (t : ℕ → GroupAt) (n : ℕ) (f : Lift t n) (a : Datum A bad)
    (z : Label t n (fun _ : Unit => f) a) : eigen t n a f z.val := by
  obtain ⟨g,hg,nz,eq⟩ := z.property
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hg
  rw [Fintype.sum_unique] at hc
  change c () • f = g at hc
  have ne : c () ≠ 0 := fun e => nz (hc.symm.trans (by rw [e,zero_smul]))
  unfold eigen at eq
  rw [← hc,map_smul,smul_comm _ (c ())] at eq
  exact smul_right_injective _ ne eq

theorem excludes (D : ℕ → Datum A bad) (d k : ℕ)
    (hp : 2 < number (D k)) (slot : (D k).slot = 1) :
    let t := spinTowers D (d+1)
    ∃ b : Thread (cut D t),
      (∀ m (i : Fin m), ((b.val m).2 i).val = PadicInt.toZModPow m (D i.val).value) ∧
      ∀ j, let n := k+1+j
        let f := translated t n (b.val n).1
        adelic (level t n) f.val ≠ 0 ∧
        ∀ m > k, IsEmpty (Level t n (fun _ : Unit => f) D m) := by
  intro t
  obtain ⟨b,hb,failures⟩ := permanent_at D d k hp
  refine ⟨b,hb,?_⟩
  intro j n f
  obtain ⟨nz,_,miss⟩ := failures j
  refine ⟨nz,?_⟩
  intro m hm
  constructor
  intro z
  let y : Label t n (fun _ : Unit => f) (D k) := z.val ⟨k,hm⟩
  let c := Surface.complexRead (D k).p.val y.val
  have op : (D k).op = symbol (D k).place false := by
    unfold Datum.op
    rw [slot]
    rfl
  have eq : sectionHecke (level t n) (D k).op f.val = c • f.val :=
    congrArg Subtype.val (single t n f (D k) y)
  rw [op] at eq
  obtain ⟨l,ne⟩ := miss false c
  apply ne
  change adelic (level t n) (sectionHecke (level t n) (symbol (D k).place false) f.val) _ = _
  rw [eq,map_smul]
  rfl

theorem rejected_history (seed : Chart A) (bad : Finset (Surface.Place ℚ))
    (bound d : ℕ) :
    let D := schedule (frames seed) bad
    let t := spinTowers D (d+1)
    ∃ k, bound < number (D k) ∧ ∃ b : Thread (cut D t),
      (∀ m (i : Fin m), ((b.val m).2 i).val = PadicInt.toZModPow m (D i.val).value) ∧
      ∀ j, let n := k+1+j
        let f := translated t n (b.val n).1
        adelic (level t n) f.val ≠ 0 ∧
        ∀ m > k, IsEmpty (Level t n (fun _ : Unit => f) D m) := by
  intro D t
  obtain ⟨v,odd,large⟩ := good_place (frames seed 0).p.val bad bound
  obtain ⟨k,hk⟩ := covers (frames seed) 0 v 1
  have eq : number (D k) = prime v := (congrArg number hk).trans (number_at _ _)
  have one : (D k).slot = 1 := congrArg Datum.slot hk
  exact ⟨k,large.trans_eq eq.symm,excludes D d k (odd.trans_eq eq.symm) one⟩

#print axioms single
#print axioms excludes
#print axioms rejected_history
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Carrier
