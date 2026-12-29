import research.WilsonPopulationRank

/-! Exact collective cancellation on finite evaluation lists, using a
single coefficient vector on a common list of records at every slot.
The list of probes can be chosen after the population has been fixed. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.Collective
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram SheetSelection
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
open Module
section Linear
variable {V I J : Type} [AddCommGroup V] [Module ℂ V] [Fintype I] [Fintype J]

private theorem sum_live (x : I) (b : I → V) (nz : b x ≠ 0) :
    ∃ d : I → ℂ, (∀ i, d i ≠ 0) ∧ ∑ i, d i • b i ≠ 0 := by
  by_cases dead : ∑ i, b i = 0
  · let d := fun i : I => (1 : ℂ) + if i = x then 1 else 0
    refine ⟨d,?_,?_⟩
    · intro i
      by_cases h : i = x <;> simp [h,d]
    simpa [d,add_smul,ite_smul,Finset.sum_add_distrib,dead] using nz
  exact ⟨fun _ => 1,fun _ => one_ne_zero,by simpa using dead⟩

theorem common_weights (x : I) {r : ℕ} (big : Fintype.card I * Fintype.card J < r)
    (B : I → Fin r → V) (ind : ∀ i, LinearIndependent ℂ (B i))
    (R : J → V →ₗ[ℂ] ℂ) :
    ∃ (w : Fin r → ℂ) (d : I → ℂ), let b := fun i => ∑ h, w h • B i h
      w ≠ 0 ∧ (∀ i, d i ≠ 0 ∧ b i ≠ 0 ∧ ∀ j, R j (b i) = 0) ∧
      (∑ i, d i • b i) ≠ 0 ∧ ∀ j, R j (∑ i, d i • b i) = 0 := by
  let A : (Fin r → ℂ) →ₗ[ℂ] (I × J → ℂ) :=
    LinearMap.pi fun ij => (R ij.2).comp (Fintype.linearCombination ℂ (B ij.1))
  have less : finrank ℂ (I × J → ℂ) < finrank ℂ (Fin r → ℂ) := by
    rw [finrank_pi,finrank_pi,Fintype.card_prod,Fintype.card_fin]
    exact big
  obtain ⟨w,kill,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (A.ker_ne_bot_of_finrank_lt less)
  let b := fun i => ∑ h, w h • B i h
  have ne (i : I) : b i ≠ 0 :=
    fun zero => nz (funext (Fintype.linearIndependent_iff.mp (ind i) w zero))
  have tests (i : I) (j : J) : R j (b i) = 0 :=
    congrFun (LinearMap.mem_ker.mp kill) (i,j)
  obtain ⟨d,full,alive⟩ := sum_live x b (ne x)
  refine ⟨w,d,nz,fun i => ⟨full i,ne i,tests i⟩,alive,?_⟩
  intro j
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul,tests,smul_zero]

theorem probe_plan {Z : Type} (B : I → V) (R : Z → V →ₗ[ℂ] ℂ) (C : Modes.Count B R)
    {f : V} (inside : f ∈ space B) (passes : ∀ t ∈ C.plan, R t.1 f = 0) :
    ∀ z, R z f = 0 := by
  let x : space B := ⟨f,inside⟩
  have fixes (l : List (Z × V)) (h : ∀ t ∈ l, R t.1 f = 0) : SheetSelection.run R l f = f := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      obtain ⟨z,w⟩ := t
      have zero : R z f = 0 := h (z,w) List.mem_cons_self
      rw [SheetSelection.run_cons,zero,zero_smul,sub_zero]
      exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
  have exactFix : C.P x = x := Subtype.ext ((C.step x).trans (fixes _ passes))
  exact (C.fixed_iff x).mp exactFix

def SampleOn {Q : Type} {r : ℕ} (B : Q → V) (rows : I → Fin r → Q)
    (R : J → V →ₗ[ℂ] ℂ) : Prop :=
    ∃ (u : Fin r → ℂ) (b : I → ℂ),
      let each := fun x => ∑ h, u h • B (rows x h)
      let f := ∑ x, b x • each x
      u ≠ 0 ∧ (∀ x, b x ≠ 0 ∧ each x ≠ 0 ∧ ∀ h, R h (each x) = 0) ∧
      f ∈ space B ∧ f ≠ 0 ∧ (∀ h, R h f = 0)

theorem sample_on {Q : Type} {q : ℕ} (x : I) (B : Q → V)
    (rows : I → Fin (Fintype.card I * q + 1) → Q)
    (indep : ∀ i, LinearIndependent ℂ (B ∘ rows i))
    (R : Fin q → V →ₗ[ℂ] ℂ) : SampleOn B rows R := by
  have big : Fintype.card I * Fintype.card (Fin q) < Fintype.card I * q + 1 := by
    rw [Fintype.card_fin]; exact Nat.lt_succ_self _
  obtain ⟨u,b,nz,alive,nonzero,passes⟩ :=
    common_weights (V := V) x big (fun i => B ∘ rows i) indep R
  refine ⟨u,b,nz,alive,?_,nonzero,passes⟩
  refine Submodule.sum_mem _ fun i _ => (space B).smul_mem _ ?_
  exact Submodule.sum_mem _ fun h _ =>
    (space B).smul_mem _ (Submodule.subset_span (Set.mem_range_self (rows i h)))

end Linear

open Foundations.Substitutions.Evolution HistorySupport LorentzChart
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly Waiting Horizon
open PisotSpec.AdelicSadic Filter
universe v
variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad)
    (n : ℕ) {F : Family 4} (O : Observer F) (s : F.ι) (k : ℕ) (y : Event 3)
    (ν : History.Law) (i : ℕ) (bs : Finset ℕ) (m : ℕ)

def Sampled (q : ℕ) : Prop :=
    ∃ w : Fin (Fintype.card (Slots ν i bs) * q + 1) → Record D (towerSeq D ν i bs) n m,
    ∃ rows : Slots ν i bs → Fin (Fintype.card (Slots ν i bs) * q + 1) → IndexAt D O s k y ν i bs n m,
      (∀ x h, (rows x h).val = (x,w h)) ∧
      ∀ R : Fin q → MultiPrime.Lift (shiftSeq D ν i bs n) (n+m) →ₗ[ℂ] ℂ,
        SampleOn (sectionsAt D O s k y ν i bs n m) rows R

theorem sample (x : Slots ν i bs) (q : ℕ)
    (ind : IndependentRows D n O s k y ν i bs m (Fintype.card (Slots ν i bs) * q + 1)) :
    Sampled D n O s k y ν i bs m q := by
  obtain ⟨w,rows,same,indep⟩ := ind
  exact ⟨w,rows,same,sample_on (V := MultiPrime.Lift (shiftSeq D ν i bs n) (n+m)) (q := q)
    (I := Slots ν i bs) (Q := IndexAt D O s k y ν i bs n m) x
    (sectionsAt D O s k y ν i bs n m) rows indep⟩

theorem eventual_samples (seed : Chart A) (bad : Finset (Surface.Place ℚ))
    (x : Slots ν i bs) (q : ℕ) :
    ∃ M, ∀ m ≥ M, ∀ K : ℕ, ∀ Y : Event 3, AtHorizon.{v} O s K Y ν i bs n m seed bad →
      Sampled (schedule (frames seed) bad) n O s K Y ν i bs m q := by
  obtain ⟨M,all⟩ := supply_on_history.{v} n O s ν i bs seed bad (Fintype.card (Slots ν i bs) * q + 1)
  exact ⟨M,fun l h K Y full => sample _ n O s K Y ν i bs l x q (all l h K Y full)⟩

#print axioms common_weights
#print axioms probe_plan
#print axioms sample
#print axioms eventual_samples
end
end Foundations.Logic.Survival.ExactWilson.Local.Collective
