import research.WilsonJointProbes

/-! Compare the number of independent functions actually observed
with the rank of the finite test map selected at this very horizon. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.Collective
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram SheetSelection
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
open Module
attribute [local instance] Modes.dimSpace
universe v
section Rank
variable {V I Z : Type} [AddCommGroup V] [Module ℂ V] [Fintype I]
    (B : I → V) (R : Z → V →ₗ[ℂ] ℂ)

theorem actual_rank (r : ℕ) (u : Fin r → I) (ind : LinearIndependent ℂ (B ∘ u)) :
    r ≤ finrank ℂ (space B) := by
  have sub : space (B ∘ u) ≤ space B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact Submodule.subset_span (Set.mem_range_self (u a))
  have eq : finrank ℂ (space (B ∘ u)) = r := (finrank_span_eq_card ind).trans (Fintype.card_fin _)
  exact eq.symm.trans_le (Submodule.finrank_mono sub)

def rankOf (C : Modes.Count B R) := finrank ℂ (LinearMap.range (Modes.tests B R C.plan))

theorem plan_cost (C : Modes.Count B R) : rankOf B R C ≤ C.plan.length := by
  have cap := (LinearMap.range (Modes.tests B R C.plan)).finrank_le
  rw [finrank_pi,Fintype.card_fin] at cap
  exact cap

theorem exact_budget (C : Modes.Count B R) :
    Modes.multiplicity B R + rankOf B R C = finrank ℂ (space B) := C.balance

theorem small_plan (C : Modes.Count B R) (q : ℕ)
    (room : ∀ tests : Fin q → V →ₗ[ℂ] ℂ, ∃ f ∈ space B, f ≠ 0 ∧ ∀ i, tests i f = 0)
    (fits : C.plan.length ≤ q) :
    ∃ f ∈ space B, f ≠ 0 ∧ ∀ z, R z f = 0 := by
  let tests (k : Fin q) : V →ₗ[ℂ] ℂ :=
    if h : k.val < C.plan.length then R (C.plan.get ⟨k.val,h⟩).1 else 0
  obtain ⟨f,mem,live,hit⟩ := room tests
  refine ⟨f,mem,live,probe_plan B R C mem ?_⟩
  intro a ha
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp ha
  have h := hit (k.castLE fits)
  change (if h : k.val < C.plan.length then R (C.plan.get ⟨k.val,h⟩).1 else 0) f = 0 at h
  rw [dif_pos k.isLt] at h
  exact h
theorem capacity_count (r : ℕ) (u : Fin r → I) (ind : LinearIndependent ℂ (B ∘ u))
    (C : Modes.Count B R) : exactTransfer C (Modes.multiplicity B R) ∧
    r ≤ Modes.multiplicity B R + rankOf B R C ∧ rankOf B R C ≤ C.plan.length :=
  ⟨exactTransfer_count C,(actual_rank B r u ind).trans_eq (exact_budget B R C).symm,
    plan_cost B R C⟩
end Rank

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad)
    (t : ℕ → GroupAt) (N : ℕ) {I : Type} [Fintype I] (B : I → MultiPrime.Lift t N)

def Capacity (r : ℕ) : Prop :=
  r ≤ finrank ℂ (space B) ∧
    ∀ a : Thread (cut D t), let R := actionRow D t N a
      ∀ C : Modes.Count B R, exactTransfer C (Modes.multiplicity B R) ∧
        r ≤ Modes.multiplicity B R + rankOf B R C ∧ rankOf B R C ≤ C.plan.length

theorem large_span (r : ℕ) (u : Fin r → I)
    (ind : LinearIndependent ℂ (B ∘ u)) : Capacity D t N B r :=
  ⟨actual_rank (V := MultiPrime.Lift t N) B r u ind,
    fun a => capacity_count (V := MultiPrime.Lift t N) (Z := MultiPrime.Probe)
      B (actionRow D t N a) r u ind⟩

/-- All eigenmode constraints, on the same full population and
at the same level. If every candidate vanishes, every complete
test list has at least r independent rows. -/
theorem search (r : ℕ) (cap : Capacity D t N B r) :
    CompleteSurvival.{0,v} (Carrier.down t N B D) ∧
    ((∃! h : Thread (Carrier.down t N B D), ∃ f ∈ space B,
      adelic (level t N) f.val ≠ 0 ∧ (∃ J, realizes (level t N) f.val J) ∧
      joint D t N f ∧ ∀ m (i : Fin m), Carrier.eigen t N (D i.val) f (((h.val m).val i).val)) ∨
     ((∃! q, FirstEmpty (Carrier.Level t N B D) q) ∧
        ∀ a : Thread (cut D t), ∀ C : Modes.Count B (actionRow D t N a),
          r ≤ rankOf B (actionRow D t N a) C ∧ r ≤ C.plan.length)) := by
  obtain ⟨a⟩ := (joint_survival D t).1
  obtain ⟨full,_,_,_,outcome⟩ := Carrier.complete_modes.{v} t N B D a
  refine ⟨full,?_⟩
  rcases outcome with ⟨_,success⟩|⟨_,dead,_⟩
  · exact Or.inl success
  refine Or.inr ⟨dead,?_⟩
  intro b C
  obtain ⟨q,hq,_⟩ := dead
  have zero : Modes.multiplicity B (actionRow D t N b) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨f,hf,nz,_,eq⟩ := (Carrier.present t N B D b).mp pos
    have live : f ≠ 0 := by
      intro h
      exact nz (by rw [h,Submodule.coe_zero,map_zero])
    exact (hq.2 q le_rfl).false (Carrier.pack t N B D f hf live eq q)
  obtain ⟨_,low,high⟩ := cap.2 b C
  rw [zero,zero_add] at low
  exact ⟨low,low.trans high⟩

#print axioms actual_rank
#print axioms small_plan
#print axioms large_span
#print axioms search
end
end Foundations.Logic.Survival.ExactWilson.Local.Collective
