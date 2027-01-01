import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicBeforeProjection

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S
open Filter Topology
open private archEmbed arch_archEmbed finite_archEmbed finiteEmbed finite_finiteEmbed
  arch_finiteEmbed finiteEmbed_mul continuous_archEmbed continuous_finiteEmbed
  from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

local notation "A" => GL (Fin n) ℝ
local notation "K" => integralLevelGL n


open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
local notation "P" => LocalHecke.Prime

attribute [local instance] routeFinite
namespace Preselect

variable (F : Finset LocalHecke.Prime)
open Shared

/-- Each arbitrary window is projected only after the row correction.
The zero equations and every protected contrast are read from one thread. -/
theorem selected_field (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : P → Fin n → ℂ) (b c : ℕ → Sites n),
      (∀ m, c m = correct w F α (tasks w F S n m) (b m) ∧ Protect w S F (b m) (c m)) ∧
      (∀ m, IsCuspForm (stage w (c m)).val ∧ (stage w (c m)).val 1 = 1 ∧
        ∀ T : Finset P, ¬ CommonOutside S T (stage w (c m)).val) ∧
      (∀ g, Target w F S g → ∀ q : Rows, ∃ k, ∀ m ≥ k,
        (residual w q (q.expected α) (c m)).val g = 0) ∧
      ∀ ρ : Reader, let f := ρ.field fun m => stage w (c m)
        f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ g, f (ratAdele n γ * g) = f g) ∧
        (∀ p ∉ S, IsUnramified p f) ∧
        (∀ ts : List Rows, rawWord ts f 1 = profile α ts) ∧
        (∀ q : Rows, q.j = n → ∀ g, equation f α q g) ∧
        (∀ g, Target w F S g → ∀ q : Rows, equation f α q g) ∧
        (∀ g, Continuous (fun u : FiniteGL n => f (atFinite g u))) ∧
        (∀ U : Finset A, ContinuousOn f (frameOrbit U) ∧
          ∃ z ∈ insert 1 (frameOrbit U), ∀ y ∈ insert 1 (frameOrbit U), ‖f y‖ ≤ ‖f z‖) ∧
        ∀ W : ℕ → Window n S,
          CompleteSurvival.{0,0} (L:=fun m => ↥(level w W c ρ hw m)) (restrict w W c ρ hw) ∧
          ∃! t : Tower w W c ρ hw,
            (∀ m, IsCuspForm (stage w (t.val m).val).val ∧ (stage w (t.val m).val).val 1 = 1) ∧
            (∀ i m, i ≤ m → proj w W c (i+1) (t.val m).val = (t.val i).val) ∧
            (∀ m i, i ≤ m+1 → ∀ y ∈ frameOrbit (W i).frames,
              (stage w (t.val m).val).val y = f y ∧
              ∀ q ∈ (W i).rows, Target w F S y →
                (residual w q (q.expected α) (t.val m).val).val y = 0 ∧
                equation (stage w (t.val m).val).val α q y) ∧
            (∀ m i j, i ≤ m+1 → j ≤ m+1 →
              ∀ y ∈ frameOrbit (W i).frames, ∀ z ∈ frameOrbit (W j).frames,
              ∀ ts ∈ (W i).words, ts ∈ (W j).words →
                signed w ts y z (t.val m).val = traceAt f ts y - traceAt f ts z) := by
  obtain ⟨α,b,c,safe,live,read,zeroes⟩ := before_projection w F hw hn
  refine ⟨α,b,c,safe,live,?_,?_⟩
  · intro g hg q
    obtain ⟨k,hk⟩ := zeroes g hg q
    exact ⟨k,fun m hm => (hk m hm).1⟩
  intro ρ f
  have ur (p) (hp : p ∉ S) (m : ℕ) : IsUnramified p (stage w (c m)).val :=
    blend_unramified w hw _ p hp
  have root (ts : List Rows) : rawWord ts f 1 = profile α ts := by
    obtain ⟨k,hk⟩ := read ts
    unfold f
    rw [read_word]
    exact (ρ.agrees (y:=fun _ => profile α ts) k hk).trans (ρ.constant _)
  have one : f 1 = 1 := root []
  have law (g : G) (h : Target w F S g) (q : Rows) : equation f α q g := by
    obtain ⟨k,hk⟩ := zeroes g h q
    exact ρ.apply_equation _ α q g (ur _ q.hp) k (fun m hm => (hk m hm).2)
  refine ⟨one,cusp w c ρ,ρ.left _,fun p hp => ρ.unramified _ p (ur p hp),root,?_,
    law,finite_cont w c ρ,?_,?_⟩
  · intro q hq g
    have unit : q.expected α = 1 := by
      have e : rawWord [q] f 1 = 1 := by
        unfold f
        rw [read_word]
        have v (m : ℕ) : (word [q] (stage w (c m))).val 1 = 1 := by
          change (sheets q (stage w (c m))).val 1 = 1
          rw [central_action q hq _ (ur _ q.hp m)]
          exact (blend_global w _ _ _).trans (live m).2.1
        exact (congrArg ρ.L (funext v)).trans (ρ.constant _)
      exact ((root [q]).trans (mul_one _)).symm.trans e
    refine ρ.apply_equation _ α q g (ur _ q.hp) 0 (fun m _ => ?_)
    rw [equation,as_sum _ _ (ur _ q.hp m),central_action q hq _ (ur _ q.hp m),unit,one_mul]
    exact blend_global w _ _ _
  · intro U
    obtain ⟨d,_,_,hit⟩ := frame_table w hw c ρ α U ∅ (∅ : Finset Rows) 0
    exact ⟨(stage w d).property.1.continuousOn.congr (fun y hy => (hit y hy).1.symm),
      peak w hw c ρ α U⟩
  intro W
  obtain ⟨sys,⟨t⟩⟩ := survives w W c ρ hw
  refine ⟨sys,t,⟨fun m => cusp_stage w W c ρ hw t m one,
    fun _ _ le => Shared.compatible w W c ρ hw t le,?_,?_⟩,?_⟩
  · intro m i hi y hy
    refine ⟨atRoot w W c ρ hw t m i hi y hy,?_⟩
    intro q hq hit
    have eq := (atEquation w W c ρ hw t α m i hi y hy q hq).mpr (law y hit q)
    have u : IsUnramified q.p (stage w (t.val m).val).val := blend_unramified w hw _ q.p q.hp
    refine ⟨?_,eq⟩
    rw [equation,as_sum _ _ u] at eq
    exact sub_eq_zero.mpr eq
  · intro m i j hi hj y hy z hz ts a d
    exact atContrast w W c ρ hw t m i j hi hj y z hy hz ts a d
  intro d _
  apply Subtype.ext
  funext m
  exact Subtype.ext ((canonical w W c ρ hw d m).trans (canonical w W c ρ hw t m).symm)

#print axioms selected_field
end Preselect
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace PreselectAudit
open Lean Foundations.NumberTheory.AbelianSurfaces.CyclicCut.Individual
private partial def visit (env : Environment) (root : Name) : StateM NameSet Unit := do
  if (← get).contains root then return
  modify (·.insert root)
  if let some c := env.find? root then
    for n in c.getUsedConstantsAsSet do
      if n.toString.contains "Foundations." then visit env n

set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  for root in [``Preselect.selected_field] do
    let names := ((visit env root).run {}).2.toList
    for target in [``Foundations.Logic.Survival.complete_survival,
        ``Foundations.Logic.CapacityRank.stabilize, ``finite_test, ``residue_thread,
        ``prime_slot, ``shear_slot] do
      unless names.contains target do throwError "Missing {target} from {root}"
    if root == ``Preselect.selected_field then
      for target in [``Preselect.before_projection,``Preselect.batch,``Preselect.safe,
          ``Preselect.zero,``Preselect.target_words,``Shared.survives,``Shared.atEquation,
          ``Shared.compatible,``exact_filter,``frame_table,``digit_reps,``carry_route,``joint_cut] do
        unless names.contains target do throwError "Missing {target} from {root}"
    let hits := names.filter fun name =>
      ["Galois","Faltings","Asymptotics","cusp_test","sample_params","sample_site",
       "same_unipotent","recurrent_zero","scale_read","constant_shear","close_pairs","endpoint_cover","finite_frames","compactLevel"].any
        fun key => name.toString.contains key
    unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
    logInfo m!"{root} passed the ATG dependency audit ({names.length} project declarations)."
end PreselectAudit
