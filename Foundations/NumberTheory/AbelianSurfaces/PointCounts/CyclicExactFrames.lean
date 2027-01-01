import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicRowSurvival
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicExactSites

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

omit [NeZero n] in
theorem expand_frames {U V : Finset A} (sub : U ⊆ V) : frameOrbit U ⊆ frameOrbit V := by
  rintro y ⟨a,ha,rest⟩
  exact ⟨a,sub ha,rest⟩

theorem peak (hw : w ∈ S) (c : ℕ → Sites n) (ρ : Reader)
    (α : P → Fin n → ℂ) (U : Finset A) :
    let f := ρ.field fun m => stage w (c m)
    ∃ z ∈ insert 1 (frameOrbit U), ∀ y ∈ insert 1 (frameOrbit U), ‖f y‖ ≤ ‖f z‖ := by
  intro f
  let E := carriers S α f U
  have finite : E.Finite := finite_states w hw c ρ α U
  have live : E.Nonempty := ⟨state (S:=S) α f 1,1,Set.mem_insert _ _,rfl⟩
  obtain ⟨b,hb,maximal⟩ := finite.toFinset.exists_max_image
    (fun x => ‖x.1‖) (finite.toFinset_nonempty.mpr live)
  obtain ⟨z,hz,rfl⟩ := finite.mem_toFinset.mp hb
  refine ⟨z,hz,fun y hy => ?_⟩
  exact maximal (state (S:=S) α f y) (finite.mem_toFinset.mpr ⟨y,hy,rfl⟩)

theorem root_orbit (hw : w ∈ S) (c : ℕ → Sites n) (ρ : Reader)
    (α : P → Fin n → ℂ)
    (root : ∀ ts : List Rows, rawWord ts (ρ.field fun m => stage w (c m)) 1 = profile α ts) :
    let f := ρ.field fun m => stage w (c m)
    ∀ g ∈ orbitAt w S 1, f g = 1 ∧ ∀ q : Rows, equation f α q g := by
  intro f g hg
  have all (ts : List Rows) : rawWord ts f g = profile α ts := by
    refine Eq.trans ?_ (root ts)
    unfold f
    rw [read_word,read_word]
    exact congrArg ρ.L (funext fun m => word_orbit w hw (c m) ts 1 g hg)
  have one : f g = 1 := all []
  refine ⟨one,fun q => ?_⟩
  apply (equation_of_read w hw c ρ q g α).mpr
  exact (all [q]).trans (congrArg (q.expected α * ·) one.symm)

/-- The same field supplies all the finite survival systems. The
representative vector may be taken from any requested depth. -/
theorem exact_frames (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : P → Fin n → ℂ) (c : ℕ → Sites n) (base : G → ℂ),
    (∀ m, IsCuspForm (stage w (c m)).val ∧ (stage w (c m)).val 1 = 1) ∧
    (∀ x : List Addr, ∀ ts : List Rows, ∃ k, ∀ m ≥ k,
      (∀ z ∈ sites (endAtPath x) ts, (stage w (c m)).val z = base z) ∧
      (word ts (stage w (c m))).val (endAtPath x) = rawWord ts base (endAtPath x)) ∧
    ∀ ρ : Reader, let f := ρ.field fun m => stage w (c m)
    (∀ x : List Addr, ∀ ts : List Rows, traceAt f ts (endAtPath x) = rawWord ts base (endAtPath x)) ∧
    (∀ ts : List Rows, rawWord ts f 1 = profile α ts) ∧
    (∀ y, Continuous (fun b : FiniteGL n => f (atFinite y b))) ∧
    f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ y, f (ratAdele n γ * y) = f y) ∧
    (∀ p ∉ S, IsUnramified p f) ∧
    (∀ q : Rows, q.j = n → ∀ y, equation f α q y) ∧
    (∀ g ∈ orbitAt w S 1, f g = 1 ∧ ∀ q : Rows, equation f α q g) ∧
    (∀ T : Finset P, ¬ CommonOutside S T f) ∧
    ∀ U : Finset A, ContinuousOn f (frameOrbit U) ∧
      (∃ z ∈ insert 1 (frameOrbit U), ∀ y ∈ insert 1 (frameOrbit U), ‖f y‖ ≤ ‖f z‖) ∧
      CompleteSurvival.{0,0} (L:=fun m => ↥(liveRows S α f U m)) (restrictRow S α f U) ∧
      Nonempty (Thread (L:=fun m => ↥(liveRows S α f U m)) (restrictRow S α f U)) ∧
      (∃ k, ∀ m ≥ k, ∀ y ∈ insert 1 (frameOrbit U),
        (∀ q : Rows, rowLabels n S ⟨label q,q,rfl⟩ < m → rowValue α f q y = 0) →
          ∀ r : Rows, equation f α r y) ∧
      ∀ W : Finset (List Rows), ∀ Q : Finset Rows, Nonempty (ReadingTable α f U W Q) ∧
        ∀ k : ℕ, ∃ d : Sites n, IsCuspForm (stage w d).val ∧
          (∃ a : {m : ℕ // k ≤ m} →₀ ℂ, d = a.sum fun m z => z • c m.val) ∧
          (stage w d).val 1 = 1 ∧ ∀ y ∈ frameOrbit U,
            (stage w d).val y = f y ∧
            (∀ ts ∈ W, (∀ b : Route ts, (stage w d).val (y * walk ts b) = f (y * walk ts b)) ∧
              (word ts (stage w d)).val y = traceAt f ts y) ∧
            ∀ q ∈ Q, (residual w q (q.expected α) d).val y = rowValue α f q y := by
  obtain ⟨α,c,base,live,fixed,_,build⟩ := exact_site_core w hw hn
  refine ⟨α,c,base,live,fixed,fun ρ => ?_⟩
  obtain ⟨one,_,cus,left,good,fc,top,root,_,filtered,_,diff⟩ := build ρ
  let f := ρ.field fun m => stage w (c m)
  refine ⟨filtered,root,fc,one,cus,left,good,top,root_orbit w hw c ρ α root,diff,?_⟩
  intro U
  obtain ⟨cs,alive,settled⟩ := row_survival w hw c ρ α U one root
  refine ⟨?_,peak w hw c ρ α U,cs,alive,settled,fun W Q =>
    ⟨actual_table w hw c ρ α U W Q,?_⟩⟩
  · obtain ⟨d,_,_,hit⟩ := frame_table w hw c ρ α U ∅ (∅ : Finset Rows) 0
    exact (stage w d).property.1.continuousOn.congr (fun y hy => (hit y hy).1.symm)
  intro k
  obtain ⟨d,coeff,norm,hit⟩ := frame_table w hw c ρ α U W Q k
  obtain ⟨co,bd,rat,z⟩ := (stage w d).property
  have nz := norm.trans one
  exact ⟨d,⟨fun eq => one_ne_zero (nz.symm.trans (congrFun eq 1)),co,bd,rat,z⟩,coeff,nz,hit⟩

#print axioms exact_frames
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace FrameProofAudit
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
  for root in [``exact_frames] do
    let names := ((visit env root).run {}).2.toList
    for target in [``Foundations.Logic.Survival.complete_survival,
        ``Foundations.Logic.CapacityRank.stabilize, ``finite_test, ``residue_thread,
        ``prime_slot, ``shear_slot] do
      unless names.contains target do throwError "Missing {target} from {root}"
    if root == ``exact_frames then
      for target in [``exact_site_core,``exact_filter,``row_survival,``frame_table,``digit_reps,``carry_route,``repair_sites,``exact_history_core,``joint_cut] do
        unless names.contains target do throwError "Missing {target} from {root}"
    let hits := names.filter fun name =>
      ["Galois","Faltings","Asymptotics","cusp_test","sample_params","sample_site",
       "same_unipotent","recurrent_zero","scale_read","constant_shear","close_pairs","endpoint_cover","finite_frames","compactLevel"].any
        fun key => name.toString.contains key
    unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
    logInfo m!"{root} passed the ATG dependency audit ({names.length} project declarations)."
end FrameProofAudit
