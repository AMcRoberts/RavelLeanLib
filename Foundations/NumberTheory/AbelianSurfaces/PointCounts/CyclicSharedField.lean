import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicFullSchedule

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

namespace Shared

/-- One field is fixed before the real-frame schedule. All later readers
agree on the individual indexed inputs of every scheduled row. -/
theorem simultaneous (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : P → Fin n → ℂ) (c : ℕ → Sites n) (ρ : Reader),
      let f := ρ.field fun m => stage w (c m)
      f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ y, f (ratAdele n γ * y) = f y) ∧
      (∀ p ∉ S, IsUnramified p f) ∧
      (∀ q : Rows, q.j = n → ∀ y, equation f α q y) ∧
      (∀ y ∈ orbitAt w S 1, ∀ q : Rows, equation f α q y) ∧
      (∀ T : Finset P, ¬ CommonOutside S T f) ∧
      ∀ ys : ℕ → G,
        CompleteSurvival.{0,0} (L:=fun m => ↥(level w (full ys S) c ρ hw m))
          (restrict w (full ys S) c ρ hw) ∧
        ∃! b : Tower w (full ys S) c ρ hw,
          let d := fun m => (b.val m).val
          (∀ m, IsCuspForm (stage w (d m)).val ∧ (stage w (d m)).val 1 = 1) ∧
          (∀ i, ContinuousOn f (frameOrbit (frames ys i)) ∧
            ∃ z ∈ frameOrbit (frames ys i), ∀ y ∈ frameOrbit (frames ys i), ‖f y‖ ≤ ‖f z‖) ∧
          (∀ m k, m ≤ k → proj w (full ys S) c (m+1) (d k) = d m) ∧
          (∀ i, ∀ ts : List Rows, ∃ k, ∀ m ≥ k, ∀ y ∈ frameOrbit (frames ys i),
            ∀ a : Route ts, (stage w (d m)).val (y * walk ts a) = f (y * walk ts a)) ∧
          (∀ i, ∀ q : Rows, ∃ k, ∀ m ≥ k, ∀ y ∈ frameOrbit (frames ys i),
            (residual w q (q.expected α) (d m)).val y = rowValue α f q y) ∧
          ∀ σ : Reader, let g := σ.field fun m => stage w (d m)
            g 1 = 1 ∧ IsCuspidal g ∧
            (∀ T : Finset P, ¬ CommonOutside S T g) ∧
            (∀ i, ∀ y ∈ frameOrbit (frames ys i), ∀ ts : List Rows,
              rawWord ts g y = rawWord ts f y) ∧
            (∀ i, ∀ q : Rows, equation g α q (ys i) ↔ equation f α q (ys i)) ∧
            (∀ i, ∀ q : Rows, q.j = n → equation g α q (ys i)) ∧
            (∀ ts : List Rows, rawWord ts g 1 = profile α ts) := by
  obtain ⟨α,c,_,run⟩ := joint w hw hn
  obtain ⟨ρ⟩ := reader_exists
  obtain ⟨one,cus,left,good,root,_,diff,top,base,peak,all⟩ := run ρ
  let f := ρ.field fun m => stage w (c m)
  refine ⟨α,c,ρ,one,cus,left,good,top,base,diff,fun ys => ?_⟩
  let W := full ys S
  obtain ⟨cs,b,⟨live,comp,_,_⟩,_⟩ := all W
  have mem (i : ℕ) : (1:G) ∈ frameOrbit (frames ys i) :=
    index_mem (Finset.mem_insert_self _ _)
  refine ⟨cs,b,?_,?_⟩
  · let d := fun m => (b.val m).val
    refine ⟨fun m => (live m).2,?_,comp,all_coordinates w ys c ρ hw b,
      residual_exact w ys c ρ hw b α,?_⟩
    · intro i
      obtain ⟨co,z,hz,h⟩ := peak (frames ys i)
      rw [Set.insert_eq_of_mem (mem i)] at hz h
      exact ⟨co,z,hz,h⟩
    intro σ g
    have wordEq := reread w ys c ρ hw b σ
    have eq (i : ℕ) (q : Rows) : equation g α q (ys i) ↔ equation f α q (ys i) := by
      have e := wordEq i _ (visits ys i) [q]
      have z : g (ys i) = f (ys i) := wordEq i _ (visits ys i) []
      refine (equation_of_read w hw d σ q _ α).trans
        (Iff.trans ?_ (equation_of_read w hw c ρ q _ α).symm)
      exact iff_of_eq (congrArg₂ (fun x y : ℂ => x = q.expected α * y) e z)
    have roots (ts : List Rows) : rawWord ts g 1 = profile α ts :=
      (wordEq 0 1 (mem 0) ts).trans (root ts)
    refine ⟨roots [],cusp w d σ,?_,wordEq,eq,fun i q h => (eq i q).mpr (top q h _),roots⟩
    intro T flat
    apply diff T
    intro r t hr ht same away
    obtain ⟨v,hv⟩ := flat r t hr ht same away
    refine ⟨v,fun s a ha => ?_⟩
    obtain ⟨k,hk⟩ := all_coordinates w ys c ρ hw b 0 [r,t]
    have fixed (m : ℕ) (hm : m ≥ k) :
        (stage w (d m)).val (point r s * point t a) = f (point r s * point t a) := by
      have h := hk m hm 1 (mem 0) (s,a,())
      change (stage w (d m)).val (1 * (point r s * (point t a * 1))) =
        f (1 * (point r s * (point t a * 1))) at h
      rwa [one_mul,mul_one] at h
    have value : g (point r s * point t a) = f (point r s * point t a) :=
      (σ.agrees (y:=fun _ => f (point r s * point t a)) k fixed).trans (σ.constant _)
    exact value.symm.trans (hv s a ha)
  intro x _
  apply Subtype.ext
  funext m
  exact Subtype.ext ((canonical w W c ρ hw x m).trans (canonical w W c ρ hw b m).symm)

#print axioms simultaneous
end Shared
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace SharedProofAudit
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
  for root in [``Shared.simultaneous] do
    let names := ((visit env root).run {}).2.toList
    for target in [``Foundations.Logic.Survival.complete_survival,
        ``Foundations.Logic.CapacityRank.stabilize, ``finite_test, ``residue_thread,
        ``prime_slot, ``shear_slot] do
      unless names.contains target do throwError "Missing {target} from {root}"
    if root == ``Shared.simultaneous then
      for target in [``Shared.survives,``Shared.canonical,``Shared.atRow,``Shared.residual_exact,
          ``Shared.reread, ``Foundations.NumberTheory.AbelianSurfaces.CyclicCut.Sections.earlier,
          ``Foundations.NumberTheory.AbelianSurfaces.CyclicCut.Sections.maps,``exact_site_core,``exact_filter,``row_survival,``frame_table,``digit_reps,``carry_route,``repair_sites,``exact_history_core,``joint_cut] do
        unless names.contains target do throwError "Missing {target} from {root}"
    let hits := names.filter fun name =>
      ["Galois","Faltings","Asymptotics","cusp_test","sample_params","sample_site",
       "same_unipotent","recurrent_zero","scale_read","constant_shear","close_pairs","endpoint_cover","finite_frames","compactLevel"].any
        fun key => name.toString.contains key
    unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
    logInfo m!"{root} passed the ATG dependency audit ({names.length} project declarations)."
end SharedProofAudit
