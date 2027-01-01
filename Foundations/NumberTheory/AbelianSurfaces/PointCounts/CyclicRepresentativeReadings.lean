import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicTileOwners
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


open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
local notation "P" => LocalHecke.Prime
namespace FullHistory
open Preselect

attribute [local instance] routeFinite
open Foundations.Substitutions.Evolution.FiniteSurvivalSlots
namespace Occupation

namespace Census
open PointCounts.SingularIndex

/-- Keep the difference between the two actual evaluations inside the
word operator. No summation over routes enters this identity. -/
theorem translated_word (hw : w ∈ S) (F : Finset LocalHecke.Prime)
    (α : LocalHecke.Prime → Fin n → ℂ) (e : ℕ → Sites n)
    (h : JointRows w F α e S) (j : ℕ → ℕ) (late : ∀ k, k ≤ j k)
    (ρ : Reader) (g : allowed w F n) (u v : List Rows) (a : Route u) :
    let c := e ∘ j
    let d := fun m => rotateSites g.val (c m) - c m
    let r := ρ.field fun m => stage w (d m)
    rawWord v r (walk u a) = profile α v * r (walk u a) := by
  intro c d r
  obtain ⟨x,hx⟩ := path_of_route u a
  obtain ⟨k,hk⟩ := h x v
  unfold r
  rw [read_word]
  let z := fun m => (stage w (d m)).val (walk u a)
  change _ = profile α v * ρ.L z
  rw [← smul_eq_mul,← map_smul]
  apply ρ.agrees k
  intro m hm
  have eq := hk (j m) (hm.trans (late m)) g
  rw [hx] at eq
  change (word v (stage w (c m))).val (walk u a * shiftBy g.val) -
      profile α v * (stage w (c m)).val (walk u a * shiftBy g.val) =
      (word v (stage w (c m))).val (walk u a) -
      profile α v * (stage w (c m)).val (walk u a) at eq
  change (word v (stage w (d m))).val (walk u a) =
    profile α v * (stage w (d m)).val (walk u a)
  unfold d
  rw [stage_sub,map_sub,rotate_word w hw _ g.property.2,rotate_stage w _ g.property.2,
    Submodule.coe_sub,Submodule.coe_sub,Pi.sub_apply,Pi.sub_apply,mul_sub]
  exact sub_eq_sub_iff_sub_eq_sub.mp eq

theorem representative_readings (F : Finset LocalHecke.Prime) (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (f : G → ℂ),
      f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ x, f (ratAdele n γ * x) = f x) ∧
      (∀ p ∉ S, IsUnramified p f) ∧
      (∀ x, Continuous (fun t : FiniteGL n => f (atFinite x t))) ∧
      ∀ (u : List Rows) (q : Rows) (g : allowed w F n),
        let r := fun y => f (y * shiftBy g.val) - f y
        r 1 = 0 ∧
        ∀ b : Fin (width w F u),
          let z := walk u (rep w F u b)
          ((Target w F S z ∨ q.j = n) → CyclicCut.equation f α q z) ∧
          CyclicCut.equation r α q z ∧
          ∀ v : List Rows, rawWord v r z = profile α v * r z := by
  obtain ⟨α,e,h,run⟩ := single_move w F hw hn
  obtain ⟨j,late,ρ,one,cusp,left,ur,ct,all⟩ := run (fun _ => 1)
  let c := e ∘ j
  let f := ρ.field fun m => stage w (c m)
  refine ⟨α,f,one,cusp,left,ur,ct,?_⟩
  intro u q g r
  let d := fun m => rotateSites g.val (c m) - c m
  have actual : r = ρ.field (fun m => stage w (d m)) := by
    funext y
    change ρ.L (fun m => (stage w (c m)).val (y * shiftBy g.val)) -
      ρ.L (fun m => (stage w (c m)).val y) = _
    rw [← map_sub]
    apply congrArg ρ.L
    funext m
    dsimp only [d,Pi.sub_apply]
    rw [stage_sub,rotate_stage w _ g.property.2]
    rfl
  refine ⟨?_,?_⟩
  · change f (1 * shiftBy g.val) - f 1 = 0
    have eq := left ((toRat n g.val)⁻¹) 1
    rw [mul_one] at eq
    rw [one_mul]
    exact sub_eq_zero.mpr eq
  intro b z
  let a := rep w F u b
  have words (v : List Rows) : rawWord v r z = profile α v * r z := by
    rw [actual]
    exact translated_word w hw F α e h j late ρ g u v a
  refine ⟨?_,?_,words⟩
  · have test := (all 0 u q).2.1 a
    simp only [one_mul] at test
    exact test
  · have law := equation_of_read w hw d ρ q z α
    dsimp only at law
    rw [← actual] at law
    exact law.mpr ((words [q]).trans (congrArg (· * r z) (mul_one _)))

#print axioms representative_readings
end Census
end Occupation
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace RepresentativeAudit
open Lean Foundations.NumberTheory.AbelianSurfaces.CyclicCut.Individual
private partial def visit (env : Environment) (root : Name) : StateM NameSet Unit := do
  if (← get).contains root then return
  modify (·.insert root)
  if let some c := env.find? root then
    for n in c.getUsedConstantsAsSet do
      if n.toString.contains "Foundations." || n.toString.startsWith "PisotSpec." then visit env n


set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  let root := ``FullHistory.Occupation.Census.representative_readings
  let names := ((visit env root).run {}).2.toList
  for target in [``Foundations.Logic.Survival.complete_survival, ``FullHistory.keeps,
      ``FullHistory.select, ``FullHistory.word_history, ``FullHistory.single_move,
      ``FullHistory.Occupation.Census.translated_word, ``FullHistory.trace_survival, ``FullHistory.defect,
      ``FullHistory.JointRows, ``joint_cut, ``exact_filter, ``Preselect.target_words] do
    unless names.contains target do throwError "Missing {target} from {root}"
  let hits := names.filter fun name =>
    ["Galois","Faltings","Asymptotics","cusp_test","sample_params","sample_site",
      "same_unipotent","recurrent_zero","scale_read","constant_shear","close_pairs",
      "endpoint_cover","finite_frames","compactLevel"].any fun key => name.toString.contains key
  unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
  logInfo m!"{root} passed the ATG dependency audit ({names.length} project declarations)."
end RepresentativeAudit
