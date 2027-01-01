import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicJointKernel
import Foundations.Substitutions.Dynamics.ExchangeReemission
import Foundations.Substitutions.Dynamics.LevelCarrier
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



open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
local notation "P" => LocalHecke.Prime
namespace FullHistory
open Preselect

attribute [local instance] routeFinite
namespace HeckeGame
namespace Reverse

open Occupation Occupation.Census PointCounts.SingularIndex
namespace Singular

namespace Indexed
open Rigidity
variable (F : Finset LocalHecke.Prime) (u : List (HeckeConstraint n S))

/-- Read all lifts at their own adelic arguments, before sorting by class.
The continuation can include arbitrary further Hecke insertions. -/
def coordinates (v : List Rows) (f : G → ℂ) (x : G) (i : Fin (width w F u)) : ℂ :=
  ∑ a : Lifts w F u i, traceAt f v (x * walk u a.val)

omit [NeZero n] in
theorem total_at (v : List Rows) (f : G → ℂ) (x : G) :
    ∑ i, coordinates w F u v f x i = rawWord (u ++ v) f x := by
  rw [raw_append,counted]
  let E := Equiv.sigmaFiberEquiv (Occupation.Census.phase w F u)
  rw [← E.sum_comp (fun a => rawWord v f (x * walk u a)),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun a _ => exact_filter v f (x * walk u a.val)

/- The complete indexed block maps into the joint eigenspace at one
step. The original game history is unchanged at every depth. -/
omit [NeZero n] in
theorem transport (v : List Rows) (f : G → ℂ) (x : G) :
    let r := width w F u
    let data := coordinates w F u v f x
    Rigidity.transfer r data ∈ Rigidity.joint r ∧
    ∀ k : ℕ, (Rigidity.transfer r ^ (k+1)) data =
      ((r : ℂ)^k * rawWord (u ++ v) f x) • (1 : Fin r → ℂ) := by
  intro r data
  have live : Rigidity.transfer r data ∈ Rigidity.joint r := by
    rw [← image_eq]
    exact ⟨data,rfl⟩
  refine ⟨live,?_⟩
  intro k
  have act := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp live k)
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero] at act
  rw [pow_succ,Module.End.mul_apply,act,← smul_smul]
  apply congrArg ((r : ℂ)^k • ·)
  funext i
  rw [transfer_at,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  exact total_at w F u v f x

theorem raw_discrepancy (α : LocalHecke.Prime → Fin n → ℂ) (e : ℕ → Sites n)
    (hw : w ∈ S) (h : JointRows w F α e S) (ρ : Reader) (q : Rows) :
    let f := ρ.field fun m => stage w (e m)
    coordinates w F u [q] f 1 - q.expected α • coordinates w F u [] f 1 =
      fun i => ρ.L (load w F α e u q i) := by
  intro f
  have read (x : G) : traceAt f [q] x - q.expected α * traceAt f ([] : List Rows) x =
      ρ.L (fun m => (residual w q (q.expected α) (e m)).val x) := by
    unfold traceAt f
    rw [exact_filter,exact_filter,read_word,read_word]
    let a := fun m => (word [q] (stage w (e m))).val x
    let b := fun m => (stage w (e m)).val x
    change ρ.L a - q.expected α * ρ.L b = ρ.L (a - q.expected α • b)
    rw [map_sub,map_smul,smul_eq_mul]
  funext i
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,coordinates,coordinates,Finset.mul_sum,
    ← Finset.sum_sub_distrib,load,map_smul,smul_eq_mul]
  have eq (a : Lifts w F u i) : traceAt f [q] (1 * walk u a.val) -
      q.expected α * traceAt f ([] : List Rows) (1 * walk u a.val) =
      ρ.L (signal w F α e u q i) := by
    rw [one_mul,read]
    exact linked_read w F hw α e h id (fun _ => le_rfl) ρ q
      ((phase_eq w F u _ _).mp (a.property.trans (phase_rep w F u i).symm))
  simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- Evaluate both sides, with no interchange of the reader and the
choice of the next sheet. The depth is k+1 because a complete block
has to be read before the beta multiplier applies. -/
theorem positive_depth (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (e : ℕ → Sites n),
      JointRows w F α e S ∧ (∀ m, (stage w (e m)).val 1 = 1) ∧
      (∀ (r : ℕ → Rows) (y : ℕ → G), CompleteSurvival.{0,0}
        (L := Arena w α e r y) (restrict w α e r y)) ∧
      ∀ ρ : Reader, let f := ρ.field fun m => stage w (e m)
        f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ g, f (ratAdele n γ * g) = f g) ∧
        (∀ p ∉ S, IsUnramified p f) ∧
        (∀ x, Continuous (fun t : FiniteGL n => f (atFinite x t))) ∧
        ∀ (t : List Rows) (q : Rows),
          let r := width w F t
          let M := Rigidity.transfer r
          let base := coordinates w F t [] f
          let next := coordinates w F t [q] f
          (next 1 - q.expected α • base 1 = fun i => ρ.L (load w F α e t q i)) ∧
          Module.finrank ℂ (Rigidity.joint r) = 1 ∧
          (∀ x : G, M (base x) ∈ Rigidity.joint r ∧ M (next x) ∈ Rigidity.joint r) ∧
          ∀ k : ℕ, (M^(k+1)) (base 1) = ((r:ℂ)^k * profile α t) • (1 : Fin r → ℂ) ∧
            (M^(k+1)) (next 1) = q.expected α • ((M^(k+1)) (base 1)) ∧
            ∀ x, Reached w F S x →
              (M^(k+1)) (next x) = q.expected α • ((M^(k+1)) (base x)) := by
  obtain ⟨α,e,h,norm,laws,games,_⟩ := normalized_game w F hw hn
  refine ⟨α,e,h,norm,fun r y => (games r y).1,?_⟩
  intro ρ f
  obtain ⟨one,cusp,left,ur,ct,_,known⟩ := laws ρ
  refine ⟨one,cusp,left,ur,ct,?_⟩
  intro t q r M base next
  refine ⟨raw_discrepancy w F t α e hw h ρ q,Rigidity.dimension r,
    fun x => ⟨(transport w F t [] f x).1,(transport w F t [q] f x).1⟩,?_⟩
  intro k
  have root : Reached w F S (1:G) :=
    .target (.path [] ⟨List.nodup_nil,fun _ h => False.elim (List.not_mem_nil h)⟩)
  have law (x : G) (hx : Reached w F S x) :
      (M^(k+1)) (next x) = q.expected α • ((M^(k+1)) (base x)) := by
    have xeq : rawWord (t ++ [q]) f x = q.expected α * rawWord (t ++ []) f x := by
      rw [known x hx,known x hx,List.append_nil,profile,List.map_append,
        List.prod_append,List.map_singleton,List.prod_singleton,profile,
        mul_comm _ (q.expected α),mul_assoc]
    have back := (transport w F t [q] f x).2 k
    rw [xeq,mul_left_comm,← smul_smul,← (transport w F t [] f x).2 k] at back
    exact back
  refine ⟨?_,law _ root,law⟩
  have origin := (transport w F t [] f 1).2 k
  have v : rawWord t f 1 = profile α t := (known 1 root t).trans
    ((congrArg (profile α t * ·) one).trans (mul_one _))
  rw [List.append_nil,v] at origin
  exact origin

#print axioms raw_discrepancy
#print axioms positive_depth
end Indexed
end Singular
end Reverse
end HeckeGame
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace IndexedAudit
open Lean Foundations.NumberTheory.AbelianSurfaces.CyclicCut.Individual
private partial def visit (env : Environment) (root : Name) : StateM NameSet Unit := do
  if (← get).contains root then return
  modify (·.insert root)
  if let some c := env.find? root then
    for n in c.getUsedConstantsAsSet do
      if n.toString.startsWith "Ravel." || n.toString.contains "Foundations." || n.toString.startsWith "PisotSpec." then visit env n


set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  let root := ``FullHistory.HeckeGame.Reverse.Singular.Indexed.positive_depth
  let names := ((visit env root).run {}).2.toList
  for target in [``FullHistory.HeckeGame.normalized_game,
      ``PisotSpec.Reemission.field_mode_proportional, ``PisotSpec.Reemission.phase_constant,
      ``FullHistory.HeckeGame.Reverse.Singular.Rigidity.joint_eq,
      ``FullHistory.HeckeGame.Reverse.Singular.Indexed.raw_discrepancy,
      ``FullHistory.HeckeGame.Reverse.Singular.Indexed.total_at,
      ``FullHistory.HeckeGame.Reverse.Singular.Indexed.transport,
      ``Foundations.Logic.Survival.complete_survival, ``FullHistory.Occupation.linked_read,
      ``exact_filter, ``accepted_iff, ``agreesAt_iff, ``FullHistory.word_history] do
    unless names.contains target do throwError "Missing {target} from {root}"
  let hits := names.filter fun name =>
    ["Galois","Faltings","Asymptotics","cusp_test","sample_params","sample_site",
      "same_unipotent","recurrent_zero","scale_read","constant_shear","close_pairs",
      "endpoint_cover","finite_frames","compactLevel"].any fun key => name.toString.contains key
  unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
  logInfo m!"{root} passed the ATG dependency audit ({names.length} project declarations)."
end IndexedAudit
