import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicATGRepair
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicHistoryFilter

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

/-- Choose one history before any prime, child or word is queried. Each
nonreturning population is read with its signed differences intact. -/
theorem exact_history_core (hw : w ∈ S) (hn : 1 < n) (F : Finset P) :
    ∃ (α : P → Fin n → ℂ) (b : ℕ → Sites n), ∀ ρ : Reader,
    ∃ e : ℕ → Sites n, (∀ m, Protect w S F (b m) (e m)) ∧
      (∀ m, IsCuspForm (stage w (e m)).val ∧ (stage w (e m)).val 1 = 1) ∧
      (∀ ts : List Rows, ∃ k, ∀ m ≥ k, (word ts (stage w (e m))).val 1 = profile α ts) ∧
      let f := ρ.field fun m => stage w (e m)
      f 1 = 1 ∧ FiniteCancellation w f ∧ IsCuspidal f ∧
      (∀ γ g, f (ratAdele n γ * g) = f g) ∧
      (∀ p ∉ S, IsUnramified p f) ∧
      (∀ g, Continuous (fun b : FiniteGL n => f (atFinite g b))) ∧
      (∀ r : Rows, r.j = n → ∀ g, equation f α r g) ∧
      (∀ ts : List Rows, rawWord ts f 1 = profile α ts) ∧
      (∀ r t : Rows, r.j = 1 → t.j = n-1 → r.p = t.p →
        ∀ ts : List Rows, outside r t ts f 1 =
          (r.expected α * t.expected α - (r.degree : ℂ)) * profile α ts) ∧
      ∀ T : Finset P, ∃ r t : Rows, r.j = 1 ∧ t.j = n-1 ∧ r.p = t.p ∧ r.p ∉ T ∧
        ∃ (s b : r.Sheet) (a d : t.Sheet), ¬ returnsTo r t s a ∧ ¬ returnsTo r t b d ∧
          f (point r s * point t a) ≠ f (point r b * point t d) := by
  obtain ⟨α,b,top,live,read⟩ := survival (n:=n) w hw
  refine ⟨α,b,fun ρ => ?_⟩
  obtain ⟨e,keep,contrast⟩ := repair_sites w hw hn F b ((live 0).2.trans_ne one_ne_zero) ρ
  let f := ρ.field fun m => stage w (e m)
  have same (m : ℕ) (ts : List Rows) :
      (word ts (stage w (e m))).val 1 = (word ts (stage w (b m))).val 1 :=
    Protect.root w (keep m) ts
  have norm (m : ℕ) : (stage w (e m)).val 1 = 1 := (same m []).trans (live m).2
  have one : f 1 = 1 := (congrArg ρ.L (funext norm)).trans (ρ.constant _)
  have stable (ts : List Rows) : ∃ k, ∀ m ≥ k, (word ts (stage w (e m))).val 1 = profile α ts := by
    obtain ⟨k,hk⟩ := read ts
    exact ⟨k,fun m hm => (same m ts).trans (hk m hm)⟩
  have root (ts : List Rows) : rawWord ts f 1 = profile α ts := by
    obtain ⟨k,hk⟩ := stable ts
    unfold f
    rw [read_word]
    exact (ρ.agrees (y:=fun _ => profile α ts) k hk).trans (ρ.constant _)
  have ur (p) (hp : p ∉ S) (m : ℕ) :
      IsUnramified p (stage w (e m)).val := blend_unramified w hw _ p hp
  refine ⟨e,keep,?_,stable,one,cancel w e ρ,cusp w e ρ,ρ.left _,
    fun p hp => ρ.unramified _ p (ur p hp),finite_cont w e ρ,?_,root,?_,
    fun T => distinct_outside _ T (contrast T)⟩
  · intro m
    obtain ⟨co,bd,left,z⟩ := (stage w (e m)).property
    exact ⟨⟨fun h => one_ne_zero ((norm m).symm.trans (congrFun h 1)),co,bd,left,z⟩,norm m⟩
  · intro r hr g
    refine ρ.apply_equation _ α r g (ur _ r.hp) 0 (fun m _ => ?_)
    have u := ur _ r.hp m
    rw [equation,as_sum _ _ u,central_action r hr _ u,top r hr,one_mul]
    exact blend_global w _ _ _
  intro r t hr ht same ts
  have eq : outside r t ts f 1 = rawWord (r::t::ts) f 1 - (r.degree : ℂ) * rawWord ts f 1 :=
    split_return w hw e ρ r t hr ht same ts 1
  rw [eq,root,root,sub_mul]
  exact congrArg (· - (r.degree : ℂ) * profile α ts)
    (mul_assoc (r.expected α) (t.expected α) (profile α ts)).symm

/-- The challenge chart is attached after the finite coefficient construction. -/
theorem exact_history (hw : w ∈ S) (hn : 1 < n) (F : Finset P) :
    ∃ (α : P → Fin n → ℂ) (b : ℕ → Sites n), ∀ ρ : Reader,
    ∃ e : ℕ → Sites n, (∀ m, Protect w S F (b m) (e m)) ∧
      (∀ m, IsCuspForm (stage w (e m)).val ∧ (stage w (e m)).val 1 = 1) ∧
      (∀ ts : List Rows, ∃ k, ∀ m ≥ k, (word ts (stage w (e m))).val 1 = profile α ts) ∧
      let f := ρ.field fun m => stage w (e m)
      f 1 = 1 ∧ FiniteCancellation w f ∧ IsCuspidal f ∧
      (∀ γ g, f (ratAdele n γ * g) = f g) ∧
      (∀ p ∉ S, IsUnramified p f) ∧
      (∀ g, Continuous (fun b : FiniteGL n => f (atFinite g b))) ∧
      (∀ r : Rows, r.j = n → ∀ g, equation f α r g) ∧
      (∀ ts : List Rows, rawWord ts f 1 = profile α ts) ∧
      (∀ r t : Rows, r.j = 1 → t.j = n-1 → r.p = t.p →
        ∀ ts : List Rows, outside r t ts f 1 =
          (r.expected α * t.expected α - (r.degree : ℂ)) * profile α ts) ∧
      (∀ U : Finset A, ∀ X : Finset G,
        ∃ ψ : spherical n S, IsCuspForm ψ.val.val ∧ ψ.val.val 1 = 1 ∧
          glAdelicExtend (frameChart ψ.val.val) = ψ.val.val ∧
          ∀ x ∈ X, ∀ g ∈ frameOrbit U, ψ.val.val (g*x) = f (g*x)) ∧
      ∀ T : Finset P, ∃ r t : Rows, r.j = 1 ∧ t.j = n-1 ∧ r.p = t.p ∧ r.p ∉ T ∧
        ∃ (s b : r.Sheet) (a d : t.Sheet), ¬ returnsTo r t s a ∧ ¬ returnsTo r t b d ∧
          f (point r s * point t a) ≠ f (point r b * point t d) := by
  obtain ⟨α,b,run⟩ := exact_history_core w hw hn F
  refine ⟨α,b,fun ρ => ?_⟩
  obtain ⟨e,keep,live,stable,one,can,cus,left,good,fc,top,root,out,diff⟩ := run ρ
  exact ⟨e,keep,live,stable,one,can,cus,left,good,fc,top,root,out,chart w hw e ρ one,diff⟩

#print axioms exact_history_core
#print axioms exact_history
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace ATGHistoryAudit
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
  for root in [``exact_history_core,``exact_history, ``outside_continuity_test] do
    let names := ((visit env root).run {}).2.toList
    for target in [``Foundations.Logic.Survival.complete_survival,
        ``Foundations.Logic.CapacityRank.stabilize, ``finite_test, ``residue_thread,
        ``prime_slot, ``shear_slot] do
      unless names.contains target do throwError "Missing {target} from {root}"
    let hits := names.filter fun name =>
      ["Galois","Faltings","Asymptotics","cusp_test","sample_params","sample_site",
       "same_unipotent","recurrent_zero","scale_read","constant_shear","close_pairs"].any
        fun key => name.toString.contains key
    unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
    logInfo m!"{root} passed the ATG dependency audit ({names.length} project declarations)."
end ATGHistoryAudit
