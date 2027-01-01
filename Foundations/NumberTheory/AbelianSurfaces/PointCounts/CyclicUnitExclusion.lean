import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicHeckeGame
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
namespace HeckeGame
open Occupation
namespace UnitExclusion

variable (F : Finset LocalHecke.Prime) (α : LocalHecke.Prime → Fin n → ℂ)
    (e : ℕ → Sites n)

abbrev Form (n : ℕ) := Module.Dual ℂ (Sites n)

/-- Each generator acts directly on the original coefficient space, before
a reader or an evaluation of a stage is chosen. -/
inductive Row (w : LocalHecke.Prime) (F S : Finset LocalHecke.Prime)
    (α : LocalHecke.Prime → Fin n → ℂ) : Form n → Prop where
  | root (x : G) (live : Reached w F S x) (v : List (HeckeConstraint n S)) :
    Row w F S α (defect w α v x)
  | orbit (x y : G) (l : Link w F S x y) (v : List (HeckeConstraint n S)) :
    Row w F S α (defect w α v x - defect w α v y)
  | central (x : G) (q : HeckeConstraint n S) (top : q.j = n) :
    Row w F S α (test w α q x)
  | sheets (x : G) (live : Reached w F S x) (u v : List (HeckeConstraint n S)) :
    Row w F S α (∑ a : Route u, defect w α v (x * walk u a))

def spaceOf (S : Finset LocalHecke.Prime) :=
  Submodule.span ℂ {d : Form n | Row w F S α d}

def sequenceOf : Form n →ₗ[ℂ] (ℕ → ℂ) where
  toFun d m := d (e m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem value (ρ : Reader) (v : List Rows) (x : G) :
    ρ.L (sequenceOf e (defect w α v x)) =
      errorWord α v (ρ.field fun m => stage w (e m)) x := by
  unfold errorWord
  rw [read_word]
  let a := fun m => (word v (stage w (e m))).val x
  let b := fun m => (stage w (e m)).val x
  change ρ.L (a - profile α v • b) = ρ.L a - profile α v * ρ.L b
  rw [map_sub,map_smul,smul_eq_mul]

theorem annihilate (hw : w ∈ S) (joint : JointRows w F α e S)
    (paid : ∀ ρ : Reader, ∀ x, Reached w F S x → ∀ u : List Rows,
      rawWord u (ρ.field fun m => stage w (e m)) x =
        profile α u * (ρ.field (fun m => stage w (e m)) x))
    (top : ∀ ρ : Reader, ∀ q : Rows, q.j = n → ∀ x,
      CyclicCut.equation (ρ.field fun m => stage w (e m)) α q x) :
    spaceOf w F α S ≤ transient.comap (sequenceOf e) := by
  apply Submodule.span_le.mpr
  intro d hd
  apply (reader_separation (sequenceOf e d)).mp
  intro ρ
  change Row w F S α d at hd
  cases hd with
  | root x hx v =>
    rw [value,errorWord,paid ρ x hx v,sub_self]
  | central x q h => exact (at_reader w hw α e q x ρ).mp (top ρ q h x)
  | sheets x hx u v =>
    rw [map_sum,map_sum]
    simp only [value]
    have eq := filtered_total α u v (ρ.field fun m => stage w (e m)) x (paid ρ x hx)
    rw [exact_filter,counted] at eq
    exact eq
  | orbit x y l v =>
    rw [map_sub,map_sub,sub_eq_zero]
    induction l with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ij => exact ih.trans ij
    | orbit x y h =>
      apply congrArg ρ.L
      funext m
      have old : (stage w (e m)).val y = (stage w (e m)).val x :=
        word_orbit w hw _ [] x y h
      simp only [sequenceOf,defect,LinearMap.coe_mk,AddHom.coe_mk,word_orbit w hw _ v x y h,old]
    | turn u g a =>
      obtain ⟨k,hk⟩ := fixed_words w F u hw α e joint v
      exact ρ.agrees k fun m hm => (hk m hm g a).symm

/-- Use one cutoff for the full intersection, even if the coefficients
of a proposed relation change at every subsequent level. -/
theorem common_cut {k : ℕ} (D : Fin k → Form n)
    (clear : spaceOf w F α S ≤ transient.comap (sequenceOf e)) :
    ∃ l, ∀ m ≥ l, ∀ b : Fin k → ℂ, (∑ i, b i • D i) ∈ spaceOf w F α S →
      ∑ i, b i * D i (e m) = 0 := by
  let v := fun i => sequenceOf e (D i)
  obtain ⟨l,hl⟩ := InvariantMove.available v
  refine ⟨l,?_⟩
  intro m hm b mem
  have included : sequenceOf e (∑ i, b i • D i) ∈ InvariantMove.rows v := by
    rw [map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (InvariantMove.coordinate v i)
  have h := hl m hm _ included (clear mem)
  rw [map_sum,Finset.sum_apply] at h
  simp only [map_smul,Pi.smul_apply,smul_eq_mul] at h
  exact h

theorem no_unit_on_history (hw : w ∈ S) (hn : 1 < n) :
    ∃ (β : LocalHecke.Prime → Fin n → ℂ) (c : ℕ → Sites n),
      JointRows w F β c S ∧ (∀ m, (stage w (c m)).val 1 = 1) ∧
      (∀ k (q : Fin k → Rows) (z : Fin k → G),
        ∃ l, ∀ m ≥ l, ∀ b : Fin k → ℂ,
          (∑ i, b i • test w β (q i) (z i)) ∈ spaceOf w F β S →
          ∑ i, b i * (residual w (q i) ((q i).expected β) (c m)).val (z i) = 0) ∧
      (∀ D : ℕ → ↥(spaceOf w F β S), ∀ y : ℕ → G,
        let X := samples w c y
        let R := fun i => sequenceOf c (D i).val
        ∃ t : Run R X, ∃ ρ : Reader,
          (∀ i, ρ.L (R i) = 0) ∧
          (∀ k (i : Fin k), (t.val k).val i = true ↔ ρ.L (X i) = 0) ∧
          (∀ k, ¬ ∃ b : Fin k → ℂ, ∃ l, ∀ m ≥ l, ∑ i, b i * R i m = 1)) ∧
      ∀ ρ : Reader, let f := ρ.field fun m => stage w (c m)
        f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ x, f (ratAdele n γ * x) = f x) ∧
        (∀ p ∉ S, IsUnramified p f) ∧
        (∀ x, Continuous (fun t : FiniteGL n => f (atFinite x t))) ∧
        ∀ (q : Rows) (x : G), test w β q x ∈ spaceOf w F β S →
          CyclicCut.equation f β q x := by
  obtain ⟨β,c,joint,norm,laws,games,_⟩ := normalized_game w F hw hn
  have central (ρ : Reader) (q : Rows) (hq : q.j = n) (x : G) :
      CyclicCut.equation (ρ.field fun m => stage w (c m)) β q x := by
    have ur (m : ℕ) : IsUnramified q.p (stage w (c m)).val :=
      blend_unramified w hw _ _ q.hp
    have action (m : ℕ) (y : G) : (sheets q (stage w (c m))).val y =
        (stage w (c m)).val y :=
      (central_action q hq _ (ur m) y).trans (blend_global w _ _ _)
    obtain ⟨s⟩ := (games (fun _ => q) (fun _ => 1)).2.1 1 (fun _ => Or.inr hq)
    obtain ⟨d,_,_,one,hit⟩ := (games (fun _ => q) (fun _ => 1)).2.2 1 s 0
    have eq : CyclicCut.equation (stage w d).val β q 1 := (hit 0).2
    have good : IsUnramified q.p (stage w d).val := blend_unramified w hw _ _ q.hp
    have atMark : (sheets q (stage w d)).val 1 = (stage w d).val 1 :=
      (central_action q hq _ good 1).trans (blend_global w d _ _)
    rw [CyclicCut.equation,as_sum _ _ good,atMark,one,mul_one] at eq
    refine ρ.apply_equation _ β q x ur 0 (fun m _ => ?_)
    rw [CyclicCut.equation,as_sum _ _ (ur m),action,← eq,one_mul]
  have clear := annihilate w F β c hw joint (fun ρ => (laws ρ).2.2.2.2.2.2) central
  refine ⟨β,c,joint,norm,?_,?_,?_⟩
  · intro k q z
    exact common_cut w F β c (fun i => test w β (q i) (z i)) clear
  · intro D y X R
    have no (k : ℕ) : ¬ ∃ b : Fin k → ℂ, ∃ l, ∀ m ≥ l, ∑ i, b i * R i m = 1 := by
      rintro ⟨b,l,unit⟩
      obtain ⟨j,hj⟩ := common_cut w F β c (fun i : Fin k => (D i).val) clear
      have clash := hj (max l j) (le_max_right _ _) b
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (D i).property)
      exact one_ne_zero ((unit _ (le_max_left l j)).symm.trans clash)
    rcases (play R X).2 with hit | miss
    · obtain ⟨t,ρ,h,agree⟩ := hit
      exact ⟨t,ρ,h,agree,no⟩
    obtain ⟨k,_,bad⟩ := miss
    exact (no k bad).elim
  intro ρ f
  obtain ⟨one,cusp,left,ur,ct,_⟩ := laws ρ
  refine ⟨one,cusp,left,ur,ct,?_⟩
  intro q x hx
  exact (at_reader w hw β c q x ρ).mpr (ρ.erase _ (clear hx))

#print axioms common_cut
#print axioms no_unit_on_history
end UnitExclusion
end HeckeGame
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace UnitExclusionAudit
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
  let root := ``FullHistory.HeckeGame.UnitExclusion.no_unit_on_history
  let names := ((visit env root).run {}).2.toList
  for target in [``FullHistory.HeckeGame.normalized_game,
      ``FullHistory.HeckeGame.UnitExclusion.common_cut, ``FullHistory.HeckeGame.UnitExclusion.annihilate,
      ``FullHistory.InvariantMove.available, ``Foundations.Logic.Survival.complete_survival,
      ``FullHistory.word_history, ``FullHistory.keeps, ``FullHistory.JointRows,
      ``FullHistory.HeckeGame.realize, ``FullHistory.HeckeGame.prefix_field,
      ``FullHistory.HeckeGame.all_indices, ``FullHistory.HeckeGame.filtered_total,
      ``FullHistory.HeckeGame.reaches_occupied, ``FullHistory.HeckeGame.certificate,
      ``FullHistory.Occupation.fixed_words, ``FullHistory.PairMove.joint_dual,
      ``Foundations.Logic.CapacityRank.eq_of_rank, ``frame_table, ``joint_cut, ``exact_filter,
      ``Preselect.target_words] do
    unless names.contains target do throwError "Missing {target} from {root}"
  let hits := names.filter fun name =>
    ["Galois","Faltings","Asymptotics","cusp_test","sample_params","sample_site",
      "same_unipotent","recurrent_zero","scale_read","constant_shear","close_pairs",
      "endpoint_cover","finite_frames","compactLevel"].any fun key => name.toString.contains key
  unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
  logInfo m!"{root} passed the ATG dependency audit ({names.length} project declarations)."
end UnitExclusionAudit
