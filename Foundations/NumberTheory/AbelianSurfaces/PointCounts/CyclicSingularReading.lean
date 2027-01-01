import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSingletonFilter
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
namespace Reverse

open Occupation Occupation.Census PointCounts.SingularIndex
namespace Singular
open Foundations.Substitutions.Geometry.PhysicalWordRealization
open PisotSpec.IntrinsicTiling (InvariantFlow)
variable (F : Finset LocalHecke.Prime) (β : LocalHecke.Prime → Fin n → ℂ)
    (e : ℕ → Sites n) (u : List (HeckeConstraint n S)) (q : HeckeConstraint n S)

def signal (i : Fin (width w F u)) (m : ℕ) : ℂ :=
  (residual w q (q.expected β) (e m)).val (walk u (Occupation.Census.rep w F u i))

def load (i : Fin (width w F u)) : ℕ → ℂ :=
  (Fintype.card (Lifts w F u i) : ℂ) • signal w F β e u q i

/-- Every digit is read in the original substitution block. -/
def tile {r : ℕ} [NeZero r] (b j : Fin r) : Fin r :=
  ((thue r).img b).get ⟨j.val, by
    change j.val < (List.ofFn (fun i : Fin r => b + i)).length
    rw [List.length_ofFn]
    exact j.isLt⟩

theorem tile_exact {r : ℕ} [NeZero r] (b j : Fin r) : tile b j = b + j := by
  simp only [tile,thue,List.get_eq_getElem,List.getElem_ofFn,Fin.eta]

theorem block_sum {r : ℕ} [NeZero r] {M : Type} [AddCommMonoid M]
    (b : Fin r) (v : Fin r → M) : ∑ j, v (tile b j) = ∑ i, v i := by
  simp only [tile_exact]
  exact Equiv.sum_comp (Equiv.addLeft b) v

/-- The physical class weights are attached before applying a common digit shift. -/
theorem sum_paid (hw : w ∈ S) (joint : JointRows w F β e S)
    (root : ∀ ρ : Reader, ∀ v : List Rows,
      rawWord v (ρ.field fun m => stage w (e m)) 1 =
        profile β v * (ρ.field (fun m => stage w (e m)) 1)) :
    (∑ i, load w F β e u q i) ∈ transient := by
  apply (reader_separation _).mp
  intro ρ
  let f := ρ.field fun m => stage w (e m)
  let v := fun a => errorWord β [q] f (walk u a)
  have atSite (x : G) :
      errorWord β [q] f x = ρ.L (fun m => (residual w q (q.expected β) (e m)).val x) := by
    have eq := UnitExclusion.value w β e ρ [q] x
    rw [← eq]
    apply congrArg ρ.L
    funext m
    simp only [UnitExclusion.sequenceOf,defect,LinearMap.coe_mk,AddHom.coe_mk,
      profile,List.map_singleton,List.prod_singleton,residual_apply]
  have linked (a b : Route u) (h : Link w F S (walk u a) (walk u b)) : v a = v b := by
    unfold v
    rw [atSite,atSite]
    exact linked_read w F hw β e joint id (fun _ => le_rfl) ρ q h
  have total := filtered_total β u [q] f 1 (root ρ)
  rw [exact_filter,counted] at total
  simp only [one_mul] at total
  rw [map_sum]
  refine Eq.trans ?_ ((Occupation.Census.weighted w F u v linked).symm.trans total)
  apply Finset.sum_congr rfl
  intro i _
  rw [load,map_smul,smul_eq_mul]
  exact congrArg ((Fintype.card (Lifts w F u i) : ℂ) * ·) (atSite _).symm

omit [NeZero n] in
/-- All the lifts of a class travel together. A single common surviving
value cannot cancel against classes already erased by the prefix. -/
theorem no_common {M : Type} [AddCommGroup M] [Module ℂ M]
    (v : Fin (width w F u) → M)
    (total : ∑ i, (Fintype.card (Lifts w F u i) : ℂ) • v i = 0)
    (a : Fin (width w F u)) (same : ∀ i, v i = 0 ∨ v i = v a) :
    v a = 0 := by
  by_contra ne
  let J := Finset.univ.filter (fun i => v i = v a)
  have hit : a ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have pos : 0 < ∑ i ∈ J, Fintype.card (Lifts w F u i) := by
    have p : 0 < Fintype.card (Lifts w F u a) :=
      Fintype.card_pos_iff.mpr ⟨⟨Occupation.Census.rep w F u a,phase_rep w F u a⟩⟩
    exact p.trans_le (Finset.single_le_sum (f := fun i => Fintype.card (Lifts w F u i))
      (fun _ _ => Nat.zero_le _) hit)
  have eq : ((∑ i ∈ J, Fintype.card (Lifts w F u i) : ℕ) : ℂ) • v a = 0 := by
    rw [Nat.cast_sum,Finset.sum_smul,← total]
    calc
      _ = ∑ i ∈ J, (Fintype.card (Lifts w F u i) : ℂ) • v i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i hi out
        have h := (same i).resolve_right fun h => out (Finset.mem_filter.mpr ⟨hi,h⟩)
        rw [h,smul_zero]
  exact ne ((smul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr pos.ne'))

/-- Test the whole singular block in the quotient by all previous
equations, on the original normalized history. -/
theorem singular_history (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (c : ℕ → Sites n),
      JointRows w F α c S ∧ (∀ m, (stage w (c m)).val 1 = 1) ∧
      ∀ (r : ℕ → Rows) (y : ℕ → G),
        let D := checks w α c r y
        let X := samples w c y
        CompleteSurvival.{0,0} (L := Level D X) (forget D X) ∧
        ∀ (k : ℕ) (t : List Rows),
          let p := (previous D k).mkQ
          let v := fun i => p (signal w F α c t (r k) i)
          (∀ b, ∑ j, p (load w F α c t (r k) (tile b j)) = 0) ∧
          (∀ a, (∀ i, v i = 0 ∨ v i = v a) → v a = 0) ∧
          (∀ a, y k = walk t (Occupation.Census.rep w F t a) →
            Nonempty (Level D X k) →
            (∀ i, v i = 0 ∨ v i = v a) →
            Nonempty (Level D X (k+1)) ∧ ∀ b, ¬ Relation D k b) := by
  obtain ⟨α,c,joint,norm,laws,games,_⟩ := normalized_game w F hw hn
  refine ⟨α,c,joint,norm,?_⟩
  intro r y D X
  refine ⟨(games r y).1,?_⟩
  intro k t p v
  have root : Reached w F S (1 : G) :=
    .target (.path [] ⟨List.nodup_nil,fun _ h => False.elim (List.not_mem_nil h)⟩)
  have paid := sum_paid w F α c t (r k) hw joint
    (fun ρ => (laws ρ).2.2.2.2.2.2 _ root)
  have total : ∑ i, p (load w F α c t (r k) i) = 0 := by
    rw [← map_sum,← LinearMap.mem_ker]
    unfold p
    rw [Submodule.ker_mkQ]
    exact Submodule.mem_sup_left paid
  have clear : ∀ a, (∀ i, v i = 0 ∨ v i = v a) → v a = 0 := by
    apply no_common w F t v
    simp only [load,map_smul] at total
    exact total
  refine ⟨fun b => (block_sum b (fun i => p (load w F α c t (r k) i))).trans total,clear,?_⟩
  intro a atSite live same
  have h : p (D k) = 0 := by
    have repEq : D k = signal w F α c t (r k) a := by
      unfold D checks
      rw [atSite]
      rfl
    rw [repEq]
    exact clear a same
  have only := (singleton_iff D X k live 0).mpr (by rw [zero_smul]; exact h)
  have passes : (0 : ℂ) ∈ palette D k := by rw [only]; exact Set.mem_singleton _
  refine ⟨(next_iff D X k).mpr passes,?_⟩
  intro b rel
  have clash := recover D k rel passes
  rw [mul_zero] at clash
  exact one_ne_zero clash.symm

/-- Test the claimed scalar against the entire physical window.
The same quotient and prefix are used at every tile. -/
theorem tiling_test (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (c : ℕ → Sites n),
      JointRows w F α c S ∧ (∀ m, (stage w (c m)).val 1 = 1) ∧
      ∀ (r : ℕ → Rows) (y : ℕ → G),
        let D := checks w α c r y
        let X := samples w c y
        CompleteSurvival.{0,0} (L := Level D X) (forget D X) ∧
        ∀ (k : ℕ) (t : List Rows),
          let p := (previous D k).mkQ
          let v := fun i => p (signal w F α c t (r k) i)
          (∀ b, ∑ j, p (load w F α c t (r k) (tile b j)) = 0) ∧
          ∀ a, y k = walk t (Occupation.Census.rep w F t a) →
          FirstEmpty (Level D X) (k+1) →
          ∃ s : ℂ, s ≠ 0 ∧ v a = s • p 1 ∧
            ∃ b, b ≠ a ∧ v b ≠ 0 ∧ v b ≠ s • p 1 ∧
            ∀ ℓ : Fin (width w F t) → ℝ, (∀ i, 0 < ℓ i) →
              let σ := thue (width w F t)
              Nonempty (PhysicalTiling σ.img ℓ) ∧ InvariantFlow σ ℓ ∧
              ∀ C : Configuration σ.img ℓ, ∀ d : ℤ,
                ∃ i j : Fin (width w F t + width w F t), i ≠ j ∧
                  C.label (d + (i.val : ℤ)) = a ∧ C.label (d + (j.val : ℤ)) = b := by
  obtain ⟨α,c,joint,norm,run⟩ := singular_history w F hw hn
  refine ⟨α,c,joint,norm,?_⟩
  intro r y D X
  obtain ⟨cs,st⟩ := run r y
  refine ⟨cs,?_⟩
  intro k t p v
  obtain ⟨total,clear,_⟩ := st k t
  refine ⟨total,?_⟩
  intro a atSite empty
  have live := empty.1 k (Nat.lt_succ_self k)
  obtain ⟨s,ns,hs,_⟩ := first_missing D X k empty
  have actual : D k = signal w F α c t (r k) a := by
    unfold D checks
    rw [atSite]
    rfl
  have hit : v a = s • p 1 := by
    change p (signal w F α c t (r k) a) = _
    rw [← actual]
    exact (singleton_iff D X k live s).mp hs
  have nz : v a ≠ 0 := by
    intro vanish
    have h : p (D k) = 0 := by rw [actual]; exact vanish
    have only := (singleton_iff D X k live 0).mpr (by rw [zero_smul]; exact h)
    exact ns (Set.singleton_injective (hs.symm.trans only))
  have more : ∃ b, v b ≠ 0 ∧ v b ≠ v a := by
    by_contra no
    apply nz
    apply clear a
    intro i
    by_cases h : v i = 0
    · exact Or.inl h
    exact Or.inr (Classical.byContradiction fun h' => no ⟨i,h,h'⟩)
  obtain ⟨b,nb,diff⟩ := more
  have ne : b ≠ a := fun h => diff (congrArg v h)
  refine ⟨s,ns,hit,b,ne,nb,fun h => diff (h.trans hit.symm),?_⟩
  intro ℓ pos σ
  obtain ⟨physical,flow⟩ := tiling_of_classes b a ne ℓ pos
  refine ⟨physical,flow,?_⟩
  intro C d
  obtain ⟨E,lab⟩ := complete_window C d
  exact ⟨E a,E b,fun eq => ne (E.injective eq.symm),lab a,lab b⟩

#print axioms no_common
#print axioms singular_history
#print axioms tiling_test
end Singular
end Reverse
end HeckeGame
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace SingularAudit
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
  let root := ``FullHistory.HeckeGame.Reverse.Singular.tiling_test
  let names := ((visit env root).run {}).2.toList
  for target in [``FullHistory.HeckeGame.normalized_game,
      ``FullHistory.HeckeGame.Reverse.singleton_iff, ``FullHistory.HeckeGame.Reverse.first_missing,
      ``FullHistory.HeckeGame.Reverse.Singular.no_common, ``FullHistory.HeckeGame.Reverse.Singular.block_sum,
      ``FullHistory.Occupation.Census.complete_window, ``FullHistory.Occupation.Census.weighted,
      ``PisotSpec.IntrinsicTiling.tiling_iff, ``PisotSpec.IntrinsicTiling.flow_iff,
      ``Foundations.Logic.Survival.complete_survival, ``FullHistory.Occupation.linked_read,
      ``exact_filter, ``accepted_iff, ``agreesAt_iff, ``FullHistory.word_history] do
    unless names.contains target do throwError "Missing {target} from {root}"
  let hits := names.filter fun name =>
    ["Galois","Faltings","Asymptotics","cusp_test","sample_params","sample_site",
      "same_unipotent","recurrent_zero","scale_read","constant_shear","close_pairs",
      "endpoint_cover","finite_frames","compactLevel"].any fun key => name.toString.contains key
  unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
  logInfo m!"{root} passed the ATG dependency audit ({names.length} project declarations)."
end SingularAudit
