import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicTiledClasses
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

open Foundations.Substitutions.Geometry.PhysicalWordRealization
open PisotSpec.IntrinsicTiling (InvariantFlow flow_iff tiling_iff hasTiling_iff_long)

namespace Owners
open Foundations.Logic.CapacityRank
variable (F : Finset LocalHecke.Prime) (u : List (HeckeConstraint n S)) (a : Route u)

abbrev Owner := (Coin u a ⊕ Ordinary w F u a) ⊕ Tiling w F u a

def column (g : allowed w F n) : Owner w F u a ≃ Route u :=
  (assembly w F u a).trans (move w F u g)

def owner (g : allowed w F n) (b : Fin (width w F u)) : Owner w F u a :=
  (column w F u a g).symm (rep w F u b)

omit [NeZero n] in
theorem occupies (g : allowed w F n) (b : Fin (width w F u)) :
    column w F u a g (owner w F u a g b) = rep w F u b ∧
    (∀ p, accepted u (column w F u a g p) (rep w F u b) ↔ p = owner w F u a g b) ∧
    phase w F u (assembly w F u a (owner w F u a g b)) = b := by
  have hit := (column w F u a g).apply_symm_apply (rep w F u b)
  refine ⟨hit,fun p => ?_,?_⟩
  · rw [accepted_iff]
    exact ⟨fun h => (column w F u a g).injective (h.trans hit.symm),fun h => h.symm ▸ hit⟩
  · rw [← phase_move w F u g]
    exact (congrArg (phase w F u) hit).trans (phase_rep w F u b)

omit [NeZero n] in
theorem three_way (g : allowed w F n) (good : Set (Route u)) :
    Foundations.Logic.CapacityRank.rank good + Foundations.Logic.CapacityRank.rank goodᶜ =
      ((slots w F u g).map (Int.castRingHom ℚ)).rank ∧
    ((slots w F u g).map (Int.castRingHom ℚ)).rank =
      1 + Fintype.card (Ordinary w F u a) +
        ∑ i : Other w F u a, Fintype.card (Lifts w F u i.val) := by
  constructor
  · rw [filled,Foundations.Logic.CapacityRank.rank,Foundations.Logic.CapacityRank.rank,
      projector,projector,Matrix.trace_diagonal,Matrix.trace_diagonal,← Finset.sum_add_distrib]
    have ones : Fintype.card (Route u) = ∑ _i : Route u, (1 : ℕ) := by
      rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
    rw [ones]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ good
    · simp only [Set.mem_compl_iff,h,not_true_eq_false,if_false,add_zero,if_true]
    · simp only [Set.mem_compl_iff,h,not_false_eq_true,if_true,if_false,zero_add]
  · rw [← count w F u a g,coin_one]

omit [NeZero n] in
theorem two_classes (bad : Set (Route u)) (i j : Fin (width w F u)) (ne : i ≠ j)
    (left : ∀ d, phase w F u d = i → d ∈ bad)
    (right : ∀ d, phase w F u d = j → d ∈ bad) :
    Fintype.card (Lifts w F u i) + Fintype.card (Lifts w F u j) ≤
      Foundations.Logic.CapacityRank.rank bad := by
  let lift : Lifts w F u i ⊕ Lifts w F u j → ↥bad :=
    Sum.elim (fun b => ⟨b.val,left _ b.property⟩) (fun b => ⟨b.val,right _ b.property⟩)
  have inj : Function.Injective lift := by
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : ↥bad => z.val) h))
    · exact (ne (x.property.symm.trans ((congrArg (phase w F u) (congrArg (fun z : ↥bad => z.val) h)).trans
        y.property))).elim
    · exact (ne (y.property.symm.trans ((congrArg (phase w F u) (congrArg (fun z : ↥bad => z.val) h.symm)).trans
        x.property))).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : ↥bad => z.val) h))
  have le := Fintype.card_le_of_injective lift inj
  rw [Fintype.card_sum] at le
  rw [Foundations.Logic.CapacityRank.rank,projector,Matrix.trace_diagonal,
    ← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  exact le.trans_eq (Fintype.card_subtype _)

/-- Audit the two marked tiles in the original column population.
The owner is computed before any equation is tested. -/
theorem tile_owners (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (f : G → ℂ),
      f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ x, f (ratAdele n γ * x) = f x) ∧
      (∀ p ∉ S, IsUnramified p f) ∧
      (∀ x, Continuous (fun t : FiniteGL n => f (atFinite x t))) ∧
      (∀ k, ∀ x ∈ covered w F S n k, ∀ q : Rows, CyclicCut.equation f α q x) ∧
      ∀ (t : List Rows) (b : Route t) (_ : Other w F t b),
        let r := width w F t
        let σ := thue r
        ∀ ℓ : Fin r → ℝ, (∀ i, 0 < ℓ i) →
          Nonempty (PhysicalTiling σ.img ℓ) ∧ InvariantFlow σ ℓ ∧
          ∀ C : Configuration σ.img ℓ, ∀ s : ℤ,
            ∃ E : Fin r ↪ Fin (r+r),
              let site := fun i => walk t (rep w F t (C.label (s + ((E i).val : ℤ))))
              (∀ i, C.label (s + ((E i).val : ℤ)) = i) ∧
              ∀ (q : Rows) (g : allowed w F n),
                let good := {d : Route t | CyclicCut.equation f α q (walk t d)}
                let cap := ((slots w F t g).map (Int.castRingHom ℚ)).rank
                (Foundations.Logic.CapacityRank.rank good +
                  Foundations.Logic.CapacityRank.rank goodᶜ = cap) ∧
                (cap = 1 + Fintype.card (Ordinary w F t b) +
                  ∑ i : Other w F t b, Fintype.card (Lifts w F t i.val)) ∧
                (∀ i, (∀ p, accepted t (column w F t b g p) (rep w F t i) ↔
                  p = owner w F t b g i) ∧
                  (CyclicCut.equation f α q (site i) ↔
                    assembly w F t b (owner w F t b g i) ∈ good)) ∧
                (b ∉ good → ∃ i, let j := phase w F t b
                  E i ≠ E j ∧ owner w F t b g i ≠ owner w F t b g j ∧
                  assembly w F t b (owner w F t b g i) ∉ good ∧
                  assembly w F t b (owner w F t b g j) ∉ good ∧
                  Fintype.card (Lifts w F t i) + Fintype.card (Lifts w F t j) ≤
                    Foundations.Logic.CapacityRank.rank goodᶜ) := by
  obtain ⟨α,f,one,cusp,left,ur,ct,paid,run⟩ := tiled_history w F hw hn
  refine ⟨α,f,one,cusp,left,ur,ct,paid,?_⟩
  intro t b i r σ ℓ pos
  obtain ⟨live,flow,windows⟩ := run t b i ℓ pos
  refine ⟨live,flow,?_⟩
  intro C s
  obtain ⟨E,lab,_,read⟩ := windows C s
  refine ⟨E,?_⟩
  intro site
  refine ⟨lab,?_⟩
  intro q g good cap
  obtain ⟨eq,_,fail,_⟩ := read q
  have atOwner (x : Fin r) : CyclicCut.equation f α q (site x) ↔
      assembly w F t b (owner w F t b g x) ∈ good := by
    have test := eq (assembly w F t b (owner w F t b g x))
    rw [(occupies w F t b g x).2.2] at test
    exact test.symm
  obtain ⟨balance,total⟩ := three_way w F t b g good
  refine ⟨balance,total,fun x => ⟨(occupies w F t b g x).2.1,atOwner x⟩,?_⟩
  intro bad
  obtain ⟨x,ne,hx,hb⟩ := fail bad
  let y := phase w F t b
  have diff : x ≠ y := fun h => ne (congrArg E h)
  have noCoin : owner w F t b g x ≠ owner w F t b g y := by
    intro h
    apply diff
    exact (occupies w F t b g x).2.2.symm.trans
      ((congrArg (fun z => phase w F t (assembly w F t b z)) h).trans (occupies w F t b g y).2.2)
  refine ⟨x,ne,noCoin,fun h => hx ((atOwner x).mpr h),fun h => hb ((atOwner y).mpr h),?_⟩
  apply two_classes w F t goodᶜ x y diff
  · intro d hd hdGood
    exact hx (hd ▸ (eq d).mp hdGood)
  · intro d hd hdGood
    have h := (eq d).mp hdGood
    rw [hd] at h
    exact hb h

#print axioms occupies
#print axioms three_way
#print axioms two_classes
#print axioms tile_owners
end Owners
end Census
end Occupation
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace OwnersAudit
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
  let root := ``FullHistory.Occupation.Census.Owners.tile_owners
  let names := ((visit env root).run {}).2.toList
  for target in [``FullHistory.Occupation.Census.tiled_history,
      ``FullHistory.Occupation.Census.Owners.three_way,
      ``FullHistory.Occupation.Census.Owners.occupies,
      ``FullHistory.Occupation.Census.Owners.two_classes,``Foundations.Logic.Survival.complete_survival,
      ``FullHistory.Occupation.Census.level_census,
      ``FullHistory.Occupation.Census.complete_window,
      ``PisotSpec.IntrinsicTiling.tiling_iff, ``PisotSpec.IntrinsicTiling.flow_iff,
      ``FullHistory.Occupation.full_history, ``FullHistory.Occupation.Census.assembly,
      ``FullHistory.Occupation.Census.single_owner, ``FullHistory.Occupation.Census.representatives,
      ``FullHistory.Occupation.Census.weighted, ``FullHistory.single_move, ``FullHistory.Occupation.linked_read,
      ``FullHistory.Occupation.fixed_words, ``filtered_rotation,
      ``FullHistory.Occupation.block_count, ``Foundations.Logic.CapacityRank.uniform_cut,
      ``Foundations.Substitutions.Evolution.FiniteSurvivalSlots.rank_of_pivots,
      ``FullHistory.paired_history, ``FullHistory.PairMove.fixed_move,
      ``FullHistory.PairMove.joint_dual, ``FullHistory.common_reader,
      ``FullHistory.trace_survival, ``FullHistory.schedule,
      ``FullHistory.simultaneous_survival, ``FullHistory.distinct_endpoint,
      ``FullHistory.word_history, ``FullHistory.reader_separation,
      ``FullHistory.filtered_sum, ``exact_filter, ``Preselect.target_words,
      ``joint_cut, ``Shared.walk_site] do
    unless names.contains target do throwError "Missing {target} from {root}"
  let hits := names.filter fun name =>
    ["Galois","Faltings","Asymptotics","cusp_test","sample_params","sample_site",
      "same_unipotent","recurrent_zero","scale_read","constant_shear","close_pairs",
      "endpoint_cover","finite_frames","compactLevel"].any fun key => name.toString.contains key
  unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
  logInfo m!"{root} passed the ATG dependency audit ({names.length} project declarations)."
end OwnersAudit
