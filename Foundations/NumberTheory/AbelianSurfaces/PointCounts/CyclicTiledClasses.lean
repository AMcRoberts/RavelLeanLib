import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicRemainder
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

section Literal
variable {r : ℕ} [NeZero r]

theorem tiling_of_classes (a b : Fin r) (ne : a ≠ b) (ℓ : Fin r → ℝ)
    (pos : ∀ i, 0 < ℓ i) :
    Nonempty (PhysicalTiling (thue r).img ℓ) ∧ InvariantFlow (thue r) ℓ := by
  have hr : 1 < r := by
    by_contra h
    have one := le_antisymm (le_of_not_gt h) (NeZero.pos r)
    exact ne (Fin.ext ((Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (a.isLt.trans_le one.le))).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (b.isLt.trans_le one.le))).symm))
  have grows : PisotSpec.IntrinsicTiling.hasTiling (thue r) = true := by
    apply (hasTiling_iff_long _).mpr
    intro N
    refine ⟨N,a,?_⟩
    rw [PisotSpec.IntrinsicTiling.width,(literal N a).1]
    exact (Nat.lt_two_pow_self (n := N)).le.trans (Nat.pow_le_pow_left hr N)
  exact ⟨(tiling_iff _ ℓ pos).mpr grows,(flow_iff _ ℓ pos).mpr grows⟩

/-- Every legal window of two widths contains an entire substitution block. -/
theorem complete_window {ℓ : Fin r → ℝ} (C : Configuration (thue r).img ℓ) (s : ℤ) :
    ∃ e : Fin r ↪ Fin (r+r), ∀ i, C.label (s + ((e i).val : ℤ)) = i := by
  let L := (List.range (r+r)).map (fun j : ℕ => C.label (s+(j:ℤ)))
  have size : L.length = r+r := by unfold L; rw [List.length_map,List.length_range]
  obtain ⟨k,a,h⟩ := C.legal s (r+r)
  rw [← PisotSpec.SingularTiling.iter_eq_substituteIterate] at h
  obtain ⟨p,t,eq⟩ := h
  change p ++ L ++ t = (thue r).iter k a at eq
  cases k with
  | zero =>
    have hlen := congrArg List.length eq
    rw [List.length_append,List.length_append,size,(literal 0 a).1,pow_zero] at hlen
    have big : 1 < r+r := Nat.add_lt_add_of_le_of_lt (NeZero.pos r) (NeZero.pos r)
    have small : r+r ≤ 1 := calc
      r+r ≤ p.length + (r+r) := Nat.le_add_left _ _
      _ ≤ p.length + (r+r) + t.length := Nat.le_add_right _ _
      _ = 1 := hlen
    exact (big.not_ge small).elim
  | succ k =>
    let j := p.length / r + 1
    have cover (i : Fin r) : ∃ d : Fin (r+r), C.label (s + (d.val : ℤ)) = i := by
      obtain ⟨x,⟨blockEq,letter⟩,_⟩ := unique_digit a i k j
      have left : p.length ≤ x := by
        have h1 : p.length < j*r := (Nat.div_lt_iff_lt_mul (NeZero.pos r)).mp
          (Nat.lt_succ_self _)
        have h2 : j*r ≤ x := by rw [← blockEq]; exact Nat.div_mul_le_self _ _
        exact h1.le.trans h2
      have right : x < p.length + L.length := by
        have h1 : x < (j+1)*r := (Nat.div_lt_iff_lt_mul (NeZero.pos r)).mp
          (blockEq.trans_lt (Nat.lt_succ_self j))
        rw [size,← Nat.add_assoc]
        unfold j at h1
        rw [Nat.add_mul,Nat.add_mul,one_mul] at h1
        exact h1.trans_le (Nat.add_le_add (Nat.add_le_add (Nat.div_mul_le_self _ _) le_rfl) le_rfl)
      let d := x - p.length
      have hd : d < L.length := (Nat.sub_lt_iff_lt_add left).mpr (by
        rw [Nat.add_comm]; exact right)
      have bound : x < ((thue r).iter (k+1) a).length := by
        rw [← eq,List.length_append,List.length_append]
        exact right.trans_le (Nat.le_add_right _ _)
      have letterAt := ((literal (k+1) a).2 ⟨x,bound⟩).trans letter
      change ((thue r).iter (k+1) a)[x] = i at letterAt
      rw [List.getElem_of_eq eq.symm bound,List.getElem_append_left (by rw [List.length_append]; exact right),
        List.getElem_append_right left] at letterAt
      refine ⟨⟨d,hd.trans_eq size⟩,?_⟩
      change L[d] = i at letterAt
      unfold L at letterAt
      rw [List.getElem_map,List.getElem_range] at letterAt
      exact letterAt
    choose e he using cover
    refine ⟨⟨e,?_⟩,he⟩
    intro i j h
    exact (he i).symm.trans ((congrArg (fun d : Fin (r+r) =>
      C.label (s + (d.val : ℤ))) h).trans (he j))
end Literal

/-- The same readout on each labelled tile, with the original multiplicities. -/
theorem tiled_history (F : Finset LocalHecke.Prime) (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (f : G → ℂ),
      f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ x, f (ratAdele n γ * x) = f x) ∧
      (∀ p ∉ S, IsUnramified p f) ∧
      (∀ x, Continuous (fun t : FiniteGL n => f (atFinite x t))) ∧
      (∀ k, ∀ x ∈ covered w F S n k, ∀ q : Rows, CyclicCut.equation f α q x) ∧
      ∀ (t : List Rows) (a : Route t) (i : Other w F t a),
        let r := width w F t
        let σ := thue r
        ∀ ℓ : Fin r → ℝ, (∀ b, 0 < ℓ b) →
          Nonempty (PhysicalTiling σ.img ℓ) ∧ InvariantFlow σ ℓ ∧
          ∀ C : Configuration σ.img ℓ, ∀ s : ℤ,
            ∃ E : Fin r ↪ Fin (r+r),
              let site := fun b => walk t (rep w F t (C.label (s + ((E b).val : ℤ))))
              (∀ b, C.label (s + ((E b).val : ℤ)) = b) ∧
              (site i.val ≠ site (phase w F t a)) ∧
              ∀ q : Rows,
                let v := fun x => rawWord [q] f x - q.expected α * f x
                (∀ d, CyclicCut.equation f α q (walk t d) ↔
                      CyclicCut.equation f α q (site (phase w F t d))) ∧
                (∀ d, v (walk t d) = v (site (phase w F t d))) ∧
                (¬ CyclicCut.equation f α q (walk t a) →
                  ∃ b : Fin r, E b ≠ E (phase w F t a) ∧
                    ¬ CyclicCut.equation f α q (site b) ∧
                    ¬ CyclicCut.equation f α q (site (phase w F t a))) ∧
                (∑ d : Route t, v (walk t d)) =
                  ∑ b : Fin r, (Fintype.card (Lifts w F t b) : ℂ) * v (site b) := by
  obtain ⟨α,f,one,cusp,left,ur,ct,paid,all⟩ := level_census w F hw hn
  refine ⟨α,f,one,cusp,left,ur,ct,paid,?_⟩
  intro t a i r σ ℓ pos
  obtain ⟨live,flow⟩ := tiling_of_classes i.val (phase w F t a) i.property ℓ pos
  refine ⟨live,flow,?_⟩
  intro C s
  obtain ⟨E,lab⟩ := complete_window C s
  refine ⟨E,?_⟩
  intro site
  have loc (b : Fin r) : site b = walk t (rep w F t b) := by
    unfold site
    rw [lab b]
  refine ⟨lab,?_,?_⟩
  · rw [loc,loc]
    intro eq
    have link : Link w F S (walk t (rep w F t i.val))
        (walk t (rep w F t (phase w F t a))) := by rw [eq]; exact Link.refl _
    have same := (phase_eq w F t _ _).mpr link
    rw [phase_rep,phase_rep] at same
    exact i.property same
  intro q v
  obtain ⟨_,_,out,rd,total,pair⟩ := all t q a
  refine ⟨fun d => ?_,fun d => ?_,?_,?_⟩
  · rw [loc]; exact out d
  · rw [loc]; exact rd d
  · intro bad
    obtain ⟨b,_,_,missA,missB,_⟩ := pair bad
    refine ⟨b.val,fun h => b.property (E.injective h),?_,?_⟩
    · rw [loc]; exact missB
    · rw [loc]; exact missA
  · simp only [loc]
    exact total

#print axioms tiling_of_classes
#print axioms complete_window
#print axioms tiled_history
end Census
end Occupation
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace TiledAudit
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
  let root := ``FullHistory.Occupation.Census.tiled_history
  let names := ((visit env root).run {}).2.toList
  for target in [``Foundations.Logic.Survival.complete_survival,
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
end TiledAudit
