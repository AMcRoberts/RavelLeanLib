import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSlotCapacity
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
variable (F : Finset LocalHecke.Prime) (u : List (HeckeConstraint n S))

/-- Distinct group classes, before counting their indexed lifts. -/
abbrev Classes := ↥(Set.range (block w F u))
def width := Fintype.card (Classes w F u)
def phase (a : Route u) : Fin (width w F u) :=
  Fintype.equivFin (Classes w F u) ⟨block w F u a,a,rfl⟩

omit [NeZero n] in
theorem phase_eq (a b : Route u) :
    phase w F u a = phase w F u b ↔ Link w F S (walk u a) (walk u b) := by
  let cl := fun x => (⟨block w F u x,x,rfl⟩ : Classes w F u)
  let e := Fintype.equivFin (Classes w F u)
  change e (cl a) = e (cl b) ↔ _
  refine e.injective.eq_iff.trans ?_
  refine Subtype.ext_iff.trans ?_
  constructor
  · intro h
    have ha : a ∈ block w F u a := Link.refl _
    change block w F u a = block w F u b at h
    rw [h] at ha
    exact ha
  intro h
  change block w F u a = block w F u b
  ext d
  exact ⟨fun l => Link.trans l h,fun l => Link.trans l h.symm⟩

def rep (i : Fin (width w F u)) : Route u :=
  ((Fintype.equivFin (Classes w F u)).symm i).property.choose

omit [NeZero n] in
theorem phase_rep (i : Fin (width w F u)) : phase w F u (rep w F u i) = i := by
  let e := Fintype.equivFin (Classes w F u)
  have h : (⟨block w F u (rep w F u i),rep w F u i,rfl⟩ : Classes w F u) = e.symm i :=
    Subtype.ext (e.symm i).property.choose_spec
  exact (congrArg e h).trans (e.apply_symm_apply i)

omit [NeZero n] in
theorem phase_move (g : allowed w F n) (a : Route u) :
    phase w F u (move w F u g a) = phase w F u a :=
  (phase_eq w F u _ _).mpr (Link.turn u g a).symm

abbrev Lifts (i : Fin (width w F u)) := {a : Route u // phase w F u a = i}
abbrev Other (a : Route u) := {i : Fin (width w F u) // i ≠ phase w F u a}
abbrev Coin (a : Route u) := {b : Route u // accepted u a b}
abbrev Ordinary (a : Route u) :=
  {b : Lifts w F u (phase w F u a) // ¬ accepted u a b.val}
abbrev Tiling (a : Route u) := Σ i : Other w F u a, Lifts w F u i.val

omit [NeZero n] in
theorem coin_one (a : Route u) : Fintype.card (Coin u a) = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨a,(accepted_iff u a a).mpr rfl⟩,?_⟩
  intro b
  exact Subtype.ext ((accepted_iff u a b.val).mp b.property).symm

def same_index (a : Route u) :
    {b : Lifts w F u (phase w F u a) // accepted u a b.val} ≃ Coin u a where
  toFun b := ⟨b.val.val,b.property⟩
  invFun b := ⟨⟨b.val,congrArg (phase w F u) ((accepted_iff u _ _).mp b.property).symm⟩,b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def assembly (a : Route u) :
    (Coin u a ⊕ Ordinary w F u a) ⊕ Tiling w F u a ≃ Route u := by
  let same := phase w F u a
  let inner : Coin u a ⊕ Ordinary w F u a ≃ Lifts w F u same :=
    (Equiv.sumCongr (same_index w F u a).symm (Equiv.refl _)).trans
      (Equiv.sumCompl (fun b : Lifts w F u same => accepted u a b.val))
  let split : (Lifts w F u same ⊕ Tiling w F u a) ≃
      (Σ i, Lifts w F u i) := {
    toFun := Sum.elim (fun x => ⟨same,x⟩) (fun x => ⟨x.1.val,x.2⟩)
    invFun := fun z => if h : z.1 = same then .inl (h ▸ z.2) else .inr ⟨⟨z.1,h⟩,z.2⟩
    left_inv := by
      rintro (x | ⟨i,x⟩)
      · exact dif_pos rfl
      · exact dif_neg i.property
    right_inv := by
      rintro ⟨i,x⟩
      by_cases h : i = same
      · subst i
        dsimp only
        rw [dif_pos rfl]
        rfl
      · dsimp only
        rw [dif_neg h]
        rfl }
  exact ((Equiv.sumCongr inner (Equiv.refl _)).trans split).trans
    (Equiv.sigmaFiberEquiv (phase w F u))

omit [NeZero n] in
theorem count (a : Route u) (g : allowed w F n) :
    Fintype.card (Coin u a) + Fintype.card (Ordinary w F u a) +
      (∑ i : Other w F u a, Fintype.card (Lifts w F u i.val)) =
    ((slots w F u g).map (Int.castRingHom ℚ)).rank := by
  have h := Fintype.card_congr (assembly w F u a)
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sigma] at h
  rw [filled]
  exact h

instance positiveWidth : NeZero (width w F u) := by
  have live (v : List Rows) : Nonempty (Route v) := by
    induction v with
    | nil => exact ⟨()⟩
    | cons r v ih =>
      let _ := localSheetsGLFintype r.p n r.j r.hj
      obtain ⟨s⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card r.Sheet from r.degree_pos)
      obtain ⟨a⟩ := ih
      exact ⟨(s,a)⟩
  obtain ⟨a⟩ := live u
  exact ⟨((Nat.zero_le _).trans_lt (phase w F u a).isLt).ne'⟩

omit [NeZero n] in
/-- Construct all distinct phases by their actual digit addresses. The
multiplicity of a phase is kept separate from the number of phases. -/
theorem representatives (a : Route u) (l j : ℕ) (hj : j < width w F u ^ l) :
    let p := phase w F u a
    let t := (PointCounts.SingularIndex.thue (width w F u)).iter (l+1) p
    ∀ i : Other w F u a,
      let b := rep w F u i.val
      (∃! k : Fin t.length, k.val / width w F u = j ∧ t.get k = phase w F u b) ∧
      (∀ g : allowed w F n, ¬ Link w F S (walk u (move w F u g b)) (walk u a)) ∧
      ∀ k r : ℕ, PointCounts.SingularIndex.read (phase w F u b) k r ≠ PointCounts.SingularIndex.read p k r := by
  intro p t i b
  have e : phase w F u b = i.val := phase_rep w F u _
  refine ⟨?_,?_,?_⟩
  · obtain ⟨k,hk,only⟩ := unique_digit p (phase w F u b) l j
    have spec := literal (l+1) p
    have bound : k < t.length := by
      unfold t
      rw [spec.1,pow_succ,← Nat.div_lt_iff_lt_mul (NeZero.pos _),hk.1]
      exact hj
    refine ⟨⟨k,bound⟩,⟨hk.1,(spec.2 _).trans hk.2⟩,?_⟩
    intro d hd
    exact Fin.ext (only d.val ⟨hd.1,(spec.2 d).symm.trans hd.2⟩)
  · intro g h
    have eq := (phase_eq w F u _ _).mpr h
    rw [phase_move,e] at eq
    exact i.property eq
  intro k r h
  exact i.property (e.symm.trans (add_right_cancel h))

omit [NeZero n] in
theorem weighted (v : Route u → ℂ)
    (inv : ∀ a b, Link w F S (walk u a) (walk u b) → v a = v b) :
    ∑ a, v a = ∑ i : Fin (width w F u),
      (Fintype.card (Lifts w F u i) : ℂ) * v (rep w F u i) := by
  rw [← (Equiv.sigmaFiberEquiv (phase w F u)).sum_comp v,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have h (b : Lifts w F u i) : v b.val = v (rep w F u i) :=
    inv _ _ ((phase_eq w F u _ _).mp (b.property.trans (phase_rep w F u i).symm))
  change (∑ b : Lifts w F u i, v b.val) = _
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/- The owner of a matrix column is unique even before forgetting the
type and the multiplicity index of the owner. -/
omit [NeZero n] in
theorem single_owner (a : Route u) (g : allowed w F n) (d : Route u) :
    ∃! p : (Coin u a ⊕ Ordinary w F u a) ⊕ Tiling w F u a,
      accepted u (move w F u g (assembly w F u a p)) d := by
  let e := (assembly w F u a).trans (move w F u g)
  refine ⟨e.symm d,(accepted_iff u _ _).mpr (e.apply_symm_apply d),?_⟩
  intro p hp
  exact e.injective (((accepted_iff u _ _).mp hp).trans (e.apply_symm_apply d).symm)

theorem level_census (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (f : G → ℂ),
      f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ x, f (ratAdele n γ * x) = f x) ∧
      (∀ p ∉ S, IsUnramified p f) ∧
      (∀ x, Continuous (fun t : FiniteGL n => f (atFinite x t))) ∧
      (∀ k, ∀ x ∈ covered w F S n k, ∀ q : Rows, CyclicCut.equation f α q x) ∧
      ∀ (t : List Rows) (q : Rows) (a : Route t),
        let v := fun b => rawWord [q] f (walk t b) - q.expected α * f (walk t b)
        (∀ g : allowed w F n, Fintype.card (Coin t a) + Fintype.card (Ordinary w F t a) +
          (∑ i : Other w F t a, Fintype.card (Lifts w F t i.val)) =
            ((slots w F t g).map (Int.castRingHom ℚ)).rank) ∧
        (∀ (g : allowed w F n) (d : Route t),
          ∃! p, accepted t (move w F t g (assembly w F t a p)) d) ∧
        (∀ b, CyclicCut.equation f α q (walk t b) ↔
          CyclicCut.equation f α q (walk t (rep w F t (phase w F t b)))) ∧
        (∀ b, v b = v (rep w F t (phase w F t b))) ∧
        (∑ b, v b) = (∑ i : Fin (width w F t),
          (Fintype.card (Lifts w F t i) : ℂ) * v (rep w F t i)) ∧
        (¬ CyclicCut.equation f α q (walk t a) →
          ∃ (i : Other w F t a) (d : Lifts w F t i.val),
            ¬ CyclicCut.equation f α q (walk t d.val) ∧
            ¬ CyclicCut.equation f α q (walk t (rep w F t (phase w F t a))) ∧
            ¬ CyclicCut.equation f α q (walk t (rep w F t i.val)) ∧
            v d.val = v (rep w F t i.val) ∧
            (∀ g h : allowed w F n, ¬ accepted t (move w F t g a) (move w F t h d.val)) ∧
            ∀ l j : ℕ, j < width w F t ^ l →
              let T := (thue (width w F t)).iter (l+1) (phase w F t a)
              ∃! k : Fin T.length, k.val / width w F t = j ∧ T.get k = i.val) := by
  obtain ⟨α,f,one,cusp,left,ur,ct,_,law,linked,paid,pair⟩ := full_history w F hw hn
  refine ⟨α,f,one,cusp,left,ur,ct,paid,?_⟩
  intro t q a v
  have exactRep (b : Route t) : v b = v (rep w F t (phase w F t b)) :=
    linked q _ _ ((phase_eq w F t _ _).mp (phase_rep w F t _).symm)
  have outcome (b : Route t) : CyclicCut.equation f α q (walk t b) ↔
      CyclicCut.equation f α q (walk t (rep w F t (phase w F t b))) := by
    rw [law,law]
    change v b = 0 ↔ v (rep w F t (phase w F t b)) = 0
    rw [exactRep b]
  refine ⟨count w F t a,single_owner w F t a,outcome,exactRep,
    weighted w F t v (fun x y => linked q _ _),?_⟩
  intro bad
  obtain ⟨d,apart,fail,_⟩ := pair t q a bad
  let i : Other w F t a :=
    ⟨phase w F t d,fun h => apart ((phase_eq w F t a d).mp h.symm)⟩
  refine ⟨i,⟨d,rfl⟩,fail,fun h => bad ((outcome a).mpr h),
    fun h => fail ((outcome d).mpr h),exactRep d,?_,?_⟩
  · intro g h hit
    have eq := congrArg (phase w F t) ((accepted_iff t _ _).mp hit)
    rw [phase_move,phase_move] at eq
    exact apart ((phase_eq w F t _ _).mp eq)
  intro l j hj
  have h := (representatives w F t a l j hj i).1
  rw [phase_rep] at h
  exact h

#print axioms representatives
#print axioms assembly
#print axioms level_census
end Census
end Occupation
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace RemainderAudit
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
  let root := ``FullHistory.Occupation.Census.level_census
  let names := ((visit env root).run {}).2.toList
  for target in [``Foundations.Logic.Survival.complete_survival,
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
end RemainderAudit
