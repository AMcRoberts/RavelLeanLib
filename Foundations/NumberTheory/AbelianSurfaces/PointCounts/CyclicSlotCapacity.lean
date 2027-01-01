import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicPairMove
import Foundations.Substitutions.Evolution.FiniteSurvivalSlots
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

variable (F : Finset LocalHecke.Prime) (ts : List (HeckeConstraint n S))

def move (g : allowed w F n) : Equiv.Perm (Route ts) :=
  (filtered_rotation ts g.val).choose

def slots (g : allowed w F n) : Matrix (Route ts) (Route ts) ℤ :=
  Matrix.of fun i j => if accepted ts (move w F ts g i) j then 1 else 0

omit [NeZero n] in
theorem filled (g : allowed w F n) :
    ((slots w F ts g).map (Int.castRingHom ℚ)).rank = Fintype.card (Route ts) := by
  apply rank_of_pivots _ (move w F ts g)
  ext i j
  have index : accepted ts (move w F ts g i) (move w F ts g j) ↔ i = j :=
    (filtered_rotation ts g.val).choose_spec.1 i j
  simp only [Matrix.submatrix_apply,slots,Matrix.of_apply,id_eq,index,Matrix.one_apply]

/-- The common cutoff rotates the signed word equation only. -/
theorem fixed_words (hw : w ∈ S) (α : LocalHecke.Prime → Fin n → ℂ)
    (e : ℕ → Sites n) (joint : JointRows w F α e S) (u : List Rows) :
    ∃ k, ∀ m ≥ k, ∀ g : allowed w F n, ∀ a : Route ts,
      defect w α u (walk ts (move w F ts g a)) (e m) =
        defect w α u (walk ts a) (e m) := by
  choose path atPath using path_of_route ts
  choose k stable using fun a => joint (path a) u
  refine ⟨Finset.univ.sup k,?_⟩
  intro m hm g a
  have ready : k a ≤ m := (Finset.le_sup (f := k) (Finset.mem_univ a)).trans hm
  have h := stable a m ready g
  rw [atPath a] at h
  have rot (v : List Rows) :
      (word v (stage w (e m))).val (walk ts a * shiftBy g.val) =
      (word v (stage w (e m))).val (walk ts (move w F ts g a)) := by
    let φ : spherical n S := ⟨word v (stage w (e m)),
      homogeneous_word _ (blend_unramified w hw (e m)) v⟩
    exact (filtered_rotation ts g.val).choose_spec.2 a φ
  have old : (stage w (e m)).val (walk ts a * shiftBy g.val) =
      (stage w (e m)).val (walk ts (move w F ts g a)) := rot []
  exact (congrArg₂ (· - ·) (rot u) (congrArg (profile α u * ·) old)).symm.trans h

theorem fixed_reading (hw : w ∈ S) (α : LocalHecke.Prime → Fin n → ℂ)
    (e : ℕ → Sites n) (joint : JointRows w F α e S)
    (j : ℕ → ℕ) (late : ∀ m, m ≤ j m) (ρ : Reader) (q : Rows)
    (g : allowed w F n) (a : Route ts) :
    let v := fun (x : Route ts) (m : ℕ) => (residual w q (q.expected α) (e (j m))).val (walk ts x)
    ρ.L (v (move w F ts g a)) = ρ.L (v a) := by
  intro v
  obtain ⟨k,all⟩ := fixed_words w F ts hw α e joint [q]
  apply ρ.agrees k
  intro m hm
  have eq := all (j m) (hm.trans (late m)) g a
  simp only [defect,LinearMap.coe_mk,AddHom.coe_mk,profile,List.map_singleton,
    List.prod_singleton] at eq
  exact eq
#print axioms fixed_reading
#print axioms filled

/-- Connectivity across all words, including changes of representative. -/
inductive Link (w : LocalHecke.Prime) (F S : Finset LocalHecke.Prime) : G → G → Prop where
  | refl (x : G) : Link w F S x x
  | orbit (x y : G) (h : y ∈ orbitAt w S x) : Link w F S x y
  | turn (u : List (HeckeConstraint n S)) (g : allowed w F n) (a : Route u) :
      Link w F S (walk u a) (walk u (move w F u g a))
  | symm {x y} : Link w F S x y → Link w F S y x
  | trans {x y z} : Link w F S x y → Link w F S y z → Link w F S x z

theorem linked_read (hw : w ∈ S) (α : LocalHecke.Prime → Fin n → ℂ)
    (e : ℕ → Sites n) (joint : JointRows w F α e S)
    (j : ℕ → ℕ) (late : ∀ m, m ≤ j m) (ρ : Reader) (q : Rows)
    {x y : G} (h : Link w F S x y) :
    ρ.L (fun m => (residual w q (q.expected α) (e (j m))).val x) =
    ρ.L (fun m => (residual w q (q.expected α) (e (j m))).val y) := by
  induction h with
  | refl => rfl
  | orbit x y h =>
    apply congrArg ρ.L
    funext m
    have root : (stage w (e (j m))).val y = (stage w (e (j m))).val x :=
      word_orbit w hw _ [] x y h
    rw [residual_apply,residual_apply,word_orbit w hw _ [q] x y h,root]
  | turn u g a => exact (fixed_reading w F u hw α e joint j late ρ q g a).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij


/-- The invariance test happens at the witness stage itself. It applies
to every connected pair, including paths through different recuts. -/
theorem fixed_classes (hw : w ∈ S) (α : LocalHecke.Prime → Fin n → ℂ)
    (e : ℕ → Sites n) (joint : JointRows w F α e S)
    (j : ℕ → ℕ) (late : ∀ m, m ≤ j m) (q : Rows) :
    let v := fun (a : Route ts) (m : ℕ) =>
      (residual w q (q.expected α) (e (j m))).val (walk ts a)
    ∀ m, InvariantMove.Fixed v m → ∀ a b,
      Link w F S (walk ts a) (walk ts b) → v a m = v b m := by
  intro v m admissible a b link
  exact InvariantMove.equal v admissible a b
    (fun ρ => linked_read w F hw α e joint j late ρ q link)

/-- Every allowed matrix rotation fixes the move in the finite carrier.
This includes independent rotations of the two coordinates. -/
theorem fixed_pair_action (hw : w ∈ S) (α : LocalHecke.Prime → Fin n → ℂ)
    (e : ℕ → Sites n) (joint : JointRows w F α e S)
    (j : ℕ → ℕ) (late : ∀ m, m ≤ j m) (q : Rows) :
    let v := fun (a : Route ts) (m : ℕ) =>
      (residual w q (q.expected α) (e (j m))).val (walk ts a)
    ∀ (a b : Route ts) (g h : allowed w F n),
      PairMove.signature v (move w F ts g a,move w F ts h b) =
        PairMove.signature v (a,b) := by
  intro v a b g h
  exact Prod.ext (funext fun ρ => fixed_reading w F ts hw α e joint j late ρ q g a)
    (funext fun ρ => fixed_reading w F ts hw α e joint j late ρ q h b)

open Foundations.Logic.CapacityRank
open scoped Classical

def covered (w : LocalHecke.Prime) (F S : Finset LocalHecke.Prime) (n : ℕ) [NeZero n] :
    ℕ → Set (GL (Fin n) 𝔸[ℚ])
  | 0 => {x | ∃ y, Target w F S y ∧ Link w F S x y}
  | k+1 =>
    {x | x ∈ covered w F S n k ∨
      ∃ (u : List (HeckeConstraint n S)) (a : Route u), Link w F S x (walk u a) ∧
        Foundations.Logic.CapacityRank.rank {d : Route u | walk u d ∈ covered w F S n k ∨
          Link w F S (walk u d) (walk u a)} = Fintype.card (Route u)}

theorem stable_slots :
    ∃ k, ∀ m ≥ k, ∀ a : Route ts, walk ts a ∈ covered w F S n m ↔
      ∃ l, walk ts a ∈ covered w F S n l := by
  have grow : Monotone (covered w F S n) := monotone_nat_of_le_succ
    (fun k _ h => Or.inl h)
  obtain ⟨k,cut⟩ := uniform_cut
    (fun l (a : Route ts) => walk ts a ∈ covered w F S n l)
    (fun le _ h => grow le h)
  exact ⟨k,fun m hm a => ⟨fun h => ⟨m,h⟩,cut m hm a⟩⟩

theorem block_count {I : Type} [Fintype I] (X Y Z : Set I)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z) :
    Foundations.Logic.CapacityRank.rank X + Foundations.Logic.CapacityRank.rank Y +
      Foundations.Logic.CapacityRank.rank Z ≤ Fintype.card I := by
  rw [Foundations.Logic.CapacityRank.rank,Foundations.Logic.CapacityRank.rank,
    Foundations.Logic.CapacityRank.rank,projector,projector,projector,
    Matrix.trace_diagonal,Matrix.trace_diagonal,Matrix.trace_diagonal,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  have card : Fintype.card I = ∑ _i : I, (1 : ℕ) := by
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
  rw [card]
  apply Finset.sum_le_sum
  intro i _
  by_cases hx : i ∈ X
  · rw [if_pos hx,if_neg (Set.disjoint_left.mp xy hx),if_neg (Set.disjoint_left.mp xz hx)]
  rw [if_neg hx]
  by_cases hy : i ∈ Y
  · rw [if_pos hy,if_neg (Set.disjoint_left.mp yz hy)]
  rw [if_neg hy]
  split
  · exact le_rfl
  exact Nat.zero_le _

def occupied (u : List (HeckeConstraint n S)) : Set (Route u) :=
  {b | ∃ k, walk u b ∈ covered w F S n k}

def block (u : List (HeckeConstraint n S)) (a : Route u) : Set (Route u) :=
  {b | Link w F S (walk u b) (walk u a)}

/-- When the occupied coordinates and one connected class fill the
matrix, that class cannot contain a failed equation. Recut at any depth. -/
theorem full_history (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (f : G → ℂ),
      f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ g, f (ratAdele n γ * g) = f g) ∧
      (∀ p ∉ S, IsUnramified p f) ∧
      (∀ g, Continuous (fun u : FiniteGL n => f (atFinite g u))) ∧
      (∀ (u : List Rows) (q : Rows) (g h : allowed w F n) (a b : Route u),
        let v := fun x => rawWord [q] f (walk u x) - q.expected α * f (walk u x)
        (v (move w F u g a),v (move w F u h b)) = (v a,v b)) ∧
      (∀ q : Rows, ∀ x : G, CyclicCut.equation f α q x ↔
        rawWord [q] f x - q.expected α * f x = 0) ∧
      (∀ q : Rows, ∀ x y : G, Link w F S x y →
        rawWord [q] f x - q.expected α * f x = rawWord [q] f y - q.expected α * f y) ∧
      (∀ k, ∀ x ∈ covered w F S n k, ∀ q : Rows, CyclicCut.equation f α q x) ∧
      ∀ (u : List Rows) (q : Rows) (a : Route u), ¬ CyclicCut.equation f α q (walk u a) →
        ∃ d : Route u, ¬ Link w F S (walk u a) (walk u d) ∧
          ¬ CyclicCut.equation f α q (walk u d) ∧
          (∃ l, ∀ m ≥ l, ∀ b : Route u, walk u b ∈ covered w F S n m ↔
            b ∈ occupied w F u) ∧
          (∀ g : allowed w F n,
            Foundations.Logic.CapacityRank.rank (occupied w F u) +
            Foundations.Logic.CapacityRank.rank (block w F u a) +
            Foundations.Logic.CapacityRank.rank (block w F u d) ≤
            ((slots w F u g).map (Int.castRingHom ℚ)).rank) ∧
          ∀ k, walk u d ∉ covered w F S n k ∧
            ∀ g : allowed w F n, Foundations.Logic.CapacityRank.rank
              {b : Route u | walk u b ∈ covered w F S n k ∨ Link w F S (walk u b) (walk u a)} <
              ((slots w F u g).map (Int.castRingHom ℚ)).rank := by
  obtain ⟨α,e,joint,run⟩ := single_move w F hw hn
  obtain ⟨j,late,ρ,one,cusp,left,ur,ct,all⟩ := run (fun _ => 1)
  let c := e ∘ j
  let f := ρ.field fun m => stage w (c m)
  let V := fun (q : Rows) (x : G) =>
    ρ.L (fun m => (residual w q (q.expected α) (c m)).val x)
  have read (q : Rows) (x : G) : CyclicCut.equation f α q x ↔ V q x = 0 :=
    at_reader w hw α c q x ρ
  have linked (q : Rows) {x y : G} (h : Link w F S x y) : V q x = V q y :=
    linked_read w F hw α e joint j late ρ q h
  have base (q : Rows) (x : G) (hx : Target w F S x) : V q x = 0 := by
    obtain ⟨l,hl,eq⟩ := representative w F hw x hx
    have mem := path_mem l ([] : List Rows) (endAtPath l)
      (by rw [sites]; exact Finset.mem_singleton_self _)
    obtain ⟨a,ha⟩ := Shared.site_walk _ 1 _ mem
    have good : CyclicCut.equation f α q (endAtPath l) := by
      rw [ha]
      exact (all 0 _ q).2.1 a (Or.inl (by rw [ha] at hl; exact hl))
    have same : V q x = V q (endAtPath l) := by
      apply congrArg ρ.L
      funext m
      have old : (stage w (c m)).val x = (stage w (c m)).val (endAtPath l) := eq _ []
      rw [residual_apply,residual_apply,eq _ [q],old]
    exact same.trans ((read q _).mp good)
  have outside (q : Rows) (u : List Rows) (a : Route u) (bad : V q (walk u a) ≠ 0) :
      ∃ d : Route u, V q (walk u d) ≠ 0 ∧ ¬ Link w F S (walk u a) (walk u d) := by
    have ht : Target w F S (1 : G) :=
      Target.path [] ⟨List.nodup_nil,fun _ h => False.elim (List.not_mem_nil h)⟩
    have h := (all 0 u q).2.2 ht
    simp only [one_mul] at h
    obtain ⟨d,_,fail,_,live⟩ := h a (fun eq => bad ((read q _).mp eq))
    obtain ⟨m,_,admissible,_,_,diff⟩ := live 0
    exact ⟨d,fun hv => fail ((read q _).mpr hv),
      fun link => diff (fixed_classes w F u hw α e joint j late q m admissible a d link)⟩
  have strict (u : List Rows) (a d : Route u) (k : ℕ)
      (miss : walk u d ∉ covered w F S n k) (other : ¬ Link w F S (walk u a) (walk u d)) :
      Foundations.Logic.CapacityRank.rank
        {b : Route u | walk u b ∈ covered w F S n k ∨ Link w F S (walk u b) (walk u a)} <
        Fintype.card (Route u) := by
    let X := {b : Route u | walk u b ∈ covered w F S n k ∨ Link w F S (walk u b) (walk u a)}
    have width : Foundations.Logic.CapacityRank.rank (Set.univ : Set (Route u)) =
        Fintype.card (Route u) := by
      rw [Foundations.Logic.CapacityRank.rank,projector,Matrix.trace_diagonal]
      simp only [Set.mem_univ,if_true,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
    by_contra h
    have fill := eq_of_rank (Set.subset_univ X) (width.trans_le (le_of_not_gt h))
    have hit : d ∈ X := fill.symm ▸ Set.mem_univ d
    exact hit.elim miss (fun l => other l.symm)
  have paid (k : ℕ) (x : G) (hx : x ∈ covered w F S n k) (q : Rows) : V q x = 0 := by
    induction k generalizing x with
    | zero =>
      obtain ⟨y,hy,l⟩ := hx
      exact (linked q l).trans (base q y hy)
    | succ k ih =>
      rcases hx with old | ⟨u,a,l,full⟩
      · exact ih _ old
      rw [linked q l]
      by_contra bad
      obtain ⟨d,miss,ne⟩ := outside q u a bad
      exact (strict u a d k (fun h => miss (ih _ h)) ne).ne full
  have actual (q : Rows) (x : G) :
      rawWord [q] f x - q.expected α * f x = V q x := by
    unfold f
    rw [read_word]
    let b := fun m => (word [q] (stage w (c m))).val x
    let t := fun m => (stage w (c m)).val x
    change ρ.L b - q.expected α * ρ.L t = ρ.L (b - q.expected α • t)
    rw [map_sub,map_smul,smul_eq_mul]
  refine ⟨α,f,one,cusp,left,ur,ct,?_,?_,?_,fun k x hx q => (read q x).mpr (paid k x hx q),?_⟩
  · intro u q g h a b v
    have eq := fixed_pair_action w F u hw α e joint j late q a b g h
    unfold v
    simp only [actual]
    exact Prod.ext (congrFun (congrArg Prod.fst eq) ρ) (congrFun (congrArg Prod.snd eq) ρ)
  · intro q x
    rw [actual,read]
  · intro q x y l
    rw [actual,actual,linked q l]
  intro u q a bad
  obtain ⟨d,miss,ne⟩ := outside q u a (fun h => bad ((read q _).mpr h))
  refine ⟨d,ne,fun h => miss ((read q _).mp h),stable_slots w F u,?_,?_⟩
  · intro g
    rw [filled]
    apply block_count
    · apply Set.disjoint_left.mpr
      rintro b ⟨k,h⟩ l
      exact bad ((read q _).mpr ((linked q l).symm.trans (paid k _ h q)))
    · apply Set.disjoint_left.mpr
      rintro b ⟨k,h⟩ l
      exact miss ((linked q l).symm.trans (paid k _ h q))
    · apply Set.disjoint_left.mpr
      intro b l r
      exact ne (Link.trans (Link.symm l) r)
  intro k
  have out : walk u d ∉ covered w F S n k := fun h => miss (paid _ _ h q)
  exact ⟨out,fun g => (strict u a d k out ne).trans_eq (filled w F u g).symm⟩

#print axioms full_history
end Occupation
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace SlotCapacityAudit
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
  let root := ``FullHistory.Occupation.full_history
  let names := ((visit env root).run {}).2.toList
  for target in [``Foundations.Logic.Survival.complete_survival,
      ``FullHistory.Occupation.fixed_classes, ``FullHistory.Occupation.fixed_pair_action,
      ``FullHistory.InvariantMove.available, ``FullHistory.PairMove.same_move,
      ``FullHistory.single_move, ``FullHistory.Occupation.linked_read,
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
end SlotCapacityAudit
