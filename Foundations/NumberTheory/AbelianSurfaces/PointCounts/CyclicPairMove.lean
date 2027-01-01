import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicWordSurvival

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

namespace PairMove
section
variable {I : Type} [Fintype I] (allowed : I → I → Prop) (v : I → ℕ → ℂ)

/-- The move is an ordered pair of invariant readings. The originating
route indices are witnesses, never separate moves inside one class. -/
def signature (p : I × I) : (Reader → ℂ) × (Reader → ℂ) :=
  (fun ρ => ρ.L (v p.1),fun ρ => ρ.L (v p.2))

def choices (k : ℕ) : Set (I × I) := {p | allowed p.1 p.2 ∧ ∃ m ≥ k,
  InvariantMove.Fixed v m ∧ v p.1 m ≠ 0 ∧ v p.2 m ≠ 0 ∧ v p.1 m ≠ v p.2 m}

abbrev level (k : ℕ) := ↥(signature v '' choices allowed v k)

instance (k : ℕ) : Finite (level allowed v k) :=
  Set.finite_coe_iff.mpr ((Set.toFinite (choices allowed v k)).image _)

def forget (k : ℕ) (p : level allowed v (k+1)) : level allowed v k := by
  refine ⟨p.val,?_⟩
  obtain ⟨s,⟨legal,m,hm,h⟩,eq⟩ := p.property
  exact ⟨s,⟨legal,m,(Nat.le_succ k).trans hm,h⟩,eq⟩

omit [Fintype I] in
theorem same_move {a b : I × I} (same : signature v a = signature v b)
    {m : ℕ} (inv : InvariantMove.Fixed v m) :
    v a.1 m = v b.1 m ∧ v a.2 m = v b.2 m :=
  ⟨InvariantMove.equal v inv _ _ (fun ρ => congrFun (congrArg Prod.fst same) ρ),
   InvariantMove.equal v inv _ _ (fun ρ => congrFun (congrArg Prod.snd same) ρ)⟩

theorem fixed_move (live : ∀ k, Nonempty (level allowed v k)) :
    ∃ a b, allowed a b ∧ ∀ k, ∃ m ≥ k,
      InvariantMove.Fixed v m ∧ v a m ≠ 0 ∧ v b m ≠ 0 ∧ v a m ≠ v b m := by
  have cs := (complete_survival.{0,0} (L := level allowed v) (forget allowed v)).1
  obtain ⟨t⟩ := cs.existence.mpr live
  have fixed (k : ℕ) : (t.val k).val = (t.val 0).val := by
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg Subtype.val (t.property k)).trans ih
  obtain ⟨a,ha,ea⟩ := (t.val 0).property
  refine ⟨a.1,a.2,ha.1,?_⟩
  intro k
  obtain ⟨b,⟨_,m,hm,inv,l,r,diff⟩,eb⟩ := (t.val k).property
  have same := ea.trans ((fixed k).symm.trans eb.symm)
  obtain ⟨x,y⟩ := same_move v same inv
  refine ⟨m,hm,inv,?_⟩
  rw [x,y]
  exact ⟨l,r,diff⟩


end

open Cardinal
/-- Separate the countably many scheduled marks with one linear functional.
The polynomial coordinates are an exact embedding of their span. -/
theorem joint_dual {J V : Type} [Countable J] [AddCommGroup V] [Module ℂ V]
    (x : J → V) (hx : ∀ i, x i ≠ 0) :
    ∃ L : Module.Dual ℂ V, ∀ i, L (x i) ≠ 0 := by
  let U := Submodule.span ℂ (Set.range x)
  let y (i : J) : U := ⟨x i,Submodule.subset_span ⟨i,rfl⟩⟩
  have size : Module.rank ℂ U ≤ #ℕ := by
    rw [mk_nat]
    exact (rank_span_le (R:=ℂ) (Set.range x)).trans
      (le_aleph0_iff_set_countable.mpr (Set.countable_range x))
  obtain ⟨p,inj⟩ := Module.Free.exists_linearMap_injective_of_linearIndependent_of_rank_le
    (Polynomial.basisMonomials ℂ).linearIndependent size
  have nz (i : J) : p (y i) ≠ 0 := by
    intro h
    exact hx i (congrArg Subtype.val (inj (h.trans (map_zero p).symm)))
  let bad := ⋃ i, (↑(p (y i)).roots.toFinset : Set ℂ)
  have small : bad.Countable := Set.countable_iUnion fun i =>
    (p (y i)).roots.toFinset.finite_toSet.countable
  have good : ∃ z : ℂ, z ∉ bad := by
    by_contra no
    apply not_countable_complex
    exact small.mono fun z _ => Classical.byContradiction fun h => no ⟨z,h⟩
  obtain ⟨z,hz⟩ := good
  let l := (Polynomial.aeval z).toLinearMap.comp p
  obtain ⟨L,eq⟩ := LinearMap.exists_extend l
  refine ⟨L,fun i h => hz (Set.mem_iUnion.mpr ⟨i,?_⟩)⟩
  rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots_iff_aeval_eq_zero (nz i)]
  exact (LinearMap.congr_fun eq (y i)).symm.trans h

variable {I : Type} [Countable I] (v : I → ℕ → ℂ)

/-- One normalized reading detects every persistent contrast in the scheduled population. -/
theorem separate :
    ∃ ρ : Reader, ∀ i, ρ.L (v i) = 0 ↔ v i ∈ transient := by
  let J := {i : I // v i ∉ transient}
  let x : Option J → (ℕ → ℂ) := fun t => t.elim 1 fun i => v i.val
  have nz (t : Option J) : transient.mkQ (x t) ≠ 0 := by
    rw [Ne,← LinearMap.mem_ker,Submodule.ker_mkQ]
    cases t with
    | none =>
      rintro ⟨k,h⟩
      exact one_ne_zero (h k le_rfl)
    | some i => exact i.property
  obtain ⟨l,sep⟩ := joint_dual
    (fun t => transient.mkQ (x t)) nz
  let u := l.comp transient.mkQ
  have unit : u 1 ≠ 0 := sep none
  let ρ : Reader := {
    L := (u 1)⁻¹ • u
    norm := by rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ unit]
    erase := by
      intro z hz
      have h : transient.mkQ z = 0 := by
        rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
        exact hz
      rw [LinearMap.smul_apply,show u z = 0 from (congrArg l h).trans (map_zero l),smul_zero] }
  refine ⟨ρ,fun i => ⟨?_,ρ.erase _⟩⟩
  intro h
  by_contra out
  have live : u (v i) ≠ 0 := sep (some ⟨i,out⟩)
  exact mul_ne_zero (inv_ne_zero unit) live h

theorem one_reading :
    ∃ ρ : Reader, (∀ i, ρ.L (v i) = 0 ↔ v i ∈ transient) ∧
      ∀ i j, ρ.L (v i) = ρ.L (v j) ↔ v i - v j ∈ transient := by
  let u : I ⊕ (I × I) → ℕ → ℂ := Sum.elim v (fun p => v p.1 - v p.2)
  obtain ⟨ρ,h⟩ := separate u
  refine ⟨ρ,fun i => h (.inl i),?_⟩
  intro i j
  rw [← sub_eq_zero,← map_sub]
  exact h (.inr (i,j))

end PairMove
attribute [local instance] routeFinite

theorem at_reader (hw : w ∈ S) (α : LocalHecke.Prime → Fin n → ℂ)
    (c : ℕ → Sites n) (q : Rows) (g : G) (ρ : Reader) :
    CyclicCut.equation (ρ.field fun m => stage w (c m)) α q g ↔
      ρ.L (fun m => (residual w q (q.expected α) (c m)).val g) = 0 := by
  let x := fun m => (word [q] (stage w (c m))).val g
  let z := fun m => (stage w (c m)).val g
  have eq : (fun m => (residual w q (q.expected α) (c m)).val g) =
      x - q.expected α • z := rfl
  have law := equation_of_read w hw c ρ q g α
  dsimp only at law
  rw [eq,map_sub,map_smul,smul_eq_mul,sub_eq_zero,law,read_word]
  rfl

theorem common_reader (α : LocalHecke.Prime → Fin n → ℂ) (c : ℕ → Sites n) (ys : ℕ → G)
    (S : Finset LocalHecke.Prime) :
    ∃ ρ : Reader, ∀ (i : ℕ) (ts : List (HeckeConstraint n S)) (q : HeckeConstraint n S),
      let v := fun a m => (residual w q (q.expected α) (c m)).val (ys i * walk ts a)
      (∀ a, ρ.L (v a) = 0 ↔ v a ∈ transient) ∧
      ∀ a d, ρ.L (v a) = ρ.L (v d) ↔ v a - v d ∈ transient := by
  by_cases inhabited : Nonempty (HeckeConstraint n S)
  case neg =>
    obtain ⟨ρ⟩ := reader_exists
    exact ⟨ρ,fun _ _ q => (inhabited ⟨q⟩).elim⟩
  obtain ⟨base⟩ := inhabited
  obtain ⟨r,y,address⟩ := schedule base ys
  let D := checks w α c r y
  obtain ⟨ρ,det,sep⟩ := PairMove.one_reading D
  refine ⟨ρ,?_⟩
  intro i ts q v
  choose idx labels pos using fun a => address i ts a q
  have same (a : Route ts) : v a = D (idx a) := by
    obtain ⟨op,ev⟩ := same_label (r (idx a)) q (labels a)
    funext m
    unfold D checks residual
    rw [pos a,op,ev]
    rfl
  exact ⟨fun a => by rw [same a]; exact det _,fun a d => by rw [same a,same d]; exact sep _ _⟩

theorem single_move (F : Finset LocalHecke.Prime) (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (e : ℕ → Sites n),
      JointRows w F α e S ∧
      ∀ ys : ℕ → G, ∃ j : ℕ → ℕ, let c := e ∘ j
        (∀ k, k ≤ j k) ∧
        ∃ ρ : Reader, let f := ρ.field fun m => stage w (c m)
          f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ g, f (ratAdele n γ * g) = f g) ∧
          (∀ p ∉ S, IsUnramified p f) ∧
          (∀ g, Continuous (fun u : FiniteGL n => f (atFinite g u))) ∧
          ∀ (i : ℕ) (ts : List Rows) (q : Rows),
            let z := fun a => ys i * walk ts a
            let v := fun a m => (residual w q (q.expected α) (c m)).val (z a)
            (∀ a, CyclicCut.equation f α q (z a) ↔
              ∀ σ : Reader, CyclicCut.equation (σ.field fun m => stage w (c m)) α q (z a)) ∧
            (∀ a, Target w F S (z a) ∨ q.j = n → CyclicCut.equation f α q (z a)) ∧
            (Target w F S (ys i) → ∀ a, ¬ CyclicCut.equation f α q (z a) →
              ∃ d, z d ∉ orbitAt w S (z a) ∧ ¬ CyclicCut.equation f α q (z d) ∧
                ρ.L (v a) ≠ ρ.L (v d) ∧
                ∀ k, ∃ m ≥ k, InvariantMove.Fixed v m ∧ v a m ≠ 0 ∧ v d m ≠ 0 ∧ v a m ≠ v d m) := by
  obtain ⟨α,e,support,_,run⟩ := paired_history w F hw hn
  refine ⟨α,e,support,?_⟩
  intro ys
  obtain ⟨j,late,valid,all⟩ := run ys
  refine ⟨j,?_⟩
  intro c
  refine ⟨late,?_⟩
  obtain ⟨ρ,reader⟩ := common_reader w α c ys S
  refine ⟨ρ,?_⟩
  intro f
  obtain ⟨norm,cusp,left,ur⟩ := valid ρ
  refine ⟨norm,cusp,left,ur,finite_cont w c ρ,?_⟩
  intro i ts q z v
  obtain ⟨detect,contrast⟩ := reader i ts q
  obtain ⟨⟨cut,st⟩,target,top,pair⟩ := all i ts q
  let pass := fun a => ∀ σ : Reader, CyclicCut.equation
    (σ.field fun m => stage w (c m)) α q (z a)
  have exactAt (a) : CyclicCut.equation f α q (z a) ↔ pass a :=
    (at_reader w hw α c q (z a) ρ).trans
      ((detect a).trans (universal_read w hw α c q (z a)).symm)
  refine ⟨exactAt,?_,?_⟩
  · intro a h
    exact (exactAt a).mpr (h.elim (target a) (fun ht => top ht a))
  intro hg a ha
  have miss : ¬ pass a := fun h => ha ((exactAt a).mpr h)
  obtain ⟨k,hk⟩ := pair hg
  let legal := fun b d => b = a ∧ z d ∉ orbitAt w S (z a) ∧ ¬ pass d
  have live (l : ℕ) : Nonempty (PairMove.level legal v l) := by
    obtain ⟨n,ok⟩ := InvariantMove.available v
    let m := max (max l n) (max k cut)
    have h : k ≤ m ∧ cut ≤ m := max_le_iff.mp (le_max_right (max l n) (max k cut))
    have ml : l ≤ m := (le_max_left l n).trans (le_max_left _ _)
    have inv := ok m ((le_max_right l n).trans (le_max_left _ _))
    obtain ⟨d,away,bad,ne⟩ := hk m h.1 a miss
    exact ⟨⟨PairMove.signature v (a,d),(a,d),⟨⟨rfl,away,bad⟩,m,ml,inv,
      fun eq => miss ((st m h.2 a).mpr eq),fun eq => bad ((st m h.2 d).mpr eq),Ne.symm ne⟩,rfl⟩⟩
  obtain ⟨b,d,⟨rfl,away,bad⟩,persist⟩ := PairMove.fixed_move legal v live
  refine ⟨d,away,fun h => bad ((exactAt d).mp h),?_,persist⟩
  intro eq
  obtain ⟨l,hl⟩ := (contrast b d).mp eq
  obtain ⟨m,hm,_,_,_,diff⟩ := persist l
  exact diff (sub_eq_zero.mp (hl m hm))

#print axioms PairMove.fixed_move
#print axioms PairMove.one_reading
#print axioms single_move
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace PairMoveAudit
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
  let root := ``FullHistory.single_move
  let names := ((visit env root).run {}).2.toList
  for target in [``Foundations.Logic.Survival.complete_survival,
      ``FullHistory.InvariantMove.available, ``FullHistory.PairMove.same_move,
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
end PairMoveAudit
