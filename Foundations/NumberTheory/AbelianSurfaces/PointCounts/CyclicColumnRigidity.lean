import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicColumnTransport
import Foundations.Substitutions.Dynamics.ATGCriticalCarrier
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
namespace FullHistory
open Preselect

attribute [local instance] routeFinite
namespace HeckeGame
namespace Reverse

open Occupation Occupation.Census PointCounts.SingularIndex
namespace Singular

namespace ColumnMode
variable (r : ℕ) [NeZero r]

/-- The first coordinate is the original sheet retained by the column
matrix. The second is the literal current letter. -/
abbrev State := Fin r × Fin r
def children (s : State r) := ((thue r).img s.2).map fun b => (s.1,b)

theorem edge (s t : State r) : t ∈ children r s ↔ s.1 = t.1 := by
  rw [children,List.mem_map]
  constructor
  · rintro ⟨b,_,eq⟩
    have h := congrArg Prod.fst eq; exact h
  intro h
  exact ⟨t.2,Rigidity.visits _ _ _,Prod.ext h rfl⟩

theorem reachable (s t : State r) :
    _root_.Relation.ReflTransGen (fun a b => b ∈ children r a) s t ↔ s.1 = t.1 := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ e ih => exact ih.trans ((edge r _ _).mp e)
  exact fun h => _root_.Relation.ReflTransGen.single ((edge r s t).mpr h)

theorem child_sum {M : Type} [AddCommMonoid M] (v : State r → M) (s : State r) :
    ((children r s).map v).sum = ∑ b, v (s.1,b) := by
  rw [children,List.map_map]
  exact Rigidity.block_read r (fun b => v (s.1,b)) s.2

/-- One original tile per sheet is a reachable boundary. -/
theorem rigid_real (v : State r → ℝ) (hv : ∀ s, (∑ b, v (s.1,b)) = (r:ℝ) * v s) :
    v = fun s => v (s.1,s.1) := by
  let boundary : Set (State r) := {s | s.1 = s.2}
  apply PisotSpec.Reemission.field_mode_unique_of_boundary (RingHom.id ℝ)
    (children r) (r : ℝ) (fun _ => 1) v (fun s => v (s.1,s.1)) (fun _ => one_pos)
    _ _ _ boundary
  · intro s
    exact ⟨(s.1,s.1),rfl,(reachable r _ _).mpr rfl⟩
  · rintro ⟨a,b⟩ h
    change a = b at h
    exact congrArg v (Prod.ext rfl h.symm)
  · intro s
    rw [child_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  · exact fun s => (child_sum r _ s).trans (hv s)
  · intro s
    simp only [child_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

def modes : Submodule ℂ (State r → ℂ) where
  carrier := {v | ∀ s : State r, ∑ b, v (s.1,b) = (r:ℂ) * v s}
  zero_mem' := fun s => by simp only [Pi.zero_apply,Finset.sum_const_zero,mul_zero]
  add_mem' := by
    intro v u hv hu s
    simp only [Pi.add_apply,Finset.sum_add_distrib,hv s,hu s,mul_add]
  smul_mem' := by
    intro c v hv s
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hv s]
    exact mul_left_comm _ _ _

theorem rigid (v : State r → ℂ) (hv : v ∈ modes r) (s : State r) :
    v s = v (s.1,s.1) := by
  have re := rigid_real r (fun t => (v t).re) (fun t => by
    simpa only [Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      zero_mul,sub_zero] using congrArg Complex.re (hv t))
  have im := rigid_real r (fun t => (v t).im) (fun t => by
    simpa only [Complex.im_sum,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
      zero_mul,add_zero] using congrArg Complex.im (hv t))
  exact Complex.ext (congrFun re s) (congrFun im s)

def extend (v : Fin r → ℂ) : modes r :=
  ⟨fun s => v s.1,fun s => by
    dsimp only
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]⟩

def boundary : modes r ≃ₗ[ℂ] (Fin r → ℂ) where
  toFun v i := v.val (i,i)
  invFun := extend r
  left_inv v := Subtype.ext (funext fun s => (rigid r v.val v.property s).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dimension : Module.finrank ℂ (modes r) = r :=
  (boundary r).finrank_eq.trans (Module.finrank_fin_fun ℂ)

variable {m : ℕ} {t : ℝ} (p : Column.proper r m t)

/-- Pick the actual child with the specified label on the specified sheet. -/
def index (s : State r) :
    Fin ((thue r).iter 1 (Column.place r p s.1).val.1).length :=
  ⟨(s.2 - (Column.place r p s.1).val.1).val, by
    rw [(literal 1 _).1,pow_one]
    exact Fin.isLt _⟩

theorem label_at (s : State r) :
    (Column.next r p s.1 1 (index r p s)).val.1 = s.2 := by
  let a := (Column.place r p s.1).val.1
  change ((thue r).iter 1 a).get (index r p s) = s.2
  rw [(literal 1 a).2]
  change a + (PointCounts.SingularIndex.digits 0 ((s.2-a).val / r) + (⟨(s.2-a).val % r,Nat.mod_lt _ (NeZero.pos r)⟩ : Fin r)) = s.2
  rw [PointCounts.SingularIndex.digits,zero_add]
  have dig : (⟨(s.2-a).val % r,Nat.mod_lt _ (NeZero.pos r)⟩ : Fin r) = s.2-a :=
    Fin.ext (Nat.mod_eq_of_lt (s.2-a).isLt)
  rw [dig,add_sub_cancel]

def observed (v : Fin r → ℂ) (s : State r) :=
  Column.push r v (Column.next r p s.1 1 (index r p s))

theorem observed_at (v : Fin r → ℂ) (s : State r) :
    observed r p v s = v s.1 := Column.next_value r p v s.1 1 _

theorem observed_mode (v : Fin r → ℂ) :
    observed r p v ∈ modes r := by
  intro s
  simp only [observed_at,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- First apply rigidity to the real and imaginary parts of each reading.
Then fix the boundary values from the original column, separately per source. -/
theorem apply_both (a b : Fin r → ℂ) (scalar : ℂ) :
    observed r p a ∈ modes r ∧ observed r p b ∈ modes r ∧
    ∀ s : State r,
      observed r p b s - scalar * observed r p a s =
        Column.push r b (Column.place r p s.1) - scalar * Column.push r a (Column.place r p s.1) := by
  have ha := observed_mode r p a
  have hb := observed_mode r p b
  refine ⟨ha,hb,?_⟩
  intro s
  rw [rigid r _ hb s,rigid r _ ha s,observed_at,observed_at,Column.recover,Column.recover]

theorem at_source (a b : Fin r → ℂ) (scalar : ℂ) (i j : Fin r)
    (hit : b i - scalar * a i = 0) :
    observed r p b (i,j) = scalar * observed r p a (i,j) := by
  obtain ⟨_,_,rigid⟩ := apply_both r p a b scalar
  apply sub_eq_zero.mp
  have back := rigid (i,j)
  rw [Column.recover,Column.recover] at back
  exact back.trans hit

def signed : Submodule ℂ (modes r) :=
  (Rigidity.totals r).map (boundary r).symm.toLinearMap

theorem signed_dim : Module.finrank ℂ (signed r) + 1 = r := by
  have inj : Function.Injective (boundary r).symm.toLinearMap := (boundary r).symm.injective
  rw [signed,← (Submodule.equivMapOfInjective _ inj (Rigidity.totals r)).finrank_eq]
  exact Rigidity.dimensions r

theorem signed_mem (a b : Fin r → ℂ) (scalar : ℂ)
    (eq : ∑ i, b i = scalar * ∑ i, a i) :
    (⟨observed r p b,observed_mode r p b⟩ : modes r) -
      scalar • (⟨observed r p a,observed_mode r p a⟩ : modes r) ∈ signed r := by
  refine ⟨b - scalar • a,?_,?_⟩
  · change b - scalar • a ∈ Rigidity.totals r
    rw [Rigidity.totals_eq,LinearMap.mem_ker]
    funext i
    rw [Rigidity.transfer_at]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,
      ← Finset.mul_sum,eq,sub_self,Pi.zero_apply]
  · apply Subtype.ext
    funext s
    change (b - scalar • a) s.1 =
      observed r p b s - scalar * observed r p a s
    rw [observed_at,observed_at]
    rfl

end ColumnMode

theorem rigidity_on_history (F : Finset LocalHecke.Prime) (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (c : ℕ → Sites n),
      JointRows w F α c S ∧ (∀ m, (stage w (c m)).val 1 = 1) ∧
      (∀ (r : ℕ → Rows) (y : ℕ → G), CompleteSurvival.{0,0}
        (L := Arena w α c r y) (restrict w α c r y)) ∧
      ∀ ρ : Reader, let f := ρ.field fun m => stage w (c m)
        f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ g, f (ratAdele n γ * g) = f g) ∧
        (∀ p ∉ S, IsUnramified p f) ∧
        (∀ z, Continuous (fun t : FiniteGL n => f (atFinite z t))) ∧
        ∀ (u : List Rows) (q : Rows) (x : Set.Ico (0:ℝ) 1),
          let r := width w F u
          let A := Indexed.coordinates w F u [] f 1
          let B := Indexed.coordinates w F u [q] f 1
          CompleteSurvival.{0,0} (L := Column.Along r x) (Column.down r x) ∧
          Module.finrank ℂ (ColumnMode.modes r) = r ∧
          Module.finrank ℂ (ColumnMode.signed r) + 1 = r ∧
          (∀ s t : ColumnMode.State r,
            _root_.Relation.ReflTransGen (fun a b => b ∈ ColumnMode.children r a) s t ↔
            s.1 = t.1) ∧
          ∀ m : ℕ, let p := Column.lies r x m
            let a := ColumnMode.observed r p A
            let b := ColumnMode.observed r p B
            ∃ (ha : a ∈ ColumnMode.modes r) (hb : b ∈ ColumnMode.modes r),
              (⟨b,hb⟩ : ColumnMode.modes r) - q.expected α •
                (⟨a,ha⟩ : ColumnMode.modes r) ∈ ColumnMode.signed r ∧
              ∀ s : ColumnMode.State r,
                (Column.next r p s.1 1 (ColumnMode.index r p s)).val.1 = s.2 ∧
                b s - q.expected α * a s = ρ.L (load w F α c u q s.1) := by
  obtain ⟨α,c,joint,norm,games,read⟩ := column_history w F hw hn
  refine ⟨α,c,joint,norm,games,?_⟩
  intro ρ f
  obtain ⟨one,cusp,left,ur,ct,maps⟩ := read ρ
  refine ⟨one,cusp,left,ur,ct,?_⟩
  intro u q x r A B
  obtain ⟨cs,law⟩ := maps u q x
  refine ⟨cs,ColumnMode.dimension r,ColumnMode.signed_dim r,ColumnMode.reachable r,?_⟩
  intro m p a b
  obtain ⟨_,_,_,total,each⟩ := law m
  have root : Reached w F S (1:G) :=
    .target (.path [] ⟨List.nodup_nil,fun _ h => False.elim (List.not_mem_nil h)⟩)
  have eq : ∑ i, B i = q.expected α * ∑ i, A i := by
    have h := total 1 root
    rw [Fibres.total,Fibres.total] at h
    unfold B A
    rw [Indexed.total_at,Indexed.total_at]
    exact h
  obtain ⟨ha,hb,rigid⟩ := ColumnMode.apply_both r p A B (q.expected α)
  refine ⟨ha,hb,ColumnMode.signed_mem r p A B _ eq,?_⟩
  intro s
  exact ⟨ColumnMode.label_at r p s,(rigid s).trans (each s.1).2.2⟩

#print axioms ColumnMode.rigid_real
#print axioms ColumnMode.signed_dim
#print axioms rigidity_on_history
end Singular
end Reverse
end HeckeGame
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace ColumnRigidityAudit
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
  let root := ``FullHistory.HeckeGame.Reverse.Singular.rigidity_on_history
  let names := ((visit env root).run {}).2.toList
  for target in [``PisotSpec.Reemission.field_mode_unique_of_boundary,
      ``FullHistory.HeckeGame.Reverse.Singular.column_history,
      ``FullHistory.HeckeGame.Reverse.Singular.ColumnMode.apply_both,
      ``FullHistory.HeckeGame.Reverse.Singular.ColumnMode.reachable,
      ``FullHistory.HeckeGame.Reverse.Singular.ColumnMode.signed_dim,
      ``FullHistory.HeckeGame.Reverse.Singular.ColumnMode.label_at,
      ``FullHistory.HeckeGame.normalized_game,
      ``PisotSpec.CriticalCarrier.column_rank, ``PisotSpec.CriticalCarrier.column_comp,
      ``PisotSpec.ExactATG.cut_rank_int,
      ``FullHistory.HeckeGame.Reverse.Singular.Column.histories,
      ``FullHistory.HeckeGame.Reverse.Singular.Column.covariance,
      ``FullHistory.HeckeGame.Reverse.Singular.Column.recover,
      ``FullHistory.HeckeGame.Reverse.Singular.Fibres.sheet_sum,
      ``FullHistory.HeckeGame.Reverse.Singular.Fibres.transported,
      ``FullHistory.HeckeGame.Reverse.Singular.Indexed.raw_discrepancy,
      ``Foundations.Logic.Survival.complete_survival, ``FullHistory.Occupation.linked_read,
      ``exact_filter, ``accepted_iff, ``agreesAt_iff, ``FullHistory.word_history] do
    unless names.contains target do throwError "Missing {target} from {root}"
  for banned in [``FullHistory.HeckeGame.Reverse.Singular.Indexed.positive_depth,
      ``FullHistory.HeckeGame.Reverse.Singular.Indexed.transport] do
    if names.contains banned then throwError "Used aggregate transfer {banned}"
  let hits := names.filter fun name =>
    ["Galois","Faltings","Asymptotics","cusp_test","sample_params","sample_site",
      "same_unipotent","recurrent_zero","scale_read","constant_shear","close_pairs",
      "endpoint_cover","finite_frames","compactLevel"].any fun key => name.toString.contains key
  unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
  logInfo m!"{root} passed the ATG dependency audit ({names.length} project declarations)."
end ColumnRigidityAudit
