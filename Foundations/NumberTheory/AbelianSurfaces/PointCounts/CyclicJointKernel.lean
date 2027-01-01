import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSingularReading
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

namespace Rigidity
open Ravel.LevelCarrier
variable (r : ℕ) [NeZero r]

theorem visits (a b : Fin r) : b ∈ (thue r).img a := by
  change b ∈ List.ofFn (fun i : Fin r => a + i)
  exact List.mem_ofFn.mpr ⟨b-a,add_sub_cancel _ _⟩

theorem multiplicity (a b : Fin r) : ((thue r).img a).count b = 1 := by
  apply List.count_eq_one_of_mem _ (visits r a b)
  exact List.nodup_ofFn_ofInjective (f := fun i : Fin r => a + i)
    (fun _ _ h => add_left_cancel h)

/-- Each row counts the actual occurrences of the child labels. -/
def geometry : Geometry Unit (Fin r) ℚ where
  A _ := Finset.univ
  X _ := Finset.univ
  m _ _ := 1
  N _ _ i j := ((thue r).img i).count j
  β _ _ := r
  e _ _ _ := 0
  m_pos := fun _ _ _ => one_pos
  β_pos := fun _ _ _ => Nat.cast_pos.mpr (NeZero.pos r)
  e_nonneg := fun _ _ _ _ _ => le_rfl
  partition := by
    intro h a ha i hi
    simp only [multiplicity,Nat.cast_one,mul_one,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,add_zero]

theorem saturated (h : List Unit) (a : Fin r) : (geometry r).defect h a = 0 := by
  induction h with
  | nil => exact (geometry r).defect_root (Finset.mem_univ a)
  | cons b h ih =>
    rw [(geometry r).defect_cons h (a := b) (Finset.mem_univ _),ih,mul_zero]
    exact zero_add _ |>.trans (Finset.sum_eq_zero fun _ _ => mul_zero _)

theorem capacity_space (k : ℕ) :
    LinearMap.ker ((geometry r).capacity k).toLin' = ⊤ := by
  rw [(geometry r).capacity_kernel]
  apply top_unique
  intro x _ a out
  exact (out (Finset.mem_filter.mpr ⟨a.property,fun h _ => saturated r h a.val⟩)).elim

theorem block_read {M : Type} [AddCommMonoid M] (f : Fin r → M) (a : Fin r) :
    (((thue r).img a).map f).sum = ∑ i, f i := by
  change ((List.ofFn (fun i : Fin r => a + i)).map f).sum = _
  rw [List.map_ofFn,List.sum_ofFn]
  exact Equiv.sum_comp (Equiv.addLeft a) f

theorem real_rigidity (x : Fin r → ℝ) (hx : ∀ i, (∑ j, x j) = r * x i) :
    ∀ i j, x i = x j := by
  have conserved (a : Fin r) :
      (((thue r).img a).map (fun _ => (1 : ℝ))).sum = (r : ℝ) * 1 := by
    rw [block_read,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have fixed (i) : (((thue r).img i).map x).sum = (r : ℝ) * x i :=
    (block_read r x i).trans (hx i)
  have rigid := PisotSpec.Reemission.field_mode_proportional (RingHom.id ℝ)
    (thue r).img (r : ℝ) (fun _ => 1) x (fun _ => one_pos) conserved fixed
    (fun i j => Relation.ReflTransGen.single (visits r i j))
  intro i j
  exact (mul_one _).symm.trans ((rigid i j).trans (mul_one _))

def transfer : Module.End ℂ (Fin r → ℂ) :=
  (Matrix.of (fun i j : Fin r => (((thue r).img i).count j : ℂ))).mulVecLin

theorem transfer_at (x : Fin r → ℂ) (i : Fin r) :
    transfer r x i = ∑ j, x j := by
  change ∑ j, (((thue r).img i).count j : ℂ) * x j = _
  simp only [multiplicity,Nat.cast_one,one_mul]

/-- The same reading must have the prescribed multiplier at every depth. -/
def joint : Submodule ℂ (Fin r → ℂ) :=
  ⨅ k : ℕ, LinearMap.ker ((transfer r)^k - ((r : ℂ)^k) •
    (LinearMap.id : Module.End ℂ (Fin r → ℂ)))

theorem joint_eq : joint r = Submodule.span ℂ {(1 : Fin r → ℂ)} := by
  apply le_antisymm
  · intro x hx
    have h := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx 1)
    rw [pow_one,pow_one,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      sub_eq_zero] at h
    have eq (i : Fin r) : (∑ j, x j) = (r : ℂ) * x i :=
      (transfer_at r x i).symm.trans (congrFun h i)
    have re := real_rigidity r (fun j => (x j).re) (fun i => by
      simpa only [Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] using congrArg Complex.re (eq i))
    have im := real_rigidity r (fun j => (x j).im) (fun i => by
      simpa only [Complex.im_sum,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero] using congrArg Complex.im (eq i))
    apply Submodule.mem_span_singleton.mpr
    refine ⟨x 0,?_⟩
    funext i
    rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact Complex.ext (re 0 i) (im 0 i)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟩
    have step : transfer r 1 = (r : ℂ) • (1 : Fin r → ℂ) := by
      funext i
      simp only [transfer_at,Pi.one_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply (Submodule.mem_iInf _).mpr
    intro k
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.id_apply,sub_eq_zero]
    induction k with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ k ih =>
      rw [pow_succ',Module.End.mul_apply,ih,map_smul,step,smul_smul,pow_succ]

theorem dimension : Module.finrank ℂ (joint r) = 1 := by
  rw [joint_eq,finrank_span_singleton (one_ne_zero : (1 : Fin r → ℂ) ≠ 0)]

theorem image_eq : LinearMap.range (transfer r) = joint r := by
  rw [joint_eq]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨∑ j, x j,?_⟩
    funext i
    rw [transfer_at,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟩
  refine ⟨Pi.single (0 : Fin r) (1 : ℂ),?_⟩
  funext i
  rw [transfer_at,Pi.one_apply]
  simp only [Pi.single_apply,Finset.sum_ite_eq',Finset.mem_univ,if_true]

def totals := ⨅ k : ℕ, LinearMap.ker ((transfer r)^(k+1))

theorem totals_eq : totals r = LinearMap.ker (transfer r) := by
  apply le_antisymm
  · have h := iInf_le (fun k : ℕ => LinearMap.ker ((transfer r)^(k+1))) 0
    rw [pow_one] at h
    exact h
  apply le_iInf
  intro k x h
  rw [LinearMap.mem_ker,pow_succ,Module.End.mul_apply,LinearMap.mem_ker.mp h,map_zero]

theorem dimensions : Module.finrank ℂ (totals r) + 1 = r := by
  have e := LinearMap.finrank_range_add_finrank_ker (transfer r)
  rw [image_eq,dimension,Module.finrank_fin_fun] at e
  rw [totals_eq,add_comm]
  exact e

theorem disjoint : Disjoint (joint r) (totals r) := by
  rw [totals_eq,Submodule.disjoint_def]
  intro x j t
  have h := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp j 1)
  rw [pow_one,pow_one,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    sub_eq_zero,LinearMap.mem_ker.mp t] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne r))

theorem mark (x : Fin r → ℂ) (live : x ∈ joint r) (a : Fin r) (hx : x a = 1) :
    x = 1 := by
  rw [joint_eq,Submodule.mem_span_singleton] at live
  obtain ⟨c,rfl⟩ := live
  rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at hx
  rw [hx,one_smul]

end Rigidity

/-- Compare capacity, covariance, and the actual normalized game using
one class alphabet and one history. All lifts keep their multiplicity. -/
theorem joint_history (F : Finset LocalHecke.Prime) (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (c : ℕ → Sites n),
      JointRows w F α c S ∧ (∀ m, (stage w (c m)).val 1 = 1) ∧
      (∀ (r : ℕ → Rows) (y : ℕ → G),
        CompleteSurvival.{0,0} (L := Arena w α c r y) (restrict w α c r y)) ∧
      ∀ ρ : Reader, let f := ρ.field fun m => stage w (c m)
        f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ g, f (ratAdele n γ * g) = f g) ∧
        (∀ p ∉ S, IsUnramified p f) ∧
        ∀ (u : List Rows) (q : Rows),
          let r := width w F u
          let v := fun i => ρ.L (load w F α c u q i)
          (∀ k, LinearMap.ker ((Rigidity.geometry r).capacity k).toLin' = ⊤) ∧
          (∀ k a, (Rigidity.geometry r).defect k a = 0) ∧
          Module.finrank ℂ (Rigidity.joint r) = 1 ∧
          (∀ x ∈ Rigidity.joint r, ∀ i, x i = 1 → x = 1) ∧
          Module.finrank ℂ (Rigidity.totals r) + 1 = r ∧
          (∀ x : Fin r → ℂ, ∀ a : Route u, ∀ g : allowed w F n,
            x (Occupation.Census.phase w F u (Occupation.move w F u g a)) = x (Occupation.Census.phase w F u a)) ∧
          v ∈ Rigidity.totals r ∧
          (v ∈ Rigidity.joint r ↔ ∀ i, CyclicCut.equation f α q
            (walk u (Occupation.Census.rep w F u i))) := by
  obtain ⟨α,c,support,norm,laws,games,_⟩ := normalized_game w F hw hn
  refine ⟨α,c,support,norm,fun r y => (games r y).1,?_⟩
  intro ρ f
  obtain ⟨one,cusp,left,ur,_⟩ := laws ρ
  refine ⟨one,cusp,left,ur,?_⟩
  intro u q r v
  have root : Reached w F S (1 : G) :=
    .target (.path [] ⟨List.nodup_nil,fun _ h => False.elim (List.not_mem_nil h)⟩)
  have sum : ∑ i, v i = 0 := by
    unfold v
    rw [← map_sum]
    exact ρ.erase _ (sum_paid w F α c u q hw support
      (fun σ => (laws σ).2.2.2.2.2.2 _ root))
  have van : v ∈ Rigidity.totals r := by
    rw [Rigidity.totals_eq,LinearMap.mem_ker]
    funext i
    exact (Rigidity.transfer_at r v i).trans sum
  have read (i : Fin r) : CyclicCut.equation f α q
      (walk u (Occupation.Census.rep w F u i)) ↔ v i = 0 := by
    have pos : 0 < Fintype.card (Lifts w F u i) :=
      Fintype.card_pos_iff.mpr ⟨⟨Occupation.Census.rep w F u i,phase_rep w F u i⟩⟩
    have nz := Nat.cast_ne_zero (R := ℂ) |>.mpr pos.ne'
    rw [at_reader w hw α c q _ ρ]
    unfold v load
    rw [map_smul,smul_eq_mul,mul_eq_zero,or_iff_right nz]
    rfl
  refine ⟨Rigidity.capacity_space r,Rigidity.saturated r,Rigidity.dimension r,
    Rigidity.mark r,Rigidity.dimensions r,fun x a g => congrArg x (phase_move w F u g a),van,?_⟩
  constructor
  · intro fixed i
    have eq := Submodule.disjoint_def.mp (Rigidity.disjoint r) v fixed van
    exact (read i).mpr (congrFun eq i)
  intro all
  have eq : v = 0 := funext fun i => (read i).mp (all i)
  rw [eq]
  exact Submodule.zero_mem _

#print axioms Rigidity.capacity_space
#print axioms Rigidity.joint_eq
#print axioms Rigidity.dimensions
#print axioms joint_history
end Singular
end Reverse
end HeckeGame
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace JointKernelAudit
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
  let root := ``FullHistory.HeckeGame.Reverse.Singular.joint_history
  let names := ((visit env root).run {}).2.toList
  for target in [``FullHistory.HeckeGame.normalized_game,
      ``Ravel.LevelCarrier.Geometry.capacity_kernel, ``Ravel.LevelCarrier.Geometry.defect_cons,
      ``PisotSpec.Reemission.field_mode_proportional, ``PisotSpec.Reemission.phase_constant,
      ``FullHistory.HeckeGame.Reverse.Singular.Rigidity.joint_eq,
      ``FullHistory.HeckeGame.Reverse.Singular.Rigidity.disjoint,
      ``FullHistory.HeckeGame.Reverse.Singular.Rigidity.dimensions,
      ``FullHistory.HeckeGame.Reverse.Singular.sum_paid,
      ``FullHistory.Occupation.Census.weighted, ``FullHistory.Occupation.Census.phase_move,
      ``Foundations.Logic.Survival.complete_survival, ``FullHistory.Occupation.linked_read,
      ``exact_filter, ``accepted_iff, ``agreesAt_iff, ``FullHistory.word_history] do
    unless names.contains target do throwError "Missing {target} from {root}"
  let hits := names.filter fun name =>
    ["Galois","Faltings","Asymptotics","cusp_test","sample_params","sample_site",
      "same_unipotent","recurrent_zero","scale_read","constant_shear","close_pairs",
      "endpoint_cover","finite_frames","compactLevel"].any fun key => name.toString.contains key
  unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
  logInfo m!"{root} passed the ATG dependency audit ({names.length} project declarations)."
end JointKernelAudit
