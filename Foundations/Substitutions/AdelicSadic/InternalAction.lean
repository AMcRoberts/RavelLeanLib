/- Ravel Project, various models
The image of each inflation power is exactly one cylinder. Division
is unique on this cylinder even for nonunit matrices. -/
import Foundations.Substitutions.AdelicSadic.MatrixCompletion
namespace PisotSpec.AdelicSadic
open Matrix Filter Topology
noncomputable section
variable {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
local notation "Z" => Fin d → ℤ

theorem read_converges {x : Internal M} {y : ℕ → Internal M}
    (h : ∀ n, read M n (y n) = read M n x) : Tendsto y atTop (𝓝 x) := by
  rw [tendsto_subtype_rng,tendsto_pi_nhds]
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop i] with n hn
  exact (agrees_below M hn (h n)).symm

theorem dense_diagonal : DenseRange (diagonal M) := by
  intro x
  choose z hz using fun n => (level M n).mkQ_surjective (read M n x)
  exact mem_closure_of_tendsto (read_converges M (x := x) (y := fun n => diagonal M (z n)) hz)
    (Eventually.of_forall fun n => ⟨z n,rfl⟩)

def actionAt (n k : ℕ) : Residue M n →ₗ[ℤ] Residue M n :=
  (level M n).mapQ (level M n) (Matrix.toLin' (M^k)) (by
    rintro _ ⟨z,rfl⟩
    refine ⟨(M^k) *ᵥ z,?_⟩
    rw [Matrix.toLin'_apply,Matrix.toLin'_apply,Matrix.toLin'_apply,mulVec_mulVec,
      mulVec_mulVec,← pow_add,← pow_add,add_comm])

theorem action_mk (n k : ℕ) (z : Z) :
    actionAt M n k (residue M n z) = residue M n (M^k *ᵥ z) := rfl

def act (k : ℕ) : Internal M →+ Internal M where
  toFun x := ⟨fun n => actionAt M n k (read M n x),by
    intro i j h
    dsimp only
    rw [← reduce_read M x h]
    obtain ⟨z,hz⟩ := (level M j).mkQ_surjective (read M j x)
    rw [← hz]
    rfl⟩
  map_zero' := Subtype.ext (funext fun i => by simp)
  map_add' x y := Subtype.ext (funext fun i => by simp)

theorem read_act (n k : ℕ) (x : Internal M) :
    read M n (act M k x) = actionAt M n k (read M n x) := rfl

theorem act_diag (k : ℕ) (z : Z) : act M k (diagonal M z) = diagonal M (M^k *ᵥ z) := rfl

theorem continuous_act (k : ℕ) : Continuous (act M k) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have := discrete_residue M i
  exact (continuous_of_discreteTopology (f := actionAt M i k)).comp (continuous_read M i)

theorem act_add (j k : ℕ) (x : Internal M) : act M (j+k) x = act M j (act M k x) := by
  apply internal_ext
  intro n
  rw [read_act,read_act,read_act]
  obtain ⟨z,hz⟩ := (level M n).mkQ_surjective (read M n x)
  change residue M n z = _ at hz
  rw [← hz,action_mk,action_mk,action_mk,mulVec_mulVec,pow_add]

theorem act_cylinder (det : M.det ≠ 0) (k n : ℕ) (x : Internal M) :
    read M (k+n) (act M k x) = 0 ↔ read M n x = 0 := by
  rw [read_act,← reduce_read M x (Nat.le_add_left n k)]
  obtain ⟨z,hz⟩ := (level M (k+n)).mkQ_surjective (read M (k+n) x)
  change residue M (k+n) z = _ at hz
  rw [← hz,action_mk]
  change (level M (k+n)).mkQ _ = 0 ↔ (level M n).mkQ z = 0
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ,← LinearMap.mem_ker,Submodule.ker_mkQ,mem_level,mem_level]
  constructor
  · rintro ⟨v,h⟩
    rw [pow_add,← mulVec_mulVec] at h
    refine ⟨v,sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero
      (M := M^k) (by rw [det_pow]; exact pow_ne_zero _ det) ?_)⟩
    rw [mulVec_sub,h,sub_self]
  · rintro ⟨v,rfl⟩
    exact ⟨v,by rw [pow_add,mulVec_mulVec]⟩

theorem act_injective (det : M.det ≠ 0) (k : ℕ) : Function.Injective (act M k) := by
  intro x y e
  apply internal_ext
  intro n
  rw [← sub_eq_zero,← map_sub,← act_cylinder M det k n,map_sub,e,sub_self,map_zero]

theorem act_range (det : M.det ≠ 0) (k : ℕ) (x : Internal M) :
    (∃ y, act M k y = x) ↔ read M k x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [read_act]
    obtain ⟨z,hz⟩ := (level M k).mkQ_surjective (read M k y)
    change residue M k z = _ at hz
    rw [← hz,action_mk,residue,← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact ⟨z,rfl⟩
  · intro hx
    have approx (n : ℕ) : ∃ z : Z, read M n (act M k (diagonal M z)) = read M n x := by
      obtain ⟨v,hv⟩ := (level M (k+n)).mkQ_surjective (read M (k+n) x)
      have e : read M (k+n) (diagonal M v) = read M (k+n) x := hv
      have h := (agrees_below M (Nat.le_add_right k n) e).trans hx
      rw [read_diag,residue,← LinearMap.mem_ker,Submodule.ker_mkQ,mem_level] at h
      obtain ⟨z,rfl⟩ := h
      exact ⟨z,agrees_below M (Nat.le_add_left n k) e⟩
    choose z hz using approx
    have := compact_internal M det
    have sep (i) := discrete_residue M i
    have closed : IsClosed (Set.range (act M k)) := (isCompact_range (continuous_act M k)).isClosed
    exact closed.mem_of_tendsto (read_converges M (x := x)
      (y := fun n => act M k (diagonal M (z n))) hz)
      (Eventually.of_forall fun n => ⟨_,rfl⟩)
end
end PisotSpec.AdelicSadic
