import research.CausalCylinderSharpRows
import Mathlib.Analysis.InnerProductSpace.GramMatrix
namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace ENNReal
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B) (hs : 0 < slope)
local notation "G" => native B Q
local notation "R" => SpaceTime.translations G
local notation "X" => TraceSpace S.spectrum
local notation "E" => CrossTime.sectorSpace B

theorem residual_size (a : Moves) (x : X) :
    ‖rest B Q a x‖^2 = ‖rest B Q 0 x‖^2 :=
  add_left_cancel ((split_size B Q a x).trans (split_size B Q 0 x).symm)

def remove : E →ₗ[ℂ] E :=
  LinearMap.id - ((sector G).subtype.comp (Source.continuousPart G).toLinearMap)

variable {I : Type} (a : I → Moves) (apart : Pairwise (fun i j => Apart (a i) (a j)))

include hs apart in
theorem directions (x : X) (nz : rest B Q 0 x ≠ 0) :
    LinearIndependent ℂ (fun i => includeAt B (a i) x) := by
  apply LinearIndependent.of_comp (remove B Q)
  change LinearIndependent ℂ (fun i => rest B Q (a i) x)
  apply linearIndependent_of_ne_zero_of_inner_eq_zero
  · intro i zero
    have z := residual_size B Q (a i) x
    rw [zero,norm_zero,zero_pow (by decide : 2 ≠ 0)] at z
    exact nz (norm_eq_zero.mp (sq_eq_zero_iff.mp z.symm))
  exact fun i j ne => independent B Q hs (apart ne) x x

def gram (a : I → Moves) (x : X) := Matrix.gram ℂ (fun i => includeAt B (a i) x)
def defects (a : I → Moves) (x : X) := Matrix.gram ℂ (fun i => rest B Q (a i) x)

include hs apart in
theorem defect_matrix [DecidableEq I] (x : X) :
    defects B Q a x = (‖rest B Q 0 x‖^2 : ℝ) • (1 : Matrix I I ℂ) := by
  ext i j
  change ⟪rest B Q (a i) x,rest B Q (a j) x⟫_ℂ = _
  rw [Matrix.smul_apply,Matrix.one_apply]
  by_cases e : i = j
  · subst j
    rw [if_pos rfl,Complex.real_smul,mul_one,← residual_size B Q (a i) x,
      Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (rest B Q (a i) x)
  rw [if_neg e,smul_zero,independent B Q hs (apart e)]

include hs apart in
theorem rank [Fintype I] (x : X) (nz : rest B Q 0 x ≠ 0) :
    (gram B a x).rank = Fintype.card I := by
  classical
  apply Matrix.rank_of_isUnit
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  exact isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
    (directions B Q hs a apart x nz))

include hs apart in
theorem dependency [Fintype I] (x : X) (positive : ∀ᵐ t ∂S.spectrum, x t ≠ 0)
    (small : (gram B a x).rank < Fintype.card I) : sector G = ⊤ := by
  apply propagate B Q x positive
  apply (Source.full_iff G _).mp
  by_contra nz
  exact small.ne (rank B Q hs a apart x nz)

theorem probe_live (i : ℕ) : ∀ᵐ t ∂S.spectrum, states B.E.cut i t ≠ 0 := by
  filter_upwards [traceState_ae B.E.cut (times i).property] with t h
  change traceState B.E.cut (times i).property t ≠ 0
  rw [h,timeFactor]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem apart_family {d : ℕ} (n : ℕ) :
    Pairwise (fun i j : Fin d => Apart (approach (n+i.val)) (approach (n+j.val))) := by
  intro i j ne k
  rw [approach_at,approach_at,rad,rad,one_div,one_div]
  intro eq
  have e := add_right_cancel (inv_injective eq)
  have equal : n+i.val = n+j.val := by exact_mod_cast e
  exact ne (Fin.ext (Nat.add_left_cancel equal))

include Q hs in
theorem obstruction (no : ¬ agrees S 0) {d : ℕ} (i n : ℕ) :
    (gram B (fun j : Fin d => approach (n+j.val)) (states B.E.cut i)).rank = d := by
  have nz : rest B Q 0 (states B.E.cut i) ≠ 0 := by
    intro eq
    exact no ((one_probe B Q hs 0).mpr (propagate B Q _ (probe_live B i)
      ((Source.full_iff G _).mp eq)))
  exact (rank B Q hs _ (apart_family n) _ nz).trans (Fintype.card_fin d)

#print axioms obstruction
#print axioms dependency

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent

