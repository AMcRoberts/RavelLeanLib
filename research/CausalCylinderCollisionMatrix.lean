import research.CausalCylinderTranslationRank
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

def site (n : ℕ) {d : ℕ} (i : Fin d) := approach (n+i.val)

def collision (d : ℕ) (x : X) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if i = j then ((‖x‖^2:ℝ):ℂ) else ((‖kept B Q 0 x‖^2:ℝ):ℂ)

def finiteGrid (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (d n i : ℕ) (z : ℕ × ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b =>
    obs g slope (m z.2) (o z.1) (sitesAt g slope (site n a) (site n b) i i (m z.2) (o z.1))

private theorem matrix_lim {d : ℕ} {I : Type} {l : Filter I}
    {f : I → Matrix (Fin d) (Fin d) ℂ} {A : Matrix (Fin d) (Fin d) ℂ}
    (h : ∀ i j, Tendsto (fun n => f n i j) l (𝓝 (A i j))) :
    Tendsto f l (𝓝 A) := by
  change Tendsto (fun n i j => f n i j) l (𝓝 (fun i j => A i j))
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)

include hs in
theorem on_grid (d n i : ℕ) :
    Tendsto (finiteGrid (g := g) (slope := slope) (m := m) (o := o) d n i)
      CloverSplit.nested (𝓝 (gram B (site n (d := d)) (states B.E.cut i))) := by
  exact matrix_lim fun a b => scheduled_limit hs B (site n a) (site n b) i i

theorem approaching {d : ℕ} (i : Fin d) (x : X) :
    Tendsto (fun n => kept B Q (site n i) x) atTop (𝓝 (kept B Q 0 x)) := by
  have lim := (((R).stronglyContinuous (kept B Q 0 x)).tendsto 0).comp
    (approach_zero.comp (tendsto_add_atTop_nat i.val))
  rw [(R).identity,ContinuousLinearMap.id_apply] at lim
  exact lim.congr fun n => shift B Q _ x

private theorem diagonal_eq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (x : V) :
    ⟪x,x⟫_ℂ = ((‖x‖^2:ℝ):ℂ) :=
  (inner_self_eq_norm_sq_to_K x).trans (Complex.ofReal_pow _ _).symm

private theorem limit_inner {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (P : GridAction V) {x y : ℕ → sector P} {u v : sector P}
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 v)) :
    Tendsto (fun i => ⟪x i,y i⟫_ℂ) atTop (𝓝 ⟪u,v⟫_ℂ) := hx.inner hy

include hs in
theorem collision_limit (d : ℕ) (x : X) :
    Tendsto (fun n => gram B (site n (d := d)) x) atTop (𝓝 (collision B Q d x)) := by
  apply matrix_lim
  intro i j
  change Tendsto (fun n => ⟪includeAt B (site n i) x,includeAt B (site n j) x⟫_ℂ) _ _
  rw [collision,Matrix.of_apply]
  by_cases e : i = j
  · subst j
    rw [if_pos rfl]
    exact tendsto_const_nhds.congr fun n =>
      ((includeAt B (site n i)).inner_map_map x x |>.trans (diagonal_eq x)).symm
  rw [if_neg e,← diagonal_eq (kept B Q 0 x)]
  exact (limit_inner G (approaching B Q i x) (approaching B Q j x)).congr
    fun n => (separated_inner B Q hs (apart_family n e) x x).symm

theorem matrix_formula (d : ℕ) (x : X) :
    collision B Q d x = ((‖rest B Q 0 x‖^2 : ℝ) : ℂ) • 1 +
      Matrix.vecMulVec (fun _ => (1:ℂ)) (fun _ => ((‖kept B Q 0 x‖^2 : ℝ) : ℂ)) := by
  ext i j
  simp only [collision,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.vecMulVec_apply,one_mul,smul_eq_mul]
  split
  · rw [mul_one,add_comm,← Complex.ofReal_add,split_size]
  rw [mul_zero,zero_add]

open Matrix in
theorem determinant {d : ℕ} (x : X) (nz : rest B Q 0 x ≠ 0) :
    (collision B Q d x).det = ((‖rest B Q 0 x‖^2:ℝ):ℂ)^d *
      (1 + (d:ℂ) * (((‖kept B Q 0 x‖^2:ℝ):ℂ) / ((‖rest B Q 0 x‖^2:ℝ):ℂ))) := by
  let h : ℂ := ((‖rest B Q 0 x‖^2:ℝ):ℂ)
  let k : ℂ := ((‖kept B Q 0 x‖^2:ℝ):ℂ)
  have hp : h ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr nz)).ne'
  let u : Fin d → ℂ := fun _ => 1
  let v : Fin d → ℂ := fun _ => k / h
  have eq : collision B Q d x = h • (1 + replicateCol Unit u * replicateRow Unit v) := by
    rw [matrix_formula,smul_add]
    apply congrArg (fun z : Matrix (Fin d) (Fin d) ℂ => h • 1 + z)
    ext i j
    simp only [vecMulVec_apply,one_mul,Matrix.smul_apply,Matrix.mul_apply,Fintype.sum_unique,
      replicateCol_apply,replicateRow_apply,u,v,smul_eq_mul]
    exact (mul_div_cancel₀ k hp).symm
  rw [eq,det_smul,det_one_add_replicateCol_mul_replicateRow,Fintype.card_fin]
  simp [dotProduct,u,v,h,k]

#print axioms collision_limit
#print axioms determinant

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent

