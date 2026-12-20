/- Ravel Project, various models
A fourth-power torsion subgroup attached to each depth.  The construction
uses the actual Galois orbit and no residual large-image hypothesis. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FrameComparison
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti Matrix TraceComparison Filter Topology
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
  (H : Subgroup Galois)

abbrev Quad := Index → Points A
def orbitKernel (n : ℕ) : AddSubgroup (Quad A) :=
  AddSubgroup.closure (Set.range fun g : H => snapshot A b n g.val)

theorem orbit_base (n : ℕ) : (fun i => (b i).val n) ∈ orbitKernel A b H n := by
  apply AddSubgroup.subset_closure
  refine ⟨1,?_⟩
  funext i
  change action A 1 _ = _
  rw [map_one]; rfl

theorem orbit_killed (n : ℕ) (x : Quad A) (hx : x ∈ orbitKernel A b H n) :
    p^n • x = 0 := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨g,rfl⟩ := hy
    funext i
    change p^n • action A g.val ((b i).val n) = 0
    rw [← map_nsmul,Tate.torsion,map_zero]
  | zero => rw [smul_zero]
  | add _ _ _ _ a c => rw [smul_add,a,c,add_zero]
  | neg _ _ a => rw [smul_neg,a,neg_zero]

def diagonalAction (g : Galois) : Quad A →+ Quad A :=
  AddMonoidHom.pi (fun i => (action A g).comp (Pi.evalAddMonoidHom _ i))

theorem orbit_stable (n : ℕ) (g : H) (x : Quad A) (hx : x ∈ orbitKernel A b H n) :
    diagonalAction A g.val x ∈ orbitKernel A b H n := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a,rfl⟩ := hy
    exact AddSubgroup.subset_closure ⟨g*a,funext (snapshot_mul A b n g.val a.val)⟩
  | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
  | add _ _ _ _ a c => rw [map_add]; exact AddSubgroup.add_mem _ a c
  | neg _ _ a => rw [map_neg]; exact AddSubgroup.neg_mem _ a

def matrixPoints (n : ℕ) (X : Four ℤ_[p]) : Quad A :=
  fun i => (Tate.synth b (X i)).val n

theorem synth_row (X : Four ℤ_[p]) (i j : Index) :
    b.repr (Tate.synth b (X i)) j = X i j := by
  change b.repr (∑ k, X i k • b k) j = _
  cases j <;> rename_i j <;> fin_cases j <;> simp

theorem matrix_orbit (n : ℕ) (g : Galois) :
    matrixPoints A b n (integralDual b (action A) g) = snapshot A b n g⁻¹ := by
  funext i
  have e : Tate.synth b (integralDual b (action A) g i) =
      integralAction A p g⁻¹ (b i) := by
    apply b.repr.injective
    ext j
    rw [synth_row]
    change LinearMap.toMatrix b b (integralAction A p g⁻¹) j i = _
    rw [LinearMap.toMatrix_apply]
  rw [matrixPoints,e]; rfl

abbrev spinSpan := Submodule.span ℚ_[p]
  (Set.range ((matrixAction b (action A)).comp H.subtype))

theorem orbit_matrix (n : ℕ) (x : Quad A) (hx : x ∈ orbitKernel A b H n) :
    ∃ X : Four ℤ_[p], X.map (algebraMap ℤ_[p] ℚ_[p]) ∈ spinSpan A b H ∧
      matrixPoints A b n X = x := by
  let φ : Four ℤ_[p] →+* Four ℚ_[p] := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨g,rfl⟩ := hy
    refine ⟨integralDual b (action A) (g.val)⁻¹,?_,?_⟩
    · rw [scalar_extension]
      exact Submodule.subset_span ⟨g⁻¹,rfl⟩
    · rw [matrix_orbit,inv_inv]
  | zero =>
    refine ⟨0,?_,?_⟩
    · change φ 0 ∈ _
      rw [map_zero]; exact Submodule.zero_mem _
    · funext i
      change (Tate.synth b 0).val n = 0
      rw [map_zero]; rfl
  | add _ _ _ _ a c =>
    obtain ⟨X,hX,rfl⟩ := a
    obtain ⟨Y,hY,rfl⟩ := c
    refine ⟨X+Y,?_,?_⟩
    · change φ (X+Y) ∈ _
      rw [map_add]; exact Submodule.add_mem _ hX hY
    · funext i
      change (Tate.synth b (X i + Y i)).val n = _
      rw [map_add]; rfl
  | neg _ _ a =>
    obtain ⟨X,hX,rfl⟩ := a
    refine ⟨-X,?_,?_⟩
    · change φ (-X) ∈ _
      rw [map_neg]; exact Submodule.neg_mem _ hX
    · funext i
      change (Tate.synth b (-X i)).val n = _
      rw [map_neg]; rfl

theorem compatible_limit (X : Four ℤ_[p])
    (h : ∀ n, matrixPoints A b n X ∈ orbitKernel A b H n) :
    X.map (algebraMap ℤ_[p] ℚ_[p]) ∈ spinSpan A b H := by
  choose Y hy ey using fun n => orbit_matrix A b H n _ (h n)
  have tend : Tendsto Y atTop (𝓝 X) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    apply Metric.tendsto_nhds.mpr
    intro ε pos
    obtain ⟨m,hm⟩ := PadicInt.exists_pow_neg_lt p pos
    filter_upwards [eventually_ge_atTop m] with n hn
    have e := coord_eq b n (Tate.synth b (Y n i)) (Tate.synth b (X i))
      (congrFun (ey n) i) j
    rw [synth_row,synth_row] at e
    apply lt_of_le_of_lt _ hm
    rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,
      RingHom.mem_ker,map_sub,sub_eq_zero]
    rw [← PadicInt.cast_toZModPow m n hn,← PadicInt.cast_toZModPow m n hn,e]
  have cont : Continuous (fun M : Four ℤ_[p] => M.map (algebraMap ℤ_[p] ℚ_[p])) := by
    apply continuous_matrix
    intro i j
    exact continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply i))
  exact (spinSpan A b H).closed_of_finiteDimensional.mem_of_tendsto
    ((cont.tendsto X).comp tend) (Eventually.of_forall hy)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
