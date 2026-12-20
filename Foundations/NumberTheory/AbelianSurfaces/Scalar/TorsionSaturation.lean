/- Ravel Project, various models
Clear denominators once for each matrix, then work on actual finite
geometric tuples. The additive kernel increases with depth. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotWords
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti TraceComparison CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "O" => ℤ_[p]
local notation "K" => ℚ_[p]

theorem scalar_clear (x : K) : ∃ n : ℕ, ∃ a : O, algebraMap O K a = (p : K)^n*x := by
  have t : Tendsto (fun n : ℕ => (p : K)^n * x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).mul_const x
  obtain ⟨n,h⟩ := (t.norm.eventually (gt_mem_nhds (show ‖(0 : K)‖ < 1 by simp))).exists
  exact ⟨n,⟨_,le_of_lt h⟩,rfl⟩

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (b : Module.Basis Index ℤ_[p] (Integral A p)) (H : Subgroup Galois)

theorem kernel_mono : Monotone (orbitKernel A b H) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [orbitKernel,AddSubgroup.closure_le]
  rintro _ ⟨g,rfl⟩
  have h : snapshot A b (n+1) g.val ∈ orbitKernel A b H (n+1) :=
    AddSubgroup.subset_closure ⟨g,rfl⟩
  have e : p • snapshot A b (n+1) g.val = snapshot A b n g.val :=
    funext (snapshot_down A b n g.val)
  change snapshot A b n g.val ∈ orbitKernel A b H (n+1)
  rw [← e]; exact (orbitKernel A b H (n+1)).nsmul_mem h p

def integralWords := Submodule.span O
  (Set.range ((integralDual b (action A)).comp H.subtype))

theorem words_at (n : ℕ) (X : Four O) (h : X ∈ integralWords A b H) :
    matrixPoints A b n X ∈ orbitKernel A b H n := by
  induction h using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨g,rfl⟩ := hx
    rw [MonoidHom.comp_apply,matrix_orbit]
    exact AddSubgroup.subset_closure ⟨g⁻¹,rfl⟩
  | zero =>
    have e : matrixPoints A b n 0 = 0 := by
      funext i; change (Tate.synth b 0).val n = 0; rw [map_zero]; rfl
    rw [e]; exact AddSubgroup.zero_mem _
  | add X Y _ _ a c =>
    have e : matrixPoints A b n (X+Y) = matrixPoints A b n X + matrixPoints A b n Y := by
      funext i; change (Tate.synth b (X i + Y i)).val n = _; rw [map_add]; rfl
    rw [e]; exact AddSubgroup.add_mem _ a c
  | smul r X _ a =>
    have e : matrixPoints A b n (r • X) = Tate.digit r n • matrixPoints A b n X := by
      funext i; change (Tate.synth b (r • X i)).val n = _; rw [map_smul]; rfl
    rw [e]; exact AddSubgroup.nsmul_mem _ a _

theorem clear_span (X : Four K) (h : X ∈ spinSpan A b H) :
    ∃ m : ℕ, ∃ Y ∈ integralWords A b H, integralCast p Y = (p : K)^m • X := by
  let R := integralWords A b H
  have scale (Y : Four O) (m : ℕ) :
      integralCast p ((p : O)^m • Y) = (p : K)^m • integralCast p Y := by
    rw [map_smul,← IsScalarTower.algebraMap_smul K ((p : O)^m),map_pow,map_natCast]
  induction h using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨g,rfl⟩ := hx
    exact ⟨0,_,Submodule.subset_span (Set.mem_range_self g),by
      rw [pow_zero,one_smul]; exact scalar_extension b (action A) g.val⟩
  | zero => exact ⟨0,0,R.zero_mem,by simp⟩
  | add X Y _ _ a c =>
    obtain ⟨m,V,hv,ev⟩ := a
    obtain ⟨n,W,hw,ew⟩ := c
    refine ⟨m+n,_,R.add_mem (R.smul_mem ((p : O)^n) hv) (R.smul_mem ((p : O)^m) hw),?_⟩
    rw [map_add,scale,scale,ev,ew,smul_smul,smul_smul,smul_add,pow_add,mul_comm ((p : K)^n)]
  | smul r X _ a =>
    obtain ⟨m,V,hv,ev⟩ := a
    obtain ⟨n,c,ec⟩ := scalar_clear r
    refine ⟨n+m,_,R.smul_mem c hv,?_⟩
    rw [map_smul,← IsScalarTower.algebraMap_smul K c,ec,ev,smul_smul,smul_smul,pow_add]
    congr 1
    ring

theorem shift_points (X : Four O) (k m : ℕ) :
    matrixPoints A b (m+k) ((p : O)^m • X) = matrixPoints A b k X := by
  funext i
  change (Tate.synth b ((p : O)^m • X i)).val (m+k) = (Tate.synth b (X i)).val k
  rw [map_smul,← Nat.cast_pow,Tate.eval_nat,add_comm m k,Tate.drop]

theorem hits_of_mem (X : Four O) (mem : integralCast p X ∈ spinSpan A b H) :
    ∃ m : ℕ, ∀ k, matrixPoints A b k X ∈ orbitKernel A b H (m+k) := by
  obtain ⟨m,Y,hy,e⟩ := clear_span A b H _ mem
  have eq : Y = (p : O)^m • X := by
    have t : integralCast p Y = integralCast p ((p : O)^m • X) := by
      rw [e,map_smul,← IsScalarTower.algebraMap_smul K ((p : O)^m),map_pow,map_natCast]
    ext i j
    exact FaithfulSMul.algebraMap_injective O K (congrFun (congrFun t i) j)
  subst Y
  exact ⟨m,fun k => by rw [← shift_points A b X k m]; exact words_at A b H _ _ hy⟩

theorem mem_of_hit {k m : ℕ} (X : Four O) (hit : matrixPoints A b k X ∈ orbitKernel A b H (m+k)) :
    ∃ Y : Four O, Y ∈ inside (deepAlgebra (integralDual b (action A)) H) ∧
      (PadicInt.toZModPow k).mapMatrix Y = (PadicInt.toZModPow k).mapMatrix X := by
  rw [← shift_points A b X k m] at hit
  obtain ⟨W,hW,e⟩ := orbit_matrix A b H _ _ hit
  obtain ⟨Z,rfl⟩ := matrix_congruence A b e
  rw [← action_span,pow_add,← smul_smul,← smul_add] at hW
  refine ⟨X + (p : O)^k • Z,inside_cancel _ _ m hW,?_⟩
  rw [map_add]
  have z : (PadicInt.toZModPow k).mapMatrix ((p : O)^k • Z) = 0 := by
    ext i j
    change PadicInt.toZModPow k ((p : O)^k * Z i j) = 0
    rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  rw [z,add_zero]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
