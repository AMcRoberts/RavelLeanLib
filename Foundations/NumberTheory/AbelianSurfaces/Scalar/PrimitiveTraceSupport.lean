/- Ravel Project, various models
The independent input spaces retained by divided geometric trace probes. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimitiveTraceGrades
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceAnnihilatorGraphs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Bilinear

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Matrix Betti
open scoped CategoryTheory.MonObj
noncomputable section

section Rectangular
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- The middle coordinate has exactly the dimension of the image of the
probe. Both matrix maps on the outer slots have linear sections. -/
theorem traceProbe_split_factor (P : Matrix I I K) :
    ∃ (L : Matrix I (Fin P.rank) K) (R : Matrix (Fin P.rank) I K)
      (L' : Matrix (Fin P.rank) I K) (R' : Matrix I (Fin P.rank) K),
      P = L * R ∧ L' * L = 1 ∧ R * R' = 1 ∧
      ∀ U V Z : Matrix I I K, (P * ((U * V) * Z)).trace = (((R * U) * V) * (Z * L)).trace := by
  let F := P.mulVecLin
  let W := LinearMap.range F
  let b : (Fin P.rank → K) ≃ₗ[K] W := (Module.finBasis K W).equivFun.symm
  obtain ⟨s,hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨r,hr⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let l := W.subtype.comp b.toLinearMap
  let a := b.symm.toLinearMap.comp F.rangeRestrict
  let l' := b.symm.toLinearMap.comp r
  let a' := s.comp b.toLinearMap
  let L := LinearMap.toMatrix' l
  let R := LinearMap.toMatrix' a
  have factor : P = L * R := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul]
    change F = (Matrix.toLin' (LinearMap.toMatrix' l)).comp (Matrix.toLin' (LinearMap.toMatrix' a))
    simp only [Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    funext j
    change F x j = (b (b.symm (F.rangeRestrict x))).val j
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨L,R,LinearMap.toMatrix' l',LinearMap.toMatrix' a',factor,?_,?_,?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    change (Matrix.toLin' (LinearMap.toMatrix' l')).comp (Matrix.toLin' (LinearMap.toMatrix' l)) =
      LinearMap.id
    simp only [Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    funext j
    have e := LinearMap.congr_fun hr (b x)
    change r ((b x).val) = b x at e
    change (b.symm (r ((b x).val))) j = x j
    rw [e, LinearEquiv.symm_apply_apply]
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    change (Matrix.toLin' (LinearMap.toMatrix' a)).comp (Matrix.toLin' (LinearMap.toMatrix' a')) =
      LinearMap.id
    simp only [Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    funext j
    have e := LinearMap.congr_fun hs (b x)
    change F.rangeRestrict (s (b x)) = b x at e
    change (b.symm (F.rangeRestrict (s (b x)))) j = x j
    rw [e, LinearEquiv.symm_apply_apply]
  · intro U V Z
    calc
      (P * ((U * V) * Z)).trace = ((L * R) * ((U * V) * Z)).trace :=
        congrArg (fun X : Matrix I I K => (X * ((U * V) * Z)).trace) factor
      _ = (L * (R * ((U * V) * Z))).trace := by rw [Matrix.mul_assoc]
      _ = ((R * ((U * V) * Z)) * L).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]

/-- Put a fixed correction on each leg before contraction. This
preserves independence of the three variable inputs and gives a
rectangular tensor with one index for each retained probe rank. -/
theorem traceProbe_three_leg_factor (P Q S : Matrix I I K) :
    ∃ (a : Matrix I I K →ₗ[K] Matrix (Fin P.rank) (Fin Q.rank) K)
      (b : Matrix I I K →ₗ[K] Matrix (Fin Q.rank) (Fin S.rank) K)
      (c : Matrix I I K →ₗ[K] Matrix (Fin S.rank) (Fin P.rank) K),
      Function.Surjective a ∧ Function.Surjective b ∧ Function.Surjective c ∧
      (∀ U V Z : Matrix I I K, (P * U * Q * V * S * Z).trace =
        (a U * b V * c Z).trace) := by
  obtain ⟨L₁,R₁,L₁',R₁',e₁,l₁,r₁,_⟩ := traceProbe_split_factor P
  obtain ⟨L₂,R₂,L₂',R₂',e₂,l₂,r₂,_⟩ := traceProbe_split_factor Q
  obtain ⟨L₃,R₃,L₃',R₃',e₃,l₃,r₃,_⟩ := traceProbe_split_factor S
  have split {n m : ℕ}
      (R : Matrix (Fin n) I K) (R' : Matrix I (Fin n) K)
      (L : Matrix I (Fin m) K) (L' : Matrix (Fin m) I K)
      (r : R * R' = 1) (l : L' * L = 1) (M : Matrix (Fin n) (Fin m) K) :
      R * (R' * M * L') * L = M := by
    have e : R * (R' * M * L') * L = (R * R') * M * (L' * L) := by
      simp only [Matrix.mul_assoc]
    rw [e,r,l,Matrix.one_mul,Matrix.mul_one]
  refine ⟨(mulRightLinearMap _ K L₂).comp (mulLeftLinearMap _ K R₁),
    (mulRightLinearMap _ K L₃).comp (mulLeftLinearMap _ K R₂),
    (mulRightLinearMap _ K L₁).comp (mulLeftLinearMap _ K R₃),
    fun X => ⟨R₁' * X * L₂',split R₁ R₁' L₂ L₂' r₁ l₂ X⟩,
    fun X => ⟨R₂' * X * L₃',split R₂ R₂' L₃ L₃' r₂ l₃ X⟩,
    fun X => ⟨R₃' * X * L₁',split R₃ R₃' L₁ L₁' r₃ l₁ X⟩,?_⟩
  intro U V Z
  let T := R₁ * U * L₂ * R₂ * V * L₃ * R₃ * Z
  calc
    (P * U * Q * V * S * Z).trace = (L₁ * T).trace := by
      have e : P * U * Q * V * S * Z = L₁ * T := by
        conv_lhs => rw [e₁,e₂,e₃]
        simp only [T, Matrix.mul_assoc]
      rw [e]
    _ = (T * L₁).trace := Matrix.trace_mul_comm _ _
    _ = _ := by
      simp only [T, LinearMap.comp_apply, mulRightLinearMap_apply,
        mulLeftLinearMap_apply, Matrix.mul_assoc]

/-- Matrix units separate each coefficient of the first slot after
restriction to rectangular coordinates. Cyclic rotation tests the other
two slots. -/
theorem rectangularTrace_test_entry {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq L]
    (U : Matrix I J K) (i : I) (j : J) (l : L) :
    ((U * single j l (1 : K)) * single l i (1 : K)).trace = U i j := by
  rw [Matrix.mul_assoc, Matrix.single_mul_single_same, one_mul, Matrix.trace_mul_single]
  simp

omit [DecidableEq I] in
/-- The combined probe has precisely those matrices whose rows are in
the span of all rows of the probes. The converse uses separate third
inputs for each probe. -/
theorem jointTraceProbe_image {J : Type*} [Fintype J] (P : J → Matrix I I K)
    (M : Matrix I I K) :
    (∃ Z : J → Matrix I I K, ∑ s, Z s * P s = M) ↔
      ∀ i, M i ∈ ⨆ s, LinearMap.range (P s).vecMulLinear := by
  classical
  constructor
  · rintro ⟨Z,rfl⟩ i
    have row : (∑ s, (Z s * P s)) i = ∑ s, (Z s * P s) i := by
      ext j
      simp [Matrix.sum_apply, Finset.sum_apply]
    rw [row]
    apply Submodule.sum_mem
    intro s _
    exact (le_iSup (fun s => LinearMap.range (P s).vecMulLinear) s) ⟨Z s i,rfl⟩
  · intro rows
    have split (w : I → K) (hw : w ∈ ⨆ s, LinearMap.range (P s).vecMulLinear) :
        ∃ z : J → I → K, ∑ s, (P s).vecMulLinear (z s) = w := by
      refine Submodule.iSup_induction _ (motive := fun v =>
        ∃ z : J → I → K, ∑ s, (P s).vecMulLinear (z s) = v) hw ?_ ?_ ?_
      · intro s _ hs
        obtain ⟨v,rfl⟩ := hs
        use Pi.single s v
        simp [Pi.single_apply, apply_ite]
      · exact ⟨0, by simp⟩
      · intro x y hx hy
        obtain ⟨u,hu⟩ := hx
        obtain ⟨v,hv⟩ := hy
        refine ⟨u+v,?_⟩
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, hu, hv]
    choose w hw using fun i => split (M i) (rows i)
    use fun s i => w i s
    ext i j
    simp only [Matrix.sum_apply]
    change (∑ s, (w i s ᵥ* P s) j) = M i j
    simpa only [Finset.sum_apply, Matrix.vecMulLinear_apply] using congrFun (hw i) j

end Rectangular

section Annihilator
variable {K : Type} [Field K]

private theorem traceProbe_represents {R : Type} [CommRing R] (f : Four R →ₗ[R] R) :
    ∃ W : Four R, ∀ X : Four R, (W * X).trace = f X := by
  let W : Four R := Matrix.of fun i j => f (single j i 1)
  let g : Four R →ₗ[R] R := (Matrix.traceLinearMap Index R R).comp (LinearMap.mulLeft R W)
  have e : g = f := by
    apply (Matrix.stdBasis R Index Index).ext
    rintro ⟨i,j⟩
    rw [Matrix.stdBasis_eq_single]
    change (W * single i j 1).trace = f (single i j 1)
    simp [Matrix.trace_mul_single, W]
  exact ⟨W,fun X => LinearMap.congr_fun e X⟩

/-- A direction is invisible to every orthogonal probe precisely when
all rank-one maps into that direction belong to the action algebra. -/
theorem traceProbe_common_kernel (S : Subalgebra K (Four K)) (x : Index → K) :
    (∀ P ∈ matrixTraceAnnihilator S, P *ᵥ x = 0) ↔
      ∀ y : Index → K, vecMulVec x y ∈ S := by
  have tr (P : Four K) (y : Index → K) :
      (P * vecMulVec x y).trace = (P *ᵥ x) ⬝ᵥ y := by
    rw [mul_vecMulVec, trace_vecMulVec]
  constructor
  · intro zero y
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S.toSubmodule _).mp
    intro f hf
    obtain ⟨P,hP⟩ := traceProbe_represents f
    have orth : P ∈ matrixTraceAnnihilator S := fun Z hZ =>
      (hP Z).trans ((Submodule.mem_dualAnnihilator f).mp hf Z hZ)
    rw [← hP, tr, zero P orth, zero_dotProduct]
  · intro maps P orth
    funext i
    have e := orth (vecMulVec x (Pi.single i 1)) (maps _)
    rwa [tr, dotProduct_single_one] at e

/-- Adding all two-sided translates of all orthogonal probes keeps
exactly the same joint kernel. -/
theorem traceProbe_translates_common_kernel (S : Subalgebra K (Four K)) (x : Index → K) :
    (∀ a ∈ S, ∀ b ∈ S, ∀ P ∈ matrixTraceAnnihilator S, (a * P * b) *ᵥ x = 0) ↔
      ∀ y : Index → K, vecMulVec x y ∈ S := by
  rw [← traceProbe_common_kernel S]
  constructor
  · intro h P hP
    simpa using h 1 S.one_mem 1 S.one_mem P hP
  · intro h a ha b hb P hP
    exact h _ (matrixTraceAnnihilator_right S hb (matrixTraceAnnihilator_left S ha hP))

end Annihilator

section Residue
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "O" => ℤ_[p]
local notation "H" => principalFrame A d.basis
local notation "D" => deepAlgebra (integralDual d.basis (action A)) H
local notation "S" => readable (integralDual d.basis (action A)) H

/-- The actual first stable kernel as an algebra over its residue field. -/
def residueTraceAlgebra : Subalgebra (ZMod p) (Four (ZMod p)) where
  toSubsemiring := (S).toSubsemiring
  algebraMap_mem' c := by
    have e : algebraMap (ZMod p) (Four (ZMod p)) c = (c.val : Four (ZMod p)) := by
      rw [← map_natCast (algebraMap (ZMod p) (Four (ZMod p))), ZMod.natCast_zmod_val]
    rw [e]
    exact natCast_mem (S) c.val

/-- All orthogonal residue probes lift to integral probes on the saturated
action lattice. The section here is only a section of the linear carrier
quotient. -/
theorem traceProbe_residue_lifts (P : Four (ZMod p)) :
    P ∈ matrixTraceAnnihilator (residueTraceAlgebra A d) ↔
      ∃ W : Four O, (residueMap p).mapMatrix W = P ∧
        ∀ X : Four O, X ∈ (inside D).toSubmodule → (W * X).trace = 0 := by
  let red : Four O →+* Four (ZMod p) := (residueMap p).mapMatrix
  have traceRed (X : Four O) : residueMap p X.trace = (red X).trace :=
    AddMonoidHom.map_trace (residueMap p) X
  have mem (X : Four O) (hX : X ∈ (inside D).toSubmodule) :
      red X ∈ residueTraceAlgebra A d := ⟨X,hX,rfl⟩
  constructor
  · intro orth
    obtain ⟨_,r,_,_,_,_,_,⟨basis⟩,_⟩ := carrier_rank A d
    let : Module.Free O (StableTate A d) := Module.Free.of_basis basis
    obtain ⟨s,hs⟩ := (carrierMatrix A d).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (carrier_onto A d))
    let L := liftDigit P
    let f : Four O →ₗ[O] O :=
      ((Matrix.traceLinearMap Index O O).comp (LinearMap.mulLeft O L)).comp
        (s.comp (carrierMatrix A d))
    obtain ⟨W,read⟩ := traceProbe_represents f
    have eq (X : Four O) : red (s (carrierMatrix A d X)) - red X ∈ residueTraceAlgebra A d := by
      rw [← map_sub]
      apply mem
      rw [← carrier_kernel, LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr (LinearMap.congr_fun hs (carrierMatrix A d X))
    have traces (X : Four O) : (red W * red X).trace = (P * red X).trace := by
      have e := orth _ (eq X)
      rw [mul_sub, Matrix.trace_sub, sub_eq_zero] at e
      rw [← map_mul, ← traceRed, read]
      change residueMap p (L * s (carrierMatrix A d X)).trace = _
      rw [traceRed]
      rw [map_mul, show red L = P from reduce_lift P]
      exact e
    refine ⟨W,?_,fun X hx => ?_⟩
    · ext i j
      have e := traces (single j i 1)
      have singleMap : red (single j i 1) = single j i 1 := by
        ext a b
        by_cases h : j = a ∧ i = b <;> simp [red, h]
      rw [singleMap, Matrix.trace_mul_single, Matrix.trace_mul_single] at e
      change red W i j = P i j
      simpa using e
    · rw [read]
      rw [← carrier_kernel, LinearMap.mem_ker] at hx
      change (L * s (carrierMatrix A d X)).trace = 0
      rw [hx, map_zero, mul_zero, Matrix.trace_zero]
  · rintro ⟨W,hW,ann⟩ Z ⟨X,hX,rfl⟩
    change (P * red X).trace = 0
    have e : red W = P := hW
    rw [← e, ← map_mul, ← traceRed, ann X hX, map_zero]

/-- The joint support of integral probes reduced modulo p has exactly
the common kernel tested by rank-one maps in the actual stable kernel. -/
theorem actualTraceProbes_common_kernel (x : Index → ZMod p) :
    (∀ W : Four O, (∀ X : Four O, X ∈ (inside D).toSubmodule → (W * X).trace = 0) →
      ((residueMap p).mapMatrix W) *ᵥ x = 0) ↔
      ∀ y : Index → ZMod p, vecMulVec x y ∈ residueTraceAlgebra A d := by
  rw [← traceProbe_common_kernel (residueTraceAlgebra A d)]
  constructor
  · intro common P orth
    obtain ⟨W,rfl,ann⟩ := (traceProbe_residue_lifts A d P).mp orth
    exact common W ann
  · intro common W ann
    exact common _ ((traceProbe_residue_lifts A d _).mpr ⟨W,rfl,ann⟩)

local notation "Y" => principalOrbit A d
local notation "K" => orbitKernel A d.basis H
local notation "Q" => projectOrbit A d.basis H

/-- The ordered orbit is cyclic at level two because the principal group
fixes the entire ordered frame at that level. -/
private theorem principalKernel_two_cyclic :
    (K) 2 ≤ AddSubgroup.zmultiples (matrixPoints A d.basis 2 (1 : Four O)) := by
  rw [orbitKernel, AddSubgroup.closure_le]
  rintro _ ⟨g,rfl⟩
  have act : stageAction A d.basis 2 g.val = stageAction A d.basis 2 1 :=
    (show stageAction A d.basis 2 g.val = 1 from g.property).trans (map_one _).symm
  have fixed : snapshot A d.basis 2 g.val = snapshot A d.basis 2 1 :=
    congrArg Subtype.val ((mark_faithful A d.basis 2 _ _).mpr act)
  change snapshot A d.basis 2 g.val ∈
    AddSubgroup.zmultiples (matrixPoints A d.basis 2 (1 : Four O))
  rw [fixed]
  have base : snapshot A d.basis 2 1 = matrixPoints A d.basis 2 (1 : Four O) := by
    simpa only [map_one, inv_one] using (matrix_orbit A d.basis 2 (1 : Galois)).symm
  rw [base]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_zsmul _⟩

/-- Preservation of the target kernel and its depth drop to level two
force the normalized integral return to be scalar modulo p². -/
theorem normalizedTraceProbe_scalar_mod_two (l j : ℕ)
    (f : (Y) (2+l+j) ⟶ (Y) (2+l)) [IsMonHom f] (E : Four ℤ)
    (law : ∀ x : Quad A, quotientReading A d f ((Q) (2+l+j) x) =
      (Q) (2+l) (p^j • integerTupleMap A E x)) :
    ∃ (a : ℤ) (C : Four O), E.map (Int.castRingHom O) =
      (a : O) • (1 : Four O) + (p : O)^2 • C := by
  let x := matrixPoints A d.basis 2 (1 : Four O)
  have mem : x ∈ (K) 2 := by
    change matrixPoints A d.basis 2 (1 : Four O) ∈ (K) 2
    rw [← map_one (integralDual d.basis (action A)), matrix_orbit]
    exact AddSubgroup.subset_closure ⟨1,by simp⟩
  obtain ⟨v,hv,hx⟩ := (depth_drop A d 2 l x).mp mem
  obtain ⟨y,hy,hyv⟩ := (depth_drop A d (2+l) j v).mp hv
  have e := law y
  rw [(project_zero A d.basis H _ _).mpr hy, map_zero, ← map_nsmul, hyv] at e
  have iv := (project_zero A d.basis H _ _).mp e.symm
  have ix : integerTupleMap A E x ∈ (K) 2 :=
    (depth_drop A d 2 l _).mpr ⟨_,iv,by rw [← map_nsmul,hx]⟩
  obtain ⟨a,ha⟩ := AddSubgroup.mem_zmultiples_iff.mp (principalKernel_two_cyclic A d ix)
  have eq : matrixPoints A d.basis 2 ((a : O) • (1 : Four O)) =
      matrixPoints A d.basis 2 (E.map (Int.castRingHom O)) := by
    have hs : matrixPoints A d.basis 2 ((a : O) • (1 : Four O)) = a • x := by
      change pointsHom A d.basis 2 (a • (1 : Four O)) = a • pointsHom A d.basis 2 1
      exact map_zsmul _ _ _
    rw [hs,ha,show x = matrixPoints A d.basis 2 (1 : Four O) from rfl,
      integerTupleMap_matrixPoints,mul_one]
  obtain ⟨C,eC⟩ := matrix_congruence A d.basis eq.symm
  exact ⟨a,C,eC⟩

/-- For one primitive trace, every actual backward map gives a first
divided probe on the same residue line. No new row direction comes
from changing the map or the positive gap. -/
theorem actualTraceGrade_residue_line (sc : scalarEndomorphisms A)
    (t j : ℕ) (le : 2 ≤ t) (f : (Y) (t+j) ⟶ (Y) t) [IsMonHom f] (W : Four O) :
    ∃ (E : Four ℤ) (B : Four O) (u : ZMod p), B ∈ inside D ∧
      (∃ C : Four O, E.map (Int.castRingHom O) = B + (p : O)^t • C) ∧
      (residueMap p).mapMatrix (W * B) = u • (residueMap p).mapMatrix W ∧
      ∀ x : Quad A, quotientReading A d f ((Q) (t+j) x) =
        (Q) t (p^j • integerTupleMap A E x) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨E,B,C,hB,hE,law⟩ := traceGrade_normalized_representative A d sc (2+l) j f
  obtain ⟨a,C',hC'⟩ := normalizedTraceProbe_scalar_mod_two A d l j f E law
  let red : Four O →+* Four (ZMod p) := (residueMap p).mapMatrix
  have smulRed (r : O) (X : Four O) : red (r • X) = residueMap p r • red X := by
    ext i j
    exact map_mul (residueMap p) r (X i j)
  have cast (X : Four O) (n : ℕ) (pos : 0 < n) : red ((p : O)^n • X) = 0 := by
    rw [smulRed]
    simp [map_pow, zero_pow (Nat.ne_of_gt pos)]
  have ha := congrArg red (hE.symm.trans hC')
  rw [map_add, map_add, cast C _ (by omega), cast C' _ (by decide), add_zero, add_zero] at ha
  have hb : red B = residueMap p (a : O) • (1 : Four (ZMod p)) := by
    rw [ha,smulRed,map_one]
  refine ⟨E,B,residueMap p (a : O),hB,⟨C,hE⟩,?_,law⟩
  change red (W * B) = _
  rw [map_mul,hb,Matrix.mul_smul,mul_one]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
private theorem read_normalized_trace_on_cut {M : ℕ}
    (hm : ∀ t ≥ M, absorbed A d t = absorbed A d M)
    (m j k : ℕ) (le : M ≤ m) (W : Four O)
    (ann : ∀ X : Four O, X ∈ (inside D).toSubmodule → (W * X).trace = 0)
    (f : (Y) (m+k+j) ⟶ (Y) (m+k)) [IsMonHom f] (E : Four ℤ)
    (law : ∀ x : Quad A, quotientReading A d f ((Q) (m+k+j) x) =
      (Q) (m+k) (p^j • integerTupleMap A E x)) (X : Four O) :
    matchedCutTrace A d hm m k le W ann
        (backwardOnFullCut A d (m+k) j k f
          (torsionIntoCut A d (m+k+j) k (traceTuple A d k X))) =
      PadicInt.toZModPow k ((p : O)^j * (W * (E.map (Int.castRingHom O) * X)).trace) := by
  let x := traceTuple A d k X
  let z := traceTuple A d k (E.map (Int.castRingHom O) * X)
  have back : backwardOnFullCut A d (m+k) j k f
      (torsionIntoCut A d (m+k+j) k x) = p^j • torsionIntoCut A d (m+k) k z := by
    apply Subtype.ext
    change quotientReading A d f ((Q) (m+k+j) x.val) = p^j • (Q) (m+k) z.val
    rw [law, show integerTupleMap A E x.val = z.val from
      integerTupleMap_matrixPoints A d E X k, map_nsmul]
  rw [back, map_nsmul, matchedCutTrace_torsion, ← traceOnTorsion_eq_loss A d W ann m k]
  change p^j • traceOnLoss A d W ann m k
    (lossMatrix A d m k (E.map (Int.castRingHom O) * X)) = _
  rw [traceOnLoss_apply_matrix, map_mul, map_pow, nsmul_eq_mul, map_natCast, Nat.cast_pow]

/-- The actual first divided cut reading is a scalar multiple of the
original residue trace on every input. The coefficient is chosen once
for the geometric map. -/
theorem matchedTrace_first_grade_scalar (sc : scalarEndomorphisms A)
    {M : ℕ} (hm : ∀ t ≥ M, absorbed A d t = absorbed A d M)
    (m j : ℕ) (le : M ≤ m) (pos : 0 < j) (W : Four O)
    (ann : ∀ X : Four O, X ∈ (inside D).toSubmodule → (W * X).trace = 0)
    (f : (Y) (m+(j+1)+j) ⟶ (Y) (m+(j+1))) [IsMonHom f] :
    ∃ u : ZMod p, ∀ X : Four O, ∀ q : O,
      matchedCutTrace A d hm m (j+1) le W ann
          (backwardOnFullCut A d (m+(j+1)) j (j+1) f
            (torsionIntoCut A d (m+(j+1)+j) (j+1) (traceTuple A d (j+1) X))) =
        PadicInt.toZModPow (j+1) ((p : O)^j * q) →
      residueMap p q = u * residueMap p (W * X).trace := by
  obtain ⟨E,B,u,_,⟨C,hC⟩,phase,law⟩ :=
    actualTraceGrade_residue_line A d sc (m+(j+1)) j (by omega) f W
  refine ⟨u,fun X q he => ?_⟩
  have scaled := (read_normalized_trace_on_cut A d hm m j (j+1) le W ann f E law X).symm.trans he
  have divided := congrArg (ZMod.ringEquivCongr (pow_one p))
    ((traceGrade_shift_eq_iff j 1 _ q).mp scaled)
  change residueMap p (W * (E.map (Int.castRingHom O) * X)).trace = residueMap p q at divided
  let red : Four O →+* Four (ZMod p) := (residueMap p).mapMatrix
  have traceRed (T : Four O) : residueMap p T.trace = (red T).trace :=
    AddMonoidHom.map_trace (residueMap p) T
  have vanishes : red ((p : O)^(m+(j+1)) • C) = 0 := by
    ext i l
    change residueMap p ((p : O)^(m+(j+1)) * C i l) = 0
    simp [map_mul, map_pow, zero_pow (show m+(j+1) ≠ 0 by omega)]
  have same : red (E.map (Int.castRingHom O)) = red B := by
    rw [hC, map_add, vanishes, add_zero]
  calc
    residueMap p q = (red (W * (E.map (Int.castRingHom O) * X))).trace :=
      divided.symm.trans (traceRed _)
    _ = (red (W * B) * red X).trace := by
      rw [← mul_assoc, map_mul, map_mul red W, same, ← map_mul]
    _ = _ := by
      change red (W * B) = u • red W at phase
      rw [phase, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, ← map_mul, ← traceRed]

end Residue

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
