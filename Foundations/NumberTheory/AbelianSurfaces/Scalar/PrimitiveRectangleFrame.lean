/- Ravel Project, various models
Read the two orders of the geometric rectangle on the full marked frame. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimitiveTraceTransverse

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory Betti Matrix
open scoped CategoryTheory.MonObj

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "O" => ℤ_[p]
local notation "H" => principalFrame A d.basis
local notation "Q" => projectOrbit A d.basis H
local notation "K" => orbitKernel A d.basis H
local notation "Y" => principalOrbit A d
local notation "q" => forwardOver A d H
local notation "castM" => RingHom.mapMatrix (Int.castRingHom O)

private theorem markedFrame_mem (n : ℕ) :
    matrixPoints A d.basis n (1 : Four O) ∈ K n := by
  rw [← map_one (integralDual d.basis (action A)), matrix_orbit]
  exact AddSubgroup.subset_closure ⟨1, by simp⟩

private theorem matrix_on_markedFrame (n : ℕ) (E : Four ℤ) :
    integerTupleMap A E (matrixPoints A d.basis n 1) =
      matrixPoints A d.basis n (castM E) := by
  rw [integerTupleMap_matrixPoints, mul_one]
  rfl

private theorem markedFrame_modulus (n : ℕ) (B C : Four O) :
    matrixPoints A d.basis n (B + (p : O)^n • C) = matrixPoints A d.basis n B := by
  change pointsHom A d.basis n _ = _
  rw [map_add]
  change matrixPoints A d.basis n B + matrixPoints A d.basis n ((p : O)^n • C) = _
  have kill := shift_points A d.basis C 0 n
  rw [add_zero, show matrixPoints A d.basis 0 C = 0 from
    funext fun i => (Tate.synth d.basis (C i)).property.1] at kill
  rw [kill, add_zero]

private theorem raw_iff_markedFrame (n : ℕ) (E : Four ℤ) :
    (∃ B C : Four O, B ∈ integralWords A d.basis H ∧
      E.map (Int.castRingHom O) = B + (p : O)^n • C) ↔
      Q n (integerTupleMap A E (matrixPoints A d.basis n 1)) = 0 := by
  rw [matrix_on_markedFrame, project_zero]
  constructor
  · rintro ⟨B,C,hB,eq⟩
    have hit := words_at A d.basis H n B hB
    have same : matrixPoints A d.basis n (castM E) = matrixPoints A d.basis n B :=
      by
        change matrixPoints A d.basis n (E.map (Int.castRingHom O)) = _
        rw [eq, markedFrame_modulus A d]
    rwa [same]
  · intro hit
    have gen : K n ≤ (integralWords A d.basis H).toAddSubgroup.map (pointsHom A d.basis n) := by
      rw [orbitKernel, AddSubgroup.closure_le]
      rintro _ ⟨g,rfl⟩
      refine ⟨integralDual d.basis (action A) g.val⁻¹, Submodule.subset_span ⟨g⁻¹,rfl⟩,?_⟩
      change matrixPoints A d.basis n (integralDual d.basis (action A) g.val⁻¹) =
        snapshot A d.basis n g.val
      rw [matrix_orbit, inv_inv]
    obtain ⟨B,hB,e⟩ := gen hit
    obtain ⟨C,hC⟩ := matrix_congruence A d.basis e.symm
    exact ⟨B,C,hB,hC⟩

/-- The marked frame tests preservation of the full orbit kernel for an integral unit. -/
theorem matrixAutoAt_iff_markedFrame (n : ℕ) (E : (Four ℤ)ˣ) :
    MatrixAutoAt A d n E ↔ Q n (integerTupleMap A (↑E) (matrixPoints A d.basis n 1)) = 0 :=
  (matrixAutoAt_iff_raw A d n E).trans (raw_iff_markedFrame A d n (↑E))

private theorem towerMatrix_comp (E F : Four ℤ) :
    towerMatrixMap A E ≫ towerMatrixMap A F = towerMatrixMap A (F*E) := by
  have coord (T : ClosedVariety) (Z : Four ℤ) (x : T ⟶ totalObject A) (i : Index) :
      sourceCoords A T (x ≫ towerMatrixMap A Z) i =
        ∑ j, Z i j • sourceCoords A T x j :=
    congrFun (towerMatrixMap_read A Z x) i
  apply (sourceCoords A (totalObject A)).injective
  funext i
  rw [coord]
  have row (l : Index) :
      sourceCoords A (totalObject A) (towerMatrixMap A E) l =
        ∑ j, E l j • sourceCoords A (totalObject A) (𝟙 _) j := by
    simpa only [Category.id_comp] using coord (totalObject A) E (𝟙 _) l
  have rhs :
      sourceCoords A (totalObject A) (towerMatrixMap A (F*E)) i =
        ∑ j, (F*E) i j • sourceCoords A (totalObject A) (𝟙 _) j := by
    simpa only [Category.id_comp] using coord (totalObject A) (F*E) (𝟙 _) i
  rw [rhs]
  simp only [row, Finset.smul_sum, ← mul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

private theorem towerMatrix_id : towerMatrixMap A (1 : Four ℤ) = 𝟙 (totalObject A) := by
  apply (sourceCoords A (totalObject A)).injective
  funext i
  have h := congrFun (towerMatrixMap_read A (1 : Four ℤ) (𝟙 _)) i
  rw [Category.id_comp] at h
  change _ = ∑ j, (1 : Four ℤ) i j • sourceCoords A (totalObject A) (𝟙 _) j at h
  simpa [Matrix.one_apply,ite_smul] using h

private theorem invertible_lower_matrix (sc : scalarEndomorphisms A) (t : ℕ)
    (f : Y t ≅ Y t) [IsMonHom f.hom] (E : Four ℤ)
    (ef : q t ≫ f.hom = towerMatrixMap A E ≫ q t) :
    ∃ u : (Four ℤ)ˣ, (↑u : Four ℤ) = E := by
  obtain ⟨F,_,_,eg,_,_,_⟩ := scalar_endomorphism_cross_precision A d sc t 0 f.inv
  change q t ≫ f.inv = towerMatrixMap A F ≫ q t at eg
  have right : E*F = 1 := by
    apply targetOrder_coefficient_unique A d t
    rw [← towerMatrix_comp, Category.assoc, ← ef, ← Category.assoc, ← eg, Category.assoc,
      f.inv_hom_id, Category.comp_id, towerMatrix_id, Category.id_comp]
  have left : F*E = 1 := by
    apply targetOrder_coefficient_unique A d t
    rw [← towerMatrix_comp, Category.assoc, ← eg, ← Category.assoc, ← ef, Category.assoc,
      f.hom_inv_id, Category.comp_id, towerMatrix_id, Category.id_comp]
  exact ⟨⟨E,F,right,left⟩,rfl⟩

private theorem markedFrame_matrix_residual (t : ℕ) (ht : 0 < t)
    (E F : (Four ℤ)ˣ) (U V : Four ℤ)
    (eE : (↑E : Four ℤ) = 1 + ((p : ℤ)^t) • U)
    (eF : (↑F : Four ℤ) = 1 + ((p : ℤ)^t) • V) :
    let n := t+(t+1)
    let x := matrixPoints A d.basis n (1 : Four O)
    integerTupleMap A (↑(E*F*E⁻¹*F⁻¹)) x - x =
      integerTupleMap A (↑(E*F)) x - integerTupleMap A (↑(F*E)) x := by
  intro n x
  let g : Four ℤ := ↑(F*E)⁻¹
  let Δ := U*V - V*U
  have hΔ : ((↑(E*F) : Four ℤ) - ↑(F*E)) = ((p : ℤ)^(t+t)) • Δ := by
    simp only [Units.val_mul,eE,eF,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
      one_mul,mul_one,smul_smul,← pow_add,smul_sub,Δ]
    abel
  have hg : ∃ J : Four ℤ, g = 1 + ((p : ℤ)^t) • J := by
    have inv : g * (↑(F*E) : Four ℤ) = 1 := Units.inv_mul _
    let J := -(g * (V+U+((p : ℤ)^t) • (V*U)))
    refine ⟨J,?_⟩
    have prod : (↑(F*E) : Four ℤ) = 1 + ((p : ℤ)^t) • (V+U+((p : ℤ)^t) • (V*U)) := by
      simp only [Units.val_mul,eE,eF,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
        one_mul,mul_one,smul_smul,smul_add]
      abel
    rw [prod, mul_add, mul_one, Matrix.mul_smul] at inv
    dsimp [J]
    rw [smul_neg, ← sub_eq_add_neg, ← inv, add_sub_cancel_right]
  obtain ⟨J,hJ⟩ := hg
  have corr : ((↑(E*F*E⁻¹*F⁻¹) : Four ℤ) - 1) =
      ((↑(E*F) : Four ℤ) - ↑(F*E)) + ((p : ℤ)^(t+t+t)) • (Δ*J) := by
    have eq : (↑(E*F*E⁻¹*F⁻¹) : Four ℤ) - 1 =
        ((↑(E*F) : Four ℤ) - ↑(F*E)) * g := by
      rw [sub_mul, show (↑(F*E) : Four ℤ) * g = 1 from Units.mul_inv _]
      simp only [g,_root_.mul_inv_rev,Units.val_mul,mul_assoc]
    rw [eq,hΔ,hJ,Matrix.smul_mul,mul_add,mul_one,Matrix.mul_smul,smul_add,smul_smul,←pow_add]
  have same : matrixPoints A d.basis n (castM ((↑(E*F*E⁻¹*F⁻¹) : Four ℤ)-1)) =
      matrixPoints A d.basis n (castM ((↑(E*F) : Four ℤ)-↑(F*E))) := by
    have le : n ≤ t+t+t := by dsimp [n]; omega
    have term : castM (((p : ℤ)^(t+t+t)) • (Δ*J)) =
        (p : O)^n • ((p : O)^(t+t+t-n) • castM (Δ*J)) := by
      rw [smul_smul, ← pow_add, Nat.add_sub_of_le le]
      ext i j
      change (((p : ℤ)^(t+t+t) * (Δ*J) i j : ℤ) : O) =
        (p : O)^(t+t+t) * ((Δ*J) i j : O)
      push_cast
      rfl
    rw [corr, map_add, term, markedFrame_modulus A d]
  simp only [x, matrix_on_markedFrame A d]
  change pointsHom A d.basis n (castM ↑(E*F*E⁻¹*F⁻¹)) -
      pointsHom A d.basis n 1 =
    pointsHom A d.basis n (castM ↑(E*F)) - pointsHom A d.basis n (castM ↑(F*E))
  rw [← map_sub, ← map_sub, ← map_one castM, ← map_sub, ← map_sub]
  exact same

/-- Scalarity and positive rank give two actual lower automorphisms whose
two orders are separated on the distinguished frame at depth (2t+1).
Equality there would lift the very same commutator, not its two sides. -/
theorem primitive_rectangle_marked_orders (sc : scalarEndomorphisms A)
    (rank : carrierRank A d ≠ 0) :
    ∃ M : ℕ, ∃ U V : ℤ → Four ℤ, ∀ t ≥ M, ∀ a b : ℤ, ¬ (p : ℤ) ∣ a-b →
      ∃ (f g : Y t ≅ Y t) (_ : IsMonHom f.hom) (_ : IsMonHom g.hom),
        q t ≫ f.hom = towerMatrixMap A (1+((p : ℤ)^t) • U a) ≫ q t ∧
        q t ≫ g.hom = towerMatrixMap A (1+((p : ℤ)^t) • V b) ≫ q t ∧
        let n := t+(t+1)
        let x := matrixPoints A d.basis n (1 : Four O)
        let E := 1+((p : ℤ)^t) • U a
        let F := 1+((p : ℤ)^t) • V b
        p • (integerTupleMap A (E*F) x - integerTupleMap A (F*E) x) = 0 ∧
        Q n (integerTupleMap A (E*F) x) ≠ Q n (integerTupleMap A (F*E) x) := by
  obtain ⟨M,_,U,V,_,_,_,comparison⟩ := primitive_geometric_lift_comparison A d sc rank
  refine ⟨max M 1,U,V,fun t ht a b diff => ?_⟩
  have ht' : 0 < t := (le_max_right M 1).trans ht
  obtain ⟨f,g,hf,hg,ef,eg,rect⟩ := comparison t ((le_max_left M 1).trans ht) a b
  let := hf
  let := hg
  obtain ⟨E,eE⟩ := invertible_lower_matrix A d sc t f _ ef
  obtain ⟨F,eF⟩ := invertible_lower_matrix A d sc t g _ eg
  refine ⟨f,g,hf,hg,ef,eg,?_⟩
  let n := t+(t+1)
  let x := matrixPoints A d.basis n (1 : Four O)
  have res := markedFrame_matrix_residual A d t ht' E F (U a) (V b) eE eF
  dsimp only at res
  dsimp only
  rw [← eE, ← eF]
  change p • (integerTupleMap A (↑(E*F)) x - integerTupleMap A (↑(F*E)) x) = 0 ∧
    Q n (integerTupleMap A (↑(E*F)) x) ≠ Q n (integerTupleMap A (↑(F*E)) x)
  constructor
  · have e : ((↑(E*F) : Four ℤ) - ↑(F*E)) =
        ((p : ℤ)^(t+t)) • (U a*V b - V b*U a) := by
      simp only [Units.val_mul,eE,eF,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
        one_mul,mul_one,smul_smul,← pow_add,smul_sub]
      abel
    simp only [x,matrix_on_markedFrame A d]
    change p • (pointsHom A d.basis n (castM ↑(E*F)) -
      pointsHom A d.basis n (castM ↑(F*E))) = 0
    rw [← map_sub, ← map_sub, e, ← map_nsmul]
    have e' : p • castM (((p : ℤ)^(t+t)) • (U a*V b - V b*U a)) =
        (p : O)^n • castM (U a*V b - V b*U a) := by
      ext i j
      change p • ((((p : ℤ)^(t+t) * (U a * V b - V b * U a) i j : ℤ)) : O) =
        (p : O)^n * ((U a * V b - V b * U a) i j : O)
      rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,nsmul_eq_mul,← mul_assoc,← pow_succ']
      congr 2
    rw [e']
    change matrixPoints A d.basis n ((p : O)^n • castM (U a*V b - V b*U a)) = 0
    have z := shift_points A d.basis (castM (U a*V b - V b*U a)) 0 n
    rw [add_zero] at z
    exact z.trans (funext fun i => (Tate.synth d.basis _).property.1)
  · intro eq
    have hx : Q n x = 0 :=
      (project_zero A d.basis H n x).mpr (markedFrame_mem A d n)
    have hzero : Q n (integerTupleMap A (↑(E*F*E⁻¹*F⁻¹)) x) = 0 := by
      have er := congrArg (Q n) res
      rw [map_sub,map_sub,eq,sub_self,hx,sub_zero] at er
      exact er
    have auto := (matrixAutoAt_iff_markedFrame A d n (E*F*E⁻¹*F⁻¹)).mpr hzero
    have lifted := (geometric_commutator_rectangle A d sc t (t+1) E F f g
      (by rw [eE]; exact ef) (by rw [eF]; exact eg)).mpr auto
    exact diff (by simpa only [pow_one] using (rect 1).mp lifted)


/-- Coincidence of two corrected readings tests their input difference
at the original target depth when that difference is killed by (p).
Both independent common-depth corrections are included. -/
theorem correctedMarkedDifference_zero {M n : ℕ}
    (hm : ∀ d' ≥ M, absorbed A d d' = absorbed A d M) (hn : M ≤ n)
    (j k : ℕ) (r s : Quad A) (small : p • (r-s) = 0)
    (x y : orbitQuotient A d.basis H (n+j))
    (hx : traceForwardRead A d (n+j) k (traceForwardRead A d n j (Q n r)) =
      traceForwardRead A d (n+j) k x)
    (hy : traceForwardRead A d (n+j) k (traceForwardRead A d n j (Q n s)) =
      traceForwardRead A d (n+j) k y)
    (eq : backRead A d n j x + (Q n r - p^j • Q n r) =
      backRead A d n j y + (Q n s - p^j • Q n s)) :
    Q n r = Q n s := by
  obtain ⟨G,_,sub,correct⟩ := common_depth_correction_fixed_target A d n k
  have x0 := sub (correct j x (Q n r) hx)
  have y0 := sub (correct j y (Q n s) hy)
  change stableProjection A d n (backRead A d n j x + (Q n r - p^j • Q n r) - Q n r) = 0 at x0
  change stableProjection A d n (backRead A d n j y + (Q n s - p^j • Q n s) - Q n s) = 0 at y0
  rw [map_sub, sub_eq_zero] at x0 y0
  rw [eq] at x0
  have zero : stableRead A d (r-s) = 0 := by
    change stableProjection A d n (Q n (r-s)) = 0
    rw [map_sub,map_sub,sub_eq_zero]
    exact x0.symm.trans y0
  obtain ⟨n',h'⟩ := (stable_zero A d (r-s)).mp zero
  have mem : r-s ∈ absorbed A d (max n' n) := by
    refine ⟨kernel_mono A d.basis H (le_max_left n' n) h',?_⟩
    change p^1 • (r-s) = 0
    rwa [pow_one]
  rw [hm _ (hn.trans (le_max_right n' n)), ← hm _ hn] at mem
  have z := (project_zero A d.basis H n _).mpr mem.1
  rwa [map_sub,sub_eq_zero] at z

open PisotSpec PisotSpec.AdelicSadic PisotSpec.NonunitReturnSeparation
open Foundations.Substitutions.Model PisotMassGap


open PisotSpec.Subst PisotSpec.ResetBranching PisotSpec.OrderedResidueSupport
open PisotMassGap PairedOccurrenceEnumeration

namespace LatticePool

variable {n : ℕ} {F : AdelicSadic.Family n} (P : LatticePool F) (a : F.ι)
local notation "C" => P.packet a
local notation "σ" => F.subst a
local notation "L" => Fin n → ℤ

private theorem indexed_below_zero (i : P.Node)
    (e : (ℕ × ℕ) × PairState (Fin n) ℝ) (he : e ∈ (C).children i) :
    let j := (C).target i e.1
    Below σ 1 (i.val.1,0) (j.val.1,cut ((σ).img i.val.1) e.1.1) ∧
    Below σ 1 (i.val.2.1,0) (j.val.2.1,cut ((σ).img i.val.2.1) e.1.2) := by
  obtain ⟨⟨m,n'⟩,z⟩ := e
  have legal := ((mem_children_iff _ _ _ _ _).mp he).1
  obtain ⟨hm,em⟩ := List.getElem?_eq_some_iff.mp legal.1
  obtain ⟨hn,en⟩ := List.getElem?_eq_some_iff.mp legal.2.1
  let j := (C).target i (m,n')
  have norm := (C).child_normalises i ((m,n'),z) he
  have eq₁ : z.plusLabel = j.val.1 := congrArg PairState.plusLabel norm
  have eq₂ : z.minusLabel = j.val.2.1 := congrArg PairState.minusLabel norm
  have iter_one (i : Fin n) : (σ).iter 1 i = (σ).img i := by simp [Subst.iter]
  constructor
  · refine ⟨m,by rw [iter_one]; exact hm,?_⟩
    simp only [iter_one, mulVec_zero, zero_add]
    exact Prod.ext (eq₁.symm.trans em.symm) rfl
  · refine ⟨n',by rw [iter_one]; exact hn,?_⟩
    simp only [iter_one, mulVec_zero, zero_add]
    exact Prod.ext (eq₂.symm.trans en.symm) rfl

/-- The two absolute prefix positions of a single indexed first exit.
Each prefix ends at a literal occurrence with the common terminal letter. -/
theorem firstExit_literal_prefixes {i : (C).NC} {l : ℕ} {u : L}
    (path : P.FirstExit a i l u) :
    ∃ b : Fin n, ∃ c₁ c₂ : L,
      Below σ l (i.val.val.1,0) (b,c₁) ∧
      Below σ l (i.val.val.2.1,0) (b,c₂) ∧ c₁-c₂ = u := by
  induction path with
  | exit i e he hit =>
    obtain ⟨left,right⟩ := P.indexed_below_zero a i.val e he
    let j := (C).target i.val e.1
    have coin : coincident j.val := by
      by_contra h
      exact Bool.false_ne_true (((P.nc a j).mpr h).symm.trans hit)
    exact ⟨j.val.1,_,_,left,by simpa only [coin.1] using right,rfl⟩
  | @step i j e he move l u path ih =>
    obtain ⟨b,c₁,c₂,h₁,h₂,diff⟩ := ih
    obtain ⟨left,right⟩ := P.indexed_below_zero a i.val e he
    rw [move] at left right
    let v₁ := cut ((σ).img i.val.val.1) e.1.1
    let v₂ := cut ((σ).img i.val.val.2.1) e.1.2
    have h₁'' : Below σ l (j.val.val.1,v₁) (b,c₁ + ((σ).mat^l) *ᵥ v₁) := by
      simpa only [ResetBranching.shift,zero_add] using below_shift v₁ h₁
    have h₂'' : Below σ l (j.val.val.2.1,v₂) (b,c₂ + ((σ).mat^l) *ᵥ v₂) := by
      simpa only [ResetBranching.shift,zero_add] using below_shift v₂ h₂
    have h₁' := below_trans left h₁''
    have h₂' := below_trans right h₂''
    rw [Nat.add_comm 1 l] at h₁' h₂'
    refine ⟨b,c₁ + ((σ).mat^l) *ᵥ v₁,c₂ + ((σ).mat^l) *ᵥ v₂, ?_, ?_, ?_⟩
    · simpa only [ResetBranching.shift,zero_add] using h₁'
    · simpa only [ResetBranching.shift,zero_add] using h₂'
    · change c₁ + (σ).mat^l *ᵥ v₁ - (c₂ + (σ).mat^l *ᵥ v₂) =
        F.mat^l *ᵥ (v₁-v₂) + u
      rw [← F.same_mat a,mulVec_sub,← diff]
      abel

/-- Shifting the second parent by its actual offset places these literal
occurrences at one common endpoint. Both unshifted prefixes are retained. -/
theorem firstExit_common_placement {i : (C).NC} {l : ℕ} {u : L}
    (path : P.FirstExit a i l u) :
    ∃ b : Fin n, ∃ c₁ c₂ : L,
      Below σ l (i.val.val.1,0) (b,c₁) ∧
      Below σ l (i.val.val.2.1,P.offset i.val) (b,c₁) ∧
      Below σ l (i.val.val.2.1,0) (b,c₂) ∧
      c₁-c₂ = u ∧ c₁ = F.mat^l *ᵥ P.offset i.val + c₂ := by
  obtain ⟨b,c₁,c₂,h₁,h₂,diff⟩ := P.firstExit_literal_prefixes a path
  have e := P.exit_identity a path
  rw [← diff] at e
  have placed : c₁ = F.mat^l *ᵥ P.offset i.val + c₂ := (sub_eq_iff_eq_add.mp e)
  have shifted := below_shift (P.offset i.val) h₂
  simp only [ResetBranching.shift,zero_add,F.same_mat a] at shifted
  refine ⟨b,c₁,c₂,h₁,?_,h₂,diff,placed⟩
  rw [placed,add_comm]
  exact shifted

end LatticePool

private theorem tupleMap_comp (E F : Four ℤ) (x : Quad A) :
    integerTupleMap A E (integerTupleMap A F x) = integerTupleMap A (E*F) x := by
  apply ordered_inj A
  rw [← towerMatrixMap_ordered A, ← towerMatrixMap_ordered A, Category.assoc,
    towerMatrix_comp A, towerMatrixMap_ordered A]

/-- One raw placement evaluation, from the original ordered frame.
Its two unshifted prefixes differ by that frame. The ordinary reading
therefore agrees on them, but the difference of the two geometric orders
detects the change of representative at exactly (2t+1). -/
theorem primitive_rectangle_placed_prefix_residual (sc : scalarEndomorphisms A)
    (rank : carrierRank A d ≠ 0)
    {n : ℕ} (F : AdelicSadic.Family n) (a : F.ι) (i : Fin n)
    (hn : 2 ≤ n) (bad : (p : ℤ) ∣ F.mat.det) :
    ∃ (M : ℕ) (U V : ℤ → Four ℤ) (P : LatticePool F)
      (seed : (P.packet a).NC),
      (∃ l u, P.FirstExit a seed l u) ∧
      ∀ t ≥ M, ∀ h z : ℤ, ¬ (p : ℤ) ∣ h-z →
        ∃ (f g : Y t ≅ Y t) (_ : IsMonHom f.hom) (_ : IsMonHom g.hom),
        let E := 1+((p : ℤ)^t) • U h
        let G := 1+((p : ℤ)^t) • V z
        q t ≫ f.hom = towerMatrixMap A E ≫ q t ∧
        q t ≫ g.hom = towerMatrixMap A G ≫ q t ∧
        ∀ l u, P.FirstExit a seed l u →
          ∃ (b : Fin n) (c₁ c₂ : Fin n → ℤ) (eval : (Fin n → ℤ) →+ Quad A),
          let N := t+(t+1)
          let x := matrixPoints A d.basis N (1 : Four O)
          let res := (integerTupleMap A E).comp (integerTupleMap A G) -
            (integerTupleMap A G).comp (integerTupleMap A E)
          Below (F.subst a) l (seed.val.val.1,0) (b,c₁) ∧
          Below (F.subst a) l (seed.val.val.2.1,P.offset seed.val) (b,c₁) ∧
          Below (F.subst a) l (seed.val.val.2.1,0) (b,c₂) ∧
          c₁-c₂ = u ∧ c₁ = F.mat^l *ᵥ P.offset seed.val + c₂ ∧
          eval c₁ - eval c₂ = x ∧ Q N (eval c₁) = Q N (eval c₂) ∧
          Q N (res (eval c₁)) - Q N (res (eval c₂)) =
            Q N (integerTupleMap A (E*G) x) - Q N (integerTupleMap A (G*E) x) ∧
          Q N (res (eval c₁)) ≠ Q N (res (eval c₂)) := by
  classical
  obtain ⟨M,U,V,maps⟩ := primitive_rectangle_marked_orders A d sc rank
  obtain ⟨v,s,c,b,times,weights,_,overlap,prim,scale,read⟩ := carrier_seed F a i A d hn bad
  obtain ⟨P,_,cover⟩ := lattice_pool F hn i {v}
  have ne : v ≠ 0 := by
    obtain ⟨j,h⟩ := prim
    intro eq
    exact h (by rw [eq, Pi.zero_apply]; exact dvd_zero _)
  let x : P.Node := ⟨_, cover v (Finset.mem_singleton_self _) i i overlap⟩
  have nc : ¬ coincident x.val := fun e => ne (length_faithful F a (v := v) e.2)
  let seed : (P.packet a).NC := ⟨x,(P.nc a x).mpr nc⟩
  have pos : P.offset seed.val = v := P.offset_eq _ _ rfl
  refine ⟨M,U,V,P,seed,P.has_exit a hn seed,?_⟩
  intro t ht h z differ
  obtain ⟨f,g,hf,hg,ef,eg,_,separate⟩ := maps t ht h z differ
  refine ⟨f,g,hf,hg,ef,eg,?_⟩
  dsimp only
  intro l u path
  obtain ⟨label,c₁,c₂,left,placed,right,delta,atPos⟩ := P.firstExit_common_placement a path
  let N := t+(t+1)
  let eval := (reverseOrbit A d.basis H 0).comp
    (weights N • positionPhase A d d.basis (F.subst a) b s c 0 0 (n*times N+l))
  have step : eval (F.mat^l *ᵥ v) = matrixPoints A d.basis N (1 : Four O) := by
    have e := exit_pullback F a A d s c scale 0 (times N) b (weights N) l d.basis v
    change weights N • positionPhase A d d.basis (F.subst a) b s c 0 0
      (n*times N+l) (- -(F.mat^l *ᵥ v)) = _ at e
    rw [neg_neg, (read N 0 d.basis).1] at e
    change reverseOrbit A d.basis H 0
      (weights N • positionPhase A d d.basis (F.subst a) b s c 0 0
        (n*times N+l) (F.mat^l *ᵥ v)) = _
    rw [e, back_forward, pow_zero, one_nsmul]
    funext j
    change (d.basis j).val N = (Tate.synth d.basis ((1 : Four O) j)).val N
    apply congrArg (fun u : Integral A p => u.val N)
    apply d.basis.repr.injective
    ext k
    rw [synth_row, Module.Basis.repr_self]
    simp [Matrix.one_apply,Finsupp.single_apply]
  have difference : eval c₁ - eval c₂ = matrixPoints A d.basis N (1 : Four O) := by
    rw [← map_sub,delta,P.exit_identity a path,pos,step]
  refine ⟨label,c₁,c₂,eval,left,placed,right,delta,atPos,difference,?_,?_,?_⟩
  · apply sub_eq_zero.mp
    rw [← map_sub,difference]
    exact (project_zero A d.basis H N _).mpr (markedFrame_mem A d N)
  · rw [← map_sub,← map_sub,difference,AddMonoidHom.sub_apply,
      AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,tupleMap_comp,tupleMap_comp,map_sub]
  · intro eq
    have e := sub_eq_zero.mpr eq
    rw [← map_sub,← map_sub,difference,AddMonoidHom.sub_apply,
      AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,tupleMap_comp,tupleMap_comp,map_sub] at e
    exact separate (sub_eq_zero.mp e)


open PisotSpec.TileChains

section OrderedWord
variable {n : ℕ}

private def orderedLinear (D : Fin n → Four ℤ) (w : List (Fin n)) : Four ℤ :=
  (w.map D).sum

private def placedLinear (D : Fin n → Four ℤ) (z : Fin n → ℤ) : Four ℤ :=
  ∑ a, z a • D a

private theorem placedLinear_add (D : Fin n → Four ℤ) (x y : Fin n → ℤ) :
    placedLinear D (x+y) = placedLinear D x + placedLinear D y := by
  simp only [placedLinear, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem placedLinear_single (D : Fin n → Four ℤ) (a : Fin n) :
    placedLinear D (Pi.single a 1) = D a := by
  classical
  unfold placedLinear
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ ne
    simp [Pi.single_eq_of_ne ne]
  · simp

private theorem placedLinear_ab (D : Fin n → Four ℤ) (w : List (Fin n)) :
    placedLinear D (ab w) = orderedLinear D w := by
  induction w with
  | nil => simp [placedLinear, orderedLinear, ab_nil]
  | cons a w ih => rw [ab_cons,placedLinear_add,placedLinear_single,ih]; rfl

private def orderedQuadratic (D : Fin n → Four ℤ) : List (Fin n) → Four ℤ
  | [] => 0
  | a::w => D a * orderedLinear D w + orderedQuadratic D w

private theorem orderedLinear_append (D : Fin n → Four ℤ) (u v : List (Fin n)) :
    orderedLinear D (u++v) = orderedLinear D u + orderedLinear D v := by
  simp [orderedLinear, List.sum_append]

private theorem orderedQuadratic_append (D : Fin n → Four ℤ) (u v : List (Fin n)) :
    orderedQuadratic D (u++v) = orderedQuadratic D u + orderedQuadratic D v +
      orderedLinear D u * orderedLinear D v := by
  induction u with
  | nil => simp [orderedQuadratic,orderedLinear]
  | cons a u ih =>
    simp only [List.cons_append,orderedQuadratic,orderedLinear_append,ih]
    change _ = _ + (D a + orderedLinear D u) * orderedLinear D v
    simp only [mul_add,add_mul]
    abel

/-- The ordered quadratic coefficient as an additive evaluation of the
signed Laurent chain on the actual placed tiles. -/
noncomputable def orderedPlacedCoefficient (D : Fin n → Four ℤ) :
    (Fin n → Lau n) →+ Four ℤ where
  toFun X := ∑ a, Finsupp.linearCombination ℤ (fun z => placedLinear D z * D a) (X a).coeff
  map_zero' := by simp
  map_add' x y := by simp [Pi.add_apply,AddMonoidAlgebra.coeff_add,Finset.sum_add_distrib]

private theorem orderedPlacedCoefficient_tile (D : Fin n → Four ℤ) (a : Fin n) (z : Fin n → ℤ) :
    orderedPlacedCoefficient D (Pi.single a (mon z)) = placedLinear D z * D a := by
  classical
  unfold orderedPlacedCoefficient
  change (∑ b, Finsupp.linearCombination ℤ (fun z => placedLinear D z * D b)
    ((Pi.single a (mon z) : Fin n → Lau n) b).coeff) = _
  rw [Finset.sum_eq_single a]
  · simp [mon, AddMonoidAlgebra.coeff_single]
  · intro b _ ne
    simp [Pi.single_eq_of_ne ne]
  · simp

private theorem orderedPlacedCoefficient_chain (D : Fin n → Four ℤ)
    (w : List (Fin n)) (z : Fin n → ℤ) :
    orderedPlacedCoefficient D (chain w z) =
      orderedQuadratic D w + placedLinear D z * orderedLinear D w := by
  induction w generalizing z with
  | nil => simp [chain,orderedQuadratic,orderedLinear]
  | cons a w ih =>
    rw [chain, map_add, orderedPlacedCoefficient_tile, ih, placedLinear_add, placedLinear_single]
    change _ = _ + placedLinear D z * (D a + orderedLinear D w)
    rw [add_mul,mul_add,orderedQuadratic]
    abel

/-- The order exchange uses signed Laurent multiplicities at a common
basepoint. It retains the ordered term in characteristic two. -/
theorem orderedPlacedCoefficient_exchange (D : Fin n → Four ℤ)
    (W y : List (Fin n)) (z : Fin n → ℤ) :
    orderedPlacedCoefficient D (chain (W++y) z - chain (y++W) z) =
      placedLinear D (ab W) * placedLinear D (ab y) -
        placedLinear D (ab y) * placedLinear D (ab W) := by
  simp only [map_sub,orderedPlacedCoefficient_chain,orderedQuadratic_append,
    orderedLinear_append,placedLinear_ab,mul_add]
  abel

private def orderedMatrices (s : ℤ) (D : Fin n → Four ℤ) (w : List (Fin n)) : Four ℤ :=
  (w.map fun a => 1+s • D a).prod

private theorem orderedMatrices_expansion (s : ℤ) (D : Fin n → Four ℤ) (w : List (Fin n)) :
    ∃ C : Four ℤ, orderedMatrices s D w =
      1 + s • orderedLinear D w + s^2 • orderedQuadratic D w + s^3 • C := by
  induction w with
  | nil => exact ⟨0,by simp [orderedMatrices,orderedLinear,orderedQuadratic]⟩
  | cons a w ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨C+D a*orderedQuadratic D w+s • (D a*C),?_⟩
    change (1+s • D a)*orderedMatrices s D w =
      1+s • (D a+orderedLinear D w) +
      s^2 • (D a*orderedLinear D w+orderedQuadratic D w) + _
    rw [hC]
    simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
      smul_add,smul_smul,pow_succ,pow_zero,one_mul]
    abel

private def orderedGeometry {B : ClosedVariety} (f : Fin n → (B ⟶ B)) :
    List (Fin n) → (B ⟶ B)
  | [] => 𝟙 B
  | a::w => orderedGeometry f w ≫ f a

private theorem orderedGeometry_diagram (t : ℕ) (s : ℤ) (D : Fin n → Four ℤ)
    (f : Fin n → (Y t ⟶ Y t))
    (diag : ∀ a, q t ≫ f a = towerMatrixMap A (1+s • D a) ≫ q t)
    (w : List (Fin n)) :
    q t ≫ orderedGeometry f w = towerMatrixMap A (orderedMatrices s D w) ≫ q t := by
  induction w with
  | nil => simp [orderedGeometry,orderedMatrices,towerMatrix_id]
  | cons a w ih =>
    rw [orderedGeometry,← Category.assoc,ih,Category.assoc,diag a,←Category.assoc,towerMatrix_comp]
    rfl

/-- A single letter rule at depth (t) gives actual word composites.
On a balanced placed difference their signed reads on the same marked
frame at depth (2t+1) are given by the placed quadratic coefficient. -/
theorem ordered_geometry_balanced_markedFrame (t : ℕ) (ht : 0 < t)
    (D : Fin n → Four ℤ) (u v : List (Fin n)) (base : Fin n → ℤ) (balanced : ab u = ab v) :
    ∃ f : Fin n → (Y t ⟶ Y t), (∀ a, IsMonHom (f a)) ∧
      (∀ a, q t ≫ f a = towerMatrixMap A (1+((p : ℤ)^t) • D a) ≫ q t) ∧
      (∀ w, q t ≫ orderedGeometry f w = towerMatrixMap A (orderedMatrices ((p : ℤ)^t) D w) ≫ q t) ∧
      let N := t+(t+1)
      let x := matrixPoints A d.basis N (1 : Four O)
      integerTupleMap A (orderedMatrices ((p : ℤ)^t) D u) x -
        integerTupleMap A (orderedMatrices ((p : ℤ)^t) D v) x =
      matrixPoints A d.basis 1 (castM (orderedPlacedCoefficient D (chain u base - chain v base))) := by
  classical
  let s := (p : ℤ)^t
  have geom (a : Fin n) : ∃ f : Y t ⟶ Y t, IsMonHom f ∧
      q t ≫ f = towerMatrixMap A (1+s • D a) ≫ q t := by
    apply towerMatrixMap_descends
    intro x hx
    have kill := orbit_killed A d.basis H t x hx
    have read : integerTupleMap A (1+s • D a) x = x + (p^t) • integerTupleMap A (D a) x := by
      funext j
      have one : ∑ k, (1 : Four ℤ) j k • x k = x j := by
        simp [Matrix.one_apply,ite_smul]
      change (∑ k, ((1 : Four ℤ) j k + s * D a j k) • x k) =
        x j + (p^t) • ∑ k, D a j k • x k
      simp only [add_smul, Finset.sum_add_distrib,one,mul_smul]
      rw [← Finset.smul_sum]
      have es : s = ((p^t : ℕ) : ℤ) := by simp [s]
      rw [es,natCast_zsmul]
    rw [read,← map_nsmul,kill,map_zero,add_zero]
    exact hx
  choose f hf diag using geom
  refine ⟨f,hf,diag,orderedGeometry_diagram A d t s D f diag,?_⟩
  intro N x
  obtain ⟨Cu,eu⟩ := orderedMatrices_expansion s D u
  obtain ⟨Cv,ev'⟩ := orderedMatrices_expansion s D v
  have same : orderedLinear D u = orderedLinear D v := by rw [← placedLinear_ab, ← placedLinear_ab, balanced]
  let C := orderedPlacedCoefficient D (chain u base - chain v base)
  have c : C = orderedQuadratic D u - orderedQuadratic D v := by
    unfold C
    rw [map_sub,orderedPlacedCoefficient_chain,orderedPlacedCoefficient_chain,same,
      add_sub_add_right_eq_sub]
  have e : orderedMatrices s D u - orderedMatrices s D v = s^2 • C + s^3 • (Cu-Cv) := by
    rw [eu,ev',same,c,smul_sub,smul_sub]
    abel
  simp only [x,matrix_on_markedFrame A d]
  change pointsHom A d.basis N (castM (orderedMatrices s D u)) -
      pointsHom A d.basis N (castM (orderedMatrices s D v)) = _
  rw [← map_sub,← map_sub,e,map_add]
  have square (Z : Four ℤ) : castM (s^2 • Z) = (p : O)^(t+t) • castM Z := by
    ext i j
    change (((s^2 * Z i j : ℤ)) : O) = (p : O)^(t+t) * (Z i j : O)
    simp [s, pow_add,pow_two,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  have cube (Z : Four ℤ) : castM (s^3 • Z) = (p : O)^N • ((p : O)^(t+t+t-N) • castM Z) := by
    rw [smul_smul,← pow_add,Nat.add_sub_of_le (show N ≤ t+t+t by dsimp [N]; omega)]
    ext i j
    change (((s^3 * Z i j : ℤ)) : O) = (p : O)^(t+t+t) * (Z i j : O)
    simp [s, pow_add,pow_succ,Int.cast_mul,Int.cast_pow,Int.cast_natCast,mul_assoc]
  rw [square,cube]
  change matrixPoints A d.basis N ((p : O)^(t+t) • castM C + (p : O)^N • _) = _
  rw [markedFrame_modulus A d]
  have shifted := shift_points A d.basis (castM C) 1 (t+t)
  rw [show t+t+1 = N by dsimp [N]; omega] at shifted
  exact shifted


private theorem stationary_word (F : AdelicSadic.Family n) (a : F.ι) (i : Fin n) (d : ℕ) :
    (F.block (List.replicate d a)).img i = (F.subst a).iter d i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change ((F.block (List.replicate d a)).img i).flatMap (F.subst a).img =
      (F.subst a).iter (d+1) i
    rw [ih]
    rfl

private theorem word_slice_count {W : List (Fin n)} {r s : ℕ} (rs : r ≤ s) :
    ab ((W.take s).drop r) = cut W s - cut W r := by
  have e : W.take s = W.take r ++ (W.take s).drop r := by
    conv_lhs => rw [← List.take_append_drop r (W.take s)]
    rw [List.take_take,min_eq_left rs]
  unfold cut
  conv_rhs => enter [1,1]; rw [e]
  rw [ab_append]
  abel

include d in
/-- The stationary decoder supplies the actual equal-letter return in a
single supertile. Its return word and the whole word have independent
integer counts, with the common nonunit power retained. -/
theorem rectangle_stationary_return_words (F : AdelicSadic.Family n)
    (a : F.ι) (i : Fin n) (hn : 2 ≤ n) (bad : (p : ℤ) ∣ F.mat.det) :
    ∃ (m : ℕ) (r s : Fin ((F.subst a).iter m i).length) (v : Fin n → ℤ),
      r.val < s.val ∧ ((F.subst a).iter m i)[r.val] = ((F.subst a).iter m i)[s.val] ∧
      (∃ j, j ≠ i ∧ v j ≠ 0) ∧
      let W := (F.subst a).iter m i
      let y := (W.take s.val).drop r.val
      ab W = F.mat^m *ᵥ Pi.single i 1 ∧ ab y = F.mat^m *ᵥ v := by
  classical
  obtain ⟨m,dec⟩ := stationary_factorization F a i hn
  obtain ⟨s₀,c,_,placed⟩ := dec p bad
  let w := List.replicate m a
  obtain ⟨b,pair,t,B,_,actual,decode⟩ := placed w (by simp [w])
  obtain ⟨v,hv⟩ := actual
  have inside := placed_inside F a i w pair v hv
  have live := ((decode 1).2 A d 0 d.basis).1
  have nonzero : Q 0 (strand A d.basis 1) ≠ 0 := by
    intro z
    have ord := frame_diagonal_order A d 0 0
    rw [zero_add,z,addOrderOf_zero,pow_one] at ord
    exact (Fact.out : p.Prime).ne_one ord.symm
  have return_ne :
      cut ((F.block w).img i) pair.val.1.val - cut ((F.block w).img i) pair.val.2.val ≠ 0 := by
    intro e
    apply nonzero
    rw [← live]
    change B 1 • positionPhase A d d.basis (F.subst a) b s₀ c 0 0 (n*t 1+w.length)
      (cut ((F.block w).img i) pair.val.1.val - cut ((F.block w).img i) pair.val.2.val) = 0
    rw [e,map_zero,smul_zero]
  have vne : v ≠ 0 := by
    intro z
    exact return_ne (by rw [hv,z,mulVec_zero])
  have independent : ∃ j, j ≠ i ∧ v j ≠ 0 := by
    by_contra! dep
    have vec : v = (v i) • (Pi.single i 1 : Fin n → ℤ) := by
      ext j
      by_cases h : j = i
      · subst j; simp
      · simp [dep j h, Pi.single_eq_of_ne h]
    have nz : v i ≠ 0 := fun z => vne (by rw [vec,z,zero_smul])
    have len : observedLength F.ell v = (v i : ℝ) * F.ell i := by
      conv_lhs => rw [vec]
      unfold observedLength
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ h
        simp [Pi.single_eq_of_ne h]
      · simp
    have hpos := (F.lengths a).1 i
    obtain ⟨lo,hi⟩ := inside
    rw [len] at hi
    rw [len] at lo
    · exact False.elim (by
        rcases lt_or_gt_of_ne nz with neg | pos
        · have z : (v i : ℝ) ≤ -1 := by exact_mod_cast (show v i ≤ -1 by omega)
          nlinarith [mul_le_mul_of_nonneg_right z hpos.le]
        · have z : (1 : ℝ) ≤ v i := by exact_mod_cast (show 1 ≤ v i by omega)
          nlinarith [mul_le_mul_of_nonneg_right z hpos.le])
  have eW : (F.block w).img i = (F.subst a).iter m i := stationary_word F a i m
  let W := (F.subst a).iter m i
  let j₀ : ℕ := pair.val.1.val
  let k₀ : ℕ := pair.val.2.val
  have hj : j₀ < ((F.block w).img i).length := pair.val.1.isLt
  have hk : k₀ < ((F.block w).img i).length := pair.val.2.isLt
  let j : Fin W.length := ⟨j₀,by simpa only [W,← eW] using hj⟩
  let k : Fin W.length := ⟨k₀,by simpa only [W,← eW] using hk⟩
  have sameOpt : ((F.block w).img i)[j₀]? = ((F.block w).img i)[k₀]? := by
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk]
    exact congrArg some pair.property
  rw [eW] at sameOpt
  have same : W[j.val] = W[k.val] := by
    exact Option.some.inj (by
      have hj' : j₀ < ((F.subst a).iter m i).length := j.isLt
      have hk' : k₀ < ((F.subst a).iter m i).length := k.isLt
      rw [List.getElem?_eq_getElem hj',List.getElem?_eq_getElem hk'] at sameOpt
      exact sameOpt)
  change cut ((F.block w).img i) j₀ - cut ((F.block w).img i) k₀ = F.mat^w.length *ᵥ v at hv
  rw [eW,show w.length = m from List.length_replicate] at hv
  have distinct : j.val ≠ k.val := by
    intro e
    apply return_ne
    change cut ((F.block w).img i) j₀ - cut ((F.block w).img i) k₀ = 0
    rw [show j₀ = k₀ from e,sub_self]
  have whole : ab W = F.mat^m *ᵥ Pi.single i 1 := by
    have e := ab_flatMap_iter (F.subst a) m [i]
    simpa only [W,List.flatMap_cons,List.flatMap_nil,List.append_nil,ab_cons,ab_nil,add_zero,F.same_mat a]
      using e
  rcases lt_or_gt_of_ne distinct with less | more
  · refine ⟨m,j,k,-v,less,same,?_,whole,?_⟩
    · obtain ⟨j,hj,nz⟩ := independent
      exact ⟨j,hj,neg_ne_zero.mpr nz⟩
    · rw [word_slice_count less.le,mulVec_neg,← hv]
      change cut W k.val - cut W j.val = -(cut W j.val - cut W k.val)
      abel
  · exact ⟨m,k,j,v,more,same.symm,independent,whole,
      (word_slice_count more.le).trans hv⟩


private theorem orderedMatrices_classTwo (s : ℤ) (D : Fin n → Four ℤ)
    (triple : ∀ a b c, D a * D b * D c = 0) (w : List (Fin n)) :
    orderedMatrices s D w = 1+s • orderedLinear D w+s^2 • orderedQuadratic D w := by
  have killedLinear (a b : Fin n) (w : List (Fin n)) : D a * D b * orderedLinear D w = 0 := by
    induction w with
    | nil => simp [orderedLinear]
    | cons c w ih =>
      change D a * D b * (D c + orderedLinear D w) = 0
      rw [mul_add,triple,ih,add_zero]
  have killed (a : Fin n) (w : List (Fin n)) : D a * orderedQuadratic D w = 0 := by
    induction w with
    | nil => simp [orderedQuadratic]
    | cons b w ih => rw [orderedQuadratic,mul_add,← mul_assoc,killedLinear,ih,add_zero]
  induction w with
  | nil => simp [orderedMatrices, orderedLinear, orderedQuadratic]
  | cons a w ih =>
    change (1+s • D a)*orderedMatrices s D w =
      1+s • (D a + orderedLinear D w)+s^2 • (D a*orderedLinear D w+orderedQuadratic D w)
    rw [ih]
    simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
      smul_add,smul_smul,killed,smul_zero,add_zero,pow_two]
    abel

/-- Refinement reads the same letter rule on the same signed support.
The two transported Parikh columns enter in their original order. -/
theorem orderedPlacedCoefficient_refine_exchange (D : Fin n → Four ℤ)
    (σ : Subst n) (k : ℕ) (W y : List (Fin n)) (base : Fin n → ℤ) :
    orderedPlacedCoefficient D (infl σ k (chain (W++y) base - chain (y++W) base)) =
      placedLinear D (σ.mat^k *ᵥ ab W) * placedLinear D (σ.mat^k *ᵥ ab y) -
        placedLinear D (σ.mat^k *ᵥ ab y) * placedLinear D (σ.mat^k *ᵥ ab W) := by
  rw [infl_sub,infl_chain,infl_chain,List.flatMap_append,List.flatMap_append,
    orderedPlacedCoefficient_exchange,ab_flatMap_iter,ab_flatMap_iter]

private theorem pairedLetter_mul (U V Z : Four ℤ) (hU : U*U = 0) (hV : V*V = 0)
    (uv : U*V = Z) (vu : V*U = 0) (a b c d : ℤ) :
    (a • U + b • V) * (c • U + d • V) = (a*d) • Z := by
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hU,hV,uv,vu,
    smul_zero,zero_add,add_zero]
  rw [mul_comm]

private theorem pairedLetter_triple (U V Z : Four ℤ) (hU : U*U = 0) (hV : V*V = 0)
    (uv : U*V = Z) (vu : V*U = 0) (zu : Z*U = 0) (zv : Z*V = 0)
    (a b c d e f : ℤ) :
    (a • U + b • V) * (c • U + d • V) * (e • U + f • V) = 0 := by
  rw [pairedLetter_mul U V Z hU hV uv vu]
  simp only [mul_add,Matrix.smul_mul,Matrix.mul_smul,zu,zv,smul_zero,add_zero]

private theorem placedLinear_compColumns (α β : (Fin n → ℤ) →+ ℤ) (U V : Four ℤ)
    (x : Fin n → ℤ) :
    placedLinear (fun i => α (Pi.single i 1) • U + β (Pi.single i 1) • V) x =
      α x • U + β x • V := by
  classical
  have basis : (∑ i : Fin n, x i • (Pi.single i 1 : Fin n → ℤ)) = x := by
    ext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      simp [Pi.single_eq_of_ne ne.symm]
    · simp
  have read (f : (Fin n → ℤ) →+ ℤ) : f x = ∑ i, x i • f (Pi.single i 1) := by
    conv_lhs => rw [← basis]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul]
  rw [read α,read β,Finset.sum_smul,Finset.sum_smul]
  simp only [placedLinear,smul_add,Finset.sum_add_distrib,smul_smul]
  congr 1

private theorem stationary_return_dual_rows {F : AdelicSadic.Family n} {i : Fin n}
    {m : ℕ} {W y : List (Fin n)} {v : Fin n → ℤ} (j : Fin n) (ji : j ≠ i) (vj : v j ≠ 0)
    (hW : ab W = F.mat^m *ᵥ Pi.single i 1) (hy : ab y = F.mat^m *ᵥ v) :
    ∃ (α β : (Fin n → ℤ) →+ ℤ) (δ : ℤ), δ ≠ 0 ∧
      α (ab W) = δ ∧ β (ab W) = 0 ∧ α (ab y) = 0 ∧ β (ab y) = δ := by
  let B := F.mat^m
  let g (k : Fin n) : (Fin n → ℤ) →+ ℤ :=
    { toFun := fun z => (B.adjugate *ᵥ z) k
      map_zero' := by rw [mulVec_zero]; rfl
      map_add' := fun x y => by rw [mulVec_add]; rfl }
  let α := (v j) • g i - (v i) • g j
  let δ := B.det * v j
  have dNZ : B.det ≠ 0 := by
    dsimp [B]; rw [det_pow]; exact pow_ne_zero _ F.nonsingular
  have one (z : Fin n → ℤ) : B.adjugate *ᵥ (B *ᵥ z) = B.det • z := by
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  refine ⟨α,g j,δ,mul_ne_zero dNZ vj,?_⟩
  change ((v j) * (B.adjugate *ᵥ ab W) i - (v i) * (B.adjugate *ᵥ ab W) j = δ) ∧
    (B.adjugate *ᵥ ab W) j = 0 ∧
    ((v j) * (B.adjugate *ᵥ ab y) i - (v i) * (B.adjugate *ᵥ ab y) j = 0) ∧
    (B.adjugate *ᵥ ab y) j = δ
  change ab W = B *ᵥ Pi.single i 1 at hW
  change ab y = B *ᵥ v at hy
  rw [hW,hy,one,one]
  simp only [Pi.smul_apply,Pi.single_eq_same,Pi.single_eq_of_ne ji,smul_eq_mul,mul_one,mul_zero,sub_zero]
  dsimp [δ]
  constructor
  · ring
  constructor
  · trivial
  constructor
  · ring
  · trivial

private theorem integral_period_avoiding {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (det : B.det ≠ 0) (c : ℤ) (nz : c ≠ 0) :
    ∃ ℓp : ℕ, ℓp.Prime ∧ (c : ZMod ℓp) ≠ 0 ∧
      ∃ L : ℕ, 0 < L ∧ ∀ j : ℕ, (Int.castRingHom (ZMod ℓp)).mapMatrix (B^(L*j)) = 1 := by
  classical
  obtain ⟨ℓp,large,prime⟩ := Nat.exists_infinite_primes (max B.det.natAbs c.natAbs + 1)
  let : Fact ℓp.Prime := ⟨prime⟩
  have reduceNZ (x : ℤ) (hx : x ≠ 0) (lt : x.natAbs < ℓp) : (x : ZMod ℓp) ≠ 0 := by
    intro z
    have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z
    have dv' : ℓp ∣ x.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr dv
    exact lt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) dv')
  let π := Int.castRingHom (ZMod ℓp)
  let Bq := π.mapMatrix B
  have unit : IsUnit Bq := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    change IsUnit (π.mapMatrix B).det
    rw [← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr (reduceNZ B.det det (by omega))
  obtain ⟨E,eE⟩ := unit
  let L := orderOf E
  let : Finite (Matrix (Fin n) (Fin n) (ZMod ℓp))ˣ :=
    Finite.of_injective Units.val Units.val_injective
  refine ⟨ℓp,prime,reduceNZ c nz (by omega),L,orderOf_pos E,fun j => ?_⟩
  rw [map_pow,show π.mapMatrix B = (↑E : Matrix (Fin n) (Fin n) (ZMod ℓp)) from eE.symm]
  rw [← Units.val_pow_eq_pow_val,pow_mul,pow_orderOf_eq_one,one_pow,Units.val_one]

/-- One fixed pair of integral reads detects the transported ordered
difference on arbitrarily late refinements. The auxiliary modulus is
used only for integer nonvanishing, not for the tower precision. -/
theorem orderedExchange_periodic_detection {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (det : B.det ≠ 0) (α β : (Fin n → ℤ) →+ ℤ) (v w : Fin n → ℤ)
    (nz : α v*β w - α w*β v ≠ 0) :
    ∃ L : ℕ, 0 < L ∧ ∀ j : ℕ,
      α (B^(L*j) *ᵥ v)*β (B^(L*j) *ᵥ w) - α (B^(L*j) *ᵥ w)*β (B^(L*j) *ᵥ v) ≠ 0 := by
  classical
  let c := α v*β w - α w*β v
  obtain ⟨ℓp,prime,nonzero,L,Lpos,period⟩ := integral_period_avoiding B det c nz
  let π := Int.castRingHom (ZMod ℓp)
  refine ⟨L,Lpos,fun j zero => ?_⟩
  have pow : π.mapMatrix (B^(L*j)) = 1 := period j
  have read (f : (Fin n → ℤ) →+ ℤ) (x : Fin n → ℤ) :
      (f (B^(L*j) *ᵥ x) : ZMod ℓp) = f x := by
    have each (i : Fin n) : (ℓp : ℤ) ∣ (B^(L*j) *ᵥ x) i - x i := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub,sub_eq_zero]
      have ex := RingHom.map_mulVec π (B^(L*j)) x i
      change π ((B^(L*j) *ᵥ x) i) =
        (π.mapMatrix (B^(L*j)) *ᵥ fun k => π (x k)) i at ex
      rw [pow,one_mulVec] at ex
      exact ex
    choose z hz using each
    have e : B^(L*j) *ᵥ x - x = (ℓp : ℤ) • z := funext hz
    have e' := congrArg f e
    rw [map_sub,map_zsmul] at e'
    have mod := congrArg π e'
    rw [map_sub,zsmul_eq_mul,map_mul] at mod
    change (f (B^(L*j) *ᵥ x) : ZMod ℓp) - f x = ((ℓp : ℤ) : ZMod ℓp) * f z at mod
    simpa only [Int.cast_natCast,ZMod.natCast_self,zero_mul,sub_eq_zero] using mod
  have eq := congrArg π zero
  rw [map_sub,map_mul,map_mul,map_zero] at eq
  change (α (B^(L*j) *ᵥ v) : ZMod ℓp) * β (B^(L*j) *ᵥ w) -
    (α (B^(L*j) *ᵥ w) : ZMod ℓp) * β (B^(L*j) *ᵥ v) = 0 at eq
  rw [read α v,read β w,read α w,read β v] at eq
  apply nonzero
  push_cast [c]
  exact eq
/-- The actual equal-label return supplies both word sums. One geometric
letter rule reads the signed chain and all of its refinements. At every
nonzero refined coefficient its valuation gives the exact read depth. -/
theorem primitive_stationary_ordered_exchange_data {n : ℕ}
    (F : AdelicSadic.Family n) (a : F.ι) (i : Fin n) (hn : 2 ≤ n)
    (bad : (p : ℤ) ∣ F.mat.det) (rank : carrierRank A d ≠ 0) :
    ∃ (m : ℕ) (r s : Fin ((F.subst a).iter m i).length)
      (D : Fin n → Four ℤ) (Z : Four ℤ) (c : ℕ → ℤ) (M : ℕ),
      r.val < s.val ∧ ((F.subst a).iter m i)[r.val] = ((F.subst a).iter m i)[s.val] ∧
      (∀ a b c, D a * D b * D c = 0) ∧
      (∀ w, ∃ z : ℤ, orderedQuadratic D w = z • Z) ∧
      (∃ hZ : Z*Z = 0, ∀ t ≥ M, ∀ h : ℕ, ∀ z : ℤ,
        MatrixAutoAt A d (t+h) (squareZeroShear (((p : ℤ)^t)*z) Z hZ) ↔ (p : ℤ)^h ∣ z) ∧ c 0 ≠ 0 ∧ (∃ L : ℕ, 0 < L ∧ ∀ j : ℕ, c (L*j) ≠ 0) ∧
      let σ := F.subst a
      let W := σ.iter m i
      let y := (W.take s.val).drop r.val
      let X := chain (W++y) 0 - chain (y++W) 0
      bd X = 0 ∧ Slow σ F.ell X ∧
      (∀ k, orderedPlacedCoefficient D (infl σ k X) = c k • Z) ∧
      ∀ t ≥ M, ∃ f : Fin n → (Y t ⟶ Y t), (∀ a', IsMonHom (f a')) ∧
        (∀ w, q t ≫ orderedGeometry f w =
          towerMatrixMap A (orderedMatrices ((p : ℤ)^t) D w) ≫ q t) ∧
        ∀ k, c k ≠ 0 →
          let h := padicValInt p (c k)
          let N := (t+t)+(h+1)
          let x := matrixPoints A d.basis N (1 : Four O)
          let L := (W++y).flatMap (σ.iter k)
          let R := (y++W).flatMap (σ.iter k)
          Q N (integerTupleMap A (orderedMatrices ((p : ℤ)^t) D L) x) ≠
            Q N (integerTupleMap A (orderedMatrices ((p : ℤ)^t) D R) x) := by
  classical
  obtain ⟨m,r,s,v,rs,label,⟨j,ji,vj⟩,hW,hy⟩ :=
    rectangle_stationary_return_words A d F a i hn bad
  let σ := F.subst a
  let W := σ.iter m i
  let y := (W.take s.val).drop r.val
  let X := chain (W++y) 0 - chain (y++W) 0
  obtain ⟨α,β,δ,hδ,αW,βW,αy,βy⟩ := stationary_return_dual_rows (F := F) j ji vj hW hy
  obtain ⟨M,U,V,Z,hZ,hU,hV,uv,vu,zu,zv,detect⟩ :=
    primitive_ordered_rectangle_datum A d rank
  let D (a' : Fin n) := α (Pi.single a' 1) • U + β (Pi.single a' 1) • V
  have triple (a' b' c' : Fin n) : D a' * D b' * D c' = 0 :=
    pairedLetter_triple U V Z hU hV uv vu zu zv _ _ _ _ _ _
  have any (w : List (Fin n)) : ∃ z : ℤ, orderedQuadratic D w = z • Z := by
    induction w with
    | nil => exact ⟨0,by simp [orderedQuadratic]⟩
    | cons a w ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨α (Pi.single a 1)*β (ab w)+z,?_⟩
      rw [orderedQuadratic,← placedLinear_ab]
      simp only [D,placedLinear_compColumns,pairedLetter_mul U V Z hU hV uv vu,hz,add_smul]
  let c (k : ℕ) := α (σ.mat^k *ᵥ ab W) * β (σ.mat^k *ᵥ ab y) -
    α (σ.mat^k *ᵥ ab y) * β (σ.mat^k *ᵥ ab W)
  have c0 : c 0 ≠ 0 := by
    dsimp only [c]
    rw [pow_zero,one_mulVec,one_mulVec,αW,βW,αy,βy,zero_mul,sub_zero]
    exact mul_ne_zero hδ hδ
  have balanced : ab (W++y) = ab (y++W) := by rw [ab_append,ab_append,add_comm]
  have closed : bd X = 0 := by rw [show X = _ - _ from rfl,bd_sub,bd_chain,bd_chain,balanced,sub_self]
  have read (k : ℕ) : orderedPlacedCoefficient D (infl σ k X) = c k • Z := by
    unfold X
    rw [orderedPlacedCoefficient_refine_exchange]
    simp only [D,placedLinear_compColumns,pairedLetter_mul U V Z hU hV uv vu]
    rw [← sub_smul]
  have pisot : IsPisotPoly σ.mat.charpoly F.beta := by rw [show σ.mat = F.mat from F.same_mat a]; exact F.pisot
  have faithful := NonunitReturnSeparation.faithful_of_det pisot (F.lengths a)
    (by rw [show σ.mat = F.mat from F.same_mat a]; exact F.nonsingular)
  have initial : α (ab W)*β (ab y) - α (ab y)*β (ab W) ≠ 0 := by
    simpa only [c,pow_zero,one_mulVec] using c0
  have periods := orderedExchange_periodic_detection σ.mat
    (by rw [show σ.mat = F.mat from F.same_mat a]; exact F.nonsingular) α β (ab W) (ab y) initial
  refine ⟨m,r,s,D,Z,c,max M 1,rs,label,triple,any,⟨hZ,fun t ht => detect t ((le_max_left _ _).trans ht)⟩,c0,periods,closed,
    PisotSpec.NoRealTrap.every_closed_slow pisot (PisotSpec.NoRealTrap.onlyLength_of_det pisot (F.lengths a) (by rw [show σ.mat = F.mat from F.same_mat a]; exact F.nonsingular)) (F.lengths a) X closed,read,?_⟩
  intro t ht
  have t0 : 0 < t := (le_max_right M 1).trans ht
  obtain ⟨f,hf,_,diag,_⟩ := ordered_geometry_balanced_markedFrame A d t t0 D (W++y) (y++W) 0 balanced
  refine ⟨f,hf,diag,?_⟩
  intro k ck
  let L := (W++y).flatMap (σ.iter k)
  let R := (y++W).flatMap (σ.iter k)
  let h := padicValInt p (c k)
  let N := (t+t)+(h+1)
  let x := matrixPoints A d.basis N (1 : Four O)
  let z := squareZeroShear (((p : ℤ)^(t+t))*c k) Z hZ
  have quad : orderedQuadratic D L - orderedQuadratic D R = c k • Z := by
    have e := read k
    unfold X at e
    rw [infl_sub,infl_chain,infl_chain] at e
    change orderedPlacedCoefficient D (chain L _ - chain R _) = _ at e
    simpa only [map_sub,orderedPlacedCoefficient_chain,mulVec_zero,placedLinear,Pi.zero_apply,
      zero_smul,Finset.sum_const_zero,zero_mul,add_zero] using e
  have mats : orderedMatrices ((p : ℤ)^t) D L - orderedMatrices ((p : ℤ)^t) D R =
      (↑z : Four ℤ)-1 := by
    have linear : orderedLinear D L = orderedLinear D R := by
      rw [← placedLinear_ab,← placedLinear_ab]
      dsimp [L,R]
      rw [ab_flatMap_iter,ab_flatMap_iter,balanced]
    rw [orderedMatrices_classTwo _ D triple,orderedMatrices_classTwo _ D triple,linear,
      add_sub_add_left_eq_sub,← smul_sub,quad,smul_smul,← pow_mul]
    change (((p : ℤ)^(t*2))*c k) • Z = 1+(((p : ℤ)^(t+t))*c k) • Z-1
    rw [show t*2 = t+t by omega,add_sub_cancel_left]
  change Q N (integerTupleMap A (orderedMatrices ((p : ℤ)^t) D L) x) ≠
    Q N (integerTupleMap A (orderedMatrices ((p : ℤ)^t) D R) x)
  intro eq
  rw [matrix_on_markedFrame A d,matrix_on_markedFrame A d,← sub_eq_zero] at eq
  change Q N (pointsHom A d.basis N (castM (orderedMatrices ((p : ℤ)^t) D L))) -
    Q N (pointsHom A d.basis N (castM (orderedMatrices ((p : ℤ)^t) D R))) = 0 at eq
  rw [← map_sub,← map_sub,← map_sub,mats,map_sub,map_one,map_sub,map_sub] at eq
  change Q N (matrixPoints A d.basis N (castM ↑z)) - Q N (matrixPoints A d.basis N 1) = 0 at eq
  rw [(project_zero A d.basis H _ _).mpr (markedFrame_mem A d N),sub_zero] at eq
  have e := (matrixAutoAt_iff_markedFrame A d N z).mpr (by
    rw [matrix_on_markedFrame A d]; exact eq)
  have dv := (detect (t+t) (by omega) (h+1) (c k)).mp e
  exact ((padicValInt_dvd_iff (h+1) (c k)).mp dv).elim ck (fun hh => Nat.not_succ_le_self _ hh)

theorem primitive_stationary_ordered_exchange {n : ℕ}
    (F : AdelicSadic.Family n) (a : F.ι) (i : Fin n) (hn : 2 ≤ n)
    (bad : (p : ℤ) ∣ F.mat.det) (rank : carrierRank A d ≠ 0) :
    ∃ (m : ℕ) (r s : Fin ((F.subst a).iter m i).length)
      (D : Fin n → Four ℤ) (Z : Four ℤ) (c : ℕ → ℤ) (M : ℕ),
      r.val < s.val ∧ ((F.subst a).iter m i)[r.val] = ((F.subst a).iter m i)[s.val] ∧
      c 0 ≠ 0 ∧ (∃ L : ℕ, 0 < L ∧ ∀ j : ℕ, c (L*j) ≠ 0) ∧
      let σ := F.subst a
      let W := σ.iter m i
      let y := (W.take s.val).drop r.val
      let X := chain (W++y) 0 - chain (y++W) 0
      bd X = 0 ∧ Slow σ F.ell X ∧
      (∀ k, orderedPlacedCoefficient D (infl σ k X) = c k • Z) ∧
      ∀ t ≥ M, ∃ f : Fin n → (Y t ⟶ Y t), (∀ a', IsMonHom (f a')) ∧
        (∀ w, q t ≫ orderedGeometry f w =
          towerMatrixMap A (orderedMatrices ((p : ℤ)^t) D w) ≫ q t) ∧
        ∀ k, c k ≠ 0 →
          let h := padicValInt p (c k)
          let N := (t+t)+(h+1)
          let x := matrixPoints A d.basis N (1 : Four O)
          let L := (W++y).flatMap (σ.iter k)
          let R := (y++W).flatMap (σ.iter k)
          Q N (integerTupleMap A (orderedMatrices ((p : ℤ)^t) D L) x) ≠
            Q N (integerTupleMap A (orderedMatrices ((p : ℤ)^t) D R) x) := by
  obtain ⟨m,r,s,D,Z,c,M,rs,label,_,_,_,rest⟩ :=
    primitive_stationary_ordered_exchange_data A d F a i hn bad rank
  exact ⟨m,r,s,D,Z,c,M,rs,label,rest⟩



end OrderedWord

private theorem towerMatrix_power (E : Four ℤ) (k : ℕ) :
    (towerMatrixMap A E)^k = towerMatrixMap A ((k : ℤ) • E) := by
  apply (sourceCoords A (totalObject A)).injective
  rw [coords_power]
  simp only [towerMatrixMap,Equiv.apply_symm_apply]
  funext i
  change k • (∑ j, E i j • sourceCoords A (totalObject A) (𝟙 _) j) =
    ∑ j, ((k : ℤ)*E i j) • sourceCoords A (totalObject A) (𝟙 _) j
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_smul,natCast_zsmul]

private def returnSandwich (m j : ℕ) (f : Y m ⟶ Y m) : Y (m+j) ⟶ Y (m+j) :=
  backward A d m j ≫ f ≫ matchedForward A d m j

private instance returnSandwich_hom (m j : ℕ) (f : Y m ⟶ Y m) [IsMonHom f] :
    IsMonHom (returnSandwich A d m j f) := by
  unfold returnSandwich
  infer_instance

private theorem returnSandwich_diagram (m j : ℕ) (f : Y m ⟶ Y m) [IsMonHom f]
    (E : Four ℤ) (ef : q m ≫ f = towerMatrixMap A E ≫ q m) :
    q (m+j) ≫ returnSandwich A d m j f =
      towerMatrixMap A ((↑(p^j : ℕ) : ℤ) • E) ≫ q (m+j) := by
  unfold returnSandwich
  rw [← Category.assoc,backward_eval,MonObj.pow_comp,← Category.assoc,ef,
    Category.assoc,matchedForward_factor,← MonObj.pow_comp,towerMatrix_power]

private theorem returnSandwich_read (m j : ℕ) (f : Y m ⟶ Y m) [IsMonHom f]
    (E : Four ℤ) (ef : q m ≫ f = towerMatrixMap A E ≫ q m) (v : Quad A) :
    quotientReading A d (returnSandwich A d m j f) (Q (m+j) v) =
      Q (m+j) (integerTupleMap A E (p^j • v)) := by
  apply (geometricGroupEquiv A d H (m+j)).injective
  apply Additive.toMul.injective
  have exposed := congrArg Additive.toMul
    ((geometricGroupEquiv A d H (m+j)).apply_symm_apply
      (Additive.ofMul ((geometricGroupEquiv A d H (m+j) (Q (m+j) v)).toMul ≫
        returnSandwich A d m j f)))
  change (geometricGroupEquiv A d H (m+j)
      (quotientReading A d (returnSandwich A d m j f) (Q (m+j) v))).toMul = _ at exposed
  rw [exposed]
  change (pointProjection A d H (m+j) v).toMul ≫ _ =
    (pointProjection A d H (m+j) (integerTupleMap A E (p^j • v))).toMul
  rw [point_projection_map,point_projection_map]
  change (orderedPoint A v ≫ q (m+j)) ≫ returnSandwich A d m j f = _
  rw [Category.assoc,returnSandwich_diagram A d m j f E ef,← Category.assoc,towerMatrixMap_ordered]
  congr 2
  have step (i : Index) :
      integerTupleMap A ((↑(p^j : ℕ) : ℤ) • E) v i =
        integerTupleMap A E (p^j • v) i := by
    change (∑ k, ((↑(p^j : ℕ) : ℤ) * E i k) • v k) =
      ∑ k, E i k • (p^j • v k)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul,natCast_zsmul,smul_comm (p^j : ℕ)]
  exact funext step

/-- The two cross-depth factorizations agree after multiplying by the
backward degree only with the same integral matrix. Testing division on
the whole torsion kernel is equivalent to testing the marked frame. -/
theorem scalar_returnSandwich_division (sc : scalarEndomorphisms A) (m j : ℕ)
    (f : Y m ⟶ Y m) [IsMonHom f] (E : Four ℤ)
    (ef : q m ≫ f = towerMatrixMap A E ≫ q m) :
    let N := m+j
    let g := returnSandwich A d m j f
    ((∃ u : Y N ⟶ Y N, IsMonHom u ∧ ((𝟙 (Y N))^(p^j)) ≫ u = g) ↔
      Q N (integerTupleMap A E (matrixPoints A d.basis N 1)) = 0) ∧
    ((∀ x : orbitQuotient A d.basis H N, p^j • x = 0 →
        quotientReading A d g x = 0) ↔
      Q N (integerTupleMap A E (matrixPoints A d.basis N 1)) = 0) := by
  intro N g
  have scaled := returnSandwich_diagram A d m j f E ef
  have liftDiag (u : Y N ⟶ Y N) [IsMonHom u] (B : Four ℤ)
      (bu : q N ≫ u = towerMatrixMap A B ≫ q N) :
      q N ≫ (((𝟙 (Y N))^(p^j)) ≫ u) =
        towerMatrixMap A ((↑(p^j : ℕ) : ℤ) • B) ≫ q N := by
    rw [←Category.assoc, MonObj.comp_pow,Category.comp_id,MonObj.pow_comp,bu,
      ← MonObj.pow_comp,towerMatrix_power]
  have raw : (∃ u : Y N ⟶ Y N, ∃ _ : IsMonHom u, q N ≫ u = towerMatrixMap A E ≫ q N) ↔
      Q N (integerTupleMap A E (matrixPoints A d.basis N 1)) = 0 :=
    (towerMatrixMap_endomorphism_iff_raw A d N E).trans (raw_iff_markedFrame A d N E)
  constructor
  · constructor
    · rintro ⟨u,hu,eq⟩
      let := hu
      obtain ⟨B,_,_,bu,_,_,_⟩ := scalar_endomorphism_cross_precision A d sc N 0 u
      change q N ≫ u = towerMatrixMap A B ≫ q N at bu
      have relation := liftDiag u B bu
      rw [eq,scaled] at relation
      have identity := targetOrder_coefficient_unique A d N _ _ relation.symm
      have eb : E = B := by
        ext i k
        have e := congrFun (congrFun identity i) k
        change (↑(p^j : ℕ) : ℤ)*B i k = (↑(p^j : ℕ) : ℤ)*E i k at e
        exact mul_left_cancel₀ (by exact_mod_cast (pow_ne_zero j (Fact.out : p.Prime).ne_zero)) e.symm
      exact raw.mp ⟨u,hu,by simpa only [eb] using bu⟩
    · intro hit
      obtain ⟨u,hu,bu⟩ := raw.mpr hit
      have : EffectiveEpi (q N).left := quotient_effective A d H N
      have : Epi (q N) := Over.epi_of_epi_left _
      let := hu
      exact ⟨u,hu,(cancel_epi (q N)).mp ((liftDiag u E bu).trans scaled.symm)⟩
  · constructor
    · intro zero
      have divide (k : ℕ) (v : Quad A) : ∃ w : Quad A, p^k • w = v := by
        induction k generalizing v with
        | zero => exact ⟨v,by simp⟩
        | succ k ih =>
          obtain ⟨w,hw⟩ := ih (fun i => d.divide (v i))
          refine ⟨w,?_⟩
          rw [pow_succ,mul_comm,mul_smul,hw]
          exact funext fun i => d.right (v i)
      let x := matrixPoints A d.basis N (1 : Four O)
      obtain ⟨v,e⟩ := divide j x
      have kill : p^j • Q N v = 0 := by
        rw [← map_nsmul,e]
        exact (project_zero A d.basis H N _).mpr (markedFrame_mem A d N)
      have z := zero (Q N v) kill
      rw [returnSandwich_read A d m j f E ef v,e] at z
      exact z
    · intro hit x kill
      obtain ⟨u,hu,bu⟩ := raw.mpr hit
      let := hu
      obtain ⟨v,e⟩ := QuotientAddGroup.mk'_surjective (K N) x
      change Q N v = x at e
      rw [← e,← map_nsmul] at kill
      rw [← e,returnSandwich_read A d m j f E ef]
      have kill' := congrArg (geometricGroupEquiv A d H N) kill
      rw [map_zero] at kill'
      have h := congrArg (fun z => z ≫ u) (congrArg Additive.toMul kill')
      change (pointProjection A d H N (p^j • v)).toMul ≫ u =
        (1 : closedOrigin ⟶ Y N) ≫ u at h
      rw [point_projection_map,MonObj.one_comp,Category.assoc,bu, ← Category.assoc] at h
      change (orderedPoint A (p^j • v) ≫ towerMatrixMap A E) ≫ q N = 1 at h
      rw [towerMatrixMap_ordered] at h
      apply (geometricGroupEquiv A d H N).injective
      apply Additive.toMul.injective
      change (pointProjection A d H N (integerTupleMap A E (p^j • v))).toMul = _
      rw [point_projection_map, map_zero]
      exact h


section OrderedRecut

variable {n : ℕ}

private theorem orderedQuadratic_mul_word (D : Fin n → Four ℤ)
    (triple : ∀ a b c, D a * D b * D c = 0) (u v : List (Fin n)) :
    orderedQuadratic D u * orderedLinear D v = 0 ∧
      orderedQuadratic D u * orderedQuadratic D v = 0 := by
  have letter (b : Fin n) : orderedQuadratic D u * D b = 0 := by
    induction u with
    | nil => simp [orderedQuadratic]
    | cons a u ih =>
      rw [orderedQuadratic, add_mul, ih, add_zero]
      have vanish (w : List (Fin n)) : D a * orderedLinear D w * D b = 0 := by
        induction w with
        | nil => simp [orderedLinear]
        | cons c w ih =>
          change D a * (D c + orderedLinear D w) * D b = 0
          rw [mul_add,add_mul,triple,ih,add_zero]
      exact vanish u
  constructor
  · induction v with
    | nil => simp [orderedLinear]
    | cons b v ih =>
      change orderedQuadratic D u * (D b + orderedLinear D v) = 0
      rw [mul_add,letter,ih,add_zero]
  · induction v with
    | nil => simp [orderedQuadratic]
    | cons b v ih =>
      rw [orderedQuadratic, mul_add, ← mul_assoc, letter, zero_mul, ih, zero_add]

private def orderedRelativeMatrix (t : ℕ) (D : Fin n → Four ℤ)
    (u v : List (Fin n)) : Four ℤ :=
  1 + ((p : ℤ)^t)^2 • (orderedQuadratic D u - orderedQuadratic D v)

omit [Fact p.Prime] in
private theorem orderedRelativeMatrix_word (t : ℕ) (D : Fin n → Four ℤ)
    (triple : ∀ a b c, D a * D b * D c = 0) (u v : List (Fin n)) (eq : ab u = ab v) :
    orderedRelativeMatrix (p := p) t D u v * orderedMatrices ((p : ℤ)^t) D v =
      orderedMatrices ((p : ℤ)^t) D u := by
  have lin : orderedLinear D u = orderedLinear D v :=
    (placedLinear_ab D u).symm.trans (eq ▸ placedLinear_ab D v)
  obtain ⟨ul,uq⟩ := orderedQuadratic_mul_word D triple u v
  obtain ⟨vl,vq⟩ := orderedQuadratic_mul_word D triple v v
  rw [orderedMatrices_classTwo _ D triple,orderedMatrices_classTwo _ D triple,lin]
  simp only [orderedRelativeMatrix,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,mul_one,sub_mul,ul,uq,vl,vq,sub_self,smul_zero,add_zero,smul_sub]
  abel

private theorem orderedRelative_geometry (t : ℕ) (D : Fin n → Four ℤ)
    (triple : ∀ a b c, D a * D b * D c = 0)
    (f : Fin n → (Y t ⟶ Y t))
    (diag : ∀ w, q t ≫ orderedGeometry f w =
      towerMatrixMap A (orderedMatrices ((p : ℤ)^t) D w) ≫ q t)
    (u v : List (Fin n)) (same : ab u = ab v) :
    ∃ g : Y t ⟶ Y t, IsMonHom g ∧
      q t ≫ g = towerMatrixMap A (orderedRelativeMatrix (p := p) t D u v) ≫ q t ∧
      orderedGeometry f v ≫ g = orderedGeometry f u := by
  let E := orderedRelativeMatrix (p := p) t D u v
  have raw : (∃ B C : Four O, B ∈ integralWords A d.basis H ∧
      E.map (Int.castRingHom O) = B + (p : O)^t • C) := by
    refine ⟨1,(p : O)^t • castM (orderedQuadratic D u-orderedQuadratic D v),?_,?_⟩
    · exact Submodule.subset_span ⟨1,map_one ((integralDual d.basis (action A)).comp (H).subtype)⟩
    · change castM _ = _
      unfold E orderedRelativeMatrix
      rw [map_add,map_one,smul_smul]
      congr 1
      ext i j
      change (((((p : ℤ)^t)^2) * (orderedQuadratic D u - orderedQuadratic D v) i j : ℤ) : O) =
        ((p : O)^t*(p : O)^t) * ((orderedQuadratic D u - orderedQuadratic D v) i j : O)
      simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,pow_two]
  obtain ⟨g,hg,eg⟩ := (towerMatrixMap_endomorphism_iff_raw A d t E).mpr raw
  have : EffectiveEpi (q t).left := quotient_effective A d H t
  have : Epi (q t) := Over.epi_of_epi_left _
  refine ⟨g,hg,eg,(cancel_epi (q t)).mp ?_⟩
  rw [← Category.assoc,diag v,Category.assoc,eg,← Category.assoc,towerMatrix_comp,
    orderedRelativeMatrix_word t D triple u v same,diag u]

omit [Fact p.Prime] in
private theorem orderedRelativeMatrix_split (t : ℕ) (D : Fin n → Four ℤ)
    (triple : ∀ a b c, D a * D b * D c = 0)
    (u₁ v₁ u₂ v₂ : List (Fin n)) (pre : ab u₁ = ab v₁) (post : ab u₂ = ab v₂) :
    orderedRelativeMatrix (p := p) t D u₂ v₂ * orderedRelativeMatrix (p := p) t D u₁ v₁ =
      orderedRelativeMatrix (p := p) t D (u₁++u₂) (v₁++v₂) := by
  have preL : orderedLinear D u₁ = orderedLinear D v₁ := by
    rw [← placedLinear_ab,← placedLinear_ab,pre]
  have postL : orderedLinear D u₂ = orderedLinear D v₂ := by
    rw [← placedLinear_ab,← placedLinear_ab,post]
  unfold orderedRelativeMatrix
  rw [orderedQuadratic_append,orderedQuadratic_append,preL,postL,add_sub_add_right_eq_sub]
  have chop : orderedQuadratic D u₁ + orderedQuadratic D u₂ -
      (orderedQuadratic D v₁ + orderedQuadratic D v₂) =
      (orderedQuadratic D u₁ - orderedQuadratic D v₁) +
      (orderedQuadratic D u₂ - orderedQuadratic D v₂) := by abel
  rw [chop]
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,mul_sub,sub_mul,
    (orderedQuadratic_mul_word D triple u₂ u₁).2,(orderedQuadratic_mul_word D triple u₂ v₁).2,
    (orderedQuadratic_mul_word D triple v₂ u₁).2,(orderedQuadratic_mul_word D triple v₂ v₁).2,
    sub_self,smul_zero,add_zero,smul_add]
  abel

omit [Fact p.Prime] in
private theorem orderedRelativeMatrix_recut (t : ℕ) (D : Fin n → Four ℤ)
    (u₁ v₁ u₂ v₂ : List (Fin n)) (pre : ab u₁ = ab v₁) (post : ab u₂ = ab v₂) :
    orderedRelativeMatrix (p := p) t D (u₁++u₂) (v₁++v₂) =
      orderedRelativeMatrix (p := p) t D (u₂++u₁) (v₂++v₁) := by
  have preL : orderedLinear D u₁ = orderedLinear D v₁ := by
    rw [← placedLinear_ab,← placedLinear_ab,pre]
  have postL : orderedLinear D u₂ = orderedLinear D v₂ := by
    rw [← placedLinear_ab,← placedLinear_ab,post]
  unfold orderedRelativeMatrix
  simp only [orderedQuadratic_append,preL,postL,add_sub_add_right_eq_sub]
  congr 2
  abel

omit [Fact p.Prime] in
private theorem orderedRelativeMatrix_run (t : ℕ) (D : Fin n → Four ℤ)
    (u v w : List (Fin n)) (pre : ab u = ab v) :
    orderedRelativeMatrix (p := p) t D (u++w) (v++w) =
      orderedRelativeMatrix (p := p) t D u v := by
  have preL : orderedLinear D u = orderedLinear D v := by
    rw [← placedLinear_ab,← placedLinear_ab,pre]
  simp only [orderedRelativeMatrix,orderedQuadratic_append,preL,add_sub_add_right_eq_sub]

omit [Fact p.Prime] in
private theorem orderedRelativeMatrix_suffix_run (t : ℕ) (D : Fin n → Four ℤ)
    (u v w : List (Fin n)) (post : ab u = ab v) :
    orderedRelativeMatrix (p := p) t D (w++u) (w++v) =
      orderedRelativeMatrix (p := p) t D u v := by
  have postL : orderedLinear D u = orderedLinear D v := by
    rw [← placedLinear_ab,← placedLinear_ab,post]
  unfold orderedRelativeMatrix
  simp only [orderedQuadratic_append,postL,add_sub_add_right_eq_sub]
  rw [add_sub_add_left_eq_sub]

/-- Both balanced cuts use the actual word maps at the same lower depth.
The two relative factors compose to the same map after cyclic recutting,
and the prefix relative map is constant along a common run. The statement
retains the prefix and suffix factors separately for the higher lift test. -/
theorem orderedGeometry_recut_factors (t : ℕ) (D : Fin n → Four ℤ)
    (triple : ∀ a b c, D a * D b * D c = 0)
    (f : Fin n → (Y t ⟶ Y t))
    (diag : ∀ w, q t ≫ orderedGeometry f w =
      towerMatrixMap A (orderedMatrices ((p : ℤ)^t) D w) ≫ q t)
    (u₁ v₁ u₂ v₂ : List (Fin n)) (pre : ab u₁ = ab v₁) (post : ab u₂ = ab v₂) :
    ∃ (g₁ g₂ : Y t ⟶ Y t), IsMonHom g₁ ∧ IsMonHom g₂ ∧
      q t ≫ g₁ = towerMatrixMap A (orderedRelativeMatrix (p := p) t D u₁ v₁) ≫ q t ∧
      q t ≫ g₂ = towerMatrixMap A (orderedRelativeMatrix (p := p) t D u₂ v₂) ≫ q t ∧
      q t ≫ g₁ ≫ g₂ =
        towerMatrixMap A (orderedRelativeMatrix (p := p) t D (u₁++u₂) (v₁++v₂)) ≫ q t ∧
      orderedGeometry f v₁ ≫ g₁ = orderedGeometry f u₁ ∧
      orderedGeometry f v₂ ≫ g₂ = orderedGeometry f u₂ ∧
      orderedGeometry f (v₁++v₂) ≫ g₁ ≫ g₂ = orderedGeometry f (u₁++u₂) ∧
      orderedGeometry f (v₂++v₁) ≫ g₁ ≫ g₂ = orderedGeometry f (u₂++u₁) ∧
      (∀ w, orderedGeometry f (v₁++w) ≫ g₁ = orderedGeometry f (u₁++w)) ∧
      ∀ w, orderedGeometry f (w++v₂) ≫ g₂ = orderedGeometry f (w++u₂) := by
  obtain ⟨g₁,h₁,d₁,e₁⟩ := orderedRelative_geometry A d t D triple f diag u₁ v₁ pre
  obtain ⟨g₂,h₂,d₂,e₂⟩ := orderedRelative_geometry A d t D triple f diag u₂ v₂ post
  have full : q t ≫ g₁ ≫ g₂ =
      towerMatrixMap A (orderedRelativeMatrix (p := p) t D (u₁++u₂) (v₁++v₂)) ≫ q t := by
    rw [← Category.assoc,d₁,Category.assoc,d₂,← Category.assoc,towerMatrix_comp,
      orderedRelativeMatrix_split t D triple u₁ v₁ u₂ v₂ pre post]
  have : EffectiveEpi (q t).left := quotient_effective A d H t
  have : Epi (q t) := Over.epi_of_epi_left _
  have prefixes (u v : List (Fin n)) (same : ab u = ab v) (g : Y t ⟶ Y t)
      (e : q t ≫ g = towerMatrixMap A (orderedRelativeMatrix (p := p) t D u v) ≫ q t) :
      orderedGeometry f v ≫ g = orderedGeometry f u := by
    apply (cancel_epi (q t)).mp
    rw [← Category.assoc,diag v,Category.assoc,e,← Category.assoc,towerMatrix_comp,
      orderedRelativeMatrix_word t D triple u v same,diag u]
  refine ⟨g₁,g₂,h₁,h₂,d₁,d₂,full,e₁,e₂,?_,?_,?_,?_⟩
  · exact prefixes _ _ (by rw [ab_append,ab_append,pre,post]) _ full
  · exact prefixes _ _ (by rw [ab_append,ab_append,pre,post]) _
      (full.trans (by rw [orderedRelativeMatrix_recut t D u₁ v₁ u₂ v₂ pre post]))
  · intro w
    exact prefixes _ _ (by rw [ab_append,ab_append,pre]) _
      (d₁.trans (by rw [orderedRelativeMatrix_run t D u₁ v₁ w pre]))
  · intro w
    exact prefixes _ _ (by rw [ab_append,ab_append,post]) _
      (d₂.trans (by rw [orderedRelativeMatrix_suffix_run t D u₂ v₂ w post]))


private theorem orderedRelative_marked_read (t N : ℕ) (D : Fin n → Four ℤ)
    (triple : ∀ a b c, D a * D b * D c = 0)
    (u v : List (Fin n)) (same : ab u = ab v) :
    let x := matrixPoints A d.basis N (1 : Four O)
    Q N (integerTupleMap A (orderedRelativeMatrix (p := p) t D u v) x) =
      Q N (integerTupleMap A (orderedMatrices ((p : ℤ)^t) D u) x) -
        Q N (integerTupleMap A (orderedMatrices ((p : ℤ)^t) D v) x) := by
  intro x
  have linear : orderedLinear D u = orderedLinear D v := by
    rw [← placedLinear_ab,← placedLinear_ab,same]
  have e : orderedRelativeMatrix (p := p) t D u v =
      1 + (orderedMatrices ((p : ℤ)^t) D u - orderedMatrices ((p : ℤ)^t) D v) := by
    unfold orderedRelativeMatrix
    rw [orderedMatrices_classTwo _ D triple,orderedMatrices_classTwo _ D triple,linear,
      add_sub_add_left_eq_sub,smul_sub]
  simp only [x,matrix_on_markedFrame A d]
  change Q N (pointsHom A d.basis N (castM (orderedRelativeMatrix (p := p) t D u v))) =
    Q N (pointsHom A d.basis N (castM (orderedMatrices ((p : ℤ)^t) D u))) -
      Q N (pointsHom A d.basis N (castM (orderedMatrices ((p : ℤ)^t) D v)))
  rw [e,map_add,map_sub,map_one,map_add,map_sub,map_add,map_sub]
  have hit : Q N (pointsHom A d.basis N 1) = 0 :=
    (project_zero A d.basis H N _).mpr (markedFrame_mem A d N)
  rw [hit,zero_add]

private theorem quotient_word_composition {a b c : ℕ} (f : Y a ⟶ Y b) (g : Y b ⟶ Y c)
    [IsMonHom f] [IsMonHom g] (x : orbitQuotient A d.basis H a) :
    quotientReading A d (f ≫ g) x = quotientReading A d g (quotientReading A d f x) := by
  have read {r s : ℕ} (m : Y r ⟶ Y s) [IsMonHom m]
      (v : orbitQuotient A d.basis H r) :
      (geometricGroupEquiv A d H s (quotientReading A d m v)).toMul =
        (geometricGroupEquiv A d H r v).toMul ≫ m :=
    congrArg Additive.toMul ((geometricGroupEquiv A d H s).apply_symm_apply _)
  apply (geometricGroupEquiv A d H c).injective
  apply Additive.toMul.injective
  rw [read,read,read,Category.assoc]

private theorem no_recut_factor_on_forward_fibre (n j : ℕ) (m : Y n ⟶ Y n) [IsMonHom m]
    (y : orbitQuotient A d.basis H n)
    (zero : quotientReading A d (matchedForward A d n j) y = 0)
    (live : quotientReading A d m y ≠ 0) :
    ¬ ∃ g : Y (n+j) ⟶ Y n, IsMonHom g ∧ matchedForward A d n j ≫ g = m := by
  rintro ⟨g,hg,eg⟩
  let := hg
  have read := quotient_word_composition A d (matchedForward A d n j) g y
  rw [zero,map_zero] at read
  apply live
  apply (geometricGroupEquiv A d H n).injective
  apply Additive.toMul.injective
  have eval (u : Y n ⟶ Y n) [IsMonHom u] :
      (geometricGroupEquiv A d H n (quotientReading A d u y)).toMul =
        (geometricGroupEquiv A d H n y).toMul ≫ u :=
    congrArg Additive.toMul ((geometricGroupEquiv A d H n).apply_symm_apply _)
  exact (eval m).trans ((congrArg ((geometricGroupEquiv A d H n y).toMul ≫ ·) eg.symm).trans
    ((eval (matchedForward A d n j ≫ g)).symm.trans
      (congrArg (fun z => (geometricGroupEquiv A d H n z).toMul) read)))

private def orderedRecutKernelAt (t j : ℕ) (f : Fin n → (Y t ⟶ Y t))
    (u v : List (Fin n)) : Prop :=
    let N := t+j
    ∃ y : orbitQuotient A d.basis H N, p^j • y = 0 ∧ stableProjection A d N y = 0 ∧
      quotientReading A d (matchedForward A d N j) y = 0 ∧
      ∀ a b : ℕ, cut u a = cut v b →
        ∃ (g₁ g₂ : Y t ⟶ Y t) (_ : IsMonHom g₁) (_ : IsMonHom g₂),
        orderedGeometry f (v.take b) ≫ g₁ = orderedGeometry f (u.take a) ∧
        orderedGeometry f (v.drop b) ≫ g₂ = orderedGeometry f (u.drop a) ∧
        orderedGeometry f (v.drop b ++ v.take b) ≫ g₁ ≫ g₂ =
          orderedGeometry f (u.drop a ++ u.take a) ∧
        (∀ w, orderedGeometry f (v.take b ++ w) ≫ g₁ =
          orderedGeometry f (u.take a ++ w)) ∧
        (∀ w, orderedGeometry f (w ++ v.drop b) ≫ g₂ =
          orderedGeometry f (w ++ u.drop a)) ∧
        quotientReading A d (returnSandwich A d t j (g₁ ≫ g₂)) y =
          quotientReading A d (returnSandwich A d t j g₁) y +
          quotientReading A d (returnSandwich A d t j g₂) y ∧
        quotientReading A d (returnSandwich A d t j (g₁ ≫ g₂)) y ≠ 0 ∧
        (¬ ∃ g : Y N ⟶ Y N, IsMonHom g ∧
          ((𝟙 (Y N))^(p^j)) ≫ g = returnSandwich A d t j (g₁ ≫ g₂)) ∧
        ¬ ∃ g : Y (N+j) ⟶ Y N, IsMonHom g ∧
          matchedForward A d N j ≫ g = returnSandwich A d t j (g₁ ≫ g₂)

set_option maxHeartbeats 450000 in
/-- Test the two relative factors of an actual balanced cut at the
same upper target. The marked-frame division point is fixed before
the cut. Its two sandwich readings add, and scalarity rules out division
of their full composite whenever the ordered read on the mark differs. -/
theorem scalar_recut_marked_kernel (sc : scalarEndomorphisms A)
    (t j : ℕ) (D : Fin n → Four ℤ)
    (triple : ∀ a b c, D a * D b * D c = 0)
    (f : Fin n → (Y t ⟶ Y t))
    (diag : ∀ w, q t ≫ orderedGeometry f w =
      towerMatrixMap A (orderedMatrices ((p : ℤ)^t) D w) ≫ q t)
    (u v : List (Fin n)) (balance : ab u = ab v)
    (separate : let N := t+j
      let x := matrixPoints A d.basis N (1 : Four O)
      Q N (integerTupleMap A (orderedMatrices ((p : ℤ)^t) D u) x) ≠
        Q N (integerTupleMap A (orderedMatrices ((p : ℤ)^t) D v) x)) :
    orderedRecutKernelAt A d t j f u v := by
  unfold orderedRecutKernelAt
  intro N
  let x := matrixPoints A d.basis N (1 : Four O)
  have xK : x ∈ K N := markedFrame_mem A d N
  obtain ⟨lift,inLift,hlift⟩ := (depth_drop A d N j x).mp xK
  have x0 : Q N x = 0 := (project_zero A d.basis H N x).mpr xK
  have stable : stableProjection A d N (Q N lift) = 0 :=
    (stable_zero A d lift).mpr ⟨N+j,inLift⟩
  have forwardZero : quotientReading A d (matchedForward A d N j) (Q N lift) = 0 := by
    rw [matchedForward_read,ptStepK_mk]
    exact (project_zero A d.basis H _ _).mpr inLift
  refine ⟨Q N lift,by rw [← map_nsmul,hlift,x0],stable,forwardZero,?_⟩
  intro a b cuts
  have pre : ab (u.take a) = ab (v.take b) := cuts
  have post : ab (u.drop a) = ab (v.drop b) := by
    have e₁ := ab_append (u.take a) (u.drop a)
    have e₂ := ab_append (v.take b) (v.drop b)
    rw [List.take_append_drop, balance] at e₁
    rw [List.take_append_drop] at e₂
    rw [e₂,pre] at e₁
    exact (add_left_cancel e₁).symm
  obtain ⟨g₁,g₂,h₁,h₂,d₁,d₂,full,e₁,e₂,_,recut,run,run'⟩ :=
    orderedGeometry_recut_factors A d t D triple f diag
      (u.take a) (v.take b) (u.drop a) (v.drop b) pre post
  let := h₁
  let := h₂
  rw [List.take_append_drop,List.take_append_drop] at full
  refine ⟨g₁,g₂,h₁,h₂,e₁,e₂,recut,run,run',?_⟩
  let E₁ := orderedRelativeMatrix (p := p) t D (u.take a) (v.take b)
  let E₂ := orderedRelativeMatrix (p := p) t D (u.drop a) (v.drop b)
  let E := orderedRelativeMatrix (p := p) t D u v
  have split : E = E₁ + E₂ - 1 := by
    have preL : orderedLinear D (u.take a) = orderedLinear D (v.take b) := by
      rw [← placedLinear_ab,← placedLinear_ab,pre]
    have postL : orderedLinear D (u.drop a) = orderedLinear D (v.drop b) := by
      rw [← placedLinear_ab,← placedLinear_ab,post]
    conv_lhs => unfold E orderedRelativeMatrix
                rw [← List.take_append_drop a u,← List.take_append_drop b v,
                  orderedQuadratic_append,orderedQuadratic_append,preL,postL,add_sub_add_right_eq_sub]
    dsimp only [E₁,E₂,orderedRelativeMatrix]
    simp only [smul_sub,smul_add]
    abel
  have hE : Q N (integerTupleMap A E x) ≠ 0 := by
    rw [orderedRelative_marked_read A d t N D triple u v balance,sub_ne_zero]
    exact separate
  refine ⟨?_,?_,?_,?_⟩
  · rw [returnSandwich_read A d t j _ _ full lift,
      returnSandwich_read A d t j _ _ d₁ lift,returnSandwich_read A d t j _ _ d₂ lift,hlift]
    change Q N (integerTupleMap A E x) = Q N (integerTupleMap A E₁ x) + Q N (integerTupleMap A E₂ x)
    simp only [x, matrix_on_markedFrame A d,split,map_sub,map_add,map_one]
    change Q N (pointsHom A d.basis N (castM E₁ + castM E₂ - 1)) = _
    rw [map_sub,map_add,map_sub,map_add]
    change _ - Q N x = _
    rw [x0,sub_zero]
    rfl
  · rw [returnSandwich_read A d t j _ _ full lift,hlift]
    exact hE
  · exact fun h => hE ((scalar_returnSandwich_division A d sc t j _ _ full).1.mp h)
  · apply no_recut_factor_on_forward_fibre A d N j _ (Q N lift) forwardZero
    rw [returnSandwich_read A d t j _ _ full lift,hlift]
    exact hE


set_option maxHeartbeats 650000 in
/-- On one stationary signed chain and one letter rule, at each detected
refinement a single point of the actual upper frame part tests all common
cuts. The two relative factors carry the same nondivisible central term
through each recut. -/
theorem primitive_stationary_scalar_recut (sc : scalarEndomorphisms A)
    (F : AdelicSadic.Family n) (a : F.ι) (i : Fin n) (hn : 2 ≤ n)
    (bad : (p : ℤ) ∣ F.mat.det) (rank : carrierRank A d ≠ 0) :
    ∃ (m : ℕ) (r s : Fin ((F.subst a).iter m i).length) (D : Fin n → Four ℤ)
      (c : ℕ → ℤ) (M : ℕ),
      r.val < s.val ∧ ((F.subst a).iter m i)[r.val] = ((F.subst a).iter m i)[s.val] ∧
      c 0 ≠ 0 ∧ (∃ L : ℕ, 0 < L ∧ ∀ k : ℕ, c (L*k) ≠ 0) ∧
      let σ := F.subst a
      let W := σ.iter m i
      let y := (W.take s.val).drop r.val
      let X := chain (W++y) 0 - chain (y++W) 0
      bd X = 0 ∧ Slow σ F.ell X ∧
      ∀ t ≥ M, ∃ f : Fin n → (Y t ⟶ Y t), (∀ a', IsMonHom (f a')) ∧
        (∀ w, q t ≫ orderedGeometry f w =
          towerMatrixMap A (orderedMatrices ((p : ℤ)^t) D w) ≫ q t) ∧
        ∀ k, c k ≠ 0 →
          let j := t + (padicValInt p (c k)+1)
          let L := (W++y).flatMap (σ.iter k)
          let R := (y++W).flatMap (σ.iter k)
          orderedRecutKernelAt A d t j f L R := by
  obtain ⟨m,r,s,D,Z,c,M,rs,label,triple,_,_,c0,periods,closed,slow,_,build⟩ :=
    primitive_stationary_ordered_exchange_data A d F a i hn bad rank
  refine ⟨m,r,s,D,c,M,rs,label,c0,periods,closed,slow,?_⟩
  intro t ht
  obtain ⟨f,hf,diag,read⟩ := build t ht
  refine ⟨f,hf,diag,?_⟩
  intro k ck
  let σ := F.subst a
  let W := σ.iter m i
  let y := (W.take s.val).drop r.val
  let L := (W++y).flatMap (σ.iter k)
  let R := (y++W).flatMap (σ.iter k)
  let j := t + (padicValInt p (c k)+1)
  have eq : ab L = ab R := by
    simp only [L,R,ab_flatMap_iter,ab_append]
    rw [add_comm (ab W) (ab y)]
  have separated := read k ck
  have levels : (t+t)+(padicValInt p (c k)+1) = t+j := by dsimp [j]; omega
  dsimp only at separated
  rw [levels] at separated
  exact scalar_recut_marked_kernel A d sc t j D triple f diag L R eq separated


section LocalInterval

/-- The literal block between two indexed vertices of the same word. -/
def orderedInterval (w : List (Fin n)) (a b : ℕ) : List (Fin n) :=
  (w.take b).drop a

private theorem interval_prefix (w : List (Fin n)) {a b : ℕ} (le : a ≤ b) :
    w.take a ++ orderedInterval w a b = w.take b := by
  have h := List.take_append_drop a (w.take b)
  rwa [List.take_take, min_eq_left le] at h

private theorem interval_count (w : List (Fin n)) {a b : ℕ} (le : a ≤ b) :
    ab (orderedInterval w a b) = cut w b - cut w a :=
  word_slice_count le

private theorem interval_balanced (u v : List (Fin n)) {a b a' b' : ℕ}
    (le : a ≤ b) (le' : a' ≤ b') (left : cut u a = cut v a') (right : cut u b = cut v b') :
    ab (orderedInterval u a b) = ab (orderedInterval v a' b') := by
  rw [interval_count u le,interval_count v le',left,right]

private theorem orderedQuadratic_balanced_append (D : Fin n → Four ℤ)
    (u₁ u₂ v₁ v₂ : List (Fin n)) (a : ab u₁ = ab v₁) (b : ab u₂ = ab v₂) :
    orderedQuadratic D (u₁++u₂) - orderedQuadratic D (v₁++v₂) =
      orderedQuadratic D u₁ - orderedQuadratic D v₁ +
        (orderedQuadratic D u₂ - orderedQuadratic D v₂) := by
  have ha : orderedLinear D u₁ = orderedLinear D v₁ := by rw [← placedLinear_ab,← placedLinear_ab,a]
  have hb : orderedLinear D u₂ = orderedLinear D v₂ := by rw [← placedLinear_ab,← placedLinear_ab,b]
  rw [orderedQuadratic_append,orderedQuadratic_append,ha,hb,add_sub_add_right_eq_sub]
  abel

omit [Fact p.Prime] in
/-- Subtracting prefix coefficients at common vertices gives exactly the
ordered read of the intervening placed block, with the common left
translation included. -/
theorem localized_ordered_prefix (D : Fin n → Four ℤ) (u v : List (Fin n))
    {a b a' b' : ℕ} (le : a ≤ b) (le' : a' ≤ b')
        (base : Fin n → ℤ) :
    orderedPlacedCoefficient D (chain (u.take b) base - chain (v.take b') base) -
      orderedPlacedCoefficient D (chain (u.take a) base - chain (v.take a') base) =
    orderedPlacedCoefficient D (chain (orderedInterval u a b) (base+cut u a) -
      chain (orderedInterval v a' b') (base+cut v a')) := by
  have hu := interval_prefix u le
  have hv := interval_prefix v le'
  conv_lhs =>
    enter [1,2]
    rw [← hu,← hv,chain_append,chain_append]
  simp only [map_sub,map_add,cut]
  abel

private theorem interval_append (w : List (Fin n)) {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    orderedInterval w a b ++ orderedInterval w b c = orderedInterval w a c := by
  apply List.append_cancel_left (as := w.take a)
  rw [← List.append_assoc,interval_prefix w ab,interval_prefix w bc,interval_prefix w (ab.trans bc)]

omit [Fact p.Prime] in
/-- Adjacent localized reads add, with no extra term at the middle cut. -/
theorem localized_ordered_adjacent (D : Fin n → Four ℤ) (u v : List (Fin n))
    {a b c a' b' c' : ℕ} (ab : a ≤ b) (bc : b ≤ c) (ab' : a' ≤ b') (bc' : b' ≤ c')
    (left : cut u a = cut v a') (middle : cut u b = cut v b') (right : cut u c = cut v c') :
    orderedQuadratic D (orderedInterval u a c) - orderedQuadratic D (orderedInterval v a' c') =
      (orderedQuadratic D (orderedInterval u a b) - orderedQuadratic D (orderedInterval v a' b')) +
        (orderedQuadratic D (orderedInterval u b c) - orderedQuadratic D (orderedInterval v b' c')) := by
  rw [← interval_append u ab bc,← interval_append v ab' bc']
  exact orderedQuadratic_balanced_append D _ _ _ _
    (interval_balanced u v ab ab' left middle) (interval_balanced u v bc bc' middle right)

omit [Fact p.Prime] in
/-- A shared placed tile contributes zero to the localized interval. -/
theorem localized_ordered_shared_tile (D : Fin n → Four ℤ) (u v : List (Fin n))
    {a a' : ℕ} (hu : a < u.length) (hv : a' < v.length)
    (label : u[a] = v[a'])
    (place : cut u a = cut v a') (base : Fin n → ℤ) :
    orderedPlacedCoefficient D
      (chain (orderedInterval u a (a+1)) (base+cut u a) -
        chain (orderedInterval v a' (a'+1)) (base+cut v a')) = 0 := by
  have single (w : List (Fin n)) (idx : ℕ) (hi : idx < w.length) :
      orderedInterval w idx (idx+1) = [w[idx]] := by
    unfold orderedInterval
    rw [List.take_succ_eq_append_getElem hi]
    calc
      _ = (w.take idx ++ [w[idx]]).drop (w.take idx).length := by rw [List.length_take_of_le hi.le]
      _ = _ := List.drop_left
  rw [single u a hu,single v a' hv,label,place,sub_self,map_zero]

omit [Fact p.Prime] in
private theorem orderedRelativeInterval_word (t : ℕ) (D : Fin n → Four ℤ)
    (triple : ∀ a b c, D a * D b * D c = 0)
    (u v : List (Fin n)) {a b a' b' : ℕ} (le : a ≤ b) (le' : a' ≤ b')
    (left : cut u a = cut v a') (right : cut u b = cut v b') :
    orderedRelativeMatrix (p := p) t D (orderedInterval u a b) (orderedInterval v a' b') *
      orderedRelativeMatrix (p := p) t D (u.take a) (v.take a') =
    orderedRelativeMatrix (p := p) t D (u.take b) (v.take b') := by
  have := orderedRelativeMatrix_split (p := p) t D triple (u.take a) (v.take a')
    (orderedInterval u a b) (orderedInterval v a' b') left
    (interval_balanced u v le le' left right)
  simpa only [interval_prefix u le,interval_prefix v le'] using this

private theorem orderedRelative_marked_prefix_sub (t N : ℕ) (D : Fin n → Four ℤ)
    (u v : List (Fin n)) {a b a' b' : ℕ} (le : a ≤ b) (le' : a' ≤ b')
    (left : cut u a = cut v a') (right : cut u b = cut v b') :
    let x := matrixPoints A d.basis N (1 : Four O)
    Q N (integerTupleMap A (orderedRelativeMatrix (p := p) t D (u.take b) (v.take b')) x) -
      Q N (integerTupleMap A (orderedRelativeMatrix (p := p) t D (u.take a) (v.take a')) x) =
    Q N (integerTupleMap A
      (orderedRelativeMatrix (p := p) t D (orderedInterval u a b) (orderedInterval v a' b')) x) := by
  intro x
  have e : orderedRelativeMatrix (p := p) t D (u.take b) (v.take b') -
      orderedRelativeMatrix (p := p) t D (u.take a) (v.take a') =
      orderedRelativeMatrix (p := p) t D (orderedInterval u a b) (orderedInterval v a' b') - 1 := by
    have h := orderedQuadratic_balanced_append D (u.take a) (orderedInterval u a b)
      (v.take a') (orderedInterval v a' b') left (interval_balanced u v le le' left right)
    rw [interval_prefix u le,interval_prefix v le'] at h
    simp only [orderedRelativeMatrix,h,smul_add]
    abel
  simp only [x, matrix_on_markedFrame A d]
  change Q N (pointsHom A d.basis N _) - Q N (pointsHom A d.basis N _) = Q N (pointsHom A d.basis N _)
  rw [← map_sub, ← map_sub, ← map_sub, e, map_sub, map_one, map_sub, map_sub]
  have base : Q N (pointsHom A d.basis N 1) = 0 :=
    (project_zero A d.basis H N _).mpr (markedFrame_mem A d N)
  rw [base,sub_zero]

/-- The relative prefix maps at the two cuts differ by the actual local
return at depth (t). Scalarity tests division of that local return on
the original upper kernel, using the difference of the two prefix
readings at the same marked frame. -/
theorem scalar_localized_ordered_cut (sc : scalarEndomorphisms A) (t j : ℕ)
    (D : Fin n → Four ℤ) (triple : ∀ a b c, D a * D b * D c = 0)
    (f : Fin n → (Y t ⟶ Y t))
    (diag : ∀ w, q t ≫ orderedGeometry f w =
      towerMatrixMap A (orderedMatrices ((p : ℤ)^t) D w) ≫ q t)
    (u v : List (Fin n)) {a b a' b' : ℕ} (le : a ≤ b) (le' : a' ≤ b')
    (left : cut u a = cut v a') (right : cut u b = cut v b') :
    let N := t+j
    let x := matrixPoints A d.basis N (1 : Four O)
    let ρ := fun a a' => Q N (integerTupleMap A
      (orderedRelativeMatrix (p := p) t D (u.take a) (v.take a')) x)
    ∃ (g₀ g₁ gI : Y t ⟶ Y t) (_ : IsMonHom g₀) (_ : IsMonHom g₁) (_ : IsMonHom gI),
      orderedGeometry f (v.take a') ≫ g₀ = orderedGeometry f (u.take a) ∧
      orderedGeometry f (v.take b') ≫ g₁ = orderedGeometry f (u.take b) ∧
      orderedGeometry f (orderedInterval v a' b') ≫ gI =
        orderedGeometry f (orderedInterval u a b) ∧
      g₀ ≫ gI = g₁ ∧
      ((∃ G : Y N ⟶ Y N, IsMonHom G ∧
          ((𝟙 (Y N))^(p^j)) ≫ G = returnSandwich A d t j gI) ↔ ρ b b' = ρ a a') := by
  intro N x ρ
  obtain ⟨g₀,h₀,e₀,l₀⟩ := orderedRelative_geometry A d t D triple f diag (u.take a) (v.take a') left
  obtain ⟨g₁,h₁,e₁,l₁⟩ := orderedRelative_geometry A d t D triple f diag (u.take b) (v.take b') right
  obtain ⟨gI,hI,eI,lI⟩ := orderedRelative_geometry A d t D triple f diag
    (orderedInterval u a b) (orderedInterval v a' b') (interval_balanced u v le le' left right)
  let := hI
  have : EffectiveEpi (q t).left := quotient_effective A d H t
  have : Epi (q t) := Over.epi_of_epi_left _
  refine ⟨g₀,g₁,gI,h₀,h₁,hI,l₀,l₁,lI,?_,?_⟩
  · apply (cancel_epi (q t)).mp
    rw [← Category.assoc,e₀,Category.assoc,eI,← Category.assoc,towerMatrix_comp,
      orderedRelativeInterval_word t D triple u v le le' left right,e₁]
  · rw [(scalar_returnSandwich_division A d sc t j gI _ eI).1]
    have difference := orderedRelative_marked_prefix_sub A d t N D u v le le' left right
    change ρ b b' - ρ a a' = _ at difference
    rw [← difference,sub_eq_zero]


private theorem prefix_inflated (σ : Subst n) (k : ℕ) (w : List (Fin n)) (a : ℕ) :
    (w.flatMap (σ.iter k)).take (((w.take a).flatMap (σ.iter k)).length) =
      (w.take a).flatMap (σ.iter k) := by
  have split := congrArg (fun z : List (Fin n) => z.flatMap (σ.iter k)) (List.take_append_drop a w)
  rw [List.flatMap_append] at split
  rw [← split,List.take_left]

private theorem cut_inflated (σ : Subst n) (k : ℕ) (w : List (Fin n)) (a : ℕ) :
    cut (w.flatMap (σ.iter k)) (((w.take a).flatMap (σ.iter k)).length) =
      σ.mat^k *ᵥ cut w a := by
  unfold cut
  rw [prefix_inflated,ab_flatMap_iter]

private theorem interval_inflated (σ : Subst n) (k : ℕ) (w : List (Fin n))
    {a b : ℕ} (le : a ≤ b) :
    orderedInterval (w.flatMap (σ.iter k)) (((w.take a).flatMap (σ.iter k)).length)
      (((w.take b).flatMap (σ.iter k)).length) =
        (orderedInterval w a b).flatMap (σ.iter k) := by
  unfold orderedInterval at ⊢
  rw [prefix_inflated]
  have split := congrArg (fun z : List (Fin n) => z.flatMap (σ.iter k)) (interval_prefix w le)
  rw [List.flatMap_append] at split
  rw [← split,List.drop_left]
  rfl

private theorem orderedLinear_flatMap (D : Fin n → Four ℤ) (img : Fin n → List (Fin n))
    (u : List (Fin n)) :
    orderedLinear D (u.flatMap img) = orderedLinear (fun a => orderedLinear D (img a)) u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.flatMap_cons,orderedLinear_append,ih]
    rfl

private theorem orderedQuadratic_flatMap (D : Fin n → Four ℤ)
    (img : Fin n → List (Fin n)) (w : List (Fin n)) :
    orderedQuadratic D (w.flatMap img) =
      orderedLinear (fun a => orderedQuadratic D (img a)) w +
        orderedQuadratic (fun a => orderedLinear D (img a)) w := by
  induction w with
  | nil => simp [orderedQuadratic,orderedLinear]
  | cons a w ih =>
    rw [List.flatMap_cons,orderedQuadratic_append,ih,orderedLinear_flatMap]
    change _ = (orderedQuadratic D (img a) + orderedLinear (fun a => orderedQuadratic D (img a)) w) +
      (orderedLinear D (img a) * orderedLinear (fun a => orderedLinear D (img a)) w +
        orderedQuadratic (fun a => orderedLinear D (img a)) w)
    abel

omit [Fact p.Prime] in
/-- The two levels are compared above the same parent interval. Each
child interval is the literal inflation of that interval, and the
letter-internal quadratic terms cancel by the original balanced counts. -/
theorem localized_ordered_refine (D : Fin n → Four ℤ) (σ : Subst n) (k : ℕ)
    (u v : List (Fin n)) {a b a' b' : ℕ} (le : a ≤ b) (le' : a' ≤ b')
    (left : cut u a = cut v a') (right : cut u b = cut v b') :
    let U := u.flatMap (σ.iter k)
    let V := v.flatMap (σ.iter k)
    let i := ((u.take a).flatMap (σ.iter k)).length
    let j := ((u.take b).flatMap (σ.iter k)).length
    let i' := ((v.take a').flatMap (σ.iter k)).length
    let j' := ((v.take b').flatMap (σ.iter k)).length
    cut U i = cut V i' ∧ cut U j = cut V j' ∧
    orderedQuadratic D (orderedInterval U i j) - orderedQuadratic D (orderedInterval V i' j') =
      orderedQuadratic (fun a => orderedLinear D (σ.iter k a)) (orderedInterval u a b) -
        orderedQuadratic (fun a => orderedLinear D (σ.iter k a)) (orderedInterval v a' b') := by
  intro U V i j i' j'
  refine ⟨?_,?_,?_⟩
  · exact (cut_inflated σ k u a).trans (by rw [left,←cut_inflated σ k v a'])
  · exact (cut_inflated σ k u b).trans (by rw [right,←cut_inflated σ k v b'])
  · dsimp only [U,V,i,j,i',j']
    rw [interval_inflated σ k u le,interval_inflated σ k v le',
      orderedQuadratic_flatMap,orderedQuadratic_flatMap,
      ← placedLinear_ab,← placedLinear_ab,interval_balanced u v le le' left right,
      add_sub_add_left_eq_sub]


open PisotSpec.SignedBlockBudget

/-- An indexed descendant of a specified occurrence is an occurrence
of the literal refinement, including the inflated basepoint. -/
theorem literal_descendant_index {σ : Subst n} (k : ℕ) (w : List (Fin n))
    (a : Fin w.length) (base : Fin n → ℤ) (P : Tile n)
    (descendant : Below σ k (w[a.val],base+cut w a.val) P) :
    ∃ b : Fin (w.flatMap (σ.iter k)).length,
      P = ((w.flatMap (σ.iter k))[b.val],σ.mat^k *ᵥ base + cut (w.flatMap (σ.iter k)) b.val) := by
  obtain ⟨b,hb,placed⟩ := descendant
  have bound : st σ k w a.val + b < (w.flatMap (σ.iter k)).length := by
    have e := st_mono σ k w (show a.val+1 ≤ w.length from a.isLt)
    rw [st_step σ k w a.val a.isLt, show st σ k w w.length =
      (w.flatMap (σ.iter k)).length by simp [st]] at e
    exact (Nat.add_lt_add_left hb _).trans_le e
  let idx : Fin (w.flatMap (σ.iter k)).length := ⟨st σ k w a.val+b,bound⟩
  have take := takeAt σ k w a.val a.isLt b hb.le
  have next := takeAt σ k w a.val a.isLt (b+1) hb
  have letter : (w.flatMap (σ.iter k))[st σ k w a.val+b] = (σ.iter k w[a.val])[b] := by
    rw [← add_assoc,List.take_succ_eq_append_getElem bound,List.take_succ_eq_append_getElem hb,
      take,List.append_assoc] at next
    have e := List.append_cancel_left (List.append_cancel_left next)
    simpa using e
  rw [placed]
  refine ⟨idx,Prod.ext letter.symm ?_⟩
  change σ.mat^k *ᵥ (base+cut w a.val) + cut (σ.iter k w[a.val]) b =
    σ.mat^k *ᵥ base + ab ((w.flatMap (σ.iter k)).take (st σ k w a.val+b))
  rw [take,ab_append,ab_flatMap_iter,mulVec_add]
  simp only [cut]
  abel

omit [Fact p.Prime] in
private theorem relative_prefix_shared_tile (t : ℕ) (D : Fin n → Four ℤ) (u v : List (Fin n))
    {a a' : ℕ} (hu : a < u.length) (hv : a' < v.length)
    (label : u[a] = v[a']) (place : cut u a = cut v a') :
    orderedRelativeMatrix (p := p) t D (u.take (a+1)) (v.take (a'+1)) =
      orderedRelativeMatrix (p := p) t D (u.take a) (v.take a') := by
  rw [List.take_succ_eq_append_getElem hu,List.take_succ_eq_append_getElem hv,label]
  exact orderedRelativeMatrix_run t D _ _ _ place

/-- A common descendant gives two identical consecutive placed vertices.
If the enclosing interval has a marked-frame charge, it must lie on one
side of this tile. The charged side has its own geometric local return
and fails the same division test, still at the original upper depth. -/
theorem scalar_local_cut_around_common_tile (sc : scalarEndomorphisms A) (t j : ℕ)
    (D : Fin n → Four ℤ) (triple : ∀ a b c, D a * D b * D c = 0)
    (f : Fin n → (Y t ⟶ Y t))
    (diag : ∀ w, q t ≫ orderedGeometry f w =
      towerMatrixMap A (orderedMatrices ((p : ℤ)^t) D w) ≫ q t)
    (u v : List (Fin n)) {a b a' b' i i' : ℕ}
    (hi : i < u.length) (hi' : i' < v.length)
    (ai : a ≤ i) (ai' : a' ≤ i') (ib : i+1 ≤ b) (ib' : i'+1 ≤ b')
    (left : cut u a = cut v a') (right : cut u b = cut v b')
    (middle : cut u i = cut v i') (label : u[i] = v[i']) :
    let N := t+j
    let x := matrixPoints A d.basis N (1 : Four O)
    let ρ := fun a a' => Q N (integerTupleMap A
      (orderedRelativeMatrix (p := p) t D (u.take a) (v.take a')) x)
    ρ b b' ≠ ρ a a' →
      ∃ (L R : List (Fin n)) (g : Y t ⟶ Y t) (_ : IsMonHom g),
        ((L = orderedInterval u a i ∧ R = orderedInterval v a' i') ∨
          (L = orderedInterval u (i+1) b ∧ R = orderedInterval v (i'+1) b')) ∧
        orderedGeometry f R ≫ g = orderedGeometry f L ∧
        ¬ ∃ G : Y N ⟶ Y N, IsMonHom G ∧
          ((𝟙 (Y N))^(p^j)) ≫ G = returnSandwich A d t j g := by
  intro N x ρ charged
  have endCut : cut u (i+1) = cut v (i'+1) := by
    unfold cut at middle ⊢
    rw [List.take_succ_eq_append_getElem hi,List.take_succ_eq_append_getElem hi',
      ab_append,ab_append,label,middle]
  have carried : ρ (i+1) (i'+1) = ρ i i' := by
    dsimp only [ρ]
    rw [relative_prefix_shared_tile t D u v hi hi' label middle]
  by_cases e : ρ i i' = ρ a a'
  · obtain ⟨_,_,g,_,_,hg,_,_,placement,_,test⟩ :=
      scalar_localized_ordered_cut A d sc t j D triple f diag u v ib ib' endCut right
    refine ⟨_,_,g,hg,Or.inr ⟨rfl,rfl⟩,placement,fun h => ?_⟩
    exact charged ((test.mp h).trans (carried.trans e))
  · obtain ⟨_,_,g,_,_,hg,_,_,placement,_,test⟩ :=
      scalar_localized_ordered_cut A d sc t j D triple f diag u v ai ai' left middle
    exact ⟨_,_,g,hg,Or.inl ⟨rfl,rfl⟩,placement,fun h => e (test.mp h)⟩


/-- A common descendant of the fixed parent occurrences gives the same
literal placed tile in the refined words. The relative parent shift is
already included in the two absolute prefix counts. -/
theorem common_descendant_literal_cuts {σ : Subst n} (k : ℕ) (u v : List (Fin n))
    (a : Fin u.length) (b : Fin v.length) (base : Fin n → ℤ) (P : Tile n)
    (left : Below σ k (u[a.val],base+cut u a.val) P)
    (right : Below σ k (v[b.val],base+cut v b.val) P) :
    let U := u.flatMap (σ.iter k)
    let V := v.flatMap (σ.iter k)
    ∃ i : Fin U.length, ∃ j : Fin V.length,
      U[i.val] = V[j.val] ∧ cut U i.val = cut V j.val := by
  intro U V
  obtain ⟨i,e₁⟩ := literal_descendant_index k u a base P left
  obtain ⟨j,e₂⟩ := literal_descendant_index k v b base P right
  have eq := e₁.symm.trans e₂
  exact ⟨i,j,congrArg Prod.fst eq,add_left_cancel (congrArg Prod.snd eq)⟩

/-- The interval test keeps the divisor of its own integer coefficient.
It uses the same primitive rectangle lift detector at the localized
precision, not the depth assigned to the full parent coefficient. -/
theorem scalar_localized_rectangle_digit (sc : scalarEndomorphisms A) (t h : ℕ)
    (D : Fin n → Four ℤ) (triple : ∀ a b c, D a * D b * D c = 0)
    (f : Fin n → (Y t ⟶ Y t))
    (diag : ∀ w, q t ≫ orderedGeometry f w =
      towerMatrixMap A (orderedMatrices ((p : ℤ)^t) D w) ≫ q t)
    (u v : List (Fin n)) {a b a' b' : ℕ} (le : a ≤ b) (le' : a' ≤ b')
    (left : cut u a = cut v a') (right : cut u b = cut v b')
    (Z : Four ℤ) (hZ : Z*Z = 0) (c : ℤ)
    (coeff : orderedQuadratic D (orderedInterval u a b) -
      orderedQuadratic D (orderedInterval v a' b') = c • Z)
    (detect : MatrixAutoAt A d ((t+t)+h) (squareZeroShear (((p : ℤ)^(t+t))*c) Z hZ) ↔
      (p : ℤ)^h ∣ c) :
    let j := t+h
    let N := t+j
    ∃ (gI : Y t ⟶ Y t) (_ : IsMonHom gI),
      orderedGeometry f (orderedInterval v a' b') ≫ gI =
        orderedGeometry f (orderedInterval u a b) ∧
      ((∃ G : Y N ⟶ Y N, IsMonHom G ∧
          ((𝟙 (Y N))^(p^j)) ≫ G = returnSandwich A d t j gI) ↔ (p : ℤ)^h ∣ c) := by
  intro j N
  obtain ⟨_,_,gI,_,_,hg,_,_,piece,_,test⟩ :=
    scalar_localized_ordered_cut A d sc t j D triple f diag u v le le' left right
  refine ⟨gI,hg,piece,test.trans ?_⟩
  let x := matrixPoints A d.basis N (1 : Four O)
  let E := orderedRelativeMatrix (p := p) t D (orderedInterval u a b) (orderedInterval v a' b')
  change Q N (integerTupleMap A (orderedRelativeMatrix (p := p) t D (u.take b) (v.take b')) x) =
    Q N (integerTupleMap A (orderedRelativeMatrix (p := p) t D (u.take a) (v.take a')) x) ↔ _
  rw [← sub_eq_zero,orderedRelative_marked_prefix_sub A d t N D u v le le' left right]
  change Q N (integerTupleMap A E x) = 0 ↔ _
  let z := squareZeroShear (((p : ℤ)^(t+t))*c) Z hZ
  have ez : E = (↑z : Four ℤ) := by
    dsimp only [E,orderedRelativeMatrix]
    rw [coeff,smul_smul,← pow_mul,show t*2 = t+t by omega]
    rfl
  rw [ez,← matrixAutoAt_iff_markedFrame]
  have nEq : N = (t+t)+h := by dsimp [N,j]; omega
  rw [nEq]
  exact detect


private theorem orderedQuadratic_reduce {ℓp : ℕ} (D E : Fin n → Four ℤ)
    (same : ∀ a, (Int.castRingHom (ZMod ℓp)).mapMatrix (D a) =
      (Int.castRingHom (ZMod ℓp)).mapMatrix (E a))
    (w : List (Fin n)) :
    (Int.castRingHom (ZMod ℓp)).mapMatrix (orderedQuadratic D w) =
      (Int.castRingHom (ZMod ℓp)).mapMatrix (orderedQuadratic E w) := by
  let π : Four ℤ →+* Four (ZMod ℓp) := (Int.castRingHom (ZMod ℓp)).mapMatrix
  have lin (w : List (Fin n)) : π (orderedLinear D w) = π (orderedLinear E w) := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      change π (D a + orderedLinear D w) = π (E a + orderedLinear E w)
      rw [map_add,map_add,same a,ih]
  induction w with
  | nil => rfl
  | cons a w ih =>
    change π (D a * orderedLinear D w + orderedQuadratic D w) =
      π (E a * orderedLinear E w + orderedQuadratic E w)
    rw [map_add,map_add,map_mul,map_mul,same a,lin,ih]

/-- Fix the parent interval and the letter rule before choosing a
refinement. A single return period of the incidence matrix preserves
the localized coefficient modulo the auxiliary prime on every
transported balanced piece, with both endpoint cuts inflated. -/
theorem localized_ordered_repeat_period (D : Fin n → Four ℤ) (σ : Subst n)
    (det : σ.mat.det ≠ 0)
    (u v : List (Fin n)) {a b a' b' : ℕ} (le : a ≤ b) (le' : a' ≤ b')
    (left : cut u a = cut v a') (right : cut u b = cut v b')
    (charged : orderedQuadratic D (orderedInterval u a b) -
      orderedQuadratic D (orderedInterval v a' b') ≠ 0) :
    ∃ L : ℕ, 0 < L ∧ ∀ k : ℕ,
      let m := L*k
      let U := u.flatMap (σ.iter m)
      let V := v.flatMap (σ.iter m)
      let i := ((u.take a).flatMap (σ.iter m)).length
      let j := ((u.take b).flatMap (σ.iter m)).length
      let i' := ((v.take a').flatMap (σ.iter m)).length
      let j' := ((v.take b').flatMap (σ.iter m)).length
      cut U i = cut V i' ∧ cut U j = cut V j' ∧
        orderedQuadratic D (orderedInterval U i j) - orderedQuadratic D (orderedInterval V i' j') ≠ 0 := by
  classical
  let C := orderedQuadratic D (orderedInterval u a b) - orderedQuadratic D (orderedInterval v a' b')
  obtain ⟨i,j,hij⟩ : ∃ i j, C i j ≠ 0 := by
    by_contra! zero
    apply charged
    ext i j
    exact zero i j
  obtain ⟨ℓp,_,nz,L,Lpos,period⟩ := integral_period_avoiding σ.mat det (C i j) hij
  let π := Int.castRingHom (ZMod ℓp)
  refine ⟨L,Lpos,fun k => ?_⟩
  dsimp only
  obtain ⟨ha,hb,compare⟩ := localized_ordered_refine D σ (L*k) u v le le' left right
  refine ⟨ha,hb,?_⟩
  rw [compare]
  let E := fun a => orderedLinear D (σ.iter (L*k) a)
  have same (a : Fin n) : π.mapMatrix (E a) = π.mapMatrix (D a) := by
    change π.mapMatrix (orderedLinear D (σ.iter (L*k) a)) = _
    rw [← placedLinear_ab]
    have h : ab (σ.iter (L*k) a) = σ.mat^(L*k) *ᵥ Pi.single a 1 := by
      simpa only [List.flatMap_singleton,ab_cons,ab_nil,add_zero] using
        ab_flatMap_iter σ (L*k) [a]
    rw [h]
    have each (b : Fin n) :
        π ((σ.mat^(L*k) *ᵥ Pi.single a 1) b) = π ((Pi.single a 1 : Fin n → ℤ) b) := by
      have e := RingHom.map_mulVec π (σ.mat^(L*k)) (Pi.single a 1) b
      change π _ = (π.mapMatrix (σ.mat^(L*k)) *ᵥ fun c => π ((Pi.single a 1 : Fin n → ℤ) c)) b at e
      rw [show π.mapMatrix (σ.mat^(L*k)) = 1 from period k,one_mulVec] at e
      exact e
    rw [← placedLinear_single D a]
    ext m n'
    change π ((∑ b, ((σ.mat^(L*k) *ᵥ Pi.single a 1) b) • D b) m n') =
      π ((∑ b, (Pi.single a 1 : Fin n → ℤ) b • D b) m n')
    simp only [Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.smul_apply, zsmul_eq_mul, map_mul]
    exact congrArg (· * π (D b m n')) (each b)
  intro zero
  have eq := congrArg (π.mapMatrix) zero
  change π.mapMatrix (orderedQuadratic E (orderedInterval u a b) -
    orderedQuadratic E (orderedInterval v a' b')) = _ at eq
  rw [map_sub,map_zero,orderedQuadratic_reduce E D same,orderedQuadratic_reduce E D same,
    ← map_sub] at eq
  exact nz (congrFun (congrFun eq i) j)

private def interval_read (D : Fin n → Four ℤ) (u v : List (Fin n))
    (a b a' b' : ℕ) : Four ℤ :=
  orderedQuadratic D (orderedInterval u a b) - orderedQuadratic D (orderedInterval v a' b')

private abbrev residueWordMatrix (ℓp : ℕ) : Four ℤ →+* Four (ZMod ℓp) :=
  (Int.castRingHom (ZMod ℓp)).mapMatrix

private def refineIndex (σ : Subst n) (L : ℕ) (u : List (Fin n)) (a : ℕ) : ℕ :=
  ((u.take a).flatMap (σ.iter L)).length

private theorem refineIndex_mono (σ : Subst n) (L : ℕ) (u : List (Fin n)) :
    Monotone (refineIndex σ L u) := by
  intro a b le
  have split := congrArg (fun x : List (Fin n) => x.flatMap (σ.iter L)) (interval_prefix u le)
  rw [List.flatMap_append] at split
  have h := congrArg List.length split
  simp only [List.length_append] at h
  unfold refineIndex
  omega

private theorem refineIndex_bound (σ : Subst n) (L : ℕ) (u : List (Fin n)) (a : ℕ) :
    refineIndex σ L u a ≤ (u.flatMap (σ.iter L)).length := by
  have h := congrArg List.length (prefix_inflated σ L u a)
  rw [List.length_take, min_eq_left_iff] at h
  exact h

private theorem orderedRule_mod_period (D : Fin n → Four ℤ) (σ : Subst n) (L ℓp : ℕ)
    (period : (Int.castRingHom (ZMod ℓp)).mapMatrix (σ.mat^L) = 1) (a : Fin n) :
    residueWordMatrix ℓp (orderedLinear D (σ.iter L a)) = residueWordMatrix ℓp (D a) := by
  let π := Int.castRingHom (ZMod ℓp)
  rw [← placedLinear_ab]
  have h : ab (σ.iter L a) = σ.mat^L *ᵥ Pi.single a 1 := by
    simpa only [List.flatMap_singleton,ab_cons,ab_nil,add_zero] using ab_flatMap_iter σ L [a]
  rw [h]
  have each (b : Fin n) :
      π ((σ.mat^L *ᵥ Pi.single a 1) b) = π ((Pi.single a 1 : Fin n → ℤ) b) := by
    have e := RingHom.map_mulVec π (σ.mat^L) (Pi.single a 1) b
    change π _ = (π.mapMatrix (σ.mat^L) *ᵥ fun c => π ((Pi.single a 1 : Fin n → ℤ) c)) b at e
    rw [show π.mapMatrix (σ.mat^L) = 1 from period,one_mulVec] at e
    exact e
  rw [← placedLinear_single D a]
  ext m n'
  change π ((∑ b, ((σ.mat^L *ᵥ Pi.single a 1) b) • D b) m n') =
    π ((∑ b, (Pi.single a 1 : Fin n → ℤ) b • D b) m n')
  simp only [Matrix.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.smul_apply,zsmul_eq_mul,map_mul]
  exact congrArg (· * π (D b m n')) (each b)

/-- One congruence of the incidence matrix preserves the signed
coefficient of every balanced piece, independently of its endpoints. -/
theorem localized_stride_conserves (D : Fin n → Four ℤ) (σ : Subst n) (L ℓp : ℕ)
    (period : (Int.castRingHom (ZMod ℓp)).mapMatrix (σ.mat^L) = 1)
    (u v : List (Fin n)) {a b a' b' : ℕ} (le : a ≤ b) (le' : a' ≤ b')
    (left : cut u a = cut v a') (right : cut u b = cut v b') :
    residueWordMatrix ℓp
      (interval_read D (u.flatMap (σ.iter L)) (v.flatMap (σ.iter L))
        (refineIndex σ L u a) (refineIndex σ L u b)
        (refineIndex σ L v a') (refineIndex σ L v b')) =
      residueWordMatrix ℓp (interval_read D u v a b a' b') := by
  have compare := (localized_ordered_refine D σ L u v le le' left right).2.2
  change interval_read D (u.flatMap (σ.iter L)) (v.flatMap (σ.iter L))
      (refineIndex σ L u a) (refineIndex σ L u b)
      (refineIndex σ L v a') (refineIndex σ L v b') = _ at compare
  rw [compare]
  change residueWordMatrix ℓp
    (orderedQuadratic (fun a => orderedLinear D (σ.iter L a)) (orderedInterval u a b) -
      orderedQuadratic (fun a => orderedLinear D (σ.iter L a)) (orderedInterval v a' b')) =
    residueWordMatrix ℓp
      (orderedQuadratic D (orderedInterval u a b) - orderedQuadratic D (orderedInterval v a' b'))
  rw [map_sub,map_sub, orderedQuadratic_reduce _ D (orderedRule_mod_period D σ L ℓp period),
    orderedQuadratic_reduce _ D (orderedRule_mod_period D σ L ℓp period)]

/-- Two absolute intervals ending at common vertices in the two words. -/
structure OrderedCutBlock (u v : List (Fin n)) where
  left : ℕ
  right : ℕ
  left' : ℕ
  right' : ℕ
  le : left ≤ right
  le' : left' ≤ right'
  bound : right ≤ u.length
  bound' : right' ≤ v.length
  first : cut u left = cut v left'
  last : cut u right = cut v right'

namespace OrderedCutBlock
open PisotSpec.ExposedPairExclusion

def Within {u v : List (Fin n)} (c b : OrderedCutBlock u v) : Prop :=
  b.left ≤ c.left ∧ c.right ≤ b.right ∧ b.left' ≤ c.left' ∧ c.right' ≤ b.right'

def Consecutive {u v : List (Fin n)} (b : OrderedCutBlock u v) : Prop :=
  ∀ a a' : ℕ, b.left < a → a < b.right → b.left' < a' → a' < b.right' → cut u a ≠ cut v a'

private theorem Within.trans {u v : List (Fin n)} {a b c : OrderedCutBlock u v}
    (ab : a.Within b) (bc : b.Within c) : a.Within c :=
  ⟨bc.1.trans ab.1, ab.2.1.trans bc.2.1, bc.2.2.1.trans ab.2.2.1, ab.2.2.2.trans bc.2.2.2⟩

def read {u v : List (Fin n)} (b : OrderedCutBlock u v) (D : Fin n → Four ℤ) : Four ℤ :=
  interval_read D u v b.left b.right b.left' b.right'

def refineAt {u v : List (Fin n)} (b : OrderedCutBlock u v) (σ : Subst n) (L : ℕ) :
    OrderedCutBlock (u.flatMap (σ.iter L)) (v.flatMap (σ.iter L)) :=
  ⟨refineIndex σ L u b.left,refineIndex σ L u b.right,
    refineIndex σ L v b.left',refineIndex σ L v b.right',
    refineIndex_mono σ L u b.le,refineIndex_mono σ L v b.le',
    refineIndex_bound σ L u _, refineIndex_bound σ L v _,
    by dsimp [refineIndex]; rw [cut_inflated,cut_inflated,b.first],
    by dsimp [refineIndex]; rw [cut_inflated,cut_inflated,b.last]⟩

private theorem read_refine {u v : List (Fin n)} (b : OrderedCutBlock u v) (D : Fin n → Four ℤ)
    (σ : Subst n) (L ℓp : ℕ) (period : (Int.castRingHom (ZMod ℓp)).mapMatrix (σ.mat^L) = 1) :
    residueWordMatrix ℓp ((b.refineAt σ L).read D) = residueWordMatrix ℓp (b.read D) :=
  localized_stride_conserves D σ L ℓp period u v b.le b.le' b.first b.last

private theorem charged_consecutive {u v : List (Fin n)} (D : Fin n → Four ℤ) (ℓp : ℕ)
    (b : OrderedCutBlock u v) (nonzero : residueWordMatrix ℓp (b.read D) ≠ 0) :
    ∃ c : OrderedCutBlock u v, c.Within b ∧ c.Consecutive ∧ residueWordMatrix ℓp (c.read D) ≠ 0 := by
  classical
  let Pred (b : OrderedCutBlock u v) := residueWordMatrix ℓp (b.read D) ≠ 0
  let width (b : OrderedCutBlock u v) := b.right-b.left+b.right'-b.left'
  have step (w : ℕ) : ∀ b : OrderedCutBlock u v, width b = w → Pred b →
      ∃ c : OrderedCutBlock u v, c.Within b ∧ c.Consecutive ∧ Pred c := by
    intro b eq active
    induction w using Nat.strong_induction_on generalizing b with
    | h w ih =>
      by_cases h : b.Consecutive
      · exact ⟨b,⟨le_rfl,le_rfl,le_rfl,le_rfl⟩,h,active⟩
      · change ¬ ∀ a a' : ℕ, _ at h
        push Not at h
        obtain ⟨a,a',lo,hi,lo',hi',common⟩ := h
        let l : OrderedCutBlock u v :=
          ⟨b.left,a,b.left',a',lo.le,lo'.le,hi.le.trans b.bound,hi'.le.trans b.bound',b.first,common⟩
        let r : OrderedCutBlock u v :=
          ⟨a,b.right,a',b.right',hi.le,hi'.le,b.bound,b.bound',common,b.last⟩
        have carry : b.read D = l.read D + r.read D :=
          localized_ordered_adjacent D u v lo.le hi.le lo'.le hi'.le b.first common b.last
        have wl : width l < w := by
          have lo0 := b.le
          have lo1 := b.le'
          dsimp only [width,l] at eq ⊢
          omega
        have wr : width r < w := by
          have lo0 := b.le
          have lo1 := b.le'
          dsimp only [width,r] at eq ⊢
          omega
        by_cases z : residueWordMatrix ℓp (l.read D) = 0
        · have hr : Pred r := by
            change residueWordMatrix ℓp (r.read D) ≠ 0
            intro zr
            apply active
            rw [carry,map_add,z,zr,add_zero]
          obtain ⟨c,mem,consecutive,hit⟩ := ih _ wr r rfl hr
          exact ⟨c,mem.trans ⟨lo.le,le_rfl,lo'.le,le_rfl⟩,consecutive,hit⟩
        · obtain ⟨c,mem,consecutive,hit⟩ := ih _ wl l rfl z
          exact ⟨c,mem.trans ⟨le_rfl,hi.le,le_rfl,hi'.le⟩,consecutive,hit⟩
  exact step _ b rfl nonzero

end OrderedCutBlock

/-- The level words for one fixed refinement stride. -/
def orderedStrideWords (σ : Subst n) (L : ℕ) (w : List (Fin n)) : ℕ → List (Fin n)
  | 0 => w
  | k+1 => (orderedStrideWords σ L w k).flatMap (σ.iter L)

theorem orderedStrideWords_eq (σ : Subst n) (L : ℕ) (w : List (Fin n)) (k : ℕ) :
    orderedStrideWords σ L w k = w.flatMap (σ.iter (L*k)) := by
  induction k with
  | zero => simp [orderedStrideWords,Subst.iter]
  | succ k ih =>
    rw [orderedStrideWords,ih,List.flatMap_assoc,Nat.mul_succ]
    congr 1
    funext a
    exact (σ.iter_add (L*k) L a).symm

/-- The choice is recursively compatible: refine last stage's selected
block and then select a charged consecutive block inside that refinement.
One auxiliary reduction is used at every step, including both sides
of every internal common cut. -/
theorem ordered_nested_charged_stride (D : Fin n → Four ℤ) (σ : Subst n) (L ℓp : ℕ)
    (period : (Int.castRingHom (ZMod ℓp)).mapMatrix (σ.mat^L) = 1)
    (u v : List (Fin n)) (balanced : ab u = ab v)
    (charged : residueWordMatrix ℓp (orderedQuadratic D u - orderedQuadratic D v) ≠ 0) :
    ∃ B : ∀ k : ℕ, OrderedCutBlock (orderedStrideWords σ L u k) (orderedStrideWords σ L v k),
      (∀ k, (B k).Consecutive ∧ residueWordMatrix ℓp ((B k).read D) ≠ 0) ∧
      ∀ k, (B (k+1)).Within ((B k).refineAt σ L) := by
  classical
  let whole : OrderedCutBlock u v :=
    ⟨0,u.length,0,v.length,Nat.zero_le _,Nat.zero_le _,le_rfl,le_rfl,
      by simp [cut,ab_nil],by simpa only [cut,List.take_length] using balanced⟩
  have start : residueWordMatrix ℓp (whole.read D) ≠ 0 := by
    simpa only [whole, OrderedCutBlock.read,interval_read,orderedInterval,List.take_length,List.drop_zero]
      using charged
  let Active (k : ℕ) := { b : OrderedCutBlock (orderedStrideWords σ L u k)
      (orderedStrideWords σ L v k) // b.Consecutive ∧ residueWordMatrix ℓp (b.read D) ≠ 0 }
  obtain ⟨base,_,first,live⟩ := OrderedCutBlock.charged_consecutive D ℓp whole start
  have move (k : ℕ) (a : Active k) : ∃ b : Active (k+1),
      b.val.Within (a.val.refineAt σ L) := by
    have live' : residueWordMatrix ℓp ((a.val.refineAt σ L).read D) ≠ 0 := by
      rw [a.val.read_refine D σ L ℓp period]
      exact a.property.2
    obtain ⟨b,hit,consecutive,active⟩ := OrderedCutBlock.charged_consecutive D ℓp (a.val.refineAt σ L) live'
    exact ⟨⟨b,consecutive,active⟩,hit⟩
  choose next hnext using move
  let seq : (k : ℕ) → Active k := Nat.rec ⟨base,first,live⟩ next
  exact ⟨fun k => (seq k).val,fun k => (seq k).property,fun k => hnext k (seq k)⟩


namespace OrderedCutBlock
open PisotSpec.ExposedPairExclusion

private theorem interval_empty (u : List (Fin n)) (i : ℕ) : orderedInterval u i i = [] := by
  unfold orderedInterval
  apply List.drop_of_length_le
  simp

private theorem left_indices {u v : List (Fin n)} (b : OrderedCutBlock u v)
    (ℓ : Fin n → ℝ) (positive : ∀ a, 0 < ℓ a) (D : Fin n → Four ℤ)
    (charge : b.read D ≠ 0) : b.left < b.right ∧ b.left' < b.right' := by
  have sums (c d : ℕ) (same : cut u c = cut v d) : pos ℓ u c = pos ℓ v d := by
    rw [pos_cut,pos_cut,same]
  have s := sums _ _ b.first
  have e := sums _ _ b.last
  by_contra h
  have both : b.left = b.right ∧ b.left' = b.right' := by
    rcases not_and_or.mp h with a|a
    · have e₁ := le_antisymm b.le (Nat.le_of_not_gt a)
      refine ⟨e₁,le_antisymm b.le' ?_⟩
      by_contra! lt
      have n := pos_strictMono ℓ positive v lt b.bound'
      rw [e₁,e] at s
      exact n.ne s.symm
    · have e₂ := le_antisymm b.le' (Nat.le_of_not_gt a)
      refine ⟨le_antisymm b.le ?_,e₂⟩
      by_contra! lt
      have n := pos_strictMono ℓ positive u lt b.bound
      rw [e₂,←e] at s
      exact n.ne s
  apply charge
  dsimp only [read,interval_read]
  rw [← both.1,← both.2,interval_empty,interval_empty,sub_self]

private theorem interval_single (w : List (Fin n)) (i : ℕ) (h : i < w.length) :
    orderedInterval w i (i+1) = [w[i]] := by
  unfold orderedInterval
  rw [List.take_succ_eq_append_getElem h]
  calc
    _ = (w.take i ++ [w[i]]).drop (w.take i).length := by rw [List.length_take_of_le h.le]
    _ = _ := List.drop_left

/-- The label pair of the two literal left occurrences of a charged
piece. Their relative placement is exactly zero, since the left cut is
common. This state does not record the whole two words. -/
def leftPosition {u v : List (Fin n)} (b : OrderedCutBlock u v)
    (hu : b.left < u.length) (hv : b.left' < v.length) : PisotSpec.Subst.Overlap n :=
  (u[b.left]'hu,v[b.left']'hv,0)

private theorem leftPosition_noncoincident {u v : List (Fin n)} (b : OrderedCutBlock u v)
    (ℓ : Fin n → ℝ) (positive : ∀ a, 0 < ℓ a) (D : Fin n → Four ℤ)
    (charge : b.read D ≠ 0) (consecutive : b.Consecutive)
    (hu : b.left < u.length) (hv : b.left' < v.length) :
    ¬ coincident (b.leftPosition hu hv) := by
  intro same
  change u[b.left] = v[b.left'] ∧ (0 : ℝ) = 0 at same
  have next : cut u (b.left+1) = cut v (b.left'+1) := by
    have first := b.first
    unfold cut at first ⊢
    rw [List.take_succ_eq_append_getElem hu,List.take_succ_eq_append_getElem hv,
      ab_append,ab_append,same.1,first]
  have lt := b.left_indices ℓ positive D charge
  have e₁ : b.left+1 ≤ b.right := lt.1
  have e₂ : b.left'+1 ≤ b.right' := lt.2
  have go (z : ℕ) (w : ℕ) (e : cut u z = cut v w) : pos ℓ u z = pos ℓ v w := by
    rw [pos_cut,pos_cut,e]
  have s := go _ _ next
  have e := go _ _ b.last
  have ends : b.left+1 = b.right ∧ b.left'+1 = b.right' := by
    by_cases h : b.left+1 < b.right
    · have h' : b.left'+1 < b.right' := by
        by_contra! same'
        have e' := le_antisymm e₂ same'
        have lt := pos_strictMono ℓ positive u h b.bound
        rw [e',←e] at s
        exact lt.ne s
      exact False.elim (consecutive _ _ (Nat.lt_succ_self _) h (Nat.lt_succ_self _) h' next)
    · have end₁ := le_antisymm e₁ (Nat.le_of_not_gt h)
      refine ⟨end₁,le_antisymm e₂ ?_⟩
      by_contra! lt
      have n := pos_strictMono ℓ positive v lt b.bound'
      rw [end₁,e] at s
      exact n.ne s.symm
  apply charge
  unfold read interval_read
  rw [← ends.1,← ends.2,interval_single u b.left hu,interval_single v b.left' hv,same.1,sub_self]

end OrderedCutBlock

private theorem centralWord_geometry (t : ℕ) (Z : Four ℤ) (c : ℤ) :
    ∃ g : Y t ⟶ Y t, ∃ _ : IsMonHom g,
      q t ≫ g = towerMatrixMap A (1+(((p : ℤ)^(t+t))*c) • Z) ≫ q t := by
  apply (towerMatrixMap_endomorphism_iff_raw A d t _).mpr
  refine ⟨1,((p : O)^t*(c : O)) • castM Z,?_,?_⟩
  · exact Submodule.subset_span ⟨1,map_one ((integralDual d.basis (action A)).comp (H).subtype)⟩
  · change castM _ = _
    rw [map_add,map_one,smul_smul]
    congr 1
    ext i j
    change (((((p : ℤ)^(t+t))*c) * Z i j : ℤ) : O) =
      (p : O)^t*((p : O)^t*(c : O))*(Z i j : O)
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,pow_add,mul_assoc]

private theorem centralWord_power (t : ℕ) (Z : Four ℤ) (hZ : Z*Z = 0)
    (c : ℤ) (g : Y t ⟶ Y t)
    (diag : q t ≫ g = towerMatrixMap A (1+(((p : ℤ)^(t+t))*c) • Z) ≫ q t)
    (e : ℕ) :
    q t ≫ ((End.of g)^e).asHom =
      towerMatrixMap A (1+(((p : ℤ)^(t+t))*((e : ℤ)*c)) • Z) ≫ q t := by
  induction e with
  | zero => simp [towerMatrix_id A]
  | succ e ih =>
    rw [pow_succ,End.mul_def,← Category.assoc,diag,Category.assoc,ih,
      ← Category.assoc,towerMatrix_comp]
    congr 2
    simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,hZ,smul_zero,add_zero]
    rw [add_assoc,← add_smul,Int.natCast_succ]
    congr 2
    ring

/-- Compare two actual localized maps after aligning their numerators
by composition powers. At the common upper depth, scalarity tests
division of their difference using the aligned signed coefficient. -/
theorem scalar_nested_charge_comparison (sc : scalarEndomorphisms A) (t h : ℕ)
    (Z : Four ℤ) (hZ : Z*Z = 0) (c₁ c₂ : ℤ) (r₁ r₂ : ℕ)
    (g₁ g₂ : Y t ⟶ Y t)
    (d₁ : q t ≫ g₁ = towerMatrixMap A (1+(((p : ℤ)^(t+t))*c₁) • Z) ≫ q t)
    (d₂ : q t ≫ g₂ = towerMatrixMap A (1+(((p : ℤ)^(t+t))*c₂) • Z) ≫ q t)
    (detect : ∀ c : ℤ, MatrixAutoAt A d ((t+t)+h)
      (squareZeroShear (((p : ℤ)^(t+t))*c) Z hZ) ↔ (p : ℤ)^h ∣ c) :
    let c := (r₂ : ℤ)*c₂ - (r₁ : ℤ)*c₁
    let j := t+h
    let N := t+j
    ∃ g : Y t ⟶ Y t, ∃ _ : IsMonHom g,
      ((End.of g₁)^r₁).asHom ≫ g = ((End.of g₂)^r₂).asHom ∧
      ((∃ G : Y N ⟶ Y N, IsMonHom G ∧
          ((𝟙 (Y N))^(p^j)) ≫ G = returnSandwich A d t j g) ↔ (p : ℤ)^h ∣ c) := by
  intro c j N
  obtain ⟨g,hg,dg⟩ := centralWord_geometry A d t Z c
  let := hg
  refine ⟨g,hg,?_,?_⟩
  · have : EffectiveEpi (q t).left := quotient_effective A d H t
    have : Epi (q t) := Over.epi_of_epi_left _
    apply (cancel_epi (q t)).mp
    rw [← Category.assoc,centralWord_power A d t Z hZ c₁ g₁ d₁,
      Category.assoc,dg,← Category.assoc,towerMatrix_comp,
      centralWord_power A d t Z hZ c₂ g₂ d₂]
    congr 2
    simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,hZ,smul_zero,add_zero]
    rw [add_assoc,← add_smul]
    congr 2
    dsimp [c]
    ring
  · have div := (scalar_returnSandwich_division A d sc t j g _ dg).1
    refine div.trans ?_
    let z := squareZeroShear (((p : ℤ)^(t+t))*c) Z hZ
    change Q N (integerTupleMap A (↑z) (matrixPoints A d.basis N 1)) = 0 ↔ _
    rw [← matrixAutoAt_iff_markedFrame]
    have eq : N = (t+t)+h := by dsimp [N,j]; omega
    rw [eq]
    exact detect c


namespace OrderedCutBlock

/-- The actual side intervals are retained when passing to a selected
subinterval. This equality is integral, before either reduction. -/
theorem read_with_sides {u v : List (Fin n)} (D : Fin n → Four ℤ)
    {b c : OrderedCutBlock u v} (inside : c.Within b) :
    b.read D =
      interval_read D u v b.left c.left b.left' c.left' + c.read D +
        interval_read D u v c.right b.right c.right' b.right' := by
  obtain ⟨lo,hi,lo',hi'⟩ := inside
  have head := localized_ordered_adjacent D u v lo (c.le.trans hi) lo'
    (c.le'.trans hi') b.first c.first b.last
  have rest := localized_ordered_adjacent D u v c.le hi c.le' hi' c.first c.last b.last
  unfold read interval_read
  rw [head,rest]
  abel

end OrderedCutBlock

private theorem aligned_charge_digit (c₁ c₂ : ℤ) (h : ℕ)
    (e₁ : padicValInt p c₁ ≤ h) (e₂ : padicValInt p c₂ ≤ h) :
    (p : ℤ)^(h+1) ∣
      ((p : ℤ)^(h-padicValInt p c₂))*c₂-((p : ℤ)^(h-padicValInt p c₁))*c₁ ↔
    (p : ℤ) ∣ c₂/((p : ℤ)^(padicValInt p c₂))-c₁/((p : ℤ)^(padicValInt p c₁)) := by
  have align (c : ℤ) (le : padicValInt p c ≤ h) :
      (p : ℤ)^(h-padicValInt p c)*c = (p : ℤ)^h*(c/((p : ℤ)^(padicValInt p c))) := by
    let d := padicValInt p c
    have e := Int.ediv_mul_cancel (padicValInt_dvd (p := p) c)
    change c / (p : ℤ)^d * (p : ℤ)^d = c at e
    change (p : ℤ)^(h-d)*c = _
    calc
      _ = (p : ℤ)^(h-d)*((c/(p : ℤ)^d)*(p : ℤ)^d) := by rw [e]
      _ = ((p : ℤ)^(h-d)*(p : ℤ)^d)*(c/(p : ℤ)^d) := by ring
      _ = _ := by rw [← pow_add,Nat.sub_add_cancel le]
  rw [align c₁ e₁,align c₂ e₂,← mul_sub,pow_succ,mul_dvd_mul_iff_left]
  exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
namespace OrderedCutBlock

open PisotSpec.NoRealTrap PisotSpec.ExposedPairExclusion PisotSpec.UnmatchedDecay

/-- Use the same placed coefficients and coverage test as `not_slow` on
one selected consecutive block. All its positive tiles survive in the
whole signed norm, including the comparison to negative occurrences
outside the selected block. -/
theorem charged_block_card_le_nrm {u v : List (Fin n)} (b : OrderedCutBlock u v)
    (ℓ : Fin n → ℝ) (positive : ∀ a, 0 < ℓ a) (D : Fin n → Four ℤ)
    (charge : b.read D ≠ 0) (consecutive : b.Consecutive) (base : Fin n → ℤ) :
    ((b.right-b.left : ℕ) : ℝ) ≤ nrm (chain u base - chain v base) := by
  classical
  have lit := b.left_indices ℓ positive D charge
  have hU : b.left < u.length := lit.1.trans_le b.bound
  have hV : b.left' < v.length := lit.2.trans_le b.bound'
  have different : u[b.left] ≠ v[b.left'] := by
    intro eq
    exact b.leftPosition_noncoincident ℓ positive D charge consecutive hU hV ⟨eq,rfl⟩
  have inject (w : List (Fin n)) {a b : ℕ} (ha : a ≤ w.length) (hb : b ≤ w.length)
      (eq : cut w a = cut w b) : a = b := by
    have e := congrArg (observedLength ℓ) eq
    rw [← pos_cut,← pos_cut] at e
    rcases lt_trichotomy a b with h|h|h
    · exact False.elim ((pos_strictMono ℓ positive w h hb).ne e)
    · exact h
    · exact False.elim ((pos_strictMono ℓ positive w h ha).ne e.symm)
  have no (a : Fin u.length) (lo : b.left ≤ a.val) (hi : a.val < b.right) (j : Fin v.length) :
      ((u[a],base+cut u a.val) : Tile n) ≠ (v[j],base+cut v j.val) := by
    intro eq
    have place : cut u a.val = cut v j.val := add_left_cancel (congrArg Prod.snd eq)
    have labs := congrArg Prod.fst eq
    have leftP : pos ℓ u b.left = pos ℓ v b.left' := by rw [pos_cut,pos_cut,b.first]
    have rightP : pos ℓ u b.right = pos ℓ v b.right' := by rw [pos_cut,pos_cut,b.last]
    have atP : pos ℓ u a.val = pos ℓ v j.val := by rw [pos_cut,pos_cut,place]
    have lower : b.left' ≤ j.val := by
      by_contra! lt
      have e := pos_strictMono ℓ positive v lt hV.le
      have e' := pos_mono ℓ positive u lo
      linarith
    have upper : j.val < b.right' := by
      by_contra! ge
      have e := pos_mono ℓ positive v ge
      have e' := pos_strictMono ℓ positive u hi b.bound
      linarith
    by_cases atStart : a.val = b.left
    · have jStart : j.val = b.left' := by
        apply inject v j.isLt.le hV.le
        rw [← place,atStart,b.first]
      have sameA : a = ⟨b.left,hU⟩ := Fin.ext atStart
      have sameJ : j = ⟨b.left',hV⟩ := Fin.ext jStart
      subst a
      subst j
      exact different labs
    · have lo' : b.left' < j.val := by
        rcases eq_or_lt_of_le lower with jStart|jAfter
        · exfalso
          apply atStart
          exact inject u a.isLt.le hU.le (by rw [place,← jStart,← b.first])
        · exact jAfter
      exact consecutive _ _ (lt_of_le_of_ne lo (Ne.symm atStart)) hi lo' upper place
  let idx (k : Fin (b.right-b.left)) : Fin u.length :=
    ⟨b.left+k.val,by have := k.isLt; have := b.bound; omega⟩
  let place (k : Fin (b.right-b.left)) : Tile n := (u[idx k],base+cut u (idx k).val)
  have inj : Function.Injective place := by
    intro i j e
    have e' := inject u (idx i).isLt.le (idx j).isLt.le (add_left_cancel (congrArg Prod.snd e))
    apply Fin.ext
    change b.left+i.val = b.left+j.val at e'
    omega
  let G := Finset.univ.image place
  have card : G.card = b.right-b.left := by simp [G,Finset.card_image_of_injective _ inj]
  rw [←card]
  apply card_le_nrm
  intro A hA
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
  rw [co_sub,chain_sum,chain_sum,co_sum,co_sum]
  have yes : (1:ℝ) ≤ ∑ j : Fin u.length, co (place i) (tl (u[j],base+cut u j.val)) := by
    have e : co (place i) (tl (u[idx i],base+cut u (idx i).val)) = 1 := by simp [co_tl,place]
    rw [←e]
    exact Finset.single_le_sum (f := fun j : Fin u.length => co (place i) (tl (u[j],base+cut u j.val)))
      (fun j _ => by rw [co_tl]; split <;> positivity) (Finset.mem_univ (idx i))
  have none : (∑ j : Fin v.length, co (place i) (tl (v[j],base+cut v j.val))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [co_tl,if_neg]
    exact (no (idx i) (by dsimp [idx]; omega)
      (by have := i.isLt; dsimp [idx]; omega) j).symm
  linarith

end OrderedCutBlock

set_option maxHeartbeats 480000 in
/-- The actual stationary pair has a recursively selected branch of
charged consecutive intervals. The finite recurring state is its
literal left overlap. The scalar comparison at a recurrence uses the
two actual localized maps after their (p)-valuations are aligned. -/
theorem primitive_nested_stationary_returns (sc : scalarEndomorphisms A)
    (F : AdelicSadic.Family n) (a : F.ι) (i : Fin n) (hn : 2 ≤ n)
    (bad : (p : ℤ) ∣ F.mat.det) (rank : carrierRank A d ≠ 0) :
    ∃ (m : ℕ) (r s : Fin ((F.subst a).iter m i).length)
      (D : Fin n → Four ℤ) (Z : Four ℤ) (M L ℓp : ℕ),
      r.val < s.val ∧ ((F.subst a).iter m i)[r.val] = ((F.subst a).iter m i)[s.val] ∧
      0 < L ∧ ℓp.Prime ∧ (Int.castRingHom (ZMod ℓp)).mapMatrix ((F.subst a).mat^L) = 1 ∧
      let σ := F.subst a
      let W := σ.iter m i
      let y := (W.take s.val).drop r.val
      let X := chain (W++y) 0 - chain (y++W) 0
      let U := orderedStrideWords σ L (W++y)
      let V := orderedStrideWords σ L (y++W)
      bd X = 0 ∧ Slow σ F.ell X ∧
      ∃ (B : ∀ k, OrderedCutBlock (U k) (V k)) (c : ℕ → ℤ)
        (state : ℕ → PisotSpec.Subst.Overlap n),
        (∀ k, (B k).Consecutive ∧ residueWordMatrix ℓp ((B k).read D) ≠ 0 ∧
          (B k).read D = c k • Z ∧ c k ≠ 0) ∧
        (∀ k, (B (k+1)).Within ((B k).refineAt σ L)) ∧
        (∀ k, let b := (B k).refineAt σ L
          let d := B (k+1)
          b.read D = interval_read D (U (k+1)) (V (k+1)) b.left d.left b.left' d.left' +
            d.read D + interval_read D (U (k+1)) (V (k+1)) d.right b.right d.right' b.right') ∧
        (∀ k, ∃ h₁ h₂, state k = (B k).leftPosition h₁ h₂ ∧ ¬ coincident (state k)) ∧
        ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧ state k₁ = state k₂ ∧
          ((c k₁/(p : ℤ)^(padicValInt p (c k₁)) : ℤ) : ZMod p) =
            ((c k₂/(p : ℤ)^(padicValInt p (c k₂)) : ℤ) : ZMod p) ∧
          ∀ t ≥ M, ∃ f : Fin n → (Y t ⟶ Y t),
            (∀ a', IsMonHom (f a')) ∧
            (∀ w, q t ≫ orderedGeometry f w =
              towerMatrixMap A (orderedMatrices ((p : ℤ)^t) D w) ≫ q t) ∧
            ∃ g : ℕ → (Y t ⟶ Y t), (∀ k, IsMonHom (g k)) ∧
              (∀ k, orderedGeometry f (orderedInterval (V k) (B k).left' (B k).right') ≫ g k =
                orderedGeometry f (orderedInterval (U k) (B k).left (B k).right)) ∧
              (∀ k, q t ≫ g k = towerMatrixMap A (1+(((p : ℤ)^(t+t))*c k) • Z) ≫ q t) ∧
              let h₁ := padicValInt p (c k₁)
              let h₂ := padicValInt p (c k₂)
              let H' := max h₁ h₂
              let r₁ := p^(H'-h₁)
              let r₂ := p^(H'-h₂)
              let j := t+(H'+1)
              let N := t+j
              ∃ rMap : Y t ⟶ Y t, ∃ _ : IsMonHom rMap,
                ((End.of (g k₁))^r₁).asHom ≫ rMap = ((End.of (g k₂))^r₂).asHom ∧
                ((∃ G : Y N ⟶ Y N, IsMonHom G ∧
                    ((𝟙 (Y N))^(p^j)) ≫ G = returnSandwich A d t j rMap) ↔
                  (p : ℤ) ∣ c k₂/(p : ℤ)^h₂-c k₁/(p : ℤ)^h₁) ∧
                ∃ G : Y N ⟶ Y N, IsMonHom G ∧
                  ((𝟙 (Y N))^(p^j)) ≫ G = returnSandwich A d t j rMap := by
  classical
  obtain ⟨m,r,s,D,Z,c₀,M,rs,label,triple,any,⟨hZ,detector⟩,c0,_,closed,slow,placedRead,build⟩ :=
    primitive_stationary_ordered_exchange_data A d F a i hn bad rank
  let σ := F.subst a
  let W := σ.iter m i
  let y := (W.take s.val).drop r.val
  let u := W++y
  let v := y++W
  let X := chain u 0 - chain v 0
  have balanced : ab u = ab v := by dsimp [u,v]; rw [ab_append,ab_append,add_comm]
  have Znz : Z ≠ 0 := by
    intro zero
    have raw : MatrixAutoAt A d (M+1) (squareZeroShear (((p : ℤ)^M)*1) Z hZ) := by
      apply (matrixAutoAt_iff_markedFrame A d _ _).mpr
      rw [matrix_on_markedFrame A d]
      have one : (↑(squareZeroShear (((p : ℤ)^M)*1) Z hZ) : Four ℤ) = 1 := by
        simp [squareZeroShear,zero]
      rw [one,map_one]
      exact (project_zero A d.basis H _ _).mpr (markedFrame_mem A d _)
    have dp := (detector M le_rfl 1 1).mp raw
    rw [pow_one] at dp
    exact (Fact.out : p.Prime).one_lt.not_ge (Nat.le_of_dvd one_pos (Int.natCast_dvd_natCast.mp dp))
  have initial : orderedQuadratic D u - orderedQuadratic D v = c₀ 0 • Z := by
    have read := placedRead 0
    change orderedPlacedCoefficient D (infl σ 0 X) = _ at read
    have e : infl σ 0 X = X := by
      unfold X
      rw [infl_sub,infl_chain,infl_chain]
      simp [Subst.iter]
    rw [e] at read
    simpa only [X,map_sub,orderedPlacedCoefficient_chain,placedLinear,Pi.zero_apply,zero_smul,
      Finset.sum_const_zero,zero_mul,add_zero] using read
  have sig : orderedQuadratic D u - orderedQuadratic D v ≠ 0 := by
    rw [initial]
    exact smul_ne_zero c0 Znz
  obtain ⟨a₀,b₀,nonzero⟩ : ∃ a b : Index,
      (orderedQuadratic D u - orderedQuadratic D v) a b ≠ 0 := by
    by_contra! zero
    apply sig
    ext i j
    exact zero i j
  have det : σ.mat.det ≠ 0 := by rw [show σ.mat = F.mat from F.same_mat a]; exact F.nonsingular
  obtain ⟨ℓp,pp,rr,L,Lpos,period⟩ := integral_period_avoiding σ.mat det _ nonzero
  have start : residueWordMatrix ℓp (orderedQuadratic D u - orderedQuadratic D v) ≠ 0 := by
    intro zero
    exact rr (congrFun (congrFun zero a₀) b₀)
  have stride : (Int.castRingHom (ZMod ℓp)).mapMatrix (σ.mat^L) = 1 := by
    simpa only [mul_one] using period 1
  obtain ⟨B,live,chainB⟩ := ordered_nested_charged_stride D σ L ℓp stride u v balanced start
  let U := orderedStrideWords σ L u
  let V := orderedStrideWords σ L v
  have numbers (k : ℕ) : ∃ c' : ℤ, (B k).read D = c' • Z ∧ c' ≠ 0 := by
    obtain ⟨l,hl⟩ := any (orderedInterval (U k) (B k).left (B k).right)
    obtain ⟨r',hr⟩ := any (orderedInterval (V k) (B k).left' (B k).right')
    have eq : (B k).read D = (l-r') • Z := by
      unfold OrderedCutBlock.read interval_read
      rw [hl,hr,sub_smul]
    refine ⟨l-r',eq,fun zero => ?_⟩
    exact (live k).2 (by rw [eq,zero,zero_smul,map_zero])
  choose c coeff cn using numbers
  have actual (k : ℕ) : (B k).read D ≠ 0 := by
    intro zero
    exact (live k).2 (by rw [zero,map_zero])
  have leftIndex (k : ℕ) := (B k).left_indices F.ell (F.lengths a).1 D (actual k)
  have leftU (k : ℕ) : (B k).left < (U k).length := (leftIndex k).1.trans_le (B k).bound
  have leftV (k : ℕ) : (B k).left' < (V k).length := (leftIndex k).2.trans_le (B k).bound'
  let state (k : ℕ) := (B k).leftPosition (leftU k) (leftV k)
  let digit (k : ℕ) : ZMod p := ((c k / (p : ℤ)^(padicValInt p (c k)) : ℤ) : ZMod p)
  obtain ⟨k₁,k₂,ne,same⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k => (((state k).1,(state k).2.1), digit k))
  have labels := congrArg (fun z : (Fin n × Fin n) × ZMod p => z.1) same
  have digits : digit k₁ = digit k₂ := congrArg (fun z : (Fin n × Fin n) × ZMod p => z.2) same
  have stateEq : state k₁ = state k₂ := by
    exact Prod.ext (congrArg (fun z : Fin n × Fin n => z.1) labels)
      (Prod.ext (congrArg (fun z : Fin n × Fin n => z.2) labels) rfl)
  have repeating : ∃ r s : ℕ, r < s ∧ state r = state s ∧ digit r = digit s := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨_,_,h,stateEq,digits⟩
    · exact ⟨_,_,h,stateEq.symm,digits.symm⟩
  obtain ⟨k₁,k₂,lt,same,digits⟩ := repeating
  refine ⟨m,r,s,D,Z,M,L,ℓp,rs,label,Lpos,pp,stride,closed,slow,B,c,state,
    fun k => ⟨(live k).1,(live k).2,coeff k,cn k⟩,chainB,fun k => OrderedCutBlock.read_with_sides D (chainB k),?_,k₁,k₂,lt,same,digits,?_⟩
  · intro k
    exact ⟨leftU k,leftV k,rfl,(B k).leftPosition_noncoincident F.ell (F.lengths a).1 D
      (actual k) (live k).1 _ _⟩
  · intro t ht
    obtain ⟨f,hf,diag,_⟩ := build t ht
    have relative (k : ℕ) :
        ∃ g : Y t ⟶ Y t, IsMonHom g ∧
        orderedGeometry f (orderedInterval (V k) (B k).left' (B k).right') ≫ g =
          orderedGeometry f (orderedInterval (U k) (B k).left (B k).right) ∧
        q t ≫ g = towerMatrixMap A (1+(((p : ℤ)^(t+t))*c k) • Z) ≫ q t := by
      let b := B k
      obtain ⟨g,hg,dg,eg⟩ := orderedRelative_geometry A d t D triple f diag
        (orderedInterval (U k) b.left b.right) (orderedInterval (V k) b.left' b.right')
        (interval_balanced (U k) (V k) b.le b.le' b.first b.last)
      refine ⟨g,hg,eg,?_⟩
      unfold orderedRelativeMatrix at dg
      change _ = towerMatrixMap A (1+((p : ℤ)^t)^2 • (b.read D)) ≫ q t at dg
      rw [coeff k,smul_smul,← pow_mul,show t*2=t+t by omega] at dg
      exact dg
    choose g hg word dg using relative
    refine ⟨f,hf,diag,g,hg,word,dg,?_⟩
    let H' := max (padicValInt p (c k₁)) (padicValInt p (c k₂))
    obtain ⟨cmp,hcmp,combine,test⟩ := scalar_nested_charge_comparison A d sc t (H'+1) Z hZ (c k₁) (c k₂)
      (p^(H'-padicValInt p (c k₁))) (p^(H'-padicValInt p (c k₂)))
      (g k₁) (g k₂) (dg k₁) (dg k₂) (detector (t+t) (by omega) _)
    have aligned := aligned_charge_digit (c k₁) (c k₂) H' (le_max_left _ _) (le_max_right _ _)
    simp only [← Int.natCast_pow] at aligned
    have checked := test.trans aligned
    refine ⟨cmp,hcmp,combine,checked,checked.mpr ?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,sub_eq_zero]
    exact digits.symm


end LocalInterval
end OrderedRecut
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
