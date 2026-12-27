/- Ravel Project, various models
The transverse part of the geometric target order, and the divided
product of its actual integral representatives at a second target. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimitiveTraceSlowColumns

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Matrix Betti
open scoped CategoryTheory.MonObj

noncomputable section

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "O" => ℤ_[p]
local notation "L" => Four O
local notation "H" => principalFrame A d.basis
local notation "R" => integralWords A d.basis H
local notation "D" => deepAlgebra (integralDual d.basis (action A)) H
local notation "S" => Subalgebra.toSubmodule (inside D)
local notation "q" => forwardOver A d H
local notation "Y" => principalOrbit A d

private def matrixScale (a : O) : L →ₗ[O] L := a • LinearMap.id

/-- Multiples of the given power of the residue prime. -/
def matrixDepthLattice (t : ℕ) : Submodule O L :=
  LinearMap.range (matrixScale ((p : O)^t))

/-- The integral target order in the original matrix coordinates. -/
def targetOrderLattice (t : ℕ) : Submodule O L :=
  R ⊔ matrixDepthLattice (p := p) t

def targetOrderModulus (t : ℕ) : Submodule O L :=
  (targetOrderLattice A d t).map (matrixScale (p : O))

/-- Read the transverse part of the internal residue of the target order. -/
def transverseOrderRead (t : ℕ) : L →ₗ[O] (L ⧸ targetOrderModulus A d t) :=
  (targetOrderModulus A d t).mkQ.comp (matrixScale ((p : O)^t))

private theorem raw_subset_saturation : R ≤ S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  change integralCast p (integralDual d.basis (action A) g.val) ∈ D
  exact Algebra.subset_adjoin ⟨g,rfl⟩

/-- One delay clears the denominators of the whole saturated lattice. -/
theorem transverse_saturation_delay :
    ∃ M : ℕ, ∀ B ∈ S, (p : O)^M • B ∈ R := by
  classical
  let b := Module.finBasis O S
  have clear (i : Fin (Module.finrank O S)) :
      ∃ n : ℕ, (p : O)^n • (b i : L) ∈ R := by
    obtain ⟨n,T,hT,e⟩ := clear_span A d.basis H (integralCast p (b i)) (by
      rw [← action_span]
      exact (b i).property)
    have eq : T = (p : O)^n • (b i : L) := by
      have h : integralCast p T = integralCast p ((p : O)^n • (b i : L)) := by
        rw [e,map_smul,← IsScalarTower.algebraMap_smul ℚ_[p] ((p : O)^n),map_pow,map_natCast]
      ext j k
      exact FaithfulSMul.algebraMap_injective O ℚ_[p] (congrFun (congrFun h j) k)
    exact ⟨n,eq ▸ hT⟩
  choose n hn using clear
  let M := Finset.univ.sup n
  refine ⟨M,?_⟩
  let F := (R).comap (matrixScale ((p : O)^M))
  have le : (⊤ : Submodule O S) ≤ F.comap (S).subtype := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (p : O)^M • (b i : L) ∈ R
    have h : n i ≤ M := Finset.le_sup (Finset.mem_univ i)
    have eq : M = (M-n i)+n i := by omega
    rw [eq,pow_add,mul_smul]
    exact (R).smul_mem _ (hn i)
  intro B hB
  exact le (show (⟨B,hB⟩ : S) ∈ (⊤ : Submodule O S) by trivial)

/-- The transverse residue has both the saturated and the modular
ambiguities, with no additional kernel at large targets. -/
theorem transverseOrderRead_kernel {M t : ℕ} (ht : M < t)
    (clears : ∀ B ∈ S, (p : O)^M • B ∈ R) :
    (transverseOrderRead A d t).ker = S ⊔ matrixDepthLattice (p := p) 1 := by
  ext X
  rw [LinearMap.mem_ker]
  change (targetOrderModulus A d t).mkQ ((p : O)^t • X) = 0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · intro mem
    obtain ⟨U,hU,h⟩ := Submodule.mem_map.mp mem
    obtain ⟨B,hB,T,ht',eq⟩ := Submodule.mem_sup.mp hU
    obtain ⟨Z,rfl⟩ := ht'
    change (p : O) • U = (p : O)^t • X at h
    change B + (p : O)^t • Z = U at eq
    rw [← eq,smul_add] at h
    have scaled : (p : O)^t • (X - (p : O) • Z) = (p : O) • B := by
      rw [smul_sub,smul_comm ((p : O)^t) (p : O),← h,add_sub_cancel_right]
    have bs : (p : O)^t • (X - (p : O) • Z) ∈ inside D := by
      rw [scaled]
      exact (S).smul_mem _ (raw_subset_saturation A d hB)
    refine Submodule.mem_sup.mpr ⟨X-(p : O) • Z,inside_cancel D _ t bs, (p : O) • Z,?_,?_⟩
    · exact ⟨Z,by change (p : O)^1 • Z = _; rw [pow_one]⟩
    · abel
  · intro mem
    obtain ⟨B,hB,T,ht',rfl⟩ := Submodule.mem_sup.mp mem
    obtain ⟨Z,rfl⟩ := ht'
    have clear : (p : O)^(t-1) • B ∈ R := by
      obtain ⟨n,eq⟩ := Nat.exists_eq_add_of_le (show M ≤ t-1 by omega)
      rw [eq,add_comm M n,pow_add,mul_smul]
      exact (R).smul_mem _ (clears B hB)
    refine Submodule.mem_map.mpr
      ⟨(p : O)^(t-1) • B + (p : O)^t • Z,?_,?_⟩
    · exact Submodule.mem_sup.mpr ⟨_,clear,_,⟨Z,rfl⟩,rfl⟩
    · change (p : O) • ((p : O)^(t-1) • B + (p : O)^t • Z) =
          (p : O)^t • (B + (p : O)^1 • Z)
      rw [smul_add,smul_add,smul_smul,pow_one,mul_comm (p : O),← pow_succ,
        show t-1+1 = t by omega,smul_comm ((p : O)^t) (p : O)]

/-- A quotient description of the transverse summand at every target
past one common delay. -/
theorem transverseOrder_equiv :
    ∃ M : ℕ, ∀ t > M, Nonempty
      ((L ⧸ (S ⊔ matrixDepthLattice (p := p) 1)) ≃ₗ[O]
        (transverseOrderRead A d t).range) := by
  obtain ⟨M,clears⟩ := transverse_saturation_delay A d
  refine ⟨M,fun t ht => ⟨?_⟩⟩
  exact (Submodule.quotEquivOfEq _ _
    (transverseOrderRead_kernel A d ht clears).symm).trans
      (LinearMap.quotKerEquivRange (transverseOrderRead A d t))

/-- The transverse part uses the same first stable reduction, independently
of the target past the saturation delay. -/
theorem transverseOrderRead_zero_iff_digit {M t : ℕ} (ht : M < t)
    (clears : ∀ B ∈ S, (p : O)^M • B ∈ R) (X : L) :
    transverseOrderRead A d t X = 0 ↔
      stableDigit A d ((residueMap p).mapMatrix X) = 0 := by
  rw [← LinearMap.mem_ker,transverseOrderRead_kernel A d ht clears,
    ← AddMonoidHom.mem_ker,stable_kernel]
  constructor
  · intro mem
    obtain ⟨B,hB,T,hT,rfl⟩ := Submodule.mem_sup.mp mem
    obtain ⟨Z,rfl⟩ := hT
    refine ⟨B,hB,?_⟩
    have vanish : (residueMap p).mapMatrix ((p : O)^1 • Z) = 0 := by
      ext i j
      change residueMap p ((p : O)^1 * Z i j) = _
      simp
    change (residueMap p).mapMatrix B = (residueMap p).mapMatrix (B + (p : O)^1 • Z)
    rw [map_add,vanish,add_zero]
  · rintro ⟨B,hB,eq⟩
    have zero : (X-B).map (residueMap p) = 0 := by
      change (residueMap p).mapMatrix (X-B) = _
      rw [map_sub,eq,sub_self]
    obtain ⟨T,hT⟩ := divide_reduction (X-B) zero
    refine Submodule.mem_sup.mpr ⟨B,hB,(p : O) • T,
      ⟨T,by change (p : O)^1 • T = _; rw [pow_one]⟩,?_⟩
    rw [← hT]
    abel

/-- In the internal residue of one target the product is zero. This
does not discard its representative at the doubled depth. -/
theorem transverseOrder_square_zero (t : ℕ) (ht : 0 < t) (X Z : L) :
    (targetOrderModulus A d t).mkQ (((p : O)^t • X) * ((p : O)^t • Z)) = 0 := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  let U := (p : O)^t • ((p : O)^(t-1) • (X*Z))
  have mem : U ∈ targetOrderLattice A d t :=
    show U ∈ R ⊔ matrixDepthLattice (p := p) t from
      (le_sup_right : matrixDepthLattice (p := p) t ≤ _) ⟨_,rfl⟩
  refine Submodule.mem_map.mpr ⟨U,mem,?_⟩
  change (p : O) • U = _
  simp only [U,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_add]
  rw [← pow_succ',show (t+(t-1))+1 = t+t by omega]

/-- Equality of the two input classes is exactly a saturated shift
and a residue multiple, with the representatives still in the
original matrix lattice. -/
theorem transverse_representative_eq_iff {M t : ℕ} (ht : M < t)
    (clears : ∀ B ∈ S, (p : O)^M • B ∈ R) (X X' : L) :
    transverseOrderRead A d t X' = transverseOrderRead A d t X ↔
      ∃ B ∈ S, ∃ C : L, X' = X + B + (p : O) • C := by
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,transverseOrderRead_kernel A d ht clears]
  constructor
  · intro mem
    obtain ⟨B,hB,T,hT,e⟩ := Submodule.mem_sup.mp mem
    obtain ⟨C,rfl⟩ := hT
    change B + (p : O)^1 • C = X'-X at e
    refine ⟨B,hB,C,?_⟩
    rw [pow_one] at e
    rw [add_assoc,e]
    abel
  · rintro ⟨B,hB,C,rfl⟩
    refine Submodule.mem_sup.mpr ⟨B,hB,(p : O) • C,⟨C,?_⟩,?_⟩
    · change (p : O)^1 • C = _
      rw [pow_one]
    · abel

/-- The ambiguity of the divided product contains every transverse
direction already for a shift by one, on the same input class. -/
theorem transverse_product_ambiguity {M t : ℕ} (ht : M < t)
    (clears : ∀ B ∈ S, (p : O)^M • B ∈ R) (X Z : L) :
    transverseOrderRead A d t (X+1) = transverseOrderRead A d t X ∧
      transverseOrderRead A d (2*t) ((X+1)*Z) -
        transverseOrderRead A d (2*t) (X*Z) = transverseOrderRead A d (2*t) Z := by
  have one : transverseOrderRead A d t 1 = 0 := by
    apply LinearMap.mem_ker.mp
    rw [transverseOrderRead_kernel A d ht clears]
    exact Submodule.mem_sup.mpr ⟨1,(inside D).one_mem,0,Submodule.zero_mem _,add_zero _⟩
  constructor
  · rw [map_add,one,add_zero]
  · rw [add_mul,one_mul,map_add,add_sub_cancel_left]

private theorem matrixMorphism_comp (E F : Four ℤ) :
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
  simp only [row,Finset.smul_sum,← mul_smul,Matrix.mul_apply,Finset.sum_smul]
  exact Finset.sum_comm

/-- Equality of descended morphisms is stronger than equality of their
transverse readings. A whole geometric map fixes its integer matrix. -/
theorem targetOrder_coefficient_unique (t : ℕ) (E F : Four ℤ)
    (eq : towerMatrixMap A E ≫ (q) t = towerMatrixMap A F ≫ (q) t) : E = F := by
  let Q := projectOrbit A d.basis H t
  have point (x : Quad A) : Q (integerTupleMap A E x) = Q (integerTupleMap A F x) := by
    apply (geometricGroupEquiv A d H t).injective
    apply Additive.toMul.injective
    change (pointProjection A d H t (integerTupleMap A E x)).toMul =
      (pointProjection A d H t (integerTupleMap A F x)).toMul
    rw [point_projection_map,point_projection_map]
    change orderedPoint A (integerTupleMap A E x) ≫ (q) t =
      orderedPoint A (integerTupleMap A F x) ≫ (q) t
    rw [← towerMatrixMap_ordered A E x,
      ← towerMatrixMap_ordered A F x,Category.assoc,Category.assoc,eq]
  let U : L := E.map (Int.castRingHom O)
  let V : L := F.map (Int.castRingHom O)
  have equal (k : ℕ) : matrixPoints A d.basis k U = matrixPoints A d.basis k V := by
    have e := point (matrixPoints A d.basis (k+t) (1 : L))
    rw [integerTupleMap_matrixPoints,integerTupleMap_matrixPoints,mul_one,mul_one] at e
    have mem : matrixPoints A d.basis (k+t) (U-V) ∈ orbitKernel A d.basis H t := by
      apply (project_zero A d.basis H _ _).mp
      change Q (pointsHom A d.basis (k+t) (U-V)) = _
      rw [map_sub,map_sub,sub_eq_zero]
      exact e
    have killed := orbit_killed A d.basis H t _ mem
    have drop : p^t • matrixPoints A d.basis (k+t) (U-V) =
        matrixPoints A d.basis k (U-V) :=
      funext fun i => Tate.drop (Tate.synth d.basis ((U-V) i)) t k
    rw [drop] at killed
    change pointsHom A d.basis k (U-V) = 0 at killed
    rw [map_sub,sub_eq_zero] at killed
    exact killed
  ext i j
  apply (Int.cast_injective : Function.Injective (fun w : ℤ => (w : O)))
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  have e := trace_residue_of_equal_tuple A d (single j i 1) U V k (equal k)
  simpa [Matrix.trace_single_mul,U,V] using e

private theorem scaled_matrix_descends (t : ℕ) (X : Four ℤ) :
    ∃ (f : (Y) t ⟶ (Y) t) (_ : IsMonHom f),
      (q) t ≫ f = towerMatrixMap A (((p : ℤ)^t) • X) ≫ (q) t := by
  apply (towerMatrixMap_endomorphism_iff_raw A d t _).mpr
  refine ⟨0,X.map (Int.castRingHom O),Submodule.zero_mem _,?_⟩
  ext i j
  change (((p : ℤ)^t * X i j : ℤ) : O) = 0 + (p : O)^t * (X i j : O)
  rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,zero_add]

private theorem matrixMorphism_power (E : Four ℤ) (n : ℕ) :
    (towerMatrixMap A E)^n = towerMatrixMap A ((n : ℤ) • E) := by
  apply (sourceCoords A (totalObject A)).injective
  rw [coords_power]
  simp only [towerMatrixMap,Equiv.apply_symm_apply]
  funext i
  change n • (∑ j, E i j • sourceCoords A (totalObject A) (𝟙 _) j) =
    ∑ j, ((n : ℤ)*E i j) • sourceCoords A (totalObject A) (𝟙 _) j
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul,natCast_zsmul]

/-- Every original integer input has a family of scaled lifts on the
whole tower. At an earlier target its later coefficient is the
indicated power of the earlier geometric map. -/
theorem scaled_geometric_cross_precision (X : Four ℤ) :
    ∃ f : ∀ m : ℕ, (Y) m ⟶ (Y) m,
      (∀ m, IsMonHom (f m)) ∧
      (∀ m, (q) m ≫ f m = towerMatrixMap A (((p : ℤ)^m) • X) ≫ (q) m) ∧
      ∀ (m j : ℕ), ((f m) ^ (p^j : ℕ)) ≫ matchedForward A d m j =
        matchedForward A d m j ≫ f (m+j) := by
  choose f hf desc using fun m => scaled_matrix_descends A d m X
  refine ⟨f,hf,desc,fun m j => ?_⟩
  have lower : (q) m ≫ ((f m) ^ (p^j : ℕ)) =
      towerMatrixMap A (((p : ℤ)^(m+j)) • X) ≫ (q) m := by
    rw [MonObj.comp_pow,desc,← MonObj.pow_comp,matrixMorphism_power A,
      Int.natCast_pow,smul_smul,← pow_add,Nat.add_comm j m]
  have : EffectiveEpi ((q) m).left := quotient_effective A d H m
  have : Epi ((q) m) := Over.epi_of_epi_left _
  apply (cancel_epi ((q) m)).mp
  rw [← Category.assoc,lower,Category.assoc,matchedForward_factor,
    ← Category.assoc ((q) m),matchedForward_factor,desc]

/-- An absorbed integral shift, divided by one power of p, uses a
single matrix that descends at every target. -/
theorem absorbed_integer_shift_all_targets {M t : ℕ} (ht : M < t)
    (clears : ∀ B ∈ S, (p : O)^M • B ∈ R)
    (B : Four ℤ) (hB : B.map (Int.castRingHom O) ∈ S) :
    ∀ n : ℕ, ∃ (g : (Y) n ⟶ (Y) n) (_ : IsMonHom g),
      (q) n ≫ g = towerMatrixMap A (((p : ℤ)^(t-1)) • B) ≫ (q) n := by
  intro n
  apply (towerMatrixMap_endomorphism_iff_raw A d n _).mpr
  have mem : (p : O)^(t-1) • B.map (Int.castRingHom O) ∈ R := by
    obtain ⟨d',eq⟩ := Nat.exists_eq_add_of_le (show M ≤ t-1 by omega)
    rw [eq,add_comm M d',pow_add,mul_smul]
    exact (R).smul_mem _ (clears _ hB)
  refine ⟨_,0,mem,?_⟩
  rw [smul_zero,add_zero]
  ext i j
  change (((p : ℤ)^(t-1) * B i j : ℤ) : O) = (p : O)^(t-1) * (B i j : O)
  rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast]

/-- A single divided integer shift works at all targets exactly when
its original coefficient belongs to the saturation. Congruence in the
first residue field alone only suffices for equality of input classes. -/
theorem absorbed_integer_shift_all_targets_iff {M t : ℕ} (ht : M < t)
    (clears : ∀ B ∈ S, (p : O)^M • B ∈ R) (B : Four ℤ) :
    (∀ n : ℕ, ∃ (g : (Y) n ⟶ (Y) n) (_ : IsMonHom g),
      (q) n ≫ g = towerMatrixMap A (((p : ℤ)^(t-1)) • B) ≫ (q) n) ↔
    B.map (Int.castRingHom O) ∈ S := by
  refine ⟨?_,absorbed_integer_shift_all_targets A d ht clears B⟩
  intro desc
  let E := ((p : ℤ)^(t-1)) • B
  have z : carrierMatrix A d (E.map (Int.castRingHom O)) = 0 := by
    apply Subtype.ext
    funext n
    obtain ⟨U,Z,hU,eq⟩ := (towerMatrixMap_endomorphism_iff_raw A d n E).mp (desc n)
    have hU' : carrierMatrix A d U = 0 := by
      apply LinearMap.mem_ker.mp
      rw [carrier_kernel]
      exact raw_subset_saturation A d hU
    have value : (carrierMatrix A d (E.map (Int.castRingHom O))).val n = 0 := by
      apply (Tate.kernel _ n).mpr
      exact ⟨carrierMatrix A d Z,by rw [eq,map_add,map_smul,hU',zero_add]⟩
    exact value
  have mem : E.map (Int.castRingHom O) ∈ S := by
    rw [← carrier_kernel]
    exact LinearMap.mem_ker.mpr z
  apply inside_cancel D _ (t-1)
  have eq : (p : O)^(t-1) • B.map (Int.castRingHom O) = E.map (Int.castRingHom O) := by
    ext i j
    change (p : O)^(t-1) * (B i j : O) = (((p : ℤ)^(t-1) * B i j : ℤ) : O)
    rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  rw [eq]
  exact mem

/-- The ambiguity is present for the fixed primitive trace at every
target beyond the delay. It survives at the second target. -/
theorem positive_transverse_lift_ambiguity (rank : carrierRank A d ≠ 0) :
    ∃ (W X : L), (W * X).trace = 1 ∧
      (∀ B ∈ S, (W * B).trace = 0) ∧
      ∀ M t : ℕ, M < t → (∀ B ∈ S, (p : O)^M • B ∈ R) →
        transverseOrderRead A d t 0 = transverseOrderRead A d t 1 ∧
          transverseOrderRead A d (2*t) (0*X) ≠ transverseOrderRead A d (2*t) (1*X) := by
  obtain ⟨i,W,hit,ann,_⟩ := rank_pos_primitive_paired_trace A d d.basis rank
  let X := contractionConjugation (contractionBasisChange A d d.basis) (contractionGenerator O i)
  refine ⟨W,X,hit,ann,fun M t ht clears => ?_⟩
  refine ⟨?_ ,?_⟩
  · simpa only [zero_add] using (transverse_product_ambiguity A d ht clears 0 X).1.symm
  · rw [zero_mul,one_mul]
    intro eq
    have mem := LinearMap.mem_ker.mpr (eq.symm.trans (map_zero _))
    rw [transverseOrderRead_kernel A d (show M < 2*t by omega) clears] at mem
    obtain ⟨B,hB,Z,hZ,e⟩ := Submodule.mem_sup.mp mem
    obtain ⟨T,rfl⟩ := hZ
    have zero := congrArg (residueMap p) (show (W*X).trace = 1 from hit)
    change B + (p : O)^1 • T = X at e
    rw [← e,mul_add,Matrix.trace_add,ann B hB,zero_add,Matrix.mul_smul,Matrix.trace_smul,
      smul_eq_mul,map_mul,map_pow,map_one] at zero
    simp at zero

/-- The three scaled operands give actual geometric endomorphisms at
the input target. Their integral composition has a lift at the triple
depth. The forward diagram retains the product of the original
representatives, with its full power of p. -/
theorem transverse_geometric_triple_descent (t : ℕ) (X B Z : Four ℤ) :
    ∃ (f g h : (Y) t ⟶ (Y) t) (_ : IsMonHom f) (_ : IsMonHom g) (_ : IsMonHom h)
      (u : (Y) (t+(t+t)) ⟶ (Y) (t+(t+t))) (_ : IsMonHom u),
      (q) t ≫ f = towerMatrixMap A (((p : ℤ)^t) • X) ≫ (q) t ∧
      (q) t ≫ g = towerMatrixMap A (((p : ℤ)^t) • B) ≫ (q) t ∧
      (q) t ≫ h = towerMatrixMap A (((p : ℤ)^t) • Z) ≫ (q) t ∧
      (q) (t+(t+t)) ≫ u = towerMatrixMap A (((p : ℤ)^(t+(t+t))) • (X*B*Z)) ≫
        (q) (t+(t+t)) ∧
      h ≫ g ≫ f ≫ matchedForward A d t (t+t) = matchedForward A d t (t+t) ≫ u := by
  obtain ⟨f,hf,ef⟩ := scaled_matrix_descends A d t X
  obtain ⟨g,hg,eg⟩ := scaled_matrix_descends A d t B
  obtain ⟨h,hh,eh⟩ := scaled_matrix_descends A d t Z
  obtain ⟨u,hu,eu⟩ := scaled_matrix_descends A d (t+(t+t)) (X*B*Z)
  refine ⟨f,g,h,hf,hg,hh,u,hu,ef,eg,eh,eu,?_⟩
  have : EffectiveEpi ((q) t).left := quotient_effective A d H t
  have : Epi ((q) t) := Over.epi_of_epi_left _
  apply (cancel_epi ((q) t)).mp
  calc
    _ = towerMatrixMap A (((p : ℤ)^t) • Z) ≫
        towerMatrixMap A (((p : ℤ)^t) • B) ≫
          towerMatrixMap A (((p : ℤ)^t) • X) ≫ (q) (t+(t+t)) := by
      rw [← Category.assoc ((q) t),eh,Category.assoc,
        ← Category.assoc ((q) t),eg,Category.assoc,
        ← Category.assoc ((q) t),ef,Category.assoc,matchedForward_factor]
    _ = towerMatrixMap A (((p : ℤ)^(t+(t+t))) • (X*B*Z)) ≫ (q) (t+(t+t)) := by
      simp only [← Category.assoc,matrixMorphism_comp A]
      congr 2
      simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,pow_add,mul_assoc]
    _ = _ := by rw [← eu,← Category.assoc,matchedForward_factor]

/-- A transverse integral input first descends with the whole power of
p of the target. Shallower scaling cannot give its geometric lift. -/
theorem transverse_shallow_scale_excluded (t a : ℕ) (lt : a < t) (X : Four ℤ)
    (live : stableDigit A d ((residueMap p).mapMatrix (X.map (Int.castRingHom O))) ≠ 0) :
    ¬ ∃ (f : (Y) t ⟶ (Y) t) (_ : IsMonHom f),
      (q) t ≫ f = towerMatrixMap A (((p : ℤ)^a) • X) ≫ (q) t := by
  intro lifts
  obtain ⟨B,C,hB,eq⟩ := (towerMatrixMap_endomorphism_iff_raw A d t _).mp lifts
  let U := X.map (Int.castRingHom O)
  have h : (p : O)^a • U = B + (p : O)^t • C := by
    rw [← eq]
    ext i j
    change (p : O)^a * (X i j : O) = (((p : ℤ)^a * X i j : ℤ) : O)
    rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  have scale : (p : O)^a • (U-(p : O)^(t-a) • C) = B := by
    rw [smul_sub,smul_smul,← pow_add,Nat.add_sub_of_le lt.le,h,add_sub_cancel_right]
  have sub : U-(p : O)^(t-a) • C ∈ inside D := by
    apply inside_cancel D _ a
    rw [scale]
    exact raw_subset_saturation A d hB
  apply live
  rw [← AddMonoidHom.mem_ker,stable_kernel]
  let red : L →+* Four (ZMod p) := (residueMap p).mapMatrix
  have zero : red ((p : O)^(t-a) • C) = 0 := by
    ext i j
    change residueMap p ((p : O)^(t-a) * C i j) = _
    simp [zero_pow (show t-a ≠ 0 by omega)]
  refine ⟨U-(p : O)^(t-a) • C,sub,?_⟩
  change red (U-(p : O)^(t-a) • C) = red U
  rw [map_sub,zero,sub_zero]

/-- On the triple target the full signed variation in three absorbed
shifts has zero transverse coefficient. The unshifted product has
not been identified with any of these differences. -/
theorem transverse_three_absorbed_shifts {M t : ℕ} (ht : M < t)
    (clears : ∀ B ∈ S, (p : O)^M • B ∈ R)
    (X U Z B C D' : L) (hB : B ∈ S) (hC : C ∈ S) (hD : D' ∈ S) :
    let T := transverseOrderRead A d (t+(t+t))
    T ((X+B)*(U+C)*(Z+D')) - T (X*(U+C)*(Z+D')) -
        T ((X+B)*U*(Z+D')) - T ((X+B)*(U+C)*Z) +
        T (X*U*(Z+D')) + T (X*(U+C)*Z) + T ((X+B)*U*Z) - T (X*U*Z) = 0 := by
  intro T
  have zero : T (B*C*D') = 0 := by
    apply LinearMap.mem_ker.mp
    change B*C*D' ∈ (transverseOrderRead A d (t+(t+t))).ker
    rw [transverseOrderRead_kernel A d (show M < t+(t+t) by omega) clears]
    exact Submodule.mem_sup.mpr
      ⟨_,(inside D).mul_mem ((inside D).mul_mem hB hC) hD,0,Submodule.zero_mem _,add_zero _⟩
  simp only [add_mul,mul_add,map_add]
  rw [← zero]
  abel


section Automorphisms

local notation "K" => orbitKernel A d.basis H

private theorem matrixMorphism_one : towerMatrixMap A (1 : Four ℤ) = 𝟙 (totalObject A) := by
  apply (sourceCoords A (totalObject A)).injective
  funext i
  have h := congrFun (towerMatrixMap_read A (1 : Four ℤ) (𝟙 (totalObject A))) i
  rw [Category.id_comp] at h
  change _ = ∑ j, (1 : Four ℤ) i j • sourceCoords A (totalObject A) (𝟙 _) j at h
  simpa [Matrix.one_apply,ite_smul] using h

private theorem matrixAction_inverse (u : (Four ℤ)ˣ) (x : Quad A) :
    integerTupleMap A (↑u⁻¹) (integerTupleMap A (↑u) x) = x := by
  apply ordered_inj A
  rw [← towerMatrixMap_ordered A,← towerMatrixMap_ordered A,
    Category.assoc,matrixMorphism_comp A,Units.inv_mul,matrixMorphism_one A,Category.comp_id]

/-- The geometric automorphism specified by an integral invertible
matrix, where that matrix descends. -/
def MatrixAutoAt (t : ℕ) (u : (Four ℤ)ˣ) : Prop :=
  ∃ f : (Y) t ≅ (Y) t, IsMonHom f.hom ∧
    (q) t ≫ f.hom = towerMatrixMap A (↑u) ≫ (q) t

/-- Preserving the finite descent kernel in one direction already
preserves it in both directions for an invertible integer matrix. -/
theorem matrixAutoAt_iff_raw (t : ℕ) (u : (Four ℤ)ˣ) :
    MatrixAutoAt A d t u ↔
      ∃ B C : Four O, B ∈ R ∧ (↑u : Four ℤ).map (Int.castRingHom O) = B + (p : O)^t • C := by
  constructor
  · rintro ⟨f,hf,ef⟩
    exact (towerMatrixMap_endomorphism_iff_raw A d t _).mp ⟨f.hom,hf,ef⟩
  · intro raw
    obtain ⟨f,hf,ef⟩ := (towerMatrixMap_endomorphism_iff_raw A d t _).mpr raw
    have pres (x : Quad A) (hx : x ∈ (K) t) : integerTupleMap A (↑u) x ∈ (K) t := by
      let Q := projectOrbit A d.basis H t
      have eq : Q (integerTupleMap A (↑u) x) = quotientReading A d f (Q x) := by
        apply (geometricGroupEquiv A d H t).injective
        apply Additive.toMul.injective
        change (pointProjection A d H t (integerTupleMap A (↑u) x)).toMul =
          (geometricGroupEquiv A d H t (quotientReading A d f (Q x))).toMul
        have read : (geometricGroupEquiv A d H t (quotientReading A d f (Q x))).toMul =
            (geometricGroupEquiv A d H t (Q x)).toMul ≫ f :=
          congrArg Additive.toMul ((geometricGroupEquiv A d H t).apply_symm_apply _)
        rw [read]
        change (pointProjection A d H t (integerTupleMap A (↑u) x)).toMul =
          (pointProjection A d H t x).toMul ≫ f
        rw [point_projection_map,point_projection_map]
        change orderedPoint A (integerTupleMap A (↑u) x) ≫ (q) t =
          orderedPoint A x ≫ (q) t ≫ f
        rw [← towerMatrixMap_ordered A,Category.assoc,ef]
      rw [(project_zero A d.basis H _ _).mpr hx,map_zero] at eq
      exact (project_zero A d.basis H _ _).mp eq
    let fK (x : (K) t) : (K) t := ⟨integerTupleMap A (↑u) x.val,pres x.val x.property⟩
    have inj : Function.Injective fK := by
      intro a b h
      apply Subtype.ext
      have e := congrArg (fun x : (K) t => integerTupleMap A (↑u⁻¹) x.val) h
      change integerTupleMap A (↑u⁻¹) (integerTupleMap A (↑u) a.val) =
        integerTupleMap A (↑u⁻¹) (integerTupleMap A (↑u) b.val) at e
      rwa [matrixAction_inverse A u,matrixAction_inverse A u] at e
    let : Finite ((K) t) := kernel_finite A d.basis H t
    let := Fintype.ofFinite ((K) t)
    have invPres (x : Quad A) (hx : x ∈ (K) t) :
        integerTupleMap A (↑u⁻¹) x ∈ (K) t := by
      obtain ⟨y,e⟩ := Finite.surjective_of_injective inj ⟨x,hx⟩
      have h : integerTupleMap A (↑u) y.val = x := congrArg Subtype.val e
      rw [← h,matrixAction_inverse A u]
      exact y.property
    obtain ⟨g,hg,eg⟩ := towerMatrixMap_descends A d (↑u⁻¹) t invPres
    have : EffectiveEpi ((q) t).left := quotient_effective A d H t
    have : Epi ((q) t) := Over.epi_of_epi_left _
    refine ⟨⟨f,g,?_,?_⟩,hf,ef⟩
    · apply (cancel_epi ((q) t)).mp
      rw [← Category.assoc,ef,Category.assoc,eg,← Category.assoc,matrixMorphism_comp A,
        Units.inv_mul,matrixMorphism_one A,Category.id_comp,Category.comp_id]
    · apply (cancel_epi ((q) t)).mp
      rw [← Category.assoc,eg,Category.assoc,ef,← Category.assoc,matrixMorphism_comp A,
        Units.mul_inv,matrixMorphism_one A,Category.id_comp,Category.comp_id]

/-- For a specified geometric automorphism at the lower target, a
commuting lift at the upper target must have the very same integral
matrix. This is where arbitrary geometric lifts are restricted by
scalarity. -/
theorem matrixAuto_lift_iff (sc : scalarEndomorphisms A) (m j : ℕ) (u : (Four ℤ)ˣ)
    (f : (Y) m ≅ (Y) m) (ef : (q) m ≫ f.hom = towerMatrixMap A (↑u) ≫ (q) m) :
    (∃ g : (Y) (m+j) ≅ (Y) (m+j), IsMonHom g.hom ∧
      f.hom ≫ matchedForward A d m j = matchedForward A d m j ≫ g.hom) ↔
      MatrixAutoAt A d (m+j) u := by
  constructor
  · rintro ⟨g,hg,eg⟩
    let := hg
    obtain ⟨E,_,_,top,_,_,_⟩ := scalar_endomorphism_cross_precision A d sc m j g.hom
    have same : towerMatrixMap A (↑u) ≫ (q) (m+j) =
        towerMatrixMap A E ≫ (q) (m+j) := by
      calc
        _ = (towerMatrixMap A (↑u) ≫ (q) m) ≫ matchedForward A d m j := by
          rw [Category.assoc,matchedForward_factor]
        _ = (q) (m+j) ≫ g.hom := by
          rw [← ef,Category.assoc,eg,← Category.assoc,matchedForward_factor]
        _ = _ := top
    exact ⟨g,hg,(targetOrder_coefficient_unique A d (m+j) _ _ same).symm ▸ top⟩
  · rintro ⟨g,hg,eg⟩
    have : EffectiveEpi ((q) m).left := quotient_effective A d H m
    have : Epi ((q) m) := Over.epi_of_epi_left _
    refine ⟨g,hg,(cancel_epi ((q) m)).mp ?_⟩
    rw [← Category.assoc,ef,Category.assoc,matchedForward_factor,
      ← Category.assoc ((q) m),matchedForward_factor,eg]

/-- Cross-depth criterion on the complete normalized coefficient,
rather than only on the leading bracket. -/
theorem matrixAuto_depth_criterion {M t : ℕ} (ht : M ≤ t)
    (clears : ∀ B ∈ S, (p : O)^M • B ∈ R)
    (h : ℕ) (u : (Four ℤ)ˣ) (X : Four ℤ)
    (eu : (↑u : Four ℤ) = 1 + ((p : ℤ)^t) • X) :
    MatrixAutoAt A d (t+h) u ↔
      ∃ B ∈ S, ∃ C : L, X.map (Int.castRingHom O) = B + (p : O)^h • C := by
  have one : (1 : L) ∈ R :=
    Submodule.subset_span ⟨1,map_one ((integralDual d.basis (action A)).comp (H).subtype)⟩
  have cast : ((↑u : Four ℤ).map (Int.castRingHom O)) =
      1 + (p : O)^t • X.map (Int.castRingHom O) := by
    rw [eu]
    let red : Four ℤ →+* L := (Int.castRingHom O).mapMatrix
    change red (1 + ((p : ℤ)^t) • X) = _
    rw [map_add,map_one]
    congr 1
    ext i j
    change (((p : ℤ)^t * X i j : ℤ) : O) = (p : O)^t * (X i j : O)
    rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  rw [matrixAutoAt_iff_raw A d,cast]
  constructor
  · rintro ⟨B,C,hB,eq⟩
    let Z := X.map (Int.castRingHom O) - (p : O)^h • C
    have scale : (p : O)^t • Z = B - 1 := by
      dsimp [Z]
      rw [smul_sub,smul_smul,← pow_add]
      change (p : O)^t • X.map (Int.castRingHom O) - (p : O)^(t+h) • C = _
      calc
        _ = (1 + (p : O)^t • X.map (Int.castRingHom O)) -
            (p : O)^(t+h) • C - 1 := by abel
        _ = B + (p : O)^(t+h) • C - (p : O)^(t+h) • C - 1 :=
          congrArg (fun W : Four O => W - (p : O)^(t+h) • C - 1) eq
        _ = _ := by rw [add_sub_cancel_right]
    have mem : Z ∈ inside D := by
      apply inside_cancel D _ t
      rw [scale]
      exact raw_subset_saturation A d ((R).sub_mem hB one)
    exact ⟨Z,mem,C,by dsimp [Z]; abel⟩
  · rintro ⟨B,hB,C,eq⟩
    have mem : (p : O)^t • B ∈ R := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [add_comm M n,pow_add,mul_smul]
      exact (R).smul_mem _ (clears B hB)
    refine ⟨1+(p : O)^t • B,C,(R).add_mem one mem,?_⟩
    rw [eq,smul_add,smul_smul,← pow_add,add_assoc]

/-- A nilpotent shear keeps its exact inverse, including in residue
characteristic two. -/
def squareZeroShear (a : ℤ) (X : Four ℤ) (zero : X*X = 0) : (Four ℤ)ˣ where
  val := 1 + a • X
  inv := 1 - a • X
  val_inv := by
    simp only [mul_sub,add_mul,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,
      zero,smul_zero,add_zero,add_sub_cancel_right]
  inv_val := by
    simp only [sub_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,
      zero,smul_zero,sub_zero]
    abel

/-- The actual nonlinear commutator. This factorization retains every
higher term before any residue read. -/
theorem squareZeroShear_commutator (a b : ℤ) (U V : Four ℤ) (hU : U*U=0) (hV : V*V=0) :
    let x := squareZeroShear a U hU
    let y := squareZeroShear b V hV
    (↑(x*y*x⁻¹*y⁻¹) : Four ℤ) =
      1 + (a*b) • ((U*V-V*U)*(1-a•U)*(1-b•V)) := by
  intro x y
  let X : Four ℤ := x
  let Z : Four ℤ := y
  let X' : Four ℤ := ↑x⁻¹
  let Z' : Four ℤ := ↑y⁻¹
  have xi : X*X' = 1 := x.val_inv
  have zi : Z*Z' = 1 := y.val_inv
  have diff : X*Z-Z*X = (a*b) • (U*V-V*U) := by
    change (1+a•U)*(1+b•V)-(1+b•V)*(1+a•U) = _
    simp only [add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,smul_sub,mul_comm b a]
    abel
  change X*Z*X'*Z' = 1 + (a*b) • ((U*V-V*U)*X'*Z')
  rw [← smul_mul_assoc,← smul_mul_assoc,← diff,sub_mul,sub_mul,
    mul_assoc Z X X',xi,mul_one,zi]
  abel

private theorem shear_descends_below (m t : ℕ) (le : m ≤ t) (X : Four ℤ) (hx : X*X=0) :
    MatrixAutoAt A d m (squareZeroShear ((p : ℤ)^t) X hx) := by
  have one : (1 : L) ∈ R :=
    Submodule.subset_span ⟨1,map_one ((integralDual d.basis (action A)).comp (H).subtype)⟩
  apply (matrixAutoAt_iff_raw A d m _).mpr
  refine ⟨1,(p : O)^(t-m) • X.map (Int.castRingHom O),one,?_⟩
  change (1 + ((p : ℤ)^t) • X).map (Int.castRingHom O) = _
  rw [smul_smul,← pow_add,Nat.add_sub_of_le le]
  ext i j
  change (((1 : Four ℤ) i j + (p : ℤ)^t * X i j : ℤ) : O) =
    (1 : L) i j + (p : O)^t * (X i j : O)
  rw [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  simp [Matrix.one_apply]

/-- A surviving shear acts by a geometric automorphism at its own
target. It has no lift even at the next target. -/
theorem transverse_shear_first_failure (t : ℕ) (X : Four ℤ) (hx : X*X=0)
    (live : stableDigit A d ((residueMap p).mapMatrix (X.map (Int.castRingHom O))) ≠ 0) :
    MatrixAutoAt A d t (squareZeroShear ((p : ℤ)^t) X hx) ∧
      ¬ MatrixAutoAt A d (t+1) (squareZeroShear ((p : ℤ)^t) X hx) := by
  refine ⟨shear_descends_below A d t t le_rfl X hx,?_⟩
  intro h
  obtain ⟨B,C,hB,eq⟩ := (matrixAutoAt_iff_raw A d _ _).mp h
  have one : (1 : L) ∈ R :=
    Submodule.subset_span ⟨1,map_one ((integralDual d.basis (action A)).comp (H).subtype)⟩
  apply transverse_shallow_scale_excluded A d (t+1) t (Nat.lt_succ_self _) X live
  apply (towerMatrixMap_endomorphism_iff_raw A d _ _).mpr
  refine ⟨B-1,C,(R).sub_mem hB one,?_⟩
  let red : Four ℤ →+* L := (Int.castRingHom O).mapMatrix
  change red (1 + ((p : ℤ)^t) • X) = _ at eq
  rw [map_add,map_one] at eq
  change red (((p : ℤ)^t) • X) = _
  calc
    _ = (1+red (((p : ℤ)^t) • X)) - 1 := by abel
    _ = _ := by rw [eq]; abel

private def shearBracketCoefficient (t s : ℕ) (U V : Four ℤ) : Four ℤ :=
  (U*V-V*U) * (1-((p : ℤ)^t) • U) * (1-((p : ℤ)^s) • V)

/-- The commutator descends at the sum of the two depths. Its exact
further lift is governed by the whole divided commutator coefficient. -/
theorem geometric_shear_commutator_depth {M t s : ℕ} (hm : M ≤ t+s)
    (clears : ∀ B ∈ S, (p : O)^M • B ∈ R)
    (U V : Four ℤ) (hU : U*U=0) (hV : V*V=0) (h : ℕ) :
    let x := squareZeroShear ((p : ℤ)^t) U hU
    let y := squareZeroShear ((p : ℤ)^s) V hV
    MatrixAutoAt A d (t+s+h) (x*y*x⁻¹*y⁻¹) ↔
      ∃ B ∈ S, ∃ C : L,
        (shearBracketCoefficient (p := p) t s U V).map (Int.castRingHom O) =
          B + (p : O)^h • C := by
  intro x y
  apply matrixAuto_depth_criterion A d hm clears
  simpa only [pow_add,shearBracketCoefficient] using
    squareZeroShear_commutator ((p : ℤ)^t) ((p : ℤ)^s) U V hU hV

/-- At the first depth beyond the sum of the side depths, only the
bracket digit remains. The higher terms have already been retained
over the integers in the full lift criterion. -/
theorem geometric_shear_commutator_first_digit {M t s : ℕ} (hm : M ≤ t+s)
    (ht : 0 < t) (hs : 0 < s) (clears : ∀ B ∈ S, (p : O)^M • B ∈ R)
    (U V : Four ℤ) (hU : U*U=0) (hV : V*V=0) :
    let x := squareZeroShear ((p : ℤ)^t) U hU
    let y := squareZeroShear ((p : ℤ)^s) V hV
    MatrixAutoAt A d (t+s) (x*y*x⁻¹*y⁻¹) ∧
      (MatrixAutoAt A d (t+s+1) (x*y*x⁻¹*y⁻¹) ↔
        stableDigit A d ((residueMap p).mapMatrix ((U*V-V*U).map (Int.castRingHom O))) = 0) := by
  intro x y
  let Z := shearBracketCoefficient (p := p) t s U V
  constructor
  · exact (geometric_shear_commutator_depth A d hm clears U V hU hV 0).mpr
      ⟨0,Submodule.zero_mem _,Z.map (Int.castRingHom O),by simp [Z]⟩
  · have reduce : (residueMap p).mapMatrix (Z.map (Int.castRingHom O)) =
        (residueMap p).mapMatrix ((U*V-V*U).map (Int.castRingHom O)) := by
      let red : Four ℤ →+* Four (ZMod p) :=
        ((residueMap p).mapMatrix).comp (Int.castRingHom O).mapMatrix
      change red ((U*V-V*U)*(1-((p : ℤ)^t) • U)*(1-((p : ℤ)^s) • V)) =
        red (U*V-V*U)
      have vanish (n : ℕ) (hn : 0 < n) (X : Four ℤ) : red (((p : ℤ)^n) • X) = 0 := by
        ext i j
        change residueMap p ((((p : ℤ)^n * X i j : ℤ)) : O) = _
        simp [Int.cast_mul,Int.cast_pow,Int.cast_natCast,map_pow,zero_pow (Nat.ne_of_gt hn)]
      simp only [map_mul,map_sub,map_one,vanish t ht,vanish s hs,sub_zero,mul_one]
    have step : MatrixAutoAt A d (t+s+1) (x*y*x⁻¹*y⁻¹) ↔
        ∃ B ∈ S, ∃ C : L, Z.map (Int.castRingHom O) = B + (p : O)^1 • C :=
      geometric_shear_commutator_depth A d hm clears U V hU hV 1
    rw [step,← reduce,
      ← transverseOrderRead_zero_iff_digit A d (show M < t+s+1 by omega) clears,
      ← LinearMap.mem_ker,transverseOrderRead_kernel A d (show M < t+s+1 by omega) clears]
    constructor
    · rintro ⟨B,hB,C,eq⟩
      exact Submodule.mem_sup.mpr ⟨B,hB,_,⟨C,rfl⟩,eq.symm⟩
    · intro mem
      obtain ⟨B,hB,C,hC,eq⟩ := Submodule.mem_sup.mp mem
      obtain ⟨C,rfl⟩ := hC
      exact ⟨B,hB,C,eq.symm⟩

private theorem matrixAuto_inv_diagram (m : ℕ) (u : (Four ℤ)ˣ) (f : (Y) m ≅ (Y) m)
    (ef : (q) m ≫ f.hom = towerMatrixMap A (↑u) ≫ (q) m) :
    (q) m ≫ f.inv = towerMatrixMap A (↑u⁻¹) ≫ (q) m := by
  calc
    _ = (towerMatrixMap A (↑u⁻¹) ≫ towerMatrixMap A (↑u)) ≫ (q) m ≫ f.inv := by
      rw [matrixMorphism_comp A,Units.mul_inv,matrixMorphism_one A,Category.id_comp]
    _ = _ := by rw [Category.assoc,← Category.assoc (towerMatrixMap A (↑u)) ((q) m),
      ← ef,Category.assoc,f.hom_inv_id,Category.comp_id]

/-- The lift test can be applied to the commutator of the actual lower
automorphisms, with its four legs composed before any quotient read. -/
theorem geometric_commutator_rectangle (sc : scalarEndomorphisms A) (m j : ℕ)
    (u v : (Four ℤ)ˣ) (f g : (Y) m ≅ (Y) m) [IsMonHom f.hom] [IsMonHom g.hom]
    (ef : (q) m ≫ f.hom = towerMatrixMap A (↑u) ≫ (q) m)
    (eg : (q) m ≫ g.hom = towerMatrixMap A (↑v) ≫ (q) m) :
    let rect := g.symm.trans (f.symm.trans (g.trans f))
    (∃ H' : (Y) (m+j) ≅ (Y) (m+j), IsMonHom H'.hom ∧
      rect.hom ≫ matchedForward A d m j = matchedForward A d m j ≫ H'.hom) ↔
        MatrixAutoAt A d (m+j) (u*v*u⁻¹*v⁻¹) := by
  intro rect
  have diag : (q) m ≫ rect.hom = towerMatrixMap A (↑(u*v*u⁻¹*v⁻¹)) ≫ (q) m := by
    change (q) m ≫ g.inv ≫ f.inv ≫ g.hom ≫ f.hom = _
    rw [← Category.assoc ((q) m),matrixAuto_inv_diagram A d m v g eg,Category.assoc,
      ← Category.assoc ((q) m),matrixAuto_inv_diagram A d m u f ef,Category.assoc,
      ← Category.assoc ((q) m),eg,Category.assoc,ef]
    simp only [← Category.assoc,matrixMorphism_comp A,Units.val_mul,mul_assoc]
  exact matrixAuto_lift_iff A d sc m j _ rect diag

/-- Scalarity makes conjugation by every geometric automorphism at a
target of depth at least two trivial to two residue digits. The
comparison is of the original matrices, before any trace read. -/
theorem scalar_geometric_conjugation_two_digits (sc : scalarEndomorphisms A) (l : ℕ)
    (f : (Y) (2+l) ≅ (Y) (2+l)) [IsMonHom f.hom] :
    ∃ u : (Four ℤ)ˣ,
      (q) (2+l) ≫ f.hom = towerMatrixMap A (↑u) ≫ (q) (2+l) ∧
      ∀ X : Four ℤ, ∃ C : Four O,
        ((↑u * X * ↑u⁻¹ - X) : Four ℤ).map (Int.castRingHom O) = (p : O)^2 • C := by
  obtain ⟨E,_,_,ef,_,_,_⟩ := scalar_endomorphism_cross_precision A d sc (2+l) 0 f.hom
  obtain ⟨F,_,_,eg,_,_,_⟩ := scalar_endomorphism_cross_precision A d sc (2+l) 0 f.inv
  change (q) (2+l) ≫ f.hom = towerMatrixMap A E ≫ (q) (2+l) at ef
  change (q) (2+l) ≫ f.inv = towerMatrixMap A F ≫ (q) (2+l) at eg
  have inverse (U V : Four ℤ) (g : (Y) (2+l) ≅ (Y) (2+l))
      (eh : (q) (2+l) ≫ g.hom = towerMatrixMap A U ≫ (q) (2+l))
      (ei : (q) (2+l) ≫ g.inv = towerMatrixMap A V ≫ (q) (2+l)) : V*U = 1 := by
    apply targetOrder_coefficient_unique A d (2+l)
    rw [← matrixMorphism_comp A,Category.assoc,← ei,← Category.assoc,← eh,Category.assoc,
      g.hom_inv_id,Category.comp_id,matrixMorphism_one A,Category.id_comp]
  let u : (Four ℤ)ˣ := ⟨E,F,inverse F E f.symm eg ef,inverse E F f ef eg⟩
  have law (z : Quad A) : quotientReading A d f.hom
      ((projectOrbit A d.basis H (2+l)) z) =
        (projectOrbit A d.basis H (2+l)) (p^0 • integerTupleMap A E z) := by
    apply (geometricGroupEquiv A d H (2+l)).injective
    apply Additive.toMul.injective
    rw [pow_zero,one_nsmul]
    have read :
        (geometricGroupEquiv A d H (2+l)
          (quotientReading A d f.hom (projectOrbit A d.basis H (2+l) z))).toMul =
            (pointProjection A d H (2+l) z).toMul ≫ f.hom :=
      congrArg Additive.toMul ((geometricGroupEquiv A d H (2+l)).apply_symm_apply _)
    rw [read]
    change (pointProjection A d H (2+l) z).toMul ≫ f.hom =
      (pointProjection A d H (2+l) (integerTupleMap A E z)).toMul
    rw [point_projection_map,point_projection_map]
    change (orderedPoint A z ≫ (q) (2+l)) ≫ f.hom =
      orderedPoint A (integerTupleMap A E z) ≫ (q) (2+l)
    rw [← towerMatrixMap_ordered A,Category.assoc,Category.assoc,ef]
  obtain ⟨a,B,e⟩ := normalizedTraceProbe_scalar_mod_two A d l 0 f.hom E law
  refine ⟨u,ef,fun X => ?_⟩
  let red : Four ℤ →+* Four O := (Int.castRingHom O).mapMatrix
  have inv : red E * red F = 1 := by rw [← map_mul,inverse F E f.symm eg ef,map_one]
  have e' : red E = (a : O) • (1 : Four O) + (p : O)^2 • B := e
  refine ⟨(B * red X - red X * B) * red F,?_⟩
  change red (E*X*F-X) = _
  rw [map_sub,map_mul,map_mul]
  calc
    _ = (red E * red X - red X * red E) * red F := by
      rw [sub_mul,mul_assoc (red X),inv,mul_one]
    _ = _ := by
      rw [e']
      simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
      have diff : (a : O) • red X + (p : O)^2 • (B * red X) -
          ((a : O) • red X + (p : O)^2 • (red X * B)) =
          (p : O)^2 • (B * red X - red X * B) := by rw [smul_sub]; abel
      rw [diff,Matrix.smul_mul]

private theorem primitive_shear_label_depth {M t : ℕ} (ht : M ≤ t)
    (clears : ∀ B ∈ S, (p : O)^M • B ∈ R) (h : ℕ) (z : ℤ)
    (X : Four ℤ) (hx : X*X=0) (W : L)
    (hit : (W * X.map (Int.castRingHom O)).trace = 1) (ann : ∀ B ∈ S, (W*B).trace = 0) :
    MatrixAutoAt A d (t+h) (squareZeroShear (((p : ℤ)^t)*z) X hx) ↔ (p : ℤ)^h ∣ z := by
  let u := squareZeroShear (((p : ℤ)^t)*z) X hx
  have eu : (↑u : Four ℤ) = 1 + ((p : ℤ)^t) • (z • X) := by
    change 1 + ((p : ℤ)^t*z) • X = _
    rw [mul_smul]
  rw [matrixAuto_depth_criterion A d ht clears h u (z • X) eu]
  have e : (z • X).map (Int.castRingHom O) = (z : O) • X.map (Int.castRingHom O) := by
    ext i j
    exact Int.cast_mul _ _
  rw [e]
  constructor
  · rintro ⟨B,hB,C,eq⟩
    have tr := congrArg (fun E : L => (W*E).trace) eq
    rw [Matrix.mul_smul,Matrix.trace_smul,hit,smul_eq_mul,mul_one,mul_add,
      Matrix.trace_add,ann B hB,zero_add,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] at tr
    have div : (PadicInt.toZModPow (p := p) h) (z : O) = 0 := by
      rw [tr,map_mul]
      have vanishes : (PadicInt.toZModPow (p := p) h) ((p : O)^h) = 0 := by
        rw [← RingHom.mem_ker,PadicInt.ker_toZModPow]
        exact Ideal.subset_span rfl
      rw [vanishes,zero_mul]
    rwa [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_pow] at div
  · rintro ⟨c,rfl⟩
    refine ⟨0,Submodule.zero_mem _,(c : O) • X.map (Int.castRingHom O),?_⟩
    rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,zero_add,mul_smul]

private theorem transverse_off_diagonal (rank : carrierRank A d ≠ 0) :
    ∃ i j : Index, i ≠ j ∧ stableDigit A d (single i j (1 : ZMod p)) ≠ 0 := by
  classical
  let : Nontrivial Index := ⟨⟨Sum.inl 0, Sum.inr 0, by simp⟩⟩
  by_contra! no
  let T := residueTraceAlgebra A d
  have off (i j : Index) (ne : i ≠ j) : single i j (1 : ZMod p) ∈ T := by
    have e := AddMonoidHom.mem_ker.mpr (no i j ne)
    rw [stable_kernel] at e
    exact e
  have all (i j : Index) : single i j (1 : ZMod p) ∈ T := by
    by_cases e : i = j
    · subst j
      obtain ⟨l,hl⟩ := exists_ne i
      have pair := T.mul_mem (off i l hl.symm) (off l i hl)
      rwa [Matrix.single_mul_single_same,one_mul] at pair
    · exact off i j e
  apply rank
  apply (carrierRank_spec A d).1.mpr
  apply readable_full A d
  apply top_unique
  intro X _
  change X ∈ T
  rw [Matrix.matrix_eq_sum_single X]
  apply (T.toSubmodule).sum_mem
  intro i _
  apply (T.toSubmodule).sum_mem
  intro j _
  rw [show single i j (X i j) = X i j • (single i j 1 : Four (ZMod p)) by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]]
  exact (T.toSubmodule).smul_mem _ (all i j)

private theorem intermediate_indices (i k : Index) (ne : i ≠ k) :
    ∃ m n : Index, m ≠ n ∧ m ≠ i ∧ m ≠ k ∧ n ≠ i ∧ n ≠ k := by
  classical
  let remaining : Finset Index := Finset.univ \ {i,k}
  have card : remaining.card = 2 := by
    dsimp [remaining]
    rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ]
    simp [Index,ne]
  obtain ⟨m,n,hm,hn,e⟩ := Finset.one_lt_card_iff.mp (by rw [card]; decide : 1 < remaining.card)
  have h1 := (Finset.mem_sdiff.mp hm).2
  have h2 := (Finset.mem_sdiff.mp hn).2
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h1 h2
  exact ⟨m,n,e,h1.1,h1.2,h2.1,h2.2⟩

private theorem indexed_shear_coefficients (i k m n : Index)
    (ik : i ≠ k) (mn : m ≠ n) (mi : m ≠ i) (mk : m ≠ k) (ni : n ≠ i) (nk : n ≠ k)
    (a b : ℤ) :
    let U := single i m 1 + a • (single i n 1 : Four ℤ)
    let V := single n k 1 - b • (single m k 1 : Four ℤ)
    let Z : Four ℤ := single i k 1
    U*U = 0 ∧ V*V = 0 ∧ Z*Z = 0 ∧ U*V = (a-b) • Z ∧ V*U = 0 ∧ Z*U = 0 ∧ Z*V = 0 := by
  dsimp only
  simp only [add_mul,mul_add,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.single_mul_single_of_ne _ _ _ _ mi,
    Matrix.single_mul_single_of_ne _ _ _ _ ni,
    Matrix.single_mul_single_of_ne _ _ _ _ mk.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ nk.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ ik.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ mn,
    Matrix.single_mul_single_of_ne _ _ _ _ mn.symm,
    Matrix.single_mul_single_same,one_mul,smul_zero,zero_add,add_zero,sub_zero,
    sub_smul,and_true]

/-- A positive rank yields a family of actual commutator lift tests
whose two independent integer labels are compared in one operation.
The comparison is at the divided depth, for every residue precision. -/
theorem primitive_geometric_lift_comparison (sc : scalarEndomorphisms A)
    (rank : carrierRank A d ≠ 0) :
    ∃ M : ℕ, ∃ W : L, ∃ U V : ℤ → Four ℤ,
      ∃ Z : Four ℤ, (W * Z.map (Int.castRingHom O)).trace = 1 ∧
        (∀ B ∈ S, (W*B).trace = 0) ∧
        ∀ t ≥ M, ∀ a b : ℤ,
        ∃ (f g : (Y) t ≅ (Y) t) (_ : IsMonHom f.hom) (_ : IsMonHom g.hom),
          (q) t ≫ f.hom = towerMatrixMap A (1+((p : ℤ)^t) • U a) ≫ (q) t ∧
          (q) t ≫ g.hom = towerMatrixMap A (1+((p : ℤ)^t) • V b) ≫ (q) t ∧
          ∀ h : ℕ, let rect := g.symm.trans (f.symm.trans (g.trans f))
            (∃ H' : (Y) (t+(t+h)) ≅ (Y) (t+(t+h)), IsMonHom H'.hom ∧
              rect.hom ≫ matchedForward A d t (t+h) = matchedForward A d t (t+h) ≫ H'.hom) ↔
                (p : ℤ)^h ∣ a-b := by
  obtain ⟨i,k,ik,live⟩ := transverse_off_diagonal A d rank
  obtain ⟨m,n,mn,mi,mk,ni,nk⟩ := intermediate_indices i k ik
  obtain ⟨M,clears⟩ := transverse_saturation_delay A d
  let Z : Four ℤ := single i k 1
  have reduce : (residueMap p).mapMatrix (Z.map (Int.castRingHom O)) =
      single i k (1 : ZMod p) := by
    change ((Z.map (Int.castRingHom O)).map (residueMap p)) = _
    rw [show Z = single i k (1 : ℤ) from rfl, Matrix.map_single,Matrix.map_single,map_one,map_one]
  obtain ⟨W,hit,ann⟩ := primitive_trace_of_stableDigit A d
    (Z.map (Int.castRingHom O)) (by rw [reduce]; exact live)
  let U (a : ℤ) : Four ℤ := single i m 1 + a • single i n 1
  let V (b : ℤ) : Four ℤ := single n k 1 - b • single m k 1
  refine ⟨M,W,U,V,Z,hit,ann,fun t ht a b => ?_⟩
  have coeff := indexed_shear_coefficients i k m n ik mn mi mk ni nk a b
  obtain ⟨hU,hV,hZ,uv,vu,zu,zv⟩ := coeff
  let x := squareZeroShear ((p : ℤ)^t) (U a) hU
  let y := squareZeroShear ((p : ℤ)^t) (V b) hV
  obtain ⟨f,hf,ef⟩ := shear_descends_below A d t t le_rfl (U a) hU
  obtain ⟨g,hg,eg⟩ := shear_descends_below A d t t le_rfl (V b) hV
  let := hf
  let := hg
  refine ⟨f,g,hf,hg,ef,eg,fun h => ?_⟩
  have word : x*y*x⁻¹*y⁻¹ = squareZeroShear (((p : ℤ)^(t+t))*(a-b)) Z hZ := by
    apply Units.ext
    have e := squareZeroShear_commutator ((p : ℤ)^t) ((p : ℤ)^t) (U a) (V b) hU hV
    change (↑(x*y*x⁻¹*y⁻¹) : Four ℤ) =
      1 + ((p : ℤ)^t*(p : ℤ)^t) • (((U a)*(V b)-(V b)*(U a))*
        (1-((p : ℤ)^t) • U a)*(1-((p : ℤ)^t) • V b)) at e
    rw [e,uv,vu,sub_zero,Matrix.smul_mul,Matrix.smul_mul,mul_sub,mul_sub,
      mul_one,mul_one,Matrix.mul_smul,zu,smul_zero,sub_zero,Matrix.mul_smul,zv,smul_zero,
      sub_zero,smul_smul,pow_add]
    rfl
  have comp := geometric_commutator_rectangle A d sc t (t+h) x y f g ef eg
  exact comp.trans (by
    rw [word,← Nat.add_assoc]
    exact primitive_shear_label_depth A d (show M ≤ t+t by omega) clears h (a-b) Z hZ W hit ann)


/-- The unit-label rectangle in its original integer coordinates.
These nilpotent directions realize the same detector without
discarding any term of the geometric commutator. -/
theorem primitive_ordered_rectangle_datum (rank : carrierRank A d ≠ 0) :
    ∃ M : ℕ, ∃ (U V Z : Four ℤ) (hZ : Z*Z = 0),
      U*U = 0 ∧ V*V = 0 ∧ U*V = Z ∧ V*U = 0 ∧ Z*U = 0 ∧ Z*V = 0 ∧
      ∀ t ≥ M, ∀ h : ℕ, ∀ z : ℤ,
      MatrixAutoAt A d (t+h) (squareZeroShear (((p : ℤ)^t)*z) Z hZ) ↔ (p : ℤ)^h ∣ z := by
  obtain ⟨i,k,ik,live⟩ := transverse_off_diagonal A d rank
  obtain ⟨m,n,mn,mi,mk,ni,nk⟩ := intermediate_indices i k ik
  obtain ⟨M,clears⟩ := transverse_saturation_delay A d
  let Z : Four ℤ := single i k 1
  have reduce : (residueMap p).mapMatrix (Z.map (Int.castRingHom O)) =
      single i k (1 : ZMod p) := by
    change ((Z.map (Int.castRingHom O)).map (residueMap p)) = _
    rw [show Z = single i k (1 : ℤ) from rfl, Matrix.map_single,Matrix.map_single,map_one,map_one]
  obtain ⟨W,hit,ann⟩ := primitive_trace_of_stableDigit A d
    (Z.map (Int.castRingHom O)) (by rw [reduce]; exact live)
  let U : Four ℤ := single i m 1 + (1 : ℤ) • single i n 1
  let V : Four ℤ := single n k 1 - (0 : ℤ) • single m k 1
  obtain ⟨hU,hV,hZ,uv,vu,zu,zv⟩ := indexed_shear_coefficients i k m n ik mn mi mk ni nk 1 0
  refine ⟨M,U,V,Z,hZ,hU,hV,?_,vu,zu,zv,fun t ht h z => ?_⟩
  · simpa only [U,V,Z,one_smul,zero_smul,sub_zero] using uv
  · exact primitive_shear_label_depth A d ht clears h z Z hZ W hit ann

end Automorphisms
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
