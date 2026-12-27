/- Ravel Project, various models.
A section of the stable lattice quotient and its geometric Tate readings. -/
import Foundations.Substitutions.Geometry.StableLatticeQuotient
import Foundations.Substitutions.Evolution.FaceTate
import Foundations.Substitutions.AdelicSadic.Translation
import Foundations.Substitutions.AdelicSadic.Factor
import Foundations.Substitutions.AdelicSadic.Volumes
import Foundations.Substitutions.AdelicSadic.PrimeReadback
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AdelicReadback
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FibreImage
import Foundations.NumberTheory.AbelianSurfaces.Scalar.HistoryRepresentation

namespace Foundations.Substitutions.OracleRealization
open PisotSpec PisotSpec.AdelicSadic PisotSpec.AdelicSadic.SadicGeomContext
open Foundations.Substitutions.Geometry.StableLatticeQuotient
open Foundations.NumberTheory.AbelianSurfaces.Scalar
open Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
attribute [local instance] discrete_residue
variable {n : ℕ} [NeZero n] {F : Family n} (ctx : SadicGeomContext n F)
local notation "E" => Ambient F.mat
local notation "Z" => Fin n → ℤ

def stable : StableLatticeQuotientData (E) (E) where
  zeroSubgroup := ctx.periods
  lattice := ctx.lattice
  stableEval := {
    toFun := ctx.phase
    map_zero' := ctx.phase_id (by simp [psiR])
    map_add' := ctx.phase_add
    continuous_toFun := ctx.phase_cont }
  zero_maps_to_lattice := fun _ h => h
  lattice_closed := ctx.lattice_closed

theorem stable_exact : (stable ctx).zeroSubgroup = (stable ctx).modStableEval.ker := by
  ext x
  change ctx.phase x ∈ ctx.lattice ↔ QuotientAddGroup.mk' ctx.lattice (ctx.phase x) = 0
  rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']

theorem stable_faithful : Function.Injective (stable ctx).quotientMap :=
  (stable ctx).quotientMap_injective_of_exact_kernel (stable_exact ctx)

/-- Use axis j to balance the integral carry. -/
def carry (j : Fin n) (x : E) : Z :=
  let v : Z := fun i => ⌊ctx.straighten x i⌋
  v - Pi.single j (indexSum v)

theorem carry_zero (j : Fin n) (x : E) : indexSum (carry ctx j x) = 0 := by
  simp [carry,indexSum,Finset.sum_sub_distrib,Pi.single_apply]

theorem carry_add (j : Fin n) (x : E) (v : Z) (hv : indexSum v = 0) :
    carry ctx j (x + ctx.liftAddress v) = carry ctx j x + v := by
  have lin : ctx.straighten (x + ctx.liftAddress v) =
      ctx.straighten x + ctx.straighten (ctx.liftAddress v) := by
    simp only [straighten, Prod.fst_add, Pi.add_apply, Finset.sum_add_distrib, add_div, add_smul]
    abel
  let z : Z := fun i => ⌊ctx.straighten x i⌋
  have h : (fun i => ⌊ctx.straighten (x + ctx.liftAddress v) i⌋) = z + v := by
    funext i
    rw [lin,ctx.straighten_lift v hv,Pi.add_apply,Int.floor_add_intCast]
    rfl
  have idx : indexSum (z + v) = indexSum z := by
    unfold indexSum at *
    simp only [Pi.add_apply,Finset.sum_add_distrib,hv,add_zero]
  unfold carry
  rw [h]
  change z + v - Pi.single j (indexSum (z+v)) = z - Pi.single j (indexSum z) + v
  rw [idx]
  abel

def restack (j : Fin n) : ((E) ⧸ ctx.lattice) → (E) :=
  Quotient.lift (fun x => x - ctx.liftAddress (carry ctx j x)) (by
    intro x y e
    have eq : (x : (E) ⧸ ctx.lattice) = (y : (E) ⧸ ctx.lattice) := Quotient.sound e
    obtain ⟨v,hv,h⟩ := (show ∃ v : Z, indexSum v = 0 ∧ ctx.liftAddress v = x-y from
      by change x-y ∈ ctx.lattice; rw [sub_eq_neg_add]; exact QuotientAddGroup.eq.mp eq.symm)
    rw [show x = y + ctx.liftAddress v by rw [h]; abel,carry_add ctx j y v hv,ctx.lift_add]
    abel)

def representative (j : Fin n) (x : ctx.GroupSpace) : E :=
  restack ctx j ((stable ctx).quotientMap x)

theorem section_project (j : Fin n) (x : ctx.GroupSpace) :
    ctx.project (representative ctx j x) = x := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective ctx.periods x
  change ctx.project (ctx.phase y - ctx.liftAddress (carry ctx j (ctx.phase y))) = ctx.project y
  rw [map_sub,ctx.project_phase,ctx.project_lift _ j,carry_zero,zero_smul ℤ (ctx.project (ctx.tick j)),sub_zero]

def normalized (j : Fin n) (v : Z) : Z := v - carry ctx j (ctx.liftAddress v)

theorem address_rep (j : Fin n) (v : Z) :
    representative ctx j (ctx.project (ctx.liftAddress v)) =
      ctx.liftAddress (normalized ctx j v) := by
  change ctx.phase (ctx.liftAddress v) - ctx.liftAddress (carry ctx j (ctx.phase (ctx.liftAddress v))) = _
  rw [ctx.phase_id (psiR_proj _ _ _ ctx.huv),normalized,ctx.lift_sub]

theorem address_read (j : Fin n) (v : Z) (k : ℕ) :
    read F.mat k (representative ctx j (ctx.project (ctx.liftAddress v))).2 =
      residue F.mat k (normalized ctx j v) := by
  rw [address_rep]
  rfl

/-- Exact formula used for the integral address chart in the executable. -/
theorem straight_address (v : Z) (i : Fin n) :
    ctx.straighten (ctx.liftAddress v) i =
      (v i : ℝ) - (indexSum v : ℝ) / (∑ a, ctx.u a) * ctx.u i := by
  let r := psiR ctx.v (fun a => (v a : ℝ)) / psiR ctx.v ctx.u
  have total : (∑ a, (ctx.liftAddress v).1 a) =
      (indexSum v : ℝ) - r * ∑ a, ctx.u a := by
    change (∑ a, ((v a : ℝ) - r * ctx.u a)) = _
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum,indexSum,Int.cast_sum]
  unfold straighten
  rw [total,sub_div,mul_div_cancel_right₀ _ ctx.u_sum_ne_zero]
  change (v i : ℝ) - r * ctx.u i - ((indexSum v : ℝ) / (∑ a, ctx.u a) - r) * ctx.u i = _
  ring

def rounded (v : Z) (i : Fin n) : ℤ :=
  ⌈(indexSum v : ℝ) / (∑ a, ctx.u a) * ctx.u i⌉

theorem normalized_eq (j : Fin n) (v : Z) :
    normalized ctx j v = rounded ctx v +
      Pi.single j (indexSum v - indexSum (rounded ctx v)) := by
  have h : (fun i => ⌊ctx.straighten (ctx.liftAddress v) i⌋) = v - rounded ctx v := by
    funext i
    rw [straight_address, sub_eq_add_neg, Int.floor_intCast_add, Int.floor_neg]
    rfl
  unfold normalized carry
  rw [h]
  change v - ((v - rounded ctx v) - Pi.single j (indexSum (v - rounded ctx v))) = _
  rw [show indexSum (v - rounded ctx v) = indexSum v - indexSum (rounded ctx v) by
    simp [indexSum,Finset.sum_sub_distrib]]
  abel

/-- A vector lost by the real projection is parallel to the expanding direction.
Being lost in the completion as well makes it integrally divisible at every depth. -/
theorem address_injective : Function.Injective ctx.liftAddress := by
  intro a b e
  let z := a-b
  have h : ctx.liftAddress z = 0 := (ctx.lift_sub _ _).trans (sub_eq_zero.mpr e)
  let v : Fin n → ℝ := fun i => z i
  have hu : v = psiR ctx.v v • ctx.ubar := by
    have q : proj ctx.u ctx.v v = 0 := congrArg Prod.fst h
    rw [proj,div_eq_mul_inv] at q
    rw [ubar,smul_smul]
    exact sub_eq_zero.mp q
  have grow (k : ℕ) : realPower F.mat k *ᵥ v = F.beta^k • v := by
    calc
      _ = realPower F.mat k *ᵥ (psiR ctx.v v • ctx.ubar) := congrArg _ hu
      _ = F.beta^k • v := by
        rw [Matrix.mulVec_smul,ctx.ubar_power,smul_comm,← hu]
  apply sub_eq_zero.mp
  funext i
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt |v i| ctx.hβ
  have zero : diagonal F.mat z = 0 := congrArg Prod.snd h
  have rr : residue F.mat k z = residue F.mat k 0 := by
    rw [← read_diag,zero,map_zero,map_zero]
  obtain ⟨w,hw⟩ := (residue_eq F.mat k _ _).mp rr
  rw [sub_zero] at hw
  let w' : Fin n → ℝ := fun i => w i
  have he : realPower F.mat k *ᵥ w' = v := by
    funext j
    change (∑ t, ((F.mat^k) j t : ℝ) * (w t : ℝ)) = (z j : ℝ)
    rw [← hw]
    simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul]
  have eq : F.beta^k • w' = v := by
    apply Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
        (real_nonsingular F.mat F.nonsingular k)))
    rw [Matrix.mulVec_smul,he,grow]
  have small : |(w i : ℝ)| < 1 := by
    have t : F.beta ^ k * (w i : ℝ) = v i := congrFun eq i
    rw [← t,abs_mul,abs_of_pos (pow_pos (zero_lt_one.trans ctx.hβ) k)] at hk
    exact lt_of_mul_lt_mul_left (by simpa only [mul_one] using hk)
      (pow_pos (zero_lt_one.trans ctx.hβ) k).le
  have wi : w i = 0 := by
    have t : |w i| < (1:ℤ) := by exact_mod_cast small
    rw [abs_lt] at t
    omega
  have t : F.beta ^ k * (w i : ℝ) = (z i : ℝ) := congrFun eq i
  rw [wi,Int.cast_zero,mul_zero] at t
  change z i = 0
  exact_mod_cast t.symm

theorem normalized_eq_iff (j : Fin n) (v w : Z) :
    normalized ctx j v = normalized ctx j w ↔
    ctx.project (ctx.liftAddress v) = ctx.project (ctx.liftAddress w) := by
  constructor
  · intro h
    have e := congrArg ctx.project ((address_rep ctx j v).trans
      ((congrArg ctx.liftAddress h).trans (address_rep ctx j w).symm))
    rwa [section_project,section_project] at e
  · intro h
    have same := (address_rep ctx j v).symm.trans
      ((congrArg (representative ctx j) h).trans (address_rep ctx j w))
    exact address_injective ctx same

variable {p : ℕ} [Fact p.Prime]
local notation "O" => ℤ_[p]
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (d : FirstLevel A p)

def row (p : ℕ) [Fact p.Prime] (b : Fin n) : (Z) →+ ℤ_[p] where
  toFun z := z b
  map_zero' := Int.cast_zero
  map_add' _ _ := Int.cast_add _ _

def basisMatrix (p : ℕ) [Fact p.Prime] (X : Four ℤ) : Four ℤ_[p] :=
  X.map (Int.castRingHom ℤ_[p])

/-- The actual target is a thread of points modulo the eventual orbit kernel. -/
def observed (j b : Fin n) (v : Z) (X : Four ℤ) (l : ℕ) : StableTate A d :=
  matrixHistory F A d (row p b) l (basisMatrix p X)
    (exitEquiv F l (normalized ctx j v))

theorem observed_projected (j b : Fin n) (v : Z) (X : Four ℤ) (l m : ℕ) :
    observed ctx A d j b v X l =
      projectedReading F A d (row p b) l m (fun i => Tate.synth d.basis (basisMatrix p X i))
        (exitEquiv F l (normalized ctx j v)) := by
  rw [projected_matrix]
  rfl

theorem observed_matrix (j b : Fin n) (v : Z) (X : Four ℤ) (l : ℕ) :
    observed ctx A d j b v X l =
      carrierMatrix A d (((normalized ctx j v b : ℤ) : O) • basisMatrix p X) := by
  rw [map_smul]
  rfl

theorem observed_digit (j b : Fin n) (v : Z) (X : Four ℤ) (l k : ℕ) :
    (observed ctx A d j b v X l).val k =
      stableRead A d (fun i => ∑ t : Index,
        ((↑(normalized ctx j v b * X i t) : ZMod (p^k)).val) • (d.basis t).val k) := by
  rw [observed_matrix]
  apply congrArg (stableRead A d)
  funext i
  rw [matrixPoints, Tate.synth_level]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Tate.digit,Matrix.smul_apply,smul_eq_mul,basisMatrix,Matrix.map_apply,
    Int.coe_castRingHom,map_mul,map_intCast,Int.cast_mul]

theorem observed_drop (j b : Fin n) (v : Z) (X : Four ℤ) (l k r : ℕ) :
    p^r • (observed ctx A d j b v X l).val (k+r) =
      (observed ctx A d j b v X l).val k := Tate.drop _ _ _


theorem observed_invariant (j b : Fin n) (v w : Z) (X : Four ℤ) (l : ℕ)
    (same : ctx.project (ctx.liftAddress v) = ctx.project (ctx.liftAddress w)) :
    observed ctx A d j b v X l = observed ctx A d j b w X l := by
  rw [observed,observed,(normalized_eq_iff ctx j v w).mpr same]

/-- Apply the finite residue character to the representative of any quotient
point, including points outside the integral orbit. -/
def transferResidue {M N : Matrix (Fin n) (Fin n) ℤ} (h : M = N) (k : ℕ) :
    Residue M k → Residue N k := by subst N; exact id

omit [NeZero n] in
theorem transfer_diag {M N : Matrix (Fin n) (Fin n) ℤ} (h : M = N) (k : ℕ) (v : Z) :
    transferResidue h k (residue M k v) = residue N k v := by
  subst N
  rfl

def detUnit (p : ℕ) [Fact p.Prime] (F : Family n) : ℤ_[p]ˣ :=
  PadicInt.unitCoeff (show (F.mat.det : ℤ_[p]) ≠ 0 by exact_mod_cast F.nonsingular)

def depth (p : ℕ) [Fact p.Prime] (F : Family n) := (F.mat.det : ℤ_[p]).valuation

omit [NeZero n] in
theorem cleared (p : ℕ) [Fact p.Prime] (a : F.ι) :
    ((F.subst a).mat.det : ℤ_[p]) * ↑(detUnit p F)⁻¹ = (p : ℤ_[p])^(depth p F) := by
  rw [F.same_mat]
  have h : (F.mat.det : ℤ_[p]) ≠ 0 := by exact_mod_cast F.nonsingular
  calc
    _ = (((detUnit p F : ℤ_[p]) * (p : ℤ_[p])^(depth p F))) * ↑(detUnit p F)⁻¹ :=
      congrArg (· * (↑(detUnit p F)⁻¹ : ℤ_[p])) (PadicInt.unitCoeff_spec h)
    _ = _ := by rw [mul_right_comm, Units.mul_inv,one_mul]

local notation "Q" => projectOrbit A d.basis (principalFrame A d.basis)

def phaseAt (a : F.ι) (j b : Fin n) (g : ctx.GroupSpace) (X : Four ℤ) (m k : ℕ) :=
  residuePhase A d (fun i => Tate.synth d.basis (basisMatrix p X i)) (F.subst a)
    b (depth p F) (↑(detUnit p F)⁻¹) (cleared p a) m k
    (transferResidue (F.same_mat a).symm k
      (read F.mat k (representative ctx j g).2))

def coefficient (p : ℕ) [Fact p.Prime] (j b : Fin n) (v : Z) (k : ℕ) : ℤ_[p] :=
  (↑(((F.mat^k).adjugate *ᵥ normalized ctx j v) b) : ℤ_[p]) *
    (↑(detUnit p F)⁻¹ : ℤ_[p]) ^ k

theorem phase_coordinates (a : F.ι) (j b : Fin n) (v : Z) (X : Four ℤ) (m k : ℕ) :
    phaseAt ctx A d a j b (ctx.project (ctx.liftAddress v)) X m k =
      (Q) m (matrixPoints A d.basis (depth p F * k)
        (coefficient ctx p j b v k • basisMatrix p X)) := by
  unfold phaseAt
  rw [address_read,transfer_diag]
  let x : Index → Integral A p := fun i => Tate.synth d.basis (basisMatrix p X i)
  change (((F.subst a).mat.adjugate ^ k *ᵥ normalized ctx j v) b) •
    liftedDigit A d x (depth p F) (↑(detUnit p F)⁻¹) m 0 k = _
  rw [F.same_mat,← Matrix.adjugate_pow,liftedDigit,zero_add,← map_zsmul]
  apply congrArg ((Q) m)
  funext i
  change (((F.mat^k).adjugate *ᵥ normalized ctx j v) b) • (((↑(detUnit p F)⁻¹ : O)^k • x i : Integral A p).val (depth p F * k)) =
    (Tate.synth d.basis (coefficient ctx p j b v k • basisMatrix p X i)).val (depth p F * k)
  rw [map_smul,← eval_integer,← mul_smul]
  rfl

theorem phase_stable (a : F.ι) (j b : Fin n) (v : Z) (X : Four ℤ) (m k : ℕ) :
    stableProjection A d m (phaseAt ctx A d a j b (ctx.project (ctx.liftAddress v)) X m k) =
      (coefficient ctx p j b v k • carrierMatrix A d (basisMatrix p X) :
        StableTate A d).val (depth p F * k) := by
  rw [phase_coordinates,← map_smul]
  rfl

theorem class_by_sum (j : Fin n) (v w : Z) :
    ctx.project (ctx.liftAddress v) = ctx.project (ctx.liftAddress w) ↔
      indexSum v = indexSum w := by
  constructor
  · intro h
    have total (u : Z) : indexSum (normalized ctx j u) = indexSum u := by
      unfold normalized
      rw [show indexSum (u - carry ctx j (ctx.liftAddress u)) =
        indexSum u - indexSum (carry ctx j (ctx.liftAddress u)) by
          simp [indexSum,Finset.sum_sub_distrib],carry_zero,sub_zero]
    rw [← total v,← total w,(normalized_eq_iff ctx j v w).mpr h]
  · intro h
    rw [ctx.project_lift v j,ctx.project_lift w j,h]

omit [NeZero n] in
theorem depth_eq (p : ℕ) [Fact p.Prime] (F : Family n) :
    depth p F = padicValInt p F.mat.det := by
  rw [depth,PadicInt.valuation,PadicInt.coe_intCast,Padic.valuation_intCast,Int.toNat_natCast]

def unitNumerator (p : ℕ) [Fact p.Prime] (F : Family n) (k : ℕ) :=
  (F.mat^k).det / (p : ℤ)^(depth p F*k)

omit [NeZero n] in
theorem unit_cast (p : ℕ) [Fact p.Prime] (F : Family n) (k : ℕ) :
    (unitNumerator p F k : ℤ_[p]) = (detUnit p F : ℤ_[p])^k := by
  have div : (p : ℤ)^(depth p F) ∣ F.mat.det :=
    (padicValInt_dvd_iff _ _).mpr (Or.inr (depth_eq p F).le)
  have e : unitNumerator p F k * (p : ℤ)^(depth p F*k) = F.mat.det^k := by
    rw [unitNumerator,Matrix.det_pow,pow_mul]
    exact Int.ediv_mul_cancel (pow_dvd_pow_of_dvd div k)
  have h : (F.mat.det : ℤ_[p]) ≠ 0 := by exact_mod_cast F.nonsingular
  have f := congrArg (fun t : ℤ => (t : ℤ_[p])) e
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] at f
  have spec : (F.mat.det : ℤ_[p]) = (detUnit p F : ℤ_[p]) * (p : ℤ_[p])^(depth p F) :=
    PadicInt.unitCoeff_spec h
  rw [spec,mul_pow,← pow_mul] at f
  exact mul_right_cancel₀ (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero :
    (p : ℤ_[p]) ≠ 0)) f

def phaseDigit (p : ℕ) [Fact p.Prime] (j b : Fin n) (v : Z) (k : ℕ) :
    ZMod (p^(depth p F*k)) :=
  ↑(((F.mat^k).adjugate *ᵥ normalized ctx j v) b) *
    (unitNumerator p F k : ZMod (p^(depth p F*k)))⁻¹

theorem coefficient_digit (p : ℕ) [Fact p.Prime] (j b : Fin n) (v : Z) (k : ℕ) :
    PadicInt.toZModPow (depth p F*k) (coefficient ctx p j b v k) =
      phaseDigit ctx p j b v k := by
  let f := PadicInt.toZModPow (p:=p) (depth p F*k)
  have u : (unitNumerator p F k : ZMod (p^(depth p F*k)))⁻¹ =
      f ((↑(detUnit p F)⁻¹ : ℤ_[p])^k) := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [← map_intCast f,unit_cast,← map_mul,← mul_pow,Units.mul_inv,one_pow,map_one]
  rw [phaseDigit,u,coefficient,map_mul,map_intCast]

theorem phase_digit_realization (a : F.ι) (j b : Fin n) (v : Z) (X : Four ℤ) (m k : ℕ) :
    phaseAt ctx A d a j b (ctx.project (ctx.liftAddress v)) X m k =
      (Q) m (fun i => ∑ t : Index,
        (phaseDigit ctx p j b v k * (X i t : ZMod (p^(depth p F*k)))).val •
          (d.basis t).val (depth p F*k)) := by
  rw [phase_coordinates]
  apply congrArg ((Q) m)
  funext i
  rw [matrixPoints,Tate.synth_level]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Tate.digit,Matrix.smul_apply,smul_eq_mul,basisMatrix,Matrix.map_apply,
    Int.coe_castRingHom,map_mul,map_intCast,coefficient_digit]

/-- An integral displacement identifies a difference of two points of the
infinite coding, independently of the origin chosen along the orbit. -/
theorem coded_difference (σ : ℕ → F.ι) (hn : 2 ≤ n) (j : Fin n)
    (w : ShiftSpace F σ) (v : Z) :
    ctx.codingMap σ hn j (iterateShift σ (indexSum v) w) - ctx.codingMap σ hn j w =
      ctx.project (ctx.liftAddress v) := by
  rw [ctx.coding_equiv,SadicGeomContext.orbit,add_sub_cancel_left,ctx.project_lift v j]

/-- One reading from an infinite orbit, with the original geometric quotient
as codomain, evaluated by the Oracle's integer coefficient rows. -/
theorem coded_tate_reading (σ : ℕ → F.ι) (hn : 2 ≤ n) (a : F.ι) (j b : Fin n)
    (w : ShiftSpace F σ) (v : Z) (X : Four ℤ) (m k : ℕ) :
    phaseAt ctx A d a j b
      (ctx.codingMap σ hn j (iterateShift σ (indexSum v) w) - ctx.codingMap σ hn j w) X m k =
      (Q) m (fun i => ∑ t : Index,
        (phaseDigit ctx p j b v k * (X i t : ZMod (p^(depth p F*k)))).val •
          (d.basis t).val (depth p F*k)) := by
  rw [coded_difference,phase_digit_realization]

theorem realized_iff (j b : Fin n) (v : Z) (X : Four ℤ) (l : ℕ) :
    observed ctx A d j b v X l = 0 ↔
      ∀ k, matrixPoints A d.basis k (((normalized ctx j v b : ℤ) : O) • basisMatrix p X)
        ∈ eventualKernel A d := by
  rw [observed_matrix]
  constructor
  · intro h k
    apply (stable_zero A d _).mp
    exact congrArg (fun z : StableTate A d => z.val k) h
  · intro h
    exact Subtype.ext (funext fun k => (stable_zero A d _).mpr (h k))


/-- At the principal level the kernel consists exactly of multiples of
the ordered basis tuple. Use the actual action on the ordered marking. -/
theorem kernel_two :
    orbitKernel A d.basis (principalFrame A d.basis) 2 =
      AddSubgroup.zmultiples (matrixPoints A d.basis 2 (1 : Four O)) := by
  have h1 : snapshot A d.basis 2 1 = matrixPoints A d.basis 2 (1 : Four O) := by
    simpa only [map_one, inv_one] using (matrix_orbit A d.basis 2 (1 : Galois)).symm
  rw [← h1,orbitKernel]
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨g,rfl⟩
    have act : stageAction A d.basis 2 g.val = stageAction A d.basis 2 1 :=
      (show stageAction A d.basis 2 g.val = 1 from g.property).trans (map_one _).symm
    have fixed : snapshot A d.basis 2 g.val = snapshot A d.basis 2 1 :=
      congrArg Subtype.val ((mark_faithful A d.basis 2 _ _).mpr act)
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1,(one_zsmul _).trans fixed.symm⟩
  · exact (AddSubgroup.zmultiples_le).mpr (AddSubgroup.subset_closure ⟨1,rfl⟩)

theorem matrix_read_eq (k : ℕ) (X Y : Four O) :
    matrixPoints A d.basis k X = matrixPoints A d.basis k Y ↔
      (PadicInt.toZModPow k).mapMatrix X = (PadicInt.toZModPow k).mapMatrix Y := by
  constructor
  · intro eq
    ext i j
    have same := coord_eq d.basis k (Tate.synth d.basis (X i)) (Tate.synth d.basis (Y i))
      (congrFun eq i) j
    rwa [synth_row,synth_row] at same
  · intro eq
    funext i
    simp only [matrixPoints,Tate.synth_level]
    refine Finset.sum_congr rfl fun t _ => ?_
    have e : PadicInt.toZModPow k (X i t) = PadicInt.toZModPow k (Y i t) :=
      congrFun (congrFun eq i) t
    rw [Tate.digit,Tate.digit,e]

def principalCode (p : ℕ) [Fact p.Prime] (X : Four ℤ_[p]) : Four (ZMod (p^2)) :=
  let U := (PadicInt.toZModPow 2).mapMatrix X
  let a : Index := Sum.inl 0
  U - U a a • (1 : Four (ZMod (p^2)))

theorem principal_zero (X : Four O) :
    (Q) 2 (matrixPoints A d.basis 2 X) = 0 ↔ principalCode p X = 0 := by
  rw [project_zero,kernel_two,AddSubgroup.mem_zmultiples_iff]
  have step (z : ℤ) :
      z • matrixPoints A d.basis 2 (1 : Four O) = matrixPoints A d.basis 2 ((z : O) • (1 : Four O)) := by
    rw [Int.cast_smul_eq_zsmul]
    exact (map_zsmul (pointsHom A d.basis 2) z 1).symm
  let R : Four O →+* Four (ZMod (p^2)) := (PadicInt.toZModPow (p:=p) 2).mapMatrix
  have scal (z : ℤ) : R ((z : O) • (1 : Four O)) = (z : ZMod (p^2)) • (1 : Four (ZMod (p^2))) := by
    rw [Int.cast_smul_eq_zsmul, map_zsmul,map_one,Int.cast_smul_eq_zsmul]
  change (∃ z : ℤ, z • matrixPoints A d.basis 2 (1 : Four O) = matrixPoints A d.basis 2 X) ↔ R X - (R X) (Sum.inl 0) (Sum.inl 0) • (1 : Four (ZMod (p^2))) = 0
  rw [sub_eq_zero]
  constructor
  · rintro ⟨z,e⟩
    rw [step,matrix_read_eq,scal] at e
    rw [← e]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  · intro e
    let r := R X (Sum.inl 0) (Sum.inl 0)
    refine ⟨r.val,?_⟩
    rw [step,matrix_read_eq,scal,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact e.symm

/-- Equality of native level-two codes is precisely equality in the
principal orbit quotient, for every first-level setup of the surface. -/
theorem principal_equal (X Y : Four O) :
    (Q) 2 (matrixPoints A d.basis 2 X) = (Q) 2 (matrixPoints A d.basis 2 Y) ↔
      principalCode p X = principalCode p Y := by
  have sub : matrixPoints A d.basis 2 X - matrixPoints A d.basis 2 Y =
      matrixPoints A d.basis 2 (X - Y) :=
    (map_sub (pointsHom A d.basis 2) _ _).symm
  have code : principalCode p (X - Y) = principalCode p X - principalCode p Y := by
    unfold principalCode
    simp only [map_sub, Matrix.sub_apply, sub_smul]
    abel
  rw [← sub_eq_zero,← map_sub,sub,principal_zero,code,sub_eq_zero]

/-- The code computed from the integral tensor, before any choice of a
particular system of geometric torsion points. -/
def nativeCode (p : ℕ) (j b : Fin n) (v : Z) (X : Four ℤ) : Four (ZMod (p^2)) :=
  let a : Index := Sum.inl 0
  let B := (Int.castRingHom (ZMod (p^2))).mapMatrix (normalized ctx j v b • X)
  B - B a a • (1 : Four (ZMod (p^2)))

theorem code_readout (j b : Fin n) (v : Z) (X : Four ℤ) :
    nativeCode ctx p j b v X =
      principalCode p (((normalized ctx j v b : ℤ) : O) • basisMatrix p X) := by
  have eq : (Int.castRingHom (ZMod (p^2))).mapMatrix (normalized ctx j v b • X) =
      (PadicInt.toZModPow 2).mapMatrix (((normalized ctx j v b : ℤ) : O) • basisMatrix p X) := by
    ext i t
    change ((normalized ctx j v b * X i t : ℤ) : ZMod (p^2)) =
      PadicInt.toZModPow 2 (((normalized ctx j v b : ℤ) : O) * (X i t : O))
    rw [map_mul,map_intCast,map_intCast,Int.cast_mul]
  unfold nativeCode principalCode
  rw [eq]

theorem native_equal (j b : Fin n) (v w : Z) (X Y : Four ℤ) :
    nativeCode ctx p j b v X = nativeCode ctx p j b w Y ↔
      (Q) 2 (matrixPoints A d.basis 2 (((normalized ctx j v b : ℤ) : O) • basisMatrix p X)) =
      (Q) 2 (matrixPoints A d.basis 2 (((normalized ctx j w b : ℤ) : O) • basisMatrix p Y)) := by
  rw [code_readout,code_readout,principal_equal]

open Foundations.Substitutions.Evolution

theorem balanced_entry (j b : Fin n) (v : Z) :
    FaceTate.balanced (indexSum v) (indexSum (rounded ctx v)) (rounded ctx v b)
      (decide (b = j)) = normalized ctx j v b := by
  rw [normalized_eq]
  simp [FaceTate.balanced,Pi.single_apply]

theorem executable_digit (r k : ℕ) (q x : ℤ) :
    (FaceTate.digit r k q x : ZMod (r^k)) = (q : ZMod (r^k)) * x := by
  rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff']
  exact Int.emod_emod _ _

theorem executable_principal (r : ℕ) (j b : Fin n) (v : Z) (X : Four ℤ) (i t : Index) :
    (FaceTate.principal r (normalized ctx j v b) (X i t) (X (Sum.inl 0) (Sum.inl 0))
      (decide (i = t)) : ZMod (r^2)) = nativeCode ctx r j b v X i t := by
  rw [FaceTate.principal,executable_digit]
  let q := normalized ctx j v b
  let a : Index := Sum.inl 0
  change _ = (((q • X) i t : ℤ) : ZMod (r^2)) -
    (((q • X) a a : ℤ) : ZMod (r^2)) • (1 : Four (ZMod (r^2))) i t
  rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    Int.cast_mul,Int.cast_mul]
  by_cases eq : i = t
  · subst t; simp [q,a,mul_sub]
  · simp [q,eq]

theorem executable_quotient (j b : Fin n) (v w : Z) (X Y : Four ℤ) :
    (∀ i t : Index,
      (FaceTate.principal p (normalized ctx j v b) (X i t) (X (Sum.inl 0) (Sum.inl 0))
        (decide (i = t)) : ZMod (p^2)) =
      (FaceTate.principal p (normalized ctx j w b) (Y i t) (Y (Sum.inl 0) (Sum.inl 0))
        (decide (i = t)) : ZMod (p^2))) ↔
      (Q) 2 (matrixPoints A d.basis 2 (((normalized ctx j v b : ℤ) : O) • basisMatrix p X)) =
      (Q) 2 (matrixPoints A d.basis 2 (((normalized ctx j w b : ℤ) : O) • basisMatrix p Y)) := by
  rw [← native_equal]
  simp only [executable_principal]
  exact ⟨fun h => Matrix.ext h,fun h i t => congrFun (congrFun h i) t⟩

theorem tower_code_ne (X Y : Four O) (h : principalCode p X ≠ principalCode p Y) (k : ℕ) :
    (Q) (2+k) (matrixPoints A d.basis (2+k) X) ≠
    (Q) (2+k) (matrixPoints A d.basis (2+k) Y) := by
  have drop (M : Four O) :
      backRead A d 2 k ((Q) (2+k) (matrixPoints A d.basis (2+k) M)) =
        (Q) 2 (matrixPoints A d.basis 2 M) := by
    rw [back_read]
    exact congrArg ((Q) 2) (funext fun i => Tate.drop (Tate.synth d.basis (M i)) k 2)
  intro eq
  apply h
  rw [← principal_equal A d]
  exact (drop _).symm.trans ((congrArg (backRead A d 2 k) eq).trans (drop _))
/-- One separation at the principal level survives at every higher
matched depth on every surface with a first-level frame. -/
theorem tower_separation (j b : Fin n) (v w : Z) (X Y : Four ℤ)
    (h : nativeCode ctx p j b v X ≠ nativeCode ctx p j b w Y) (k : ℕ) :
    (Q) (2+k) (matrixPoints A d.basis (2+k)
      (((normalized ctx j v b : ℤ) : O) • basisMatrix p X)) ≠
    (Q) (2+k) (matrixPoints A d.basis (2+k)
      (((normalized ctx j w b : ℤ) : O) • basisMatrix p Y)) := by

  apply tower_code_ne
  rwa [← code_readout,← code_readout]

/-- Exact test using all finite levels. The group is fixed throughout.
This test concerns the matched-depth inverse system. -/
theorem tower_equal_iff (X Y : Four O) :
    (∀ k : ℕ, (Q) (2+k) (matrixPoints A d.basis (2+k) X) =
      (Q) (2+k) (matrixPoints A d.basis (2+k) Y)) ↔
    ∀ k : ℕ, matrixPoints A d.basis (2+k) (X-Y) ∈
      orbitKernel A d.basis (principalFrame A d.basis) (2+k) := by
  apply forall_congr'
  intro k
  have sub : matrixPoints A d.basis (2+k) X - matrixPoints A d.basis (2+k) Y =
      matrixPoints A d.basis (2+k) (X - Y) :=
    (map_sub (pointsHom A d.basis (2+k)) _ _).symm
  rw [← sub_eq_zero,← map_sub,sub,project_zero]

/-- The two measured root sums at the last corner of the frame-3 detector,
in paired order. The experiment checks these entries against the native output. -/
def slot : Index → Fin 4 := Sum.elim ![0,1] ![2,3]

def detectorA : Four ℤ := Matrix.of fun i j =>
  (!![1698955,2218550,-348390,236040;
      1637990,2096620,236040,-20370;
      1132138,-1182384,1698955,1637990;
      -1182384,1410080,2218550,2096620] : Matrix (Fin 4) (Fin 4) ℤ) (slot i) (slot j)

def detectorAB : Four ℤ := Matrix.of fun i j =>
  (!![100555,111020,-103950,-103950;
      55510,156065,-103950,-103950;
      75712,-57512,100555,55510;
      -57512,93912,111020,156065] : Matrix (Fin 4) (Fin 4) ℤ) (slot i) (slot j)

def detectorMatrix (p : ℕ) [Fact p.Prime] (X : Four ℤ) : Four ℤ_[p] :=
  (6 : ℤ_[p]) • basisMatrix p X

/-- A Bézout certificate on the measured integer matrices. The chosen
normalized coordinate is 6, which has no prime-square divisor. -/
theorem detector_codes_ne (p : ℕ) [Fact p.Prime] :
    principalCode p (detectorMatrix p detectorA) ≠
      principalCode p (detectorMatrix p detectorAB) := by
  intro h
  let i : Index := Sum.inl 0
  let j : Index := Sum.inl 1
  let u : Index := Sum.inr 0
  have sixMap : PadicInt.toZModPow (p:=p) 2 6 = 6 := by
    have e := map_natCast (PadicInt.toZModPow (p:=p) 2) 6
    norm_num at e
    exact e
  have diag (X : Four ℤ) : principalCode p (detectorMatrix p X) j j =
      6 * (X j j : ZMod (p^2)) - 6 * (X i i : ZMod (p^2)) := by
    simp [principalCode,detectorMatrix,basisMatrix,j,i,sixMap]
  have off (X : Four ℤ) : principalCode p (detectorMatrix p X) u i =
      6 * (X u i : ZMod (p^2)) := by
    simp [principalCode,detectorMatrix,basisMatrix,u,i,sixMap]
  have a := congrFun (congrFun h j) j
  have b := congrFun (congrFun h u) i
  rw [diag,diag] at a
  rw [off,off] at b
  change 6 * ((2096620 : ℤ) : ZMod (p^2)) - 6 * ((1698955 : ℤ) : ZMod (p^2)) =
      6 * ((156065 : ℤ) : ZMod (p^2)) - 6 * ((100555 : ℤ) : ZMod (p^2)) at a
  change 6 * ((1132138 : ℤ) : ZMod (p^2)) = 6 * ((75712 : ℤ) : ZMod (p^2)) at b
  push_cast at a b
  have six : (6 : ZMod (p^2)) = 0 := by
    linear_combination 333701 * a - 108079 * b
  have div : p^2 ∣ 6 := (ZMod.natCast_eq_zero_iff 6 _).mp (by simpa using six)
  have le := Nat.le_of_dvd (by decide : 0 < 6) div
  have hp := (Fact.out : Nat.Prime p).two_le
  have two : p = 2 := by nlinarith
  subst p
  norm_num at div

theorem detector_all_surfaces (k : ℕ) :
    (Q) (2+k) (matrixPoints A d.basis (2+k) (detectorMatrix p detectorA)) ≠
    (Q) (2+k) (matrixPoints A d.basis (2+k) (detectorMatrix p detectorAB)) := by
  exact tower_code_ne A d _ _ (detector_codes_ne p) k
end
end Foundations.Substitutions.OracleRealization
open Foundations.Substitutions.OracleRealization
#print axioms stable_faithful
#print axioms section_project
#print axioms class_by_sum
#print axioms normalized_eq
#print axioms observed_projected
#print axioms observed_digit
#print axioms observed_drop
#print axioms observed_invariant
#print axioms depth_eq
#print axioms phase_stable
#print axioms coded_tate_reading
#print axioms realized_iff
#print axioms principal_zero
#print axioms native_equal
#print axioms balanced_entry
#print axioms executable_quotient
#print axioms tower_separation
#print axioms tower_equal_iff
#print axioms detector_all_surfaces
