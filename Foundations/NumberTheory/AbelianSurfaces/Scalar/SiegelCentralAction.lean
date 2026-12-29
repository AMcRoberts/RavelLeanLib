import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelLocalUnits

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.Central
open Matrix NumberField IsDedekindDomain Places ArithmeticDiagram
open scoped NumberField.AdeleRing Classical
noncomputable section

section Scalars
variable {T U : Type} [CommRing T] [CommRing U]

def scalar (a : Tˣ) : GSp T :=
  diagonalSimilitude (fun _ => a) (a^2) (fun _ => by simp [sq])

theorem scalar_matrix (a : Tˣ) : (standard T (scalar a)).val = a.val • (1 : Four T) := by
  change Matrix.diagonal (fun _ : Index => a.val) = _
  ext i j
  by_cases e : i = j <;> simp [e]

theorem scalar_comm (a : Tˣ) (g : GSp T) : scalar a * g = g * scalar a := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change (standard T (scalar a * g)).val = (standard T (g * scalar a)).val
    rw [map_mul,map_mul,Units.val_mul,Units.val_mul,scalar_matrix,smul_mul_assoc,
      Matrix.one_mul,mul_smul_comm,Matrix.mul_one]
  exact mul_comm _ _

theorem scalar_mul (a b : Tˣ) : scalar (a*b) = scalar a * scalar b := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change (standard T (scalar (a*b))).val = (standard T (scalar a * scalar b)).val
    rw [map_mul,Units.val_mul,scalar_matrix,scalar_matrix,scalar_matrix,smul_mul_assoc,
      Matrix.one_mul,smul_smul,Units.val_mul]
  exact mul_pow _ _ 2

theorem scalar_change (f : T →+* U) (a : Tˣ) :
    baseChange f (scalar a) = scalar (Units.map f.toMonoidHom a) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change (standard T (scalar a)).val.map f = (standard U (scalar _)).val
    rw [scalar_matrix,scalar_matrix]
    ext i j
    by_cases e : i = j <;> simp [e]
  exact map_pow (Units.map f.toMonoidHom) a 2
end Scalars

local notation "R" => 𝔸ᶠ[ℚ]

theorem scalar_level (u : Rˣ) (hu : PrincipalUnit u) : scalar u ∈ principalFour := by
  have diag (a : Rˣ) (ha : a.val ∈ intSubring ℚ) (i j : Index) :
      (a.val • (1 : Four R)) i j ∈ intSubring ℚ := by
    by_cases e : i = j <;> simp [e,ha]
  have inv : (standard R (scalar u)⁻¹).val = u⁻¹.val • (1 : Four R) := by
    change Matrix.diagonal (fun _ : Index => (u⁻¹.val : R)) = _
    exact scalar_matrix u⁻¹
  have mu : multiplier R (scalar u) = u^2 := rfl
  have hlevel : scalar u ∈ integralLevel ℚ := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [scalar_matrix]
      exact diag u hu.integral.1
    · rw [inv]
      exact diag u⁻¹ hu.integral.2
    · rw [mu,Units.val_pow_eq_pow_val]
      exact (intSubring ℚ).pow_mem hu.integral.1 2
    · rw [map_inv,mu,← inv_pow,Units.val_pow_eq_pow_val]
      exact (intSubring ℚ).pow_mem hu.integral.2 2
  refine ⟨hlevel,?_⟩
  intro w hw
  rw [← four_value hw]
  constructor
  · intro i j
    rw [scalar_matrix]
    by_cases e : i = j
    · subst j
      simpa using hu.2 w hw
    simp [e,show (0 : R) w = 0 from rfl]
  rw [mu,Units.val_pow_eq_pow_val]
  change Valued.v ((u.val w)^2-1) ≤ _
  rw [show (u.val w)^2-1 = (u.val w-1)*(u.val w+1) by ring,map_mul]
  have bound := Valued.v.map_add_le (hu.1 w).le (map_one (Valued.v : Valuation (w.adicCompletion ℚ) _)).le
  exact (mul_le_of_le_one_right zero_le bound).trans (hu.2 w hw)

def archScalar (a : ℚˣ) : Stabilizer ℚ :=
  ⟨archMap ℚ (scalar a),by
    change Commute (standard _ (baseChange (algebraMap ℚ (InfiniteAdeleRing ℚ)) (scalar a))).val _
    rw [scalar_change,scalar_matrix]
    show _ * _ = _ * _
    rw [smul_mul_assoc,Matrix.one_mul,mul_smul_comm,Matrix.mul_one]⟩

theorem arch_weight (a : ℚˣ) : weight ℚ (archScalar a) = (a.val : ℂ)^2 := by
  rw [weight_scalar _ (fun _ => (a.val : ℂ)) (fun _ => by exact_mod_cast a.ne_zero)]
  · simp
  · intro w
    have mat : atPlace (infiniteRead w) (archScalar a).val = (a.val : ℂ) • (1 : Four ℂ) := by
      change ((standard ℚ (scalar a)).val.map (algebraMap ℚ (InfiniteAdeleRing ℚ))).map _ = _
      rw [scalar_matrix]
      ext i j
      by_cases e : i = j <;> simp [e]
    rw [compactMatrix,mat,Matrix.smul_mul,Matrix.one_mul]
    rfl
  intro w
  change infiniteRead w (algebraMap ℚ (InfiniteAdeleRing ℚ) (a.val ^ 2)) = _
  simp


theorem central_translate (v : Surface.Place ℚ) (f : sections principalFour) (g : Global ℚ) :
    adelic principalFour f (g * (1, scalar (localUniformizer ℚ v))) =
      ((Surface.cardinal ℚ v : ℂ)^2)⁻¹ * adelic principalFour f g := by
  obtain ⟨a,u,hu,eq⟩ := signed_prime v
  have k := scalar_level u hu
  have commute (b : Arch ℚ) : b * archMap ℚ (scalar a) = archMap ℚ (scalar a) * b := by
    rw [archMap,scalar_change,scalar_comm]
  have commute' (b : FinitePart ℚ) : b * finiteMap ℚ (scalar a) = finiteMap ℚ (scalar a) * b := by
    rw [finiteMap,scalar_change,scalar_comm]
  have both : g * (1,scalar (localUniformizer ℚ v)) * ((archScalar a).val,1) =
      Betti.diagonal (archMap ℚ) (finiteMap ℚ) (scalar a) * (g * (1,scalar u)) := by
    apply Prod.ext
    · change g.1 * 1 * archMap ℚ (scalar a) = archMap ℚ (scalar a) * (g.1 * 1)
      rw [commute]
    change g.2 * scalar (localUniformizer ℚ v) * 1 =
      finiteMap ℚ (scalar a) * (g.2 * scalar u)
    have mapped : finiteMap ℚ (scalar a) = scalar (scalarMap a) := scalar_change _ _
    rw [eq,scalar_mul,← mapped,mul_one,← mul_assoc,commute',mul_assoc]
  obtain ⟨left,right,weightLaw⟩ := adelic_laws principalFour f
  have val := weightLaw (g * (1,scalar (localUniformizer ℚ v))) (archScalar a)
  rw [arch_weight,signed_norm v a u hu eq,both,left,right _ _ k] at val
  have nz : (Surface.cardinal ℚ v : ℂ) ≠ 0 := by
    exact_mod_cast (lt_trans Nat.zero_lt_one (Surface.cardinal_gt_one ℚ v)).ne'
  rw [val,inv_mul_cancel_left₀ (pow_ne_zero 2 nz)]

theorem central_sheet (a : Rˣ) : Function.Bijective
    (fun _ : Unit => (QuotientGroup.mk (1 : principalFour) : Sheets principalFour (scalar a))) := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _,?_⟩
  intro i
  induction i using QuotientGroup.induction_on with
  | _ k =>
    refine ⟨(),?_⟩
    rw [QuotientGroup.eq,mem_overlap]
    rw [mul_assoc,← scalar_comm,inv_mul_cancel_left]
    exact (1⁻¹ * k : principalFour).property

theorem central_eigen {p : ℕ} {bad : Finset (Surface.Place ℚ)}
    (v : Surface.Away ℚ p bad) [Fintype (Sheets principalFour (heckeElement ℚ p bad (v,0)))]
    (f : sections principalFour) :
    sectionHecke principalFour (heckeElement ℚ p bad (v,0)) f =
      ((Surface.placesNorm ℚ p bad v : ℂ)^2)⁻¹ • f := by
  apply adelic_injective
  rw [section_translation principalFour (heckeElement ℚ p bad (v,0)) (fun _ : Unit => 1)
      (central_sheet (localUniformizer ℚ v.val)) f,map_smul]
  funext g
  simp only [Finset.sum_apply,Fintype.sum_unique,Subgroup.coe_one,one_mul,Pi.smul_apply,smul_eq_mul]
  exact central_translate v.val f g

#print axioms central_translate
#print axioms central_eigen

#print axioms scalar_level
#print axioms arch_weight
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.Central
