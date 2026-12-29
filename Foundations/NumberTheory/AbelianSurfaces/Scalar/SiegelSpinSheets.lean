import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelThetaSheets

/-! Distinct sheets in powers of a specified good-place spin correspondence.
The representatives are level-four lower shears supported at that place. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.SpinSheets
open Matrix NumberField IsDedekindDomain Places ArithmeticDiagram
open scoped NumberField.AdeleRing Classical
noncomputable section
local notation "R" => 𝔸ᶠ[ℚ]

def lower (a : R) : Four R := fromBlocks 1 0 (a • (1 : Matrix (Fin 2) (Fin 2) R)) 1

theorem lower_mul (a b : R) : lower a * lower b = lower (a+b) := by
  simp [lower, fromBlocks_multiply,add_smul]

theorem lower_zero : lower 0 = 1 := by simp [lower,fromBlocks_one]

def shear (a : R) : FinitePart ℚ :=
  ⟨(⟨lower a, lower (-a), by rw [lower_mul,add_neg_cancel,lower_zero],
       by rw [lower_mul,neg_add_cancel,lower_zero]⟩,1),by
    change (lower a)ᵀ * Matrix.J (Fin 2) R * lower a = (1:R) • Matrix.J (Fin 2) R
    rw [one_smul,← SymplecticGroup.mem_iff',lower,SymplecticGroup.fromBlocks_mem_iff]
    simp⟩

theorem shear_sub (a b : R) :
    (standard R ((shear a)⁻¹ * shear b)).val = lower (b-a) := by
  change lower (-a) * lower b = _
  rw [lower_mul,sub_eq_add_neg,add_comm]

variable (v : Surface.Place ℚ)
abbrev loc := placeSpectrum ℚ v
def πv := (localUniformizer ℚ v).val (loc v)
def depth (j : ℕ) := fourDepth (loc v) + j
def entry (j : ℕ) : R :=
  RestrictedProduct.single (fun w : RatPlace => w.adicCompletionIntegers ℚ)
    (loc v) (πv v ^ depth v j)

theorem val_pow (n : ℕ) : Valued.v (πv v ^ n) = WithZero.exp (-(n : ℤ)) := by
  have eq : πv v = algebraMap ℚ ((loc v).adicCompletion ℚ)
      (algebraMap (𝓞 ℚ) ℚ (uniformizer ℚ v)) := by
    exact RestrictedProduct.mulSingle_eq_same _ _ _
  rw [eq,map_pow,Places.val_global,
    HeightOneSpectrum.valuation_of_algebraMap,uniformizer_valuation,← WithZero.exp_nsmul]
  simp

theorem entry_local (j : ℕ) : entry v j (loc v) = πv v ^ depth v j := by
  exact RestrictedProduct.single_eq_same _ _ _

theorem entry_depth (j : ℕ) (u : RatPlace) :
    Valued.v (entry v j u) ≤ WithZero.exp (-(fourDepth u : ℤ)) := by
  by_cases h : u = loc v
  · subst u
    rw [entry_local,val_pow,WithZero.exp_le_exp]
    exact neg_le_neg (Int.ofNat_le.mpr (Nat.le_add_right _ _))
  have e : entry v j u = 0 := RestrictedProduct.single_eq_of_ne _ _ h
  rw [e,map_zero]
  exact zero_le

theorem lower_integral {a : R} (ha : a ∈ intSubring ℚ) (i j : Index) :
    lower a i j ∈ intSubring ℚ := by
  cases i <;> cases j <;>
    simp [lower,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,apply_ite,ha]

theorem shear_mem (j : ℕ) : shear (entry v j) ∈ principalFour := by
  have base : entry v j ∈ intSubring ℚ := by
    intro u
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    refine (entry_depth v j u).trans ?_
    rw [← WithZero.exp_zero,WithZero.exp_le_exp]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)
  refine ⟨⟨lower_integral base,lower_integral ((intSubring ℚ).neg_mem base),
    (intSubring ℚ).one_mem,(intSubring ℚ).one_mem⟩,?_⟩
  intro u _
  have z : (0 : R) u = 0 := rfl
  have o : (1 : R) u = 1 := rfl
  constructor
  · intro i k
    change Valued.v (lower (entry v j) i k u - (1 : Four (u.adicCompletion ℚ)) i k) ≤ _
    cases i with
    | inl a =>
      cases k with
      | inl b => by_cases e : a = b <;> simp [lower,Matrix.one_apply,e,z,o]
      | inr b => simp [lower,z]
    | inr a =>
      cases k with
      | inl b =>
        by_cases e : a = b
        · subst b
          simpa [lower,Matrix.one_apply] using entry_depth v j u
        simp [lower,e,z]
      | inr b => by_cases e : a = b <;> simp [lower,Matrix.one_apply,e,z,o]
  · change Valued.v ((1 : u.adicCompletion ℚ)-1) ≤ _
    simp

def rep (j : ℕ) : principalFour := ⟨shear (entry v j),shear_mem v j⟩

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (q : Surface.Away ℚ p bad)
def tower (d : ℕ) := heckeElement ℚ p bad (q,1) ^ depth q.val d

def label (d j : ℕ) : Sheets principalFour (tower q d) := QuotientGroup.mk (rep q.val j)

theorem spin_matrix (d : ℕ) :
    (standard R (tower q d)).val =
      Matrix.diagonal (fun i : Index =>
        (Sum.elim (fun _ => (1:R)) (fun _ => (localUniformizer ℚ q.val).val) i)
          ^ depth q.val d) := by
  rw [tower,map_pow,Units.val_pow_eq_pow_val]
  let a := localUniformizer ℚ q.val
  let f : Index → Rˣ := Sum.elim (fun _ => 1) (fun _ => a)
  change (Matrix.diagonal (fun i => (f i).val)) ^ depth q.val d = _
  rw [Matrix.diagonal_pow]
  congr 1
  funext i
  cases i <;> rfl

theorem collision {d j k : ℕ} (eq : label q d j = label q d k) :
    Valued.v (entry q.val k (loc q.val) - entry q.val j (loc q.val)) ≤
      WithZero.exp (-(depth q.val d : ℤ)) := by
  rw [label,label,QuotientGroup.eq,mem_overlap] at eq
  let g := (rep q.val j)⁻¹ * rep q.val k
  let h := (tower q d)⁻¹ * g.val * tower q d
  have member : h ∈ principalFour := eq
  have rel : g.val * tower q d = tower q d * h := by
    unfold h
    rw [← mul_assoc,mul_inv_cancel_left]
  let i : Index := Sum.inr 0
  let l : Index := Sum.inl 0
  have mat : (standard R (g.val * tower q d)).val i l = (standard R (tower q d * h)).val i l :=
    congrArg (fun x => (standard R x).val i l) rel
  rw [map_mul,map_mul,Units.val_mul,Units.val_mul] at mat
  change ((standard R ((shear (entry q.val j))⁻¹ * shear (entry q.val k))).val *
    (standard R (tower q d)).val) i l = _ at mat
  rw [shear_sub,spin_matrix,Matrix.mul_diagonal,Matrix.diagonal_mul] at mat
  let a := (standard R h).val i l
  have clean : entry q.val k - entry q.val j =
      (localUniformizer ℚ q.val).val ^ depth q.val d * a := by
    simpa [i,l,lower,a] using mat
  have cap : Valued.v (a (loc q.val)) ≤ 1 := member.1.1 i l (loc q.val)
  have ev := congrArg (fun u : R => u (loc q.val)) clean
  change entry q.val k (loc q.val) - entry q.val j (loc q.val) =
    πv q.val ^ depth q.val d * a (loc q.val) at ev
  rw [ev,map_mul,val_pow]
  exact mul_le_of_le_one_right zero_le cap

theorem distinct {d j k : ℕ} (order : j < k) (hj : j < d) :
    label q d j ≠ label q d k := by
  intro eq
  have h := collision q eq
  have lt {a b : ℕ} (ab : a < b) :
      WithZero.exp (-(depth q.val b : ℤ)) < WithZero.exp (-(depth q.val a : ℤ)) :=
    WithZero.exp_lt_exp.mpr (neg_lt_neg (Int.ofNat_lt.mpr (Nat.add_lt_add_left ab _)))
  rw [entry_local,entry_local,Valuation.map_sub_eq_of_lt_right _ (by
    rw [val_pow,val_pow]; exact lt order),val_pow] at h
  exact (lt hj).not_ge h

def embed (d : ℕ) : Fin d ↪ Sheets principalFour (tower q d) where
  toFun j := label q d j.val
  inj' := by
    intro j k h
    rcases lt_trichotomy j.val k.val with l|e|l
    · exact (distinct q l j.isLt h).elim
    · exact Fin.ext e
    · exact (distinct q l k.isLt h.symm).elim

#print axioms embed
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.SpinSheets
