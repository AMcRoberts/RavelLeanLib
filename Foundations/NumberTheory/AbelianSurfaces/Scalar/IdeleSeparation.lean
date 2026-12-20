/- Ravel Project, various models
Separate a single integral finite idele from the diagonal rationals by
an open subgroup. Squaring removes the global sign ambiguity. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralInsertion
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
open NumberField IsDedekindDomain Filter Topology
open scoped NumberField.AdeleRing
noncomputable section

abbrev Ideles := (𝔸ᶠ[ℚ])ˣ
abbrev diagonal := FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ

def IntegralAtAll (x : 𝔸ᶠ[ℚ]) := ∀ w, ev w x ∈ RingAt w

theorem integral_open : IsOpen {x | IntegralAtAll x} :=
  RestrictedProduct.isOpen_forall_mem (R := Loc) (A := fun w => (RingAt w : Set (Loc w)))
    (fun _ => Valued.isOpen_valuationSubring _)

theorem ev_cont (w : Place) : Continuous (ev w) :=
  RestrictedProduct.continuous_eval (R := Loc) (A := fun v => (RingAt v : Set (Loc v)))
    (𝓕 := cofinite) w

theorem integral_mul {x y : 𝔸ᶠ[ℚ]} (h : IntegralAtAll x) (k : IntegralAtAll y) :
    IntegralAtAll (x*y) := by
  intro w; rw [map_mul]; exact (RingAt w).mul_mem _ _ (h w) (k w)

def integralUnits : Subgroup Ideles where
  carrier := {x | IntegralAtAll x.val ∧ IntegralAtAll (x⁻¹).val}
  one_mem' := by
    have h : IntegralAtAll 1 := by intro w; rw [map_one]; exact (RingAt w).one_mem
    exact ⟨h,by rw [inv_one]; exact h⟩
  mul_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨integral_mul a c,by rw [_root_.mul_inv_rev]; exact integral_mul d b⟩
  inv_mem' := by rintro x ⟨a,b⟩; exact ⟨b,by rw [inv_inv]; exact a⟩

theorem integralUnits_open : IsOpen (integralUnits : Set Ideles) :=
  (integral_open.preimage Units.continuous_val).inter
    (integral_open.preimage (Units.continuous_val.comp continuous_inv))

theorem global_integer (x : ℚ) (h : IntegralAtAll (algebraMap ℚ 𝔸ᶠ[ℚ] x)) :
    ∃ n : ℤ, (n:ℚ) = x := by
  obtain ⟨a,ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 ℚ) ℚ x (fun w => by
      rw [← Places.val_global]
      exact h w)
  exact ⟨_,(Rat.ringOfIntegersEquiv_apply_coe a).trans ha⟩

theorem rational_sign (x : ℚˣ) (h : diagonal x ∈ integralUnits) :
    (diagonal x)^2 = 1 := by
  have hi : diagonal x⁻¹ ∈ integralUnits := by rw [map_inv]; exact integralUnits.inv_mem h
  obtain ⟨a,ha⟩ := global_integer x.val h.1
  obtain ⟨b,hb⟩ := global_integer (x⁻¹).val hi.1
  have e : a*b = 1 := by
    have : (a:ℚ)*b = 1 := by rw [ha,hb,Units.mul_inv]
    exact_mod_cast this
  have hu : IsUnit a := (⟨a,b,e,(mul_comm _ _).trans e⟩ : ℤˣ).isUnit
  have r : a^2 = 1 := by rcases Int.isUnit_iff.mp hu with h|h <;> rw [h] <;> norm_num
  have s : x^2 = 1 := Units.ext (by rw [sq,Units.val_mul,← ha,Units.val_one,← sq]; exact_mod_cast r)
  rw [← map_pow,s,map_one]

variable (w : Place)
def readUnit (x : Ideles) := ev w x.val

theorem read_mul (x y : Ideles) : readUnit w (x*y) = readUnit w x * readUnit w y :=
  map_mul (ev w) _ _

def openKernel (d : Loc w) (hd : d ≠ 0) : Subgroup Ideles where
  carrier := {x | x ∈ integralUnits ∧ Valued.v (readUnit w x ^ 2 - 1) < Valued.v d}
  one_mem' := by
    refine ⟨integralUnits.one_mem,?_⟩
    simp [readUnit]; exact lt_of_le_of_ne zero_le ((Valuation.ne_zero_iff _).mpr hd).symm
  mul_mem' := by
    rintro x y ⟨a,h⟩ ⟨b,k⟩
    refine ⟨integralUnits.mul_mem a b,?_⟩
    rw [read_mul,mul_pow,show readUnit w x ^ 2 * readUnit w y ^ 2 - 1 =
      (readUnit w x ^ 2 - 1) * readUnit w y ^ 2 + (readUnit w y ^ 2 - 1) by ring]
    apply Valued.v.map_add_lt _ k
    rw [map_mul]
    apply lt_of_le_of_lt _ h
    exact mul_le_of_le_one_right zero_le ((RingAt w).pow_mem (b.1 w) 2)
  inv_mem' := by
    rintro x ⟨a,h⟩
    have b := integralUnits.inv_mem a
    refine ⟨b,?_⟩
    have e : readUnit w x * readUnit w x⁻¹ = 1 := by
      rw [← read_mul,mul_inv_cancel,readUnit,Units.val_one,map_one]
    rw [show readUnit w x⁻¹ ^ 2 - 1 =
        -((readUnit w x ^ 2 - 1) * readUnit w x⁻¹ ^ 2) by
      rw [sub_mul,← mul_pow,e]; ring,Valuation.map_neg,map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le ((RingAt w).pow_mem (b.1 w) 2)) h

theorem neighborhood (d : Loc w) (hd : d ≠ 0) :
    IsOpen (openKernel w d hd : Set Ideles) := by
  have c : Continuous (readUnit w) := (ev_cont w).comp Units.continuous_val
  have e : {x | Valued.v (readUnit w x ^ 2 - 1) < Valued.v d} =
      {x | ‖readUnit w x ^ 2 - 1‖ < ‖d‖} := by
    ext x; exact (Valued.toNormedField.norm_lt_iff (x := readUnit w x ^ 2 - 1) (x' := d)).symm
  change IsOpen ((integralUnits : Set Ideles) ∩ {x | Valued.v (readUnit w x ^ 2 - 1) < Valued.v d})
  rw [e]
  exact integralUnits_open.inter (isOpen_lt ((c.pow 2).sub continuous_const).norm continuous_const)

theorem separate (x : Ideles) (hx : x ∈ integralUnits) (ne : readUnit w x ^ 2 ≠ 1) :
    ∃ K : Subgroup Ideles, IsOpen (K : Set Ideles) ∧ diagonal.range ≤ K ∧ x ∉ K := by
  let d := readUnit w x ^ 2 - 1
  have nz : d ≠ 0 := sub_ne_zero.mpr ne
  let H := openKernel w d nz
  refine ⟨diagonal.range ⊔ H,Subgroup.isOpen_mono le_sup_right (neighborhood w d nz),le_sup_left,?_⟩
  intro h
  obtain ⟨_,⟨r,rfl⟩,y,hy,eq⟩ := Subgroup.mem_sup.mp h
  have hi : diagonal r ∈ integralUnits := by
    have := integralUnits.mul_mem hx (integralUnits.inv_mem hy.1)
    rwa [← eq,mul_inv_cancel_right] at this
  have e : readUnit w x ^ 2 = readUnit w y ^ 2 := by
    rw [← eq,read_mul,mul_pow,show readUnit w (diagonal r)^2 = 1 by
      rw [sq,← read_mul,← sq,rational_sign r hi,readUnit,Units.val_one,map_one],one_mul]
  have lt : Valued.v (readUnit w y ^ 2 - 1) < Valued.v d := hy.2
  rw [← e] at lt
  exact lt_irrefl _ lt
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
