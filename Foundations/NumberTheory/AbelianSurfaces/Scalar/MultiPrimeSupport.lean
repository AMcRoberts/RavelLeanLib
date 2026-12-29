import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeComplete

/-! The finite similitude class of an ordered Wilson word, including
the positive real component of the classical-to-adelic lift. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Support
open Betti NumberField Places ArithmeticDiagram Central
open scoped NumberField.AdeleRing Classical
noncomputable section
local notation "R" => 𝔸ᶠ[ℚ]

def units : Subgroup Rˣ := principalFour.map (multiplier R)
abbrev Component := Rˣ ⧸ units
def cl : Rˣ →* Component := QuotientGroup.mk' units
def component : GroupAt →* Component := cl.comp (multiplier R)
def rational : ℚˣ →* Component := cl.comp scalarMap

theorem level_one (k : GroupAt) (hk : k ∈ principalFour) : component k = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨k,hk,rfl⟩

theorem move_component (t : ℕ → GroupAt) (n : ℕ) (x : Paths t n) :
    component (move t n x) =
      (match n, x with
        | 0, _ => 1
        | j+1, (a,y) => (if a.isSome then component (t j) else 1) * component (move t j y)) := by
  cases n with
  | zero => exact component.map_one
  | succ n =>
    change Option (Cosets (t n)) × Paths t n at x
    obtain ⟨_|a,y⟩ := x
    · exact (_root_.one_mul (component (move t n y))).symm
    change component (ThetaTest.moves (t n) a * move t n y) = component (t n) * component (move t n y)
    rw [ThetaTest.moves,map_mul,map_mul,level_one _ (Quotient.out a).property,_root_.one_mul (component (t n))]

local notation "v∞" => (default : InfinitePlace ℚ)
def realAt (a : Arch ℚ) := realMultiplier (rat_infinitePlace_isReal v∞) a

theorem arch_rat (γ : Betti.Rational ℚ) :
    realAt (archMap ℚ γ) = ((multiplier ℚ γ).val : ℝ) := by
  change realRead (rat_infinitePlace_isReal v∞)
    (algebraMap ℚ (InfiniteAdeleRing ℚ) (multiplier ℚ γ).val) = _
  let h := (realRead (rat_infinitePlace_isReal v∞)).comp (algebraMap ℚ (InfiniteAdeleRing ℚ))
  change h (multiplier ℚ γ).val = _
  exact map_ratCast h _

def supported (u : Component) (g : Global ℚ) : Prop :=
  ∃ q : ℚˣ, component g.2 * u = rational q ∧
    ∃ a : ℝ, 0 < a ∧ realAt g.1 = (q.val : ℝ)*a

theorem base_support (g : Global ℚ) (live : adelic principalFour thetaBase.val g ≠ 0) :
    supported 1 g := by
  have e : adelic principalFour thetaBase.val g =
      rawLift principalFour siegelTheta4 g.1 g.2 :=
    classicalSection_apply principalFour (fun _ h => principalFour_multiplier h)
      siegelTheta4 (fun _ h => principalFour_theta h) _ _
  rw [e,rawLift] at live
  split at live
  · rename_i h
    let γ := h.choose
    obtain ⟨k,hk,he⟩ := h.choose_spec
    let b := (archMap ℚ γ)⁻¹ * g.1
    have pos : 0 < realAt b := by
      by_contra no
      apply live
      change archLift siegelTheta4 b = 0
      unfold archLift
      exact if_neg no
    refine ⟨multiplier ℚ γ,?_,realAt b,pos,?_⟩
    · rw [_root_.mul_one (component g.2),he,map_mul,level_one k hk,
        _root_.mul_one (component (finiteMap ℚ h.choose))]
      rfl
    rw [← arch_rat]
    unfold realAt
    rw [← realMultiplier_mul,show archMap ℚ γ * b = g.1 from mul_inv_cancel_left _ _]
  exact (live rfl).elim

theorem translate_support {I : Type} (a : I → GroupAt) (x : I) (g : Global ℚ)
    (live : adelic (translationLevel a) (thetaTranslate a x).val g ≠ 0) :
    supported (component (a x)) g := by
  rw [thetaTranslate_eval] at live
  have h := base_support (g * (1,a x)) live
  obtain ⟨q,eq,sgn⟩ := h
  change component (g.2*a x) * 1 = _ at eq
  change ∃ b : ℝ, 0 < b ∧ realAt (g.1*1) = (q.val:ℝ)*b at sgn
  rw [_root_.mul_one (component (g.2*a x)),map_mul] at eq
  rw [mul_one] at sgn
  exact ⟨q,eq,sgn⟩

theorem same_arch {u : Component} {g : Global ℚ} {t : GroupAt}
    (h : supported u g) (h' : supported u (g*(1,t))) :
    ∃ q : ℚˣ, 0 < (q.val : ℝ) ∧ component t = rational q := by
  obtain ⟨a,ea,s,hs,ra⟩ := h
  obtain ⟨b,eb,r,hr,rb⟩ := h'
  change component (g.2*t) * u = _ at eb
  change realAt (g.1*1) = _ at rb
  rw [mul_one,ra] at rb
  have an : (a.val : ℝ) ≠ 0 := by exact_mod_cast a.ne_zero
  refine ⟨b/a,?_,?_⟩
  · rw [Units.val_div_eq_div_val,Rat.cast_div]
    have ratio : (b.val : ℝ) / (a.val : ℝ) = s/r := by
      rw [div_eq_div_iff an hr.ne',← rb,mul_comm]
    exact ratio.symm ▸ div_pos hs hr
  rw [map_div,eq_div_iff_mul_eq',← ea,← eb,map_mul]
  exact (mul_left_comm (component t) (component g.2) u).trans (mul_assoc (component g.2) (component t) u).symm

#print axioms base_support
#print axioms translate_support
#print axioms same_arch
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Support
