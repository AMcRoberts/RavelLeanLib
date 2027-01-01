import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicATGTransfer
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicShearScale

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S
open Filter Topology
open private archEmbed arch_archEmbed finite_archEmbed finiteEmbed finite_finiteEmbed
  arch_finiteEmbed finiteEmbed_mul continuous_archEmbed continuous_finiteEmbed
  from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

local notation "K" => integralLevelGL n


open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
local notation "P" => LocalHecke.Prime
open Rat.HeightOneSpectrum Scalar.Betti.Central
open private unipotent_add_mat from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

local notation "O" => LocalInt w
local notation "L" => LocalField w
local notation "π" => localPiInt w
local notation "Y" => (Fin n → Fin n → AdeleClass ℚ)
local notation "B" => (Fin n → Fin n → LocalInt w)

local notation "Ad" => 𝔸[ℚ]
local notation "Params" => Fin n → Fin n → Ad
local notation "Z" => Fin n → Fin n → ℤ
open Scalar.Cusp (ratInfRingEquiv)

/-- Exact prime-window identity. The two numerators use the same residue
class and the same indexed complementary sheets. -/
theorem prime_equal (hn : 1 < n) (F : Finset P) (f : G → ℂ)
    (flat : CommonOutside S F f) (good : ∀ p ∉ S, IsUnramified p f)
    (centre : ∀ p g, f (g * centralStep n p) = f g)
    (left : ∀ γ g, f (ratAdele n γ * g) = f g) (lev : levelRead w f)
    (a : Z) (p : P) (hp : p ∉ S ∪ F)
    (r : Fin (modulus w)) (pos : 0 < r.val)
    (big : modulus w < natGenerator p) (res : natGenerator p % modulus w = r.val) :
    let H := fun t => f (unipotent (n-1) (realSlot a t))
    H ((modulus w : ℝ) / natGenerator p) = H (1 - (r.val : ℝ) / natGenerator p) := by
  rw [Finset.mem_union,not_or] at hp
  let x := fun i j => (a i j : LocalField p) / natGenerator p
  have nz : (natGenerator p : LocalField p) ≠ 0 := by
    intro h
    have bad := gen_val p
    rw [h,map_zero] at bad
    exact WithZero.exp_ne_zero bad.symm
  have hx (i j) : (natGenerator p : LocalField p) * x i j ∈ LocalInt p := by
    unfold x
    rw [mul_div_cancel₀ _ nz]
    simp
  obtain ⟨c,read⟩ := shear_reading p hn F f flat hp.1 hp.2 (good p hp.1) (centre p)
  have same (m : ℕ) (hm : 0 < m) (lt : m < natGenerator p) (dvd : modulus w ∣ m) :
      f (unipotent (n-1) (realSlot a (m / (natGenerator p : ℝ)))) =
        if unipotent (n-1) x ∈ glK p n then f 1 else c := by
    have scaled (i j : Fin n) : (natGenerator p : LocalField p) * (m • x) i j ∈ LocalInt p := by
      rw [Pi.smul_apply,Pi.smul_apply,mul_smul_comm]
      exact nsmul_mem (hx i j) m
    rw [prime_slot w f left lev _ a p m dvd]
    exact (read _ scaled).trans (if_congr (shear_power_mem p x hx m hm lt) rfl rfl)
  have lt := r.isLt.trans big
  have dv : modulus w ∣ natGenerator p - r.val := by
    rw [← res]
    exact Nat.dvd_sub_mod _
  have eq : 1 - (r.val : ℝ) / natGenerator p =
      ((natGenerator p - r.val : ℕ) : ℝ) / natGenerator p := by
    rw [Nat.cast_sub lt.le,sub_div,div_self (Nat.cast_ne_zero.mpr (prime_natGenerator p).ne_zero)]
  intro H
  rw [eq]
  exact (same _ (modulus_pos w) big dvd_rfl).trans
    (same _ (Nat.sub_pos_of_lt lt) (Nat.sub_lt (prime_natGenerator p).pos pos) dv).symm

/-- The only use of the requested real continuity law is to pull back the
open unequal-value test. A single surviving prime occupies that test. -/
theorem read_slot (hn : 1 < n) (F : Finset P) (f : G → ℂ)
    (flat : CommonOutside S F f) (good : ∀ p ∉ S, IsUnramified p f)
    (centre : ∀ p g, f (g * centralStep n p) = f g)
    (left : ∀ γ g, f (ratAdele n γ * g) = f g) (lev : levelRead w f)
    (cont : Continuous f) (b : B) : f (fibre w (n-1) b) = f 1 := by
  obtain ⟨a,ha⟩ := fibre_slot w f left lev (n-1) b
  obtain ⟨r,pos,live⟩ := residue_thread w (S ∪ F)
  let H := fun t => f (unipotent (n-1) (realSlot a t))
  have hc : Continuous H := cont.comp ((shear_continuous _).comp (slot_cont a))
  have zero : H 0 = f 1 := by
    unfold H
    rw [real_zero]
    apply congrArg f
    apply Units.ext
    apply Matrix.ext
    intro i j
    simp [unipotent]
  let U := {t : ℝ | H ((modulus w : ℝ)*t) ≠ H (1 - (r.val : ℝ)*t)}
  have op : IsOpen U := isOpen_ne_fun (hc.comp (continuous_const.mul continuous_id))
    (hc.comp (continuous_const.sub (continuous_const.mul continuous_id)))
  by_contra ne
  have mem : (0:ℝ) ∈ U := by
    change H _ ≠ H _
    rw [mul_zero,mul_zero,sub_zero,zero,show H 1 = _ from ha]
    exact Ne.symm ne
  obtain ⟨l,u,h,inside⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds mem)
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / u)
  obtain ⟨p,hp,_,hi,res⟩ := live N
  obtain ⟨gt,big⟩ := max_lt_iff.mp hi
  have pp : 0 < (natGenerator p : ℝ) := Nat.cast_pos.mpr (prime_natGenerator p).pos
  have test : (1 / (natGenerator p : ℝ)) ∈ U :=
    inside ⟨h.1.trans (one_div_pos.mpr pp),(one_div_lt pp h.2).mpr
      (hN.trans (Nat.cast_lt.mpr gt))⟩
  apply test
  rw [← mul_div_assoc,mul_one,← mul_div_assoc,mul_one]
  exact prime_equal w hn F f flat good centre left lev a p hp r pos big res

theorem outside_continuity_test (hn : 1 < n) (hw : w ∈ S) (F : Finset P)
    (c : ℕ → Sites n) (ρ : Reader) :
    let f := ρ.field fun m => stage w (c m)
    f 1 ≠ 0 → CommonOutside S F f → ¬ Continuous f := by
  intro f nz flat cont
  obtain ⟨E,test⟩ := finite_test w hn
  obtain ⟨b,_,diff⟩ := test c ρ nz
  have good (p : P) (hp : p ∉ S) : IsUnramified p f :=
    ρ.unramified _ _ fun m => blend_unramified w hw (c m) p hp
  have centre (p : P) (g : G) : f (g * centralStep n p) = f g :=
    congrArg ρ.L (funext fun m => blend_global w (c m) p g)
  exact diff (read_slot w hn F f flat good centre (ρ.left _) (reader_level w c ρ) cont b)

#print axioms outside_continuity_test
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
