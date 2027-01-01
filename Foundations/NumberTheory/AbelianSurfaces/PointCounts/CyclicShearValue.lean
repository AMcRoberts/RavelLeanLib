import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicShearSlot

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

local notation "A" => GL (Fin n) ℝ


open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
local notation "P" => LocalHecke.Prime
open Rat.HeightOneSpectrum Scalar.Betti.Central
open private unipotent_add_mat from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
variable (p : P)
local notation "L" => LocalField p
local notation "K" => glK p n
local notation "X" => glHecke p n 1
local notation "Y" => glHecke p n (n-1)
local notation "C" => glHecke p n n
local notation "B" => Fin n → Fin n → LocalField p

def CommonOutside (S F : Finset P) (f : G → ℂ) :=
  ∀ r t : HeckeConstraint n S, r.j = 1 → t.j = n-1 → r.p = t.p → r.p ∉ F →
    ∃ b : ℂ, ∀ s : r.Sheet, ∀ j : t.Sheet, ¬ returnsTo r t s j →
      f (point r s * point t j) = b

omit [NeZero n] in
theorem shear_power_mem (x : B) (hx : ∀ i j, (natGenerator p : L) * x i j ∈ LocalInt p)
    (m : ℕ) (pos : 0 < m) (lt : m < natGenerator p) :
    unipotent (n-1) (m • x) ∈ K ↔ unipotent (n-1) x ∈ K := by
  let u := unipotent (n-1) x
  have a : u ^ natGenerator p ∈ K := by
    unfold u
    rw [← unip_sum]
    apply integral_unip
    intro i j
    simpa only [Pi.smul_apply,nsmul_eq_mul] using hx i j
  have cop : (natGenerator p).Coprime m :=
    (prime_natGenerator p).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos lt)
  rw [unip_sum]
  refine ⟨fun h => ?_,fun h => (glK p n).pow_mem h m⟩
  have key := congrArg (fun d : ℤ => u ^ d) (Nat.gcd_eq_gcd_ab (natGenerator p) m)
  rw [_root_.zpow_add,_root_.zpow_mul,_root_.zpow_mul,_root_.zpow_natCast,_root_.zpow_natCast,_root_.zpow_natCast,cop.gcd_eq_one,pow_one] at key
  change u ∈ K
  rw [key]
  exact (glK p n).mul_mem ((glK p n).zpow_mem a _) ((glK p n).zpow_mem h _)

theorem shear_reading (hn : 1 < n) (F : Finset P) (f : G → ℂ)
    (flat : CommonOutside S F f) (hp : p ∉ S) (away : p ∉ F)
    (good : IsUnramified p f) (centre : ∀ g, f (g * centralStep n p) = f g) :
    ∃ b : ℂ, ∀ x : B, (∀ i j, (natGenerator p : L) * x i j ∈ LocalInt p) →
      f (matrixAt p (unipotent (n-1) x)) =
        if unipotent (n-1) x ∈ K then f 1 else b := by
  let r : Rows := ⟨p,hp,localPi p,val_localPi p,1,le_rfl,NeZero.pos n,1⟩
  let t : Rows := ⟨p,hp,localPi p,val_localPi p,n-1,Nat.le_sub_one_of_lt hn,Nat.sub_le _ _,1⟩
  obtain ⟨b,law⟩ := flat r t rfl rfl rfl away
  refine ⟨b,fun x hx => ?_⟩
  let u := unipotent (n-1) x
  split
  · rename_i mem
    simpa only [one_mul] using good u (by rw [compact_eq]; exact mem) 1
  rename_i out
  obtain ⟨s,j,k,eq⟩ := shear_slot p hp hn x hx
  have miss : ¬ returnsTo r t s j := by
    rintro ⟨l,hl⟩
    have e : matrixAt p u * centralStep n p = centralStep n p * matrixAt p (l.val⁻¹ * k.val) := by
      change point r s * point t j * matrixAt p l.val = centralStep n p at hl
      rw [eq,map_mul (matrixAt p),map_inv,← hl,← mul_assoc,mul_inv_cancel_right]
    rw [← centre_comm] at e
    have same := congrArg (pr p) (mul_left_cancel e)
    rw [pr,pr,matrix_at,matrix_at,projGLAt_embedGLAt_same,projGLAt_embedGLAt_same] at same
    apply out
    change u ∈ K
    rw [same]
    exact (glK p n).mul_mem ((glK p n).inv_mem l.property) k.property
  rw [← centre,eq,good _ (by rw [compact_eq]; exact k.property)]
  exact law s j miss

#print axioms shear_reading
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
