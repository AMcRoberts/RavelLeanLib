import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicATGCarrier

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

def levelRead (f : G → ℂ) :=
  ∀ z : G, arch n z = 1 → levelFour w (finite n z) → ∀ y : G, f (y*z) = f y

theorem reader_level (c : ℕ → Sites n) (ρ : Reader) :
    levelRead w (ρ.field fun m => stage w (c m)) :=
  fun z ha hz y => congrArg ρ.L (funext fun m => smooth_stage w (c m) z ha hz y)

omit [NeZero n] in
theorem transfer (f : G → ℂ) (left : ∀ γ g, f (ratAdele n γ * g) = f g)
    (level : levelRead w f) (k : ℕ) (a : Z) (t : ℚ)
    (p : P) (b : Fin n → Fin n → LocalField p)
    (int : ∀ q : P, ∀ i j, algebraMap ℚ (LocalField q) (t * (a i j : ℚ)) -
      (adeleAt p (b i j)).2 q ∈ LocalInt q)
    (ram : ∀ i j, (algebraMap ℚ L (t * (a i j : ℚ)) -
      (adeleAt p (b i j)).2 w) / (localPi w).val ^ 4 ∈ O) :
    f (unipotent k (realSlot a t)) = f (matrixAt p (unipotent k b)) := by
  let q := fun i j => t * (a i j : ℚ)
  let u := fun i j => algebraMap ℚ Ad (q i j)
  let y := fun i j => adeleAt p (b i j)
  let z : Params := u + realSlot a t - y
  have zero (i j : Fin n) : (z i j).1 = 0 := by
    apply ratInfRingEquiv.injective
    change ratInfRingEquiv (algebraMap ℚ (InfiniteAdeleRing ℚ) (t * (a i j : ℚ)) +
      ratInfRingEquiv.symm (-((t : ℝ) * (a i j : ℝ))) - 0) = _
    rw [sub_zero,map_add,Scalar.Cusp.ratInfRingEquiv_algebraMap,
      ratInfRingEquiv.apply_symm_apply,Rat.cast_mul,Rat.cast_intCast,add_neg_cancel,map_zero]
  have digit (v : P) (i j : Fin n) : (z i j).2 v =
      algebraMap ℚ (LocalField v) (t * (a i j : ℚ)) - (adeleAt p (b i j)).2 v := by
    change algebraMap ℚ (LocalField v) (t * (a i j : ℚ)) + 0 - _ = _
    rw [add_zero]
    rfl
  obtain ⟨zeroArch,deep⟩ := deep_parameters w k z zero
    (fun v i j => by rw [digit]; exact int v i j)
    (fun i j => by rw [digit]; exact ram i j)
  have rat : unipotent k u = ratAdele n (unipotent k q) :=
    (ATG.Phase.unip_map (algebraMap ℚ Ad) k q).symm
  have eq : unipotent k u * unipotent k (realSlot a t) = unipotent k y * unipotent k z := by
    rw [← unipotent_add_mat,← unipotent_add_mat]
    exact congrArg (unipotent k) (show u + realSlot a t = y + z by
      unfold z
      rw [add_comm y,sub_add_cancel])
  rw [← left (unipotent k q),← rat,eq,level _ zeroArch deep]
  exact congrArg f (lift_unip p k b)

omit [NeZero n] in
theorem fibre_slot (f : G → ℂ) (left : ∀ γ g, f (ratAdele n γ * g) = f g)
    (level : levelRead w f) (k : ℕ) (b : B) :
    ∃ a : Z, f (unipotent k (realSlot a 1)) = f (fibre w k b) := by
  obtain ⟨a,ha⟩ := fibre_integer w b
  refine ⟨a,?_⟩
  rw [← show ((1:ℚ) : ℝ) = 1 from Rat.cast_one]
  apply transfer w f left level k a 1 w (fun i j => (b i j).val)
  · intro q i j
    rw [one_mul,map_intCast]
    apply sub_mem (by simp)
    change (RestrictedProduct.single (fun p : P => LocalInt p) w (b i j).val) q ∈ _
    by_cases h : q = w
    · subst q
      rw [RestrictedProduct.single_eq_same]
      exact (b i j).property
    rw [RestrictedProduct.single_eq_of_ne _ _ h]
    exact zero_mem _
  intro i j
  rw [one_mul,map_intCast]
  change ((a i j : L) - (RestrictedProduct.single (fun p : P => LocalInt p) w (b i j).val) w) / _ ∈ _
  rw [RestrictedProduct.single_eq_same,← neg_sub,neg_div]
  exact neg_mem (ha i j)

omit [NeZero n] in
theorem prime_slot (f : G → ℂ) (left : ∀ γ g, f (ratAdele n γ * g) = f g)
    (level : levelRead w f) (k : ℕ) (a : Z) (p : P) (m : ℕ) (dvd : modulus w ∣ m) :
    f (unipotent k (realSlot a (m / (natGenerator p : ℝ)))) =
      f (matrixAt p (unipotent k (m • (fun i j => (a i j : LocalField p) / natGenerator p)))) := by
  let b (i j : Fin n) := fun q : P => (a i j : LocalField q)
  let B₀ (i j : Fin n) : ↥(intSubring ℚ) := (a i j : ℤ)
  have entry (i j : Fin n) : algebraMap ℚ (LocalField p) (scaled m p) * (B₀ i j).val p =
      (m • (fun i j => (a i j : LocalField p) / natGenerator p)) i j := by
    change algebraMap ℚ (LocalField p) ((m : ℚ) / natGenerator p) * (a i j : LocalField p) = _
    rw [map_div₀,map_natCast,map_natCast,Pi.smul_apply,Pi.smul_apply,nsmul_eq_mul,div_mul_eq_mul_div,
      mul_div_assoc]
  have localData (i j : Fin n) : ∃ d ∈ intSubring ℚ, ∀ q : P,
      algebraMap ℚ (LocalField q) (scaled m p * (a i j : ℚ)) -
        (adeleAt p ((m • (fun i j => (a i j : LocalField p) / natGenerator p)) i j)).2 q =
        (m : LocalField q) * d q := by
    obtain ⟨d,hd,eq⟩ := (finite_part m p (B₀ i j)).2
    rw [entry] at eq
    refine ⟨d,hd,fun q => ?_⟩
    rw [map_mul,map_intCast]
    exact congrArg (fun z : 𝔸ᶠ[ℚ] => z q) eq
  have cast : (m : ℝ) / natGenerator p = (scaled m p : ℝ) := by
    rw [scaled,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  rw [cast]
  apply transfer w f left level k a (scaled m p) p _
  · intro q i j
    obtain ⟨d,hd,e⟩ := localData i j
    rw [e]
    exact mul_mem (by simp) (hd q)
  intro i j
  obtain ⟨d,hd,e⟩ := localData i j
  rw [e]
  obtain ⟨l,hl⟩ := dvd
  have unit : (natGenerator w : L) / (localPi w).val ∈ O := by
    change Valued.v ((natGenerator w : L) / (localPi w).val) ≤ 1
    rw [map_div₀,gen_val,val_localPi,div_self WithZero.exp_ne_zero]
  rw [hl,modulus,Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_div_right_comm,← div_pow]
  exact mul_mem (pow_mem unit 4) (mul_mem (by simp) (hd w))

#print axioms prime_slot
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
