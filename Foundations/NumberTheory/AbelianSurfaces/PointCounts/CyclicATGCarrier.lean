import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicATGDigits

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

def modulus (p : P) := natGenerator p ^ 4

theorem modulus_pos (p : P) : 0 < modulus p := pow_pos (prime_natGenerator p).pos 4

/-- A level remembers the residue, without retaining the prime that
witnesses it. Restriction preserves that exact label. -/
def residues (F : Finset P) (m : ℕ) : Set (Fin (modulus w)) :=
  {i | ∃ p : P, p ∉ F ∧ p ≠ w ∧ max m (modulus w) < natGenerator p ∧
    natGenerator p % modulus w = i.val}

theorem residue_mono (F : Finset P) : Antitone (residues w F) := by
  intro a b le i hi
  obtain ⟨p,hp,ne,h,r⟩ := hi
  exact ⟨p,hp,ne,(max_le_max_right _ le).trans_lt h,r⟩

def restrictResidue (F : Finset P) (m : ℕ) (i : ↥(residues w F (m+1))) :
    ↥(residues w F m) :=
  ⟨i.val,residue_mono w F (Nat.le_succ m) i.property⟩

theorem residue_live (F : Finset P) (m : ℕ) : Nonempty ↥(residues w F m) := by
  obtain ⟨p,_,hp,_,_⟩ := largePair (max (max m (modulus w)) ((insert w F).sup natGenerator))
  obtain ⟨above,out⟩ := max_lt_iff.mp hp
  have away : p ∉ insert w F := fun h => out.not_ge (Finset.le_sup h)
  rw [Finset.mem_insert,not_or] at away
  exact ⟨⟨⟨_,Nat.mod_lt _ (modulus_pos w)⟩,p,away.2,away.1,above,rfl⟩⟩

theorem residue_thread (F : Finset P) :
    ∃ r : Fin (modulus w), 0 < r.val ∧ ∀ m, ∃ p : P, p ∉ F ∧ p ≠ w ∧
      max m (modulus w) < natGenerator p ∧ natGenerator p % modulus w = r.val := by
  obtain ⟨k,settled⟩ := Foundations.Logic.CapacityRank.stabilize _ (residue_mono w F)
  have full := (complete_survival.{0,0} («L» := fun m => ↥(residues w F m)) (restrictResidue w F)).1
  obtain ⟨b⟩ := full.existence.mpr (residue_live w F)
  let i := (b.val k).val
  have live (m) : i ∈ residues w F m := by
    apply residue_mono w F (le_max_right k m)
    rw [settled _ (le_max_left _ _)]
    exact (b.val k).property
  refine ⟨i,?_,live⟩
  obtain ⟨p,_,ne,_,eq⟩ := live k
  apply Nat.pos_of_ne_zero
  intro zero
  obtain ⟨d,hd⟩ := Nat.dvd_of_mod_eq_zero (eq.trans zero)
  apply ne
  apply ((prime_digit w p).mp _).symm
  rw [hd,modulus,Nat.cast_mul,Nat.cast_pow,(prime_digit w w).mpr rfl,zero_pow (by decide : 4 ≠ 0),zero_mul]

def realSlot (A : Z) (t : ℝ) : Params :=
  fun i j => (ratInfRingEquiv.symm (-(t * (A i j : ℝ))),0)

omit [NeZero n] in
theorem slot_cont (A : Z) : Continuous (realSlot A) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (Scalar.Cusp.ratInfRingEquiv_symm_continuous.comp
    (continuous_id.mul continuous_const).neg).prodMk continuous_const

omit [NeZero n] in
theorem real_zero (A : Z) : realSlot A 0 = 0 := by
  funext i j
  simp [realSlot]
  rfl

omit [NeZero n] in
theorem fibre_integer (b : B) :
    ∃ a : Z, ∀ i j, ((b i j).val - (a i j : L)) / (localPi w).val ^ 4 ∈ O := by
  choose a ha using fun i j => digit_exact w (b i j) 4
  exact ⟨a,ha⟩

#print axioms residue_thread
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
