import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSiteRotation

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
local notation "K" => integralLevelGL n


open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
local notation "Γ" => GL (Fin n) ℤ

/-- Move the real site, preserving its finite coordinate exactly. -/
def rotate (g : Γ) (z : G) :=
  let a := ratArch n (intFactor (finite n z))
  archEmbed (a⁻¹ * arch n (shiftBy g) * a) * z

omit [NeZero n] in
theorem normal_rotate (g : Γ) (z : G) :
    normal w (rotate g z) = archEmbed (arch n (shiftBy g)) * normal w z := by
  have e : finite n (rotate g z) = finite n z := by
    rw [rotate,map_mul,finite_archEmbed,one_mul]
  apply joint
  · unfold normal cleared
    simp only [map_mul,arch_archEmbed,arch_one,mul_one,arch_ratAdele,e]
    rw [rotate,map_mul,arch_archEmbed,← mul_assoc,← mul_assoc,mul_inv_cancel_left,mul_assoc]
  · unfold normal pr cleared
    simp only [map_mul,finite_archEmbed,one_mul,e]

theorem stage_linear (c : Sites n) (g : G) :
    (stage w c).val g =
      Finsupp.linearCombination ℂ (fun z : G => (source w n).val (g * normal w z)) c := by
  rw [stage,blend_eval]
  rfl

def rotateSites (g : Γ) (c : Sites n) : Sites n :=
  c.sum fun z a => a • Finsupp.single (rotate g z) (1 : ℂ)

theorem rotate_stage (g : Γ) (hg : deep w g) (c : Sites n) :
    stage w (rotateSites g c) = transport (shiftBy g) (stage w c) := by
  let b := (shiftBy g)⁻¹ * archEmbed (arch n (shiftBy g))
  have ha : arch n b = 1 := by rw [show b = _ from rfl,map_mul,map_inv,arch_archEmbed,inv_mul_cancel]
  have hb : levelFour w (finite n b) := by
    unfold b
    rw [map_mul,finite_archEmbed,mul_one,shiftBy,← map_inv,inv_inv,finite_ratAdele]
    exact deep_level w g hg
  apply Subtype.ext
  funext x
  change _ = (stage w c).val (x * shiftBy g)
  rw [← smooth_stage w c b ha hb,show x * shiftBy g * b = x * archEmbed (arch n (shiftBy g))
    from by unfold b; rw [← mul_assoc,mul_inv_cancel_right]]
  rw [rotateSites,combine,stage,blend_eval]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro z _
  dsimp only
  rw [stage_linear,Finsupp.linearCombination_single,one_smul,normal_rotate,mul_assoc]

theorem rotate_word (hw : w ∈ S) (g : Γ) (hg : deep w g) (c : Sites n) (rs : List Rows) :
    word rs (stage w (rotateSites g c)) = transport (shiftBy g) (word rs (stage w c)) := by
  induction rs with
  | nil => exact rotate_stage w g hg c
  | cons r rs ih =>
    change sheets r (word rs (stage w (rotateSites g c))) = transport (shiftBy g) (sheets r (word rs (stage w c)))
    rw [ih]
    exact (integral_shift _ (shift_integral g) r.p _
      (homogeneous_word _ (blend_unramified w hw c) rs r.p r.hp)).2 r rfl

theorem rotate_root (hw : w ∈ S) (g : Γ) (hg : deep w g) (c : Sites n) (rs : List Rows) :
    (word rs (stage w (rotateSites g c))).val 1 = (word rs (stage w c)).val 1 := by
  rw [rotate_word w hw g hg]
  let φ := word rs (stage w c)
  change φ.val (1 * shiftBy g) = φ.val 1
  rw [one_mul,shiftBy]
  exact (congrArg φ.val (mul_one _).symm).trans (φ.property.2.2.1 _ _)

theorem rotate_child (hw : w ∈ S) (g : Γ) (hg : deep w g) (c : Sites n) (rs : List Rows)
    (r : Rows) (x : List Addr) (nd : (r.p :: primes x).Nodup)
    (fix : Fixes (primes x).toFinset g) (s : r.Sheet) :
    (word rs (stage w (rotateSites g c))).val (endAtPath x * point r s) =
    (word rs (stage w c)).val (endAtPath x * point r (perm r g s)) := by
  have same : x.map (turn g) = x := by
    refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
    intro a ha
    have p : a.1.p ∈ (primes x).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
    unfold turn
    rw [keep_other _ _ _ fix p]
    rfl
  have good (p) (hp : p ∈ primes (⟨r,s⟩::x)) : p ∉ S := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    exact a.1.hp
  rw [rotate_word w hw g hg]
  have h := path_turn (word rs (stage w c)) (⟨r,s⟩::x) nd
    (fun p hp => homogeneous_word _ (blend_unramified w hw c) rs p (good p hp)) g
  rw [List.map_cons,same] at h
  exact h

#print axioms rotate_child
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
