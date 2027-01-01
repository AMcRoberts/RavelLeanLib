import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicCarry

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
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
local notation "Γ" => GL (Fin n) ℤ

def allowed (F : Finset P) (n : ℕ) : Subgroup (GL (Fin n) ℤ) where
  carrier := {g | Fixes F g ∧ deep w g}
  one_mem' := ⟨fun _ _ => map_one _,map_one _⟩
  mul_mem' := by
    rintro a b ⟨ha,da⟩ ⟨hb,db⟩
    refine ⟨fun p hp => by rw [map_mul,ha p hp,hb p hp,mul_one],?_⟩
    unfold deep at da db ⊢
    rw [map_mul,da,db,mul_one]
  inv_mem' := by
    rintro a ⟨ha,da⟩
    refine ⟨fun p hp => by rw [map_inv,ha p hp,inv_one],?_⟩
    unfold deep at da ⊢
    rw [map_inv,da,inv_one]

variable (F : Finset LocalHecke.Prime) (W : Finset (List (HeckeConstraint n S)))
def ends := W.biUnion fun rs => sites 1 rs
local notation "H" => (allowed w F n)

def signature (g : H) (z : ↥(ends W)) (φ : spherical n S) :=
  φ.val.val (z.val * shiftBy g.val)

abbrev Atlas := Set.range (signature w F W)

theorem permutes (g : H) (z : ↥(ends W)) :
    ∃ v : ↥(ends W), ∀ φ : spherical n S, signature w F W g z φ = φ.val.val v.val := by
  obtain ⟨rs,hr,hz⟩ := Finset.mem_biUnion.mp z.property
  obtain ⟨v,hv,eq⟩ := carry_read rs g.val z.val hz
  exact ⟨⟨v,Finset.mem_biUnion.mpr ⟨rs,hr,hv⟩⟩,eq⟩

instance atlasFinite : Finite ↥(Atlas w F W) := by
  let L := fun (σ : ↥(ends W) → ↥(ends W)) (z : ↥(ends W)) (φ : spherical n S) =>
    φ.val.val (σ z).val
  apply Set.finite_coe_iff.mpr
  apply (Set.finite_range L).subset
  rintro _ ⟨g,rfl⟩
  choose σ eq using permutes w F W g
  exact ⟨σ,funext fun z => funext fun φ => (eq z φ).symm⟩

theorem signature_mul (g h : H) (z : ↥(ends W)) (φ : spherical n S) :
    signature w F W (g*h) z φ = signature w F W h z (shifted g.val φ) := by
  change φ.val.val (z.val * shiftBy (g.val*h.val)) =
    φ.val.val (z.val * shiftBy h.val * shiftBy g.val)
  rw [shiftBy,shiftBy,shiftBy,map_mul,_root_.mul_inv_rev,map_mul,mul_assoc]

theorem signature_right {a b : H} (h : H)
    (eq : signature w F W a = signature w F W b) :
    signature w F W (a*h) = signature w F W (b*h) := by
  funext z φ
  obtain ⟨v,hv⟩ := permutes w F W h z
  rw [signature_mul,signature_mul,hv,hv]
  exact congrFun (congrFun eq v) φ

def advance (h : H) (u : ↥(Atlas w F W)) : ↥(Atlas w F W) :=
  ⟨_,u.property.choose*h,rfl⟩

theorem advance_value (h : H) (u : ↥(Atlas w F W)) :
    (advance w F W h u).val = signature w F W (u.property.choose*h) := rfl

theorem undo_advance (h : H) (u : ↥(Atlas w F W)) :
    advance w F W h⁻¹ (advance w F W h u) = u := by
  apply Subtype.ext
  rw [advance_value]
  have e := signature_right w F W h⁻¹
    (show signature w F W (advance w F W h u).property.choose =
      signature w F W (u.property.choose*h) from (advance w F W h u).property.choose_spec)
  rw [e,mul_inv_cancel_right]
  exact u.property.choose_spec

def advancePerm (h : H) : Equiv.Perm ↥(Atlas w F W) :=
  ⟨advance w F W h,advance w F W h⁻¹,undo_advance w F W h,by
    intro u
    simpa only [inv_inv] using undo_advance w F W h⁻¹ u⟩

variable [NeZero n]

/-- One finite action, using the same representative on all tested words.
All continuations are preserved on earlier protected paths. -/
theorem joint_cut (hw : w ∈ S) (c : Sites n) :
    ∃ d : Sites n, Protect w S F c d ∧
      ∀ z ∈ ends W, ∀ h : H, ∀ ts : List Rows,
        (word ts (stage w d)).val (z * shiftBy h.val) = (word ts (stage w d)).val z := by
  let I := ↥(Atlas w F W)
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Nonempty I := ⟨⟨_,1,rfl⟩⟩
  let B (i : I) := rotateSites i.property.choose.val c
  let d := (Fintype.card I : ℂ)⁻¹ • ∑ i, B i
  refine ⟨d,?_,?_⟩
  · intro x nd sub ts
    have keep (i : I) : (word ts (stage w (B i))).val (endAtPath x) =
        (word ts (stage w c)).val (endAtPath x) :=
      safe_rotation w hw _ i.property.choose.property.2 c F i.property.choose.property.1 x nd sub ts
    unfold d
    rw [combine_words]
    simp_rw [keep]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') _
  intro z hz h ts
  let φ : spherical n S := ⟨word ts (stage w c),homogeneous_word _ (blend_unramified w hw c) ts⟩
  let R := fun i : I => i.val ⟨z,hz⟩ φ
  have eq (i : I) : (word ts (stage w (B i))).val z = R i := by
    unfold B
    rw [rotate_word w hw _ i.property.choose.property.2]
    exact congrFun (congrFun i.property.choose_spec ⟨z,hz⟩) φ
  have shifted_eq (i : I) :
      (word ts (stage w (B i))).val (z * shiftBy h.val) = R (advancePerm w F W h i) := by
    unfold B
    rw [rotate_word w hw _ i.property.choose.property.2]
    exact (signature_mul w F W i.property.choose h ⟨z,hz⟩ φ).symm
  unfold d
  rw [combine_words,combine_words]
  simp_rw [eq,shifted_eq]
  rw [Equiv.sum_comp (advancePerm w F W h) R]

#print axioms joint_cut
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
