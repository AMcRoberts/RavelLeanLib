import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicRepeatTransport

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
local notation "P" => LocalHecke.Prime

def outsideCount (r t : Rows) (s : r.Sheet) : ℕ :=
  let _ := localSheetsGLFintype t.p n t.j t.hj
  Fintype.card {j : t.Sheet // ¬ returnsTo r t s j}

theorem outside_total (hw : w ∈ S) (r t : Rows) (hr : r.j = 1)
    (ht : t.j = n-1) (same : r.p = t.p) (s : r.Sheet)
    (c : Sites n) (ts : List Rows) (g : G) :
    let _ := localSheetsGLFintype t.p n t.j t.hj
    (∑ j : {j : t.Sheet // ¬ returnsTo r t s j},
        (word ts (stage w c)).val (g * point r s * point t j.val)) =
      (word (t::ts) (stage w c)).val (g * point r s) - (word ts (stage w c)).val g := by
  let _ := localSheetsGLFintype t.p n t.j t.hj
  let v (j : t.Sheet) := (word ts (stage w c)).val (g * point r s * point t j)
  obtain ⟨j,hj,uniq⟩ := single_return r t hr ht same s
  let _ : Unique {a : t.Sheet // returnsTo r t s a} :=
    ⟨⟨⟨j,hj⟩⟩,fun a => Subtype.ext (uniq a.val a.property)⟩
  have ret : (∑ a : {a : t.Sheet // returnsTo r t s a}, v a.val) =
      (word ts (stage w c)).val g := by
    rw [Fintype.sum_unique]
    change v j = _
    obtain ⟨l,e⟩ := hj
    have ur := homogeneous_word _ (blend_unramified w hw c) ts r.p r.hp
    have h := ur l.val (by rw [compact_eq]; exact l.property) (g * point r s * point t j)
    rw [mul_assoc g (point r s),mul_assoc g,e] at h
    unfold v
    rw [mul_assoc]
    exact h.symm.trans (word_centre ts _ (blend_global w c) r.p g)
  have split := Fintype.sum_subtype_add_sum_subtype (returnsTo r t s) v
  rw [ret,add_comm] at split
  apply eq_sub_iff_add_eq.mpr
  rw [word,LinearMap.comp_apply,read_sheets]
  exact split

theorem align_outside (hw : w ∈ S) (hn : 1 < n) (F : Finset P)
    (r t : Rows) (hr : r.j = 1) (ht : t.j = n-1) (same : r.p = t.p)
    (away : r.p ∉ F) (s : r.Sheet) (a : t.Sheet) (ha : ¬ returnsTo r t s a)
    (c : Sites n) :
    ∃ d : Sites n, Protect w S F c d ∧
      ∀ x : List Addr, (primes x).Nodup → (primes x).toFinset ⊆ F → ∀ ts : List Rows,
      (word ts (stage w d)).val (endAtPath x * point r s) =
        (word ts (stage w c)).val (endAtPath x * point r s) ∧
      (word ts (stage w d)).val (endAtPath x * point r s * point t a) =
        ((word (t::ts) (stage w c)).val (endAtPath x * point r s) -
          (word ts (stage w c)).val (endAtPath x)) / outsideCount r t s := by
  let _ := localSheetsGLFintype t.p n t.j t.hj
  let I := {j : t.Sheet // ¬ returnsTo r t s j}
  let _ : Nonempty I := ⟨⟨a,ha⟩⟩
  choose g fix dg act using fun j : I =>
    move_child w hw hn r t hr ht same F away s a j.val ha j.property
  let B := fun j => rotateSites (g j) c
  refine ⟨(Fintype.card I : ℂ)⁻¹ • ∑ j, B j,?_,?_⟩
  · intro x nd sub ts
    have eq (j : I) : (word ts (stage w (B j))).val (endAtPath x) =
        (word ts (stage w c)).val (endAtPath x) :=
      safe_rotation w hw _ (dg j) c F (fix j) x nd sub ts
    rw [combine_words]
    simp_rw [eq]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') _
  intro x nd sub ts
  constructor
  · have eq (j : I) : (word ts (stage w (B j))).val (endAtPath x * point r s) =
        (word ts (stage w c)).val (endAtPath x * point r s) := (act j x nd sub ts c).1
    rw [combine_words]
    simp_rw [eq]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') _
  have eq (j : I) : (word ts (stage w (B j))).val (endAtPath x * point r s * point t a) =
      (word ts (stage w c)).val (endAtPath x * point r s * point t j.val) := (act j x nd sub ts c).2
  rw [combine_words]
  simp_rw [eq]
  rw [div_eq_inv_mul]
  exact congrArg ((Fintype.card I : ℂ)⁻¹ * ·) (outside_total w hw r t hr ht same s c ts _)

#print axioms align_outside
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
