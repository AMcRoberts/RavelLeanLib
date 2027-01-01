import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicRepeatAction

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

/-- One coefficient vector for the entire nonreturning orbit. -/
theorem align_family (hw : w ∈ S) (hn : 1 < n) (F : Finset P)
    (r t : Rows) (hr : r.j = 1) (ht : t.j = n-1) (same : r.p = t.p)
    (away : r.p ∉ F) (s : r.Sheet) (c : Sites n) :
    ∃ d : Sites n, Protect w S F c d ∧
      ∀ x : List Addr, (primes x).Nodup → (primes x).toFinset ⊆ F → ∀ ts : List Rows,
      (word ts (stage w d)).val (endAtPath x * point r s) =
        (word ts (stage w c)).val (endAtPath x * point r s) ∧
      ∀ a : t.Sheet, ¬ returnsTo r t s a →
      (word ts (stage w d)).val (endAtPath x * point r s * point t a) =
        ((word (t::ts) (stage w c)).val (endAtPath x * point r s) -
          (word ts (stage w c)).val (endAtPath x)) / outsideCount r t s := by
  let _ := localSheetsGLFintype t.p n t.j t.hj
  let H := {σ : Equiv.Perm t.Sheet // Acts w F r t s σ}
  let _ : Fintype H := Fintype.ofFinite _
  let _ : Nonempty H := ⟨⟨1,acts_id w F r t s⟩⟩
  choose B old act using fun σ : H => σ.property c
  let d := (Fintype.card H : ℂ)⁻¹ • ∑ σ, B σ
  have keep : Protect w S F c d := by
    intro x nd sub ts
    unfold d
    rw [combine_words]
    simp_rw [fun σ => old σ x nd sub ts]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') _
  refine ⟨d,keep,?_⟩
  intro x nd sub ts
  have first (xs : List Rows) : (word xs (stage w d)).val (endAtPath x * point r s) =
      (word xs (stage w c)).val (endAtPath x * point r s) := by
    unfold d
    rw [combine_words]
    simp_rw [fun σ => (act σ x nd sub xs).1]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') _
  refine ⟨first ts,?_⟩
  intro a ha
  let V (b : t.Sheet) := (word ts (stage w c)).val (endAtPath x * point r s * point t b)
  let W (b : t.Sheet) := (word ts (stage w d)).val (endAtPath x * point r s * point t b)
  have read (b : t.Sheet) : W b = (Fintype.card H : ℂ)⁻¹ * ∑ σ : H, V (σ.val b) := by
    unfold W d
    rw [combine_words]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ => (act σ x nd sub ts).2 b)
  have flat (b : t.Sheet) (hb : ¬ returnsTo r t s b) : W b = W a := by
    obtain ⟨τ,hτ,hit⟩ := acts_transitive w hw hn r t hr ht same F away s a b ha hb
    let f : H → H := fun σ => ⟨σ.val * τ,acts_mul w σ.property hτ⟩
    have inj : Function.Injective f := fun _ _ h => Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
    let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩)
    rw [read,read,← hit]
    exact congrArg (_ * ·) (Equiv.sum_comp e (fun σ : H => V (σ.val a)))
  let I := {j : t.Sheet // ¬ returnsTo r t s j}
  let _ : Nonempty I := ⟨⟨a,ha⟩⟩
  have total : (∑ j : I, W j.val) = _ := outside_total w hw r t hr ht same s d ts (endAtPath x)
  rw [first,keep x nd sub] at total
  have const : (∑ j : I, W j.val) = (Fintype.card I : ℂ) * W a := by
    simp_rw [show ∀ j : I, W j.val = W a from fun j => flat j.val j.property]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← total,const]
  exact (mul_div_cancel_left₀ (W a) (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')).symm

#print axioms align_family
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
