import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicPairPerm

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

theorem sibling_perm (hw : w ∈ S) (hn : 1 < n) (F : Finset P)
    (r t : Rows) (hr : r.j = 1) (ht : t.j = n-1) (same : r.p = t.p)
    (away : r.p ∉ F) (s : r.Sheet) (a b : t.Sheet)
    (ha : ¬ returnsTo r t s a) (hb : ¬ returnsTo r t s b) :
    ∃ σ : DoublePerm r t, Permitted w F r t σ ∧ σ.2 (s,a) = (s,b) := by
  obtain ⟨p,hp,π,hπ,d,ld,hd,z⟩ := r
  obtain ⟨q,hq,τ,hτ,e,le,he,y⟩ := t
  change p = q at same
  change d = 1 at hr
  change e = n-1 at ht
  subst q d e
  let r : Rows := ⟨p,hp,π,hπ,1,ld,hd,z⟩
  let t : Rows := ⟨p,hq,τ,hτ,n-1,le,he,y⟩
  have ne : p ≠ w := fun h => hp (h.symm ▸ hw)
  obtain ⟨g,l,fix,dg,first,second⟩ := arbitrary_first p w F hp hn away ne s a b
    (fun h => ha ((return_local p hp hn s a).mpr h))
    (fun h => hb ((return_local p hp hn s b).mpr h))
  obtain ⟨σ,ok,_,act⟩ := pair_perm w hw r t rfl F away g fix dg
  refine ⟨σ,ok,act s l first a b ?_⟩
  obtain ⟨k,h⟩ := column_action p l a
  rw [second] at h
  refine ⟨k,?_⟩
  exact (map_mul (matrixAt p) _ _).symm.trans
    ((congrArg (matrixAt p) h).trans (map_mul (matrixAt p) _ _))

theorem all_steps (hw : w ∈ S) (hn : 1 < n) (F : Finset P)
    (r t : Rows) (hr : r.j = 1) (ht : t.j = n-1) (same : r.p = t.p)
    (away : r.p ∉ F) (c : Sites n) :
    ∃ d : Sites n, Protect w S F c d ∧
      ∀ x : List Addr, (primes x).Nodup → (primes x).toFinset ⊆ F → ∀ ts : List Rows,
      ∀ s : r.Sheet,
      (word ts (stage w d)).val (endAtPath x * point r s) =
        (word (r::ts) (stage w c)).val (endAtPath x) / r.degree ∧
      ∀ a : t.Sheet, ¬ returnsTo r t s a →
      (word ts (stage w d)).val (endAtPath x * point r s * point t a) =
        ((word (r::t::ts) (stage w c)).val (endAtPath x) / r.degree -
          (word ts (stage w c)).val (endAtPath x)) / outsideCount r t s := by
  let _ := localSheetsGLFintype r.p n r.j r.hj
  let _ := localSheetsGLFintype t.p n t.j t.hj
  let H := {σ : DoublePerm r t // Permitted w F r t σ}
  let _ : Fintype H := Fintype.ofFinite _
  let _ : Nonempty H := ⟨⟨1,perm_one w F r t⟩⟩
  choose B old act using fun σ : H => σ.property c
  let d := (Fintype.card H : ℂ)⁻¹ • ∑ σ, B σ
  have keep : Protect w S F c d := by
    intro x nd sub ts
    unfold d
    rw [combine_words]
    simp_rw [fun σ => old σ x nd sub ts]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') _
  have shift (τ : DoublePerm r t) (hτ : Permitted w F r t τ) (V : DoublePerm r t → ℂ) :
      (∑ σ : H, V (σ.val * τ)) = ∑ σ : H, V σ.val := by
    let f : H → H := fun σ => ⟨σ.val * τ,perm_mul w σ.property hτ⟩
    have inj : Function.Injective f := fun _ _ h => Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
    let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩)
    exact Equiv.sum_comp e (fun σ : H => V σ.val)
  refine ⟨d,keep,?_⟩
  intro x nd sub ts s
  have first (xs : List Rows) :
      (word xs (stage w d)).val (endAtPath x * point r s) =
        (word (r::xs) (stage w c)).val (endAtPath x) / r.degree := by
    let V (b : r.Sheet) := (word xs (stage w c)).val (endAtPath x * point r b)
    let W (b : r.Sheet) := (word xs (stage w d)).val (endAtPath x * point r b)
    have read (b : r.Sheet) : W b = (Fintype.card H : ℂ)⁻¹ * ∑ σ : H, V (σ.val.1 b) := by
      unfold W d
      rw [combine_words]
      exact congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ => (act σ x nd sub xs).1 b)
    have flat (b : r.Sheet) : W b = W s := by
      obtain ⟨g,fix,dg,hit⟩ := deep_move w r (fun h => r.hp (h.symm ▸ hw)) F away s b
      obtain ⟨τ,hτ,e,_⟩ := pair_perm w hw r t same F away g fix dg
      rw [read,read,← hit,← e]
      exact congrArg (_ * ·) (shift τ hτ (fun σ => V (σ.1 s)))
    have sum : (∑ b, W b) = (word (r::xs) (stage w c)).val (endAtPath x) := by
      rw [← keep x nd sub,word,LinearMap.comp_apply,read_sheets]
      rfl
    simp_rw [flat] at sum
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
    rw [← sum]
    exact (mul_div_cancel_left₀ (W s) (Nat.cast_ne_zero.mpr r.degree_pos.ne')).symm
  refine ⟨first ts,?_⟩
  intro a ha
  let V (b : r.Sheet × t.Sheet) :=
    (word ts (stage w c)).val (endAtPath x * point r b.1 * point t b.2)
  let W (b : t.Sheet) := (word ts (stage w d)).val (endAtPath x * point r s * point t b)
  have read (b : t.Sheet) : W b = (Fintype.card H : ℂ)⁻¹ * ∑ σ : H, V (σ.val.2 (s,b)) := by
    unfold W d
    rw [combine_words]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ => (act σ x nd sub ts).2 (s,b))
  have flat (b : t.Sheet) (hb : ¬ returnsTo r t s b) : W b = W a := by
    obtain ⟨τ,hτ,hit⟩ := sibling_perm w hw hn F r t hr ht same away s a b ha hb
    rw [read,read,← hit]
    exact congrArg (_ * ·) (shift τ hτ (fun σ => V (σ.2 (s,a))))
  let I := {j : t.Sheet // ¬ returnsTo r t s j}
  let _ : Nonempty I := ⟨⟨a,ha⟩⟩
  have total : (∑ j : I, W j.val) = _ := outside_total w hw r t hr ht same s d ts (endAtPath x)
  rw [first,keep x nd sub] at total
  have const : (∑ j : I, W j.val) = (Fintype.card I : ℂ) * W a := by
    simp_rw [show ∀ j : I, W j.val = W a from fun j => flat j.val j.property]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← total,const]
  exact (mul_div_cancel_left₀ (W a) (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')).symm

#print axioms all_steps
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
