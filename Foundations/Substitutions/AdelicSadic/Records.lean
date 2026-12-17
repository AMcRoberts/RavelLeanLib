/- Ravel Project, various models
The joint residue and word at an interior cut are described by a
bounded amount of data, namely one occurrence and the following letter. -/
import Foundations.Substitutions.AdelicSadic.Complexity
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Subst Matrix
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat
local notation "Seq" => ℤ → Fin d

abbrev Record (F : Family d) (σ : ℕ → F.ι) (n : ℕ) := Occ F σ n × Fin d

def recordAt (F : Family d) (σ : ℕ → F.ι) (n L : ℕ) (e : Record F σ n) :
    List (Fin d) × Residue F.mat n :=
  let u := segWord F σ 0 n e.1.1
  let v := segWord F σ 0 n e.2
  let r := e.1.2.val
  (((u.drop r) ++ v).take L,residue F.mat n (ab (u.take r)))

def short (F : Family d) (σ : ℕ → F.ι) (n L : ℕ) :=
  ∀ i, L ≤ (segWord F σ 0 n i).length

omit [NeZero d] in
theorem flat_record (σ : ℕ → F.ι) (n L : ℕ) (h : short F σ n L) (u : List (Fin d))
    (i : ℕ) (hi : i < (u.flatMap (segWord F σ 0 n)).length)
    (le : i+L ≤ (u.flatMap (segWord F σ 0 n)).length) :
    let W := u.flatMap (segWord F σ 0 n)
    ( (W.drop i).take L, residue F.mat n (ab (W.take i)) ) ∈ Set.range (recordAt F σ n L) := by
  let f := segWord F σ 0 n
  induction u generalizing i with
  | nil => simp at hi
  | cons a u ih =>
    intro W
    have e : W = f a ++ u.flatMap f := List.flatMap_cons
    rw [e]
    rw [List.flatMap_cons,List.length_append] at hi le
    by_cases small : i < (f a).length
    · rw [List.take_append_of_le_length small.le,List.drop_append_of_le_length small.le]
      have t := List.length_drop (l := f a) (i := i)
      cases u with
      | nil =>
        refine ⟨(⟨a,⟨i,small⟩⟩,a),Prod.ext ?_ rfl⟩
        have b : L ≤ ((f a).drop i).length := by
          simp only [List.flatMap_nil,List.length_nil,add_zero] at le
          change i+L ≤ (f a).length at le
          omega
        change ((f a |>.drop i) ++ f a).take L = _
        simp [List.take_append_of_le_length b]
      | cons j t =>
        refine ⟨(⟨a,⟨i,small⟩⟩,j),Prod.ext ?_ rfl⟩
        rw [List.flatMap_cons,← List.append_assoc,List.take_append_of_le_length]
        · rfl
        · rw [List.length_append]
          exact (h j).trans (Nat.le_add_left _ _)
    · have lo := le_of_not_gt small
      have b := ih (i-(f a).length) (by change (f a).length + _ > i at hi; omega)
        (by change i + L ≤ (f a).length + _ at le; omega)
      rw [List.drop_append,List.drop_eq_nil_of_le lo,List.nil_append,
        List.take_append,List.take_of_length_le lo,ab_append,map_add]
      have z : residue F.mat n (ab (f a)) = 0 := by
        unfold f
        rw [segWord_ab,residue,← LinearMap.mem_ker,Submodule.ker_mkQ]
        exact ⟨_,rfl⟩
      rw [z,zero_add]
      exact b

theorem segment_record (σ : ℕ → F.ι) {n L N : ℕ} (h : short F σ n L) (ge : n ≤ N)
    (a : Fin d) (i : ℕ) (hi : i < (segWord F σ 0 N a).length)
    (le : i+L ≤ (segWord F σ 0 N a).length) :
    (((segWord F σ 0 N a).drop i).take L,residue F.mat n (ab ((segWord F σ 0 N a).take i)))
      ∈ Set.range (recordAt F σ n L) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ge
  rw [AdelicSadic.segWord_add] at hi le ⊢
  exact flat_record σ n L h _ i hi le

include ctx in
theorem ratios (σ : ℕ → F.ι) :
    ∃ C : ℕ, ∀ n, ∃ L : ℕ, 0 < L ∧ short F σ n L ∧
      Nat.card (Record F σ n) ≤ C * L := by
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ ctx.v Finset.univ_nonempty
  let b := ∑ i, ctx.v i
  have cap (i) : ctx.v i ≤ b := Finset.single_le_sum (f := ctx.v)
    (fun j _ => (ctx.hv_pos j).le) (Finset.mem_univ i)
  have p := ctx.hv_pos a
  have r := p.trans_le (cap a)
  obtain ⟨c,hc⟩ := exists_nat_gt (b / ctx.v a)
  rw [div_lt_iff₀ p] at hc
  refine ⟨d*c*c*d,fun n => ?_⟩
  let W := segWord F σ 0 n
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => (W i).length) Finset.univ_nonempty
  let L := (W i).length
  have bound (x : List (Fin d)) : x.length * ctx.v a ≤ (x.map ctx.v).sum ∧
      (x.map ctx.v).sum ≤ x.length * b := by
    induction x with
    | nil => simp
    | cons j t ih =>
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
      constructor <;> linarith [ha j (Finset.mem_univ j),cap j,ih.1,ih.2]
  have len (j) : (W j).length ≤ c*c*L := by
    have hp := pow_pos ctx.hβ_pos n
    have e (l) : ((W l).map ctx.v).sum = F.beta^n * ctx.v l := ctx.height_word σ n l
    have h₁ : ((W j).length:ℝ) ≤ F.beta^n * c := by
      apply le_of_mul_le_mul_right _ p
      rw [mul_assoc]
      exact (bound (W j)).1.trans ((e j).le.trans (mul_le_mul_of_nonneg_left ((cap j).trans hc.le) hp.le))
    have h₂ : F.beta^n ≤ L * (c:ℝ) := by
      apply le_of_mul_le_mul_right _ p
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ha i (Finset.mem_univ i)) hp.le).trans
        ((e i).ge.trans ((bound (W i)).2.trans (mul_le_mul_of_nonneg_left hc.le (by positivity))))
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg c))
    rw [mul_assoc,mul_comm (L:ℝ)] at h₃
    exact_mod_cast h₃
  refine ⟨L,List.length_pos_of_ne_nil (ctx.word_nonempty σ n i),fun j => hi j (Finset.mem_univ j),?_⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ (∑ _j : Fin d, c*c*L) * d := Nat.mul_le_mul_right d (Finset.sum_le_sum fun j _ => len j)
    _ = _ := by simp; ring
end
end PisotSpec.AdelicSadic.SadicGeomContext
