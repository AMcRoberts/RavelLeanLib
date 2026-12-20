import Foundations.Substitutions.Bell.AdelicRetry
import Foundations.Substitutions.Dynamics.PisotPrimitive

/-! Balanced decisions from ordered occurrence ranks on a fixed
sequence of block endpoint letters. No external digit tape. -/
namespace Foundations.Substitutions.Bell.FaceRace
open PisotSpec Matrix
noncomputable section

theorem rich_blocks {n : ℕ} (σ : Subst n) (hn : 2 ≤ n)
    (prim : σ.mat.IsPrimitive) :
    ∃ L : ℕ, 0 < L ∧ ∀ a b, 2 ≤ (σ.iter L b).count a := by
  obtain ⟨p,hp,pos⟩ := prim.exists_pos_pow
  refine ⟨p+p, by omega, ?_⟩
  intro a b
  have h : (n:ℤ) ≤ (σ.mat ^ (p+p)) a b := by
    rw [pow_add,Matrix.mul_apply]
    calc
      _ = ∑ _i : Fin n, (1:ℤ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        have x := pos a i
        have y := pos i b
        nlinarith
  rw [σ.mat_pow_apply] at h
  omega

/-- A vote compares its zero-based rank against the reflected rank.
The middle occurrence, when present, remains in the population. -/
def vote (m i : ℕ) : Option Bool :=
  if i < m/2 then some false else if i < m-m/2 then none else some true

theorem vote_sum (m : ℕ) (f : Option Bool → ℝ) :
    ∑ i ∈ Finset.range m, f (vote m i) =
      (m/2 : ℕ) * (f (some false) + f (some true)) + (m%2 : ℕ)*f none := by
  let a := m/2
  let b := m%2
  have e : a+b+a=m := by unfold a b; omega
  calc
    _ = ∑ i ∈ Finset.range (a+b+a), f (vote m i) := by rw [e]
    _ = _ := by
      rw [Finset.sum_range_add,Finset.sum_range_add]
      have low (i : ℕ) (hi : i ∈ Finset.range a) : vote m i = some false := by
        exact if_pos (Finset.mem_range.mp hi)
      have mid (i : ℕ) (hi : i ∈ Finset.range b) : vote m (a+i) = none := by
        have h := Finset.mem_range.mp hi
        unfold vote a b at *
        split_ifs <;> first | rfl | omega
      have high (i : ℕ) (_ : i ∈ Finset.range a) : vote m (a+b+i) = some true := by
        unfold vote a b at *
        split_ifs <;> first | rfl | omega
      rw [Finset.sum_congr rfl (fun i hi => congrArg f (low i hi)),
        Finset.sum_congr rfl (fun i hi => congrArg f (mid i hi)),
        Finset.sum_congr rfl (fun i hi => congrArg f (high i hi))]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      unfold a b
      ring

/-- Work count before the read is k+1. Matching votes choose the common
setting, unmatched votes give two children, and a missing vote waits. -/
def resolve (active : Bool) (k : ℕ) (f : ℕ → ℝ) : Option Bool → Option Bool → ℝ
  | some a, some b => if a=b then (if a=active then 1 else f k) else f (k+2)
  | _, _ => f (k+1)

def stepAvg (m n : ℕ) (active : Bool) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
      resolve active k f (vote m i) (vote n j)) / (m*n : ℝ)

def decisive (m n : ℕ) : ℝ := 4 * (m/2 : ℕ) * (n/2 : ℕ) / (m*n : ℝ)

theorem decisive_bounds {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    decisive m n ∈ Set.Icc (4/9:ℝ) 1 := by
  have aux (k : ℕ) (h : 2 ≤ k) :
      (k:ℝ) ≤ 3 * (k/2 : ℕ) ∧ 2 * ((k/2 : ℕ):ℝ) ≤ k := by
    constructor <;> norm_cast <;> omega
  obtain ⟨a,b⟩ := aux m hm
  obtain ⟨c,d⟩ := aux n hn
  have pos : 0 < (m*n : ℝ) := by positivity
  unfold decisive
  constructor
  · rw [le_div_iff₀ pos]
    nlinarith [mul_le_mul a c (by positivity) (by positivity)]
  · rw [div_le_iff₀ pos]
    nlinarith [mul_le_mul b d (by positivity) (by positivity)]

theorem step_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (active : Bool)
    (f : ℕ → ℝ) (k : ℕ) :
    stepAvg m n active f (k+1) =
      (1-decisive m n)*f (k+1) + decisive m n*(1 + f k + 2*f (k+2))/4 := by
  have e (a : ℕ) : ((a%2 : ℕ):ℝ) = a - 2*((a/2 : ℕ):ℝ) := by
    rw [eq_sub_iff_add_eq]
    norm_cast
    omega
  rw [stepAvg]
  have inner (i : ℕ) := vote_sum n (resolve active k f (vote m i))
  rw [Finset.sum_congr (rfl : Finset.range m = _) (fun i _ => inner i)]
  rw [vote_sum m (fun v => ((n/2 : ℕ):ℝ) * (resolve active k f v (some false) +
    resolve active k f v (some true)) + ((n%2 : ℕ):ℝ) * resolve active k f v none)]
  rw [e m,e n]
  cases active <;> norm_num [resolve,decisive] <;> field_simp <;> ring


def ranksRead (active : Bool) (fallback : ℕ → ℝ) : List (ℕ × ℕ) → ℕ → ℝ
  | [] => fallback
  | (m,n)::tail => stepAvg m n active (ranksRead active fallback tail)

/-- Condition on any sequence of endpoint letters. The possible intervening
occurrence ranks are a product of finite ranges. The bound is uniform over
the conditioning and over all continuation rules with values in [0,1]. -/
theorem ranks_error (active : Bool) (fallback : ℕ → ℝ)
    (hf : ∀ k, fallback k ∈ Set.Icc (0:ℝ) 1) {p : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (fix : retry p = p)
    (blocks : List (ℕ × ℕ)) (rich : ∀ b ∈ blocks, 2 ≤ b.1 ∧ 2 ≤ b.2) (k : ℕ) :
    |ranksRead active fallback blocks k - hit p k| ≤ (8/9:ℝ)^blocks.length := by
  induction blocks generalizing k with
  | nil =>
    have a := sub_nonneg.mpr hp.2
    have b := pow_le_one₀ a (show 1-p ≤ 1 by linarith [hp.1]) (n := k)
    simp only [ranksRead,hit,List.length_nil,pow_zero]
    exact abs_le.mpr ⟨by linarith [(hf k).1,pow_nonneg a k],by linarith [(hf k).2]⟩
  | cons pair rest ih =>
    obtain ⟨m,n⟩ := pair
    obtain ⟨hm,hn⟩ := rich (m,n) (by simp)
    have bd := decisive_bounds hm hn
    have err := ih (fun b hb => rich b (List.mem_cons_of_mem _ hb))
    cases k with
    | zero =>
      simp only [ranksRead,stepAvg,hit,pow_zero,sub_self,abs_zero]
      positivity
    | succ k =>
      rw [ranksRead,step_eq hm hn,List.length_cons,pow_succ]
      let d := decisive m n
      let f := ranksRead active fallback rest
      let t := (8/9:ℝ)^rest.length
      have hd : 0 ≤ d := by unfold d; linarith [bd.1]
      have hc : 0 ≤ 1-d := sub_nonneg.mpr bd.2
      have main : |(1-d)*f (k+1) + d*(1+f k+2*f (k+2))/4 - hit p (k+1)| ≤
          (1-d)*t + d*(t+2*t)/4 := by
        have he : (1-d)*f (k+1) + d*(1+f k+2*f (k+2))/4 - hit p (k+1) =
            (1-d)*(f (k+1)-hit p (k+1)) +
            d*((f k-hit p k)+2*(f (k+2)-hit p (k+2)))/4 := by
          linear_combination -d * harmonic_hit fix k
        rw [he]
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_of_nonneg hc,abs_div,abs_mul,abs_of_nonneg hd,
          abs_of_pos (by norm_num : (0:ℝ)<4)]
        refine add_le_add (mul_le_mul_of_nonneg_left (err _) hc) ?_
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ hd
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact add_le_add (err _) (mul_le_mul_of_nonneg_left (err _) (by norm_num))
      apply main.trans
      change _ ≤ t*(8/9)
      have hdt := mul_le_mul_of_nonneg_right (show 4/9 ≤ d from bd.1)
        (show 0 ≤ t by unfold t; positivity)
      linarith


theorem mode_independent (f : ℕ → ℝ) (l : List (ℕ × ℕ))
    (h : ∀ b ∈ l, 2 ≤ b.1 ∧ 2 ≤ b.2) :
    ranksRead false f l = ranksRead true f l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨m,n⟩ := a
    obtain ⟨hm,hn⟩ := h (m,n) (by simp)
    have e := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    funext k
    cases k with
    | zero => rfl
    | succ k => rw [ranksRead,ranksRead,step_eq hm hn,step_eq hm hn,e]

theorem ranks_score (active : Bool) (f : ℕ → ℝ)
    (hf : ∀ k, f k ∈ Set.Icc (0:ℝ) 1)
    (l : List (ℕ × ℕ)) (h : ∀ b ∈ l, 2 ≤ b.1 ∧ 2 ≤ b.2) :
    |gateScore (ranksRead active f l 1) - 2*Real.sqrt 2| ≤ 4*(8/9:ℝ)^l.length := by
  let p := Real.sqrt 2 / 2
  have hp : p ∈ Set.Icc (0:ℝ) 1 := by
    dsimp [p]; constructor
    · positivity
    · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have e : gateScore p = 2*Real.sqrt 2 := by rw [duty_score]; unfold p; ring
  have b := ranks_error active f hf hp ((retry_fixed hp.1).mpr e) l h 1
  rw [show hit p 1 = p by simp [hit]] at b
  rw [← e,duty_score,duty_score,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact mul_le_mul_of_nonneg_left b (by norm_num)

/-- The endpoint letters in order from a seed face toward a fine face.
A round descends through two successive blocks. -/
def multiplicities {n : ℕ} (σ : Subst n) (L : ℕ) (v : ℕ → Fin n) (i : ℕ) :=
  ((σ.iter L (v (2*i+1))).count (v (2*i)),
   (σ.iter L (v (2*i+2))).count (v (2*i+1)))

def rankBlocks {n : ℕ} (σ : Subst n) (L : ℕ) (v : ℕ → Fin n) (r : ℕ) :=
  (List.range r).map (multiplicities σ L v)

theorem occurrence_limit {n : ℕ} (σ : Subst n) (hn : 2 ≤ n)
    (prim : σ.mat.IsPrimitive) :
    ∃ L : ℕ, 0 < L ∧ ∀ (v : ℕ → Fin n) (active : Bool) (f : ℕ → ℝ),
      (∀ k, f k ∈ Set.Icc (0:ℝ) 1) →
      Filter.Tendsto (fun r => gateScore (ranksRead active f (rankBlocks σ L v r) 1))
        Filter.atTop (nhds (2*Real.sqrt 2)) := by
  obtain ⟨L,hl,rich⟩ := rich_blocks σ hn prim
  refine ⟨L,hl,?_⟩
  intro v active f hf
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 8/9) (by norm_num : (8:ℝ)/9 < 1)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht (ε/4) (by positivity)
  refine ⟨N,fun r hr => ?_⟩
  have b := ranks_score active f hf (rankBlocks σ L v r) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨rich _ _,rich _ _⟩)
  rw [Real.dist_eq]
  apply b.trans_lt
  simp only [rankBlocks,List.length_map,List.length_range]
  have h := hN r hr
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at h
  linarith

/-- Repeating a decisive vote gives equal labels, with no split.
At a middle occurrence the detector waits. -/
theorem duplicated_vote (m : ℕ) (active : Bool) :
    (∑ i ∈ Finset.range m, resolve active 0 (fun k => if k=0 then 0 else 1/2)
      (vote m i) (vote m i)) = (m:ℝ)/2 := by
  have e : ((m%2 : ℕ):ℝ) = m - 2*((m/2 : ℕ):ℝ) := by
    rw [eq_sub_iff_add_eq]
    norm_cast
    omega
  rw [vote_sum m (fun v => resolve active 0 (fun k => if k=0 then 0 else 1/2) v v),e]
  cases active <;> norm_num [resolve] <;> ring

end
end Foundations.Substitutions.Bell.FaceRace
