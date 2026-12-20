import Foundations.Substitutions.WilsonTick.RavelCloverNativeSpectatorWord

/-! # Controlling the response to motion of the time insertion -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}


def entry (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (s t : ℝ) :=
  read g slope N p (oddAddress N s + oddAddress N t + 1)

theorem tick_mono {s t : ℝ} (le : s ≤ t) (N : ℕ) : oddAddress N s ≤ oddAddress N t := by
  unfold oddAddress oddScale
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.floor_mono
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right le (by positivity))
      (by norm_num)))) _

theorem entry_band (hs : 0 ≤ slope) {N p : ℕ} {a b : ℝ}
    (fit : 2*oddAddress N b+1 ≤ (p+1)*(N+2)) (x y : Icc a b) :
    entry g slope N p b b ≤ entry g slope N p x y ∧
    entry g slope N p x y ≤ entry g slope N p a a := by
  have addr (s t : ℝ) :
      oddAddress N s + oddAddress N t + 1 = 2*(oddScale s N + oddScale t N + 1)+1 := by
    unfold oddAddress
    omega
  have lo := tick_mono x.property.1 N
  have hi := tick_mono x.property.2 N
  have lo' := tick_mono y.property.1 N
  have hi' := tick_mono y.property.2 N
  unfold entry
  rw [addr b b,addr x y,addr a a]
  unfold oddAddress at *
  exact ⟨(read_order hs N p (by omega) (by omega) (by omega)).2,
    (read_order hs N p (by omega) (by omega) (by omega)).2⟩

namespace Spectator

theorem increment_bound (hs : 0 ≤ slope) {N p : ℕ} (hz : 0 < traceNormalization g slope N)
    (w : Spectator g slope N p) {a b : ℝ} (fit : 2*oddAddress N b+1 ≤ (p+1)*(N+2))
    (s t : Times) (sx : s.val ∈ Icc a b) (tx : t.val ∈ Icc a b) :
    (w.response s - w.response t)^2 ≤
      (2*(entry g slope N p a a - entry g slope N p b b)) * w.sizeSq := by
  let u : Fin 2 → ℕ := ![oddAddress N s.val,oddAddress N t.val]
  let v : Fin 2 → ℝ := ![1,-1]
  have bounds (r : Times) (hr : r.val ≤ b) :
      1 ≤ oddAddress N r.val ∧ oddAddress N r.val + 2 ≤ (p+1)*(N+2) := by
    have h := tick_mono hr N
    unfold oddAddress at *
    omega
  have inside (i) : 1 ≤ u i ∧ u i + 2 ≤ (p+1)*(N+2) := by
    fin_cases i
    · exact bounds s sx.2
    · exact bounds t tx.2
  have lo := fun i => (inside i).1
  have hi := fun i => (inside i).2
  have c := (sharp_probe (g := g) hs N p u v lo hi).1.2 _ (word_cont g slope N p w.y)
  rw [← mixed_eq hz u v lo hi w.fit] at c
  have e : mixed g slope N p u v w.y = w.response s - w.response t := by
    simp [mixed,response,u,v,Fin.sum_univ_two,sub_eq_add_neg]
  rw [e] at c
  refine c.trans ?_
  have iden : w.sizeSq = pairing g slope N p (word g slope N p w.y) (word g slope N p w.y) :=
    (congrArg Complex.re (joined_moment hz w.fit w.fit)).trans (Complex.ofReal_re _)
  rw [iden]
  apply mul_le_mul_of_nonneg_right _ (pairing_nonneg hs N p (word_cont _ _ _ _ _))
  let x : Icc a b := ⟨_,sx⟩
  let y : Icc a b := ⟨_,tx⟩
  have band := entry_band (g := g) (a := a) hs fit
  have e' : reflectedSum (read g slope N p) u v =
      entry g slope N p x x - entry g slope N p x y -
      entry g slope N p y x + entry g slope N p y y := by
    simp [reflectedSum,Fin.sum_univ_two,v,u,entry,x,y]
    <;> ring
  rw [e']
  linarith only [(band x x).2,(band x y).1,(band y x).1,(band y y).2]

theorem local_motion (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (R : CloverSplit.Represents G ρ)
    (r : Times) {ε : ℝ} (he : 0 < ε) :
    ∃ U : Set Times, IsOpen U ∧ r ∈ U ∧ ∀ᶠ j in nested,
      ∀ w : Spectator g slope (m j.2) (o j.1), ∀ t ∈ U,
      |w.response t - w.response r| ≤ ε * Real.sqrt w.sizeSq := by
  obtain ⟨cut,hn,_,_,eq,_⟩ := R
  have rp : 0 < r.val := r.property
  have c : ContinuousAt G (r.val+r.val) := (energyRead_continuous hn cut (add_pos rp rp)).congr
    ((lt_mem_nhds (add_pos rp rp) : ∀ᶠ x in 𝓝 (r.val+r.val), 0 < x).mono
      fun x hx => (eq x hx).symm)
  have left : Tendsto (fun d : ℝ => r.val-d) (𝓝 0) (𝓝 r.val) := by
    simpa using (show ContinuousAt (fun d : ℝ => r.val-d) 0 by fun_prop).tendsto
  have right : Tendsto (fun d : ℝ => r.val+d) (𝓝 0) (𝓝 r.val) := by
    simpa using (show ContinuousAt (fun d : ℝ => r.val+d) 0 by fun_prop).tendsto
  have z := ((c.tendsto.comp (left.add left)).sub (c.tendsto.comp (right.add right))).const_mul 2
  rw [sub_self,mul_zero] at z
  obtain ⟨d,dp,ap,small⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (((left.eventually (lt_mem_nhds rp)).and
      (z.eventually (gt_mem_nhds (sq_pos_of_pos he)))).filter_mono nhdsWithin_le_nhds)).exists
  let a := r.val-d
  let b := r.val+d
  have bp : 0 < b := add_pos rp dp
  have h := ((entry_limit L ap ap).sub (entry_limit L bp bp)).const_mul 2
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (L.volumeMono.tendsto_atTop.comp nested_volume)
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  refine ⟨{x | (x:Times).val ∈ Ioo a b}, isOpen_Ioo.preimage continuous_subtype_val,
    ⟨sub_lt_self _ dp,lt_add_of_pos_right _ dp⟩,?_⟩
  filter_upwards [h.eventually (gt_mem_nhds small), big.eventually_ge_atTop (2*b+3),
    (L.meshMono.tendsto_atTop.comp nested_mesh).eventually env] with j price large e w t ht
  have fit : 2*oddAddress (m j.2) b+1 ≤ (o j.1+1)*(m j.2+2) := by
    have q := (oddScale_bounds bp.le (m j.2)).2
    change 2*b+3 ≤ (o j.1:ℝ) at large
    have u := mul_le_mul_of_nonneg_right large (show 0 ≤ (m j.2:ℝ)+2 by positivity)
    unfold oddAddress
    push_cast at q
    exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) (m j.2)] :
      2*(2*(oddScale b (m j.2):ℝ)+1)+1 ≤ ((o j.1:ℝ)+1)*((m j.2:ℝ)+2))
  have hz : 0 < traceNormalization g slope (m j.2) := e.2.2.1
  have nn : 0 ≤ w.sizeSq := by
    unfold sizeSq
    rw [joined_moment hz w.fit w.fit,Complex.ofReal_re]
    exact pairing_nonneg hs.le _ _ (word_cont _ _ _ _ _)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt nn]
  exact (increment_bound hs.le hz w fit t r ⟨ht.1.le,ht.2.le⟩
    ⟨(sub_lt_self _ dp).le,(lt_add_of_pos_right _ dp).le⟩).trans
      (mul_le_mul_of_nonneg_right price.le nn)
end Spectator

end
end Foundations.Substitutions.WilsonTick.CloverNative
