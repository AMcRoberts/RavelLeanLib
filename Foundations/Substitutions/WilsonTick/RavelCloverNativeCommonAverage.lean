import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonInterval

/-! # Divergence of two-sided averages of the original Wilson correlations -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}

def gridMass (g : GaugeGroup) (slope : ℝ) (N p c t : ℕ)
    (x : Site (ravelLattice g slope N p)) (y : Sites g slope N p n) :=
  let Z := fun i => (push c x (shifts y t i)).sites
  (∑ i, ∑ j, ‖moment g slope N p (join (Z i) (Z j))‖) / ((25*(t:ℝ)+1)^2)

theorem shared_mass {N p c t M : ℕ} {A γ : ℝ} (hm : 1 ≤ M) (tp : 0 < t)
    (ap : 0 < A) (gp : 0 < γ) (hz : 0 < traceNormalization g slope N)
    {x : Site (ravelLattice g slope N p)} {y : Sites g slope N p n}
    (shared : Shared g slope N p c M t A γ x y) :
    γ * A < 21632 * gridMass g slope N p c t x y := by
  let Y := shifts y t
  let K := columnKernel g slope N p c x Y
  let Z := fun i => (push c x (Y i)).sites
  let total := ∑ i, ∑ j, ‖moment g slope N p (join (Z i) (Z j))‖
  have nn : 0 ≤ total := by unfold total; positivity
  obtain ⟨D,r,u,res,_,big,S,sz,all⟩ := shared
  have eq (i j) : |K i j 1| ≤ ‖moment g slope N p (join (Z i) (Z j))‖ := by
    have e : K i j 1 = (moment g slope N p (join (Z i) (Z j))).re :=
      (mixed_walk (c := c) (x := x) (Y := Y) hz i j (a := 1) (b := 1) (k := 1) (by decide)).symm
    rw [e]
    exact Complex.abs_re_le_norm _
  have b : (t:ℝ)^2 * K 0 0 1 ≤ 4096 * total := by
    refine (grid_lower res hm (lt_trans (by positivity) big) sz ?_).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => eq i j) (by norm_num))
    intro j hj
    obtain ⟨_,h,q,_⟩ := all j hj
    exact ⟨h,q⟩
  change 128*γ*A < K 0 0 1 at big
  have q := (mul_lt_mul_of_pos_left big (by positivity : 0 < (t:ℝ)^2)).trans_le b
  have one : 1 ≤ (t:ℝ) := by exact_mod_cast tp
  have w := pow_le_pow_left₀ (by positivity : 0 ≤ 25*(t:ℝ)+1)
    (by linarith : 25*(t:ℝ)+1 ≤ 26*(t:ℝ)) 2
  change γ * A < 21632 * (total / ((25*(t:ℝ)+1)^2))
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
  linarith only [q,mul_le_mul_of_nonneg_left w (mul_pos gp ap).le]

def Crowded (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (n : ℕ) :=
  ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ R : ℕ, ∃ B : ℝ, 0 < B ∧
    ∀ J : ℝ, 0 < J → ∀ t₀ : ℕ, ∃ᶠ a in nested,
      let N := m a.2
      let p := o a.1
      let H := R*(N+2)
      let d := oddScale s N
      ∃ c ≤ H, ∃ x : Site (ravelLattice g slope N p), ∃ y : Sites g slope N p n,
        Strip d c (fun _ : Fin 1 => x) ∧ Window g slope N p n R s y ∧
        25*t₀ ≤ N+2 ∧ (5*(t₀:ℝ))^10*B ≤ (N:ℝ)+2 ∧
        ∀ t : ℕ, 0 < t → 25*t ≤ N+2 → (5*(t:ℝ))^10*B ≤ (N:ℝ)+2 →
          J < gridMass g slope N p c t x y

theorem grid_escape (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) {row base : ℕ → Law} {ν P : Law}
    (v : Built T m o row base ν P) (sep : Function.Injective (T i).time)
    (lost : slack ν (i+1) = 0) :
    ∃ r, 1 ≤ r ∧ 1+r ≤ (T i).arity ∧ Crowded g slope m o r := by
  obtain ⟨r,rp,sz,s,sp,sm,R,A,B,ap,bp,share⟩ := escape_spread hg hs L v sep lost
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  have wide := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp far
  refine ⟨r,rp,sz,s,sp,sm,R,B,bp,fun J jp t₀ => ?_⟩
  let γ := 21632*J/A
  apply (share 1 le_rfl γ (by unfold γ; positivity)).mp
  filter_upwards [far.eventually env,far.eventually_ge_atTop (25*t₀),
    wide.eventually_ge_atTop ((5*(t₀:ℝ))^10*B)] with a e size bound h
  obtain ⟨c,hc,x,y,hx,hy,grow⟩ := h
  refine ⟨c,hc,x,y,hx,hy,size.trans (Nat.le_add_right _ _),?_,fun t tp ht ht' => ?_⟩
  · exact bound.trans (le_add_of_nonneg_right (by norm_num))
  · have z := shared_mass le_rfl tp ap (by unfold γ; positivity : 0 < γ) e.2.2.1 (grow t ht ht')
    rw [show γ*A = 21632*J from div_mul_cancel₀ _ ap.ne'] at z
    exact lt_of_mul_lt_mul_left z (by norm_num)

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.grid_escape
