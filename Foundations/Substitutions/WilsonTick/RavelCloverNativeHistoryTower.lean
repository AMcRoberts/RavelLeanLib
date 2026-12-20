import Foundations.Substitutions.WilsonTick.RavelCloverNativeHistoryWords

/-! # The one-insertion diagonal is exactly the axial spectral limit -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {row : ℕ → Law} {ν : Law}


theorem even_identity (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N in atTop, ∀ p, 3 ≤ (p+1)*(N+2) → ∀ x : Sites g slope N p 1,
      Fits g slope N p x →
      plane g slope N p (field g slope N p (advance x 1)) (field g slope N p (advance x 1)) =
        read g slope N p (2*siteTime (x 0)+2) := by
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  filter_upwards [env,moment_one hg hs] with N e active p big x hx
  let l := ravelLattice g slope N p
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have a := field_plane e.2.2.1 big hx.next_inside hx
  have b := active p (join (advance x 1) x)
  have eq : plane g slope N p (field g slope N p (advance x 1))
      (field g slope N p (advance x 1)) =
      pair g slope N p (reflSite (x 0)) (x 0 + tsite l 1) := by
    apply Complex.ofReal_injective
    refine a.symm.trans ?_
    exact b
  have shift : tsite l (2*siteTime (x 0)+2) + reflSite (x 0) = x 0 + tsite l 1 := by
    funext i
    by_cases hi : i = timeAxis
    · subst i
      simp only [Pi.add_apply,tsite,Pi.single_eq_same,reflSite_time,siteTime]
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,ZMod.natCast_zmod_val]
      ring
    · simp only [Pi.add_apply,tsite,Pi.single_eq_of_ne hi,reflSite_space _ hi,add_zero,zero_add]
  rw [eq]
  apply congrArg (scale g slope N p ^ 2 * ·)
  have q := clover_pair_shift (β := W.beta N p) W.haar 0
    (tsite l (2*siteTime (x 0)+2)) (reflSite (x 0))
  rw [zero_add,shift] at q
  exact q

theorem odd_plus (L : Joint g slope m o F G) {s : ℝ} (sp : 0 < s) :
    Tendsto (fun a : ℕ × ℕ => read g slope (m a.2) (o a.1)
      (2*oddAddress (m a.2) s+3)) nested (𝓝 (G (s+s))) := by
  apply CloverSplit.nested_limit (X := fun i j => read g slope (m j) (o i)
    (2*oddAddress (m j) s+3)) _ (L.volume _ (add_pos sp sp))
  filter_upwards [(tendsto_natCast_atTop_atTop.comp L.volumeMono.tendsto_atTop).eventually_gt_atTop
    (s+s)] with i hi
  change s+s < (o i:ℝ) at hi
  have u : Tendsto (fun j => (oddAddress (m j) s:ℝ) / ((m j:ℝ)+2)) atTop (𝓝 s) :=
    (oddScale_tendsto sp.le).comp L.meshMono.tendsto_atTop
  have inv : Tendsto (fun j => ((m j:ℝ)+2)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop.comp
      L.meshMono.tendsto_atTop
  have v := (u.add u).add (inv.const_mul 3)
  rw [mul_zero,add_zero] at v
  have q : Tendsto (fun j => oddTraceTime (m j) (oddAddress (m j) s+1)) atTop (𝓝 (s+s)) := by
    refine v.congr fun j => ?_
    unfold oddTraceTime
    push_cast
    ring
  exact (L.mesh (o i) _ ⟨add_pos sp sp,by linarith⟩ _ q).congr fun j =>
    congrArg (read g slope (m j) (o i)) (by omega)

theorem singleton_limit (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (T : Track g slope) (one : T.arity = 1) :
    ∃ s : ℝ, 0 < s ∧ Tendsto (fun a : ℕ × ℕ =>
      let x := advance (T.sites (m a.2) (o a.1)) 1
      plane g slope (m a.2) (o a.1) (field g slope (m a.2) (o a.1) x)
        (field g slope (m a.2) (o a.1) x)) nested (𝓝 (G (s+s))) := by
  cases T with
  | mk n time space =>
    change n = 1 at one
    subst n
    let T : Track g slope := ⟨1,time,space⟩
    let s := (time 0).val
    have sp : 0 < s := (time 0).property
    have h := CloverNative.entry_limit L sp sp
    simp_rw [← two_mul (oddAddress _ _)] at h
    refine ⟨s,sp,?_⟩
    have far := L.meshMono.tendsto_atTop.comp nested_mesh
    have fit := (T.placed L).and ((T.fits L).and (far.eventually (even_identity hg hs)))
    let W := ravelWilsonFamily g slope
    have : IsProbabilityMeasure W.haar := W.probability
    have : W.haar.IsHaarMeasure := W.invariantHaar
    have both : ∀ᶠ a in nested,
        let N := m a.2
        let p := o a.1
        let u := oddAddress N s
        let x := field g slope N p (advance (T.sites N p) 1)
        read g slope N p (2*u+3) ≤ plane g slope N p x x ∧
          plane g slope N p x x ≤ read g slope N p (2*u+1) := by
      filter_upwards [fit] with a data
      let N := m a.2
      let p := o a.1
      let u := oddAddress N s
      have q := data.1 (0 : Fin 1)
      change siteTime (T.sites N p 0) = u ∧ 2*u+5 ≤ (p+1)*(N+2) at q
      have big : 3 ≤ (p+1)*(N+2) := by omega
      dsimp only
      have z := data.2.2 (o a.1) big _ data.2.1
      simp only [Function.comp_apply] at z
      unfold N p at q
      rw [z,q.1]
      have b := parity W.haar (ravel_lattice_even (g := g) slope N p) big
        (ravel_beta_nonneg (g := g) hs.le N p) (k := u) (Nat.succ_pos _) q.2
      exact ⟨mul_le_mul_of_nonneg_left b.1 (sq_nonneg _),mul_le_mul_of_nonneg_left b.2 (sq_nonneg _)⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (odd_plus L sp) h
      (both.mono fun _ b => b.1) (both.mono fun _ b => b.2)

end History

end
end Foundations.Substitutions.WilsonTick.CloverNative
