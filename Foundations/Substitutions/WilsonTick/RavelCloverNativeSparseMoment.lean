import Foundations.Substitutions.WilsonTick.RavelCloverNativeDenseWidth

/-! # Subpower control of the full joined Wilson moment -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


variable {N p b R : ℕ} {s : ℝ}

def Placement.baseSites (X : Placement g slope N p n) :=
  attach X.offset (fun _ : Fin 1 => X.site) X.tail

theorem Placement.baseFits {X : Placement g slope N p n} (h : X.valid R s)
    (dp : 1 ≤ oddScale s N) (hp : 2*R ≤ p) : Fits g slope N p X.baseSites := by
  have fit : 2*(R*(N+2)) ≤ half N p := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (hp.trans (Nat.le_succ _))
  have hc := h.1
  exact walk_fit (k := 1) (y := (⟨n,X.tail⟩ : Chain (ravelLattice g slope N p)))
    dp h.2.1 h.2.2.1 (by omega)

theorem joined_max (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} {y : Sites g slope N p b}
    (hx : Fits g slope N p x) (hy : Fits g slope N p y) :
    ‖moment g slope N p (join x y)‖ ≤ max (diag g slope N p x) (diag g slope N p y) := by
  have h := (optimal_cost hs N p (word_cont g slope N p x)).1.2 _ (word_cont g slope N p y)
  rw [joined_moment hz hx hy,Complex.norm_real,Real.norm_eq_abs]
  have nn := diag_nn hs hz hx
  have mm := diag_nn hs hz hy
  rw [diag_eq hz hx] at nn ⊢
  rw [diag_eq hz hy] at mm ⊢
  apply le_of_sq_le_sq _ (nn.trans (le_max_left _ _))
  rw [sq_abs,sq (max _ _)]
  exact h.trans (mul_le_mul (le_max_left _ _) (le_max_right _ _) mm (nn.trans (le_max_left _ _)))

def Placed (g : GaugeGroup) (slope : ℝ) (N p n b R : ℕ) (s : ℝ) (z : ℂ) :=
  ∃ X : Placement g slope N p n, ∃ Y : Placement g slope N p b,
    X.valid R s ∧ Y.valid R s ∧ z = moment g slope N p (join X.baseSites Y.baseSites)

theorem placed_moments (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (sp : 0 < s) (sm : s < 1) (n b R : ℕ) :
    WidthLoss g slope m o n R s ∨ WidthLoss g slope m o b R s ∨
      ∀ r : ℕ, ∀ᶠ a in nested, let N := m a.2; let p := o a.1;
        ∀ z, Placed g slope N p n b R s z → ‖z‖ ^ r ≤ (N:ℝ)+2 := by
  rcases dense_or_primitive hg hs L sp sm n R with bad|left
  · exact .inl bad
  rcases dense_or_primitive hg hs L sp sm b R with bad|right
  · exact .inr (.inl bad)
  have left := primitive_subpower hg hs L sp sm R left
  have right := primitive_subpower hg hs L sp sm R right
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  have vol := L.volumeMono.tendsto_atTop.comp nested_volume
  refine .inr (.inr fun r => ?_)
  filter_upwards [left r,right r,far.eventually env,vol.eventually_ge_atTop (2*R),
    far.eventually (oddScale_eventually sp (p := 0) (by simpa using sm))] with a l t e hp wide
  intro N p z hz
  obtain ⟨X,Y,hx,hy,rfl⟩ := hz
  have h := joined_max hs.le e.2.2.1 (Placement.baseFits hx wide.1 hp) (Placement.baseFits hy wide.1 hp)
  refine (pow_le_pow_left₀ (norm_nonneg _) h r).trans ?_
  change max (diag g slope N p X.baseSites) (diag g slope N p Y.baseSites) ^ r ≤ (N:ℝ)+2
  rcases max_choice (diag g slope N p X.baseSites) (diag g slope N p Y.baseSites) with q|q
  · rw [q]
    exact l _ hx.1 _ _ hx.2.1 hx.2.2
  · rw [q]
    exact t _ hy.1 _ _ hy.2.1 hy.2.2

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
