import Foundations.Substitutions.WilsonTick.Kernel
import Foundations.Substitutions.WilsonTick.Vacuum

/-! Vacuum of the vendored one-slab Wilson transfer kernel `heat`, on a fixed finite lattice.

For `β ≥ 0`, with `δ = exp (-β * slabRange) = exp (-12 β n³)`:
* `heat_perron`: top eigenfunction `h` of `heat` on the slice, `δ ≤ h ≤ 1/δ`, `∫ h = 1`;
* `heat_simple`: the top eigenvalue is simple;
* `heat_gap`: every other bounded real eigenvalue has size `≤ (1 - δ) λ`;
* `heat_minor`: the ground-state transform is bounded below by `δ h μ`;
* `heat_vacuum_cov`: centered vacuum correlations decay like `(1 - δ)ʲ`;
* `heat_gauge`, `top_gauge`: the kernel, and therefore the vacuum, are invariant under every
  time-independent gauge transformation of the slice. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice Doeblin

noncomputable section

set_option autoImplicit false

variable {G : Gauge} {n : Side} {a : Axis}

/-! ### Gauge action on a time slice -/

variable (a) in
/-- Time-independent gauge transformation acting on the spatial links of a slice. -/
def leafGauge (s : Row a n → G.El) (X : Leaf G a n) : Leaf G a n :=
  fun p => s p.1 * X p * (s (forward a p.1 p.2))⁻¹

variable (a) in
/-- The same gauge transformation acting on the temporal links (equal at both ends). -/
def threadGauge (s : Row a n → G.El) (u : Thread G a n) : Thread G a n :=
  fun v => s v * u v * (s v)⁻¹

lemma smallLoop_gauge (s : Row a n → G.El) (X : Leaf G a n) (f : SmallFace a n) :
    smallLoop a (leafGauge a s X) f = s f.1 * smallLoop a X f * (s f.1)⁻¹ := by
  have hc : forward a (forward a f.1 f.2.val.1) f.2.val.2 =
      forward a (forward a f.1 f.2.val.2) f.2.val.1 := by
    simp only [forward]; abel
  simp only [smallLoop, leafGauge, hc]
  group

lemma connect_gauge (s : Row a n → G.El) (X Y : Leaf G a n) (u : Thread G a n) (p : Tile a n) :
    connect a (leafGauge a s X) (leafGauge a s Y) (threadGauge a s u) p =
      s p.1 * connect a X Y u p * (s p.1)⁻¹ := by
  simp only [connect, leafGauge, threadGauge]
  group

lemma weight_gauge (β : ℝ) (s : Row a n → G.El) (X Y : Leaf G a n) (u : Thread G a n) :
    Slice.weight a β (leafGauge a s X) (leafGauge a s Y) (threadGauge a s u) =
      Slice.weight a β X Y u := by
  simp only [Slice.weight, evenPart, potential, transition, smallLoop_gauge, connect_gauge,
    Gauge.price_conj]

lemma threadGauge_preserving (s : Row a n → G.El) :
    MeasurePreserving (threadGauge a s) (threads n G a) (threads n G a) :=
  measurePreserving_pi _ _ fun v => G.preserve_two_sided (s v) (s v)⁻¹

lemma leafGauge_preserving (s : Row a n → G.El) :
    MeasurePreserving (leafGauge a s) (trans n G a) (trans n G a) := by
  unfold Slice.trans
  exact measurePreserving_pi (fun _ : Tile a n => G.probHaar) (fun _ : Tile a n => G.probHaar)
    (f := fun p (x : G.El) => s p.1 * x * (s (forward a p.1 p.2))⁻¹)
    fun p => G.preserve_two_sided (s p.1) (s (forward a p.1 p.2))⁻¹

/-- `threadGauge` as a homeomorphism. -/
def threadHomeo (s : Row a n → G.El) : Thread G a n ≃ₜ Thread G a n :=
  Homeomorph.piCongrRight fun v => (Homeomorph.mulLeft (s v)).trans (Homeomorph.mulRight (s v)⁻¹)

lemma threadHomeo_apply (s : Row a n → G.El) (u : Thread G a n) :
    threadHomeo s u = threadGauge a s u := rfl

/-- `leafGauge` as a homeomorphism. -/
def leafHomeo (s : Row a n → G.El) : Leaf G a n ≃ₜ Leaf G a n :=
  Homeomorph.piCongrRight fun p =>
    (Homeomorph.mulLeft (s p.1)).trans (Homeomorph.mulRight (s (forward a p.1 p.2))⁻¹)

lemma leafHomeo_apply (s : Row a n → G.El) (X : Leaf G a n) :
    leafHomeo s X = leafGauge a s X := rfl

/-- The one-slab Wilson kernel is gauge invariant. -/
theorem heat_gauge (β : ℝ) (s : Row a n → G.El) (X Y : Leaf G a n) :
    heatR a β (leafGauge a s X) (leafGauge a s Y) = heatR a β X Y := by
  unfold heatR
  rw [← (threadGauge_preserving s).integral_comp (threadHomeo s).measurableEmbedding]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => weight_gauge β s X Y u)

/-! ### The vacuum of the slab kernel -/

variable {β : ℝ}

/-- Top eigenfunction of the one-slab Wilson kernel. -/
theorem heat_perron (hβ : 0 ≤ β) :
    Measurable (top (trans n G a) (heatR a β)) ∧
      (∀ x, Real.exp (-β * slabRange a n) ≤ top (trans n G a) (heatR a β) x ∧
        top (trans n G a) (heatR a β) x ≤ 1 / Real.exp (-β * slabRange a n)) ∧
      (Real.exp (-β * slabRange a n) ≤ lam (trans n G a) (heatR (G := G) a β) ∧
        lam (trans n G a) (heatR (G := G) a β) ≤ 1) ∧
      ∫ x, top (trans n G a) (heatR a β) x ∂(trans n G a) = 1 ∧
      ∀ x, op (trans n G a) (heatR a β) (top (trans n G a) (heatR a β)) x =
        lam (trans n G a) (heatR a β) * top (trans n G a) (heatR a β) x :=
  (slab_bounds (a := a) (G := G) (n := n) hβ).perron

theorem heat_ground (hβ : 0 ≤ β) :
    Ground (trans n G a) (heatR a β) (lam (trans n G a) (heatR a β)) (top (trans n G a) (heatR a β)) :=
  (slab_bounds (a := a) (G := G) (n := n) hβ).top_ground

/-- Simplicity: every positive bounded eigenfunction is a positive multiple of the vacuum. -/
theorem heat_simple (hβ : 0 ≤ β) {l : ℝ} {h : Leaf G a n → ℝ} (hG : Ground (trans n G a) (heatR a β) l h) :
    l = lam (trans n G a) (heatR a β) ∧ ∃ c, 0 < c ∧ ∀ x, h x = c * top (trans n G a) (heatR a β) x :=
  (slab_bounds (a := a) (G := G) (n := n) hβ).ground_unique (heat_ground hβ) hG

/-- Gap among bounded eigenfunctions of the one-slab Wilson kernel. -/
theorem heat_gap (hβ : 0 ≤ β) {f : Leaf G a n → ℝ} (hf : BM f) {m : ℝ}
    (he : ∀ x, op (trans n G a) (heatR a β) f x = m * f x) :
    |m| ≤ (1 - Real.exp (-β * slabRange a n)) * lam (trans n G a) (heatR a β) ∨
      ∃ c, ∀ x, f x = c * top (trans n G a) (heatR a β) x :=
  (slab_bounds (a := a) (G := G) (n := n) hβ).eigen_gap (heat_ground hβ) hf he

/-- Minorization of the vacuum-normalized (ground-state) transform. -/
theorem heat_minor (hβ : 0 ≤ β) (x y : Leaf G a n) :
    Real.exp (-β * slabRange a n) * (top (trans n G a) (heatR a β) y /
        ∫ z, top (trans n G a) (heatR a β) z ∂(trans n G a)) ≤
      heatR a β x y * top (trans n G a) (heatR a β) y /
        (lam (trans n G a) (heatR a β) * top (trans n G a) (heatR a β) x) :=
  (slab_bounds (a := a) (G := G) (n := n) hβ).ground_minor (heat_ground hβ) x y

/-- Centered vacuum correlations of the one-slab Wilson transfer decay like `(1 - δ)ʲ`. -/
theorem heat_vacuum_cov (hβ : 0 ≤ β) {A φ : Leaf G a n → ℝ} (hA : BM A) (hφ : BM φ) {c D : ℝ}
    (hlo : ∀ y, c ≤ φ y) (hhi : ∀ y, φ y ≤ c + D) (j : ℕ) :
    |vac (trans n G a) (top (trans n G a) (heatR a β))
        (fun x => A x * (ratio (trans n G a) (heatR a β) (top (trans n G a) (heatR a β)))^[j] φ x) -
      vac (trans n G a) (top (trans n G a) (heatR a β)) A *
        vac (trans n G a) (top (trans n G a) (heatR a β)) φ| ≤
      vac (trans n G a) (top (trans n G a) (heatR a β)) (fun x => |A x|) *
        ((1 - Real.exp (-β * slabRange a n)) ^ j * D) :=
  (slab_bounds (a := a) (G := G) (n := n) hβ).vacuum_cov (heat_ground hβ) (heatR_symm a β) hA hφ hlo hhi j

/-- The vacuum is gauge invariant. -/
theorem top_gauge (hβ : 0 ≤ β) (s : Row a n → G.El) (X : Leaf G a n) :
    top (trans n G a) (heatR a β) (leafGauge a s X) = top (trans n G a) (heatR a β) X :=
  (slab_bounds (a := a) (G := G) (n := n) hβ).top_invariant (leafHomeo s).toMeasurableEquiv (leafGauge_preserving s)
    (fun x y => heat_gauge β s x y) X

end

end Foundations.Substitutions.WilsonTick
