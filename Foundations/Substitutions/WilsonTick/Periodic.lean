import Foundations.Substitutions.WilsonTick.Pairing
import Foundations.Substitutions.WilsonTick.Cyclic
import Foundations.Substitutions.WilsonTick.Ground

/-! The periodic Wilson pairing in vacuum-normalized form.

Every time slice of the periodic circle carries a slice observable `c i` (an empty step is the
observable `1`). Then (`slice_pairing`)

`Z · ⟨∏ᵢ cᵢ(X_{t+i})⟩ = ∫ ∏ᵢ cᵢ(xᵢ) heat(xᵢ, xᵢ₊₁)`,

with the whole circle kept, including the complementary segment. Writing
`heat = λ h h · dens₀ / W` (`cycle_vacuum`):

`Z · ⟨∏ᵢ cᵢ(X_{t+i})⟩ = λⁿ ∫ ∏ᵢ cᵢ(xᵢ) (h(xᵢ)²/W) · ∏ᵢ dens₀(xᵢ, xᵢ₊₁)`,

which is the cyclic trace of the vacuum-normalized operator against `π^{⊗n}`; with all `cᵢ = 1` it
gives the partition function. `heat_dens_close` is the Doeblin control of the collapsed densities. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Slice.Time YM.TimeKernel Doeblin

noncomputable section

set_option autoImplicit false

variable {G : Gauge} {n : Side} {a : Axis}

/-- A brick that reads one time slice. -/
def single (c : Leaf G a n → ℂ) (hc : Continuous c) : Brick a G n :=
  ⟨0, fun S => c (S.1 0), hc.comp ((continuous_apply 0).comp continuous_fst)⟩

lemma single_value (c : Leaf G a n → ℂ) (hc : Continuous c) (t : Per n) (U : Config G n) :
    (single c hc).value t U = c (leaves a U t).1 := by
  simp [single, Brick.value, crop]

lemma single_pulse (c : Leaf G a n → ℂ) (hc : Continuous c) (β : ℝ) :
    (single c hc).pulse β = fun x y => c x * heat a β x y := by
  funext x y
  have h1 : ∀ v : LinksIn 0 G a n, evaluated β (single c hc).symbol (seed x y v) =
      c x * evaluated β (fun _ => (1 : ℂ)) (seed x y v) := by
    intro v; simp [evaluated, single, seed, packet]
  show ∫ v : LinksIn 0 G a n, evaluated β (single c hc).symbol (seed x y v) ∂middle n a G 0 =
    c x * heat a β x y
  simp_rw [h1]
  rw [integral_const_mul]
  congr 1
  exact visible β x y

lemma flatten_singletons {α : Type*} {m : ℕ} (f : Fin m → α) :
    (List.ofFn fun i => [f i]).flatten = List.ofFn f := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.ofFn_succ, ih (fun i => f i.succ)]

lemma closed_via {X : Type*} [MeasurableSpace X] (μ : Measure X) {k : List (K X)} {m : ℕ}
    (h : k.length = m) (v : Fin m → K X) (hv : ∀ i, k.get i = v (Fin.cast h i)) :
    closed μ k = ∫ p, cycle v p ∂(Measure.pi fun _ : Fin m => μ) := by
  subst m; unfold closed
  rw [show k.get = v from funext hv]

/-- Periodic Wilson pairing with one slice observable per time step, the whole circle kept. -/
theorem slice_pairing (β : ℝ) {m : ℕ} (hm : m + 1 = n.val) (c : Fin (m + 1) → Leaf G a n → ℂ)
    (hc : ∀ i, Continuous (c i)) (t : Per n) :
    (partition G n β : ℂ) * moment β (fun U => ∏ i, c i (leaves a U (t + ((i : ℕ) : Per n))).1) =
      ∫ p, cycle (fun i x y => c i x * heat a β x y) p ∂(Measure.pi fun _ => trans n G a) := by
  have h := slab_pairing (a := a) β (fun i => single (c i) (hc i)) (fun _ => 0)
    (fun i => t + ((i : ℕ) : Per n))
    (fun i => by simp [single, Brick.width]; ring)
    (by simp [single, Brick.width]; omega)
  simp only [single_value] at h
  rw [h]
  have e : along (heat a β) (fun i => (single (c i) (hc i)).pulse β) (fun _ => 0) =
      List.ofFn fun i => (single (c i) (hc i)).pulse β := by
    simp only [along, List.replicate_zero]
    exact flatten_singletons _
  rw [e, closed_via (trans n G a) (List.length_ofFn) _ (fun i => List.get_ofFn _ i)]
  simp only [single_pulse]

variable {β : ℝ}

/-- The cyclic product of slab kernels in vacuum-normalized form. -/
theorem cycle_vacuum (hβ : 0 ≤ β) {m : ℕ} (c : Fin (m + 1) → Leaf G a n → ℂ)
    (p : Fin (m + 1) → Leaf G a n) :
    let μ := trans n G a
    let h := top μ (heatR a β)
    let l := lam μ (heatR (G := G) a β)
    let W := ∫ z, h z ^ 2 ∂μ
    cycle (fun i x y => c i x * heat a β x y) p =
      ((l ^ (m + 1) : ℝ) : ℂ) * (∏ i, (c i (p i) * ((h (p i) ^ 2 / W : ℝ) : ℂ))) *
        ((∏ i, dens μ (heatR a β) l h 0 (p i) (p (finRotate _ i)) : ℝ) : ℂ) := by
  intro μ h l W
  have hG := heat_ground (a := a) (G := G) (n := n) hβ
  have real : ∏ i, heatR a β (p i) (p (finRotate _ i)) =
      l ^ (m + 1) * (∏ i, (h (p i) ^ 2 / W)) * ∏ i, dens μ (heatR a β) l h 0 (p i) (p (finRotate _ i)) := by
    have e : ∀ i, heatR a β (p i) (p (finRotate _ i)) =
        l * h (p i) * h (p (finRotate _ i)) * dens μ (heatR a β) l h 0 (p i) (p (finRotate _ i)) / W :=
      fun i => by simpa [kpow] using hG.kpow_eq 0 (p i) (p (finRotate _ i))
    simp only [e, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Equiv.prod_comp (finRotate _) (fun i => h (p i))]
    ring
  simp only [cycle, heat_eq]
  rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, real, Finset.prod_mul_distrib,
    ← Complex.ofReal_prod]
  push_cast
  ring

/-- Doeblin control of the collapsed densities of the Wilson slab transfer. -/
theorem heat_dens_close (hβ : 0 ≤ β) (m : ℕ) (x y : Leaf G a n) :
    let μ := trans n G a
    let h := top μ (heatR a β)
    let l := lam μ (heatR (G := G) a β)
    |dens μ (heatR a β) l h m x y - 1| ≤
      (1 - Real.exp (-β * slabRange a n)) ^ m *
        ((∫ z, h z ^ 2 ∂μ) / (l * Real.exp (-β * slabRange a n) * h y)) := by
  intro μ h l
  exact (slab_bounds (a := a) (G := G) (n := n) hβ).dens_close (heat_ground hβ) (heatR_symm a β)
    (Real.exp_pos _) (fun x => ((heat_perron (a := a) (G := G) (n := n) hβ).2.1 x).1) m x y

end

end Foundations.Substitutions.WilsonTick
