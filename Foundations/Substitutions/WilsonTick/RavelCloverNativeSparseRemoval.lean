import Foundations.Substitutions.WilsonTick.RavelCloverNativeSparseLimit

/-! # Eliminating packed cuts from the original separated-test Wilson smear -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


variable {N p b R d : ℕ} {s : ℝ}

theorem packed_difference {l : ℕ+} {S : Finset (Fin d → Site l)}
    {i j : Fin d} (hij : i ≠ j) (a : Axis) (c : ZMod l.val)
    (same : ∀ x ∈ S, x i a - x j a = c) : Packed S := by
  let φ : (Fin d → Site l) →+ ZMod l.val :=
    { toFun := fun x => x i a - x j a
      map_zero' := by simp
      map_add' := by intro x y; simp only [Pi.add_apply]; abel }
  refine pack_fibre φ ?_ c same
  intro v
  refine ⟨fun k _ => if k = i then v else 0,?_⟩
  simp [φ,hij.symm]

theorem packing_sparse (hm : StrictMono m) (t : WilsonFamily.SeparatedTest d)
    (S : ∀ N p, Finset (Sites g slope N p d))
    (h : ∀ᶠ a in nested, (Packed (S (m a.2) (o a.1)) ∧
      ∀ x : Sites g slope (m a.2) (o a.1) d, x ∈ S (m a.2) (o a.1) → CutAt g slope (m a.2) (o a.1) n b R s x)) :
    Sparse g slope m o n b R s (testWeights g slope t - trimWeights g slope t S) := by
  classical
  constructor
  · filter_upwards [h] with a ha x hx
    apply ha.2 x
    by_contra hn
    simp [trimWeights,hn] at hx
  obtain ⟨B,bp,bound⟩ := test_bounded t
  rw [eventually_curry_iff] at h
  refine ⟨2,by decide,?_⟩
  filter_upwards [h] with a row
  let C := (2*((o a:ℝ)+1))^(4*d)*B
  have top : Tendsto (fun k => (m k:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop)
  have lim : Tendsto (fun k => C^2/((m k:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop top
  refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ lim
  filter_upwards [row] with k hk
  have b := packing_cost t S bound bp hk.1
  apply (le_div_iff₀ (by positivity : 0 < (m k:ℝ)+2)).mpr
  rw [mul_assoc,← sq,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) b 2

theorem packed_removal (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (sp : 0 < s) (sm : s < 1) (n b R : ℕ) :
    WidthLoss g slope m o n R s ∨ WidthLoss g slope m o b R s ∨
    ∀ d, ∀ t : WilsonFamily.SeparatedTest d, ∀ S : ∀ N p, Finset (Sites g slope N p d),
      (∀ᶠ a in nested, (Packed (S (m a.2) (o a.1)) ∧
        ∀ x : Sites g slope (m a.2) (o a.1) d, x ∈ S (m a.2) (o a.1) → CutAt g slope (m a.2) (o a.1) n b R s x)) →
      ∀ᶠ a in atTop, ∀ z : ℂ,
        Tendsto (fun k => (family g slope).smear (m k) (o a) (fun _ => Sum.inr 1) t)
          atTop (𝓝 z) ↔ Tendsto
            (fun k => response g slope (trimWeights g slope t S) (m k) (o a)) atTop (𝓝 z) := by
  rcases smear_remainder hg hs L sp sm n b R with bad|bad|ok
  · exact .inl bad
  · exact .inr (.inl bad)
  exact .inr (.inr fun d t S h => ok d t _ (packing_sparse L.meshMono t S h))

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.packed_removal
