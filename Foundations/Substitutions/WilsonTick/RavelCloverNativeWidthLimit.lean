import Foundations.Substitutions.WilsonTick.RavelCloverNativeWidthWilson

/-! # The signed response law at all word lengths in a countable family -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}

variable {b R : ℕ} {s : ℝ}

def RealizedTable (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (n b R : ℕ) (s : ℝ) (W : Tables) (i : ℕ) :=
  ∀ᶠ a in nested, let N := m a.2; let p := o a.1;
    ∃ X : Placement g slope N p n, ∃ Y : Placement g slope N p b,
      X.valid R s ∧ Y.valid R s ∧ W N p i = productTable X Y

def TestLimit (m o : ℕ → ℕ) (W : Tables) (i : ℕ) :=
  ∃ row : ℕ → StrongDual ℝ Test, ∃ result : StrongDual ℝ Test,
    ∀ f : Test, (∀ᶠ a in atTop, Tendsto
      (fun k => tested (m k) (W (m k) (o a) i) f) atTop (𝓝 (row (o a) f))) ∧
      Tendsto (fun a => row (o a) f) atTop (𝓝 (result f))

theorem test_alternative (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) {W : Tables} {row : ℕ → Catalogue} {v : Catalogue}
    (mesh : ∀ p B i, Tendsto (fun k => record W (m k) p B i) atTop (𝓝 (row p B i)))
    (vol : ∀ B i, Tendsto (fun a => row (o a) B i) atTop (𝓝 (v B i)))
    (sp : 0 < s) (sm : s < 1) (h : RealizedTable g slope m o n b R s W i) :
    TestLimit m o W i ∨ FixedBlocks g slope m o n R s ∨ FixedBlocks g slope m o b R s := by
  rcases fixed_or_primitive hg hs L sp sm n R with x|⟨A,hx⟩
  · exact .inr (.inl x)
  rcases fixed_or_primitive hg hs L sp sm b R with y|⟨B,hy⟩
  · exact .inr (.inr y)
  let C : ℕ := 4*A*B
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have top := L.meshMono.tendsto_atTop.comp nested_mesh
  have huge := L.volumeMono.tendsto_atTop.comp nested_volume
  have bd : ∀ᶠ a in nested, ControlledGrid (m a.2) (W (m a.2) (o a.1) i) C := by
    filter_upwards [hx,hy,h,top.eventually env,top.eventually_ge_atTop 14,
      huge.eventually_ge_atTop (2*R+2),top.eventually (oddScale_eventually sp (p := 0)
        (by simpa using sm))] with a f g' table e l p d
    obtain ⟨X,Y,q,r,eq⟩ := table
    rw [eq]
    unfold C
    push_cast
    exact product_grid hs.le e.2.2.1 l p d.1 q r (Nat.cast_nonneg A) (Nat.cast_nonneg B)
      (f _ (Placement.admits q)) (g' _ (Placement.admits r))
  rw [eventually_curry_iff] at bd
  refine .inl ⟨fun p => WeakDual.toStrongDual (row p C i).val,
    WeakDual.toStrongDual (v C i).val,fun f => ⟨?_,evaluate (vol C i) f⟩⟩
  filter_upwards [bd] with a good
  refine (evaluate (mesh (o a) C i) f).congr' ?_
  filter_upwards [good] with k ok
  exact coord_eq (Nat.cast_nonneg C) ok f


theorem refine_order {A : ℕ → ℕ → Law} {row : ℕ → Law} {ν : Law}
    (h : Ordered A m o row ν) {u v : ℕ → ℕ} (hu : StrictMono u) (hv : StrictMono v) :
    Ordered A (m ∘ u) (o ∘ v) row ν :=
  ⟨fun p => (h.mesh p).comp hu.tendsto_atTop,h.vol.comp hv.tendsto_atTop⟩

theorem refine_built (hg : g.IsSimple) (hs : 0 < slope)
    {T : Family g slope} {row base : ℕ → Law} {ν P : Law}
    (h : Built T m o row base ν P) {u v : ℕ → ℕ} (hu : StrictMono u) (hv : StrictMono v)
    (L : Joint g slope (m ∘ u) (o ∘ v) F G) :
    Built T (m ∘ u) (o ∘ v) row base ν P := by
  have r := refine_order h.recorded hu hv
  have p := refine_order h.original hu hv
  refine ⟨r,p,h.weight,p.marginals,h.compatible,?_,h.singles,?_,?_,h.split⟩
  · exact fun i j => all_normal hg hs L (T := withVacuum T) r (i+1) (j+1)
  · exact fun i j hi hj => finite_correlations hg hs L (T := withVacuum T) r
      (i := i+1) (j := j+1) hi hj
  · intro i
    rcases History.diagonal hg hs L (T := withVacuum T) r (i+1) with ⟨a,_⟩|b
    · exact .inl a
    exact .inr b
end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
