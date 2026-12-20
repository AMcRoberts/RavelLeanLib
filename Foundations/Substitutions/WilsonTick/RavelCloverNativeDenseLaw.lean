import Foundations.Substitutions.WilsonTick.RavelCloverNativeSparseRemoval

/-! # Arbitrary finite spatial and spectator sums under a common pair of time cuts -/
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

def Mixture (g : GaugeGroup) (slope : ℝ) (N p n b R : ℕ) (s C : ℝ)
    (U : ℕ → ℕ → ℝ) :=
  ∃ d : ℕ, ∃ X : Fin d → Placement g slope N p n, ∃ Y : Fin d → Placement g slope N p b,
    ∃ w : Fin d → ℝ, (∑ a, |w a|) ≤ C ∧
      (∀ a, (X a).valid R s ∧ (Y a).valid R s) ∧
      ∀ i j, U i j = ∑ a, w a * productTable (X a) (Y a) i j

theorem weighted_grid {d : ℕ} (w : Fin d → ℝ) (V : Fin d → ℕ → ℕ → ℝ)
    {C B : ℝ} (bp : 0 ≤ B) (h : (∑ a, |w a|) ≤ C)
    (v : ∀ a, ControlledGrid N (V a) B) :
    ControlledGrid N (fun i j => ∑ a, w a * V a i j) (C*B) := by
  intro z
  have eq : grid N (fun i j => ∑ a, w a * V a i j) z =
      ∑ a, w a * grid N (V a) z := by
    unfold grid rectangle
    simp_rw [← mul_div_assoc,Finset.mul_sum]
    rw [← Finset.sum_div,Finset.sum_comm (s := Finset.univ)]
    apply congrArg (· / (((N:ℝ)+2)^2))
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h bp))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (v a z) (abs_nonneg _)

theorem weighted_test (N : ℕ) {d : ℕ} (w : Fin d → ℝ) (V : Fin d → ℕ → ℕ → ℝ)
    (f : Test) :
    tested N (fun i j => ∑ a, w a * V a i j) f = ∑ a, w a * tested N (V a) f := by
  unfold tested
  simp_rw [← mul_div_assoc,Finset.mul_sum]
  rw [← Finset.sum_div,Finset.sum_comm (s := Finset.univ)]
  apply congrArg (· / (((N:ℝ)+2)^2))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  ring

def MixedTables (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (n b R : ℕ) (s : ℝ) (W : Tables) (i : ℕ) :=
  ∃ C : ℕ, ∀ᶠ a in nested, Mixture g slope (m a.2) (o a.1) n b R s C (W (m a.2) (o a.1) i)


theorem mixed_alternative (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) {W : Tables} {row : ℕ → Catalogue} {v : Catalogue}
    (mesh : ∀ p B i, Tendsto (fun k => record W (m k) p B i) atTop (𝓝 (row p B i)))
    (vol : ∀ B i, Tendsto (fun a => row (o a) B i) atTop (𝓝 (v B i)))
    (sp : 0 < s) (sm : s < 1) (h : MixedTables g slope m o n b R s W i) :
    TestLimit m o W i ∨ WidthLoss g slope m o n R s ∨ WidthLoss g slope m o b R s := by
  rcases dense_or_primitive hg hs L sp sm n R with x|⟨A,hx⟩
  · exact .inr (.inl x)
  rcases dense_or_primitive hg hs L sp sm b R with y|⟨B,hy⟩
  · exact .inr (.inr y)
  obtain ⟨D,good⟩ := h
  let C : ℕ := D*(4*A*B)
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have top := L.meshMono.tendsto_atTop.comp nested_mesh
  have huge := L.volumeMono.tendsto_atTop.comp nested_volume
  have bd : ∀ᶠ a in nested, ControlledGrid (m a.2) (W (m a.2) (o a.1) i) C := by
    filter_upwards [hx,hy,good,top.eventually env,top.eventually_ge_atTop 14,
      huge.eventually_ge_atTop (2*R+2),top.eventually (oddScale_eventually sp (p := 0)
        (by simpa using sm))] with a f g' table e l p d
    obtain ⟨count,X,Y,w,total,pos,eq⟩ := table
    rw [show W (m a.2) (o a.1) i = _ from funext fun j => funext (eq j)]
    unfold C
    push_cast
    apply weighted_grid w (fun k => productTable (X k) (Y k)) (by positivity) total
    intro k
    obtain ⟨q,r⟩ := pos k
    exact product_grid hs.le e.2.2.1 l p d.1 q r (Nat.cast_nonneg A) (Nat.cast_nonneg B)
      (f _ (Placement.admits q)) (g' _ (Placement.admits r))
  rw [eventually_curry_iff] at bd
  refine .inl ⟨fun p => WeakDual.toStrongDual (row p C i).val,
    WeakDual.toStrongDual (v C i).val,fun f => ⟨?_,evaluate (vol C i) f⟩⟩
  filter_upwards [bd] with a good
  refine (evaluate (mesh (o a) C i) f).congr' ?_
  filter_upwards [good] with k ok
  exact coord_eq (Nat.cast_nonneg C) ok f


end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
