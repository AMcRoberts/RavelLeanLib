import Foundations.Substitutions.WilsonTick.RavelCloverNativeMacroSpectrum

/-! # The physical interval alternative for the original history measure -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}

open scoped Classical

def Concentrated (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (n R : ℕ) (s A : ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∀ J : ℝ, 0 < J → ∀ M : ℕ, 2 ≤ M →
    ∃ᶠ a in nested, let N := m a.2; let p := o a.1;
      ∃ c, ∃ x : Site (ravelLattice g slope N p), ∃ y : Sites g slope N p n,
        Source g slope N p n R c s A x y ∧
        J < firstMass g slope N p c x y ∧
        K*(K+1)*firstMass g slope N p c x y ^ 2 < secondMass g slope N p c x y ∧
        ∃ D : ℕ, ∃ r w : Fin D → ℝ, (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ w i) ∧
          (∑ i, w i) = diag g slope N p y ∧
          (∀ j ≤ M, profile g slope N p c x ⟨n,y⟩ j = ∑ i, w i * r i^j) ∧
          let S := Finset.univ.filter (fun i => K*firstMass g slope N p c x y < r i)
          K*(∑ i ∈ S, w i) ≤ 1 ∧ ∀ j, j+2 ≤ M →
            K*(∑ i ∈ Sᶜ, w i*r i^(j+2)) < ∑ i ∈ S, w i*r i^(j+2)

theorem concentrate_spikes (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) {s A : ℝ} {R : ℕ} (sp : 0 < s) (sm : s < 1)
    (spike : Spikes g slope m o n R s A) :
    Concentrated g slope m o n R s A := by
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  have vol := L.volumeMono.tendsto_atTop.comp nested_volume
  intro K kp J jp M hm
  apply (spike (K*(K+1)) (by positivity) J jp).mp
  filter_upwards [far.eventually env,vol.eventually_ge_atTop ((2*M+1)*R),
    far.eventually (oddScale_eventually sp (p := 0) (by simpa using sm))] with a e big wide ev
  let N := m a.2
  let p := o a.1
  let H := R*(N+2)
  change (2*M+1)*R ≤ p at big
  obtain ⟨c,x,y,src,large,ex⟩ := ev
  have hc := src.1
  have hx := src.2.1
  have strip := src.2.2.1.1
  have fit : 2*M*c+H ≤ half N p := by
    refine (Nat.add_le_add_right (Nat.mul_le_mul_left (2*M) hc) H).trans ?_
    change 2*M*H+H ≤ _
    rw [← Nat.succ_mul]
    unfold H half
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (big.trans (Nat.le_succ _))
  let Y : Chain (ravelLattice g slope N p) := ⟨n,y⟩
  have hz : 0 < traceNormalization g slope N := e.2.2.1
  obtain ⟨D,r,w,hr,hw,mass,h⟩ := column_spectrum hs.le hz wide.1 hx
    (y := Y) strip (by omega : 1 ≤ M) fit
  have first : (∑ i, w i * r i) = firstMass g slope N p c x y := by
    have q := h 1 (by omega)
    simp only [pow_one] at q
    exact q.symm
  have second : secondMass g slope N p c x y = ∑ i, w i*r i^2 := h 2 (by omega)
  have t := concentration r w hr hw (jp.trans large) kp first (ex.trans_eq second)
  refine ⟨c,x,y,src,large,ex,D,r,w,hr,hw,mass,fun j hj => h j (by omega),?_⟩
  exact ⟨t.1,fun j _ => t.2 j⟩

theorem loss_alternative (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) {row base : ℕ → Law} {ν P : Law}
    (v : Built T m o row base ν P) (sep : Function.Injective (T i).time)
    (lost : slack ν (i+1) = 0) :
    ∃ r, 1 ≤ r ∧ 1+r ≤ (T i).arity ∧ Forced g slope m o r ∧
      ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ R : ℕ, ∃ A : ℝ, 1 ≤ A ∧
        (Persistent g slope m o r R s A ∨ Concentrated g slope m o r R s A) := by
  obtain ⟨r,rp,sz,lower,col⟩ := history_column hg hs L v sep lost
  have high := amplify_column hg hs L lower col
  have sh := force_shared hg hs L (lower r le_rfl) col
  obtain ⟨s,sp,sm,R,A,ap,branch⟩ := macro_alternative hg hs L (lower r le_rfl) col
  refine ⟨r,rp,sz,⟨rp,lower,high,obstructed hg hs L lower high,sh,
    force_signed hg hs L (lower r le_rfl) sh⟩,s,sp,sm,R,A,ap,?_⟩
  exact branch.imp_right (concentrate_spikes hg hs L sp sm)

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.loss_alternative
