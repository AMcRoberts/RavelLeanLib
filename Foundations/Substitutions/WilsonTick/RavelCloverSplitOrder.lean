import Foundations.Substitutions.WilsonTick.RavelCloverGram

/-! # Both parts of the axial reflection form decrease at positive times -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}

namespace CloverSplit

def part (a : Bool) (μ : Measure (Configuration g l)) (n : ℕ) :=
  if a then cloverF μ n else sliceF μ n - cloverF μ n

theorem total (μ : Measure (Configuration g l)) (n : ℕ) :
    part true μ n + part false μ n = sliceF μ n := by simp [part]

def obs (a : Bool) (μ : Measure (Configuration g l)) (t : ℕ) :=
  if a then cloverObs (h := h) μ t else rejectedObs μ t

variable (a : Bool) (haar : Measure g.image)
  [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (hl : l.val = 2*h) (hh : 2 ≤ h) (hb : 0 ≤ β)

theorem obs_cont (μ : Measure (Configuration g l)) (t : ℕ) :
    Continuous (obs (h := h) a μ t) := by
  cases a
  · exact rejected_cont _ _
  · exact cloverObs_cont _ _

include hl hh in
theorem obs_pair {t s : ℕ} (ht : 1 ≤ t) (ht' : t+2 ≤ h) (hs : 1 ≤ s) (hs' : s+2 ≤ h) :
    let μ := wilsonLaw g l β haar
    reflForm μ (obs (h := h) a μ t) (obs a μ s) = part a μ (t+s+1) := by
  cases a
  · exact rejected_entry haar hl hh ht ht' hs hs'
  · exact clover_entry haar hl ht ht' hs hs'

theorem corr_symm {n : ℕ} (hn : n ≤ l.val) :
    part a (wilsonLaw g l β haar) (l.val-n) = part a (wilsonLaw g l β haar) n := by
  have e : tsite l (l.val-n) = -tsite l n := by
    simp [tsite,Nat.cast_sub hn,Pi.single_neg]
  have hC : cloverF (wilsonLaw g l β haar) (l.val-n) = cloverF (wilsonLaw g l β haar) n := by
    rw [cloverF,e,clover_comm]
    simpa only [neg_add_cancel,zero_add,cloverF] using
      (clover_pair_shift (β := β) haar (-tsite l n) 0 (tsite l n)).symm
  simp only [part,hC,sliceF_symm (β := β) haar hn]


include hl hh hb in
theorem corr_nonneg {j : ℕ} (hj : 1 ≤ j) (hj' : j+2 ≤ h) :
    0 ≤ part a (wilsonLaw g l β haar) (2*j+1) := by
  rw [two_mul,← obs_pair a haar hl hh hj hj' hj hj']
  exact reflForm_self_nonneg hl hh hb haar (obs_cont a _ _)

include hl hh hb in
theorem corr_convex {i j : ℕ} (hi : 1 ≤ i) (hi' : i+2 ≤ h) (hj : 1 ≤ j) (hj' : j+2 ≤ h) :
    let A := part a (wilsonLaw g l β haar)
    A (i+j+1)^2 ≤ A (2*i+1) * A (2*j+1) := by
  let μ := wilsonLaw g l β haar
  have ca := obs_cont (h := h) a μ i
  have b := obs_cont (h := h) a μ j
  have e := reflForm_cs hl hh hb haar ca b
  rw [wilson_reflForm_symm (β := β) hl hh haar b ca,obs_pair a haar hl hh hi hi' hj hj',
    obs_pair a haar hl hh hj hj' hj hj',obs_pair a haar hl hh hi hi' hi hi'] at e
  dsimp only
  rw [two_mul,two_mul]
  linarith

include hl hh hb in
theorem corr_antitone {k m : ℕ} (hk : 1 ≤ k) (le : k ≤ m) (fit : 2*m+1 ≤ h) :
    let A := part a (wilsonLaw g l β haar)
    A (2*m+1) ≤ A (2*k+1) := by
  let seq := fun j => part a (wilsonLaw g l β haar) (2*j+1)
  have step := logconvex_symm_antitone seq (h-2)
    (fun j hj hf => corr_nonneg a haar hl hh hb hj (by omega))
    (fun j hj hf => by
      have e := corr_convex a haar hl hh hb (i := j-1) (j := j+1)
        (by omega) (by omega) (by omega) (by omega)
      rw [show j-1+(j+1)+1=2*j+1 by omega] at e
      exact e)
    (fun j hj hf => by
      unfold seq
      rw [← corr_symm a (β := β) haar (n := 2*j+1) (by omega)]
      congr 1
      omega)
  have chain : ∀ n, k+n ≤ m → seq (k+n) ≤ seq k := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      exact (step (k+n) (by omega) (by omega)).trans (ih (by omega))
  simpa only [Nat.add_sub_of_le le] using chain (m-k) (by omega)


def value (g : GaugeGroup) (slope : ℝ) (a : Bool) (N p n : ℕ) :=
  let C := ravelWilsonFamily g slope
  traceNormalization g slope N ^ 2 * part a
    (wilsonLaw g (ravelLattice g slope N p) (C.beta N p) C.haar) n

variable {slope : ℝ}

theorem value_total (g : GaugeGroup) (slope : ℝ) (N p n : ℕ) :
    value g slope true N p n + value g slope false N p n =
      traceNormalization g slope N ^ 2 * ravelTwoPoint g slope N p n := by
  simp only [value,← mul_add,total,ravelTwoPoint]

theorem order (hs : 0 ≤ slope) (N p : ℕ) {k m : ℕ}
    (hk : 1 ≤ k) (le : k ≤ m) (fit : 2*m+1 ≤ (p+1)*(N+2)) :
    0 ≤ value g slope a N p (2*m+1) ∧
    value g slope a N p (2*m+1) ≤ value g slope a N p (2*k+1) := by
  let C := ravelWilsonFamily g slope
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  have hl := ravel_lattice_even (g := g) slope N p
  have hh := ravel_h_ge N p
  have hb := ravel_beta_nonneg (g := g) hs N p
  exact ⟨mul_nonneg (sq_nonneg _) (corr_nonneg a C.haar hl hh hb (hk.trans le) (by omega)),
    mul_le_mul_of_nonneg_left (corr_antitone a C.haar hl hh hb hk le fit) (sq_nonneg _)⟩

theorem drop (hs : 0 ≤ slope) (N p : ℕ) {k m : ℕ}
    (hk : 1 ≤ k) (le : k ≤ m) (fit : 2*m+1 ≤ (p+1)*(N+2)) :
    |value g slope a N p (2*k+1) - value g slope a N p (2*m+1)| ≤
      traceNormalization g slope N ^ 2 * ravelTwoPoint g slope N p (2*k+1) -
      traceNormalization g slope N ^ 2 * ravelTwoPoint g slope N p (2*m+1) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (order a hs N p hk le fit).2),← value_total,← value_total]
  have h := (order (g := g) (!a) hs N p hk le fit).2
  cases a <;> simp only [Bool.not_true,Bool.not_false] at h <;> linarith

end CloverSplit
end
end Foundations.Substitutions.WilsonTick
