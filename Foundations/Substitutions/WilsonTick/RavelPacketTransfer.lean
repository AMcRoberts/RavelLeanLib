import Foundations.Substitutions.WilsonTick.RavelSpatialLimits

/-! # The full two-stage reflection inequality for spatial packets -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {l : ℕ+} {α ι : Type*} [Fintype ι]

def separationSchedule (D : SiteSchedule g slope α) : SiteSchedule g slope (α × α) :=
  fun ij N p => ⟨(D ij.1 N p).val - (D ij.2 N p).val,by
    rw [Pi.sub_apply,(D ij.1 N p).property,(D ij.2 N p).property,sub_zero]⟩

def packetAt (D : SiteSchedule g slope α) (u : ι → α) (w : ι → ℝ) (N p : ℕ) :
    SlicePacket (ravelLattice g slope N p) ι where
  point i := (D (u i) N p).val
  spatial i := (D (u i) N p).property
  weight := w

def packetTrace {N p : ℕ} (P : SlicePacket (ravelLattice g slope N p) ι) (n : ℕ) :=
  let C := ravelWilsonFamily g slope
  traceNormalization g slope N ^ 2 * P.corr (wilsonLaw g (ravelLattice g slope N p)
    (C.beta N p) C.haar) n

theorem packet_reflection {κ : Type*} [Fintype κ] (hs : 0 ≤ slope)
    (N p : ℕ) (P : SlicePacket (ravelLattice g slope N p) ι)
    (t : κ → ℕ) (ht₀ : ∀ i, 1 ≤ t i)
    (ht₁ : ∀ i, t i + 2 ≤ (p+1)*(N+2)) (v : κ → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * v j * packetTrace P (t i + t j + 1) := by
  let C := ravelWilsonFamily g slope
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  let μ := wilsonLaw g (ravelLattice g slope N p) (C.beta N p) C.haar
  let X := fun i => P.obs (h := (p+1)*(N+2)) μ (t i)
  have cx (i) : Continuous (X i) := P.obs_cont _ _
  have cp : Continuous (fun U => ∑ i, v i * X i U) :=
    continuous_finsetSum _ fun i _ => (cx i).const_mul _
  have b := reflForm_self_nonneg (ravel_lattice_even slope N p)
    (ravel_h_ge N p) (ravel_beta_nonneg (g := g) hs N p) C.haar cp
  rw [SlicePacket.weighted_form μ X X cx cx v] at b
  apply (mul_nonneg (sq_nonneg (traceNormalization g slope N)) b).trans_eq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold X
  rw [P.obs_pair C.haar (ravel_lattice_even slope N p) (ravel_h_ge N p)
    (ht₀ i) (ht₁ i) (ht₀ j) (ht₁ j),mul_left_comm]
  rfl

theorem packet_hankel_limit {κ : Type*} [Fintype κ] (hs : 0 ≤ slope)
    (P : ∀ N p, SlicePacket (ravelLattice g slope N p) ι)
    {Gp : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {m o : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (ho : Tendsto o atTop atTop)
    (hM : ∀ (p : ℕ) (R : ℝ), 0 < R → R < (p : ℝ) + 1 → ∀ k : ℕ → ℕ,
      Tendsto (fun N => oddTraceTime (m N) (k N)) atTop (𝓝 R) →
      Tendsto (fun N => packetTrace (P (m N) p) (2 * k N + 1)) atTop (𝓝 (Gp p R)))
    (hV : ∀ R : ℝ, 0 < R → Tendsto (fun p => Gp (o p) R) atTop (𝓝 (G R)))
    (t v : κ → ℝ) (ht : ∀ i, 0 < t i) :
    0 ≤ ∑ i, ∑ j, v i * v j * G (t i + t j) := by
  classical
  let L := ∑ i, t i
  have htL (i : κ) : t i ≤ L := Finset.single_le_sum
    (f := t) (fun j _ => (ht j).le) (Finset.mem_univ i)
  have mesh (p : ℕ) (hp : 2 * L < (p : ℝ) + 1) :
      0 ≤ ∑ i, ∑ j, v i * v j * Gp p (t i + t j) := by
    let k (i : κ) (N : ℕ) := oddScale (t i) (m N)
    let u (N : ℕ) (i : κ) := 2 * k i N + 1
    have ha (N : ℕ) : 0 < ((m N : ℝ) + 2) := by positivity
    have hu (i : κ) : Tendsto (fun N => (u N i : ℝ) / ((m N : ℝ) + 2)) atTop (𝓝 (t i)) :=
      (oddScale_tendsto (ht i).le).comp hm
    have hinv' : Tendsto (fun N : ℕ => ((N : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have hinv : Tendsto (fun N : ℕ => ((m N : ℝ) + 2)⁻¹) atTop (𝓝 0) := hinv'.comp hm
    have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ => (ht j).le
    have incoming : ∀ᶠ N in atTop, ∀ i, u N i + 2 ≤ (p + 1) * (m N + 2) := by
      rw [Filter.eventually_all]
      intro i
      have hti : t i < (p : ℝ) + 1 := (htL i).trans_lt (by linarith)
      have hconv : Tendsto (fun N => ((u N i : ℝ) + 2) / ((m N : ℝ) + 2))
          atTop (𝓝 (t i)) := by
        simpa only [add_div, div_eq_mul_inv (2 : ℝ), mul_zero, add_zero] using
          (hu i).add (hinv.const_mul 2)
      filter_upwards [hconv.eventually (gt_mem_nhds hti)] with N hN
      have hc := (div_lt_iff₀ (ha N)).mp hN
      exact_mod_cast hc.le
    have hentry (i j : κ) :
        Tendsto (fun N => packetTrace (P (m N) p) (u N i + u N j + 1))
          atTop (𝓝 (Gp p (t i + t j))) := by
      let K (N : ℕ) := k i N + k j N + 1
      have he (N : ℕ) : u N i + u N j + 1 = 2 * K N + 1 := by dsimp [u, K]; omega
      have hsep : Tendsto (fun N => ((2 * K N + 1 : ℕ) : ℝ) / ((m N : ℝ) + 2))
          atTop (𝓝 (t i + t j)) := by
        have hsum := ((hu i).add (hu j)).add hinv
        rw [add_zero] at hsum
        refine hsum.congr fun N => ?_
        rw [← he]
        push_cast
        ring
      simp_rw [he]
      exact hM p _ (add_pos (ht i) (ht j)) (by linarith [htL i, htL j]) K hsep
    apply ge_of_tendsto (tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun j _ => (hentry i j).const_mul (v i * v j))
    filter_upwards [incoming] with N hN
    exact packet_reflection hs (m N) p (P (m N) p) (u N) (fun i => by dsimp [u]; omega) hN v
  have hvol := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) =>
      (hV (t i + t j) (add_pos (ht i) (ht j))).const_mul (v i * v j)
  apply ge_of_tendsto hvol
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp ho).eventually_gt_atTop (2 * L)] with p hp
  change 2 * L < (o p : ℝ) at hp
  exact mesh (o p) (by linarith)


end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.packet_hankel_limit
