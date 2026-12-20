import Foundations.Substitutions.WilsonTick.RavelSpatialBoundary

/-! # Joint space-time Gram inequality for the spatially indexed limit -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {α ι : Type*} [Fintype ι]
  {D : SiteSchedule g slope α} {m o : ℕ → ℕ} {F : α × α → ℕ → ℝ → ℝ}
  {G : α × α → ℝ → ℝ}

def pairEntry (D : SiteSchedule g slope α) (a b : α) (N p n : ℕ) :=
  traceDisplacement g slope (traceNormalization g slope) N p
    ((separationSchedule D (a,b) N p).val + tsite _ n)

theorem joint_reflection (hs : 0 ≤ slope) (D : SiteSchedule g slope α) (z : ι → α)
    (N p : ℕ) (t : ι → ℕ) (ht₀ : ∀ i, 1 ≤ t i)
    (ht₁ : ∀ i, t i + 2 ≤ (p+1)*(N+2)) (v : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * v j * pairEntry D (z i) (z j) N p (t i + t j + 1) := by
  let P := packetAt D z v N p
  let C := ravelWilsonFamily g slope
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  let μ := wilsonLaw g (ravelLattice g slope N p) (C.beta N p) C.haar
  let X := fun i => placedRead (h := (p+1)*(N+2)) μ (P.point i + tsite _ (t i))
  have cx (i) : Continuous (X i) := placedRead_continuous _ _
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
  rw [P.point_entry C.haar (ravel_lattice_even slope N p) (ravel_h_ge N p) i j
    (ht₀ i) (ht₁ i) (ht₀ j) (ht₁ j),mul_left_comm]
  rfl


theorem SpatialFamily.joint_positive (L : SpatialFamily D m o F G)
    (hs : 0 < slope) (z : ι → α) (t v : ι → ℝ) (ht : ∀ i, 0 < t i) :
    0 ≤ ∑ i, ∑ j, v i * v j * G (z i,z j) (t i + t j) := by
  have hm := L.meshMono.tendsto_atTop
  have ho := L.volumeMono.tendsto_atTop
  classical
  let R := ∑ i, t i
  have htL (i : ι) : t i ≤ R := Finset.single_le_sum
    (f := t) (fun j _ => (ht j).le) (Finset.mem_univ i)
  have mesh (p : ℕ) (hp : 2 * R < (p : ℝ) + 1) :
      0 ≤ ∑ i, ∑ j, v i * v j * F (z i,z j) p (t i + t j) := by
    let k (i : ι) (N : ℕ) := oddScale (t i) (m N)
    let u (N : ℕ) (i : ι) := 2 * k i N + 1
    have ha (N : ℕ) : 0 < ((m N : ℝ) + 2) := by positivity
    have hu (i : ι) : Tendsto (fun N => (u N i : ℝ) / ((m N : ℝ) + 2)) atTop (𝓝 (t i)) :=
      (oddScale_tendsto (ht i).le).comp hm
    have hinv' : Tendsto (fun N : ℕ => ((N : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have hinv : Tendsto (fun N : ℕ => ((m N : ℝ) + 2)⁻¹) atTop (𝓝 0) := hinv'.comp hm
    have hL0 : 0 ≤ R := Finset.sum_nonneg fun j _ => (ht j).le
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
    have hentry (i j : ι) :
        Tendsto (fun N => pairEntry D (z i) (z j) (m N) p (u N i + u N j + 1))
          atTop (𝓝 (F (z i,z j) p (t i + t j))) := by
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
      exact L.mesh (z i,z j) p _ ⟨add_pos (ht i) (ht j),by linarith [htL i, htL j]⟩ K hsep
    apply ge_of_tendsto (tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun j _ => (hentry i j).const_mul (v i * v j))
    filter_upwards [incoming] with N hN
    exact joint_reflection hs.le D z (m N) p (u N) (fun i => by dsimp [u]; omega) hN v
  have hvol := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) =>
      (L.volume (z i,z j) (t i + t j) (add_pos (ht i) (ht j))).const_mul (v i * v j)
  apply ge_of_tendsto hvol
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp ho).eventually_gt_atTop (2 * R)] with p hp
  change 2 * R < (o p : ℝ) at hp
  exact mesh (o p) (by linarith)



theorem SpatialFamily.symmetric (L : SpatialFamily D m o F G)
    (a b : α) {t : ℝ} (ht : 0 < t) : G (a,b) t = G (b,a) t := by
  apply tendsto_nhds_unique (L.volume _ _ ht)
  refine (L.volume (b,a) _ ht).congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.comp L.volumeMono.tendsto_atTop).eventually_gt_atTop t]
    with i h
  have fit : t < (o i:ℝ)+1 := by change t < (o i:ℝ) at h; linarith
  have c (u : α × α) := L.mesh u (o i) t ⟨ht,fit⟩
    (fun j => oddScale t (m j)) ((oddScale_tendsto ht.le).comp L.meshMono.tendsto_atTop)
  apply tendsto_nhds_unique (c (b,a))
  refine (c (a,b)).congr' ?_
  filter_upwards [L.meshMono.tendsto_atTop.eventually (oddScale_eventually ht fit)] with n e
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  have j := spatial_symmetry (β := W.beta (m n) (o i)) W.haar
    (ravel_lattice_even slope (m n) (o i)) (ravel_h_ge (m n) (o i))
    (separationSchedule D (a,b) (m n) (o i)).val
    (separationSchedule D (a,b) (m n) (o i)).property e.1 (by omega)
  simp only [separationSchedule,neg_sub] at j
  exact congrArg (traceNormalization g slope (m n)^2 * ·) j

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.SpatialFamily.joint_positive
#print axioms Foundations.Substitutions.WilsonTick.SpatialFamily.symmetric
