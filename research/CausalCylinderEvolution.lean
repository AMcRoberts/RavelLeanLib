import research.CausalCylinderAssembly

/-! Real time is the unitary translation parameter. Nonnegative damping
is the auxiliary width of a spectral probe on the same spatial sector. -/
namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace NNReal
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ}
  {K : Record (allWords D A) W S row base rows} (B : Action D A K)
  {t : ℝ}

theorem heat_probe (hs : 0 < slope) (ht : 0 ≤ t) (a b : Γ) (i j : ℕ) :
    ⟪atOrigin B a (evolve B.E.hn ht (CrossTime.probe B.E.cut i)),atOrigin B b (CrossTime.probe B.E.cut j)⟫_ℂ =
      ⟪atOrigin B a (CrossTime.probe B.E.cut i),atOrigin B b (evolve B.E.hn ht (CrossTime.probe B.E.cut j))⟫_ℂ := by
  rw [← transfer_right,← transfer_left B a b (CrossTime.probe B.E.cut i)
    (evolve B.E.hn ht (CrossTime.probe B.E.cut j)),L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [frequency hs B a b i j,evolve_ae B.E.hn ht (CrossTime.probe B.E.cut i),
    evolve_ae B.E.hn ht (CrossTime.probe B.E.cut j),traceState_ae B.E.cut
      (show 0 < (i:ℝ)+1+1 from add_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos) one_pos),
    traceState_ae B.E.cut
      (show 0 < (j:ℝ)+1+1 from add_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos) one_pos)]
    with E hz hi hj ri rj
  have real (n : ℕ) (h : CrossTime.probe B.E.cut n E = timeFactor ((n:ℝ)+1+1) E) :
      (starRingEnd ℂ) (CrossTime.probe B.E.cut n E) = CrossTime.probe B.E.cut n E := by
    rw [h]
    exact Complex.conj_ofReal _
  have re : (starRingEnd ℂ) (timeFactor t E) = timeFactor t E := Complex.conj_ofReal _
  rw [hi,hj,RCLike.inner_apply,RCLike.inner_apply,map_mul,re,real i ri]
  rw [map_mul,real j rj] at hz
  rw [mul_comm _ (timeFactor t E * _),mul_assoc,hz,mul_assoc]

private theorem lift_inner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y z w : H} (h : ⟪x,y⟫_ℂ = ⟪z,w⟫_ℂ) (a b : ℂ) :
    ⟪a • x,b • y⟫_ℂ = ⟪a • z,b • w⟫_ℂ := by
  rw [inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,h]

theorem heat_pair (hs : 0 < slope) (ht : 0 ≤ t) (a b : Γ) (x y : TraceSpace S.spectrum) :
    ⟪includeAt B a (evolve B.E.hn ht x),includeAt B b y⟫_ℂ =
      ⟪includeAt B a x,includeAt B b (evolve B.E.hn ht y)⟫_ℂ := by
  let E := evolve B.E.hn ht
  let L := includeAt B a
  let R := includeAt B b
  have d := integer_dense B.E.hn B.E.cut
  refine d.induction_on (p := fun z => ⟪L (E z),R y⟫_ℂ = ⟪L z,R (E y)⟫_ℂ) x
    (isClosed_eq ((L.continuous.comp E.continuous).inner continuous_const)
      (L.continuous.inner continuous_const)) ?_
  intro f
  let z := Finsupp.linearCombination ℂ (CrossTime.probe B.E.cut) f
  refine d.induction_on (p := fun w => ⟪L (E z),R w⟫_ℂ = ⟪L z,R (E w)⟫_ℂ) y
    (isClosed_eq (continuous_const.inner R.continuous)
      (continuous_const.inner (R.continuous.comp E.continuous))) ?_
  intro h
  have pair (i j) : ⟪L (E (CrossTime.probe B.E.cut i)),R (CrossTime.probe B.E.cut j)⟫_ℂ =
      ⟪L (CrossTime.probe B.E.cut i),R (E (CrossTime.probe B.E.cut j))⟫_ℂ := heat_probe B hs ht a b i j
  simp only [z,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
    sum_inner,inner_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact lift_inner (pair i j) (f i) (h j)

private theorem diagonal_pos {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) : 0 ≤ (⟪x,x⟫_ℂ).re := by
  rw [inner_self_eq_norm_sq_to_K]
  change 0 ≤ ((‖x‖ : ℂ)^2).re
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  exact sq_nonneg _

private theorem inner_upper {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : (⟪x,y⟫_ℂ).re ≤ ‖x‖ * ‖y‖ :=
  (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) x y)

theorem heat_positive (hs : 0 < slope) (ht : 0 ≤ t) {I : Type} [Fintype I]
    (a : I → Γ) (x : I → TraceSpace S.spectrum) :
    0 ≤ (⟪∑ i, includeAt B (a i) (x i),
      ∑ i, includeAt B (a i) (evolve B.E.hn ht (x i))⟫_ℂ).re := by
  let y := fun i => evolve B.E.hn (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2)) (x i)
  have eq : ⟪∑ i, includeAt B (a i) (x i),
      ∑ i, includeAt B (a i) (evolve B.E.hn ht (x i))⟫_ℂ =
      ⟪∑ i, includeAt B (a i) (y i),∑ i, includeAt B (a i) (y i)⟫_ℂ := by
    rw [sum_inner,sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum,inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [evolve_half B.E.hn ht,← heat_pair B hs]
  rw [eq]
  exact diagonal_pos (∑ i, includeAt B (a i) (y i))


/-- Apply the heat kernel before summing. Relative placements are
retained, so squaring the result includes every mixed Gram entry. -/
def packetHeat {I : Type} [Fintype I] (a : I → Γ) (x : I → TraceSpace S.spectrum)
    (s : ℝ≥0) :=
  ∑ i, includeAt B (a i) (evolve B.E.hn s.property (x i))

theorem doubled (hs : 0 < slope) {I : Type} [Fintype I]
    (a : I → Γ) (x : I → TraceSpace S.spectrum) (s : ℝ≥0) :
    ‖packetHeat B a x s‖^2 ≤
      ‖∑ i, includeAt B (a i) (x i)‖ * ‖packetHeat B a x (s+s)‖ := by
  have eq : ⟪packetHeat B a x s,packetHeat B a x s⟫_ℂ =
      ⟪∑ i, includeAt B (a i) (x i),packetHeat B a x (s+s)⟫_ℂ := by
    unfold packetHeat
    rw [sum_inner,sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum,inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [heat_pair B hs,← evolve_add]
    rfl
  rw [@norm_sq_eq_re_inner ℂ _ _ _,eq]
  exact inner_upper (∑ i, includeAt B (a i) (x i)) (packetHeat B a x (s+s))

theorem packet_contraction (hs : 0 < slope) {I : Type} [Fintype I]
    (a : I → Γ) (x : I → TraceSpace S.spectrum) (s : ℝ≥0) :
    ‖packetHeat B a x s‖ ≤ ‖∑ i, includeAt B (a i) (x i)‖ := by
  let f (u : ℝ≥0) := ‖packetHeat B a x u‖
  let M := ⨆ u, f u
  let c := ‖∑ i, includeAt B (a i) (x i)‖
  have cp : 0 ≤ c := norm_nonneg _
  have bd : BddAbove (Set.range f) := by
    refine ⟨∑ i, ‖x i‖,?_⟩
    rintro _ ⟨u,rfl⟩
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [(includeAt B _).norm_map]
    exact (evolve_bound B.E.hn u.property (x i)).trans_eq (one_mul _)
  have sup (u) : f u ≤ M := le_ciSup bd u
  have ms : M ≤ Real.sqrt (c*M) := by
    refine ciSup_le fun u => Real.le_sqrt_of_sq_le ?_
    exact (doubled B hs a x u).trans (mul_le_mul_of_nonneg_left (sup (u+u)) cp)
  have nn : 0 ≤ M := (norm_nonneg _).trans (sup s)
  have mm : M*M ≤ c*M := by
    rw [← sq]
    exact (pow_le_pow_left₀ nn ms 2).trans_eq (Real.sq_sqrt (mul_nonneg cp nn))
  apply (sup s).trans
  rcases nn.eq_or_lt with eq|lt
  · exact eq.symm.trans_le cp
  exact le_of_mul_le_mul_right mm lt


/-- Move the damping from one spatial origin to another without
changing the physical time difference or the translation. -/
theorem real_time_transfer (hs : 0 < slope) (Q : Translation B)
    (a b c : Γ) (time : ℝ) (x y : TraceSpace S.spectrum) (s : ℝ≥0) :
    ⟪includeAt B a (evolve B.E.hn s.property x),Q.op c time (includeAt B b y)⟫_ℂ =
      ⟪includeAt B a x,Q.op c time (includeAt B b (evolve B.E.hn s.property y))⟫_ℂ := by
  rw [Q.placed,Q.placed,RealTime.commutes,heat_pair B hs]

/-- The translated real-time correlation as the probe width goes
to zero. The Fourier variable uses cycles, hence the factor 2π. -/
theorem real_time_boundary (Q : Translation B) (a : Γ) (f : SchwartzMap ℝ ℂ) :
    Tendsto (fun h : ℝ => ∫ x : ℝ,
      (if hp : 0 < h then
         ⟪includeAt B a (traceState B.E.cut (half_pos hp)),
           Q.op 0 (-(2*Real.pi*x)) (includeAt B a (traceState B.E.cut (half_pos hp)))⟫_ℂ
       else 0) * f x) (𝓝[>] 0) (𝓝 (timeBoundary S.spectrum f)) := by
  apply (RealTime.translated_boundary K B.E (B.V a) f).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  apply integral_congr_ae
  filter_upwards with x
  rw [dif_pos (show 0 < h from hh),dif_pos (show 0 < h from hh),Q.placed,add_zero]
  rfl


def dampedPoints (s : ℝ≥0) (i : ℕ) :=
  includeAt B (D.index i).1
    (evolve B.E.hn s.property (CrossTime.probe B.E.cut (D.index i).2))

theorem combination_bound (hs : 0 < slope) (s : ℝ≥0) (f : ℕ →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (dampedPoints B s) f‖ ≤
      1 * ‖Finsupp.linearCombination ℂ (points B) f‖ := by
  let a (j : ↥f.support) := (D.index j.val).1
  let x (j : ↥f.support) := f j.val • CrossTime.probe B.E.cut (D.index j.val).2
  have h := packet_contraction B hs a x s
  simp only [packetHeat,a,x,map_smul] at h
  rw [one_mul]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,points,dampedPoints]
  rw [← Finset.sum_coe_sort f.support,← Finset.sum_coe_sort f.support]
  exact h

def damp (s : ℝ≥0) : CrossTime.sectorSpace B →L[ℂ] CrossTime.sectorSpace B :=
  (Finsupp.linearCombination ℂ (dampedPoints B s)).extendOfNorm
    (Finsupp.linearCombination ℂ (points B))

theorem damp_norm (hs : 0 < slope) (s : ℝ≥0) (x : CrossTime.sectorSpace B) :
    ‖damp B s x‖ ≤ ‖x‖ :=
  (LinearMap.norm_extendOfNorm_apply_le (points_dense B) 1
    (combination_bound B hs s) x).trans_eq (one_mul _)

theorem damp_at (hs : 0 < slope) (s : ℝ≥0) (a : Γ) (x : TraceSpace S.spectrum) :
    damp B s (includeAt B a x) = includeAt B a (evolve B.E.hn s.property x) := by
  have each (i : ℕ) : damp B s (includeAt B a (CrossTime.probe B.E.cut i)) =
      includeAt B a (evolve B.E.hn s.property (CrossTime.probe B.E.cut i)) := by
    have h := LinearMap.extendOfNorm_eq (points_dense B)
      ⟨1,combination_bound B hs s⟩ (Finsupp.single (D.index.symm (a,i)) 1)
    simp only [Finsupp.linearCombination_single,one_smul,points,dampedPoints,
      Equiv.apply_symm_apply] at h
    exact h
  refine (integer_dense B.E.hn B.E.cut).induction_on
    (p := fun z => damp B s (includeAt B a z) = includeAt B a (evolve B.E.hn s.property z)) x
    (isClosed_eq ((damp B s).continuous.comp (includeAt B a).continuous)
      ((includeAt B a).continuous.comp (evolve B.E.hn s.property).continuous)) ?_
  intro f
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,each]

theorem physical_commutes (hs : 0 < slope) (Q : Translation B)
    (a : Γ) (time : ℝ) (s : ℝ≥0) (x : CrossTime.sectorSpace B) :
    Q.op a time (damp B s x) = damp B s (Q.op a time x) := by
  refine (points_dense B).induction_on
    (p := fun y => Q.op a time (damp B s y) = damp B s (Q.op a time y)) x
    (isClosed_eq ((Q.op a time).continuous.comp (damp B s).continuous)
      ((damp B s).continuous.comp (Q.op a time).continuous)) ?_
  intro f
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,points,
    damp_at B hs,Q.placed,RealTime.commutes]

theorem damp_add (hs : 0 < slope) (s r : ℝ≥0) (x : CrossTime.sectorSpace B) :
    damp B (s+r) x = damp B s (damp B r x) := by
  refine (points_dense B).induction_on
    (p := fun y => damp B (s+r) y = damp B s (damp B r y)) x
    (isClosed_eq (damp B (s+r)).continuous
      ((damp B s).continuous.comp (damp B r).continuous)) ?_
  intro f
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,points,damp_at B hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← evolve_add]
  rfl


theorem remove_damping (hs : 0 < slope) (x : CrossTime.sectorSpace B) :
    Tendsto (fun s : ℝ≥0 => damp B s x) (𝓝 0) (𝓝 x) := by
  have base (i : ℕ) : Tendsto (fun s : ℝ≥0 => damp B s (points B i)) (𝓝 0) (𝓝 (points B i)) := by
    have z : Tendsto (fun s : ℝ≥0 => (s:ℝ)) (𝓝 0) (𝓝 0) := NNReal.continuous_coe.tendsto 0
    have lim := UV.evolve_limit B.E.hn (CrossTime.probe B.E.cut (D.index i).2)
      (fun s : ℝ≥0 => s.property) z
    apply (((includeAt B (D.index i).1).continuous.tendsto _).comp lim).congr
    intro s
    exact (damp_at B hs s _ _).symm
  have finite (f : ℕ →₀ ℂ) : Tendsto
      (fun s : ℝ≥0 => damp B s (Finsupp.linearCombination ℂ (points B) f))
      (𝓝 0) (𝓝 (Finsupp.linearCombination ℂ (points B) f)) := by
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
    exact tendsto_finsetSum _ fun i _ => (base i).const_smul (f i)
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  have ep : 0 < ε/3 := div_pos hp (by norm_num)
  obtain ⟨y,⟨f,rfl⟩,near⟩ := Metric.mem_closure_iff.mp (points_dense B x) (ε/3) ep
  let z := Finsupp.linearCombination ℂ (points B) f
  have small (s : ℝ≥0) : dist (damp B s x) (damp B s z) < ε/3 := by
    rw [dist_eq_norm,← map_sub]
    exact (damp_norm B hs s _).trans_lt (by rw [← dist_eq_norm]; exact near)
  filter_upwards [Metric.tendsto_nhds.mp (finite f) (ε/3) ep] with s step
  have back : dist z x < ε/3 := (dist_comm z x).trans_lt near
  exact (dist_triangle4 _ (damp B s z) z _).trans_lt
    ((add_lt_add (add_lt_add (small s) step) back).trans_eq (by ring))

/-- Every observer state has the same real-time limit as its width
decreases, uniformly in the choice of spatial translation and time. -/
theorem undamped_time (hs : 0 < slope) (Q : Translation B) (x : CrossTime.sectorSpace B)
    (a : ℝ≥0 → Γ) (u : ℝ≥0 → ℝ) :
    Tendsto (fun s => dist (damp B s (Q.op (a s) (u s) x)) (Q.op (a s) (u s) x))
      (𝓝 0) (𝓝 0) := by
  have lim := (remove_damping B hs x).dist (tendsto_const_nhds (x := x))
  rw [dist_self] at lim
  apply lim.congr
  intro s
  rw [← physical_commutes B hs,(Q.op (a s) (u s)).isometry.dist_eq]

end
end NativePisotInterface.Singular.Past.Wilson
#print axioms NativePisotInterface.Singular.Past.Wilson.heat_pair
#print axioms NativePisotInterface.Singular.Past.Wilson.heat_positive
#print axioms NativePisotInterface.Singular.Past.Wilson.packet_contraction
#print axioms NativePisotInterface.Singular.Past.Wilson.real_time_transfer
#print axioms NativePisotInterface.Singular.Past.Wilson.real_time_boundary
#print axioms NativePisotInterface.Singular.Past.Wilson.damp_at
#print axioms NativePisotInterface.Singular.Past.Wilson.physical_commutes
#print axioms NativePisotInterface.Singular.Past.Wilson.damp_add
#print axioms NativePisotInterface.Singular.Past.Wilson.undamped_time
