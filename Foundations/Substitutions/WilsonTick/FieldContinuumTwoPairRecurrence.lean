import Foundations.Substitutions.WilsonTick.FieldContinuumShellFilling

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory

noncomputable section

set_option maxHeartbeats 1600000 in
/-- The second pigeonhole of `LongLoops.loops_exist`. Blocks of cuts
each recur with mass at least one half. Then two blocks recur with the
SAME gap on one event of positive mass, so the two recurring pairs
have one common displacement. -/
theorem two_occurrence_pairs_same_gap {H E : Type*} [MeasurableSpace H]
    [PseudoMetricSpace E] (μ : Measure H) [IsProbabilityMeasure μ] {M : ℕ} (M0 : 0 < M)
    (read : Fin (4*M) → Fin M → H → E) (ε : ℝ)
    (meas : ∀ b i j, MeasurableSet {h | dist (read b i h) (read b j h) < ε})
    (mass : ∀ b, (1/2:ℝ) ≤ μ.real {h | ∃ i j : Fin M, i < j ∧ dist (read b i h) (read b j h) < ε}) :
    ∃ (b₁ b₂ : Fin (4*M)) (i₁ j₁ i₂ j₂ : Fin M), b₁ < b₂ ∧ i₁ < j₁ ∧ i₂ < j₂ ∧
      j₁.val - i₁.val = j₂.val - i₂.val ∧
      1/(4*(((4*M)^2*M^4 : ℕ):ℝ)) ≤ μ.real
        {h | dist (read b₁ i₁ h) (read b₁ j₁ h) < ε ∧ dist (read b₂ i₂ h) (read b₂ j₂ h) < ε} := by
  classical
  let K := 4*M
  let Ev (b : Fin K) : Set H := {h | ∃ i j : Fin M, i < j ∧ dist (read b i h) (read b j h) < ε}
  have Evm (b : Fin K) : MeasurableSet (Ev b) := by
    have e : Ev b = ⋃ i : Fin M, ⋃ j : Fin M, ⋃ (_ : i < j),
        {h | dist (read b i h) (read b j h) < ε} := by
      ext h; simp [Ev]
    rw [e]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ => meas b i j
  let ind (b : Fin K) : H → ℝ := (Ev b).indicator (fun _ => (1:ℝ))
  let cnt (h : H) : ℝ := ∑ b, ind b h
  have indI (b : Fin K) : Integrable (ind b) μ := (integrable_const (1:ℝ)).indicator (Evm b)
  have indM (b : Fin K) : Measurable (ind b) := measurable_const.indicator (Evm b)
  have cntM : Measurable cnt := Finset.measurable_sum _ (fun b _ => indM b)
  have ind01 (b : Fin K) (h : H) : 0 ≤ ind b h ∧ ind b h ≤ 1 := by
    by_cases hb : h ∈ Ev b <;> simp [ind,Set.indicator_apply,hb]
  have integ : (∫ h, cnt h ∂μ) = ∑ b, μ.real (Ev b) := by
    rw [integral_finsetSum _ (fun b _ => indI b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_indicator (Evm b),setIntegral_const,smul_eq_mul,mul_one]
  have low : (2*(M:ℝ)) ≤ ∑ b, μ.real (Ev b) := by
    have h := Finset.sum_le_sum (fun b (_ : b ∈ (Finset.univ : Finset (Fin K))) => mass b)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,K] at h
    push_cast at h
    linarith only [h]
  let G : Set H := {h | (M:ℝ) ≤ cnt h}
  have Gm : MeasurableSet G := measurableSet_le measurable_const cntM
  have cntle (h : H) : cnt h ≤ M + (K:ℝ)*G.indicator (fun _ => (1:ℝ)) h := by
    have top : cnt h ≤ K := by
      have := Finset.sum_le_sum (fun b (_ : b ∈ (Finset.univ : Finset (Fin K))) => (ind01 b h).2)
      simpa [cnt] using this
    by_cases hg : h ∈ G
    · simp only [Set.indicator_of_mem hg,mul_one]
      linarith only [top,(show (0:ℝ) ≤ M by positivity)]
    · simp only [Set.indicator_of_notMem hg,mul_zero,add_zero]
      exact (lt_of_not_ge hg).le
  have cntI : Integrable cnt μ := integrable_finsetSum _ (fun b _ => indI b)
  have gI : Integrable (fun h => (K:ℝ)*G.indicator (fun _ => (1:ℝ)) h) μ :=
    ((integrable_const (1:ℝ)).indicator Gm).const_mul _
  have upper : (∫ h, cnt h ∂μ) ≤ ∫ h, ((M:ℝ)+(K:ℝ)*G.indicator (fun _ => (1:ℝ)) h) ∂μ :=
    integral_mono cntI ((integrable_const _).add gI) cntle
  have rhs : (∫ h, ((M:ℝ)+(K:ℝ)*G.indicator (fun _ => (1:ℝ)) h) ∂μ) = M+K*μ.real G := by
    rw [integral_add (integrable_const _) gI,integral_const,integral_const_mul,
      integral_indicator Gm,setIntegral_const]
    simp
  rw [rhs,integ] at upper
  have Mpos : (0:ℝ) < M := by exact_mod_cast M0
  have Gmass : (1/4:ℝ) ≤ μ.real G := by
    have : (2*(M:ℝ)) ≤ M + (4*(M:ℝ))*μ.real G := by
      have k : ((K:ℕ):ℝ) = 4*(M:ℝ) := by simp [K]
      rw [k] at upper
      linarith only [low,upper]
    nlinarith only [this,Mpos]
  -- the index of two recurring pairs
  let I := Fin K × Fin K × Fin M × Fin M × Fin M × Fin M
  let good (ι : I) : Prop := ι.1 < ι.2.1 ∧ ι.2.2.1 < ι.2.2.2.1 ∧ ι.2.2.2.2.1 < ι.2.2.2.2.2 ∧
    ι.2.2.2.1.val - ι.2.2.1.val = ι.2.2.2.2.2.val - ι.2.2.2.2.1.val
  let Q (ι : I) : Set H := if good ι then
    {h | dist (read ι.1 ι.2.2.1 h) (read ι.1 ι.2.2.2.1 h) < ε ∧
      dist (read ι.2.1 ι.2.2.2.2.1 h) (read ι.2.1 ι.2.2.2.2.2 h) < ε} else ∅
  have cover : G ⊆ ⋃ ι, Q ι := by
    intro h hg
    let S := Finset.univ.filter fun b : Fin K => h ∈ Ev b
    have cardS : M ≤ S.card := by
      have e : cnt h = S.card := by
        simp only [cnt,ind,S,Set.indicator_apply]
        rw [Finset.sum_boole]
      have : (M:ℝ) ≤ S.card := e ▸ hg
      exact_mod_cast this
    have pick (b : Fin K) (hb : b ∈ S) : ∃ p : Fin M × Fin M, p.1 < p.2 ∧
        dist (read b p.1 h) (read b p.2 h) < ε := by
      obtain ⟨i,j,lt,d⟩ := (Finset.mem_filter.mp hb).2
      exact ⟨(i,j),lt,d⟩
    let p (b : Fin K) : Fin M × Fin M := if hb : b ∈ S then (pick b hb).choose else (⟨0,M0⟩,⟨0,M0⟩)
    have pspec (b : Fin K) (hb : b ∈ S) : (p b).1 < (p b).2 ∧
        dist (read b (p b).1 h) (read b (p b).2 h) < ε := by
      simp only [p,dif_pos hb]
      exact (pick b hb).choose_spec
    let gap (b : Fin K) : ℕ := (p b).2.val - (p b).1.val
    have maps : ∀ b ∈ S, gap b ∈ Finset.Icc 1 (M-1) := by
      intro b hb
      have h1 := (pspec b hb).1
      have h2 := (p b).2.isLt
      simp only [Finset.mem_Icc,gap]
      constructor <;> omega
    have small : (Finset.Icc 1 (M-1)).card < S.card := by
      simp only [Nat.card_Icc]
      omega
    obtain ⟨x,hx,y,hy,ne,same⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to small maps
    rcases lt_or_gt_of_ne ne with xy|yx
    · refine Set.mem_iUnion.mpr ⟨(x,y,(p x).1,(p x).2,(p y).1,(p y).2),?_⟩
      have g : good (x,y,(p x).1,(p x).2,(p y).1,(p y).2) :=
        ⟨xy,(pspec x hx).1,(pspec y hy).1,same⟩
      simp only [Q,if_pos g]
      exact ⟨(pspec x hx).2,(pspec y hy).2⟩
    · refine Set.mem_iUnion.mpr ⟨(y,x,(p y).1,(p y).2,(p x).1,(p x).2),?_⟩
      have g : good (y,x,(p y).1,(p y).2,(p x).1,(p x).2) :=
        ⟨yx,(pspec y hy).1,(pspec x hx).1,same.symm⟩
      simp only [Q,if_pos g]
      exact ⟨(pspec y hy).2,(pspec x hx).2⟩
  have cap := (Gmass.trans (measureReal_mono cover)).trans (measureReal_iUnion_fintype_le (μ := μ) Q)
  let c : ℝ := 1/(4*(((4*M)^2*M^4 : ℕ):ℝ))
  have cpos : 0 < c := by
    dsimp [c]
    have : (0:ℝ) < (((4*M)^2*M^4 : ℕ):ℝ) := by exact_mod_cast (by positivity)
    positivity
  by_contra! no
  have small (ι : I) : μ.real (Q ι) < c := by
    by_cases g : good ι
    · simp only [Q,if_pos g]
      exact no ι.1 ι.2.1 ι.2.2.1 ι.2.2.2.1 ι.2.2.2.2.1 ι.2.2.2.2.2 g.1 g.2.1 g.2.2.1 g.2.2.2
    · simpa only [Q,if_neg g,measureReal_empty] using cpos
  let _ : Nonempty (Fin M) := ⟨⟨0,M0⟩⟩
  let _ : Nonempty (Fin K) := ⟨⟨0,by omega⟩⟩
  have sumlt : (∑ ι, μ.real (Q ι)) < ∑ _ : I, c :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun ι _ => small ι)
  have norm : (∑ _ : I, c) = 1/4 := by
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,c,I,K]
    have : (((4*M)^2*M^4 : ℕ):ℝ) ≠ 0 := by exact_mod_cast (by positivity)
    push_cast at this ⊢
    field_simp
  linarith only [sumlt,cap,norm]


open YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped Quaternion

variable {a : Axis}

set_option maxHeartbeats 2000000 in
private theorem scaled_closed_return_read_continuous' {n : Side} {J : Type*}
    (β : ℝ) (base : J → Site n) (W : J → Walk) :
    Continuous (scaledClosedReturnRead (a := a) β base W) := by
  have liftC : Continuous (fun u : SUtwo.El => (Orient.lift u : ℍ[ℝ])) :=
    continuous_subtype_val.comp Orient.lift_cont
  have form : scaledClosedReturnRead (a := a) β base W = fun X j => Real.sqrt β •
      ((Orient.lift (travel (chain a (fun _ => (X,(1 : Thread SUtwo a n)))) (base j) (W j)) : ℍ[ℝ])-1) := rfl
  rw [form]
  have chainC : Continuous (fun X : Leaf SUtwo a n => chain a (fun _ : Per n => (X,(1 : Thread SUtwo a n)))) := by
    apply continuous_pi
    intro e
    by_cases eq : e.2 = a
    · simpa only [chain,dif_pos eq,Pi.one_apply] using
        (continuous_const (X := Leaf SUtwo a n) (y := (1:SUtwo.El)))
    · simpa only [chain,dif_neg eq] using
        (continuous_apply (drop a e.1,(⟨e.2,eq⟩ : Flat a)) :
          Continuous (fun X : Leaf SUtwo a n => X (drop a e.1,⟨e.2,eq⟩)))
  apply continuous_pi
  intro j
  exact ((liftC.comp ((continuous_travel (G := SUtwo) _ _).comp chainC)).sub
    continuous_const).const_smul (Real.sqrt β)

set_option maxHeartbeats 1600000 in
/-- The Wilson second pigeonhole of `LongLoops.loops_exist`. Blocks of
actual cut dates give two recurring pairs of the closed return family
with one common date gap, on one event of the original stationary law. -/
theorem wilson_return_family_two_pairs_same_gap {J : Type*} [Fintype J]
    (L : ℕ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧
      ∀ {n : Side} (_hn : 2 ≤ n.val) {β : ℝ} (_hβ : 1 ≤ β)
        (base : J → Site n) (W : J → Walk)
        (_len : ∀ j, (W j).length ≤ L)
        (_closed : ∀ j d, signedAxisDisplacement (W j) d = 0)
        {N : ℕ} (cuts : Fin (4*M) → Fin M → Fin N),
      let read := fun b i (w : PairedHistory N a n) =>
        let node := Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2
        scaledClosedReturnRead β base W ((node (cuts b i).castSucc).1)
      ∃ (b₁ b₂ : Fin (4*M)) (i₁ j₁ i₂ j₂ : Fin M), b₁ < b₂ ∧ i₁ < j₁ ∧ i₂ < j₂ ∧
        j₁.val - i₁.val = j₂.val - i₂.val ∧
        1/(4*(((4*M)^2*M^4 : ℕ):ℝ)) ≤ (wilsonStationaryPairPathLaw β N).real
          {w | dist (read b₁ i₁ w) (read b₁ j₁ w) < ε ∧ dist (read b₂ i₂ w) (read b₂ j₂ w) < ε} := by
  obtain ⟨M,M0,recur⟩ := wilson_contractible_return_family_recurrence (a := a) (J := J) L ε0
  refine ⟨M,M0,?_⟩
  intro n hn β hβ base W len closed N cuts read
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) N
  have nodeC (t : Fin (N+1)) : Continuous (fun w : PairedHistory N a n =>
      Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 t) := by
    induction t using Fin.cases with
    | zero => exact continuous_fst
    | succ j => exact (continuous_apply j).comp continuous_snd
  have readC (b : Fin (4*M)) (i : Fin M) : Continuous (read b i) :=
    (scaled_closed_return_read_continuous' β base W).comp (nodeC _).fst
  exact two_occurrence_pairs_same_gap μ M0 read ε
    (fun b i j => measurableSet_lt ((readC b i).dist (readC b j)).measurable measurable_const)
    (fun b => recur hn hβ base W len closed (cuts b))

end

end Foundations.Substitutions.WilsonTick
