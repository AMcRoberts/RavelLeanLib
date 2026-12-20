import Foundations.Substitutions.WilsonTick.RavelCovariantInverse

/-! # Eliminating parallel colors by independent holonomy constraints -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
open scoped Pointwise InnerProductSpace
noncomputable section

section Colors
open YM.UVNext.FreeStress
open scoped Matrix.Norms.Frobenius

variable {G : YM.Gauge}

theorem colorAction_continuous (G : YM.Gauge) :
    Continuous (fun p : G.El × G.Color => G.adjoint p.1 p.2) := by
  have cm := G.colorMat.continuous_of_finiteDimensional
  have cp := G.projectColor.continuous_of_finiteDimensional
  exact cp.comp (((G.continuous_mat.comp continuous_fst).mul (cm.comp continuous_snd)).mul
    (G.continuous_mat.comp continuous_fst).star)

private theorem fixed_ad_zero {v : G.Color}
    (near : {u : G.El | G.adjoint u v = v} ∈ 𝓝 (1 : G.El)) (x : G.Color) :
    G.ad x v = 0 := by
    have c : Continuous (fun t : ℝ => G.lieExp (t • x)) :=
      G.lieExp_cont.comp (continuous_id.smul continuous_const)
    have one : G.lieExp 0 = 1 := G.mat_injective (by simp)
    have ct : Tendsto (fun t : ℝ => G.lieExp (t • x)) (𝓝 0) (𝓝 1) := by
      simpa only [zero_smul,one] using c.tendsto 0
    have eq : (fun t : ℝ => G.adjoint (G.lieExp (t • x)) v) =ᶠ[𝓝 0] fun _ => v :=
      ct.eventually (show ∀ᶠ u : G.El in 𝓝 1, G.adjoint u v = v from near)
    exact (adjoint_derivative x v).unique ((hasDerivAt_const (0:ℝ) v).congr_of_eventuallyEq eq)

theorem central_zero (hg : G.Simple) {v : G.Color} (comm : ∀ x, G.ad x v = 0) :
    v = 0 := by
  have z : (innerSL ℝ v).toLinearMap = 0 := by
    apply LinearMap.ext_on (s := {w : G.Color | ∃ x y, G.ad x y = w}) (generates_color hg)
    rintro _ ⟨x,y,rfl⟩
    change inner ℝ v (G.ad x y) = 0
    rw [real_inner_comm,YM.Gauge.ad_skew,comm,inner_zero_right,neg_zero]
  exact inner_self_eq_zero.mp (show inner ℝ v v = 0 from DFunLike.congr_fun z v)

end Colors

section Action
variable {K E : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [SecondCountableTopology K] [FiniteDimensional ℝ E] in
private theorem action_fixed_null (act : K → E →ₗ[ℝ] E)
    (cont : Continuous (fun p : K × E => act p.1 p.2))
    (mul : ∀ a b v, act (a*b) v = act a (act b v))
    (unit : ∀ v, act 1 v = v)
    (triv : ∀ v, {u : K | act u v = v} ∈ 𝓝 (1 : K) → v = 0) (ν : Measure K) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] {v : E} (hv : v ≠ 0) :
    ν {u : K | act u v = v} = 0 := by
  let S := {u : K | act u v = v}
  have hc : Continuous (fun u : K => act u v) :=
    cont.comp (continuous_id.prodMk continuous_const)
  have hm : MeasurableSet S := (isClosed_eq hc continuous_const).measurableSet
  by_contra h
  have hpos : 0 < ν S := pos_iff_ne_zero.mpr h
  have near : S ∈ 𝓝 (1 : K) := by
    apply Filter.mem_of_superset
      (Measure.div_mem_nhds_one_of_haar_pos_ne_top ν S hm hpos (measure_ne_top _ _))
    rintro _ ⟨a,ha,b,hb,rfl⟩
    change act a v = v at ha
    change act b v = v at hb
    have hbi : act b⁻¹ v = v := by
      have e := mul b⁻¹ b v
      rw [hb,inv_mul_cancel,unit] at e
      exact e.symm
    change act (a / b) v = v
    rw [div_eq_mul_inv,mul,hbi,ha]
  exact hv (triv v near)

def commonFixed (act : K → E →ₗ[ℝ] E) {n : ℕ} (V : Submodule ℝ E) (u : Fin n → K) : Prop :=
  ∃ v ∈ V, ‖v‖ = 1 ∧ ∀ i, act (u i) v = v

omit [Group K] [IsTopologicalGroup K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] in
theorem commonFixed_closed (act : K → E →ₗ[ℝ] E)
    (cont : Continuous (fun p : K × E => act p.1 p.2)) (n : ℕ) (V : Submodule ℝ E) :
    IsClosed {u : Fin n → K | commonFixed act V u} := by
  let B := {p : (Fin n → K) × E | p.2 ∈ V ∧ ‖p.2‖ = 1 ∧
    ∀ i, act (p.1 i) p.2 = p.2}
  have compact : IsCompact B := by
    have base : IsCompact ((Set.univ : Set (Fin n → K)) ×ˢ Metric.sphere (0 : E) 1) :=
      isCompact_univ.prod (isCompact_sphere _ _)
    apply base.of_isClosed_subset
    · apply IsClosed.inter (V.closed_of_finiteDimensional.preimage continuous_snd)
      apply IsClosed.inter (isClosed_eq continuous_snd.norm continuous_const)
      change IsClosed {p : (Fin n → K) × E | ∀ i, act (p.1 i) p.2 = p.2}
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro i
      have c : Continuous (fun p : (Fin n → K) × E => act (p.1 i) p.2) :=
        cont.comp (show Continuous (fun p : (Fin n → K) × E => (p.1 i,p.2)) by fun_prop)
      exact isClosed_eq c continuous_snd
    · exact fun p hp => ⟨trivial,by rw [Metric.mem_sphere,dist_zero_right]; exact hp.2.1⟩
  have eq : {u : Fin n → K | commonFixed act V u} = Prod.fst '' B := by
    ext u
    constructor
    · rintro ⟨v,hv,h1,fix⟩
      exact ⟨(u,v),⟨hv,h1,fix⟩,rfl⟩
    · rintro ⟨⟨w,v⟩,h,rfl⟩
      exact ⟨v,h⟩
  rw [eq]
  exact (compact.image continuous_fst).isClosed


omit [Group K] [IsTopologicalGroup K] in
theorem independent_no_fixed (act : K → E →ₗ[ℝ] E)
    (cont : Continuous (fun p : K × E => act p.1 p.2))
    (ν : Measure K) [IsProbabilityMeasure ν]
    (null : ∀ v : E, v ≠ 0 → ν {u | act u v = v} = 0)
    (n : ℕ) (V : Submodule ℝ E) (dim : Module.finrank ℝ V ≤ n) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin n => ν), ¬ commonFixed act V u := by
  induction n generalizing V with
  | zero =>
    have e := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero dim)
    refine Eventually.of_forall fun u => ?_
    rintro ⟨v,hv,h1,_⟩
    rw [e,Submodule.mem_bot] at hv
    simp [hv] at h1
  | succ n ih =>
    let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => K) 0
    let μ := Measure.pi fun _ : Fin n => ν
    have mp : MeasurePreserving split (Measure.pi fun _ : Fin (n+1) => ν) (ν.prod μ) :=
      measurePreserving_piFinSuccAbove (fun _ => ν) 0
    have good : MeasurableSet {u : Fin (n+1) → K | ¬commonFixed act V u} :=
      (commonFixed_closed act cont _ V).measurableSet.compl
    have drop : ∀ᵐ a ∂ν, Module.finrank ℝ ↥(V ⊓ LinearMap.ker (act a - LinearMap.id)) ≤ n := by
      by_cases hv : V = ⊥
      · refine Eventually.of_forall fun a => ?_
        rw [hv,bot_inf_eq,finrank_bot]
        exact Nat.zero_le _
      obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
      have avoid : ∀ᵐ a ∂ν, act a v ≠ v := by
        rw [ae_iff]
        simpa only [not_not] using null v hn
      filter_upwards [avoid] with a ha
      have lt : V ⊓ LinearMap.ker (act a - LinearMap.id) < V := by
        refine lt_of_le_not_ge inf_le_left fun h => ha ?_
        have eq := LinearMap.mem_ker.mp (show v ∈ LinearMap.ker (act a - LinearMap.id)
          from (Submodule.mem_inf.mp (h hv)).2)
        exact sub_eq_zero.mp eq
      exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt lt).trans_le dim)
    have result : ∀ᵐ z ∂ν.prod μ, ¬ commonFixed act V (split.symm z) := by
      apply (Measure.ae_prod_iff_ae_ae (split.symm.measurable good)).mpr
      filter_upwards [drop] with a ha
      filter_upwards [ih _ ha] with u hu
      rintro ⟨v,hv,h1,hfix⟩
      apply hu
      have hsplit : split (split.symm (a,u)) = (a,u) := split.apply_symm_apply _
      have h0 : split.symm (a,u) 0 = a := congrArg Prod.fst hsplit
      have he : ∀ i : Fin n, split.symm (a,u) ((0 : Fin (n+1)).succAbove i) = u i :=
        fun i => congrFun (congrArg Prod.snd hsplit) i
      refine ⟨v,Submodule.mem_inf.mpr ⟨hv,LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_)⟩,h1,?_⟩
      · change act a v = v
        exact h0 ▸ hfix 0
      · intro i
        have h := hfix ((0 : Fin (n+1)).succAbove i)
        rw [he] at h
        exact h
    have inv := mp.symm
    rw [← inv.map_eq]
    exact (ae_map_iff inv.measurable.aemeasurable good).mpr result

end Action

theorem color_fixed_null {G : YM.Gauge} (hg : G.Simple) (ν : Measure G.El) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] {v : G.Color} (hv : v ≠ 0) :
    ν {u : G.El | G.adjoint u v = v} = 0 :=
  action_fixed_null G.adjoint (colorAction_continuous G) G.adjoint_mul G.adjoint_one
    (fun _ h => central_zero hg (fixed_ad_zero h)) ν hv



section Resampling
variable {K E I : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]

/-- Conditional on the background, each selected holonomy uses its own
independent left multiplier, with arbitrary fixed left and right factors. -/
theorem resampled_no_fixed (act : K → E →ₗ[ℝ] E)
    (cont : Continuous (fun p : K × E => act p.1 p.2))
    (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (null : ∀ v : E, v ≠ 0 → ν {u | act u v = v} = 0)
    (n : ℕ) (dim : Module.finrank ℝ E ≤ n)
    (read : (I → K) → Fin n → K) (hr : Continuous read)
    (edit : (Fin n → K) → I → K) (he : Continuous edit)
    (factor : ∀ U : I → K, ∃ a b : Fin n → K, ∀ z j,
      read (fun i => edit z i * U i) j = a j * z j * b j) :
    ∀ᵐ U ∂(Measure.pi fun _ : I => ν), ¬ commonFixed act ⊤ (read U) := by
  let μ := Measure.pi fun _ : I => ν
  let ρ := Measure.pi fun _ : Fin n => ν
  let change (p : (I → K) × (Fin n → K)) := fun i => edit p.2 i * p.1 i
  have hc : Continuous change := continuous_pi fun i =>
    (((continuous_apply i).comp he).comp continuous_snd).mul ((continuous_apply i).comp continuous_fst)
  have good : MeasurableSet {u : Fin n → K | ¬commonFixed act ⊤ u} :=
    (commonFixed_closed act cont _ ⊤).measurableSet.compl
  have base := independent_no_fixed act cont ν null n ⊤ (by simpa using dim)
  have ae : ∀ᵐ p ∂μ.prod ρ, ¬commonFixed act ⊤ (read (change p)) := by
    apply (Measure.ae_prod_iff_ae_ae ((hr.comp hc).measurable good)).mpr
    refine Eventually.of_forall fun U => ?_
    obtain ⟨a,b,eq⟩ := factor U
    have mp : MeasurePreserving (fun z : Fin n → K => fun j => a j * z j * b j) ρ ρ :=
      measurePreserving_pi (fun _ : Fin n => ν) (fun _ => ν) (f := fun j x => a j * x * b j)
        fun j => (measurePreserving_mul_right ν (b j)).comp (measurePreserving_mul_left ν (a j))
    filter_upwards [mp.quasiMeasurePreserving.ae base] with z hz
    change ¬ commonFixed act ⊤ (read (fun i => edit z i * U i))
    rw [funext (eq z)]
    exact hz
  have reverse : ∀ᵐ p ∂ρ.prod μ, ¬commonFixed act ⊤ (read (change (Prod.swap p))) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae ae
  obtain ⟨z,hz⟩ := (Measure.ae_ae_of_ae_prod reverse).exists
  have mp : MeasurePreserving (fun U : I → K => fun i => edit z i * U i) μ μ :=
    measurePreserving_pi (fun _ : I => ν) (fun _ => ν) (f := fun i x => edit z i * x)
      fun i => measurePreserving_mul_left ν (edit z i)
  have goal : ∀ᵐ U ∂μ.map (fun U : I → K => fun i => edit z i * U i),
      ¬commonFixed act ⊤ (read U) :=
    (ae_map_iff mp.measurable.aemeasurable (hr.measurable good)).mpr hz
  rw [mp.map_eq] at goal
  exact goal

end Resampling

section Loops
variable {g : GaugeGroup} {l : ℕ+}

/-- Transport along the temporal axis from the origin. -/
def spineTransport (U : Configuration g l) (j : ℕ) :=
  orderedTransport U 0 (List.replicate j timeAxis)

def spineHolonomies (U : Configuration g l) (j : Fin l.val) : g.image :=
  let T := spineTransport U j.val
  T * plaquette U (tsite l j.val) 0 timeAxis * T⁻¹

def spineEdit (z : Fin l.val → g.image) (e : Site l × Axis) : g.image :=
  if e.2 = timeAxis ∧ e.1 0 = 1 then z ⟨siteTime e.1,siteTime_lt _⟩ else 1

theorem spineEdit_continuous :
    Continuous (spineEdit (l := l) (g := g)) := by
  apply continuous_pi
  intro e
  unfold spineEdit
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem spineHolonomies_continuous :
    Continuous (spineHolonomies (l := l) (g := g)) := by
  have ct (p : List Axis) (x : Site l) :
      Continuous (fun U : Configuration g l => orderedTransport U x p) := by
    induction p generalizing x with
    | nil => exact continuous_const
    | cons i p ih => exact (continuous_apply _).mul (ih _)
  apply continuous_pi
  intro j
  have c : Continuous (fun U : Configuration g l => spineTransport U j.val) := ct _ _
  exact (c.mul (plaquette_continuous _ _ _)).mul c.inv

theorem spine_factor (hl : 2 ≤ l.val) (U : Configuration g l) :
    ∃ a b : Fin l.val → g.image, ∀ z j,
      spineHolonomies (fun i => spineEdit z i * U i) j = a j * z j * b j := by
  have : Fact (1 < l.val) := ⟨hl⟩
  have ne : (0 : Axis) ≠ timeAxis := by decide
  let X (j : Fin l.val) := tsite l j.val
  let T (j : Fin l.val) := spineTransport U j.val
  refine ⟨fun j => T j * U (X j,0), fun j =>
    U (X j + Pi.single (0 : Axis) 1,timeAxis) *
      ((U (X j + Pi.single timeAxis 1,0))⁻¹ * (U (X j,timeAxis))⁻¹) * (T j)⁻¹, ?_⟩
  intro z j
  let W : Configuration g l := fun i => spineEdit z i * U i
  have fixed (m : ℕ) (x : Site l) (h : x 0 = 0) :
      orderedTransport W x (List.replicate m timeAxis) =
      orderedTransport U x (List.replicate m timeAxis) := by
    induction m generalizing x with
    | zero => rfl
    | succ m ih =>
      have hs : (x + Pi.single timeAxis 1 : Site l) 0 = 0 := by simp [h,ne]
      rw [List.replicate_succ,orderedTransport,orderedTransport,ih _ hs]
      simp [W,spineEdit,h]
  have a : spineTransport W j.val = T j := fixed j.val 0 rfl
  have space (x : Site l) : W (x,0) = U (x,0) := by simp [W,spineEdit,ne]
  have at0 : X j 0 = 0 := by simp [X,tsite,ne]
  have main : W (X j,timeAxis) = U (X j,timeAxis) := by simp [W,spineEdit,at0]
  have side : W (X j + Pi.single (0 : Axis) 1,timeAxis) =
      z j * U (X j + Pi.single (0 : Axis) 1,timeAxis) := by
    have idx : (⟨siteTime (X j + Pi.single (0 : Axis) 1),siteTime_lt _⟩ : Fin l.val) = j := by
      apply Fin.ext
      exact (siteTime_add_space (X j) ne).trans (siteTime_tsite j.isLt)
    simp [W,spineEdit,at0,idx]
  change spineTransport W j.val * plaquette W (X j) 0 timeAxis * (spineTransport W j.val)⁻¹ = _
  rw [a,plaquette,space,space,side,main]
  group

theorem no_spine_fixed (hg : g.IsSimple) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] (β : ℝ) (hl : 2 ≤ l.val) (dim : Module.finrank ℝ g.lieAlgebra ≤ l.val) :
    ∀ᵐ U ∂wilsonLaw g l β haar, ¬ commonFixed (gaugeCore g).adjoint ⊤ (spineHolonomies U) := by
  have := compact_haar_rightInvariant haar
  let G := gaugeCore g
  have d : Module.finrank ℝ G.Color ≤ l.val := by
    have e : Module.finrank ℝ G.Color = Module.finrank ℝ G.lie := G.colorIso.finrank_eq
    rw [e,show G.lie = g.lieAlgebra from gaugeCore_lie g]
    exact dim
  have : IsTopologicalGroup g.image := by infer_instance
  let act : g.image → G.Color →ₗ[ℝ] G.Color := fun u => G.adjoint u
  have hc : Continuous (fun p : g.image × G.Color => act p.1 p.2) := colorAction_continuous G
  have prior : ∀ᵐ U ∂(Measure.pi fun _ : Site l × Axis => haar),
      ¬ commonFixed G.adjoint ⊤ (spineHolonomies U) :=
    resampled_no_fixed (K := g.image) (I := Site l × Axis) (E := G.Color) act hc haar
      (fun v hv => @color_fixed_null (gaugeCore g) (gaugeCore_simple hg) haar
        (inferInstanceAs (IsProbabilityMeasure haar)) (inferInstanceAs haar.IsHaarMeasure) v hv)
      l.val d spineHolonomies spineHolonomies_continuous spineEdit spineEdit_continuous (spine_factor hl)
  exact (withDensity_absolutelyContinuous _ _).ae_le prior


private theorem transport_parallel (U : Configuration g l) (F : ColorField g l)
    (hf : ∀ i, covForward U i F = 0) (x : Site l) (p : List Axis) :
    (gaugeCore g).adjoint (orderedTransport U x p) (F (x + pathOffset l p)) = F x := by
  let G := gaugeCore g
  induction p generalizing x with
  | nil =>
    have eq : x + pathOffset l [] = x := by simp [pathOffset]
    rw [eq]
    exact G.adjoint_one _
  | cons i p ih =>
    have eq : x + pathOffset l (i::p) = x + Pi.single i 1 + pathOffset l p := by
      rw [add_assoc]; rfl
    rw [eq,orderedTransport]
    have step : G.adjoint (U (x,i)) (F (x+Pi.single i 1)) = F x :=
      sub_eq_zero.mp (congrFun (hf i) x)
    exact (G.adjoint_mul (U (x,i)) (orderedTransport U (x + Pi.single i 1) p) _).trans
      ((congrArg (G.adjoint (U (x,i))) (ih (x+Pi.single i 1))).trans step)

private theorem loop_action {K V : Type} [Group K] (act : K → V → V)
    (mul : ∀ a b v, act (a*b) v = act a (act b v)) (one : ∀ v, act 1 v = v)
    (a b c d T : K) (v p q r s : V)
    (ha : act a p = v) (hb : act b q = p) (hc : act c q = r) (hd : act d r = v)
    (ht : act T v = s) : act (T * (a*(b*(c⁻¹*d⁻¹))) * T⁻¹) s = s := by
  have inv (u : K) (x y : V) (h : act u x = y) : act u⁻¹ y = x := by
    rw [← h,← mul,inv_mul_cancel,one]
  rw [mul,inv T v s ht,mul,mul,mul,mul,inv d r v hd,inv c q r hc,hb,ha,ht]

private theorem parallel_loop (U : Configuration g l) (F : ColorField g l)
    (hf : ∀ i, covForward U i F = 0) (j : Fin l.val) :
    (gaugeCore g).adjoint (spineHolonomies U j) (F 0) = F 0 := by
  let G := gaugeCore g
  let x := tsite l j.val
  let T := spineTransport U j.val
  have step (y : Site l) (i : Axis) : G.adjoint (U (y,i)) (F (y+Pi.single i 1)) = F y :=
    sub_eq_zero.mp (congrFun (hf i) y)
  have start : G.adjoint T (F x) = F 0 := by
    have ep (n : ℕ) : pathOffset l (List.replicate n timeAxis) = tsite l n := by
      induction n with
      | zero => simp [pathOffset,tsite]
      | succ n ih =>
        rw [List.replicate_succ]
        change (Pi.single timeAxis 1 : Site l) + pathOffset l (List.replicate n timeAxis) = _
        rw [ih,tsite,tsite,← Pi.single_add,Nat.cast_succ,add_comm]
    have tr := transport_parallel U F hf 0 (List.replicate j.val timeAxis)
    rw [ep,zero_add] at tr
    exact tr
  have hc := step (x + Pi.single timeAxis 1) 0
  rw [add_right_comm x (Pi.single timeAxis 1) (Pi.single (0:Axis) 1)] at hc
  exact loop_action (K := g.image) (V := WilsonColor g)
    (fun a v => G.adjoint a v) (fun a b v => G.adjoint_mul a b v) G.adjoint_one
    (U (x,0)) (U (x + Pi.single (0:Axis) 1,timeAxis)) (U (x + Pi.single timeAxis 1,0))
    (U (x,timeAxis)) T (F x) _ _ _ (F 0) (step x 0) (step _ timeAxis) hc (step x timeAxis) start

/-- On the original Wilson law at every coupling, the kernel of the
covariant gradient vanishes almost surely once the time column supplies
at least as many independent plaquettes as there are colors. -/
theorem parallel_sector_zero (hg : g.IsSimple) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] (β : ℝ) (hl : 2 ≤ l.val) (dim : Module.finrank ℝ g.lieAlgebra ≤ l.val) :
    ∀ᵐ U ∂wilsonLaw g l β haar, LinearMap.ker (colorGradient U) = ⊥ := by
  filter_upwards [no_spine_fixed hg haar β hl dim] with U h
  apply le_bot_iff.mp
  intro F hF
  have hf (i) : covForward U i F.ofLp = 0 :=
    congrArg (fun J : CurrentL2 g l => (J i).ofLp) (LinearMap.mem_ker.mp hF)
  have hz : F.ofLp 0 = 0 := by
    by_contra ne
    apply h
    refine ⟨‖F.ofLp 0‖⁻¹ • F.ofLp 0,Submodule.mem_top,?_,fun j => ?_⟩
    · rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
    · rw [map_smul,parallel_loop U F.ofLp hf j]
  rw [Submodule.mem_bot]
  apply WithLp.ofLp_injective
  funext x
  have ht := transport_parallel U F.ofLp hf 0 (rootPath x)
  rw [rootPath_offset,zero_add,hz] at ht
  have he := congrArg norm ht
  erw [YM.Gauge.norm_adjoint,norm_zero] at he
  exact norm_eq_zero.mp he

theorem wilson_green_curvature_ae (hg : g.IsSimple) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (β : ℝ)
    (hl : 2 ≤ l.val) (dim : Module.finrank ℝ g.lieAlgebra ≤ l.val) :
    ∀ᵐ U ∂wilsonLaw g l β haar, ∀ i j,
      (WithLp.toLp 2 (faceField U i j) : ColorL2 g l) =
        -(colorGreen U (forceSource U i j) +
          colorGreen U (colorDivergence U (curlCurrent U i j)) +
          colorGreen U (commutatorSource U i j)) := by
  filter_upwards [parallel_sector_zero hg haar β hl dim] with U h i j
  have e := green_curvature U i j
  simp only [h,Submodule.starProjection_bot,zero_apply,zero_sub] at e
  exact e


/-- Every public Wilson family eventually has a trivial parallel sector
simultaneously in the sense of a single mesh threshold for every volume. -/
theorem wilson_parallel_eventually (hg : g.IsSimple) (C : WilsonFamily g) :
    ∀ᶠ N in atTop, ∀ p, let L := C.period p * C.denominator N
      ∀ᵐ U ∂wilsonLaw g L (C.beta N p) C.haar, LinearMap.ker (colorGradient U) = ⊥ := by
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  filter_upwards [C.denominatorStrict.tendsto_atTop.eventually_ge_atTop
    (max 2 (Module.finrank ℝ g.lieAlgebra))] with N hn p L
  have le : (C.denominator N).val ≤ L.val :=
    le_mul_of_one_le_left (Nat.zero_le _) (C.period p).pos
  exact parallel_sector_zero hg C.haar (C.beta N p) ((le_max_left _ _).trans (hn.trans le))
    ((le_max_right _ _).trans (hn.trans le))

end Loops

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.color_fixed_null

#print axioms Foundations.Substitutions.WilsonTick.independent_no_fixed

#print axioms Foundations.Substitutions.WilsonTick.no_spine_fixed

#print axioms Foundations.Substitutions.WilsonTick.parallel_sector_zero
#print axioms Foundations.Substitutions.WilsonTick.wilson_green_curvature_ae

#print axioms Foundations.Substitutions.WilsonTick.wilson_parallel_eventually
