import research.CausalCylinderSourceUltraviolet

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull
open MeasureTheory Filter Topology YangMills
open scoped Classical InnerProductSpace
noncomputable section

section Minimizer
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (K : ℕ → Set V) (cl : ∀ n, IsClosed (K n)) (cv : ∀ n, Convex ℝ (K n))
    (down : Antitone K) (x : V) (present : ∀ n, x ∈ K n)

theorem nearest {S : Set V} (cl : IsClosed S) (cv : Convex ℝ S) (ne : S.Nonempty) :
    ∃ v ∈ S, ∀ w ∈ S, dist w v ^ 2 + ‖v‖^2 ≤ ‖w‖^2 := by
  obtain ⟨v,hv,h⟩ := exists_norm_eq_iInf_of_complete_convex ne cl.isComplete cv 0
  refine ⟨v,hv,fun w hw => ?_⟩
  have le := (norm_eq_iInf_iff_real_inner_le_zero cv hv).mp h w hw
  rw [zero_sub,inner_neg_left,neg_nonpos] at le
  have eq : ‖w‖^2 = ‖v‖^2 + 2 * ⟪v,w-v⟫_ℝ + ‖w-v‖^2 := by
    rw [← norm_add_sq_real,add_sub_cancel]
  rw [dist_eq_norm,eq,add_comm]
  exact add_le_add_left (le_add_of_nonneg_right (mul_nonneg zero_le_two le)) _

include cl cv down present in
theorem nested :
    ∃ p : V, (∀ n, p ∈ K n) ∧ ∀ ε : ℝ, 0 < ε →
      ∃ n, ∀ w ∈ K n, ‖w‖ = ‖p‖ → dist w p < ε := by
  choose v inside best using fun n => nearest (cl n) (cv n) ⟨x,present n⟩
  let q (n : ℕ) := ‖v n‖^2
  have mono : Monotone q := by
    intro m n le
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (best m _ (down le (inside n)))
  have bound : BddAbove (Set.range q) := by
    refine ⟨‖x‖^2,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (best n _ (present n))
  let M := ⨆ n, q n
  have lim : Tendsto q atTop (𝓝 M) := tendsto_atTop_ciSup mono bound
  have near (ε : ℝ) (ep : 0 < ε) : ∃ n, ∀ w ∈ K n, ‖w‖^2 ≤ M → dist w (v n) < ε := by
    obtain ⟨n,h⟩ := (lim.eventually (lt_mem_nhds (sub_lt_self M (sq_pos_of_pos ep)))).exists
    refine ⟨n,fun w hw le => (sq_lt_sq₀ dist_nonneg ep.le).mp ?_⟩
    exact ((le_sub_iff_add_le).mpr ((best n w hw).trans le)).trans_lt (sub_lt_comm.mp h)
  have cauchy : CauchySeq v := by
    refine Metric.cauchySeq_iff'.mpr fun ε ep => ?_
    obtain ⟨n,h⟩ := near ε ep
    exact ⟨n,fun m le => h _ (down le (inside m)) (le_ciSup bound m)⟩
  obtain ⟨p,t⟩ := cauchySeq_tendsto_of_complete cauchy
  have mem (n : ℕ) : p ∈ K n :=
    (cl n).mem_of_tendsto t ((eventually_ge_atTop n).mono fun m le => down le (inside m))
  have size : ‖p‖^2 = M := tendsto_nhds_unique (t.norm.pow 2) lim
  refine ⟨p,mem,fun ε ep => ?_⟩
  obtain ⟨n,h⟩ := near _ (half_pos ep)
  refine ⟨n,fun w hw e => (dist_triangle w (v n) p).trans_lt ?_⟩
  rw [dist_comm (v n) p]
  exact (add_lt_add (h w hw (by rw [e,size])) (h p (mem n) size.le)).trans_eq (add_halves ε)
end Minimizer

section Extend
variable {X V : Type} [MetricSpace V] [CompleteSpace V]
theorem lift (d : X → Spacetime) (dense : DenseRange d) (f : X → V)
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ x y, dist (d x) (d y) < δ → dist (f x) (f y) < ε) :
    ∃ F : Spacetime → V, Continuous F ∧ ∀ x, F (d x) = f x := by
  choose a ha using (fun z : Set.range d => z.property)
  have c : UniformContinuous (f ∘ a) := by
    refine Metric.uniformContinuous_iff.mpr fun ε ep => ?_
    obtain ⟨δ,dp,test⟩ := h ε ep
    refine ⟨δ,dp,fun x y eq => test _ _ ?_⟩
    rwa [ha,ha]
  refine ⟨dense.extend (f ∘ a),(dense.uniformContinuous_extend c).continuous,fun x => ?_⟩
  let z : Set.range d := ⟨d x,Set.mem_range_self _⟩
  refine (dense.extend_of_ind c z).trans ?_
  apply eq_of_dist_eq_zero
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_lt_add
  intro ε ep
  obtain ⟨δ,dp,test⟩ := h ε ep
  rw [zero_add]
  exact test _ _ (by rw [ha];exact (dist_self _).trans_lt dp)
end Extend

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (G : GridAction V)
local instance realSpace : InnerProductSpace ℝ V := InnerProductSpace.complexToReal

def rad (n : ℕ) := 1 / ((n:ℝ)+1)
theorem positive (n : ℕ) : 0 < rad n := by unfold rad; positivity
theorem small (r : ℝ) (rp : 0 < r) : ∃ n, rad n < r :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds rp)).exists

def patch (x : V) (n : ℕ) := closure (convexHull ℝ
  {z | ∃ a t, ‖event a t‖ < rad n ∧ G.op a t x = z})

theorem event_zero : event 0 0 = 0 := by simp [Energy.axisTime]

omit [CompleteSpace V] in
theorem patch_mono (x : V) : Antitone (patch G x) := by
  intro m n h
  apply closure_mono
  apply convexHull_mono
  rintro z ⟨a,t,close,eq⟩
  exact ⟨a,t,close.trans_le (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _)),eq⟩

omit [CompleteSpace V] in
theorem patch_contains (x : V) (n : ℕ) : x ∈ patch G x n :=
  subset_closure (subset_convexHull ℝ _ ⟨0,0,by rw [event_zero,norm_zero]; exact positive n,G.zero x⟩)

omit [CompleteSpace V] in
theorem local_image (x y : V) (mem : ∀ n, y ∈ patch G x n) (n : ℕ)
    (a : Moves) (t : ℝ) (hit : ‖event a t‖ < rad n) :
    G.op a t y ∈ patch G x n := by
  obtain ⟨m,hm⟩ := small _ (sub_pos.mpr hit)
  have cl : IsClosed ((G.op a t) ⁻¹' patch G x n) :=
    isClosed_closure.preimage (G.op a t).continuous
  have cv : Convex ℝ ((G.op a t) ⁻¹' patch G x n) :=
    (convex_convexHull ℝ _).closure.linear_preimage
      ((G.op a t).toLinearEquiv.toLinearMap.restrictScalars ℝ)
  suffices patch G x m ⊆ (G.op a t) ⁻¹' patch G x n from this (mem m)
  refine closure_minimal (convexHull_min ?_ cv) cl
  rintro z ⟨b,s,le,rfl⟩
  apply subset_closure
  refine subset_convexHull ℝ _ ⟨b+a,s+t,?_,(G.add b a s t x).symm⟩
  rw [event_add]
  exact (norm_add_le _ _).trans_lt (lt_sub_iff_add_lt.mp (le.trans hm))

theorem sector_point (x : V) : ∃ y ∈ sector G, ∀ n, y ∈ patch G x n := by
  obtain ⟨y,mem,near⟩ := nested (patch G x) (fun _ => isClosed_closure)
    (fun _ => (convex_convexHull ℝ _).closure) (patch_mono G x) x (patch_contains G x)
  refine ⟨y,(maximal G y).mpr ?_,mem⟩
  obtain ⟨F,ct,ev⟩ := lift _ event_dense (fun z => G.op z.1 z.2 y) (by
    intro ε ep
    obtain ⟨n,good⟩ := near ε ep
    refine ⟨rad n,positive n,?_⟩
    rintro ⟨a,t⟩ ⟨b,s⟩ close
    have diff : event (a-b) (t-s) = event a t - event b s := by
      apply eq_sub_iff_add_eq.mpr
      rw [← event_add,sub_add_cancel,sub_add_cancel]
    have hit : ‖event (a-b) (t-s)‖ < rad n := by rw [diff,← dist_eq_norm];exact close
    have bound := good _ (local_image G x y mem n _ _ hit) ((G.op _ _).norm_map _)
    rwa [← (G.op b s).isometry.dist_eq,G.add,sub_add_cancel,sub_add_cancel] at bound)
  exact ⟨F,ct,fun a t => ev (a,t)⟩

omit [CompleteSpace V] in
theorem local_read (x y : V) (z : ℂ)
    (regular : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ a t, ‖event a t‖ < δ →
      dist ⟪y,G.op a t x⟫_ℂ z < ε) (w : V) (hw : ∀ n, w ∈ patch G x n) :
    ⟪y,w⟫_ℂ = z := by
  apply eq_of_dist_eq_zero
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_lt_add
  intro ε ep
  obtain ⟨δ,dp,h⟩ := regular _ (half_pos ep)
  obtain ⟨n,hn⟩ := small δ dp
  have subset : patch G x n ⊆ (innerSL ℂ y) ⁻¹' Metric.closedBall z (ε/2) := by
    refine closure_minimal (convexHull_min ?_ ((convex_closedBall z _).linear_preimage
      ((innerSL ℂ y).toLinearMap.restrictScalars ℝ)))
      (Metric.isClosed_closedBall.preimage (innerSL ℂ y).continuous)
    rintro _ ⟨a,t,near,rfl⟩
    exact (h a t (near.trans hn)).le
  rw [zero_add]
  exact (show dist ⟪y,w⟫_ℂ z ≤ ε/2 from subset (hw n)).trans_lt (half_lt_self ep)


def place (a : Moves) := fun i => displacement i a
def near := comap place (𝓝 0)

omit [CompleteSpace V] in
theorem spatial_read (strong : ∀ v, Continuous fun t => G.op 0 t v)
    (x y : V) (z : ℂ) (reg : Tendsto (fun a => ⟪y,G.op a 0 x⟫_ℂ) near (𝓝 z)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ a t, ‖event a t‖ < δ →
      dist ⟪y,G.op a t x⟫_ℂ z < ε := by
  let points := fun a : Moves × ℝ => event a.1 a.2
  let F := comap points (𝓝 0)
  have toPoint : Tendsto points F (𝓝 0) := tendsto_comap
  have toPlace : Tendsto Prod.fst F near := by
    apply tendsto_comap_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    have lim := ((PiLp.continuous_apply 2 (fun _ : Axis => ℝ) (Fin.castSucc i)).tendsto 0).comp toPoint
    apply lim.congr
    intro a
    simp only [points,event,Function.comp_apply,place,Fin.snoc_castSucc]
  have toTime : Tendsto Prod.snd F (𝓝 0) := by
    have lim := ((PiLp.continuous_apply 2 (fun _ : Axis => ℝ) (Fin.last 3)).tendsto 0).comp toPoint
    apply lim.congr
    intro a
    simp only [points,event,Function.comp_apply,Fin.snoc_last]
  have phase : Tendsto (fun a : Moves × ℝ => G.op 0 (-a.2) y) F (𝓝 y) := by
    have lim := ((strong y).tendsto _).comp toTime.neg
    rwa [neg_zero,G.zero] at lim
  have err : Tendsto (fun a : Moves × ℝ =>
      ⟪G.op 0 (-a.2) y - y,G.op a.1 0 x⟫_ℂ) F (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have lim := (phase.sub_const y).norm.mul_const ‖x‖
    rw [sub_self,norm_zero,zero_mul] at lim
    exact squeeze_zero (fun _ => norm_nonneg _) (fun a =>
      (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])) lim
  have lim := err.add (reg.comp toPlace)
  rw [zero_add] at lim
  have value : Tendsto (fun a : Moves × ℝ => ⟪y,G.op a.1 a.2 x⟫_ℂ) F (𝓝 z) := by
    refine lim.congr fun a => ?_
    rw [Function.comp_apply,inner_sub_left,sub_add_cancel,← (G.op 0 a.2).inner_map_map,
        G.add,G.add,zero_add,neg_add_cancel,G.zero,add_zero,zero_add]
  intro ε ep
  obtain ⟨S,hs,sub⟩ := (show ∃ S ∈ 𝓝 (0:Spacetime), points ⁻¹' S ⊆
      {a : Moves × ℝ | dist ⟪y,G.op a.1 a.2 x⟫_ℂ z < ε} from
    (Metric.tendsto_nhds.mp value ε ep))
  obtain ⟨δ,dp,ball⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨δ,dp,fun a t h => sub (a := (a,t)) (ball (by rw [Metric.mem_ball,dist_zero_right];exact h))⟩

theorem read_projection (strong : ∀ v, Continuous fun t => G.op 0 t v)
    (x y : V) (z : ℂ) (reg : Tendsto (fun a => ⟪y,G.op a 0 x⟫_ℂ) near (𝓝 z)) :
    ⟪(Source.continuousPart G y),(Source.continuousPart G x)⟫_ℂ = z := by
  obtain ⟨w,hw,mem⟩ := sector_point G x
  have e : (⟨w,hw⟩ : sector G) = Source.continuousPart G x := by
    apply ext_inner_left ℂ
    intro v
    rw [Source.continuousPart,ContinuousLinearMap.adjoint_inner_right]
    apply local_read G x v.val ⟪v.val,x⟫_ℂ _ w mem
    intro ε ep
    have c : Continuous (fun p => ⟪(path G v).val (-p),x⟫_ℂ) :=
      ((path G v).val.continuous.comp continuous_neg).inner continuous_const
    obtain ⟨δ,dp,est⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := 0)) ε ep
    refine ⟨δ,dp,fun a t h => ?_⟩
    have eq : -event a t = event (-a) (-t) := by
      rw [neg_eq_iff_add_eq_zero,← event_add,add_neg_cancel,add_neg_cancel,event_zero]
    have b := est (x := event a t) (by rwa [dist_zero_right])
    rw [eq,neg_zero,path_zero,path_event,← (G.op a t).inner_map_map (G.op (-a) (-t) v.val) x,
      G.add,neg_add_cancel,neg_add_cancel,G.zero] at b
    exact b
  rw [← e,Source.continuousPart,ContinuousLinearMap.adjoint_inner_left]
  exact local_read G x y z (spatial_read G strong x y z reg) w mem

#print axioms read_projection

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull

