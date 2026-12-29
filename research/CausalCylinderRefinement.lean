import research.CausalCylinderChannel

namespace NativePisotInterface.Singular.Past.Wilson.Orbit
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o r : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {d : ℕ}

abbrev UnitRatio := Set.Icc (0:ℝ) 1

/-- Select the mesh at all fixed volumes before the volume order is given. -/
theorem common_mesh (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ b : ℕ → UnitRatio,
      ∀ p, Tendsto (fun j => relative g slope (m (r j)) p) atTop (𝓝 (b p).val) := by
  obtain ⟨_,_,bd⟩ := scale_bounds hg hs
  obtain ⟨_,_,e⟩ := envelope_control hg hs
  have ok : ∀ᶠ j in atTop, ∀ p, relative g slope (m j) p ∈ UnitRatio := by
    filter_upwards [hm.tendsto_atTop.eventually bd,hm.tendsto_atTop.eventually e]
      with j b h p
    have lo := h.2.2.1
    have hi := (b p).2.2.1
    exact ⟨div_nonneg lo.le (lo.trans_le hi).le,(div_le_one (lo.trans_le hi)).mpr hi⟩
  let f : ℕ → ℕ → UnitRatio := fun j p =>
    if h : relative g slope (m j) p ∈ UnitRatio then ⟨_,h⟩ else ⟨0,le_rfl,zero_le_one⟩
  obtain ⟨b,r,hr,lim⟩ := CompactSpace.tendsto_subseq f
  refine ⟨r,hr,b,fun p => ?_⟩
  have c : Continuous (fun z : ℕ → UnitRatio => (z p).val) :=
    continuous_subtype_val.comp (continuous_apply p)
  apply ((c.tendsto b).comp lim).congr'
  filter_upwards [hr.tendsto_atTop.eventually ok] with j hj
  simp only [Function.comp_apply,f,dif_pos (hj p)]

structure RatioLimit (g : GaugeGroup) (slope : ℝ) (m o r : ℕ → ℕ) where
  fixed : ℕ → UnitRatio
  value : UnitRatio
  order : StrictMono r
  mesh : ∀ p, Tendsto (fun j => relative g slope (m (r j)) p) atTop (𝓝 (fixed p).val)
  outer : Tendsto (fun j => (fixed (o j)).val) atTop (𝓝 value.val)

def multiplier (a : Letters d) (u : ℝ) := ∏ i, channel u (a i)

theorem continuous_multiplier (a : Letters d) : Continuous (multiplier a) := by
  apply continuous_finsetProd
  intro i _
  rcases a i with _|(_|b)
  · exact continuous_const
  · exact Complex.continuous_ofReal
  · exact continuous_const

theorem scale_read (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (L : RatioLimit g slope m o r) (a : Letters d)
    {t : WilsonFamily.SeparatedTest d} {H : Points d → ℂ}
    (h : ReadLimit g slope m o (basis ∘ (promote ∘ a)) H t) :
    ReadLimit g slope (m ∘ r) o (basis ∘ a)
      (fun x => multiplier a L.value.val * H x) t := by
  obtain ⟨ig,fit,row,mesh,outer⟩ := h
  simp only [ReadLimit,mul_left_comm (t _) (multiplier a L.value.val),integral_const_mul]
  refine ⟨ig.const_mul _,fit,fun p => multiplier a (L.fixed p).val * row p,?_,?_⟩
  · intro p hp
    have lim := ((continuous_multiplier a).tendsto _).comp (L.mesh p)
    apply (lim.mul ((mesh p hp).comp L.order.tendsto_atTop)).congr'
    filter_upwards [(hm.comp L.order).tendsto_atTop.eventually (factor_smear hg hs a)]
      with j eq
    exact (eq p t).symm
  exact (((continuous_multiplier a).tendsto _).comp L.outer).mul outer


def Canonical (a : Letters d) :=
  ∀ j, a j = none ∨ ∃ u, a j = plaq u

def Active (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (a : Letters d) (t : WilsonFamily.SeparatedTest d) :=
  3 ≤ d ∧ Canonical a ∧ (∃ i, a i = none) ∧ Pinned g slope m o a t ∧
    Visible g slope m o a t ∧ ¬ LocalPieces g slope a t

def CoreControl (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) :=
  ∀ d, ∀ a : Letters d, ∀ t : WilsonFamily.SeparatedTest d,
    Active g slope m o a t →
    WordBudget.ScalarTails g slope m o a t ∧ WordBudget.GroupedBands g slope m o a t

variable (S : Row g slope m o hm F)

theorem canonical_read (hg : g.IsSimple) (hs : 0 < slope)
    (control : CoreControl g slope m o) (a : Letters d) (t : WilsonFamily.SeparatedTest d)
    (can : Canonical a) : ReadLimit g slope m o (basis ∘ a) (S.answers d a) t := by
  apply (S.recover d a).2 t
  have same : promote ∘ a = a := by
    funext j
    rw [Function.comp_apply]
    rcases can j with e|⟨u,e⟩ <;> rw [e] <;> rfl
  have safe (i : Fin d) : promote (a i) ≠ traceLetter := by
    rcases can i with e|⟨u,e⟩ <;> rw [e] <;> simp [promote,plaq,traceLetter]
  by_cases tight : Tight g slope m o a t
  · exact tight_quiet tight
  obtain ⟨candidate,vis⟩ := reduce_failure hg hs hm S.order tight
  rw [same] at candidate vis
  have large : 3 ≤ d := by
    have le := candidate.1
    by_contra! low
    have eq : d = 2 := le_antisymm (Nat.le_of_lt_succ low) le
    subst d
    exact tight (axis_tight hg hs hm S.order a t safe)
  obtain ⟨i,h⟩ := candidate.2.2.1
  have mark : a i = none := h.resolve_right (by
    have e := safe i
    rw [← Function.comp_apply (f := promote) (g := a),same] at e
    exact e)
  have pin := pin_loss hg hs hm S.order tight
  obtain ⟨x,y⟩ := control d a t ⟨large,can,⟨i,mark⟩,pin,vis,
    fun pieces => tight (pieces_tight hg hs hm S.order pieces)⟩
  exact WordBudget.quiet_from_bands hm S.order x y

def scaledAnswers (D : Answers) (u : ℝ) : Answers :=
  fun n a x => multiplier a u * D n (promote ∘ a) x

theorem channel_read (hg : g.IsSimple) (hs : 0 < slope)
    (L : RatioLimit g slope m o r) (control : CoreControl g slope m o)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d) :
    ReadLimit g slope (m ∘ r) o (center ∘ v)
      (Wordwise.extend (centeredAnswers (scaledAnswers S.answers L.value.val)) v) t := by
  let w := center ∘ v
  let D := scaledAnswers S.answers L.value.val
  have part (a : Letters d) :
      Integrable (fun x => t x * (Bands.weight w a * D d a x)) volume ∧
      ∃ row : ℕ → ℂ,
        (∀ p, (family g slope).suitable p t →
          Tendsto (fun j => Bands.weight w a * full g slope (basis ∘ a) t (m (r j)) p)
            atTop (𝓝 (row p))) ∧
        Tendsto (fun l => row (o l)) atTop (𝓝 (∫ x, t x * (Bands.weight w a * D d a x))) := by
    by_cases e : Bands.weight w a = 0
    · refine ⟨by simp [e],fun _ => 0,fun _ _ => ?_,?_⟩ <;> simp [e]
    have can : Canonical (promote ∘ a) := by
      intro j
      have safe := safe_support v a e j
      rw [Function.comp_apply]
      rcases h : a j with _|(_|(_|b))
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact (safe (by rw [h]; rfl)).elim
      exact Or.inr ⟨b,rfl⟩
    obtain ⟨ig,_,row,mesh,vol⟩ := scale_read hg hs hm L a (canonical_read S hg hs control _ t can)
    simp_rw [mul_left_comm (t _) (Bands.weight w a),integral_const_mul]
    exact ⟨ig.const_mul _,fun p => Bands.weight w a * row p,
      fun p hp => (mesh p hp).const_mul _,vol.const_mul _⟩
  rw [← show Wordwise.extend D w = Wordwise.extend (centeredAnswers D) v from
    funext (extend_center D v)]
  choose row mesh vol using fun a => (part a).2
  have fit := (box_eventually (Bands.probe t) S.order).mono
    fun j hp => (box_iff g slope t _).mpr hp
  unfold ReadLimit Wordwise.extend
  simp_rw [Finset.mul_sum]
  refine ⟨integrable_finsetSum _ (fun a _ => (part a).1),fit,fun p => ∑ a, row a p,?_,?_⟩
  · intro p hp
    simp_rw [expand_full hs (center ∘ v)]
    exact tendsto_finsetSum _ fun a _ => mesh a p hp
  rw [integral_finsetSum _ (fun a _ => (part a).1)]
  exact tendsto_finsetSum _ fun a _ => vol a


/-- Promote all scalar insertions together, retaining every plaquette
coefficient. The factor is evaluated before the test is integrated. -/
def promotedToken (v : Token) : Token :=
  match center v with
  | .inl (.inr c) => .inr c
  | w => w

def tokenFactor (u : ℝ) (v : Token) : ℂ :=
  match center v with
  | .inl (.inr _) => u
  | _ => 1

private theorem token_transport (u : ℝ) (v : Token) (b : Letter) :
    tokenFactor u v * coeff (promotedToken v) b =
      ∑ a : Letter, if promote a = b then coeff (center v) a * Orbit.channel u a else 0 := by
  rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_option]
  rcases b with _|(_|(_|b)) <;>
    rcases v with ((w|c)|c) <;> try cases w
  all_goals simp [tokenFactor,promotedToken,center,coeff,traceCoefficient,Orbit.channel,promote,mul_comm]

def wordFactor (v : Fin d → Token) (u : ℝ) := ∏ i, tokenFactor u (v i)

private theorem factor_cont (v : Fin d → Token) : Continuous (wordFactor v) := by
  apply continuous_finsetProd
  intro i _
  unfold tokenFactor
  cases center (v i) with
  | inr => exact continuous_const
  | inl x => cases x with
    | inl => exact continuous_const
    | inr => exact Complex.continuous_ofReal

theorem word_transport (v : Fin d → Token) (u : ℝ) (f : Letters d → ℂ) :
    (∑ a, Bands.weight (center ∘ v) a * (multiplier a u * f (promote ∘ a))) =
      wordFactor v u * ∑ b, Bands.weight (promotedToken ∘ v) b * f b := by
  have key (b : Letters d) : wordFactor v u * Bands.weight (promotedToken ∘ v) b =
      ∑ a : Letters d, if promote ∘ a = b then Bands.weight (center ∘ v) a * multiplier a u else 0 := by
    unfold wordFactor Bands.weight multiplier
    rw [← Finset.prod_mul_distrib]
    simp_rw [Function.comp_apply,token_transport]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : promote ∘ a = b
    · rw [if_pos h,← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => if_pos (congrFun h j)
    rw [if_neg h]
    obtain ⟨j,ne⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg ne)
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc,key,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun b a =>
    (if promote ∘ a = b then Bands.weight (center ∘ v) a * multiplier a u else 0) * f b)]
  simp [ite_mul]

theorem word_smear (hg : g.IsSimple) (hs : 0 < slope)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d) :
    ∀ᶠ N in atTop, ∀ p,
      full g slope (center ∘ v) t N p =
        wordFactor v (relative g slope N p) * full g slope (promotedToken ∘ v) t N p := by
  have all : ∀ᶠ N in atTop, ∀ a : Letters d, ∀ p,
      full g slope (basis ∘ a) t N p = multiplier a (relative g slope N p) *
        full g slope (basis ∘ (promote ∘ a)) t N p :=
    eventually_all.mpr fun a => (factor_smear hg hs a).mono fun _ h p => h p t
  filter_upwards [all] with N h p
  rw [expand_full hs,expand_full hs (promotedToken ∘ v)]
  refine Eq.trans ?_ (word_transport v _ (fun b => full g slope (basis ∘ b) t N p))
  exact Finset.sum_congr rfl fun a _ => congrArg (Bands.weight (center ∘ v) a * ·) (h a p)

theorem selected_convergence (hg : g.IsSimple) (hs : 0 < slope)
    (L : RatioLimit g slope m o r) (ready : S.Wilson) :
    (meshModel g slope (m ∘ r) (hm.comp L.order)).Converges o
      (fun v => Wordwise.extend (centeredAnswers (scaledAnswers S.answers L.value.val)) v) := by
  intro n v t
  obtain ⟨fit,row,mesh,outer⟩ := ready n (promotedToken ∘ v) t
  have eq (x : Points n) :
      Wordwise.extend (centeredAnswers (scaledAnswers S.answers L.value.val)) v x =
      wordFactor v L.value.val * Wordwise.extend S.answers (promotedToken ∘ v) x := by
    refine (extend_center (scaledAnswers S.answers L.value.val) v x).symm.trans ?_
    exact word_transport v L.value.val (fun a => S.answers n a x)
  refine ⟨fit,fun p => wordFactor v (L.fixed p).val * row p,?_,?_⟩
  · intro p hp
    have lim := ((factor_cont v).tendsto _).comp (L.mesh p)
    apply (lim.mul ((mesh p hp).comp L.order.tendsto_atTop)).congr'
    filter_upwards [(hm.comp L.order).tendsto_atTop.eventually (word_smear hg hs v t)] with j h
    exact (h p).symm
  simp_rw [eq,mul_left_comm (t _) (wordFactor v L.value.val),integral_const_mul]
  exact (((factor_cont v).tendsto _).comp L.outer).mul outer

#print axioms word_transport
#print axioms selected_convergence

open Repoint CrossTime

theorem refine_nested (hr : StrictMono r) :
    Tendsto (fun a : ℕ × ℕ => (a.1,r a.2)) CloverSplit.nested CloverSplit.nested := by
  intro s h
  rw [Filter.mem_map,← eventually_mem_set,eventually_curry_iff]
  have pass := eventually_curry_iff.mp (eventually_mem_set.mpr h)
  exact pass.mono fun l hl => hr.tendsto_atTop.eventually hl

set_option maxHeartbeats 700000 in
/-- The ratio mesh and the selected record have the same physical
matrix elements. The fourth moment and all translated live words are
evaluated on that mesh, even if the limiting ratio vanishes. -/
theorem joint_selection (hg : g.IsSimple) (hs : 0 < slope)
    (A : History.Family g slope) (W : Recut.Tables) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ r : ℕ → ℕ, ∃ hr : StrictMono r,
      ∃ F : ℕ → ℝ → ℝ, ∃ row base : ℕ → History.Law, ∃ rows : Bands.Rows,
      WilsonRegularity (meshModel g slope (m ∘ r) (hm.comp hr)) ∧ Mesh g slope m F ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ S : Row g slope m (p ∘ q) hm F,
        ∃ K : Record (allWords (grid g slope) A) W S row base rows,
        ∃ B : Action (grid g slope) A K, ∃ Q : Translation B,
          Nonempty (RatioLimit g slope m (p ∘ q) r) ∧
          (∀ a time c t, ∀ tp : 0 < t, t < 1 →
            Tendsto (fun z : ℕ × ℕ =>
              moment g slope c (m (r z.2)) (p (q z.1)) (oddAddress (m (r z.2)) t))
                CloverSplit.nested
              (𝓝 (c^2 * ‖Q.op a time (includeAt B 0 (traceState B.E.cut (half_pos tp)))‖^2))) ∧
          (∀ i j, liveWord K i → liveWord K j → ∀ a b,
            Tendsto (fun z : ℕ × ℕ =>
              Repoint.cross (shift ((grid g slope).frame a) (A i))
                (shift ((grid g slope).frame b) (A j)) (m (r z.2)) (p (q z.1))) CloverSplit.nested
              (𝓝 (History.decode K.law (Repoint.slot (address g slope a i)+1)
                (Repoint.slot (address g slope b j)+1) : ℂ))) := by
  obtain ⟨m,hm,F,row,base,rows,_,mesh,pick⟩ := translated_selection hg hs A W
  obtain ⟨r,hr,b,fixed⟩ := common_mesh hg hs hm
  refine ⟨m,hm,r,hr,F,row,base,rows,regular_mesh g hs (hm.comp hr),mesh,fun p hp => ?_⟩
  obtain ⟨u,s,hmono,lim⟩ := CompactSpace.tendsto_subseq (fun j => b (p j))
  obtain ⟨q,hq,S,K,B,Q,fourth,live⟩ := pick (p ∘ s) (hp.comp hmono)
  refine ⟨s ∘ q,hmono.comp hq,S,K,B,Q,⟨⟨b,u,hr,fixed,?_⟩⟩,?_,?_⟩
  · exact (continuous_subtype_val.tendsto u).comp (lim.comp hq.tendsto_atTop)
  · intro a time c t tp fit
    have h := (fourth a time c t tp fit).comp (refine_nested hr)
    simp only [Function.comp_def] at h ⊢
    exact h
  intro i j x y a b
  have h := (live i j x y a b).comp (refine_nested hr)
  simp only [Function.comp_def] at h ⊢
  exact h


def Matched {N : ℕ → ℕ} {mono : StrictMono N} (T : Hierarchy (model g slope N mono))
    (D : Answers) :=
  ∀ n (v : Fin n → Bands.Token), ∀ᵐ x : Points n, x ∈ WilsonFamily.separated n →
    (∫ i, T.correlation (some i) (T.project ∘ v) x ∂T.phaseMeasure) = Bands.Wordwise.extend D v x

theorem assembled (S : Row g slope m o hm F) (hg : g.IsSimple) (hs : 0 < slope)
    (L : RatioLimit g slope m o r) (control : S.Wilson ∨ CoreControl g slope m o)
    {T : Hierarchy (model g slope (m ∘ r) (hm.comp L.order))}
    (recon : T.Reconstructed) (phase : PhaseEstimates T)
    (trace : T.TraceTest)
    (matchWords : Matched T (centeredAnswers (scaledAnswers S.answers L.value.val))) :
    (transport T).Properties o := by
  refine ⟨?_,transport_reconstruction recon,
    transport_ope (CloverNative.Assembly.expansion T recon phase),transport_nonfree trace⟩
  have orders : (meshModel g slope (m ∘ r) (hm.comp L.order)).Converges o
      (fun a => Bands.Wordwise.extend (centeredAnswers (scaledAnswers S.answers L.value.val)) a) := by
    rcases control with ready | paid
    · exact selected_convergence S hg hs L ready
    exact fun _ a test => (channel_read S hg hs L paid a test).2
  intro n v t
  obtain ⟨fit,row,mesh,vol⟩ := orders n v t
  refine ⟨fit,row,mesh,?_⟩
  have eq : (∫ x, t x * T.correlation none (T.project ∘ v) x) =
      ∫ x, t x * Bands.Wordwise.extend (centeredAnswers (scaledAnswers S.answers L.value.val)) v x := by
    apply integral_congr_ae
    filter_upwards [matchWords n v] with x h
    by_cases z : t x = 0
    · simp only [z,zero_mul]
    have sep := t.tsupport_subset (subset_tsupport _ z)
    rw [← recon.mixture (T.project ∘ v) x sep,h sep]
  rw [← eq] at vol
  exact vol

#print axioms assembled

theorem refined_finish (hg : g.IsSimple) (hs : 0 < slope)
    (L : RatioLimit g slope m o r) (control : MobileFailure g slope m o → CoreControl g slope m o)
    {c : ℝ} (cal : S.Calibrated c)
    {T : Hierarchy (model g slope (m ∘ r) (hm.comp L.order))}
    (recon : T.Reconstructed) (phase : PhaseEstimates T)
    (ident : Identifies T (centeredAnswers (scaledAnswers S.answers L.value.val)) S.spectrum c) :
    (transport T).Properties o := by
  exact assembled S hg hs L (S.words.imp_right control) recon phase
    (nonfree hg S.pair.spectral recon ident cal.2) ident.mixture

theorem joint_refined
    (input : ∀ g : GaugeGroup, g.IsSimple → ∃ slope : ℝ, 0 < slope ∧
      ∃ A : History.Family g slope, ∃ W : Recut.Tables,
      ∀ {m o r : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
        {S : Row g slope m o hm F} {row base : ℕ → History.Law} {rows : Bands.Rows}
        (K : Record (allWords (grid g slope) A) W S row base rows)
        (B : Action (grid g slope) A K) (_ : Translation B) (L : RatioLimit g slope m o r),
        (MobileFailure g slope m o → CoreControl g slope m o) ∧ CauchySeq (relativeReserve K.law) ∧
        ∀ z ≥ (1:ℝ), Tendsto (relativeReserve K.law) atTop (𝓝 z) →
          ∃ T : Hierarchy (model g slope (m ∘ r) (hm.comp L.order)),
            T.Reconstructed ∧ PhaseEstimates T ∧
            Identifies T (centeredAnswers (scaledAnswers S.answers L.value.val))
              S.spectrum (Real.sqrt (target g * z))) :
    JointExistence := by
  intro g hg
  obtain ⟨s,hs,A,W,inputs⟩ := input g hg
  obtain ⟨m,hm,r,hr,F,row,base,rows,reg,_,pick⟩ := joint_selection hg hs A W
  refine ⟨_,reg,fun p hp => ?_⟩
  obtain ⟨q,hq,S,K,B,Q,⟨L⟩,_⟩ := pick p hp
  obtain ⟨control,stable,build⟩ := inputs K B Q L
  obtain ⟨z,floor,lim,_,cal⟩ := finite_reserve K hg hs stable
  obtain ⟨T,recon,phase,ident⟩ := build z floor lim
  exact ⟨q,hq,transport T,refined_finish S hg hs L control cal recon phase ident⟩

end
end NativePisotInterface.Singular.Past.Wilson.Orbit
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.common_mesh
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.scale_read
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.canonical_read
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.channel_read
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.joint_selection
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.refined_finish
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.joint_refined
