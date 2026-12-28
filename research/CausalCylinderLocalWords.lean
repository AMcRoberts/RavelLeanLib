import research.CausalCylinderFixedVolume

namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {d k p : ℕ} {m o : ℕ → ℕ}

/-- Each fixed box can use its own collection of dominating tests. Every
piece can choose its own anchor and type of cut. -/
def LocalPieces (g : GaugeGroup) (slope : ℝ) (v : Letters d)
    (t : WilsonFamily.SeparatedTest d) :=
  ∀ p, (family g slope).suitable p t →
    ∃ n : ℕ, ∃ u : Fin n → WilsonFamily.SeparatedTest d,
      (∀ x, ‖t x‖ ≤ ∑ j, ‖u j x‖) ∧
      ∀ j, (family g slope).suitable p (u j) ∧
        ∃ i, SingleScale (promote ∘ v) i ∧ CheckBox (promote ∘ v) i p (u j)

theorem mobile_pieces {v : Letters d} {i : Fin d} {t : WilsonFamily.SeparatedTest d}
    (single : SingleScale (promote ∘ v) i)
    (cut : ArcCover g slope o i t ∨ CoveredBoxes g slope (promote ∘ v) i t) :
    LocalPieces g slope v t := by
  intro p box
  refine ⟨1,fun _ => t,fun x => by simp,fun _ => ⟨box,i,single,?_⟩⟩
  rcases cut with arc | ⟨P,roomy,big,earlier⟩
  · obtain ⟨r,rp,_,good⟩ := arc.1 p box
    refine Or.inl fun x mem => ⟨r,rp,timeAxis,Or.inl rfl,?_⟩
    rw [along_self]
    exact good x mem
  rcases lt_or_ge p P with small|le
  · exact earlier p small box
  obtain ⟨r,rp,fit,good⟩ := compact_cut big
  exact Or.inl fun x mem => ⟨r,rp,grow_cut rp fit roomy mem (good x mem) le⟩

variable {v : Letters d} {t : WilsonFamily.SeparatedTest d}

theorem pieces_absolute (hg : g.IsSimple) (hs : 0 < slope)
    (pieces : LocalPieces g slope v t) (box : (family g slope).suitable p t) :
    Tendsto (fun N => ∑ z, ‖contribution g slope v t N p z‖) atTop (𝓝 0) := by
  obtain ⟨n,u,major,good⟩ := pieces p box
  have lim (j : Fin n) :
      Tendsto (fun N => ∑ z, ‖contribution g slope v (u j) N p z‖) atTop (𝓝 0) := by
    obtain ⟨fit,i,single,ok⟩ := good j
    cases d with
    | zero => exact Fin.elim0 i
    | succ k => exact absolute_fixed hg hs single fit ok
  have total := tendsto_finsetSum Finset.univ (fun j _ => lim j)
  rw [Finset.sum_const_zero] at total
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds total
    (fun N => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun N => ?_
  dsimp only
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [contribution,Recut.testWeights,norm_mul,← Finset.sum_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (major _) (norm_nonneg _)) (norm_nonneg _)

theorem pieces_tight (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) (pieces : LocalPieces g slope v t) :
    Tight g slope m o v t := by
  have bound (p : ℕ) (box : (family g slope).suitable p t) (ε : ℝ) (ep : 0 < ε)
      (K : ℕ) : ∀ᶠ j in atTop, tailMass g slope v t K (m j) p ≤ ε := by
    filter_upwards [hm.tendsto_atTop.eventually
      ((pieces_absolute hg hs pieces box).eventually (gt_mem_nhds ep))] with j small
    refine le_trans (Finset.sum_le_sum fun z _ => ?_) small.le
    split
    · exact le_rfl
    exact norm_nonneg _
  refine ⟨fun p box ε ep => Eventually.of_forall (bound p box ε ep),
    fun ε ep => Eventually.of_forall fun K => ?_⟩
  filter_upwards [box_eventually (Bands.probe t) ho] with l fit
  exact bound _ ((box_iff g slope t _).mpr fit) ε ep K


theorem pieces_mesh (hg : g.IsSimple) (hs : 0 < slope)
    (pieces : LocalPieces g slope v t) (box : (family g slope).suitable p t) :
    Tendsto (fun N => full g slope (basis ∘ v) t N p) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (pieces_absolute hg hs pieces box) (fun _ => norm_nonneg _) fun N => ?_
  rw [full_sum]
  exact norm_sum_le _ _

variable {hm : StrictMono m} {F : ℕ → ℝ → ℝ} (S : Row g slope m o hm F)

theorem pieces_selected (hg : g.IsSimple) (hs : 0 < slope)
    (pieces : LocalPieces g slope v t) :
    (∫ x, t x * S.answers d v x) = 0 := by
  obtain ⟨_,fit,row,mesh,outer⟩ := (S.recover d v).2 t
    (tight_quiet (pieces_tight hg hs hm S.order pieces))
  apply tendsto_nhds_unique outer
  apply tendsto_const_nhds.congr'
  filter_upwards [fit] with j good
  exact tendsto_nhds_unique ((pieces_mesh hg hs pieces good).comp hm.tendsto_atTop)
    (mesh _ good)

def LocalWord (g : GaugeGroup) (slope : ℝ) (w : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) :=
  ∀ a, Bands.weight w a ≠ 0 →
    (∃ f : Fin d → Directions, a = plaq ∘ f) ∨ LocalPieces g slope a t

theorem mobile_local {w : Fin d → Token} (h : MobileAdmitted g slope o w t) :
    LocalWord g slope w t := by
  intro a nz
  rcases h a nz with plain|⟨i,single,cut⟩
  · exact Or.inl plain
  exact Or.inr (mobile_pieces single cut)

theorem local_word (hg : g.IsSimple) (hs : 0 < slope) (w : Fin d → Token)
    (ok : LocalWord g slope w t) :
    ReadLimit g slope m o w (Wordwise.extend S.answers w) t ∧
    (∫ x, t x * Wordwise.extend S.answers w x) =
      (∑ a, Bands.weight w a * bareValue g a) * (∫ x, t x) := by
  classical
  have quiet (a : Letters d) (nz : Bands.weight w a ≠ 0) :
      Quiet g slope m o a t := by
    apply tight_quiet
    rcases ok a nz with ⟨f,rfl⟩ | pieces
    · exact plaq_only g slope hm f t
    exact pieces_tight hg hs hm S.order pieces
  refine ⟨extend_read hs S.order S.recover w t quiet,?_⟩
  unfold Wordwise.extend
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun a _ => (Wordwise.weighted S.recover w t a (quiet a)).1),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [mul_left_comm (t _) (Bands.weight w a),integral_const_mul,mul_assoc]
  by_cases zero : Bands.weight w a = 0
  · simp [zero]
  apply congrArg (Bands.weight w a * ·)
  rw [bareValue]
  split
  · next h =>
    obtain ⟨f,rfl⟩ := h
    rw [bare_selected S hs f t,integral_mul_const,mul_comm]
  next h =>
    rw [pieces_selected S hg hs ((ok a zero).resolve_left h),zero_mul]

/-- In an arbitrary word the entire removable part disappears at each
suitable volume, before any limit in the volume or selection of a mesh. -/
theorem remove_pieces (hg : g.IsSimple) (hs : 0 < slope) (w : Fin d → Token)
    (box : (family g slope).suitable p t) (J : Finset (Letters d))
    (ok : ∀ a ∈ J, LocalPieces g slope a t) :
    Tendsto (fun N => full g slope w t N p -
      ∑ a ∈ Jᶜ, Bands.weight w a * full g slope (basis ∘ a) t N p) atTop (𝓝 0) := by
  have lim := tendsto_finsetSum J fun a ha =>
    (pieces_mesh hg hs (ok a ha) box).const_mul (Bands.weight w a)
  simp only [mul_zero,Finset.sum_const_zero] at lim
  apply lim.congr
  intro N
  rw [expand_full hs w,← Finset.sum_add_sum_compl J,add_sub_cancel_right]


open WordBudget

/-- The exact identity assignment on sites pays both controls. The same
threshold works for every resolution of the grouping. -/
theorem tight_bands (h : Tight g slope m o v t) :
    ScalarTails g slope m o v t ∧ GroupedBands g slope m o v t := by
  have quiet := tight_quiet h
  constructor
  · simp only [ScalarTails,high_one,eventually_curry_iff]
    exact ⟨quiet.1,quiet.2.1⟩
  intro ε ep
  obtain ⟨k,small⟩ := (h.2 ε ep).exists
  refine ⟨k,fun K lo L hi δ dp => ?_⟩
  rw [eventually_curry_iff]
  filter_upwards [small] with l paid
  filter_upwards [paid] with j cost
  refine ⟨id,fun x nz => ⟨subset_tsupport t ?_,by simpa only [id_eq,dist_self] using dp⟩,?_⟩
  · intro z
    apply nz
    unfold WordBudget.band Recut.testWeights
    rw [show t (WithLp.toLp 2 fun i => (family g slope).place (m j) (o l) (x i)) = 0 from z,
      mul_zero,zero_mul]
  simp only [bill,Finset.sum_filter,id_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) cost
  by_cases hot : (k:ℝ) < ‖entry g slope v (m j) (o l) x‖
  · rw [if_pos hot,WordBudget.band,contribution,Wordwise.clip,Wordwise.clip]
    split <;> split <;> simp <;> exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have low := le_of_not_gt hot
  rw [if_neg hot,WordBudget.band,Wordwise.clip,Wordwise.clip,if_pos (low.trans (Nat.cast_le.mpr lo)),
    if_pos (low.trans (Nat.cast_le.mpr hi)),sub_self,mul_zero,norm_zero]

theorem pieces_bands (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) (pieces : LocalPieces g slope v t) :
    ScalarTails g slope m o v t ∧ GroupedBands g slope m o v t :=
  tight_bands (pieces_tight hg hs hm ho pieces)

end
end NativePisotInterface.Singular.Past.Wilson
#print axioms NativePisotInterface.Singular.Past.Wilson.mobile_local
#print axioms NativePisotInterface.Singular.Past.Wilson.pieces_absolute
#print axioms NativePisotInterface.Singular.Past.Wilson.local_word
#print axioms NativePisotInterface.Singular.Past.Wilson.remove_pieces
#print axioms NativePisotInterface.Singular.Past.Wilson.tight_bands
#print axioms NativePisotInterface.Singular.Past.Wilson.pieces_bands
