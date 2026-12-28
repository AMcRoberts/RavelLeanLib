import research.CausalCylinderStride
import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonCount

namespace NativePisotInterface.Singular.Past.Wilson.Orbit
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open CloverNative.Recut (half cost stride stride_bound)
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p k b n d M i R : ℕ}
local notation "Λ" => ravelLattice g slope N p

def flipLinks {l : ℕ+} (U : Configuration g l) : Configuration g l :=
  fun e => orientAxis e.2 (U (reflLink e))

theorem reverse_shift {l : ℕ+} (z : Site l) (ax : ∀ a, a ≠ timeAxis → z a = 0)
    (U : Configuration g l) :
    flipLinks (shiftConf z U) = shiftConf (-z) (flipLinks U) := by
  have move (x : Site l) : reflSite (x + -z) = reflSite x + z := by
    funext a
    by_cases e : a = timeAxis
    · subst a
      simp only [Pi.add_apply,reflSite_time,Pi.neg_apply]
      abel
    rw [reflSite_space _ e,Pi.add_apply,Pi.add_apply,reflSite_space _ e,Pi.neg_apply,ax _ e]
    simp
  funext e
  rcases e with ⟨x,a⟩
  by_cases h : a = timeAxis
  · simp only [flipLinks,shiftConf,reflLink,h,if_true,move,sub_add_eq_add_sub]
  simp only [flipLinks,shiftConf,reflLink,h,if_false,move]

def Travels (X : ℕ → HalfRead g slope N p) (R : ℕ) :=
  (∀ i, Continuous (X i)) ∧
  ∀ a b, a ≤ R → b ≤ R → ∀ U : Config g slope N p,
    X a (posPart U) = X b (posPart (shiftConf (tsite Λ a - tsite Λ b) U))

variable {X : ℕ → HalfRead g slope N p}

def diagonalCost (X : ℕ → HalfRead g slope N p) (j : ℕ) :=
  pairing g slope N p (X j) (X j)

theorem Travels.hankel (h : Travels X R) {a b c : ℕ}
    (ha : a ≤ R) (hb : b ≤ R) (eq : a+b=2*c) :
    pairing g slope N p (X a) (X b) = diagonalCost X c := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  let z := tsite Λ a - tsite Λ c
  have axial (l : Axis) (ne : l ≠ timeAxis) : z l = 0 := by
    simp only [z,Pi.sub_apply,tsite,Pi.single_eq_of_ne ne,sub_zero]
  have neg : tsite Λ b - tsite Λ c = -z := by
    have e : (a:ZMod (Λ).val) + b = 2*(c:ZMod (Λ).val) := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
        congrArg (Nat.cast (R := ZMod (Λ).val)) eq
    have q : tsite Λ a + tsite Λ b = tsite Λ c + tsite Λ c := by
      unfold tsite
      rw [← Pi.single_add,← Pi.single_add,e,two_mul]
    unfold z
    rw [neg_sub,sub_eq_sub_iff_add_eq_add,add_comm _ (tsite Λ a),q]
  let F := fun U : Config g slope N p => X c (posPart U) * X c (mirPart U)
  refine Eq.trans ?_ (wilsonLaw_integral_shift z (W.beta N p) W.haar F)
  apply integral_congr_ae
  filter_upwards with U
  have hc : c ≤ R := by omega
  refine congrArg₂ (· * ·) (h.2 a c ha hc U) ?_
  change X b (posPart (flipLinks U)) = X c (posPart (flipLinks (shiftConf z U)))
  rw [h.2 b c hb hc,neg,reverse_shift z axial]

theorem Travels.form (h : Travels X R) (hs : 0 ≤ slope) (d m : ℕ) (hd : 2 ≤ d)
    (fit : ∀ i : Fin m, 2*i.val+(d-2) ≤ R) :
    cutForm (fun j => diagonalCost X (j-2)) d m := by
  intro v
  let u := fun i : Fin m => 2*i.val+(d-2)
  let Y := fun i => X (u i)
  have cy (i) : Continuous (Y i) := h.1 _
  let μ := CloverNative.law g slope N p
  have : IsProbabilityMeasure μ := law_prob g slope N p
  have eq (i j) : reflForm μ (Y i) (Y j) = diagonalCost X (i.val+j.val+d-2) :=
    h.hankel (fit i) (fit j) (by unfold u; omega)
  have pos := pairing_nonneg (g := g) hs N p
    (Y := fun U => ∑ i, v i * Y i U) (continuous_finsetSum _ fun i _ => (cy i).const_mul _)
  refine pos.trans_eq ((SlicePacket.weighted_form μ Y Y cy cy v).trans ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [eq]
  ring


theorem Travels.quadrature (h : Travels X (2*M+2)) (hs : 0 ≤ slope) :
    ∃ d : ℕ, ∃ r w : Fin d → ℝ, (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ w i) ∧
      ∀ k, 1 ≤ k → k ≤ 2*M+1 → diagonalCost X k = ∑ i, w i * r i^k := by
  obtain ⟨d,r,w,hr,hw,e⟩ := cut_quadrature (m := M+1) (by omega)
    (h.form hs 2 _ le_rfl (fun i => by omega))
    (h.form hs 3 _ (by decide) (fun i => by omega))
  refine ⟨d,r,w,hr,hw,fun k lo hi => ?_⟩
  have b := e (k-1) (by omega)
  rwa [show k-1+3-2=k by omega,Nat.sub_add_cancel lo] at b

def evenPath (X : ℕ → HalfRead g slope N p) (j : ℕ) := X (2*j)

theorem Travels.diff (h : Travels X (2*M+2)) (hs : 0 ≤ slope)
    {L : ℕ} (lp : 1 ≤ L) (lo : L*k < i) (hi : i+L*k ≤ M) :
    (L:ℝ)^(2*k) * cost g slope N p (traceDiff (evenPath X) k i) ≤
      diagonalCost X (2*(i-L*k)) + diagonalCost X (2*(i+L*k)) := by
  have bound := Nat.le_mul_of_pos_left k lp
  have ce (j) : Continuous (evenPath X j) := h.1 _
  have diag := cut_differences ce ce (f := diagonalCost X) k k i i
    (fun a b _ ha _ hb => h.hankel (by omega) (by omega) (by omega))
  obtain ⟨d,r,w,hr,hw,eq⟩ := h.quadrature hs
  have gain := spectral_gain (f := diagonalCost X) (k := 2*k) (a := 2*i)
    lp (by rw [mul_left_comm]; omega) hw hr
    (fun j hj1 hj2 => eq j (by rw [mul_left_comm L 2 k] at hj1; omega)
      (by rw [mul_left_comm L 2 k] at hj2; omega))
  rw [mul_left_comm L 2 k,← Nat.mul_sub,← Nat.mul_add] at gain
  rw [cost,diag,← two_mul,← two_mul]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans gain

theorem bounded_cost {Y : HalfRead g slope N p} (cy : Continuous Y) {B : ℝ}
    (bound : ∀ U, |Y U| ≤ B) :
    cost g slope N p Y ≤ B^2 := by
  have := law_prob g slope N p
  have nn := (abs_nonneg _).trans (bound 1)
  rw [cost,pairing,reflForm]
  refine le_trans (integral_mono (reflForm_integrable _ cy cy) (integrable_const (B^2)) ?_)
    (by simp)
  intro U
  refine (le_abs_self _).trans ?_
  rw [abs_mul,sq]
  exact mul_le_mul (bound _) (bound _) (abs_nonneg _) nn

theorem Travels.gain (h : Travels X (2*M+2)) (hs : 0 ≤ slope)
    {L : ℕ} (lp : 1 ≤ L) (lo : L*k < i) (hi : i+L*k ≤ M)
    {B C : ℝ} (bound : ∀ j ≤ 2*M+2, ∀ U, |X j U| ≤ B)
    {Y : HalfRead g slope N p} (cy : Continuous Y) (cap : ∀ U, |Y U| ≤ C) :
    (L:ℝ)^k * |traceDiff (fun j => pairing g slope N p (evenPath X j) Y) k i| ≤
      Real.sqrt 2 * B * C := by
  have bx := (abs_nonneg _).trans (bound 0 (Nat.zero_le _) 1)
  have by' := (abs_nonneg _).trans (cap 1)
  have ce (j) : Continuous (evenPath X j) := h.1 _
  let Z := traceDiff (evenPath X) k i
  have cs := (optimal_cost hs N p (diff_continuous ce k i)).1.2 Y cy
  have paid := (h.diff hs lp lo hi).trans (add_le_add
    (bounded_cost (h.1 _) (bound _ (by omega))) (bounded_cost (h.1 _) (bound _ (by omega))))
  rw [Recut.difference_probe ce Y cy]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,← pow_mul,Nat.mul_comm k 2,mul_pow,mul_pow,Real.sq_sqrt zero_le_two,two_mul (B^2)]
  refine (mul_le_mul_of_nonneg_left cs (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul paid (bounded_cost cy cap) (pairing_nonneg hs N p cy)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))


abbrev ComplexHalf (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :=
  halfField g slope N p → ℂ

def Moving (F : ℕ → ComplexHalf g slope N p) (R : ℕ) :=
  (∀ j, Continuous (F j)) ∧
  ∀ a b, a ≤ R → b ≤ R → ∀ U : Config g slope N p,
    F a (posPart U) = F b (posPart (shiftConf (tsite Λ a - tsite Λ b) U))

def jointRead (F : ℕ → ComplexHalf g slope N p) (G : ComplexHalf g slope N p) (j : ℕ) :=
  ∫ U : Config g slope N p, F (2*j) (posPart U) * G (mirPart U) ∂CloverNative.law g slope N p

theorem traceDiff_add (f h : ℕ → ℝ) (k i : ℕ) :
    traceDiff (fun j => f j + h j) k i = traceDiff f k i + traceDiff h k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [traceDiff.eq_2,ih,ih,traceDiff.eq_2,traceDiff.eq_2 h]
    abel

theorem traceDiff_sub (f h : ℕ → ℝ) (k i : ℕ) :
    traceDiff (fun j => f j - h j) k i = traceDiff f k i - traceDiff h k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [traceDiff.eq_2,ih,ih,traceDiff.eq_2,traceDiff.eq_2 h]
    abel

variable {F : ℕ → ComplexHalf g slope N p} {G : ComplexHalf g slope N p}

theorem Moving.component (h : Moving F R) {π : ℂ → ℝ} (c : Continuous π) :
    Travels (fun j => π ∘ F j) R :=
  ⟨fun j => c.comp (h.1 j),fun a b ha hb U => congrArg π (h.2 a b ha hb U)⟩

def projected (F : ℕ → ComplexHalf g slope N p) (G : ComplexHalf g slope N p)
    (a b : ℂ → ℝ) (j : ℕ) :=
  pairing g slope N p (a ∘ F (2*j)) (b ∘ G)

theorem Moving.components (h : Moving F R) (cg : Continuous G) :
    (fun j => (jointRead F G j).re) = (fun j =>
      projected F G Complex.re Complex.re j - projected F G Complex.im Complex.im j) ∧
    (fun j => (jointRead F G j).im) = (fun j =>
      projected F G Complex.re Complex.im j + projected F G Complex.im Complex.re j) := by
  have := law_prob g slope N p
  have ig (j : ℕ) : Integrable
      (fun U : Config g slope N p => F (2*j) (posPart U) * G (mirPart U))
      (CloverNative.law g slope N p) :=
    (((h.1 _).comp posPart_continuous).mul (cg.comp mirPart_continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have part (j : ℕ) {a b : ℂ → ℝ} (ca : Continuous a) (cb : Continuous b) :=
    reflForm_integrable (CloverNative.law g slope N p) (ca.comp (h.1 (2*j))) (cb.comp cg)
  constructor
  · funext j
    change RCLike.re (∫ U, F (2*j) (posPart U) * G (mirPart U)
      ∂CloverNative.law g slope N p) = _
    unfold projected pairing reflForm
    rw [← integral_re (ig j),← integral_sub (part j Complex.continuous_re Complex.continuous_re)
      (part j Complex.continuous_im Complex.continuous_im)]
    rfl
  funext j
  change RCLike.im (∫ U, F (2*j) (posPart U) * G (mirPart U)
    ∂CloverNative.law g slope N p) = _
  unfold projected pairing reflForm
  rw [← integral_im (ig j),← integral_add (part j Complex.continuous_re Complex.continuous_im)
    (part j Complex.continuous_im Complex.continuous_re)]
  rfl

theorem Moving.gain (h : Moving F (2*M+2)) (hs : 0 ≤ slope)
    {L : ℕ} (lp : 1 ≤ L) (lo : L*k < i) (hi : i+L*k ≤ M)
    {B C : ℝ} (bound : ∀ j ≤ 2*M+2, ∀ U, ‖F j U‖ ≤ B)
    (cg : Continuous G) (cap : ∀ U, ‖G U‖ ≤ C) :
    (L:ℝ)^k * |traceDiff (fun j => (jointRead F G j).re) k i| ≤
      2*(Real.sqrt 2 * B * C) ∧
    (L:ℝ)^k * |traceDiff (fun j => (jointRead F G j).im) k i| ≤
      2*(Real.sqrt 2 * B * C) := by
  have part {a b : ℂ → ℝ} (ca : Continuous a) (cb : Continuous b)
      (ha : ∀ z, |a z| ≤ ‖z‖) (hb : ∀ z, |b z| ≤ ‖z‖) :
      (L:ℝ)^k * |traceDiff (projected F G a b) k i| ≤ Real.sqrt 2 * B * C :=
    (h.component ca).gain hs lp lo hi (fun j hj U => (ha _).trans (bound j hj U))
      (cb.comp cg) (fun U => (hb _).trans (cap U))
  obtain ⟨re,im⟩ := h.components cg
  have nn := pow_nonneg (Nat.cast_nonneg (α := ℝ) L) k
  rw [re,im,traceDiff_sub,traceDiff_add,two_mul]
  constructor
  · refine (mul_le_mul_of_nonneg_left (abs_sub _ _) nn).trans ?_
    rw [mul_add]
    exact add_le_add (part Complex.continuous_re Complex.continuous_re
      Complex.abs_re_le_norm Complex.abs_re_le_norm)
      (part Complex.continuous_im Complex.continuous_im Complex.abs_im_le_norm Complex.abs_im_le_norm)
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) nn).trans ?_
  rw [mul_add]
  exact add_le_add (part Complex.continuous_re Complex.continuous_im
    Complex.abs_re_le_norm Complex.abs_im_le_norm)
    (part Complex.continuous_im Complex.continuous_re Complex.abs_im_le_norm Complex.abs_re_le_norm)


variable {l : ℕ+} {h : ℕ}

/-- Each link of the plaquette is on the negative side. This keeps
the actual complex value even for a face containing the time axis. -/
theorem negative_face (len : l.val = 2*h) (hp : 0 < h) {x : Site l}
    (d : Directions) (ix : Interior h x) (U : Configuration g l) :
    plaqTrace d (reflSite x) U = plaqTrace d (reflSite x) (recon 1 (mirPart (h := h) U) 1) := by
  let y := reflSite x
  have lo : h+1 ≤ siteTime y := by
    have hi := ix.2
    unfold y
    rw [siteTime_refl]
    omega
  have hi : siteTime y + 2 ≤ 2*h := by
    have low := ix.1
    unfold y
    rw [siteTime_refl]
    omega
  have link (u : Site l) (a : Axis) (left : h ≤ siteTime u)
      (right : a = timeAxis → siteTime u + 1 < 2*h) :
      U (u,a) = recon 1 (mirPart (h := h) U) 1 (u,a) := by
    have notpos : ¬ linkPos h (u,a) := by
      rintro (⟨_,t⟩|⟨_,t⟩)
      · exact t.not_ge left
      exact t.not_ge (left.trans (Nat.le_succ _))
    have notcross : ¬ linkCross h (u,a) := by
      rintro ⟨e,t|t⟩
      · exact (Nat.lt_succ_of_le left).ne t.symm
      exact (right e).ne t
    exact (congrFun (recon_coords len hp U) (u,a)).symm.trans
      ((recon_neg notpos notcross).trans (recon_neg notpos notcross).symm)
  have step (a : Axis) : siteTime y ≤ siteTime (y + Pi.single a 1) := by
    by_cases e : a = timeAxis
    · subst a
      rw [siteTime_add_time,Nat.mod_eq_of_lt (by omega)]
      exact Nat.le_succ _
    rw [siteTime_add_space y e]
  have first := directions_fst_ne d
  have e₁ := link y d.val.1 (by omega) (fun _ => by omega)
  have e₂ := link (y + Pi.single d.val.1 1) d.val.2
    ((Nat.le_succ h).trans (lo.trans (step _))) (fun _ => by
      rw [siteTime_add_space y first]; omega)
  have e₃ := link (y + Pi.single d.val.2 1) d.val.1
    ((Nat.le_succ h).trans (lo.trans (step _))) (fun e => (first e).elim)
  have e₄ := link y d.val.2 (by omega) (fun _ => by omega)
  change plaqTrace d y U = plaqTrace d y _
  unfold plaqTrace plaquette
  rw [e₁,e₂,e₃,e₄]

def valid (a : Letter) := a = none ∨ ∃ dir, a = plaq dir

theorem recover_front (hz : 0 < traceNormalization g slope N)
    {x : Site Λ} (ix : Interior (half N p) x) {a : Letter} (ha : valid a)
    (U : Config g slope N p) :
    (family g slope).insertion N p (basis a) x (recon (posPart (h := half N p) U) 1 1) =
    (family g slope).insertion N p (basis a) x U := by
  rcases ha with rfl|⟨dir,rfl⟩
  · have eq : posPart (h := half N p) (recon (posPart (h := half N p) U) 1 1) =
        posPart (h := half N p) U := by
      funext e
      exact recon_posLink e.property
    refine (real_pos hz (Or.inl rfl) ix _).trans ?_
    refine (congrArg (fun V => (realRead g slope N p none x V : ℂ)) eq).trans ?_
    exact (real_pos hz (Or.inl rfl) ix U).symm
  exact (face_value _ _ _).trans (face_pos dir ix U).symm

theorem recover_back (hz : 0 < traceNormalization g slope N)
    {x : Site Λ} (ix : Interior (half N p) x) {a : Letter} (ha : valid a)
    (U : Config g slope N p) :
    (family g slope).insertion N p (basis a) (reflSite x) (recon 1 (mirPart (h := half N p) U) 1) =
    (family g slope).insertion N p (basis a) (reflSite x) U := by
  have len : (Λ).val = 2*half N p := ravel_lattice_even slope N p
  have hp : 0 < half N p := by unfold half; positivity
  rcases ha with rfl|⟨dir,rfl⟩
  · have eq : mirPart (h := half N p) (recon 1 (mirPart (h := half N p) U) 1) =
        mirPart (h := half N p) U := by
      funext e
      rw [mirPart,recon_reflLink len hp e.property]
      simp only [mirrorOrient,orientAxis]
      split <;> simp
    refine (real_mir hz (Or.inl rfl) ix _).trans ?_
    refine (congrArg (fun V => (realRead g slope N p none x V : ℂ)) eq).trans ?_
    exact (real_mir hz (Or.inl rfl) ix U).symm
  exact (face_value _ _ _).trans ((negative_face len hp dir ix U).symm.trans (face_value _ _ _).symm)


def sample (a : Letter) (sign : Bool) (x : Site Λ) (U : Config g slope N p) :=
  Wordwise.orient sign ((family g slope).insertion N p (basis a) x U)

theorem sample_cont (hs : 0 < slope) (a : Letter) (sign : Bool) (x : Site Λ) :
    Continuous (sample (g := g) (slope := slope) (N := N) (p := p) a sign x) := by
  have h := (regular g hs).continuous N p (basis a) x
  unfold sample Wordwise.orient
  split
  · exact continuous_star.comp h
  exact h

theorem sample_shift (hz : 0 < traceNormalization g slope N)
    {a : Letter} (ha : valid a) (sign : Bool) (x w : Site Λ) (U : Config g slope N p) :
    sample a sign x (shiftConf w U) = sample a sign (x+w) U := by
  unfold sample
  apply congrArg (Wordwise.orient sign)
  rcases ha with rfl|⟨dir,rfl⟩
  · refine (insertion_exact hz x _).trans (Eq.trans ?_ (insertion_exact hz (x+w) U).symm)
    rw [clover_shift]
  refine (face_value dir x _).trans (Eq.trans ?_ (face_value dir (x+w) U).symm)
  simp only [plaqTrace,plaquette_shift]

structure Panel (g : GaugeGroup) (slope : ℝ) (N p d : ℕ) where
  letter : Letters d
  ok : Canonical letter
  sign : Fin d → Bool
  site : Sites g slope N p d

namespace Panel
variable (P : Panel g slope N p d)

def read (U : Config g slope N p) := ∏ i, sample (P.letter i) (P.sign i) (P.site i) U
def slide (j : ℕ) : Panel g slope N p d :=
  { P with site := CloverNative.advance P.site j }
def front (j : ℕ) : ComplexHalf g slope N p := fun V => (P.slide j).read (recon V 1 1)
def back : ComplexHalf g slope N p := fun V => P.read (recon 1 V 1)

theorem continuous_read (hs : 0 < slope) : Continuous P.read :=
  continuous_finsetProd _ fun _ _ => sample_cont hs _ _ _

theorem continuous_front (hs : 0 < slope) (j : ℕ) : Continuous (P.front j) :=
  ((P.slide j).continuous_read hs).comp (recon_continuous.comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const))

theorem continuous_back (hs : 0 < slope) : Continuous P.back :=
  (P.continuous_read hs).comp (recon_continuous.comp
    ((continuous_const.prodMk continuous_id).prodMk continuous_const))

theorem front_value (hz : 0 < traceNormalization g slope N)
    (room : Room g slope N p P.site R) {j : ℕ} (hj : j ≤ R) (U : Config g slope N p) :
    P.front j (posPart U) = (P.slide j).read U := by
  unfold front read
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrArg (Wordwise.orient (P.sign i)) (recover_front hz (room.fits hj i) (P.ok i) U)

theorem back_value (hz : 0 < traceNormalization g slope N)
    (fit : ∀ i, Interior (half N p) (reflSite (P.site i))) (U : Config g slope N p) :
    P.back (mirPart U) = P.read U := by
  unfold back read
  refine Finset.prod_congr rfl fun i _ => ?_
  have eq := recover_back hz (fit i) (P.ok i) U
  erw [reflSite_reflSite] at eq
  exact congrArg (Wordwise.orient (P.sign i)) eq

theorem moving (hs : 0 < slope) (hz : 0 < traceNormalization g slope N)
    (room : Room g slope N p P.site R) : Moving P.front R := by
  refine ⟨P.continuous_front hs,fun a b ha hb U => ?_⟩
  rw [P.front_value hz room ha,P.front_value hz room hb]
  unfold read
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (sample_shift hz (P.ok i) (P.sign i)
    (CloverNative.advance P.site b i) (tsite Λ a - tsite Λ b) U).symm
  have eq : CloverNative.advance P.site b i + (tsite Λ a - tsite Λ b) =
      CloverNative.advance P.site a i := by unfold CloverNative.advance; abel
  rw [eq]
  rfl

theorem cap (hz : 0 < traceNormalization g slope N)
    (le : traceNormalization g slope N ≤ scale g slope N p) (U : Config g slope N p) :
    ‖P.read U‖ ≤ (max ((g.n:ℝ)+1) (24*scale g slope N p))^d := by
  unfold read
  rw [norm_prod]
  refine le_trans (b := ∏ _ : Fin d, max ((g.n:ℝ)+1) (24*scale g slope N p)) ?_ (by simp)
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro i _
  have ok : P.letter i ≠ some none := by
    rcases P.ok i with e|⟨u,e⟩ <;> simp [e,plaq]
  unfold sample
  rw [orient_norm]
  exact raw_read hz le _ ok _ U

end Panel


theorem raw_uniform (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ p,
      max ((g.n:ℝ)+1) (24*scale g slope N p) ≤ C*((N:ℝ)+2)^4 := by
  obtain ⟨B,bp,cap⟩ := scale_bounds hg hs
  let C := max ((g.n:ℝ)+1) (24*Real.sqrt B)
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [cap] with N bound p
  have big : (1:ℝ) ≤ (N:ℝ)+2 := le_add_of_nonneg_of_le (Nat.cast_nonneg _) one_le_two
  have high : scale g slope N p ≤ Real.sqrt B*((N:ℝ)+2)^4 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt bp.le,← pow_mul]
    exact (bound p).2.2.2
  unfold C
  rw [max_mul_of_nonneg _ _ (by positivity),mul_assoc (24:ℝ)]
  exact max_le_max (le_mul_of_one_le_right (by positivity) (one_le_pow₀ big))
    (mul_le_mul_of_nonneg_left high (by norm_num))

theorem panel_gain (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C > (0:ℝ), ∀ᶠ N in atTop, ∀ p n b,
      ∀ X : Panel g slope N p n, ∀ Y : Panel g slope N p b, ∀ M,
      Room g slope N p X.site (2*M+2) →
      ∀ δ > (0:ℝ), ∀ s : ℕ,
      let k := 4*(n+b)+s
      let L := ⌈δ*((N:ℝ)+2)⌉₊
      let B := (2*Real.sqrt 2*C^(n+b) / δ^k) * (family g slope).mesh N ^ s
      ∀ i, L*k < i → i+L*k ≤ M →
      |traceDiff (fun j => (jointRead X.front Y.back j).re) k i| ≤ B ∧
      |traceDiff (fun j => (jointRead X.front Y.back j).im) k i| ≤ B := by
  obtain ⟨C,cp,cap⟩ := raw_uniform hg hs
  obtain ⟨_,_,bound⟩ := scale_bounds hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  refine ⟨C,cp,?_⟩
  filter_upwards [cap,bound,env] with N raw sc e p n b X Y M room δ dp s k L B i lo hi
  let D := (N:ℝ)+2
  let A := max ((g.n:ℝ)+1) (24*scale g slope N p)
  have pos : 0 < D := by unfold D; positivity
  have nn : 0 ≤ A := le_trans (by positivity : (0:ℝ) ≤ (g.n:ℝ)+1) (le_max_left _ _)
  have lp : 1 ≤ L := Nat.ceil_pos.mpr (mul_pos dp pos)
  have gain := (X.moving hs e.2.2.1 room).gain (k := k) hs.le lp lo hi
    (B := A^n) (C := A^b) (fun j _ V => (X.slide j).cap e.2.2.1 (sc p).2.2.1 (recon V 1 1))
    (Y.continuous_back hs) (fun V => Y.cap e.2.2.1 (sc p).2.2.1 (recon 1 V 1))
  have mesh : (family g slope).mesh N = D⁻¹ := by
    change ((↑(N+2:ℕ) : ℝ))⁻¹ = _
    unfold D
    push_cast
    rfl
  have pay {a : ℝ} (an : 0 ≤ a) (le : (L:ℝ)^k*a ≤ 2*(Real.sqrt 2*A^n*A^b)) : a ≤ B := by
    apply le_of_mul_le_mul_left _ (pow_pos (mul_pos dp pos) k)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos dp pos).le
      (show δ*D ≤ (L:ℝ) from Nat.le_ceil _) k) an).trans (le.trans ?_)
    rw [mul_assoc (Real.sqrt 2),← pow_add]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ nn (raw p) (n+b)) (Real.sqrt_nonneg _)) zero_le_two).trans_eq ?_
    unfold B
    rw [mesh,mul_pow δ,mul_pow C,← pow_mul,inv_pow]
    change 2 * (Real.sqrt 2 * (C^(n+b) * D^(4*(n+b)))) = _
    dsimp only [k]
    rw [pow_add D]
    field_simp
  exact ⟨pay (abs_nonneg _) gain.1,pay (abs_nonneg _) gain.2⟩

end
end NativePisotInterface.Singular.Past.Wilson.Orbit

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Travels.hankel
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Travels.diff
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Moving.gain
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.negative_face
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Panel.moving
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Panel.back_value
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.panel_gain
