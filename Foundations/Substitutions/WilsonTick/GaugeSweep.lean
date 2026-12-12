import Foundations.Substitutions.WilsonTick.Frame

/-! Site-consistent frames: gauge covariance of the oriented staple and of the frame-coupled sweep.

`Frame` used arbitrary unit frames `(a, b)` at one link. Here the frames come from a site gauge
transformation `t : Site n → SU(2)` (vendor `YM.Lattice.gauge`, `U_e ↦ t(e⁻) U_e t(e⁺)⁻¹`), so they are
consistent across all links and can be chained through a sweep.

* `lift_mul`, `lift_inv`, `lift_gauge`: the unit-quaternion lift is a homomorphism.
* `fpos_succ`, `qread_eq`, `qread_gauge`: the face reads transform as `T(x_k) q_k T(x_{k+1})*`.
* `squat_gauge`: each oriented staple at `e` transforms as `W ↦ T(e⁺) W T(e⁻)*` (both orientations).
* `sq_gauge`, `sq_gauge_norm`, `cq_gauge`: the grouped staple sum `s = Σ_{p ∋ e} W_p` transforms as
  `s ↦ T(e⁺) s T(e⁻)*`, and the center as `c ↦ T(e⁻) c T(e⁺)*`, i.e. exactly like the link.
* `hstep`, `fstep`, `fstep_gauge`: the heat-bath step with draw `y` for the first replica and the
  frame-conjugated draw `T(e⁺) y T(e⁺)*` for the second (same law, `Frame.frame_law`). If the second
  replica is `gauge t U`, the coupled step returns `gauge t (hstep U e y)` exactly.
* `fsweep_gauge`: for every ordered sweep and every draw sequence, `fsweep t (gauge t U) = gauge t
  (hsweep U)`: a pair in one gauge orbit stays in one gauge orbit, so every gauge-invariant observable
  agrees identically along the coupled sweep.
* `frame_dist`: for a general pair, the frame-relative mismatch at `e` equals
  `‖c(U) - c(gauge t⁻¹ U')‖` for every draw: the frame coupling is the shared-noise coupling of `U` with
  the gauge-transformed replica `gauge t⁻¹ U'`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-! ### The lift is a homomorphism -/

lemma lift_inj {g h : SUtwo.El} (e : (lift g : ℍ[ℝ]) = lift h) : g = h := by
  rw [← Φ_lift g, ← Φ_lift h, Subtype.ext e]

lemma lift_mul (g h : SUtwo.El) : (lift (g * h) : ℍ[ℝ]) = lift g * lift h := by
  have : lift (g * h) = smul3 (lift g) (lift h) := by
    apply Φ_inj; rw [Φ_lift, Φ_mul, Φ_lift, Φ_lift]
  rw [this]; rfl

lemma lift_inv (g : SUtwo.El) : (lift g⁻¹ : ℍ[ℝ]) = star (lift g : ℍ[ℝ]) := by
  have : lift g⁻¹ = ⟨star (lift g : ℍ[ℝ]), by simpa using (lift g).2⟩ := by
    apply Φ_inj; rw [Φ_lift, ← Φ_inv, Φ_lift]
  rw [this]

/-- The site frame as a unit quaternion. -/
def tq (t : Site n → SUtwo.El) (x : Site n) : ℍ[ℝ] := lift (t x)

lemma tq_norm (t : Site n → SUtwo.El) (x : Site n) : ‖tq t x‖ = 1 := lift_norm _

lemma lift_gauge (t : Site n → SUtwo.El) (U : Config SUtwo n) (e : Edge (Site n)) :
    (lift (YM.Lattice.gauge t U e) : ℍ[ℝ]) = tq t e.1 * lift (U e) * star (tq t (e.1 + step e.2)) := by
  simp only [YM.Lattice.gauge, lift_mul, lift_inv, tq]

/-! ### Face reads and staples -/

lemma fpos_succ (p : Face (Per n)) (k : Fin 4) : fpos p (k + 1) = fpos p k + (fsteps p k).vec := by
  fin_cases k <;> simp [fpos, fsteps] <;> abel

lemma qread_eq (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) :
    qread U p k = lift ((fsteps p k).read U (fpos p k)) := by
  unfold qread Step.read flink
  split_ifs <;> simp [lift_inv]

lemma qread_gauge (t : Site n → SUtwo.El) (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) :
    qread (YM.Lattice.gauge t U) p k = tq t (fpos p k) * qread U p k * star (tq t (fpos p (k + 1))) := by
  rw [qread_eq, qread_eq, Step.gauge_read, lift_mul, lift_mul, lift_inv, fpos_succ]; rfl

lemma tq_cancel (t : Site n → SUtwo.El) (x : Site n) : star (tq t x) * tq t x = 1 :=
  star_mul_unit (tq_norm t x)

lemma fin4_succ (k : Fin 4) : k + 1 + 1 = k + 2 ∧ k + 2 + 1 = k + 3 ∧ k + 3 + 1 = k := by
  fin_cases k <;> decide

/-- The other three steps of a plaquette, directed from the tail to
the head of the physical link at the omitted slot. -/
def complementaryFaceArc (p : Face (Per n)) (k : Fin 4) : Walk :=
  let rest := [fsteps p (k+1),fsteps p (k+2),fsteps p (k+3)]
  if (fsteps p k).neg then rest else reverse rest

@[simp] theorem complementary_face_arc_length (p : Face (Per n)) (k : Fin 4) :
    (complementaryFaceArc p k).length = 3 := by
  unfold complementaryFaceArc
  split_ifs <;> simp [reverse]

/-- The conjugated staple is the Wilson transport along the actual
three-link path. This preserves the endpoint order for either
orientation of the omitted link. -/
theorem complementary_face_arc_read (p : Face (Per n)) (k : Fin 4) (U : Config SUtwo n) :
    let l := flink p k
    let w := complementaryFaceArc p k
    stop l.1 w = l.1 + step l.2 ∧
      (lift (travel U l.1 w) : ℍ[ℝ]) = star (squat U p k) := by
  intro l w
  let rest := [fsteps p (k+1),fsteps p (k+2),fsteps p (k+3)]
  obtain ⟨h₁,h₂,h₃⟩ := fin4_succ k
  have t₁ := fpos_succ p (k+1)
  have t₂ := fpos_succ p (k+2)
  have t₃ := fpos_succ p (k+3)
  rw [h₁] at t₁
  rw [h₂] at t₂
  rw [h₃] at t₃
  have back : stop (fpos p (k+1)) rest = fpos p k := by
    simp only [rest,stop]
    rw [← t₁,← t₂,← t₃]
  have read : (lift (travel U (fpos p (k+1)) rest) : ℍ[ℝ]) =
      qread U p (k+1)*qread U p (k+2)*qread U p (k+3) := by
    simp only [rest,travel,mul_one,lift_mul,qread_eq]
    rw [← t₁,← t₂,mul_assoc]
  cases flag : (fsteps p k).neg with
  | false =>
    have tail : l.1 = fpos p k := by simp [l,flink,Step.used,flag]
    have head : l.1+step l.2 = fpos p (k+1) := by
      rw [tail,fpos_succ]
      simp [l,flink,Step.used,Step.vec,flag]
    have shape : w = reverse rest := by simp [w,complementaryFaceArc,rest,flag]
    refine ⟨?_,?_⟩
    · rw [head,tail,shape,← back,reverse_stop]
    · rw [tail,shape,← back,travel_reverse,lift_inv,read]
      simp [squat,flag]
  | true =>
    have tail : l.1 = fpos p (k+1) := by
      rw [fpos_succ]
      simp [l,flink,Step.used,Step.vec,flag,sub_eq_add_neg]
    have head : l.1+step l.2 = fpos p k := by
      simp [l,flink,Step.used,flag]
    have shape : w = rest := by simp [w,complementaryFaceArc,rest,flag]
    refine ⟨?_,?_⟩
    · rw [head,tail,shape,back]
    · rw [tail,shape,read]
      simp [squat,flag]

/-- Two incident complementary arcs close on the same base point.
The relative staple quaternion is the transport of their ordered
closed return, with neither slot using the central link. -/
theorem complementary_faces_closed_return (U : Config SUtwo n) (l : Edge (Site n))
    (p q : Face (Per n)) (hp : p ∈ through l) (hq : q ∈ through l) :
    let w := complementaryFaceArc p (pos l p) ++ reverse (complementaryFaceArc q (pos l q))
    stop l.1 w = l.1 ∧ (lift (travel U l.1 w) : ℍ[ℝ]) =
      star (squat U p (pos l p))*squat U q (pos l q) := by
  intro w
  have h₁ := complementary_face_arc_read p (pos l p) U
  have h₂ := complementary_face_arc_read q (pos l q) U
  simp only [pos_spec l p hp] at h₁
  simp only [pos_spec l q hq] at h₂
  unfold w
  refine ⟨?_,?_⟩
  · rw [stop_append,h₁.1,← h₂.1,reverse_stop]
  · rw [travel_append,h₁.1,← h₂.1,travel_reverse,lift_mul,lift_inv,h₁.2,h₂.2,star_star]

/-- The squared staple dispersion is twice the Wilson price of the
six-step return made from the two complementary arcs. -/
theorem complementary_faces_return_price (U : Config SUtwo n) (l : Edge (Site n))
    (p q : Face (Per n)) (hp : p ∈ through l) (hq : q ∈ through l) :
    let w := complementaryFaceArc p (pos l p) ++ reverse (complementaryFaceArc q (pos l q))
    ‖squat U p (pos l p)-squat U q (pos l q)‖^2 = 2*SUtwo.price (travel U l.1 w) := by
  intro w
  let x := squat U p (pos l p)
  let y := squat U q (pos l q)
  have qread : (lift (travel U l.1 w) : ℍ[ℝ]) = star x*y :=
    (complementary_faces_closed_return U l p q hp hq).2
  have price := price_Φ (lift (travel U l.1 w))
  rw [Φ_lift,qread] at price
  have pairing : inner ℝ x y = (star x*y).re := by
    rw [Quaternion.inner_def]
    simp [Quaternion.re_mul]
  change ‖x-y‖^2 = _
  rw [norm_sub_sq_real,show ‖x‖ = 1 from squat_norm _ _ _,
    show ‖y‖ = 1 from squat_norm _ _ _,pairing,price]
  ring

/-- **Oriented staple covariance**: `W_p(gauge t U) = T(e⁺) W_p(U) T(e⁻)*` with `e = flink p k`. -/
theorem squat_gauge (t : Site n → SUtwo.El) (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) :
    squat (YM.Lattice.gauge t U) p k =
      tq t ((flink p k).1 + step (flink p k).2) * squat U p k * star (tq t (flink p k).1) := by
  obtain ⟨e2, e3, e4⟩ := fin4_succ k
  have hprod : qread (YM.Lattice.gauge t U) p (k + 1) * qread (YM.Lattice.gauge t U) p (k + 2) *
      qread (YM.Lattice.gauge t U) p (k + 3) =
      tq t (fpos p (k + 1)) * (qread U p (k + 1) * qread U p (k + 2) * qread U p (k + 3)) *
        star (tq t (fpos p k)) := by
    rw [qread_gauge, qread_gauge, qread_gauge, e2, e3, e4]
    set A := tq t (fpos p (k + 1)); set B := tq t (fpos p (k + 2)); set C := tq t (fpos p (k + 3))
    set D := tq t (fpos p k)
    rw [show A * qread U p (k + 1) * star B * (B * qread U p (k + 2) * star C) *
        (C * qread U p (k + 3) * star D) =
        A * qread U p (k + 1) * (star B * B) * qread U p (k + 2) * (star C * C) *
          qread U p (k + 3) * star D by noncomm_ring, tq_cancel, tq_cancel]
    noncomm_ring
  have hs := fpos_succ p k
  unfold squat
  rw [hprod]
  unfold flink Step.used
  cases h : (fsteps p k).neg
  · simp only [h, Bool.false_eq_true, if_false, Step.vec] at hs ⊢
    rw [← hs]
  · simp only [h, if_true, Step.vec] at hs ⊢
    rw [sub_add_cancel, show fpos p k - step (fsteps p k).dir = fpos p (k + 1) by rw [hs]; abel]
    simp only [star_mul, star_star]
    noncomm_ring

/-- **Grouped staple covariance**: `s(gauge t U) = T(e⁺) s(U) T(e⁻)*`. -/
theorem sq_gauge (t : Site n → SUtwo.El) (U : Config SUtwo n) (e : Edge (Site n)) :
    sq (YM.Lattice.gauge t U) e = tq t (e.1 + step e.2) * sq U e * star (tq t e.1) := by
  unfold sq
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [squat_gauge, pos_spec e p hp]

lemma sq_gauge_norm (t : Site n → SUtwo.El) (U : Config SUtwo n) (e : Edge (Site n)) :
    ‖sq (YM.Lattice.gauge t U) e‖ = ‖sq U e‖ := by
  rw [sq_gauge, norm_mul, norm_mul, _root_.norm_star, tq_norm, tq_norm]; ring

/-- **Center covariance**: `c(gauge t U) = T(e⁻) c(U) T(e⁺)*`, exactly like the link. -/
theorem cq_gauge (t : Site n → SUtwo.El) (U : Config SUtwo n) (e : Edge (Site n)) :
    cq e (YM.Lattice.gauge t U) = tq t e.1 * cq e U * star (tq t (e.1 + step e.2)) := by
  unfold cq
  rw [sq_gauge_norm, sq_gauge]
  simp only [star_mul, star_star, mul_smul_comm, smul_mul_assoc, mul_assoc]

/-! ### The frame-coupled sweep -/

lemma unit_prod {c y : ℍ[ℝ]} (hc : ‖c‖ = 1) (hy : ‖y‖ = 1) : c * y ∈ S3 := by
  simp [norm_mul, hc, hy]

open Classical in
/-- Heat-bath step with draw `y` (skipped on the null event `s = 0`). -/
def hstep (U : Config SUtwo n) (e : Edge (Site n)) (y : S3) : Config SUtwo n :=
  if h : sq U e ≠ 0 then resamp U e ⟨cq e U * y, unit_prod (cq_norm e U h) (unit_of y)⟩ else U

/-- The frame-conjugated draw `T(e⁺) y T(e⁺)*`. -/
def fdraw (t : Site n → SUtwo.El) (e : Edge (Site n)) (y : S3) : S3 :=
  ⟨tq t (e.1 + step e.2) * y * star (tq t (e.1 + step e.2)), by
    simp [norm_mul, tq_norm, unit_of y]⟩

/-- **Frame-coupled step** for the second replica: draw `fdraw t e y`. -/
def fstep (t : Site n → SUtwo.El) (U' : Config SUtwo n) (e : Edge (Site n)) (y : S3) :
    Config SUtwo n := hstep U' e (fdraw t e y)

/-- **One coupled step preserves the gauge orbit exactly.** -/
theorem fstep_gauge (t : Site n → SUtwo.El) (U : Config SUtwo n) (e : Edge (Site n)) (y : S3) :
    fstep t (YM.Lattice.gauge t U) e y = YM.Lattice.gauge t (hstep U e y) := by
  unfold fstep hstep
  have hiff : sq (YM.Lattice.gauge t U) e ≠ 0 ↔ sq U e ≠ 0 := by
    rw [← norm_pos_iff, ← norm_pos_iff, sq_gauge_norm]
  by_cases h : sq U e ≠ 0
  · rw [dif_pos (hiff.mpr h), dif_pos h]
    funext l
    by_cases hl : l = e
    · subst hl
      unfold resamp
      rw [Function.update_self]
      apply lift_inj
      rw [lift_gauge, Function.update_self, lift_Φ, lift_Φ]
      show cq l (YM.Lattice.gauge t U) * (tq t (l.1 + step l.2) * y * star (tq t (l.1 + step l.2))) =
        tq t l.1 * (cq l U * y) * star (tq t (l.1 + step l.2))
      rw [cq_gauge, gauge_pair (tq_norm t _)]
    · unfold resamp
      rw [Function.update_of_ne hl]
      simp only [YM.Lattice.gauge]
      rw [Function.update_of_ne hl]
  · rw [dif_neg (fun h' => h (hiff.mp h')), dif_neg h]

/-- The first replica's sweep. -/
def hsweep : Config SUtwo n → List (Edge (Site n) × S3) → Config SUtwo n
  | U, [] => U
  | U, (e, y) :: rest => hsweep (hstep U e y) rest

/-- The second replica's frame-coupled sweep. -/
def fsweep (t : Site n → SUtwo.El) : Config SUtwo n → List (Edge (Site n) × S3) → Config SUtwo n
  | U, [] => U
  | U, (e, y) :: rest => fsweep t (fstep t U e y) rest

/-- **Gauge orbits are preserved by the whole coupled sweep**, for every order and every draw. -/
theorem fsweep_gauge (t : Site n → SUtwo.El) (U : Config SUtwo n)
    (steps : List (Edge (Site n) × S3)) :
    fsweep t (YM.Lattice.gauge t U) steps = YM.Lattice.gauge t (hsweep U steps) := by
  induction steps generalizing U with
  | nil => rfl
  | cons st rest ih =>
    obtain ⟨e, y⟩ := st
    simp only [fsweep, hsweep]
    rw [fstep_gauge, ih]

/-- **Gauge-invariant observables agree along the coupled sweep.** -/
theorem fsweep_observable {X : Type*} (F : Config SUtwo n → X) (hF : GaugeInvariant F)
    (t : Site n → SUtwo.El) (U : Config SUtwo n) (steps : List (Edge (Site n) × S3)) :
    F (fsweep t (YM.Lattice.gauge t U) steps) = F (hsweep U steps) := by
  rw [fsweep_gauge]; exact hF t _

/-- **Frame-relative mismatch = gauge-fixed comparison**: with `a = T(e⁻)`, `b = T(e⁺)`,
`‖c(U) y - a* c(U') (b y b*) b‖ = ‖c(U) - c(gauge t⁻¹ U')‖` for every unit `y`. -/
theorem frame_dist (t : Site n → SUtwo.El) (U U' : Config SUtwo n) (e : Edge (Site n)) {y : ℍ[ℝ]}
    (hy : ‖y‖ = 1) :
    ‖cq e U * y - star (tq t e.1) * (cq e U' * (tq t (e.1 + step e.2) * y *
        star (tq t (e.1 + step e.2)))) * tq t (e.1 + step e.2)‖ =
      ‖cq e U - cq e (YM.Lattice.gauge (fun x => (t x)⁻¹) U')‖ := by
  rw [frame_rel (tq_norm t _) hy, cq_gauge]
  have h1 : ∀ x, tq (fun x => (t x)⁻¹) x = star (tq t x) := fun x => lift_inv (t x)
  rw [h1, h1, star_star]

end

end Foundations.Substitutions.WilsonTick.Orient
