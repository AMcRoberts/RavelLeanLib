import Foundations.Substitutions.WilsonTick.BasedReturnProbes
import Foundations.Substitutions.WilsonTick.HolonomyAnchor
import YM.Lattice.Box
import YM.Lattice.Support

/-! The return traces and the change-of-frame defects detect the same
Wilson carrier, including the commuting sector. -/

namespace Foundations.Substitutions.WilsonTick.SU2

open Quaternion
open scoped Quaternion

noncomputable section

/-- The longitudinal trace and transverse return defect are an exact
orthogonal decomposition. They also detect a noncentral commuting
return, where two-return transverse coercivity alone degenerates. -/
theorem return_carrier_identity (u x : ℍ[ℝ]) (hu : ‖u‖ = 1) :
    ‖transport u x - x‖^2 +
      4 * (u.re*x.re-(u*x).re)^2 = 4 * imSq u * imSq x := by
  have point : u.re*x.re-(u*x).re = imDot u x := by
    simp only [Quaternion.re_mul,imDot]
    ring
  rw [point, transport, ← inv_unit _ hu, adjoint_defect_sq u x hu, cross_lagrange]
  ring

/-- A transported distinction invisible to the basic and attached
traces vanishes as soon as one participating return is noncentral. -/
theorem return_carrier_eq_zero (u x : ℍ[ℝ]) (hu : ‖u‖ = 1) (noncentral : 0 < imSq u)
    (fixed : transport u x = x) (silent : x.re = 0) (attached : (u*x).re = 0) :
    x = 0 := by
  have h := return_carrier_identity u x hu
  rw [fixed,sub_self,norm_zero,silent,attached] at h
  have zi : imSq x = 0 := by nlinarith only [h,noncentral,mul_pos (by norm_num : 0 < (4:ℝ)) noncentral]
  have he : ‖x‖^2 = x.re^2 + imSq x := by rw [norm_sq_eq,imSq]; ring
  rw [silent,zi] at he
  exact norm_eq_zero.mp (by nlinarith only [he,norm_nonneg x])

private theorem q_real_mul_comm (r : ℝ) (x : ℍ[ℝ]) : (r : ℍ[ℝ])*x = x*r :=
  Quaternion.coe_commutes r x

private theorem q_unit_mul_star (k : ℍ[ℝ]) (hk : ‖k‖ = 1) : k * star k = 1 := by
  rw [← inv_unit k hk]
  exact mul_inv_cancel₀ (by intro h; simp [h] at hk)

private theorem q_star_unit_mul (k : ℍ[ℝ]) (hk : ‖k‖ = 1) : star k * k = 1 := by
  rw [← inv_unit k hk]
  exact inv_mul_cancel₀ (by intro h; simp [h] at hk)

private theorem transport_eq_of_intertwines {k x y : ℍ[ℝ]} (hk : ‖k‖ = 1)
    (h : k*x = y*k) : transport k x = y := by
  rw [transport,h,mul_assoc,q_unit_mul_star k hk,mul_one]

private theorem transport_real (k x : ℍ[ℝ]) (hk : ‖k‖ = 1) :
    (transport k x).re = x.re := by
  have rc (a b : ℍ[ℝ]) : (a*b).re = (b*a).re := by simp [Quaternion.re_mul]; ring
  unfold transport
  rw [rc (k*x) (star k),← mul_assoc,q_star_unit_mul k hk,one_mul]

private theorem transport_mul (k x y : ℍ[ℝ]) (hk : ‖k‖ = 1) :
    transport k (x*y) = transport k x * transport k y := by
  unfold transport
  have he : (k*x*star k)*(k*y*star k) = k*x*(star k*k)*y*star k := by noncomm_ring
  rw [he,q_star_unit_mul k hk,mul_one,mul_assoc k x y]

private theorem transport_transport (h k x : ℍ[ℝ]) :
    transport h (transport k x) = transport (h*k) x := by
  unfold transport
  rw [star_mul]
  noncomm_ring

private theorem transport_add (k x y : ℍ[ℝ]) :
    transport k (x+y) = transport k x+transport k y := by
  simp [transport,mul_add,add_mul]

private theorem transport_smul (k x : ℍ[ℝ]) (t : ℝ) :
    transport k (t • x) = t • transport k x := by
  simp [transport]

private theorem transport_scalar (k : ℍ[ℝ]) (hk : ‖k‖ = 1) (r : ℝ) :
    transport k r = r := transport_eq_of_intertwines hk (q_real_mul_comm r k).symm

private theorem scalar_add_im (x : ℍ[ℝ]) : (x.re : ℍ[ℝ])+x.im = x := by
  rw [← Quaternion.sub_im_self x]
  abel

private theorem pure_sq_eq {x y : ℍ[ℝ]} (hx : x.re = 0) (hy : y.re = 0)
    (h : ‖x‖^2 = ‖y‖^2) : x*x = y*y := by
  have h' : Quaternion.normSq x = Quaternion.normSq y := by
    simpa [Quaternion.normSq_eq_norm_mul_self,pow_two] using h
  rw [← pow_two,← pow_two,(sq_eq_neg_normSq (a := x)).2 hx,(sq_eq_neg_normSq (a := y)).2 hy,h']

private theorem pure_anticommute {x y : ℍ[ℝ]} (hx : x.re = 0) (hy : y.re = 0)
    (dot : imDot x y = 0) : x*y = -(y*x) := by
  ext <;> simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
    Quaternion.re_neg,Quaternion.imI_neg,Quaternion.imJ_neg,Quaternion.imK_neg,hx,hy] <;>
    unfold imDot at dot <;> nlinarith only [dot]

private theorem norm_unit_intertwiner {x y k : ℍ[ℝ]} (nz : k ≠ 0) (h : k*x = y*k) :
    ∃ q : ℍ[ℝ], ‖q‖ = 1 ∧ transport q x = y := by
  let q := ‖k‖⁻¹ • k
  have qn : ‖q‖ = 1 := by
    unfold q
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr nz).ne'
  have e : q*x = y*q := by simp only [q,smul_mul_assoc,mul_smul_comm,h]
  exact ⟨q,qn,transport_eq_of_intertwines qn e⟩

private theorem exists_pure_perp (x : ℍ[ℝ]) : ∃ a : ℍ[ℝ], a ≠ 0 ∧ a.re = 0 ∧ imDot a x = 0 := by
  by_cases h : x.imI = 0 ∧ x.imJ = 0
  · refine ⟨⟨0,1,0,0⟩,?_ ,rfl,by simp [imDot,h.1]⟩
    intro he
    have z := congrArg (fun w : ℍ[ℝ] => w.imI) he
    change (1 : ℝ) = 0 at z
    norm_num at z
  · let a : ℍ[ℝ] := ⟨0,-x.imJ,x.imI,0⟩
    refine ⟨a,?_,rfl,by unfold a imDot; simp; ring⟩
    intro hz
    have hJ := congrArg (fun w : ℍ[ℝ] => w.imI) hz
    have hI := congrArg (fun w : ℍ[ℝ] => w.imJ) hz
    exact h ⟨by simpa [a] using hI,by simpa [a] using hJ⟩

/-- Equality of real part and length gives a single frame aligning
one return. The antipodal case uses a perpendicular imaginary axis. -/
theorem align_one_return (x y : ℍ[ℝ]) (hRe : x.re = y.re) (hNorm : ‖x‖^2 = ‖y‖^2) :
    ∃ k : ℍ[ℝ], ‖k‖ = 1 ∧ transport k x = y := by
  let p := x.im
  let q := y.im
  have hp : p.re = 0 := rfl
  have hq : q.re = 0 := rfl
  have pn : ‖p‖^2 = ‖q‖^2 := by
    have e (w : ℍ[ℝ]) : ‖w.im‖^2 = ‖w‖^2 - w.re^2 := by
      rw [norm_sq_eq,norm_sq_eq w]
      simp only [Quaternion.re_im,Quaternion.imI_im,Quaternion.imJ_im,Quaternion.imK_im]
      ring
    rw [e,e,hNorm,hRe]
  have square : p*p = q*q := pure_sq_eq hp hq pn
  have core : ∃ k : ℍ[ℝ], ‖k‖ = 1 ∧ transport k p = q := by
    by_cases nz : q+p = 0
    · have qn : q = -p := eq_neg_of_add_eq_zero_left nz
      obtain ⟨a,ha,ar,perp⟩ := exists_pure_perp p
      apply norm_unit_intertwiner ha
      rw [qn,neg_mul]
      exact pure_anticommute ar hp perp
    · apply norm_unit_intertwiner nz
      rw [add_mul,mul_add,square,add_comm]
  obtain ⟨k,hk,h⟩ := core
  refine ⟨k,hk,?_⟩
  calc
    _ = transport k ((x.re : ℍ[ℝ])+p) := by rw [show (x.re : ℍ[ℝ])+p = x from scalar_add_im x]
    _ = _ := by rw [transport_add,transport_scalar k hk,h,hRe]; exact scalar_add_im y

/-- A single noncentral return, with its observed trace kept, excludes
a silent conserved direction even when all the other returns commute. -/
theorem return_carrier_of_all_reads (u x y : ℍ[ℝ]) (hu : ‖u‖ = 1) (nc : 0 < imSq u)
    (commX : u*x = x*u) (commY : u*y = y*u)
    (tr : x.re = y.re) (attach : (u*x).re = (u*y).re) : x=y := by
  let d := x-y
  have move : u*d = d*u := by simp only [d,mul_sub,sub_mul,commX,commY]
  have e := return_carrier_eq_zero u d hu nc (transport_eq_of_intertwines hu move)
    (by simp [d,tr]) (by simp [d,mul_sub,attach])
  exact sub_eq_zero.mp e

private theorem align_perpendicular_to_axis (p x y : ℍ[ℝ]) (hp₀ : p ≠ 0)
    (hp : p.re = 0) (hx : x.re = 0) (hy : y.re = 0)
    (px : imDot p x = 0) (py : imDot p y = 0)
    (hn : ‖x‖^2 = ‖y‖^2) :
    ∃ a : ℍ[ℝ], ‖a‖ = 1 ∧ transport a x = y ∧ transport a p = p := by
  by_cases zero : x=0
  · subst x
    have hy₀ : y = 0 := norm_eq_zero.mp (by simpa using hn.symm)
    subst y
    exact ⟨1,by simp,by simp [transport],by simp [transport]⟩
  have ax := pure_anticommute hp hx px
  have ay := pure_anticommute hp hy py
  have square := pure_sq_eq hx hy hn
  have core : ∃ k : ℍ[ℝ], k ≠ 0 ∧ k*x = y*k ∧ k*p = p*k := by
    by_cases small : y+x=0
    · have ny : y = -x := eq_neg_of_add_eq_zero_left small
      exact ⟨p,hp₀,by rw [ny,neg_mul]; exact ax,rfl⟩
    · refine ⟨(y+x)*x,mul_ne_zero small zero,?_,?_⟩
      · rw [← mul_assoc y (y+x) x]
        congr 1
        rw [add_mul,mul_add,square,add_comm]
      · have left : p*(y+x) = -((y+x)*p) := by rw [mul_add,add_mul,ax,ay,neg_add]
        calc
          _ = (y+x)*(x*p) := by rw [mul_assoc]
          _ = (y+x)*(-(p*x)) := by rw [ax,neg_neg]
          _ = -(((y+x)*p)*x) := by noncomm_ring
          _ = (p*(y+x))*x := by rw [left,neg_mul]
          _ = _ := by rw [mul_assoc]
  obtain ⟨k,kn,kx,kp⟩ := core
  let a := ‖k‖⁻¹ • k
  have na : ‖a‖ = 1 := by
    unfold a
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr kn).ne'
  refine ⟨a,na,transport_eq_of_intertwines na ?_,transport_eq_of_intertwines na ?_⟩
  · simp only [a,smul_mul_assoc,mul_smul_comm,kx]
  · simp only [a,smul_mul_assoc,mul_smul_comm,kp]

private theorem imSq_nonneg (p : ℍ[ℝ]) : 0 ≤ imSq p := by unfold imSq; positivity

private theorem imSq_zero_im {p : ℍ[ℝ]} (h : imSq p = 0) : p.im = 0 := by
  have e : ‖p.im‖^2 = imSq p := by
    rw [norm_sq_eq]
    simp [imSq,Quaternion.imI_im,Quaternion.imJ_im,Quaternion.imK_im]
  exact norm_eq_zero.mp (by simpa [h] using e)

private theorem imSq_im (p : ℍ[ℝ]) : imSq p.im = imSq p := by
  simp only [imSq,Quaternion.imI_im,Quaternion.imJ_im,Quaternion.imK_im]

private theorem imSq_from_norm (p : ℍ[ℝ]) : ‖p‖^2 = p.re^2+imSq p := by rw [norm_sq_eq,imSq]; ring

private theorem imDot_trace (p x : ℍ[ℝ]) : imDot p x = p.re*x.re-(p*x).re := by
  simp [imDot,Quaternion.re_mul]
  ring

private theorem align_second_return (p x y : ℍ[ℝ]) (np : 0 < imSq p)
    (hRe : x.re = y.re) (hNorm : ‖x‖^2 = ‖y‖^2) (hDot : imDot p x = imDot p y) :
    ∃ a : ℍ[ℝ], ‖a‖ = 1 ∧ transport a p = p ∧ transport a x = y := by
  let q := p.im
  let t := imDot p x / imSq p
  let X := x.im - t • q
  let Y := y.im - t • q
  have cal : t * imSq p = imDot p x := div_mul_cancel₀ _ np.ne'
  have qnz : q ≠ 0 := by
    intro h
    have eq : imSq p = 0 := by rw [← imSq_im p,show p.im = 0 from h]; simp [imSq]
    linarith only [eq,np]
  have pureX : X.re = 0 := by simp [X,q,Quaternion.re_smul]
  have pureY : Y.re = 0 := by simp [Y,q,Quaternion.re_smul]
  have dotX : imDot q X = 0 := by
    have e : imDot q X = imDot p x - t*imSq p := by
      simp only [imDot,imSq,X,q,Quaternion.imI_sub,Quaternion.imJ_sub,Quaternion.imK_sub,
        Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
        Quaternion.imI_im,Quaternion.imJ_im,Quaternion.imK_im]; ring
    rw [e,cal,sub_self]
  have dotY : imDot q Y = 0 := by
    have e : imDot q Y = imDot p y - t*imSq p := by
      simp only [imDot,imSq,Y,q,Quaternion.imI_sub,Quaternion.imJ_sub,Quaternion.imK_sub,
        Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
        Quaternion.imI_im,Quaternion.imJ_im,Quaternion.imK_im]; ring
    rw [e,cal,hDot,sub_self]
  have cs (w : ℍ[ℝ]) : imSq (w.im - t • q) =
      imSq w - 2*t*imDot p w + t^2*imSq p := by
    simp only [imDot,imSq,q,Quaternion.imI_sub,Quaternion.imJ_sub,Quaternion.imK_sub,
      Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
      Quaternion.imI_im,Quaternion.imJ_im,Quaternion.imK_im]; ring
  have h : ‖X‖^2 = ‖Y‖^2 := by
    rw [imSq_from_norm,imSq_from_norm Y,pureX,pureY]
    change 0^2 + imSq (x.im-t • q) = 0^2 + imSq (y.im-t • q)
    rw [cs,cs,hDot]
    have eq : imSq x = imSq y := by
      rw [imSq_from_norm,imSq_from_norm y,hRe] at hNorm
      linarith only [hNorm]
    rw [eq]
  obtain ⟨a,ha,eX,eq⟩ := align_perpendicular_to_axis q X Y qnz rfl pureX pureY dotX dotY h
  refine ⟨a,ha,?_,?_⟩
  · rw [← scalar_add_im p,transport_add,transport_scalar a ha]
    exact congrArg (fun z : ℍ[ℝ] => (p.re : ℍ[ℝ])+z) eq
  · have rep (w : ℍ[ℝ]) : (w.re : ℍ[ℝ]) + ((w.im-t • q)+t • q) = w := by
      rw [sub_add_cancel,scalar_add_im]
    rw [← rep x,transport_add,transport_scalar a ha,transport_add,transport_smul,eq]
    change (x.re : ℍ[ℝ]) + (transport a X+t • q) = y
    rw [eX,hRe]
    exact rep y

private theorem transport_ne_commute {k x y : ℍ[ℝ]} (hk : ‖k‖ = 1)
    (h : x*y ≠ y*x) : transport k x*transport k y ≠ transport k y*transport k x := by
  intro e
  rw [← transport_mul k x y hk,← transport_mul k y x hk] at e
  have d := transport_dist k (x*y) (y*x) hk
  rw [e,sub_self,norm_zero] at d
  exact h (sub_eq_zero.mp (norm_eq_zero.mp d.symm))

private theorem return_family_align_from_selected {I : Type*} [DecidableEq I]
    (A B : I → ℍ[ℝ]) (J : Finset I) (i : I) (hi : i ∈ J) (ni : 0 < imSq (A i))
    (branch : (∃ j ∈ J, A i*A j ≠ A j*A i) ∨ ∀ j, A i*A j = A j*A i)
    (single : ∀ j, (A j).re = (B j).re)
    (diag : ∀ j, (A j*A j).re = (B j*B j).re)
    (pair : ∀ j ∈ J, ∀ l, (A j*A l).re = (B j*B l).re)
    (triple : ∀ j ∈ J, ∀ l ∈ J, ∀ t, (A j*A l*A t).re = (B j*B l*B t).re) :
    ∃ q : ℍ[ℝ], ‖q‖ = 1 ∧ ∀ j, transport q (A j) = B j := by
  have sizes (i : I) : imSq (A i) = imSq (B i) := by
    have h := diag i
    simp only [Quaternion.re_mul] at h
    unfold imSq
    rw [single i] at h
    linarith only [h]
  have norms (i : I) : ‖A i‖^2 = ‖B i‖^2 := by
    rw [imSq_from_norm,imSq_from_norm (B i),single i,sizes i]
  obtain ⟨k,hk,first⟩ := align_one_return (A i) (B i) (single i) (norms i)
  let U := fun j => transport k (A j)
  have re (j : I) : (U j).re = (B j).re := (transport_real k (A j) hk).trans (single j)
  have pr (j l : I) (tests : j ∈ J ∨ j = l) : (U j*U l).re = (B j*B l).re := by
    unfold U
    rw [← transport_mul k _ _ hk,transport_real k _ hk]
    exact tests.elim (fun h => pair j h l) (fun h => h ▸ diag j)
  have sz (j : I) : imSq (U j) = imSq (B j) := by
    have h := pr j j (.inr rfl)
    simp only [Quaternion.re_mul] at h
    unfold imSq
    rw [re j] at h
    linarith only [h]
  have un (j : I) : ‖U j‖^2 = ‖B j‖^2 := by
    rw [imSq_from_norm,imSq_from_norm (B j),re,sz]
  have d (j l : I) (hj : j ∈ J) : imDot (U j) (U l) = imDot (B j) (B l) := by
    rw [imDot_trace,imDot_trace,re,re,pr j l (.inl hj)]
  have pos : 0 < imSq (B i) := by rwa [← sizes i]
  rcases branch with ⟨j,hj,nj⟩ | commute
  · have dot : imDot (B i) (U j) = imDot (B i) (B j) := by
      have h := d i j hi
      rwa [show U i = B i from first] at h
    obtain ⟨a,ha,hp,hh⟩ := align_second_return (B i) (U j) (B j) pos (re j) (un j) dot
    refine ⟨a*k,by rw [norm_mul,ha,hk,mul_one],fun l => ?_⟩
    let V := fun l => transport a (U l)
    have fi : V i = B i := by unfold V; rw [show U i = B i from first,hp]
    have fj : V j = B j := hh
    have nc' : B i*B j ≠ B j*B i := by
      rw [← fi,← fj]
      exact transport_ne_commute ha (transport_ne_commute hk nj)
    have r₀ : (V l).re = (B l).re := (transport_real a (U l) ha).trans (re l)
    have r₁ : (B i*V l).re = (B i*B l).re := by
      calc
        _ = (V i*V l).re := by rw [fi]
        _ = (U i*U l).re := by unfold V; rw [← transport_mul a _ _ ha,transport_real a _ ha]
        _ = (B i*B l).re := pr i l (.inl hi)
    have r₂ : (B j*V l).re = (B j*B l).re := by
      calc
        _ = (V j*V l).re := by rw [fj]
        _ = (U j*U l).re := by unfold V; rw [← transport_mul a _ _ ha,transport_real a _ ha]
        _ = _ := pr j l (.inl hj)
    have r₃ : (B i*B j*V l).re = (B i*B j*B l).re := by
      calc
        _ = (V i*V j*V l).re := by rw [fi,fj]
        _ = (U i*U j*U l).re := by unfold V; simp_rw [← transport_mul a _ _ ha]; rw [transport_real a _ ha]
        _ = (A i*A j*A l).re := by unfold U; simp_rw [← transport_mul k _ _ hk]; rw [transport_real k _ hk]
        _ = _ := triple i hi j hj l
    rw [← transport_transport]
    apply return_trace_probe_injective nc'
    funext m
    fin_cases m <;> simp [returnTraceProbe,V] at r₀ r₁ r₂ r₃ ⊢ <;> assumption
  · refine ⟨k,hk,fun j => ?_⟩
    have csU : B i*U j = U j*B i := by
      rw [← first]
      unfold U
      rw [← transport_mul k _ _ hk,← transport_mul k _ _ hk,commute j]
    have csB : B i*B j = B j*B i := by
      have eq : ‖cross (U i) (U j)‖^2 = ‖cross (B i) (B j)‖^2 := by
        rw [cross_lagrange,cross_lagrange,sz,sz,d i j hi]
      have uz : cross (U i) (U j) = 0 := by
        unfold cross
        rw [show U i = B i from first,csU,sub_self,smul_zero]
      rw [uz,norm_zero,zero_pow (by norm_num)] at eq
      have bz : cross (B i) (B j) = 0 := norm_eq_zero.mp (by simpa using eq.symm)
      exact sub_eq_zero.mp (by rw [comm_eq_cross,bz,smul_zero])
    let p := B i
    let z := U j - B j
    have pc : p*z = z*p := by simp only [p,z,mul_sub,sub_mul,csU,csB]
    have pr1 : z.re = 0 := by simp [z,re]
    have pr2 : (p*z).re = 0 := by
      have h := pr i j (.inl hi)
      rw [show U i = B i from first] at h
      simp [p,z,mul_sub,h]
    have eq : ‖p*z-z*p‖^2 + 4*imDot p z^2 = 4*imSq p*imSq z := by
      rw [comm_eq_cross,norm_smul,mul_pow,cross_lagrange]
      norm_num
      ring
    have d0 : imDot p z = 0 := by rw [imDot_trace,pr1,pr2]; ring
    rw [pc,d0,sub_self,norm_zero] at eq
    have zi : imSq z = 0 := by
      have hz := mul_pos (by norm_num : (0:ℝ)<4) pos
      nlinarith only [eq,hz]
    have hn := imSq_from_norm z
    rw [pr1,zi] at hn
    have zd : z = 0 := norm_eq_zero.mp (by nlinarith only [hn,norm_nonneg z])
    exact sub_eq_zero.mp zd


/-- A based-return family chooses its reference returns before a
candidate extension is compared with it. At most two returns suffice:
one noncentral axis and, if present, a noncommuting return. Singles,
squares, and tests against those references force a common frame for
every candidate, independently of the size of the family. -/
theorem return_family_select_anchors {I : Type*} (A : I → ℍ[ℝ]) :
    ∃ J : Finset I, J.card ≤ 2 ∧
      ∀ B : I → ℍ[ℝ],
        (∀ i, (A i).re = (B i).re) →
        (∀ i, (A i*A i).re = (B i*B i).re) →
        (∀ i ∈ J, ∀ j, (A i*A j).re = (B i*B j).re) →
        (∀ i ∈ J, ∀ j ∈ J, ∀ k, (A i*A j*A k).re = (B i*B j*B k).re) →
        ∃ q : ℍ[ℝ], ‖q‖ = 1 ∧ ∀ i, transport q (A i) = B i := by
  classical
  by_cases nc : ∃ i, 0 < imSq (A i)
  · by_cases twist : ∃ i j, A i*A j ≠ A j*A i
    · obtain ⟨i,j,h⟩ := twist
      have ni : 0 < imSq (A i) := by
        by_contra! hn
        have e := scalar_add_im (A i)
        rw [imSq_zero_im (le_antisymm hn (imSq_nonneg _)), add_zero] at e
        apply h
        rw [← e]
        exact q_real_mul_comm _ _
      let J : Finset I := {i,j}
      have hi : i ∈ J := by simp [J]
      have hj : j ∈ J := by simp [J]
      refine ⟨J, ?_, fun B hs hd hp ht =>
        return_family_align_from_selected A B J i hi ni (.inl ⟨j,hj,h⟩) hs hd hp ht⟩
      exact (Finset.card_insert_le _ _).trans (by simp)
    · obtain ⟨i,ni⟩ := nc
      have commute (j : I) : A i*A j = A j*A i := by
        by_contra h
        exact twist ⟨i,j,h⟩
      exact ⟨{i}, by simp, fun B hs hd hp ht =>
        return_family_align_from_selected A B {i} i (by simp) ni (.inr commute) hs hd hp ht⟩
  · refine ⟨∅, by simp, ?_⟩
    intro B single diag _ _
    refine ⟨1,by simp,fun i => ?_⟩
    have hA : imSq (A i) = 0 :=
      le_antisymm (le_of_not_gt (fun h => nc ⟨i,h⟩)) (imSq_nonneg _)
    have hB : imSq (B i) = 0 := by
      have h := diag i
      simp only [Quaternion.re_mul] at h
      unfold imSq at hA ⊢
      rw [single i] at h
      linarith only [h,hA]
    have x := scalar_add_im (A i)
    have y := scalar_add_im (B i)
    rw [imSq_zero_im hA,add_zero] at x
    rw [imSq_zero_im hB,add_zero] at y
    simp only [transport,one_mul,star_one,mul_one]
    rw [← x,← y,single]

/-- Traces of single, paired and triple based returns determine the
whole quaternion family in one shared frame. -/
theorem return_family_align {I : Type*} (A B : I → ℍ[ℝ])
    (single : ∀ i, (A i).re = (B i).re)
    (pair : ∀ i j, (A i*A j).re = (B i*B j).re)
    (triple : ∀ i j k, (A i*A j*A k).re = (B i*B j*B k).re) :
    ∃ q : ℍ[ℝ], ‖q‖ = 1 ∧ ∀ i, transport q (A i) = B i := by
  obtain ⟨_,_,step⟩ := return_family_select_anchors A
  exact step B single (fun i => pair i i) (fun i _ j => pair i j)
    (fun i _ j _ k => triple i j k)



section Wilson

open YM YM.Lattice YM.Wilson YM.Next.Foundations
open Bridge Orient

variable {n : Side}

def torusPathFrom (b x : Site n) : Walk :=
  route 0 (Lattice.lift (x-b)) (Equiv.refl _)

private theorem stop_translate_path (a x : Site n) (w : Walk) :
    stop (a+x) w = a + stop x w := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    simp only [stop]
    rw [add_assoc,ih]

private theorem torusPathFrom_end (b x : Site n) : stop b (torusPathFrom b x) = x := by
  have h := wrap_stop_cover (n := n) 0 (torusPathFrom b x)
  rw [show stop (0 : Cover) (torusPathFrom b x) = Lattice.lift (x-b) from route_end _ _ _,
    wrap_lift,map_zero] at h
  calc
    _ = b + stop 0 (torusPathFrom b x) := by simpa only [add_zero] using stop_translate_path b 0 _
    _ = x := by rw [← h,add_sub_cancel]

/-- A based return can use a shortest choice of lift in each
coordinate. The bound uses the actual separation on the torus. -/
theorem torusPathFrom_length (b x : Site n) :
    (torusPathFrom b x).length ≤ 4 * separation b x := by
  have part (l : List Axis) :
      (axisRoute 0 (Lattice.lift (x-b)) l).length ≤ l.length * separation b x := by
    induction l with
    | nil => simp [axisRoute]
    | cons i l ih =>
      have len : (axisRoute 0 (Lattice.lift (x-b)) (i::l)).length =
          (Lattice.lift (x-b) i).natAbs + (axisRoute 0 (Lattice.lift (x-b)) l).length := by
        simp [axisRoute,straight]
      have h : (Lattice.lift (x-b) i).natAbs ≤ separation b x := by
        rw [separation_comm b x]
        exact component_le (x-b) i
      rw [len,List.length_cons,Nat.add_mul,one_mul]
      omega
  simpa only [torusPathFrom,route,allAxes,List.length_map,List.length_finRange]
    using part (allAxes (Equiv.refl _))

/-- The closed path from the common base to the source of a link,
across the link, then back from its target. This includes links
crossing the periodic seam. -/
def basedLinkWalk (b : Site n) (e : Edge (Site n)) : Walk :=
  torusPathFrom b e.1 ++ ([posDir e.2] ++ reverse (torusPathFrom b (e.1+step e.2)))

theorem based_link_walk_closed (b : Site n) (e : Edge (Site n)) :
    stop b (basedLinkWalk b e) = b := by
  unfold basedLinkWalk
  rw [stop_append,torusPathFrom_end,stop_append]
  change stop (e.1+step e.2) (reverse (torusPathFrom b (e.1+step e.2))) = b
  calc
    _ = stop (stop b (torusPathFrom b (e.1+step e.2))) (reverse (torusPathFrom b (e.1+step e.2))) := by
      rw [torusPathFrom_end]
    _ = b := reverse_stop _ _

theorem basedLinkWalk_length (b : Site n) (e : Edge (Site n)) (m : ℕ)
    (lo : separation b e.1 ≤ m) (hi : separation b (e.1+step e.2) ≤ m) :
    (basedLinkWalk b e).length ≤ 8*m+1 := by
  have h₁ := (torusPathFrom_length b e.1).trans (Nat.mul_le_mul_left _ lo)
  have h₂ := (torusPathFrom_length b (e.1+step e.2)).trans (Nat.mul_le_mul_left _ hi)
  simp only [basedLinkWalk,List.length_append,List.length_singleton,reverse,
    List.length_map,List.length_reverse]
  omega

theorem based_link_travel (U : Config SUtwo n) (b : Site n) (e : Edge (Site n)) :
    travel U b (basedLinkWalk b e) =
      travel U b (torusPathFrom b e.1) * U e * (travel U b (torusPathFrom b (e.1+step e.2)))⁻¹ := by
  unfold basedLinkWalk
  rw [travel_append,torusPathFrom_end,travel_append]
  change travel U b (torusPathFrom b e.1) * (U e * 1 *
    travel U (e.1+step e.2) (reverse (torusPathFrom b (e.1+step e.2)))) = _
  have h := travel_reverse (torusPathFrom b (e.1+step e.2)) U b
  rw [torusPathFrom_end] at h
  rw [h,mul_one,mul_assoc]

private theorem gauge_of_aligned_based_returns (U V : Config SUtwo n) (b : Site n)
    (q : ℍ[ℝ]) (hq : ‖q‖ = 1)
    (align : ∀ e : Edge (Site n),
      transport q (Orient.lift (travel U b (basedLinkWalk b e))) =
        (Orient.lift (travel V b (basedLinkWalk b e)) : ℍ[ℝ])) :
    ∃ t : Site n → SUtwo.El, Lattice.gauge t U = V := by
  let u : S3 := ⟨q,by rw [S3,Metric.mem_sphere,dist_zero_right,hq]⟩
  let k := Φ u
  have con (e : Edge (Site n)) : k*travel U b (basedLinkWalk b e)*k⁻¹ = travel V b (basedLinkWalk b e) := by
    apply lift_inj
    rw [lift_mul,lift_mul,lift_inv,show Orient.lift k = u from lift_Φ u]
    exact (by simpa only [transport,inv_unit q hq] using align e)
  let P := fun (W : Config SUtwo n) x => travel W b (torusPathFrom b x)
  let t := fun x => (P V x)⁻¹ * k * P U x
  refine ⟨t,funext fun e => ?_⟩
  have p (W : Config SUtwo n) :
      travel W b (basedLinkWalk b e) = P W e.1 * W e * (P W (e.1+step e.2))⁻¹ :=
    based_link_travel W b e
  calc
    _ = (P V e.1)⁻¹ * (k*travel U b (basedLinkWalk b e)*k⁻¹) * P V (e.1+step e.2) := by
      rw [p U]
      unfold Lattice.gauge t
      group
    _ = _ := by rw [con e,p V]; group

/-- Single, paired and triple Wilson reads of the based links separate
physical gauge orbits on the whole torus, including flat configurations. -/
theorem gauge_of_based_link_traces (U V : Config SUtwo n) (b : Site n)
    (single : ∀ e, SUtwo.price (travel U b (basedLinkWalk b e)) =
      SUtwo.price (travel V b (basedLinkWalk b e)))
    (pair : ∀ e f, SUtwo.price (travel U b (basedLinkWalk b e ++ basedLinkWalk b f)) =
      SUtwo.price (travel V b (basedLinkWalk b e ++ basedLinkWalk b f)))
    (triple : ∀ e f g, SUtwo.price (travel U b
      (basedLinkWalk b e ++ basedLinkWalk b f ++ basedLinkWalk b g)) =
      SUtwo.price (travel V b (basedLinkWalk b e ++ basedLinkWalk b f ++ basedLinkWalk b g))) :
    ∃ t : Site n → SUtwo.El, Lattice.gauge t U = V := by
  let L := fun (W : Config SUtwo n) e => travel W b (basedLinkWalk b e)
  let A := fun e => (Orient.lift (L U e) : ℍ[ℝ])
  let B := fun e => (Orient.lift (L V e) : ℍ[ℝ])
  have acc (x : SUtwo.El) : (Orient.lift x : ℍ[ℝ]).re = 1-SUtwo.price x := by
    have hh := price_Φ (Orient.lift x)
    rw [Φ_lift] at hh
    linarith only [hh]
  have l₁ (e : Edge (Site n)) : (A e).re = (B e).re := by
    unfold A B L
    rw [acc,acc,single]
  have l₂ (e f : Edge (Site n)) : (A e*A f).re = (B e*B f).re := by
    have eq := pair e f
    simp_rw [travel_append,based_link_walk_closed] at eq
    change (Orient.lift (L U e) * Orient.lift (L U f) : ℍ[ℝ]).re =
      (Orient.lift (L V e) * Orient.lift (L V f) : ℍ[ℝ]).re
    rw [← lift_mul,← lift_mul,acc,acc]
    exact congrArg (fun r : ℝ => 1-r) eq
  have l₃ (e f g : Edge (Site n)) : (A e*A f*A g).re = (B e*B f*B g).re := by
    have eq := triple e f g
    simp_rw [travel_append,based_link_walk_closed,stop_append,based_link_walk_closed] at eq
    change (Orient.lift (L U e) * Orient.lift (L U f) * Orient.lift (L U g) : ℍ[ℝ]).re =
      (Orient.lift (L V e) * Orient.lift (L V f) * Orient.lift (L V g) : ℍ[ℝ]).re
    simp_rw [← lift_mul,acc]
    exact congrArg (fun r : ℝ => 1-r) eq
  obtain ⟨q,hq,align⟩ := return_family_align A B l₁ l₂ l₃
  exact gauge_of_aligned_based_returns U V b q hq align

/-- Select references from the first Wilson return family at the
common base. Every candidate returning to that base and agreeing
with these anchored reads belongs to the same gauge orbit. This
includes all based links across the periodic seam. -/
theorem gauge_select_based_return_anchors (U : Config SUtwo n) (b : Site n) :
    ∃ J : Finset (Edge (Site n)), J.card ≤ 2 ∧ ∀ V : Config SUtwo n,
      (∀ e, SUtwo.price (travel U b (basedLinkWalk b e)) =
        SUtwo.price (travel V b (basedLinkWalk b e))) →
      (∀ i ∈ J, ∀ e,
        SUtwo.price (travel U b (basedLinkWalk b i ++ basedLinkWalk b e)) =
          SUtwo.price (travel V b (basedLinkWalk b i ++ basedLinkWalk b e))) →
      (∀ i ∈ J, ∀ j ∈ J, ∀ e,
        SUtwo.price (travel U b (basedLinkWalk b i ++ basedLinkWalk b j ++ basedLinkWalk b e)) =
          SUtwo.price (travel V b (basedLinkWalk b i ++ basedLinkWalk b j ++ basedLinkWalk b e))) →
      ∃ t : Site n → SUtwo.El, Lattice.gauge t U = V := by
  let L := fun (W : Config SUtwo n) e => travel W b (basedLinkWalk b e)
  let A := fun e => (Orient.lift (L U e) : ℍ[ℝ])
  obtain ⟨J,hJ,extend⟩ := return_family_select_anchors A
  refine ⟨J,hJ,fun V hs hp ht => ?_⟩
  let B := fun e => (Orient.lift (L V e) : ℍ[ℝ])
  have acc (u : SUtwo.El) : (Orient.lift u : ℍ[ℝ]).re = 1-SUtwo.price u := by
    have h := price_Φ (Orient.lift u)
    rw [Φ_lift] at h
    linarith only [h]
  have single (e : Edge (Site n)) : (A e).re = (B e).re := by
    unfold A B L
    rw [acc,acc,hs]
  have diag (e : Edge (Site n)) : (A e*A e).re = (B e*B e).re := by
    have normA : ‖A e‖ = 1 := lift_norm _
    have normB : ‖B e‖ = 1 := lift_norm _
    have a := imSq_from_norm (A e)
    have b := imSq_from_norm (B e)
    rw [normA,single] at a
    rw [normB] at b
    simp only [Quaternion.re_mul, single]
    unfold imSq at a b
    nlinarith only [a,b]
  have pair (i : Edge (Site n)) (hi : i ∈ J) (e : Edge (Site n)) :
      (A i*A e).re = (B i*B e).re := by
    have eq := hp i hi e
    simp_rw [travel_append,based_link_walk_closed] at eq
    change (Orient.lift (L U i) * Orient.lift (L U e) : ℍ[ℝ]).re =
      (Orient.lift (L V i) * Orient.lift (L V e) : ℍ[ℝ]).re
    rw [← lift_mul,← lift_mul,acc,acc]
    exact congrArg (fun r : ℝ => 1-r) eq
  have triple (i : Edge (Site n)) (hi : i ∈ J) (j : Edge (Site n)) (hj : j ∈ J)
      (e : Edge (Site n)) : (A i*A j*A e).re = (B i*B j*B e).re := by
    have eq := ht i hi j hj e
    simp_rw [travel_append,based_link_walk_closed,stop_append,based_link_walk_closed] at eq
    change (Orient.lift (L U i) * Orient.lift (L U j) * Orient.lift (L U e) : ℍ[ℝ]).re =
      (Orient.lift (L V i) * Orient.lift (L V j) * Orient.lift (L V e) : ℍ[ℝ]).re
    simp_rw [← lift_mul,acc]
    exact congrArg (fun r : ℝ => 1-r) eq
  obtain ⟨q,hq,h⟩ := extend B single diag pair triple
  exact gauge_of_aligned_based_returns U V b q hq h

/-- Equality of all based loop traces permits no remaining
gauge-invariant distinction of the two Wilson configurations. -/
theorem gauge_of_based_loop_traces (U V : Config SUtwo n) (b : Site n)
    (read : ∀ p : Walk, stop b p = b → SUtwo.price (travel U b p) = SUtwo.price (travel V b p)) :
    ∃ t : Site n → SUtwo.El, Lattice.gauge t U = V := by
  apply gauge_of_based_link_traces U V b
  · exact fun e => read _ (based_link_walk_closed b e)
  · intro e f
    apply read
    simp only [stop_append,based_link_walk_closed]
  · intro e f g
    apply read
    simp only [stop_append,based_link_walk_closed]

/-- Read a family of links in one reference frame. The reference
paths are shared by every member, so the relative orientation of
two sheets is retained. -/
def framedBasedReturn {I : Type*} (R : Config SUtwo n) (F : I → Config SUtwo n)
    (b : Site n) (p : I × Edge (Site n)) : SUtwo.El :=
  let e := p.2
  travel R b (torusPathFrom b e.1) * F p.1 e *
    (travel R b (torusPathFrom b (e.1+step e.2)))⁻¹

/-- An anchored family can be extended in only one common gauge.
The frame is simultaneous across the sheets, so this can be used
at the two ends of an exchange without choosing a new frame for
each member of the collar quartet. -/
theorem select_simultaneous_return_anchors {I : Type*}
    (R : Config SUtwo n) (U : I → Config SUtwo n) (b : Site n) :
    let A := fun p => (Orient.lift (framedBasedReturn R U b p) : ℍ[ℝ])
    ∃ J : Finset (I × Edge (Site n)), J.card ≤ 2 ∧
      ∀ (S : Config SUtwo n) (V : I → Config SUtwo n),
        let B := fun p => (Orient.lift (framedBasedReturn S V b p) : ℍ[ℝ])
        (∀ p, (A p).re = (B p).re) →
        (∀ p ∈ J, ∀ q, (A p*A q).re = (B p*B q).re) →
        (∀ p ∈ J, ∀ q ∈ J, ∀ r, (A p*A q*A r).re = (B p*B q*B r).re) →
        ∃ t : Site n → SUtwo.El, ∀ i, Lattice.gauge t (U i) = V i := by
  intro A
  obtain ⟨J,hJ,extend⟩ := return_family_select_anchors A
  refine ⟨J,hJ,?_⟩
  intro S V B hs hp ht
  have diag (p : I × Edge (Site n)) : (A p*A p).re = (B p*B p).re := by
    have normA : ‖A p‖ = 1 := lift_norm _
    have normB : ‖B p‖ = 1 := lift_norm _
    have a := imSq_from_norm (A p)
    have b := imSq_from_norm (B p)
    rw [normA,hs] at a
    rw [normB] at b
    simp only [Quaternion.re_mul, hs]
    unfold imSq at a b
    nlinarith only [a,b]
  obtain ⟨q,hq,align⟩ := extend B hs diag hp ht
  let u : S3 := ⟨q,by rw [S3,Metric.mem_sphere,dist_zero_right,hq]⟩
  let k := Φ u
  let P (W : Config SUtwo n) x := travel W b (torusPathFrom b x)
  refine ⟨fun x => (P S x)⁻¹ * k * P R x,fun i => funext fun e => ?_⟩
  have h : k * framedBasedReturn R U b (i,e) * k⁻¹ =
      framedBasedReturn S V b (i,e) := by
    apply lift_inj
    rw [lift_mul,lift_mul,lift_inv,show Orient.lift k = u from lift_Φ u]
    exact (by simpa only [transport,inv_unit q hq] using align (i,e))
  change k * (P R e.1 * U i e * (P R (e.1+step e.2))⁻¹) * k⁻¹ =
    P S e.1 * V i e * (P S (e.1+step e.2))⁻¹ at h
  calc
    _ = (P S e.1)⁻¹ * (k * (P R e.1 * U i e * (P R (e.1+step e.2))⁻¹) * k⁻¹) *
        P S (e.1+step e.2) := by unfold Lattice.gauge; group
    _ = _ := by rw [h]; group

end Wilson


end
end Foundations.Substitutions.WilsonTick.SU2
