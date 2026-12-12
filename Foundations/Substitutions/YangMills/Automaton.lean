import Mathlib

/-! A Yang–Mills automaton on any tiled surface.

A tiled surface is given by its darts (directed edges): `next` is the following dart around the
starting vertex and `rev` reverses a dart. Every dart carries a group element `U`, the transport along
it, and a group element `V`, its momentum at the starting vertex. One tick kicks each momentum by the
curvature of the two faces beside the dart, one from each side, and then moves the transport by the
momentum. The rule is local and reversible, commutes with gauge transformations, and keeps Gauss's
law at every vertex. The group may be any group. -/

namespace Foundations.Substitutions.YangMills

/-- A tiled surface, as its darts. -/
structure Surface (D : Type*) where
  next : Equiv.Perm D
  rev : Equiv.Perm D
  rev_rev : ∀ d, rev (rev d) = d

namespace Surface

variable {D : Type*} (S : Surface D)

/-- The next dart around the face on the left. -/
def turn : Equiv.Perm D := S.rev.trans S.next.symm

theorem turn_apply (d : D) : S.turn d = S.next.symm (S.rev d) := rfl

variable {G : Type*} [Group G]

/-- A state: transports and momenta that agree on the two darts of every edge. -/
structure State (G : Type*) [Group G] where
  U : D → G
  V : D → G
  transport : ∀ d, U (S.rev d) = (U d)⁻¹
  momentum : ∀ d, V (S.rev d) = (U d)⁻¹ * (V d)⁻¹ * U d

/-- Ordered product along the orbit of a permutation, from `d`. -/
noncomputable def around (p : Equiv.Perm D) (f : D → G) (d : D) : G :=
  ((List.range (Function.minimalPeriod p d)).map fun i => f (p^[i] d)).prod

theorem prod_shift (p : Equiv.Perm D) (f : D → G) (d : D) (n : ℕ) :
    f d * ((List.range n).map fun i => f (p^[i+1] d)).prod = ((List.range n).map fun i => f (p^[i] d)).prod * f (p^[n] d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_append,List.prod_append,List.prod_append,← mul_assoc,ih]
    simp

theorem around_shift (p : Equiv.Perm D) (f : D → G) (d : D) : around p f (p d) = (f d)⁻¹ * around p f d * f d := by
  have per : Function.minimalPeriod p (p d) = Function.minimalPeriod p d := by
    apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
    intro n
    simp only [Function.IsPeriodicPt,Function.IsFixedPt]
    rw [← Function.iterate_succ_apply,Function.iterate_succ_apply']
    exact p.injective.eq_iff
  have fix : p^[Function.minimalPeriod p d] d = d := Function.iterate_minimalPeriod
  have h := prod_shift p f d (Function.minimalPeriod p d)
  rw [fix] at h
  have e : around p f (p d) = ((List.range (Function.minimalPeriod p d)).map fun i => f (p^[i+1] d)).prod := by
    rw [around,per]
    simp only [← Function.iterate_succ_apply]
  rw [e,mul_assoc,← around.eq_1 p f d] at *
  rw [← h,inv_mul_cancel_left]

/-- The curvature of the face on the left of a dart, seen from its start. -/
noncomputable def curvature (U : D → G) (d : D) : G := around S.turn U d

theorem curvature_turn (U : D → G) (d : D) : S.curvature U (S.turn d) = (U d)⁻¹ * S.curvature U d * U d :=
  around_shift S.turn U d

/-- The response of a face to its curvature: it may depend on the face and respects changes of frame. -/
structure Response (G : Type*) [Group G] where
  k : D → G → G
  face : ∀ d, k (S.turn d) = k d
  frame : ∀ d g x, k d (g * x * g⁻¹) = g * k d x * g⁻¹

variable {S}

/-- The kick of the face on the left of a dart. -/
noncomputable def kickAt (R : S.Response G) (U : D → G) (d : D) : G := R.k d (S.curvature U d)

theorem kick_turn (R : S.Response G) (U : D → G) (d : D) : kickAt R U (S.turn d) = (U d)⁻¹ * kickAt R U d * U d := by
  have := R.frame d (U d)⁻¹ (S.curvature U d)
  rw [inv_inv] at this
  rw [kickAt,curvature_turn,R.face,this,kickAt]

/-- The momenta after the kick. -/
noncomputable def kicked (R : S.Response G) (s : S.State G) (d : D) : G :=
  (kickAt R s.U (S.next.symm d))⁻¹ * s.V d * kickAt R s.U d

/-- The kick keeps the two darts of an edge in agreement. -/
theorem kicked_agrees (R : S.Response G) (s : S.State G) (d : D) :
    kicked R s (S.rev d) = (s.U d)⁻¹ * (kicked R s d)⁻¹ * s.U d := by
  have a := kick_turn R s.U d
  have b := kick_turn R s.U (S.rev d)
  rw [turn_apply] at a b
  rw [S.rev_rev,s.transport,inv_inv] at b
  have b' : kickAt R s.U (S.rev d) = (s.U d)⁻¹ * kickAt R s.U (S.next.symm d) * s.U d := by rw [b]; group
  rw [kicked,kicked,a,b',s.momentum]
  group

/-- One tick of the automaton. -/
noncomputable def tickYM (R : S.Response G) (s : S.State G) : S.State G where
  U d := kicked R s d * s.U d
  V := kicked R s
  transport d := by rw [kicked_agrees,s.transport]; group
  momentum d := by rw [kicked_agrees]; group

/-- The state before a tick. -/
noncomputable def untick (R : S.Response G) (s : S.State G) : S.State G :=
  let U₀ : D → G := fun d => (s.V d)⁻¹ * s.U d
  have t : ∀ d, U₀ (S.rev d) = (U₀ d)⁻¹ := fun d => by simp only [U₀]; rw [s.momentum,s.transport]; group
  { U := U₀
    V := fun d => kickAt R U₀ (S.next.symm d) * s.V d * (kickAt R U₀ d)⁻¹
    transport := t
    momentum := fun d => by
      have a := kick_turn R U₀ d
      have b := kick_turn R U₀ (S.rev d)
      rw [turn_apply] at a b
      rw [S.rev_rev,t,inv_inv] at b
      have b' : kickAt R U₀ (S.rev d) = (U₀ d)⁻¹ * kickAt R U₀ (S.next.symm d) * U₀ d := by rw [b]; group
      have m : s.V (S.rev d) = (U₀ d)⁻¹ * (s.V d)⁻¹ * U₀ d := by simp only [U₀]; rw [s.momentum]; group
      rw [a,b',m]
      group }

@[ext] theorem State.ext {s t : S.State G} (u : s.U = t.U) (v : s.V = t.V) : s = t := by
  cases s; cases t; simp_all

theorem untick_tick (R : S.Response G) (s : S.State G) : untick R (tickYM R s) = s := by
  have u : (fun d => (kicked R s d)⁻¹ * (kicked R s d * s.U d)) = s.U := funext fun d => inv_mul_cancel_left _ _
  refine State.ext u (funext fun d => ?_)
  change kickAt R (fun d => (kicked R s d)⁻¹ * (kicked R s d * s.U d)) (S.next.symm d) * kicked R s d *
    (kickAt R (fun d => (kicked R s d)⁻¹ * (kicked R s d * s.U d)) d)⁻¹ = s.V d
  rw [u,kicked]
  group

theorem tick_untick (R : S.Response G) (s : S.State G) : tickYM R (untick R s) = s := by
  have v : kicked R (untick R s) = s.V := by
    funext d
    change (kickAt R (untick R s).U (S.next.symm d))⁻¹ *
      (kickAt R (untick R s).U (S.next.symm d) * s.V d * (kickAt R (untick R s).U d)⁻¹) * kickAt R (untick R s).U d = s.V d
    group
  refine State.ext (funext fun d => ?_) v
  change kicked R (untick R s) d * ((s.V d)⁻¹ * s.U d) = s.U d
  rw [v,mul_inv_cancel_left]

/-- The tick is a bijection: nothing is lost. -/
noncomputable def tickEquiv (R : S.Response G) : S.State G ≃ S.State G :=
  ⟨tickYM R,untick R,untick_tick R,tick_untick R⟩

/-- A gauge transformation: a group element at every vertex. -/
structure Gauge (S : Surface D) (G : Type*) [Group G] where
  g : D → G
  vertex : ∀ d, g (S.next d) = g d

def Gauge.act (γ : Gauge S G) (s : S.State G) : S.State G where
  U d := γ.g d * s.U d * (γ.g (S.rev d))⁻¹
  V d := γ.g d * s.V d * (γ.g d)⁻¹
  transport d := by rw [S.rev_rev,s.transport]; group
  momentum d := by rw [s.momentum]; group

theorem gauge_prev (γ : Gauge S G) (d : D) : γ.g (S.next.symm d) = γ.g d := by
  have := γ.vertex (S.next.symm d)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

theorem curvature_gauge (γ : Gauge S G) (s : S.State G) (d : D) :
    S.curvature (γ.act s).U d = γ.g d * S.curvature s.U d * (γ.g d)⁻¹ := by
  have key : ∀ n : ℕ, ((List.range n).map fun i => (γ.act s).U (S.turn^[i] d)).prod =
      γ.g d * ((List.range n).map fun i => s.U (S.turn^[i] d)).prod * (γ.g (S.turn^[n] d))⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : γ.g (S.turn^[n+1] d) = γ.g (S.rev (S.turn^[n] d)) := by
        rw [Function.iterate_succ_apply',turn_apply,gauge_prev]
      rw [List.range_succ,List.map_append,List.map_append,List.prod_append,List.prod_append,ih,e]
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Gauge.act]
      group
  have h := key (Function.minimalPeriod S.turn d)
  rw [Function.iterate_minimalPeriod] at h
  exact h

/-- The tick commutes with gauge transformations. -/
theorem tick_gauge (R : S.Response G) (γ : Gauge S G) (s : S.State G) : tickYM R (γ.act s) = γ.act (tickYM R s) := by
  have k (d : D) : kickAt R (γ.act s).U d = γ.g d * kickAt R s.U d * (γ.g d)⁻¹ := by
    rw [kickAt,curvature_gauge,R.frame,kickAt]
  have v : kicked R (γ.act s) = fun d => γ.g d * kicked R s d * (γ.g d)⁻¹ := by
    funext d
    rw [kicked,k,k,gauge_prev,kicked]
    simp only [Gauge.act]
    group
  refine State.ext (funext fun d => ?_) v
  change kicked R (γ.act s) d * (γ.g d * s.U d * (γ.g (S.rev d))⁻¹) = γ.g d * (kicked R s d * s.U d) * (γ.g (S.rev d))⁻¹
  rw [v]
  group

/-- The charge at the starting vertex of a dart: the ordered product of the momenta around the vertex. -/
noncomputable def gauss (s : S.State G) (d : D) : G := around S.next s.V d

/-- Gauss's law: a tick only changes the frame in which a charge is seen. -/
theorem gauss_kept (R : S.Response G) (s : S.State G) (d : D) :
    gauss (tickYM R s) d = (kickAt R s.U (S.next.symm d))⁻¹ * gauss s d * kickAt R s.U (S.next.symm d) := by
  have key : ∀ n : ℕ, ((List.range n).map fun i => kicked R s (S.next^[i] d)).prod =
      (kickAt R s.U (S.next.symm d))⁻¹ * ((List.range n).map fun i => s.V (S.next^[i] d)).prod *
        kickAt R s.U (S.next.symm (S.next^[n] d)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.map_append,List.prod_append,List.prod_append,ih,Function.iterate_succ_apply',
        Equiv.symm_apply_apply]
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,kicked]
      group
  have h := key (Function.minimalPeriod S.next d)
  rw [Function.iterate_minimalPeriod] at h
  exact h

/-- No charge stays no charge. -/
theorem vacuum_kept (R : S.Response G) (s : S.State G) (d : D) (h : gauss s d = 1) : gauss (tickYM R s) d = 1 := by
  rw [gauss_kept,h]
  group

/-- The equation of motion: the change of the momentum is the curvature on the two sides. -/
theorem field_equation (R : S.Response G) (s : S.State G) (d : D) :
    (tickYM R s).V d = (kickAt R s.U (S.next.symm d))⁻¹ * s.V d * kickAt R s.U d ∧
      (tickYM R s).U d = (tickYM R s).V d * s.U d := ⟨rfl,rfl⟩

end Surface

end Foundations.Substitutions.YangMills
