import Foundations.Substitutions.YangMills.Automaton

/-! A Yang–Mills automaton in any number of space dimensions.

Space is any complex of vertices, edges and faces. The momentum of an edge lies in an additive group
on which the gauge group acts, so any number of faces can kick one edge at once. One tick adds to each
momentum the responses of all faces at the edge and then moves the transport by the momentum. The
tick is reversible, commutes with gauge transformations, and keeps at every vertex the sum of the
outgoing momenta exactly. -/

namespace Foundations.Substitutions.YangMills

/-- Vertices, darts and faces. A flag is a side of a face with a direction. -/
structure Complex3 (X D C : Type*) where
  start : D → X
  rev : D → D
  rev_rev : ∀ d, rev (rev d) = d
  dart : C → D
  turn : Equiv.Perm C
  joined : ∀ c, start (dart (turn c)) = start (rev (dart c))
  op : C → C
  op_op : ∀ c, op (op c) = c
  op_dart : ∀ c, dart (op c) = rev (dart c)
  op_turn : ∀ c, turn (op (turn c)) = op c
  corner : ∀ c, op (turn.symm c) ≠ c

/-- Momenta for a gauge group: an additive group with an action and a move for each momentum. -/
structure Momenta (G A : Type*) [Group G] [AddCommGroup A] [DistribMulAction G A] where
  move : A → G
  move_smul : ∀ g a, move (g • a) = g * move a * g⁻¹
  move_neg : ∀ a, move (-a) = (move a)⁻¹
  move_fix : ∀ a, move a • a = a

namespace Complex3

open Surface (around around_shift)

variable {X D C : Type*} (S : Complex3 X D C) {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

theorem op_iter (c : C) (n : ℕ) : S.turn^[n] (S.op (S.turn^[n] c)) = S.op c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply',S.op_turn,ih]

theorem prod_reverse (f : C → G) (inv : ∀ c, f (S.op c) = (f c)⁻¹) (z : C) (n : ℕ) :
    ((List.range (n+1)).map fun i => f (S.turn^[i] (S.op (S.turn^[n] z)))).prod =
      (((List.range (n+1)).map fun i => f (S.turn^[i] z)).prod)⁻¹ := by
  have term : ∀ i ∈ List.range (n+1), f (S.turn^[i] (S.op (S.turn^[n] z))) = (f (S.turn^[n-i] z))⁻¹ := by
    intro i hi
    have hi : i ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    have : S.turn^[n] z = S.turn^[i] (S.turn^[n-i] z) := by rw [← Function.iterate_add_apply]; congr 1; omega
    rw [this,S.op_iter,inv]
  rw [List.map_congr_left term]
  clear term
  induction n with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [List.range_succ_eq_map,List.map_cons,List.prod_cons,List.map_map]
    have e : ((fun i => (f (S.turn^[n+1-i] z))⁻¹) ∘ Nat.succ) = fun i => (f (S.turn^[n-i] z))⁻¹ := by
      funext i
      simp only [Function.comp,Nat.succ_eq_add_one,Nat.add_sub_add_right]
    rw [e,ih]
    conv_rhs => rw [show List.range (n+1+1) = List.range (n+1) ++ [n+1] from List.range_succ,List.map_append,List.prod_append]
    simp

theorem period_op (c : C) : Function.minimalPeriod S.turn (S.op c) = Function.minimalPeriod S.turn c := by
  have one : ∀ (c : C) (n : ℕ), S.turn^[n] c = c → S.turn^[n] (S.op c) = S.op c := by
    intro c n h
    have := S.op_iter c n
    rwa [h] at this
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  simp only [Function.IsPeriodicPt,Function.IsFixedPt]
  refine ⟨fun h => ?_,one c n⟩
  have := one (S.op c) n h
  rwa [S.op_op] at this

/-- Transport around a face, from a flag. -/
noncomputable def hol (U : D → G) (c : C) : G := around S.turn (fun c => U (S.dart c)) c

theorem hol_turn (U : D → G) (c : C) : S.hol U (S.turn c) = (U (S.dart c))⁻¹ * S.hol U c * U (S.dart c) :=
  around_shift S.turn (fun c => U (S.dart c)) c

theorem hol_op (U : D → G) (t : ∀ d, U (S.rev d) = (U d)⁻¹) (c : C) : S.hol U (S.op c) = (S.hol U (S.turn c))⁻¹ := by
  have inv : ∀ c, U (S.dart (S.op c)) = (U (S.dart c))⁻¹ := fun c => by rw [S.op_dart,t]
  have per : Function.minimalPeriod S.turn (S.turn c) = Function.minimalPeriod S.turn c := by
    apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
    intro n
    simp only [Function.IsPeriodicPt,Function.IsFixedPt]
    rw [← Function.iterate_succ_apply,Function.iterate_succ_apply']
    exact S.turn.injective.eq_iff
  have fix : S.turn^[Function.minimalPeriod S.turn c] c = c := Function.iterate_minimalPeriod
  rcases Nat.eq_zero_or_pos (Function.minimalPeriod S.turn c) with z | p
  · rw [hol,hol,around,around,S.period_op,per,z]
    simp
  · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    have h := S.prod_reverse (fun c => U (S.dart c)) inv (S.turn c) m
    rw [← Function.iterate_succ_apply,← Nat.succ_eq_add_one,← hm,fix] at h
    rw [hol,hol,around,around,S.period_op,per]
    exact h

/-- The response of each face: it respects frames and changes sign with the direction. -/
structure Response (G A : Type*) [Group G] [AddCommGroup A] [DistribMulAction G A] where
  k : C → G → A
  face : ∀ c, k (S.turn c) = k c
  flip : ∀ c, k (S.op c) = k c
  frame : ∀ c g x, k c (g * x * g⁻¹) = g • k c x
  odd : ∀ c x, k c x⁻¹ = -k c x

/-- A state: transports and momenta that agree on the two darts of every edge. -/
structure State (G A : Type*) [Group G] [AddCommGroup A] [DistribMulAction G A] where
  U : D → G
  E : D → A
  transport : ∀ d, U (S.rev d) = (U d)⁻¹
  momentum : ∀ d, E (S.rev d) = -((U d)⁻¹ • E d)

variable {S}

@[ext] theorem State.ext {s t : S.State G A} (u : s.U = t.U) (e : s.E = t.E) : s = t := by
  cases s; cases t; simp_all

noncomputable def pull (R : S.Response G A) (U : D → G) (c : C) : A := R.k c (S.hol U c)

theorem pull_turn (R : S.Response G A) (U : D → G) (c : C) : pull R U (S.turn c) = (U (S.dart c))⁻¹ • pull R U c := by
  have := R.frame c (U (S.dart c))⁻¹ (S.hol U c)
  rw [inv_inv] at this
  rw [pull,hol_turn,R.face,this,pull]

theorem pull_op (R : S.Response G A) (U : D → G) (t : ∀ d, U (S.rev d) = (U d)⁻¹) (c : C) :
    pull R U (S.op c) = -((U (S.dart c))⁻¹ • pull R U c) := by
  rw [← pull_turn,pull,pull,hol_op _ _ t,R.flip,R.odd,R.face]

variable [Fintype C] [DecidableEq D]

/-- The sum of the responses of all faces at a dart. -/
noncomputable def force (R : S.Response G A) (U : D → G) (d : D) : A :=
  ∑ c : C, if S.dart c = d then pull R U c else 0

theorem force_rev (R : S.Response G A) (U : D → G) (t : ∀ d, U (S.rev d) = (U d)⁻¹) (d : D) :
    force R U (S.rev d) = -((U d)⁻¹ • force R U d) := by
  have e : force R U (S.rev d) = ∑ c : C, if S.dart (S.op c) = S.rev d then pull R U (S.op c) else 0 :=
    (Equiv.sum_comp (⟨S.op,S.op,S.op_op,S.op_op⟩ : C ≃ C) fun c => if S.dart c = S.rev d then pull R U c else 0).symm
  rw [e,force,Finset.smul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have iff : S.dart (S.op c) = S.rev d ↔ S.dart c = d := by
    rw [S.op_dart]
    exact ⟨fun h => by rw [← S.rev_rev (S.dart c),h,S.rev_rev],fun h => by rw [h]⟩
  by_cases h : S.dart c = d
  · rw [if_pos (iff.mpr h),if_pos h,pull_op R U t,h]
  · rw [if_neg fun q => h (iff.mp q),if_neg h,smul_zero,neg_zero]

/-- Moves that may depend on the edge. -/
structure Moves (S : Complex3 X D C) (G A : Type*) [Group G] [AddCommGroup A] [DistribMulAction G A] where
  on : D → Momenta G A
  edge : ∀ d, on (S.rev d) = on d

/-- One tick. -/
noncomputable def tick4 (P : Moves S G A) (R : S.Response G A) (s : S.State G A) : S.State G A where
  U d := (P.on d).move (s.E d + force R s.U d) * s.U d
  E d := s.E d + force R s.U d
  transport d := by
    have e : s.E (S.rev d) + force R s.U (S.rev d) = -((s.U d)⁻¹ • (s.E d + force R s.U d)) := by
      rw [s.momentum,force_rev R s.U s.transport,smul_add]; abel
    rw [e,P.edge,(P.on d).move_neg,(P.on d).move_smul,s.transport]
    group
  momentum d := by
    have e : s.E (S.rev d) + force R s.U (S.rev d) = -((s.U d)⁻¹ • (s.E d + force R s.U d)) := by
      rw [s.momentum,force_rev R s.U s.transport,smul_add]; abel
    have fix : ((P.on d).move (s.E d + force R s.U d))⁻¹ • (s.E d + force R s.U d) = s.E d + force R s.U d := by
      rw [inv_smul_eq_iff,(P.on d).move_fix]
    rw [e,mul_inv_rev,mul_smul,fix]

/-- The state before a tick. -/
noncomputable def untick4 (P : Moves S G A) (R : S.Response G A) (s : S.State G A) : S.State G A :=
  let U₀ : D → G := fun d => ((P.on d).move (s.E d))⁻¹ * s.U d
  have t : ∀ d, U₀ (S.rev d) = (U₀ d)⁻¹ := fun d => by
    simp only [U₀]
    rw [s.momentum,P.edge,(P.on d).move_neg,(P.on d).move_smul,s.transport]
    group
  { U := U₀
    E := fun d => s.E d - force R U₀ d
    transport := t
    momentum := fun d => by
      have m : s.E (S.rev d) = -((U₀ d)⁻¹ • s.E d) := by
        simp only [U₀]
        rw [mul_inv_rev,inv_inv,mul_smul,(P.on d).move_fix,s.momentum]
      rw [m,force_rev R U₀ t,smul_sub]
      abel }

theorem untick_tick4 (P : Moves S G A) (R : S.Response G A) (s : S.State G A) : untick4 P R (tick4 P R s) = s := by
  have u : (fun d => ((P.on d).move (s.E d + force R s.U d))⁻¹ * ((P.on d).move (s.E d + force R s.U d) * s.U d)) = s.U :=
    funext fun d => inv_mul_cancel_left _ _
  refine State.ext u (funext fun d => ?_)
  change s.E d + force R s.U d -
    force R (fun d => ((P.on d).move (s.E d + force R s.U d))⁻¹ * ((P.on d).move (s.E d + force R s.U d) * s.U d)) d = s.E d
  rw [u,add_sub_cancel_right]

theorem tick_untick4 (P : Moves S G A) (R : S.Response G A) (s : S.State G A) : tick4 P R (untick4 P R s) = s := by
  have e : ∀ d, (untick4 P R s).E d + force R (untick4 P R s).U d = s.E d := fun d => sub_add_cancel _ _
  refine State.ext (funext fun d => ?_) (funext e)
  change (P.on d).move ((untick4 P R s).E d + force R (untick4 P R s).U d) * (((P.on d).move (s.E d))⁻¹ * s.U d) = s.U d
  rw [e,mul_inv_cancel_left]

/-- Every state has exactly one past and one future. -/
noncomputable def tick4Equiv (P : Moves S G A) (R : S.Response G A) : S.State G A ≃ S.State G A :=
  ⟨tick4 P R,untick4 P R,untick_tick4 P R,tick_untick4 P R⟩

/-- A gauge transformation. -/
def gaugeAct (g : X → G) (s : S.State G A) : S.State G A where
  U d := g (S.start d) * s.U d * (g (S.start (S.rev d)))⁻¹
  E d := g (S.start d) • s.E d
  transport d := by rw [S.rev_rev,s.transport]; group
  momentum d := by
    rw [s.momentum,smul_neg,smul_smul,smul_smul]
    congr 2
    group

theorem hol_gauge (g : X → G) (s : S.State G A) (c : C) :
    S.hol (gaugeAct g s).U c = g (S.start (S.dart c)) * S.hol s.U c * (g (S.start (S.dart c)))⁻¹ := by
  have key : ∀ n : ℕ, ((List.range n).map fun i => (gaugeAct g s).U (S.dart (S.turn^[i] c))).prod =
      g (S.start (S.dart c)) * ((List.range n).map fun i => s.U (S.dart (S.turn^[i] c))).prod *
        (g (S.start (S.dart (S.turn^[n] c))))⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.map_append,List.prod_append,List.prod_append,ih,Function.iterate_succ_apply',
        S.joined]
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,gaugeAct]
      group
  have h := key (Function.minimalPeriod S.turn c)
  rw [Function.iterate_minimalPeriod] at h
  exact h

theorem force_gauge (R : S.Response G A) (g : X → G) (s : S.State G A) (d : D) :
    force R (gaugeAct g s).U d = g (S.start d) • force R s.U d := by
  rw [force,force,Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  · rw [pull,hol_gauge,R.frame,h,pull]
  · rw [smul_zero]

/-- The tick commutes with gauge transformations. -/
theorem tick4_gauge (P : Moves S G A) (R : S.Response G A) (g : X → G) (s : S.State G A) :
    tick4 P R (gaugeAct g s) = gaugeAct g (tick4 P R s) := by
  have e : ∀ d, (gaugeAct g s).E d + force R (gaugeAct g s).U d = g (S.start d) • (s.E d + force R s.U d) := fun d => by
    rw [force_gauge,smul_add]; rfl
  refine State.ext (funext fun d => ?_) (funext e)
  change (P.on d).move ((gaugeAct g s).E d + force R (gaugeAct g s).U d) * (gaugeAct g s).U d = _
  rw [e,(P.on d).move_smul]
  simp only [gaugeAct,tick4]
  group

variable [Fintype D] [DecidableEq X]

/-- The charge at a vertex: the sum of the outgoing momenta. -/
def charge4 (s : S.State G A) (x : X) : A := ∑ d : D, if S.start d = x then s.E d else 0

/-- Gauss's law: a tick keeps the charge at every vertex exactly. -/
theorem gauss4 (P : Moves S G A) (R : S.Response G A) (s : S.State G A) (x : X) : charge4 (tick4 P R s) x = charge4 s x := by
  have zero : ∑ c : C, (if S.start (S.dart c) = x then pull R s.U c else 0) = 0 := by
    refine Finset.sum_involution (fun c _ => S.op (S.turn.symm c)) (fun c _ => ?_) (fun c _ _ => S.corner c)
      (fun _ _ => Finset.mem_univ _) (fun c _ => ?_)
    · have j := S.joined (S.turn.symm c)
      rw [Equiv.apply_symm_apply] at j
      have v : S.start (S.dart (S.op (S.turn.symm c))) = S.start (S.dart c) := by rw [S.op_dart,j]
      have p : pull R s.U (S.op (S.turn.symm c)) = -pull R s.U c := by
        rw [pull_op R s.U s.transport,← pull_turn,Equiv.apply_symm_apply]
      rw [v,p]
      split_ifs <;> simp
    · have h := S.op_turn (S.turn.symm (S.turn.symm c))
      rw [Equiv.apply_symm_apply] at h
      have h' : S.turn.symm (S.op (S.turn.symm c)) = S.op c := by
        have q := S.op_turn (S.turn.symm c)
        rw [Equiv.apply_symm_apply] at q
        rw [← q,Equiv.symm_apply_apply]
      rw [h',S.op_op]
  have split : charge4 (tick4 P R s) x = charge4 s x + ∑ d : D, if S.start d = x then force R s.U d else 0 := by
    rw [charge4,charge4,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs
    · rfl
    · rw [add_zero]
  have swap : (∑ d : D, if S.start d = x then force R s.U d else 0) =
      ∑ c : C, (if S.start (S.dart c) = x then pull R s.U c else 0) := by
    have e : ∀ d, (if S.start d = x then force R s.U d else 0) =
        ∑ c : C, if S.dart c = d then (if S.start (S.dart c) = x then pull R s.U c else 0) else 0 := by
      intro d
      by_cases h : S.start d = x
      · rw [if_pos h,force]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases q : S.dart c = d
        · rw [if_pos q,if_pos q,q,if_pos h]
        · rw [if_neg q,if_neg q]
      · rw [if_neg h]
        symm
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases q : S.dart c = d
        · rw [if_pos q,q,if_neg h]
        · rw [if_neg q]
    simp only [e]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => by simp
  rw [split,swap,zero,add_zero]

end Complex3

end Foundations.Substitutions.YangMills
