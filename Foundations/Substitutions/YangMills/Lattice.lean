import Foundations.Substitutions.YangMills.Places

/-! Concrete spaces and compact gauge groups for the automaton.

The cubical grid on any additive commutative group, in any number of directions, is a space for the
automaton, and the transport around a face is the usual product of four links. Face weights and edge
scales are taken from a commutative ring. With an involution on the ring, unitary transports with
skew momenta stay unitary and skew. Responses at two places combine. -/

namespace Foundations.Substitutions.YangMills

/-- A signed direction. -/
abbrev Dir (n : ℕ) := Fin n × Bool

namespace Dir

variable {n : ℕ}

def neg (a : Dir n) : Dir n := (a.1,!a.2)

@[simp] theorem neg_neg (a : Dir n) : neg (neg a) = a := by simp [neg]

@[simp] theorem neg_fst (a : Dir n) : (neg a).1 = a.1 := rfl

theorem neg_ne (a : Dir n) : neg a ≠ a := fun h => by
  have := congrArg Prod.snd h
  simp [neg] at this

variable {X : Type*} [AddCommGroup X]

def step (e : Fin n → X) (a : Dir n) : X := if a.2 then e a.1 else -e a.1

@[simp] theorem step_neg (e : Fin n → X) (a : Dir n) : step e (neg a) = -step e a := by
  obtain ⟨i,b⟩ := a
  cases b <;> simp [step,neg]

end Dir

open Dir

/-- A corner of a grid face: a place and two directions along different axes. -/
abbrev GridFlag (X : Type*) (n : ℕ) := X × {p : Dir n × Dir n // p.1.1 ≠ p.2.1}

variable {X : Type*} [AddCommGroup X] {n : ℕ}

def gridTurn (e : Fin n → X) : Equiv.Perm (GridFlag X n) where
  toFun c := (c.1 + step e c.2.1.1,⟨(c.2.1.2,neg c.2.1.1),fun h => c.2.2 h.symm⟩)
  invFun c := (c.1 + step e c.2.1.2,⟨(neg c.2.1.2,c.2.1.1),fun h => c.2.2 h.symm⟩)
  left_inv c := by
    obtain ⟨x,⟨a,b⟩,h⟩ := c
    simp
  right_inv c := by
    obtain ⟨x,⟨a,b⟩,h⟩ := c
    simp

/-- The grid. -/
def grid (e : Fin n → X) : Complex3 X (X × Dir n) (GridFlag X n) where
  start d := d.1
  rev d := (d.1 + step e d.2,neg d.2)
  rev_rev d := by simp
  dart c := (c.1,c.2.1.1)
  turn := gridTurn e
  joined _ := rfl
  op c := (c.1 + step e c.2.1.1,⟨(neg c.2.1.1,c.2.1.2),c.2.2⟩)
  op_op c := by
    obtain ⟨x,⟨a,b⟩,h⟩ := c
    simp
  op_dart _ := rfl
  op_turn c := by
    obtain ⟨x,⟨a,b⟩,h⟩ := c
    simp [gridTurn]
  corner c h := by
    obtain ⟨x,⟨a,b⟩,k⟩ := c
    have := congrArg (fun z : GridFlag X n => z.2.1.1) h
    simp [gridTurn] at this
    exact k (by rw [this])

theorem gridTurn_two (e : Fin n → X) (c : GridFlag X n) :
    (gridTurn e)^[2] c = (c.1 + step e c.2.1.1 + step e c.2.1.2,⟨(neg c.2.1.1,neg c.2.1.2),c.2.2⟩) := rfl

theorem gridTurn_four (e : Fin n → X) (c : GridFlag X n) : (gridTurn e)^[4] c = c := by
  change (gridTurn e)^[2] ((gridTurn e)^[2] c) = c
  obtain ⟨x,⟨a,b⟩,h⟩ := c
  rw [gridTurn_two,gridTurn_two]
  refine Prod.ext ?_ (by simp)
  simp only [step_neg]
  abel

theorem grid_period (e : Fin n → X) (c : GridFlag X n) : Function.minimalPeriod (gridTurn e) c = 4 := by
  have d : Function.minimalPeriod (gridTurn e) c ∣ 2^2 := Function.IsPeriodicPt.minimalPeriod_dvd (gridTurn_four e c)
  have two : ¬ Function.minimalPeriod (gridTurn e) c ∣ 2^1 := fun h => by
    have : (gridTurn e)^[2] c = c := (Function.isPeriodicPt_minimalPeriod _ _).trans_dvd h
    rw [gridTurn_two] at this
    exact neg_ne c.2.1.1 (congrArg (fun z : GridFlag X n => z.2.1.1) this)
  exact Nat.eq_prime_pow_of_dvd_least_prime_pow Nat.prime_two two d

/-- The transport around a grid face is the product of its four links. -/
theorem grid_hol (e : Fin n → X) {G : Type*} [Group G] (U : X × Dir n → G) (c : GridFlag X n) :
    (grid e).hol U c = U (c.1,c.2.1.1) * U (c.1 + step e c.2.1.1,c.2.1.2) *
      U (c.1 + step e c.2.1.1 + step e c.2.1.2,neg c.2.1.1) *
      U (c.1 + step e c.2.1.1 + step e c.2.1.2 + step e (neg c.2.1.1),neg c.2.1.2) := by
  have p : Function.minimalPeriod (grid e).turn c = 4 := grid_period e c
  rw [Complex3.hol,Surface.around,p]
  simp only [List.range_succ,List.range_zero,List.nil_append,List.map_append,List.map_cons,List.map_nil,List.prod_append,
    List.prod_cons,List.prod_nil,mul_one]
  rfl

open Classical

variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R]

/-- Cayley moves with a scale. -/
noncomputable def scaledMomenta (t : k) : Momenta (ConjAct Rˣ) R where
  move a := ConjAct.toConjAct (cayley (t • a))
  move_smul g a := by
    have : t • (g • a) = g • (t • a) := by rw [conj_smul,conj_smul,mul_smul_comm,smul_mul_assoc]
    rw [this]
    exact cayleyMomenta.move_smul g (t • a)
  move_neg a := by
    rw [smul_neg]
    exact cayleyMomenta.move_neg (t • a)
  move_fix a := by
    rw [conj_smul]
    change (cayley (t • a) : R) * a * (↑(cayley (t • a))⁻¹ : R) = a
    have c : Commute (cayley (t • a) : R) a := by
      by_cases h : IsUnit (1 + t • a) ∧ IsUnit (1 - t • a)
      · rw [cayley_pos h.1 h.2,Units.val_mul]
        refine Commute.mul_left ?_ (Commute.units_inv_left ?_)
        · rw [IsUnit.unit_spec]
          exact (Commute.one_left a).add_left ((Commute.refl a).smul_left t)
        · rw [IsUnit.unit_spec]
          exact (Commute.one_left a).sub_left ((Commute.refl a).smul_left t)
      · rw [cayley_not h]
        exact Commute.one_left a
    rw [c.eq,mul_assoc,Units.mul_inv,mul_one]

/-- The Wilson response with weights. -/
def weightedResponse {X D C : Type*} (S : Complex3 X D C) (w : C → k) (face : ∀ c, w (S.turn c) = w c)
    (flip : ∀ c, w (S.op c) = w c) : S.Response (ConjAct Rˣ) R where
  k c x := w c • (wilsonResponse (R := R) S (fun _ => 1) (fun _ => rfl) (fun _ => rfl)).k c x
  face c := by rw [face]; rfl
  flip c := by rw [flip]; rfl
  frame c g x := by
    rw [(wilsonResponse (R := R) S (fun _ => 1) (fun _ => rfl) (fun _ => rfl)).frame,conj_smul,conj_smul,mul_smul_comm,
      smul_mul_assoc]
  odd c x := by rw [(wilsonResponse (R := R) S (fun _ => 1) (fun _ => rfl) (fun _ => rfl)).odd,smul_neg]

section Unitary

variable [StarRing k] [TrivialStar k] [StarRing R] [StarModule k R]

theorem cayley_star (a : R) : star (cayley a) = cayley (star a) := by
  by_cases h : IsUnit (1+a) ∧ IsUnit (1-a)
  · have p : IsUnit (1 + star a) := by simpa using h.1.star
    have m : IsUnit (1 - star a) := by simpa using h.2.star
    have e₁ : star h.1.unit = p.unit := Units.ext (by simp)
    have e₂ : star h.2.unit = m.unit := Units.ext (by simp)
    rw [cayley_pos h.1 h.2,cayley_pos p m,star_mul,star_inv,e₁,e₂]
    have c : Commute (1 + star a) (1 - star a) :=
      (Commute.one_left _).add_left ((Commute.one_right _).sub_right (Commute.refl _))
    have cu : Commute p.unit m.unit := Units.ext (by simpa using c.eq)
    exact (cu.inv_right.eq).symm
  · rw [cayley_not h,cayley_not,star_one]
    rintro ⟨p,m⟩
    exact h ⟨by simpa using p.star,by simpa using m.star⟩

/-- A skew momentum moves by a unitary. -/
theorem move_unitary (t : k) {a : R} (skew : star a = -a) : star (cayley (t • a)) = (cayley (t • a))⁻¹ := by
  rw [cayley_star,star_smul,star_trivial,skew,smul_neg,cayley_neg]

/-- Unitary transports with skew momenta. -/
def IsUnitary {X D C : Type*} {S : Complex3 X D C} (s : S.State (ConjAct Rˣ) R) : Prop :=
  (∀ d, star (ConjAct.ofConjAct (s.U d) : Rˣ) = (ConjAct.ofConjAct (s.U d) : Rˣ)⁻¹) ∧ ∀ d, star (s.E d) = -s.E d

theorem hol_unitary {X D C : Type*} (S : Complex3 X D C) (U : D → ConjAct Rˣ)
    (h : ∀ d, star (ConjAct.ofConjAct (U d) : Rˣ) = (ConjAct.ofConjAct (U d) : Rˣ)⁻¹) (c : C) :
    star (ConjAct.ofConjAct (S.hol U c) : Rˣ) = (ConjAct.ofConjAct (S.hol U c) : Rˣ)⁻¹ := by
  rw [Complex3.hol,Surface.around]
  induction List.range (Function.minimalPeriod S.turn c) with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,ConjAct.ofConjAct_mul,star_mul,ih,h,mul_inv_rev]

/-- A tick keeps unitary transports unitary and skew momenta skew. -/
theorem tick_unitary {X D C : Type*} {S : Complex3 X D C} [Fintype C] [DecidableEq D] (t : D → k) (edge : ∀ d, t (S.rev d) = t d)
    (w : C → k) (face : ∀ c, w (S.turn c) = w c) (flip : ∀ c, w (S.op c) = w c) (s : S.State (ConjAct Rˣ) R) (h : IsUnitary s) :
    IsUnitary (Complex3.tick4 ⟨fun d => scaledMomenta (t d),fun d => by rw [edge]⟩ (weightedResponse S w face flip) s) := by
  have skew : ∀ d, star (s.E d + Complex3.force (weightedResponse S w face flip) s.U d) =
      -(s.E d + Complex3.force (weightedResponse S w face flip) s.U d) := by
    intro d
    rw [star_add,h.2,neg_add,Complex3.force,star_sum,← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · have u := hol_unitary S s.U h.1 c
      have u₁ : star ((ConjAct.ofConjAct (S.hol s.U c) : Rˣ) : R) = (((ConjAct.ofConjAct (S.hol s.U c) : Rˣ)⁻¹ : Rˣ) : R) := by
        rw [← u,Units.coe_star]
      have u₂ : star (((ConjAct.ofConjAct (S.hol s.U c) : Rˣ)⁻¹ : Rˣ) : R) = ((ConjAct.ofConjAct (S.hol s.U c) : Rˣ) : R) := by
        rw [← u₁,star_star]
      change star (w c • ((1:ℤ) • _)) = -(w c • ((1:ℤ) • _))
      rw [one_smul,star_smul,star_trivial,star_sub,u₁,u₂,← smul_neg,neg_sub]
    · simp
  refine ⟨fun d => ?_,skew⟩
  change star (cayley (t d • _) * (ConjAct.ofConjAct (s.U d) : Rˣ)) = (cayley (t d • _) * (ConjAct.ofConjAct (s.U d) : Rˣ))⁻¹
  rw [star_mul,h.1,move_unitary (t d) (skew d),mul_inv_rev]

end Unitary

/-- Responses at two places. -/
def Complex3.Response.both {X D C : Type*} {S : Complex3 X D C} {G H A B : Type*} [Group G] [Group H] [AddCommGroup A]
    [AddCommGroup B] [DistribMulAction G A] [DistribMulAction H B] (P : S.Response G A) (Q : S.Response H B) :
    letI := partsAction (G := G) (H := H) (A := A) (B := B)
    S.Response (G × H) (A × B) :=
  letI := partsAction (G := G) (H := H) (A := A) (B := B)
  { k := fun c x => (P.k c x.1,Q.k c x.2)
    face := fun c => by rw [P.face,Q.face]
    flip := fun c => by rw [P.flip,Q.flip]
    frame := fun c g x => Prod.ext (P.frame c g.1 x.1) (Q.frame c g.2 x.2)
    odd := fun c x => Prod.ext (P.odd c x.1) (Q.odd c x.2) }

end Foundations.Substitutions.YangMills
