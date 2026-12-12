import Foundations.Substitutions.YangMills.Lattice
import Foundations.Substitutions.Dynamics.NativeOriginalLift

/-! Lifting the automaton from the number field.

A ring map that neither creates nor destroys units carries the Cayley automaton to the Cayley automaton.
Matrices over a field with an embedding into another field are an instance, so a run over `ℚ(β)` is
the run at every place, and its characteristic polynomials are carried along. Block lengths are read
from letter counts by the original length map. -/

namespace Foundations.Substitutions.YangMills

open Classical

variable {R R' : Type*} [Ring R] [Ring R']

/-- The map on units, as a map of gauge groups. -/
def liftGroup (f : R →+* R') : ConjAct Rˣ →* ConjAct R'ˣ where
  toFun g := ConjAct.toConjAct (Units.map (f : R →* R') (ConjAct.ofConjAct g))
  map_one' := by simp
  map_mul' g h := by simp

theorem cayley_lift (f : R →+* R') [IsLocalHom f] (a : R) : cayley (f a) = Units.map (f : R →* R') (cayley a) := by
  have e₁ : (1:R') + f a = f (1+a) := by simp
  have e₂ : (1:R') - f a = f (1-a) := by simp
  by_cases h : IsUnit (1+a) ∧ IsUnit (1-a)
  · have p : IsUnit (1 + f a) := by rw [e₁]; exact h.1.map f
    have m : IsUnit (1 - f a) := by rw [e₂]; exact h.2.map f
    have u₁ : p.unit = Units.map (f : R →* R') h.1.unit := Units.ext (by simp)
    have u₂ : m.unit = Units.map (f : R →* R') h.2.unit := Units.ext (by simp)
    rw [cayley_pos p m,cayley_pos h.1 h.2,u₁,u₂,map_mul,map_inv]
  · rw [cayley_not h,cayley_not,map_one]
    rintro ⟨p,m⟩
    rw [e₁] at p
    rw [e₂] at m
    exact h ⟨(isUnit_map_iff f _).mp p,(isUnit_map_iff f _).mp m⟩

theorem smul_lift (f : R →+* R') (g : ConjAct Rˣ) (a : R) : f (g • a) = liftGroup f g • f a := by
  rw [conj_smul,conj_smul,map_mul,map_mul]
  rfl

variable {X D C : Type*} {S : Complex3 X D C}

/-- A state carried along a ring map. -/
def liftState (f : R →+* R') (s : S.State (ConjAct Rˣ) R) : S.State (ConjAct R'ˣ) R' where
  U d := liftGroup f (s.U d)
  E d := f (s.E d)
  transport d := by rw [s.transport,map_inv]
  momentum d := by rw [s.momentum,map_neg,smul_lift,map_inv]

theorem hol_lift (f : R →+* R') (U : D → ConjAct Rˣ) (c : C) :
    S.hol (fun d => liftGroup f (U d)) c = liftGroup f (S.hol U c) := by
  rw [Complex3.hol,Complex3.hol,Surface.around,Surface.around,map_list_prod,List.map_map]
  rfl

variable {k k' : Type*} [CommRing k] [CommRing k'] [Algebra k R] [Algebra k' R']

theorem force_lift [Fintype C] [DecidableEq D] (f : R →+* R') (g : k →+* k') (scale : ∀ (t : k) (a : R), f (t • a) = g t • f a)
    (w : C → k) (face : ∀ c, w (S.turn c) = w c) (flip : ∀ c, w (S.op c) = w c) (s : S.State (ConjAct Rˣ) R) (d : D) :
    Complex3.force (weightedResponse S (fun c => g (w c)) (fun c => by rw [face]) (fun c => by rw [flip])) (liftState f s).U d =
      f (Complex3.force (weightedResponse S w face flip) s.U d) := by
  rw [Complex3.force,Complex3.force,map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rw [Complex3.pull,Complex3.pull]
    have h : S.hol (liftState f s).U c = liftGroup f (S.hol s.U c) := hol_lift f s.U c
    rw [h]
    change g (w c) • ((1:ℤ) • _) = f (w c • ((1:ℤ) • _))
    rw [one_smul,one_smul,scale,map_sub]
    rfl
  · rw [map_zero]

/-- A tick over the number field, carried to a place, is the tick at that place. -/
theorem tick_lift [Fintype C] [DecidableEq D] (f : R →+* R') [IsLocalHom f] (g : k →+* k')
    (scale : ∀ (t : k) (a : R), f (t • a) = g t • f a) (t : D → k) (edge : ∀ d, t (S.rev d) = t d)
    (w : C → k) (face : ∀ c, w (S.turn c) = w c) (flip : ∀ c, w (S.op c) = w c) (s : S.State (ConjAct Rˣ) R) :
    Complex3.tick4 ⟨fun d => scaledMomenta (g (t d)),fun d => by rw [edge]⟩
        (weightedResponse S (fun c => g (w c)) (fun c => by rw [face]) (fun c => by rw [flip])) (liftState f s) =
      liftState f (Complex3.tick4 ⟨fun d => scaledMomenta (t d),fun d => by rw [edge]⟩ (weightedResponse S w face flip) s) := by
  have e : ∀ d, (liftState f s).E d + Complex3.force (weightedResponse S (fun c => g (w c)) (fun c => by rw [face])
      (fun c => by rw [flip])) (liftState f s).U d = f (s.E d + Complex3.force (weightedResponse S w face flip) s.U d) := by
    intro d
    rw [force_lift f g scale w face flip s d,map_add]
    rfl
  refine Complex3.State.ext (funext fun d => ?_) (funext e)
  change ConjAct.toConjAct (cayley (g (t d) • _)) * liftGroup f (s.U d) = liftGroup f (ConjAct.toConjAct (cayley (t d • _)) * s.U d)
  rw [map_mul,e,← scale,cayley_lift]
  rfl

section Fields

variable {K L : Type*} [Field K] [Field L] {N : Type*} [Fintype N] [DecidableEq N]

/-- Matrices over a field keep their units in both directions under an embedding. -/
instance matrix_local (f : K →+* L) : IsLocalHom (f.mapMatrix : Matrix N N K →+* Matrix N N L) where
  map_nonunit A h := by
    rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
    rw [← RingHom.map_det,isUnit_iff_ne_zero] at h
    rw [isUnit_iff_ne_zero]
    rintro z
    exact h (by rw [z,map_zero])

theorem matrix_scale (f : K →+* L) (t : K) (a : Matrix N N K) : f.mapMatrix (t • a) = f t • f.mapMatrix a := by
  ext i j
  simp [Matrix.map_apply,Matrix.smul_apply]

set_option maxHeartbeats 1000000 in
/-- One run over the number field is the run at every place. -/
theorem tick_place [Fintype C] [DecidableEq D] (f : K →+* L) (t : D → K) (edge : ∀ d, t (S.rev d) = t d)
    (w : C → K) (face : ∀ c, w (S.turn c) = w c) (flip : ∀ c, w (S.op c) = w c)
    (s : S.State (ConjAct (Matrix N N K)ˣ) (Matrix N N K)) :
    Complex3.tick4 ⟨fun d => scaledMomenta (f (t d)),fun d => by rw [edge]⟩
        (weightedResponse S (fun c => f (w c)) (fun c => by rw [face]) (fun c => by rw [flip])) (liftState f.mapMatrix s) =
      liftState f.mapMatrix (Complex3.tick4 ⟨fun d => scaledMomenta (t d),fun d => by rw [edge]⟩ (weightedResponse S w face flip) s) :=
  tick_lift (R := Matrix N N K) (R' := Matrix N N L) f.mapMatrix f (matrix_scale f) t edge w face flip s

/-- The characteristic polynomial over the number field is carried to every place. -/
theorem spectrum_place (f : K →+* L) (H : Matrix N N K) : (H.map f).charpoly = H.charpoly.map f := Matrix.charpoly_map H f

end Fields

/-- Block lengths determine their letter counts, so the geometry lifts to the original counts. -/
theorem length_counts {n : ℕ} (sigma : PisotSpec.Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ))) (beta : ℝ) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (u v : List (Fin n)) (same : (u.map ell).sum = (v.map ell).sum) :
    PisotSpec.wordCounts u = PisotSpec.wordCounts v :=
  PisotSpec.Lam_injective_of_irreducible sigma irreducible beta ell lengths
    (by rw [PisotSpec.Lam_wordCounts,PisotSpec.Lam_wordCounts,same])

end Foundations.Substitutions.YangMills
