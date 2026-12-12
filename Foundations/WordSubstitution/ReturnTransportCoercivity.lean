import Foundations.WordSubstitution.ReturnTransport

/-!
# Quantitative rigidity from an actual finite return word

The coefficient is derived from the checked shared-predecessor connectivity,
not supplied as a spectral-gap hypothesis. Transports may be noncommutative.
The metric assumptions say exactly that left and right translations are
isometries (for example the operator-norm metric on unitary operators).

This does not assert that an NC trap supplies letter-local transport.
-/
namespace Foundations.WordSubstitution.ReturnTransportCoercivity

open Foundations.Substitutions.Dynamics.SubstitutionRecurrence
open Foundations.WordSubstitution.ReturnTransport

variable {A : Type*} [Fintype A] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
/-- A finite derivation of connectivity gives a quantitative path bound.
The natural coefficient depends only on the source relation proof. -/
theorem connection_bound (w : List A) (a b : A)
    (connected : Relation.EqvGen (SharedLeftNeighbour w) a b) :
    ∃ C : ℕ, ∀ {G : Type*} [PseudoMetricSpace G] [Group G]
      (g height : A → G) (d : ℝ), 0 ≤ d →
      (∀ x y, Adjacent w x y → dist (height y) (height x * g x) ≤ d) →
      dist (height a) (height b) ≤ C * d := by
  induction connected with
  | @rel a b shared =>
      refine ⟨2, ?_⟩
      intro G _ _ g height d hd step
      obtain ⟨c,ha,hb⟩ := shared
      calc
        dist (height a) (height b) ≤
            dist (height a) (height c*g c) + dist (height c*g c) (height b) :=
          dist_triangle _ _ _
        _ ≤ d+d := add_le_add (step c a ha) (by simpa [dist_comm] using step c b hb)
        _ = (2:ℕ)*d := by norm_num; ring
  | refl a =>
      refine ⟨0, ?_⟩
      intros
      simp
  | @symm a b related ih =>
      obtain ⟨C,hC⟩ := ih
      refine ⟨C, ?_⟩
      intro G _ _ g height d hd step
      simpa [dist_comm] using hC g height d hd step
  | @trans a b c first second ih1 ih2 =>
      obtain ⟨C,hC⟩ := ih1
      obtain ⟨D,hD⟩ := ih2
      refine ⟨C+D, ?_⟩
      intro G _ _ g height d hd step
      calc
        dist (height a) (height c) ≤ dist (height a) (height b)+dist (height b) (height c) :=
          dist_triangle _ _ _
        _ ≤ C*d+D*d := add_le_add (hC g height d hd step) (hD g height d hd step)
        _ = (C+D:ℕ)*d := by push_cast; ring

/-- A bound for every letter is forced by approximate steps in the SAME
connected source word. No compactness or finite-dimensionality of G is used. -/
theorem finite_step_coercivity (w : List A)
    (right : ∀ a, ∃ b, Adjacent w a b)
    (connected : ∀ a b, Relation.EqvGen (SharedLeftNeighbour w) a b) :
    ∃ C : ℕ, ∀ {G : Type*} [PseudoMetricSpace G] [Group G]
      (leftInvariant : ∀ x y z : G, dist (x*y) (x*z)=dist y z)
      (g height : A → G) (d : ℝ), 0 ≤ d →
      (∀ x y, Adjacent w x y → dist (height y) (height x*g x) ≤ d) →
      ∀ a, dist (g a) 1 ≤ C*d := by
  classical
  choose cost bounds using fun a b => connection_bound w a b (connected a b)
  let K := ∑ a, ∑ b, cost a b
  have cost_le (a b : A) : cost a b ≤ K := by
    exact (Finset.single_le_sum (f := fun b => cost a b)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, cost a b)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  refine ⟨K+1, ?_⟩
  intro G _ _ leftInvariant g height d hd step a
  obtain ⟨b,hab⟩ := right a
  have hb := bounds b a g height d hd step
  have hc : (cost b a : ℝ)*d ≤ (K:ℝ)*d := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cost_le b a) hd
  calc
    dist (g a) 1 = dist (height a*g a) (height a) := by
      simpa using (leftInvariant (height a) (g a) 1).symm
    _ ≤ dist (height a*g a) (height b)+dist (height b) (height a) := dist_triangle _ _ _
    _ ≤ d+(K:ℝ)*d := add_le_add (by simpa [dist_comm] using step a b hab) (hb.trans hc)
    _ = (K+1:ℕ)*d := by push_cast; ring

/-- Quantitative return rigidity. If every literal same-label return
changes prefix transport by at most d, every letter acts within C*d of
identity. C is derived once from the actual finite source word. -/
theorem finite_return_coercivity (w : List A)
    (right : ∀ a, ∃ b, Adjacent w a b)
    (connected : ∀ a b, Relation.EqvGen (SharedLeftNeighbour w) a b) :
    ∃ C : ℕ, ∀ {G : Type*} [PseudoMetricSpace G] [Group G]
      (leftInvariant : ∀ x y z : G, dist (x*y) (x*z)=dist y z)
      (rightInvariant : ∀ x y z : G, dist (y*x) (z*x)=dist y z)
      (g : A → G) (d : ℝ), 0 ≤ d →
      (∀ i j : Fin w.length, w[i]=w[j] →
        dist (wordValue g (w.take i.val)) (wordValue g (w.take j.val)) ≤ d) →
      ∀ a, dist (g a) 1 ≤ C*d := by
  obtain ⟨C,hC⟩ := finite_step_coercivity w right connected
  refine ⟨2*C, ?_⟩
  intro G _ _ leftInvariant rightInvariant g d hd returns
  have occurs (a : A) : a ∈ w := by
    obtain ⟨b,i,hi,ha,hb⟩ := right a
    exact ha ▸ List.getElem_mem (by omega : i<w.length)
  let height : A → G := fun a => wordValue g (w.take (w.idxOf a))
  have at_cut (i : ℕ) (hi : i<w.length) :
      dist (wordValue g (w.take i)) (height w[i]) ≤ d := by
    exact returns ⟨i,hi⟩ ⟨w.idxOf w[i],List.idxOf_lt_length_iff.mpr (occurs w[i])⟩
      (List.getElem_idxOf _).symm
  have steps (a b : A) (hab : Adjacent w a b) :
      dist (height b) (height a*g a) ≤ 2*d := by
    obtain ⟨i,hi,ha,hb⟩ := hab
    have hi0 : i<w.length := by omega
    have hs := prefix_step g w i hi0
    rw [ha] at hs
    have first : dist (height b) (wordValue g (w.take (i+1))) ≤ d := by
      simpa [hb,dist_comm] using at_cut (i+1) hi
    have second : dist (wordValue g (w.take (i+1))) (height a*g a) ≤ d := by
      rw [hs,rightInvariant]
      simpa [ha] using at_cut i hi0
    calc
      _ ≤ dist (height b) (wordValue g (w.take (i+1)))+
          dist (wordValue g (w.take (i+1))) (height a*g a) := dist_triangle _ _ _
      _ ≤ d+d := add_le_add first second
      _ = 2*d := by ring
  intro a
  have bound := hC leftInvariant g height (2*d) (by positivity) steps a
  calc
    dist (g a) 1 ≤ (C:ℝ)*(2*d) := bound
    _ = (2*C:ℕ)*d := by push_cast; ring

/-- Energy uses literal occurrence pairs, not merely their original
abelianized return vectors. Repeated returns remain separate summands. -/
noncomputable def returnEnergy {G : Type*} [PseudoMetricSpace G] [Group G]
    (w : List A) (g : A → G) : ℝ :=
  ∑ ij : Fin w.length × Fin w.length,
    if w[ij.1]=w[ij.2] then
      dist (wordValue g (w.take ij.1.val)) (wordValue g (w.take ij.2.val)) ^ 2 else 0

theorem returnEnergy_nonnegative {G : Type*} [PseudoMetricSpace G] [Group G]
    (w : List A) (g : A → G) : 0 ≤ returnEnergy w g := by
  apply Finset.sum_nonneg
  intro ij _
  split_ifs <;> positivity

theorem return_distance_sq_le {G : Type*} [PseudoMetricSpace G] [Group G]
    (w : List A) (g : A → G) (i j : Fin w.length) (same : w[i]=w[j]) :
    dist (wordValue g (w.take i.val)) (wordValue g (w.take j.val)) ^ 2 ≤ returnEnergy w g := by
  have h := Finset.single_le_sum
    (f := fun ij : Fin w.length × Fin w.length =>
      if w[ij.1]=w[ij.2] then
        dist (wordValue g (w.take ij.1.val)) (wordValue g (w.take ij.2.val)) ^ 2 else 0)
    (by intro ij _; split_ifs <;> positivity) (Finset.mem_univ (i,j))
  simpa only [same,if_pos,returnEnergy] using h

/-- A positive quadratic coercivity coefficient follows from source
connectivity, uniformly over the transport group and its dimension. -/
theorem finite_return_energy_coercivity (w : List A)
    (right : ∀ a, ∃ b, Adjacent w a b)
    (connected : ∀ a b, Relation.EqvGen (SharedLeftNeighbour w) a b) :
    ∃ C : ℕ, 0 < C ∧ ∀ {G : Type*} [PseudoMetricSpace G] [Group G]
      (_leftInvariant : ∀ x y z : G, dist (x*y) (x*z)=dist y z)
      (_rightInvariant : ∀ x y z : G, dist (y*x) (z*x)=dist y z)
      (g : A → G) (a : A), dist (g a) 1 ^ 2 ≤ (C:ℝ)^2 * returnEnergy w g := by
  obtain ⟨C,hC⟩ := finite_return_coercivity w right connected
  refine ⟨C+1, by omega, ?_⟩
  intro G _ _ leftInvariant rightInvariant g a
  have energy_nonnegative := returnEnergy_nonnegative w g
  have bounds (i j : Fin w.length) (same : w[i]=w[j]) :
      dist (wordValue g (w.take i.val)) (wordValue g (w.take j.val)) ≤
        Real.sqrt (returnEnergy w g) :=
    Real.le_sqrt_of_sq_le (return_distance_sq_le w g i j same)
  have estimate := hC leftInvariant rightInvariant g (Real.sqrt (returnEnergy w g))
    (Real.sqrt_nonneg _) bounds a
  have square : dist (g a) 1 ^ 2 ≤ ((C:ℝ)*Real.sqrt (returnEnergy w g))^2 :=
    pow_le_pow_left₀ (dist_nonneg) estimate 2
  rw [mul_pow,Real.sq_sqrt energy_nonnegative] at square
  have constant : (C:ℝ)^2 ≤ ((C+1:ℕ):ℝ)^2 := by push_cast; nlinarith
  exact square.trans (mul_le_mul_of_nonneg_right constant energy_nonnegative)

/-- Concrete quantum/gauge specialization: both invariance laws are
proved for the norm metric on the unitary group of any C*-ring. -/
theorem unitary_dist_left {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]
    (x y z : unitary R) : dist (x*y) (x*z)=dist y z := by
  change dist ((x*y:unitary R):R) ((x*z:unitary R):R)=dist (y:R) (z:R)
  simp only [dist_eq_norm,Submonoid.coe_mul]
  rw [← mul_sub,CStarRing.norm_coe_unitary_mul]

theorem unitary_dist_right {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]
    (x y z : unitary R) : dist (y*x) (z*x)=dist y z := by
  change dist ((y*x:unitary R):R) ((z*x:unitary R):R)=dist (y:R) (z:R)
  simp only [dist_eq_norm,Submonoid.coe_mul]
  rw [← sub_mul,CStarRing.norm_mul_coe_unitary]

theorem unitary_return_energy_coercivity (w : List A)
    (right : ∀ a, ∃ b, Adjacent w a b)
    (connected : ∀ a b, Relation.EqvGen (SharedLeftNeighbour w) a b) :
    ∃ C : ℕ, 0 < C ∧ ∀ {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]
      (g : A → unitary R) (a : A),
      ‖(g a:R)-1‖^2 ≤ (C:ℝ)^2 * returnEnergy w g := by
  obtain ⟨C,hpos,hC⟩ := finite_return_energy_coercivity w right connected
  refine ⟨C,hpos,?_⟩
  intro R _ _ _ g a
  have bound := hC unitary_dist_left unitary_dist_right g a
  change dist (g a:R) (1:R)^2 ≤ _ at bound
  simpa only [dist_eq_norm] using bound

end Foundations.WordSubstitution.ReturnTransportCoercivity
