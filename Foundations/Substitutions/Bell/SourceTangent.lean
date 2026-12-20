import Foundations.Substitutions.Bell.ArrivalMetric
import Foundations.Substitutions.Evolution.BoundaryClock

namespace Foundations.Substitutions.Bell.FaceRace
open Foundations.Substitutions.Evolution CausalSectors BoundaryClock
open PisotSpec.NonunitReturnSeparation
noncomputable section
open scoped Classical
variable {n : ℕ} {S : Finset (Addr n)} {u : Fin n → ℝ} {x a : Addr n}

theorem mem_recut {A : Set (Addr n)} :
    x ∈ recut S A ↔ x ∈ S ∧ (x ∉ Roots S ∨ x ∉ A) := by
  unfold recut
  exact Finset.mem_filter

/-- An actual change of preparation, with the edge travel time cancelling. -/
def response (S : Finset (Addr n)) (u : Fin n → ℝ) (x a : Addr n) :=
  date S u x - date (recut S {a}) u x

theorem fixed_root (hx : x ∈ nextCut S) (ha : a ∈ S) (ax : a ≤ x)
    (first : firstHeight S u x = observedLength u a) (b : Addr n) (ne : a ≠ b) :
    response S u x b = 0 := by
  have xm : x ∈ recut S {b} :=
    mem_recut.mpr ⟨(in_next.mp hx).1, Or.inl (in_next.mp hx).2⟩
  have am : a ∈ recut S {b} := mem_recut.mpr ⟨ha, Or.inr ne⟩
  obtain ⟨z,zm,zx,ez⟩ := first_attained _ u xm
  have lb := first_le (u := u) (mem_recut.mp zm).1 zx
  have ub := first_le (u := u) am ax
  unfold response date
  linarith

/-- At the initial cut each nonzero arm response has exactly one driver. -/
theorem one_driver (pos : ∀ i, 0 < u i) (hx : x ∈ nextCut S) :
    ∃ a ∈ Roots S, ∀ b, a ≠ b → response S u x b = 0 := by
  obtain ⟨v,hv,vx,e⟩ := first_root pos (in_next.mp hx).1
  exact ⟨v,hv,fixed_root hx hv.1 vx e⟩

/-- In an isolated past the response is the shortest available first step. -/
theorem shortest_response (cut : ConvexCut S) (pos : ∀ i, 0 < u i)
    (hx : x ∈ nextCut S) (own : ∀ v ∈ Roots S, v ≤ x → v = a)
    (k : Fin n) (short : ∀ j, u k ≤ u j)
    (step : a + Pi.single k 1 ≤ x) :
    response S u x a = u k := by
  obtain ⟨v,hv,vx,e⟩ := first_root pos (in_next.mp hx).1
  obtain rfl := own v hv vx
  have sm := cut _ hv.1 _ (in_next.mp hx).1 _ (edge_lt ⟨k,rfl⟩).le step
  have sn : v + Pi.single k 1 ∈ nextCut S :=
    in_next.mpr ⟨sm, fun h => h.2 v hv.1 (edge_lt ⟨k,rfl⟩)⟩
  have xm : x ∈ recut S {v} :=
    mem_recut.mpr ⟨(in_next.mp hx).1, Or.inl (in_next.mp hx).2⟩
  have mm : v + Pi.single k 1 ∈ recut S {v} :=
    mem_recut.mpr ⟨sm, Or.inl (in_next.mp sn).2⟩
  have ub := first_le (u := u) mm step
  rw [weight_step] at ub
  obtain ⟨z,hz,zx,ez⟩ := first_attained _ u xm
  obtain ⟨w,hw,wz,_⟩ := first_root pos (mem_recut.mp hz).1
  have wv := own w hw (wz.trans zx)
  subst w
  have vz : v < z := wz.lt_of_ne (by
    rintro rfl
    exact (mem_recut.mp hz).2.elim (fun h => h hv) (fun h => h rfl))
  obtain ⟨_,⟨j,rfl⟩,le⟩ := first_step vz
  have lb := (height_strict pos).monotone le
  rw [weight_step] at lb
  unfold response date
  linarith [short j]


def twoCones (a b p : Addr n) := Finset.Icc a p ∪ Finset.Icc b p

theorem two_convex (a b p : Addr n) : ConvexCut (twoCones a b p) := by
  intro s hs t ht y sy yt
  simp only [twoCones,Finset.mem_union,Finset.mem_Icc] at *
  have yp := yt.trans (ht.elim And.right And.right)
  exact hs.imp (fun h => ⟨h.1.trans sy,yp⟩) (fun h => ⟨h.1.trans sy,yp⟩)

/-- A predecessor in just the first cone records one source in the
two intervention coordinates, with gain fixed by the shortest step. -/
theorem cone_response (pos : ∀ i, 0 < u i) (k : Fin n) (short : ∀ j, u k ≤ u j)
    (a b p x : Addr n) (step : a + Pi.single k 1 ≤ x) (xp : x ≤ p)
    (other : ¬ b ≤ x) (distinct : a ≠ b) :
    response (twoCones a b p) u x a = u k ∧ response (twoCones a b p) u x b = 0 := by
  have ax := (edge_lt (show Edge a (a + Pi.single k 1) from ⟨k,rfl⟩)).trans_le step
  have am : a ∈ twoCones a b p := Finset.mem_union.mpr
    (.inl (Finset.mem_Icc.mpr ⟨le_rfl,ax.le.trans xp⟩))
  have xm : x ∈ twoCones a b p := Finset.mem_union.mpr
    (.inl (Finset.mem_Icc.mpr ⟨ax.le,xp⟩))
  have hx := in_next.mpr (show x ∈ twoCones a b p ∧ x ∉ Roots (twoCones a b p)
    from ⟨xm, fun h => h.2 a am ax⟩)
  have own : ∀ v ∈ Roots (twoCones a b p), v ≤ x → v = a := by
    intro v hv vx
    rcases Finset.mem_union.mp hv.1 with h|h
    · exact ((Finset.mem_Icc.mp h).1.eq_or_lt.resolve_right (hv.2 a am)).symm
    · exact (other ((Finset.mem_Icc.mp h).1.trans vx)).elim
  refine ⟨shortest_response (two_convex _ _ _) pos hx own k short step,?_⟩
  obtain ⟨w,hw,wx,e⟩ := first_root pos xm
  rw [own w hw wx] at e
  exact fixed_root hx am ax.le e b distinct

/-- Normalized dot product of two measured source displacements. -/
def cosine2 (x y u v : ℝ) :=
  (x*u + y*v) / (Real.sqrt (x^2+y^2)*Real.sqrt (u^2+v^2))

theorem exchange_score {h : ℝ} (hh : 0 < h) :
    cosine2 h 0 h h + cosine2 h 0 h (-h) +
    cosine2 0 h h h - cosine2 0 h h (-h) = 2*Real.sqrt 2 := by
  have e : Real.sqrt (h^2+h^2) = h * Real.sqrt 2 := diagonal_equal h hh.le
  have hp := Real.sqrt_pos.mpr (show (0:ℝ) < 2 by norm_num)
  simp only [cosine2,neg_sq,zero_pow (by decide : 2 ≠ 0),zero_add,add_zero,
    Real.sqrt_sq hh.le,e,zero_mul]
  field_simp
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

def exchangeRead (a b c d : ℝ × ℝ) :=
  cosine2 a.1 a.2 (c.1+d.1) (c.2+d.2) +
  cosine2 a.1 a.2 (c.1-d.1) (c.2-d.2) +
  cosine2 b.1 b.2 (c.1+d.1) (c.2+d.2) -
  cosine2 b.1 b.2 (c.1-d.1) (c.2-d.2)

def armRead (S : Finset (Addr n)) (u : Fin n → ℝ) (a b x : Addr n) :=
  (response S u x a, response S u x b)

/-- The score is computed from four pairs of actual recut dates. -/
theorem two_cone_score (pos : ∀ i, 0 < u i) (k : Fin n) (short : ∀ j, u k ≤ u j)
    (a b p x y z w : Addr n) (ne : a ≠ b)
    (ax : a + Pi.single k 1 ≤ x) (xp : x ≤ p) (bx : ¬ b ≤ x)
    (by' : b + Pi.single k 1 ≤ y) (yp : y ≤ p) (ay : ¬ a ≤ y)
    (az : a + Pi.single k 1 ≤ z) (zp : z ≤ p) (bz : ¬ b ≤ z)
    (bw : b + Pi.single k 1 ≤ w) (wp : w ≤ p) (aw : ¬ a ≤ w) :
    let R := armRead (twoCones a b p) u a b
    exchangeRead (R x) (R y) (R z) (R w) = 2 * Real.sqrt 2 := by
  have ex := cone_response pos k short a b p x ax xp bx ne
  have ez := cone_response pos k short a b p z az zp bz ne
  have ey := cone_response pos k short b a p y by' yp ay ne.symm
  have ew := cone_response pos k short b a p w bw wp aw ne.symm
  have rev : twoCones b a p = twoCones a b p := Finset.union_comm _ _
  rw [rev] at ey ew
  simp only [armRead, exchangeRead, ex.1,ex.2,ey.1,ey.2,ez.1,ez.2,ew.1,ew.2,
    add_zero,zero_add,sub_zero,zero_sub]
  exact exchange_score (pos k)


/-- Even in the simultaneous experiment, only the root in this past
changes its clock. The subset may include any other preparation. -/
theorem cone_joint (pos : ∀ i, 0 < u i) (k : Fin n) (short : ∀ j, u k ≤ u j)
    (a b p x : Addr n) (step : a + Pi.single k 1 ≤ x) (xp : x ≤ p)
    (other : ¬ b ≤ x) (distinct : a ≠ b) (A : Set (Addr n)) :
    let C := twoCones a b p
    date C u x - date (recut C A) u x = if a ∈ A then u k else 0 := by
  let C := twoCones a b p
  have ax := (edge_lt (show Edge a (a + Pi.single k 1) from ⟨k,rfl⟩)).trans_le step
  have am : a ∈ C := Finset.mem_union.mpr
    (.inl (Finset.mem_Icc.mpr ⟨le_rfl,ax.le.trans xp⟩))
  have xm : x ∈ C := Finset.mem_union.mpr
    (.inl (Finset.mem_Icc.mpr ⟨ax.le,xp⟩))
  have own : ∀ v ∈ Roots C, v ≤ x → v = a := by
    intro v hv vx
    rcases Finset.mem_union.mp hv.1 with h|h
    · exact ((Finset.mem_Icc.mp h).1.eq_or_lt.resolve_right (hv.2 a am)).symm
    · exact (other ((Finset.mem_Icc.mp h).1.trans vx)).elim
  have same (B : Set (Addr n)) (h : a ∈ A ↔ a ∈ B) :
      date (recut C A) u x = date (recut C B) u x := by
    have pe : past (recut C A) x = past (recut C B) x := by
      ext v
      simp only [past, Finset.mem_filter, mem_recut]
      by_cases vle : v ≤ x
      · by_cases hv : v ∈ Roots C
        · have e : v ∈ A ↔ v ∈ B := by rw [own v hv vle]; exact h
          simp only [e]
        · simp [hv]
      · simp [vle]
    unfold date firstHeight
    simp only [pe]
  change date C u x - date (recut C A) u x = _
  by_cases h : a ∈ A
  · rw [if_pos h, same {a} (by simp [h])]
    exact (cone_response pos k short a b p x step xp other distinct).1
  · rw [if_neg h, same {b} (by simp [h,distinct])]
    exact (cone_response pos k short a b p x step xp other distinct).2

end
end Foundations.Substitutions.Bell.FaceRace
