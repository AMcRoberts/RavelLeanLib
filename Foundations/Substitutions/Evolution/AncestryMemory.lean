import Foundations.Substitutions.Evolution.CutMemory
import Foundations.Substitutions.Dynamics.NonunitReturnSeparation

/-! # From the ancestry of an arriving face to its remaining travel time

One chart and one clock origin are shared. A root removed before the
clock started leaves a zero mark, while a new flip sends its incoming
critical displacement plus the direction of the outgoing edge.
-/
namespace Foundations.Substitutions.Evolution.AncestryMemory
open CausalSectors BoundaryClock CutMemory PisotSpec PisotSpec.Subst
open PisotSpec.NonunitReturnSeparation Matrix
open scoped Classical
noncomputable section
variable {n : ℕ} {S V : Finset (Addr n)} {u : Fin n → ℝ}
  {x y : Addr n} {t : ℝ} {σ : Subst n} {β : ℝ}

def origin (S : Finset (Addr n)) (u : Fin n → ℝ) (x : Addr n) :=
  if h : x ∈ S then (first_attained S u h).choose else x

theorem origin_spec (u : Fin n → ℝ) (hx : x ∈ S) :
    origin S u x ∈ S ∧ origin S u x ≤ x ∧
    firstHeight S u x = observedLength u (origin S u x) := by
  rw [origin,dif_pos hx]
  exact (first_attained S u hx).choose_spec

theorem origin_root (pos : ∀ i, 0 < u i) (hx : x ∈ S) : origin S u x ∈ Roots S := by
  obtain ⟨m,le,e⟩ := origin_spec u hx
  refine ⟨m,fun a ha lt => ?_⟩
  exact (height_strict pos lt).not_ge (e ▸ first_le (u := u) ha (lt.le.trans le))

theorem difference (u : Fin n → ℝ) (x y : Addr n) :
    observedLength u (x-y) = observedLength u x - observedLength u y := by
  simp [observedLength,mul_sub,Finset.sum_sub_distrib]

def history (S : Finset (Addr n)) (u : Fin n → ℝ) (x : Addr n) :=
  x - origin S u x

theorem history_date (u : Fin n → ℝ) (hx : x ∈ S) :
    observedLength u (history S u x) = date S u x := by
  rw [history,difference,date,(origin_spec u hx).2.2]

theorem root_history (ha : x ∈ Roots S) (u : Fin n → ℝ) :
    history S u x = 0 := by
  obtain ⟨m,le,_⟩ := origin_spec u ha.1
  exact sub_eq_zero.mpr (le.eq_or_lt.resolve_right (ha.2 _ m)).symm

def mark (S : Finset (Addr n)) (u : Fin n → ℝ) (x : Addr n) (j : Fin n) :=
  if x ∈ S then history S u x + Pi.single j 1 else 0

/-- Whichever predecessor determines the firing time supplies exactly the
same history vector, including in the case of simultaneous arrivals. -/
theorem propagate_mark (det : σ.mat.det ≠ 0) (p : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (j : Fin n) (hx : x ∈ S) (hy : x + Pi.single j 1 ∈ S)
    (active : date S u (x + Pi.single j 1) = date S u x + u j) :
    history S u (x + Pi.single j 1) = mark S u x j := by
  apply RefinementClock.time_injective det p cost
  rw [history_date u hy,mark,if_pos hx,weight_step,history_date u hx,active]

theorem decode (u : Fin n → ℝ) (S : Finset (Addr n)) (x : Addr n) (j : Fin n) (now : 0 ≤ t) :
    pending S u (date S u) t x j = max 0 (observedLength u (mark S u x j) - t) := by
  by_cases hx : x ∈ S
  · rw [pending,if_pos hx,mark,if_pos hx,weight_step,history_date u hx]
  · rw [pending,if_neg hx,mark,if_neg hx]
    simp [observedLength,now]

/-- Only the mark of a predecessor on a face of the current cut is used. -/
def sameMarks {Z : Type*} (code : Addr n → Z) (S V : Finset (Addr n)) (u : Fin n → ℝ) (t : ℝ) :=
  ∀ x, x ∉ future S (date S u) t → ∀ j : Fin n, x + Pi.single j 1 ∈ future S (date S u) t →
    code (mark S u x j) = code (mark V u x j)

theorem replay (cs : ConvexCut S) (cv : ConvexCut V) (now : 0 ≤ t)
    (same : future S (date S u) t = future V (date V u) t)
    (marks : sameMarks id S V u t) :
    ∀ y ∈ future S (date S u) t, date S u y = date V u y := by
  have front : sameFront S V u (date S u) (date V u) t t := by
    intro a ha j hj
    have eq : mark S u a j = mark V u a j := marks a ha j hj
    rw [decode _ _ _ _ now,decode _ _ _ _ now,eq]
  intro y hy
  exact sub_left_inj.mp
    (from_front (date_legal S u) (date_no_idle cs u) (date_legal V u)
      (date_no_idle cv u) now now same front y hy)

def envelope (D : Finset (Addr n)) :=
  (D ×ˢ D).image (fun p => p.1 - p.2)

theorem in_envelope {D : Finset (Addr n)} (sub : S ⊆ D) {j : Fin n}
    (m : x + Pi.single j 1 ∈ D) : mark S u x j ∈ envelope D := by
  unfold mark
  split
  · rename_i hx
    exact Finset.mem_image.mpr ⟨(_, _),Finset.mem_product.mpr ⟨m,sub (origin_spec u hx).1⟩,
      by dsimp [history]; abel⟩
  exact Finset.mem_image.mpr ⟨(_, _),Finset.mem_product.mpr ⟨m,m⟩,sub_self _⟩

/-- One finite-place resolution works for every legal cut and every
observation time in the given chart, with no bound on elapsed time. -/
theorem finite_phase_replay (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (nonunit : 1 < |σ.mat.det|) (D : Finset (Addr n)) :
    ∃ k : ℕ, ∀ (S V : Finset (Addr n)), S ⊆ D → V ⊆ D → ConvexCut S → ConvexCut V →
      ∀ (u : Fin n → ℝ) (t : ℝ), 0 ≤ t →
      future S (date S u) t = future V (date V u) t →
      sameMarks (phase σ k) S V u t →
      ∀ y ∈ future S (date S u) t, date S u y = date V u y := by
  obtain ⟨k,sep⟩ := finite_envelope_alignment σ.mat irr nonunit (envelope (envelope D))
  refine ⟨k,fun S V sd vd cs cv u t now eq marks => replay cs cv now eq ?_⟩
  intro x hx j hj
  have mem := sd (Finset.mem_filter.mp hj).1
  have a := in_envelope (u := u) sd mem
  have b := in_envelope (u := u) vd mem
  have z := marks x hx j hj
  rw [phase,phase,QuotientAddGroup.eq_iff_sub_mem] at z
  have memdiff : mark S u x j - mark V u x j ∈ envelope (envelope D) :=
    Finset.mem_image.mpr ⟨(_, _),Finset.mem_product.mpr ⟨a,b⟩,rfl⟩
  exact sub_eq_zero.mp ((sep _ memdiff).mp z)

/-- When the determinant is a unit this quotient cannot distinguish
any two displacement marks. -/
theorem unit_alias (unit : IsUnit σ.mat.det) (k : ℕ) (x y : Addr n) :
    phase σ k x = phase σ k y := by
  rw [phase,phase,QuotientAddGroup.eq_iff_sub_mem]
  have inv : IsUnit (σ.mat ^ k).det := by rw [Matrix.det_pow]; exact unit.pow k
  refine ⟨(σ.mat ^ k)⁻¹ *ᵥ (x-y),?_⟩
  change (σ.mat ^ k) *ᵥ _ = _
  rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ inv,one_mulVec]

/-- An alternative finite label: reduce each coordinate in a finite
field in which the incidence action is periodic. -/
def digit (p : ℕ) (x : Addr n) : Fin n → ZMod p := fun i => (x i : ZMod p)

theorem periodic_digit (det : σ.mat.det ≠ 0) (D : Finset (Addr n)) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧
      (∀ x : Addr n, digit p ((σ.mat ^ k) *ᵥ x) = digit p x) ∧
      Set.InjOn (digit (n := n) p) (↑D : Set (Addr n)) := by
  let m := (envelope D).sup fun v => ∑ i, (v i).natAbs
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (max m σ.mat.det.natAbs + 1)
  let : Fact p.Prime := ⟨prime⟩
  let f := Int.castRingHom (ZMod p)
  have notDvd : ¬ (p:ℤ) ∣ σ.mat.det := by
    intro h
    apply det
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simp; omega)
  have nz : f σ.mat.det ≠ 0 := fun h =>
    notDvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  let M := σ.mat.map f
  have inv : IsUnit M := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    change (f.mapMatrix σ.mat).det ≠ 0
    rw [← RingHom.map_det]
    exact nz
  obtain ⟨U,hU⟩ := inv
  refine ⟨p,orderOf U,prime,orderOf_pos U,?_,?_⟩
  · have eq : (σ.mat ^ orderOf U).map f = 1 := by
      change f.mapMatrix (σ.mat ^ orderOf U) = _
      rw [map_pow]
      change M ^ orderOf U = _
      rw [← hU,← Units.val_pow_eq_pow_val,pow_orderOf_eq_one,Units.val_one]
    intro x
    funext j
    change f (((σ.mat ^ orderOf U) *ᵥ x) j) = f (x j)
    rw [RingHom.map_mulVec,eq,one_mulVec]
    rfl
  · intro x hx y hy same
    have mem : x-y ∈ envelope D :=
      Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩
    funext j
    have bound : (x j - y j).natAbs ≤ m :=
      (Finset.single_le_sum (f := fun i => ((x-y) i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun v => ∑ i, (v i).natAbs) mem)
    have div : (p:ℤ) ∣ x j - y j :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun same.symm j)
    exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div (by simp; omega))

/-- This version applies to units and nonunits alike. The modulus and
period precede the choice of preparation and observation time. -/
theorem digit_replay (det : σ.mat.det ≠ 0) (D : Finset (Addr n)) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧
      (∀ x : Addr n, digit p ((σ.mat ^ k) *ᵥ x) = digit p x) ∧
      ∀ (S V : Finset (Addr n)), S ⊆ D → V ⊆ D → ConvexCut S → ConvexCut V →
      ∀ (u : Fin n → ℝ) (t : ℝ), 0 ≤ t →
      future S (date S u) t = future V (date V u) t →
      sameMarks (digit p) S V u t →
      ∀ y ∈ future S (date S u) t, date S u y = date V u y := by
  obtain ⟨p,k,hp,hk,act,inj⟩ := periodic_digit det (envelope D)
  refine ⟨p,k,hp,hk,act,fun S V sd vd cs cv u t now eq marks =>
    replay cs cv now eq ?_⟩
  intro x hx j hj
  have mem := sd (Finset.mem_filter.mp hj).1
  exact inj (in_envelope sd mem) (in_envelope vd mem) (marks x hx j hj)


/-- At an event cut the clock reading is the height of an integer
count vector. Translate all face marks by this vector before encoding.
The future can now be compared without identifying the clock origins. -/
def relative (S : Finset (Addr n)) (u : Fin n → ℝ) (c x : Addr n) (j : Fin n) :=
  mark S u x j - c

theorem relative_decode (S : Finset (Addr n)) (u : Fin n → ℝ)
    (c x : Addr n) (j : Fin n) (now : 0 ≤ observedLength u c) :
    pending S u (date S u) (observedLength u c) x j =
      max 0 (observedLength u (relative S u c x j)) := by
  rw [decode _ _ _ _ now,relative,difference]

def agrees {Z : Type*} (code : Addr n → Z) (S V : Finset (Addr n))
    (u : Fin n → ℝ) (c d : Addr n) :=
  ∀ x, x ∉ future S (date S u) (observedLength u c) →
    ∀ j : Fin n, x + Pi.single j 1 ∈ future S (date S u) (observedLength u c) →
    code (relative S u c x j) = code (relative V u d x j)

theorem relative_replay {Z : Type*} {D : Finset (Addr n)} {code : Addr n → Z}
    (inj : Set.InjOn code (↑(envelope (envelope D)) : Set (Addr n)))
    (sd : S ⊆ D) (vd : V ⊆ D) (cs : ConvexCut S) (cv : ConvexCut V)
    {c d : Addr n} (cm : c ∈ envelope D) (dm : d ∈ envelope D)
    (ct : 0 ≤ observedLength u c) (dt : 0 ≤ observedLength u d)
    (same : future S (date S u) (observedLength u c) = future V (date V u) (observedLength u d))
    (labels : agrees code S V u c d) :
    ∀ y ∈ future S (date S u) (observedLength u c),
      date S u y - observedLength u c = date V u y - observedLength u d := by
  apply from_front (date_legal S u) (date_no_idle cs u)
    (date_legal V u) (date_no_idle cv u) ct dt same
  intro x hx j hj
  have m := sd (Finset.mem_filter.mp hj).1
  have a : relative S u c x j ∈ envelope (envelope D) :=
    Finset.mem_image.mpr ⟨(_, _),Finset.mem_product.mpr ⟨in_envelope (u := u) sd m,cm⟩,rfl⟩
  have b : relative V u d x j ∈ envelope (envelope D) :=
    Finset.mem_image.mpr ⟨(_, _),Finset.mem_product.mpr ⟨in_envelope (u := u) vd m,dm⟩,rfl⟩
  rw [relative_decode _ _ _ _ _ ct,relative_decode _ _ _ _ _ dt,inj a b (labels x hx j hj)]

theorem event_cursor {D : Finset (Addr n)} (sd : S ⊆ D) (hx : x ∈ S) (u : Fin n → ℝ) :
    history S u x ∈ envelope D ∧ 0 ≤ observedLength u (history S u x) ∧
    observedLength u (history S u x) = date S u x := by
  rw [history_date u hx]
  exact ⟨Finset.mem_image.mpr ⟨(_, _),Finset.mem_product.mpr
    ⟨sd hx, sd (origin_spec u hx).1⟩,rfl⟩,(date_legal S u).1 _ hx,rfl⟩

theorem relative_phase_separates
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (nonunit : 1 < |σ.mat.det|) (D : Finset (Addr n)) :
    ∃ k, Set.InjOn (phase σ k) (↑(envelope (envelope D)) : Set (Addr n)) := by
  obtain ⟨k,sep⟩ := finite_envelope_alignment σ.mat irr nonunit
    (envelope (envelope (envelope D)))
  refine ⟨k,fun a ha b hb eq => ?_⟩
  rw [phase,phase,QuotientAddGroup.eq_iff_sub_mem] at eq
  have m : a-b ∈ envelope (envelope (envelope D)) :=
    Finset.mem_image.mpr ⟨(_, _),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩
  exact sub_eq_zero.mp ((sep _ m).mp eq)

/-- A fresh face starts with the travel vector of its own direction. -/
theorem fresh_face (hx : x ∈ S) (u : Fin n → ℝ) (j : Fin n) :
    relative S u (history S u x) x j = Pi.single j 1 := by
  rw [relative,mark,if_pos hx,add_sub_cancel_left]

/-- A zero register denotes an expired input. No timestamp of an expired
input is kept. Only the height of the register is read by the clock. -/
def clear (u : Fin n → ℝ) (v : Addr n) :=
  if 0 < observedLength u v then v else 0

theorem clear_height (u : Fin n → ℝ) (v : Addr n) :
    observedLength u (clear u v) = max 0 (observedLength u v) := by
  unfold clear
  split
  · rename_i h; exact (max_eq_right h.le).symm
  · rename_i h; rw [max_eq_left (le_of_not_gt h)]; simp [observedLength]

/-- Subtracting a nonnegative time step and clearing expired entries
commutes with clearing the old state first. -/
theorem countdown (u : Fin n → ℝ) (v step : Addr n)
    (nonneg : 0 ≤ observedLength u step) :
    clear u (clear u v - step) = clear u (v - step) := by
  by_cases live : 0 < observedLength u v
  · rw [show clear u v = v from if_pos live]
  have past : ¬ 0 < observedLength u (v - step) := by rw [difference]; linarith
  have zero : ¬ 0 < observedLength u (0 - step) := by
    rw [difference,show observedLength u 0 = 0 by simp [observedLength]]
    linarith
  rw [show clear u v = 0 from if_neg live,
      show clear u (0-step) = 0 from if_neg zero,show clear u (v-step) = 0 from if_neg past]

theorem update_face (u : Fin n → ℝ) (S : Finset (Addr n)) (x c d : Addr n)
    (j : Fin n) (later : observedLength u c ≤ observedLength u d) :
    clear u (clear u (relative S u c x j) - (d-c)) = clear u (relative S u d x j) := by
  rw [countdown u _ _ (by rw [difference]; linarith)]
  unfold relative
  congr 1
  abel

/-- The maximum remaining input delay at a minimal unfinished event
is its exact next firing time relative to the cut. -/
theorem ready_time (cs : ConvexCut S) (hx : x ∈ future S (date S u) t) (now : 0 ≤ t)
    (first : ∀ y ∈ future S (date S u) t, ¬ y < x) :
    boundaryRelease S u (date S u) t x = date S u x - t := by
  have h := (replay_boundary (date_legal S u) (date_no_idle cs u) now).2 x hx
  rcases h.2.2 with eq|⟨z,hz,j,e,_⟩
  · exact eq.symm
  · exact (first z hz (edge_lt ⟨j,e⟩)).elim

theorem earliest_ready (pos : ∀ a, 0 < u a)
    (hx : x ∈ future S (date S u) t)
    (first : ∀ y ∈ future S (date S u) t, date S u x ≤ date S u y) :
    ∀ y ∈ future S (date S u) t, ¬ y < x := by
  intro y hy lt
  have a := (Finset.mem_filter.mp hx).1
  have b := (Finset.mem_filter.mp hy).1
  obtain ⟨v,hv,le,e⟩ := first_attained S u b
  have weight := height_strict pos lt
  have low := first_le (u := u) hv (le.trans lt.le)
  have early := first y hy
  unfold date at early
  linarith

/-- A code separating the finite signed displacement set reconstructs
the remaining times even after all spent marks are reset to zero. -/
theorem cleared_replay {Z : Type*} {D : Finset (Addr n)} {code : Addr n → Z}
    (inj : Set.InjOn code (↑(envelope (envelope D)) : Set (Addr n)))
    (sd : S ⊆ D) (vd : V ⊆ D) (cs : ConvexCut S) (cv : ConvexCut V)
    {c d : Addr n} (cm : c ∈ envelope D) (dm : d ∈ envelope D)
    (ct : 0 ≤ observedLength u c) (dt : 0 ≤ observedLength u d)
    (same : future S (date S u) (observedLength u c) = future V (date V u) (observedLength u d))
    (labels : agrees (fun v => code (clear u v)) S V u c d) :
    ∀ y ∈ future S (date S u) (observedLength u c),
      date S u y - observedLength u c = date V u y - observedLength u d := by
  apply from_front (date_legal S u) (date_no_idle cs u)
    (date_legal V u) (date_no_idle cv u) ct dt same
  intro x hx j hj
  have m := sd (Finset.mem_filter.mp hj).1
  have mem {U : Finset (Addr n)} {v : Addr n} (sub : U ⊆ D) (h : v ∈ envelope D) :
      clear u (relative U u v x j) ∈ envelope (envelope D) := by
    unfold clear
    split
    · exact Finset.mem_image.mpr ⟨(_, _),Finset.mem_product.mpr ⟨in_envelope (u := u) sub m,h⟩,rfl⟩
    exact Finset.mem_image.mpr ⟨(v,v),Finset.mem_product.mpr ⟨h,h⟩,sub_self _⟩
  have eq := inj (mem sd cm) (mem vd dm) (labels x hx j hj)
  rw [relative_decode _ _ _ _ _ ct,relative_decode _ _ _ _ _ dt,
      ← clear_height,← clear_height,eq]

/-- At an event cut, read only the cleared marks of the incoming faces
of a ready cell. Their maximum height is the remaining time to firing. -/
theorem ready_from_marks (cs : ConvexCut S) {c : Addr n}
    (hx : x ∈ future S (date S u) (observedLength u c))
    (now : 0 ≤ observedLength u c)
    (first : ∀ y ∈ future S (date S u) (observedLength u c), ¬ y < x) :
    let f := fun j : Fin n =>
      observedLength u (clear u (relative S u c (x-Pi.single j 1) j))
    date S u x - observedLength u c =
      (insert (0 : ℝ) (Finset.univ.image f)).max' (Finset.insert_nonempty _ _) := by
  dsimp only
  rw [← ready_time cs hx now first]
  have e : (fun j : Fin n =>
      if x - Pi.single j 1 ∈ future S (date S u) (observedLength u c) then 0
      else pending S u (date S u) (observedLength u c) (x-Pi.single j 1) j) =
      (fun j : Fin n => observedLength u (clear u (relative S u c (x-Pi.single j 1) j))) := by
    funext j
    have off : x - Pi.single j 1 ∉ future S (date S u) (observedLength u c) :=
      fun m => first _ m (edge_lt ⟨j,(sub_add_cancel _ _).symm⟩)
    rw [if_neg off,clear_height,relative_decode _ _ _ _ _ now]
  unfold boundaryRelease
  dsimp only
  simp only [e]

end
end Foundations.Substitutions.Evolution.AncestryMemory
