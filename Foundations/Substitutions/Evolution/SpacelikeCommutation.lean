import Foundations.Substitutions.Evolution.CausalSectors

/-! # Spacelike commutation on the substitution lattice

Observables live on the address lattice of a substitution at a fixed
refinement level. One tick lets support cross one face, in either
direction, exactly as the classical `update` of `CausalSectors` does.
Every tick may use a different law.

* Support grows by at most one face neighbourhood per tick.
* Evolved observables commute whenever their grown supports are disjoint.
* Observables seeded in charge sectors with no common future commute at
  every pair of times: the sectors are superselection sectors.
* The pointwise net with values in any ring, driven by site-dependent ring
  automorphisms along any face, is an instance. Over a noncommutative ring,
  observables at one site need not commute, so the separation hypothesis
  carries content.
-/

namespace Foundations.Substitutions.Evolution.SpacelikeCommutation

open PisotSpec PisotSpec.Subst Matrix CausalSectors

variable {n : ℕ} (σ : Subst n) (k : ℕ)

/-- One tick of the face neighbourhood: stay, or cross one face either way. -/
def near (R : Set (Addr n)) : Set (Addr n) :=
  {y | y ∈ R ∨ ∃ a, y - jump σ k a ∈ R ∨ y + jump σ k a ∈ R}

/-- The face neighbourhood after `r` ticks. -/
def grow : ℕ → Set (Addr n) → Set (Addr n)
  | 0, R => R
  | r+1, R => near σ k (grow r R)

theorem subset_near (R : Set (Addr n)) : R ⊆ near σ k R := fun _ hy => Or.inl hy

theorem near_mono {R S : Set (Addr n)} (h : R ⊆ S) : near σ k R ⊆ near σ k S := by
  rintro y (hy | ⟨a, hy | hy⟩)
  · exact Or.inl (h hy)
  · exact Or.inr ⟨a, Or.inl (h hy)⟩
  · exact Or.inr ⟨a, Or.inr (h hy)⟩

theorem grow_mono (r : ℕ) {R S : Set (Addr n)} (h : R ⊆ S) : grow σ k r R ⊆ grow σ k r S := by
  induction r with
  | zero => exact h
  | succ r ih => exact near_mono σ k ih

/-- Crossing a face backwards keeps the charge. -/
theorem phase_back (y : Addr n) (a : Fin n) : phase σ k (y - jump σ k a) = phase σ k y := by
  have h := phase_shift σ k (y - jump σ k a) (Pi.single a 1)
  change phase σ k (y - jump σ k a + jump σ k a) = phase σ k (y - jump σ k a) at h
  rw [sub_add_cancel] at h
  exact h.symm

/-- Crossing a face forwards keeps the charge. -/
theorem phase_forward (y : Addr n) (a : Fin n) : phase σ k (y + jump σ k a) = phase σ k y := by
  have h := phase_shift σ k y (Pi.single a 1)
  change phase σ k (y + jump σ k a) = phase σ k y at h
  exact h

/-- Every address reached by growth carries the charge of a seed address. -/
theorem grow_phase {R : Set (Addr n)} (r : ℕ) :
    ∀ y ∈ grow σ k r R, ∃ x ∈ R, phase σ k y = phase σ k x := by
  induction r with
  | zero => exact fun y hy => ⟨y, hy, rfl⟩
  | succ r ih =>
    rintro y (hy | ⟨a, hy | hy⟩)
    · exact ih y hy
    · obtain ⟨x, hx, e⟩ := ih _ hy
      exact ⟨x, hx, (phase_back σ k y a).symm.trans e⟩
    · obtain ⟨x, hx, e⟩ := ih _ hy
      exact ⟨x, hx, (phase_forward σ k y a).symm.trans e⟩

/-- Seeds whose charges differ have disjoint grown supports at every pair of times. -/
theorem grow_disjoint {R S : Set (Addr n)}
    (apart : ∀ x ∈ R, ∀ y ∈ S, phase σ k x ≠ phase σ k y) (t s : ℕ) :
    Disjoint (grow σ k t R) (grow σ k s S) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨x, hx, ex⟩ := grow_phase σ k t z hz
  obtain ⟨y, hy, ey⟩ := grow_phase σ k s z hz'
  exact apart x hx y hy (ex.symm.trans ey)

/-- A local net over the address lattice: observables localized in
disjoint regions commute. -/
structure Net (A : Type*) [Ring A] (n : ℕ) where
  loc : A → Set (Addr n) → Prop
  mono : ∀ {a : A} {R S : Set (Addr n)}, R ⊆ S → loc a R → loc a S
  commute : ∀ {a b : A} {R S : Set (Addr n)}, loc a R → loc b S → Disjoint R S → Commute a b

variable {A : Type*} [Ring A]

/-- One tick of local dynamics: support crosses at most one face. -/
structure Tick (N : Net A n) where
  map : A →+* A
  spread : ∀ {a : A} {R : Set (Addr n)}, N.loc a R → N.loc (map a) (near σ k R)

variable {σ k} {N : Net A n}

/-- Heisenberg evolution through a sequence of possibly different ticks. -/
def evolve (T : ℕ → Tick σ k N) : ℕ → A → A
  | 0, a => a
  | t+1, a => (T t).map (evolve T t a)

/-- Light cone: after `t` ticks an observable seeded in `R` is localized
in the `t`-fold face neighbourhood of `R`. -/
theorem evolve_loc (T : ℕ → Tick σ k N) {a : A} {R : Set (Addr n)} (h : N.loc a R) (t : ℕ) :
    N.loc (evolve T t a) (grow σ k t R) := by
  induction t with
  | zero => exact h
  | succ t ih => exact (T t).spread ih

/-- Spacelike commutation: evolved observables commute whenever their
light cones at the two times are disjoint. -/
theorem spacelike_commute (T : ℕ → Tick σ k N) {a b : A} {R S : Set (Addr n)}
    (ha : N.loc a R) (hb : N.loc b S) (t s : ℕ)
    (sep : Disjoint (grow σ k t R) (grow σ k s S)) :
    Commute (evolve T t a) (evolve T s b) :=
  N.commute (evolve_loc T ha t) (evolve_loc T hb s) sep

/-- Superselection: observables seeded in charge classes with no common
future commute at every pair of times. -/
theorem sector_commute (T : ℕ → Tick σ k N) {a b : A} {R S : Set (Addr n)}
    (ha : N.loc a R) (hb : N.loc b S)
    (noMeet : ∀ x ∈ R, ∀ y ∈ S, ¬ ∃ z r s, Path σ k x r z ∧ Path σ k y s z) (t s : ℕ) :
    Commute (evolve T t a) (evolve T s b) :=
  spacelike_commute T ha hb t s (grow_disjoint σ k
    (fun x hx y hy e => noMeet x hx y hy ((common_future σ k x y).mpr e)) t s)

/-! ## The pointwise net -/

variable (B : Type*) [Ring B]

/-- Values in `B` at every address. An observable is localized in `R`
when its value is central at every address outside `R`. -/
def pointwise : Net (Addr n → B) n where
  loc f R := ∀ x, x ∉ R → ∀ m : B, Commute (f x) m
  mono := fun hRS h x hx m => h x (fun hR => hx (hRS hR)) m
  commute := by
    intro f g R S hf hg disj
    funext x
    change f x * g x = g x * f x
    by_cases hR : x ∈ R
    · exact ((hg x (Set.disjoint_left.mp disj hR)) (f x)).symm.eq
    · exact (hf x hR (g x)).eq

variable {B}

/-- A ring isomorphism sends central elements to central elements. -/
theorem central_map (e : B ≃+* B) {z : B} (hz : ∀ m : B, Commute z m) (m : B) :
    Commute (e z) m := by
  have h : e z * e (e.symm m) = e (e.symm m) * e z := by
    rw [← map_mul, ← map_mul, (hz (e.symm m)).eq]
  rw [RingEquiv.apply_symm_apply] at h
  exact h

/-- The tick that transports values across face `a` and applies the
site-dependent ring automorphism `law x` at each address `x`. -/
def faceTick (a : Fin n) (law : Addr n → B ≃+* B) : Tick σ k (pointwise (n := n) B) where
  map :=
    { toFun := fun f x => law x (f (x - jump σ k a))
      map_one' := by
        funext x
        exact map_one (law x)
      map_mul' := fun f g => by
        funext x
        exact map_mul (law x) (f (x - jump σ k a)) (g (x - jump σ k a))
      map_zero' := by
        funext x
        exact map_zero (law x)
      map_add' := fun f g => by
        funext x
        exact map_add (law x) (f (x - jump σ k a)) (g (x - jump σ k a)) }
  spread := by
    intro f R hf x hx m
    have out : x - jump σ k a ∉ R := fun hR => hx (Or.inr ⟨a, Or.inl hR⟩)
    exact central_map (law x) (hf _ out) m

/-- The observable equal to `m` at the address `x` and to `1` elsewhere. -/
def site (x : Addr n) (m : B) : Addr n → B := fun y => if y = x then m else 1

theorem site_loc (x : Addr n) (m : B) : (pointwise (n := n) B).loc (site x m) {x} := by
  intro y hy c
  have ne : y ≠ x := hy
  change Commute (if y = x then m else 1) c
  rw [if_neg ne]
  exact Commute.one_left c

/-- Separation is not vacuous: at one address, noncommuting values give
noncommuting observables. -/
theorem site_noncommute (x : Addr n) {m m' : B} (h : ¬ Commute m m') :
    ¬ Commute (site x m) (site x m') := by
  intro c
  apply h
  have e := congrFun c x
  change (if x = x then m else 1) * (if x = x then m' else 1) =
    (if x = x then m' else 1) * (if x = x then m else 1) at e
  rw [if_pos rfl, if_pos rfl] at e
  exact e

/-- Spacelike commutation for the pointwise net under any schedule of
face ticks with site-dependent laws. -/
theorem pointwise_spacelike (face : ℕ → Fin n) (laws : ℕ → Addr n → B ≃+* B)
    (x y : Addr n) (m m' : B) (t s : ℕ)
    (sep : Disjoint (grow σ k t {x}) (grow σ k s {y})) :
    Commute (evolve (fun r => faceTick (σ := σ) (k := k) (face r) (laws r)) t (site x m))
      (evolve (fun r => faceTick (σ := σ) (k := k) (face r) (laws r)) s (site y m')) :=
  spacelike_commute _ (site_loc x m) (site_loc y m') t s sep

end Foundations.Substitutions.Evolution.SpacelikeCommutation
