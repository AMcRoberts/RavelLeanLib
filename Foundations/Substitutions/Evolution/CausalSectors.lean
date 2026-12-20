import Foundations.Substitutions.Evolution.DefectCharge

/-! # Locality from shared faces

At a fixed refinement level the allowed forward steps in numerator
coordinates are the columns of the incidence power. The full chart has
no boundary. A finite window can remove paths, so only necessity of
the common-sector test transfers to a restricted window.
-/

namespace Foundations.Substitutions.Evolution.CausalSectors

open PisotSpec PisotSpec.Subst Matrix
variable {n : ℕ} (σ : Subst n) (k : ℕ)
abbrev Addr (n : ℕ) := Fin n → ℤ

def phase (x : Addr n) : Addr n ⧸ supercounts σ k := QuotientAddGroup.mk x

def jump (a : Fin n) : Addr n := (σ.mat ^ k) *ᵥ Pi.single a 1

/-- Count only dependency edges, with no waiting or scheduling. -/
inductive Path (x : Addr n) : ℕ → Addr n → Prop
  | nil : Path x 0 x
  | step {r y} (path : Path x r y) (a : Fin n) : Path x (r+1) (y+jump σ k a)

theorem path_counts {x y : Addr n} {r : ℕ} (p : Path σ k x r y) :
    ∃ v : Addr n, 0 ≤ v ∧ (∑ a, v a) = (r : ℤ) ∧ y = x + (σ.mat ^ k) *ᵥ v := by
  induction p with
  | nil => exact ⟨0,le_rfl,by simp,by simp⟩
  | step _ a ih =>
    obtain ⟨v,hv,hcount,rfl⟩ := ih
    refine ⟨v + Pi.single a 1,add_nonneg hv ?_,?_,?_⟩
    · intro b
      simp [Pi.single_apply]; split <;> simp
    · simp [Pi.single_apply,Finset.sum_add_distrib,hcount]
    · rw [mulVec_add,add_assoc,jump]

theorem realize (x v : Addr n) (hv : 0 ≤ v) :
    ∃ r, Path σ k x r (x + (σ.mat ^ k) *ᵥ v) := by
  suffices h : ∀ r : ℕ, ∀ u : Addr n, 0 ≤ u → (∑ a, u a) = (r : ℤ) →
      Path σ k x r (x + (σ.mat ^ k) *ᵥ u) by
    have nn : 0 ≤ ∑ a, v a := Finset.sum_nonneg (fun a _ => hv a)
    exact ⟨_,h (∑ a, v a).toNat v hv (Int.toNat_of_nonneg nn).symm⟩
  intro r
  induction r with
  | zero =>
    intro u pos eq
    have z : u = 0 := by
      funext a
      exact le_antisymm ((Finset.single_le_sum (f := u) (fun b _ => pos b)
        (Finset.mem_univ a)).trans_eq (by simpa using eq)) (pos a)
    rw [z,mulVec_zero,add_zero]
    exact .nil
  | succ r ih =>
    intro u pos eq
    obtain ⟨a,ha⟩ : ∃ a, 0 < u a := by
      by_contra! h
      have le := Finset.sum_nonpos (s := Finset.univ) (fun b _ => h b)
      omega
    let w : Addr n := u - Pi.single a 1
    have nn : 0 ≤ w := by
      intro b
      have hb : 0 ≤ u b := pos b
      by_cases e : b = a
      · subst b; simp [w]; omega
      · simpa [w,Pi.single_apply,e,Ne.symm e] using hb
    have size : (∑ b, w b) = (r : ℤ) := by
      simp [w,Pi.single_apply,Finset.sum_sub_distrib,eq]
    have p := (ih w nn size).step a
    rw [jump,add_assoc,← mulVec_add,show w + Pi.single a 1 = u from sub_add_cancel _ _] at p
    exact p

theorem duration_unique (det : σ.mat.det ≠ 0) {x y : Addr n} {r s : ℕ}
    (p : Path σ k x r y) (q : Path σ k x s y) : r = s := by
  obtain ⟨v,_,e,h⟩ := path_counts σ k p
  obtain ⟨w,_,f,g⟩ := path_counts σ k q
  have nz : (σ.mat ^ k).det ≠ 0 := by rw [Matrix.det_pow]; exact pow_ne_zero _ det
  have same : v = w := Matrix.mulVec_injective_of_det_ne_zero nz (add_left_cancel (h.symm.trans g))
  rw [same,f] at e
  omega

theorem phase_shift (x v : Addr n) :
    phase σ k (x + (σ.mat ^ k) *ᵥ v) = phase σ k x := by
  rw [phase,phase,QuotientAddGroup.eq_iff_sub_mem,add_sub_cancel_left]
  exact ⟨v,rfl⟩

theorem path_phase {x y : Addr n} {r : ℕ} (p : Path σ k x r y) :
    phase σ k y = phase σ k x := by
  obtain ⟨v,_,_,rfl⟩ := path_counts σ k p
  exact phase_shift σ k x v

/-- In the full chart equal charges are necessary and sufficient for
a common future, allowing different travel times. -/
theorem common_future (x y : Addr n) :
    (∃ z r s, Path σ k x r z ∧ Path σ k y s z) ↔ phase σ k x = phase σ k y := by
  constructor
  · rintro ⟨z,r,s,p,q⟩
    exact (path_phase σ k p).symm.trans (path_phase σ k q)
  intro e
  rw [phase,phase,QuotientAddGroup.eq_iff_sub_mem] at e
  obtain ⟨v,hv⟩ := e
  change (σ.mat ^ k) *ᵥ v = x-y at hv
  let u : Addr n := fun a => max 0 (-v a)
  have pu : 0 ≤ u := fun a => le_max_left _ _
  have pv : 0 ≤ u + v := by
    intro a
    change 0 ≤ max 0 (-v a) + v a
    omega
  obtain ⟨r,p⟩ := realize σ k x u pu
  obtain ⟨s,q⟩ := realize σ k y (u+v) pv
  rw [mulVec_add,hv,show y + ((σ.mat ^ k) *ᵥ u + (x-y)) = x + (σ.mat ^ k) *ᵥ u by abel] at q
  exact ⟨_,r,s,p,q⟩

theorem separated_nonunit (nonunit : ¬ IsUnit σ.mat.det) :
    ∃ x : Addr n, ∀ k ≥ 1, ¬ ∃ z r s, Path σ k x r z ∧ Path σ k 0 s z := by
  obtain ⟨x,hx⟩ := charge_exists σ nonunit
  refine ⟨x,fun k hk meet => hx ?_⟩
  have e := (common_future σ k x 0).mp meet
  rw [phase,phase,QuotientAddGroup.eq_iff_sub_mem,sub_zero] at e
  obtain ⟨v,hv⟩ := e
  change (σ.mat ^ k) *ᵥ v = x at hv
  refine ⟨(σ.mat ^ (k-1)) *ᵥ v,?_⟩
  change (σ.mat ^ 1) *ᵥ _ = x
  rw [mulVec_mulVec,← pow_add,Nat.add_sub_of_le hk]
  exact hv

variable {State : Type*}

/-- Every tick can have a different local law and depend on position.
The central cell may retain its state. Both face directions are visible. -/
def update (law : Addr n → State → (Fin n → State) → (Fin n → State) → State)
    (field : Addr n → State) (x : Addr n) :=
  law x (field x) (fun a => field (x - jump σ k a)) (fun a => field (x + jump σ k a))

theorem local_history
    (laws : ℕ → Addr n → State → (Fin n → State) → (Fin n → State) → State)
    (f g : ℕ → Addr n → State)
    (hf : ∀ t, f (t+1) = update σ k (laws t) (f t))
    (hg : ∀ t, g (t+1) = update σ k (laws t) (g t))
    (x : Addr n) (init : ∀ y, phase σ k y = phase σ k x → f 0 y = g 0 y)
    (t : ℕ) : f t x = g t x := by
  induction t generalizing x with
  | zero => exact init x rfl
  | succ t ih =>
    rw [hf,hg]
    unfold update
    rw [ih x init]
    apply congrArg₂ (laws t x (g t x))
    · funext a
      apply ih
      intro y e
      apply init
      have neg := phase_shift σ k x (-Pi.single a 1)
      rw [mulVec_neg,← sub_eq_add_neg] at neg
      exact e.trans neg
    · funext a
      exact ih _ fun y e => init y (e.trans (phase_shift σ k x (Pi.single a 1)))

/-- The chart of one charge class in lattice coordinates. -/
def chart (x v : Addr n) := x + (σ.mat ^ k) *ᵥ v

theorem chart_range (x : Addr n) :
    Set.range (chart σ k x) = {y | phase σ k y = phase σ k x} := by
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    exact phase_shift σ k x v
  intro h
  change phase σ k y = phase σ k x at h
  rw [phase,phase,QuotientAddGroup.eq_iff_sub_mem] at h
  obtain ⟨v,hv⟩ := h
  change (σ.mat ^ k) *ᵥ v = y-x at hv
  exact ⟨v,by rw [chart,hv,add_sub_cancel]⟩

theorem chart_injective (det : σ.mat.det ≠ 0) (x : Addr n) :
    Function.Injective (chart σ k x) := by
  have nz : (σ.mat ^ k).det ≠ 0 := by rw [Matrix.det_pow]; exact pow_ne_zero _ det
  exact fun _ _ h => Matrix.mulVec_injective_of_det_ne_zero nz (add_left_cancel h)

/-- Within one sector the full directed causal order is the product order. -/
theorem chart_order (det : σ.mat.det ≠ 0) (x v w : Addr n) :
    (∃ r, Path σ k (chart σ k x v) r (chart σ k x w)) ↔ v ≤ w := by
  have add (u : Addr n) :
      chart σ k x v + (σ.mat ^ k) *ᵥ u = chart σ k x (v+u) := by
    rw [chart,chart,mulVec_add,add_assoc]
  constructor
  · rintro ⟨r,p⟩
    obtain ⟨u,hu,_,e⟩ := path_counts σ k p
    rw [add] at e
    rw [chart_injective σ k det x e]
    exact le_add_of_nonneg_right hu
  intro le
  obtain ⟨r,p⟩ := realize σ k (chart σ k x v) (w-v) (sub_nonneg.mpr le)
  rw [add,add_sub_cancel] at p
  exact ⟨r,p⟩

/-- The least joint future is the coordinatewise maximum. Every other
joint receiver descends from it, even when the two path lengths differ. -/
theorem first_meeting (det : σ.mat.det ≠ 0) (x v w : Addr n) :
    let atV := chart σ k x v
    let atW := chart σ k x w
    let joinSite := chart σ k x (v ⊔ w)
    (∃ r, Path σ k atV r joinSite) ∧ (∃ s, Path σ k atW s joinSite) ∧
    ∀ y r s, Path σ k atV r y → Path σ k atW s y → ∃ t, Path σ k joinSite t y := by
  dsimp only
  refine ⟨(chart_order σ k det x _ _).mpr le_sup_left,
    (chart_order σ k det x _ _).mpr le_sup_right,?_⟩
  intro y r s p q
  have mem : y ∈ Set.range (chart σ k x) := by
    rw [chart_range]
    exact (path_phase σ k p).trans (phase_shift σ k x v)
  obtain ⟨u,rfl⟩ := mem
  exact (chart_order σ k det x _ _).mpr (sup_le
    ((chart_order σ k det x _ _).mp ⟨r,p⟩)
    ((chart_order σ k det x _ _).mp ⟨s,q⟩))

/-- Exact intertwining for any common local rule, with no linearity
assumption. At level zero the steps are the ordinary coordinate vectors. -/
theorem chart_update
    (rule : State → (Fin n → State) → (Fin n → State) → State)
    (field : Addr n → State) (x : Addr n) :
    update σ k (fun _ => rule) field ∘ chart σ k x =
      update σ 0 (fun _ => rule) (field ∘ chart σ k x) := by
  funext v
  have fwd (a) : chart σ k x (v + jump σ 0 a) = chart σ k x v + jump σ k a := by
    simp only [chart,jump,pow_zero,Matrix.one_mulVec,mulVec_add,add_assoc]
  have back (a) : chart σ k x (v - jump σ 0 a) = chart σ k x v - jump σ k a := by
    simp only [chart,jump,pow_zero,Matrix.one_mulVec,mulVec_sub,add_sub_assoc]
  simp only [Function.comp_apply,update,fwd,back]

theorem chart_history
    (rule : State → (Fin n → State) → (Fin n → State) → State)
    (field : Addr n → State) (x : Addr n) (t : ℕ) :
    (update σ k (fun _ => rule))^[t] field ∘ chart σ k x =
      (update σ 0 (fun _ => rule))^[t] (field ∘ chart σ k x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',chart_update,ih]


def grade (v : Addr n) : ℤ := ∑ a, v a

theorem path_time (det : σ.mat.det ≠ 0) {x v w : Addr n} {t : ℕ}
    (p : Path σ k (chart σ k x v) t (chart σ k x w)) :
    grade w - grade v = (t : ℤ) := by
  obtain ⟨u,_,ht,e⟩ := path_counts σ k p
  have eq : w = v + u := chart_injective σ k det x (e.trans (by
    simp only [chart,mulVec_add,add_assoc]))
  simp only [eq,grade,Pi.add_apply,Finset.sum_add_distrib,ht]
  ring

/-- At the minimal parallel schedule, a root on a longest path has
the least grade of any root reaching the receiver. -/
def critical (roots : Set (Addr n)) (v : Addr n) : Set (Addr n) :=
  {a | a ∈ roots ∧ a ≤ v ∧ ∀ b ∈ roots, b ≤ v → grade a ≤ grade b}

theorem longest_iff (det : σ.mat.det ≠ 0) (x : Addr n) {u v : Addr n}
    {t : ℕ} (roots : Set (Addr n)) (hu : u ∈ roots)
    (p : Path σ k (chart σ k x u) t (chart σ k x v)) :
    u ∈ critical roots v ↔ ∀ a ∈ roots, ∀ s,
      Path σ k (chart σ k x a) s (chart σ k x v) → s ≤ t := by
  have time := path_time σ k det p
  constructor
  · intro h a ha s q
    have bound := h.2.2 a ha ((chart_order σ k det x a v).mp ⟨s,q⟩)
    have := path_time σ k det q
    omega
  · intro h
    refine ⟨hu,(chart_order σ k det x u v).mp ⟨t,p⟩,?_⟩
    intro a ha le
    obtain ⟨s,q⟩ := (chart_order σ k det x a v).mpr le
    have len := h a ha s q
    have := path_time σ k det q
    omega

/-- Moving a receiver back toward its critical sources preserves their
exact support until the first one leaves its causal past. -/
theorem critical_retract {roots : Set (Addr n)} {u v : Addr n} (uv : u ≤ v)
    (present : ∀ a ∈ critical roots v, a ≤ u)
    (active : (critical roots v).Nonempty) : critical roots u = critical roots v := by
  obtain ⟨a,ha⟩ := active
  ext b
  constructor
  · intro h
    exact ⟨h.1,h.2.1.trans uv,fun c hc cv =>
      (h.2.2 a ha.1 (present a ha)).trans (ha.2.2 c hc cv)⟩
  · intro h
    exact ⟨h.1,present b h,fun c hc cu => h.2.2 c hc (cu.trans uv)⟩

/-- The earliest joint receiver of a finite nonempty critical set
already has precisely that set, even in the presence of other roots. -/
theorem critical_join {roots : Set (Addr n)} {v : Addr n}
    (S : Finset (Addr n)) (ne : S.Nonempty)
    (h : (S : Set (Addr n)) = critical roots v) :
    critical roots (S.sup' ne id) = (S : Set (Addr n)) := by
  rw [h]
  apply critical_retract
  · exact Finset.sup'_le ne id (fun a ha =>
      (show a ∈ critical roots v by rw [← h]; exact ha).2.1)
  · intro a ha
    rw [← h] at ha
    exact Finset.le_sup' id ha
  · rw [← h]; exact ne

/-- Feasibility at a deadline when chosen roots start at zero and the
others start at one. Every dependency consumes one clock step. -/
def byTime (roots advanced : Set (Addr n)) (v : Addr n) (T : ℤ) : Prop :=
  ∀ b ∈ roots, b ≤ v →
    (b ∈ advanced ∧ grade v - grade b ≤ T) ∨ grade v - grade b + 1 ≤ T

/-- At one tick before normal completion the response is exactly the
conjunction of the critical source bits. -/
theorem early_iff {roots advanced : Set (Addr n)} {v a : Addr n}
    (ha : a ∈ critical roots v) :
    byTime roots advanced v (grade v - grade a) ↔ critical roots v ⊆ advanced := by
  constructor
  · intro early b hb
    have ub := hb.2.2 a ha.1 ha.2.1
    rcases early b hb.1 hb.2.1 with h|h
    · exact h.1
    omega
  · intro all b hb bv
    have le := ha.2.2 b hb bv
    rcases le.eq_or_lt with eq|lt
    · exact Or.inl ⟨all ⟨hb,bv,fun c hc cv => eq ▸ ha.2.2 c hc cv⟩,by omega⟩
    · exact Or.inr (by omega)


/-- At fixed numerator addresses refinement can split but cannot
merge charge classes. -/
theorem phase_nested {x y : Addr n} (same : phase σ (k+1) x = phase σ (k+1) y) :
    phase σ k x = phase σ k y := by
  rw [phase,phase,QuotientAddGroup.eq_iff_sub_mem] at same ⊢
  obtain ⟨v,hv⟩ := same
  refine ⟨σ.mat *ᵥ v,?_⟩
  change (σ.mat ^ k) *ᵥ (σ.mat *ᵥ v) = x-y
  rw [mulVec_mulVec,← pow_succ]
  exact hv

/-- Refining the coordinates together with the represented points
preserves the test exactly. -/
theorem phase_rescale (det : σ.mat.det ≠ 0) (x y : Addr n) :
    phase σ (k+1) (σ.mat *ᵥ x) = phase σ (k+1) (σ.mat *ᵥ y) ↔
      phase σ k x = phase σ k y := by
  simp only [phase,QuotientAddGroup.eq_iff_sub_mem,← mulVec_sub]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v,Matrix.mulVec_injective_of_det_ne_zero det ?_⟩
    change σ.mat *ᵥ ((σ.mat ^ k) *ᵥ v) = _
    rw [mulVec_mulVec,← pow_succ']
    exact hv
  · rintro ⟨v,hv⟩
    refine ⟨v,?_⟩
    change (σ.mat ^ (k+1)) *ᵥ v = _
    rw [pow_succ',← mulVec_mulVec]
    exact congrArg (σ.mat.mulVec) hv

/-- Every nonunit nonsingular level splits a previously connected
pair in the full numerator chart. -/
theorem strict_split (det : σ.mat.det ≠ 0) (nonunit : ¬ IsUnit σ.mat.det) :
    ∃ x : Addr n, (∃ z r s, Path σ k x r z ∧ Path σ k 0 s z) ∧
      ¬ ∃ z r s, Path σ (k+1) x r z ∧ Path σ (k+1) 0 s z := by
  obtain ⟨v,hv⟩ := charge_exists σ nonunit
  refine ⟨(σ.mat ^ k) *ᵥ v,?_,?_⟩
  · rw [common_future,phase,phase,QuotientAddGroup.eq_iff_sub_mem,sub_zero]
    exact ⟨v,rfl⟩
  rw [common_future,phase,phase,QuotientAddGroup.eq_iff_sub_mem,sub_zero]
  rintro ⟨u,hu⟩
  change (σ.mat ^ (k+1)) *ᵥ u = (σ.mat ^ k) *ᵥ v at hu
  rw [pow_succ,← mulVec_mulVec] at hu
  have nz : (σ.mat ^ k).det ≠ 0 := by rw [Matrix.det_pow]; exact pow_ne_zero _ det
  apply hv
  refine ⟨u,?_⟩
  change (σ.mat ^ 1) *ᵥ u = v
  rw [pow_one]
  exact Matrix.mulVec_injective_of_det_ne_zero nz hu

end Foundations.Substitutions.Evolution.CausalSectors
