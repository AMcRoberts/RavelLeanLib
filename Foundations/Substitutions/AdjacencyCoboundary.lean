import Mathlib
import Foundations.WordSubstitution

/-!
# Adjacency coboundaries

Path sums and factor-action criteria for coboundaries on the adjacency graph.
-/

namespace Foundations.Substitutions.AdjacencyCoboundary

variable {A : Type*}

/-- A path records the letter at each departed vertex, including repetitions. -/
inductive WordPath (E : A → A → Prop) : A → List A → A → Prop
  | nil (a : A) : WordPath E a [] a
  | cons {a b c : A} {w : List A} :
      E a b → WordPath E b w c → WordPath E a (a :: w) c

theorem WordPath.append {E : A → A → Prop} {a b c : A} {u v : List A}
    (hu : WordPath E a u b) (hv : WordPath E b v c) :
    WordPath E a (u ++ v) c := by
  induction hu with
  | nil a => simpa using hv
  | cons hab _ ih => exact WordPath.cons hab (ih hv)

/-- Truncate an ACTUAL word path at a specified literal occurrence. -/
theorem WordPath.cutPrefix {E : A → A → Prop} {start finish label : A}
    (pre suf : List A) (path : WordPath E start (pre++[label]++suf) finish) :
    WordPath E start pre label := by
  induction pre generalizing start with
  | nil =>
    simp only [List.nil_append,List.singleton_append] at path
    cases path with
    | cons _ _ => exact WordPath.nil label
  | cons a pre ih =>
    simp only [List.cons_append] at path
    cases path with
    | cons edge tail => exact WordPath.cons edge (ih tail)

/-- Substitute the whole path, retaining the actual image word on each
departed vertex. This does not assert that arbitrary adjacency walks occur
as source words; it is used below on already supplied source paths. -/
theorem WordPath.substitute {E : A → A → Prop} (sigma : A → List A) (first : A → A)
    (images : ∀ a b, E a b → WordPath E (first a) (sigma a) (first b))
    {a b : A} {w : List A} (path : WordPath E a w b) :
    WordPath E (first a) (Foundations.WordSubstitution.substituteWord sigma w) (first b) := by
  induction path with
  | nil a => exact WordPath.nil (first a)
  | cons edge _ ih =>
    exact (images _ _ edge).append ih

def ReturnBlind (E : A → A → Prop) (f : A → ℚ) : Prop :=
  ∀ a w, WordPath E a w a → (w.map f).sum = 0

/-- Values in any abelian group: rational observables, and also classes modulo a lattice. -/
def Coboundary {G : Type*} [AddCommGroup G] (E : A → A → Prop) (f h : A → G) : Prop :=
  ∀ a b, E a b → f a = h b - h a

/-- Closed-path invisibility PRODUCES the potential; it is not an assumed
spectral or coincidence premise. All paths and all letters are quantified. -/
theorem returnBlind_is_coboundary {E : A → A → Prop} (root : A)
    (hconn : ∀ a b, ∃ w, WordPath E a w b)
    {f : A → ℚ} (hf : ReturnBlind E f) :
    ∃ h : A → ℚ, Coboundary E f h := by
  classical
  choose go hgo using fun a => hconn root a
  choose back hback using fun a => hconn a root
  refine ⟨fun a => ((go a).map f).sum, ?_⟩
  intro a b hab
  have h1 := hf root (go a ++ a :: back b)
    ((hgo a).append (WordPath.cons hab (hback b)))
  have h2 := hf root (go b ++ back b) ((hgo b).append (hback b))
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at h1 h2
  linarith

theorem telescope {G : Type*} [AddCommGroup G] {E : A → A → Prop} {f h : A → G}
    (hf : Coboundary E f h) {a b : A} {w : List A}
    (hw : WordPath E a w b) : (w.map f).sum = h b - h a := by
  induction hw with
  | nil a => simp
  | cons hab _ ih =>
      simp only [List.map_cons, List.sum_cons, ih, hf _ _ hab]
      abel

/-- The transpose incidence action on letter observables, directly from words. -/
def action {G : Type*} [AddCommGroup G] (σ : A → List A) (f : A → G) : A → G :=
  fun a => ((σ a).map f).sum

/-- The inflation action is natural in the value group. -/
theorem action_comp_hom {G H : Type*} [AddCommGroup G] [AddCommGroup H] (σ : A → List A)
    (φ : G →+ H) (f : A → G) : action σ (φ ∘ f) = φ ∘ action σ f := by
  funext a
  simp [action, map_list_sum, List.map_map]

theorem action_iterate_comp_hom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (σ : A → List A) (φ : G →+ H) (f : A → G) (k : ℕ) :
    (action σ)^[k] (φ ∘ f) = φ ∘ (action σ)^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, action_comp_hom]

theorem inflate_coboundary {G : Type*} [AddCommGroup G] {E : A → A → Prop} (σ : A → List A)
    (first : A → A)
    (hpath : ∀ a b, E a b → WordPath E (first a) (σ a) (first b))
    {f h : A → G} (hf : Coboundary E f h) :
    Coboundary E (action σ f) (h ∘ first) := by
  intro a b hab
  exact telescope hf (hpath a b hab)

theorem inflate_iterate {G : Type*} [AddCommGroup G] {E : A → A → Prop} (σ : A → List A)
    (first : A → A)
    (hpath : ∀ a b, E a b → WordPath E (first a) (σ a) (first b))
    {f h : A → G} (hf : Coboundary E f h) (n : ℕ) :
    Coboundary E ((action σ)^[n] f) (h ∘ first^[n]) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
      have hi := inflate_coboundary σ first hpath ih
      simpa only [Function.iterate_succ_apply', Function.iterate_succ,
        Function.comp_assoc] using hi

theorem finite_map_repeats [Finite A] (first : A → A) :
    ∃ r s : ℕ, r < s ∧ first^[r] = first^[s] := by
  obtain ⟨r, s, hrs, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => first^[n])
  rcases lt_or_gt_of_ne hrs with hlt | hlt
  · exact ⟨r, s, hlt, heq⟩
  · exact ⟨s, r, hlt, heq.symm⟩

/-- A period of the first-letter map is a period of EVERY coboundary, with values in any
abelian group. -/
theorem coboundary_periodic_of_first {G : Type*} [AddCommGroup G]
    {E : A → A → Prop} (σ : A → List A) (first : A → A)
    (hpath : ∀ a b, E a b → WordPath E (first a) (σ a) (first b))
    (hsucc : ∀ a, ∃ b, E a b) {r s : ℕ} (heq : first^[r] = first^[s])
    {f h : A → G} (hf : Coboundary E f h) : (action σ)^[r] f = (action σ)^[s] f := by
  funext a
  obtain ⟨b, hab⟩ := hsucc a
  have hr := inflate_iterate σ first hpath hf r a b hab
  have hs := inflate_iterate σ first hpath hf s a b hab
  rw [hr, hs, heq]

/-- The SAME pair of exponents works for every adjacency coboundary.
Consequently the whole coboundary space is killed by X^s - X^r, whose
only roots are zero and roots of unity. No individual-orbit cap is used. -/
theorem coboundaries_eventually_periodic [Finite A]
    {E : A → A → Prop} (σ : A → List A) (first : A → A)
    (hpath : ∀ a b, E a b → WordPath E (first a) (σ a) (first b))
    (hsucc : ∀ a, ∃ b, E a b) :
    ∃ r s : ℕ, r < s ∧ ∀ f h : A → ℚ, Coboundary E f h →
      (action σ)^[r] f = (action σ)^[s] f := by
  obtain ⟨r, s, hrs, heq⟩ := finite_map_repeats first
  exact ⟨r, s, hrs, fun f h hf => coboundary_periodic_of_first σ first hpath hsucc heq hf⟩

/-- Word-sum action as a rational endomorphism. -/
def actionLin (σ : A → List A) : Module.End ℚ (A → ℚ) where
  toFun := action σ
  map_add' f g := by
    funext a
    change ((σ a).map (fun x => f x + g x)).sum = _
    exact List.sum_map_add
  map_smul' c f := by
    funext a
    change ((σ a).map (fun x => c * f x)).sum = c * ((σ a).map f).sum
    induction σ a with
    | nil => simp
    | cons a w ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

theorem irreducible_expanding_no_periodic_vector
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (T : Module.End ℚ V) (hirr : Irreducible T.charpoly)
    (β : ℝ) (hβ : 1 < β) (hroot : Polynomial.aeval β T.charpoly = 0)
    {v : V} {r s : ℕ} (hrs : r < s)
    (hv : (T ^ r) v = (T ^ s) v) : v = 0 := by
  let q : Polynomial ℚ := Polynomial.X ^ s - Polynomial.X ^ r
  have hq : Polynomial.aeval T q v = 0 := by
    simpa [q, map_sub, map_pow, LinearMap.sub_apply,
      Polynomial.aeval_X] using sub_eq_zero.mpr hv.symm
  have hcop : IsCoprime T.charpoly q := by
    apply hirr.coprime_iff_not_dvd.mpr
    rintro ⟨p, hp⟩
    have heval : Polynomial.aeval β q = 0 := by
      rw [hp, map_mul, hroot, zero_mul]
    have hlt : β ^ r < β ^ s := pow_lt_pow_right₀ hβ hrs
    have hne : β ^ s - β ^ r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    exact hne (by simpa [q] using heval)
  obtain ⟨a, b, hab⟩ := hcop
  have heq := congrArg (fun p : Polynomial ℚ => Polynomial.aeval T p v) hab
  simpa [map_add, map_mul, Module.End.mul_apply, LinearMap.add_apply,
    T.aeval_self_charpoly, hq] using heq.symm

/-- No nonzero vector is eventually periodic under `T`: `Tʳ v = Tˢ v` with `r < s` forces
`v = 0`. Equivalently `T` has no eigenvalue `0` and no root-of-unity eigenvalue. -/
def NoPeriodicVector {V : Type*} [AddCommGroup V] [Module ℚ V] (T : Module.End ℚ V) : Prop :=
  ∀ (v : V) (r s : ℕ), r < s → (T ^ r) v = (T ^ s) v → v = 0

/-- The characteristic-polynomial test: coprime to every `Xˢ - Xʳ`. -/
theorem noPeriodicVector_of_coprime
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (T : Module.End ℚ V)
    (hcop : ∀ r s : ℕ, r < s → IsCoprime T.charpoly (Polynomial.X ^ s - Polynomial.X ^ r)) :
    NoPeriodicVector T := by
  intro v r s hrs hv
  let q : Polynomial ℚ := Polynomial.X ^ s - Polynomial.X ^ r
  have hq : Polynomial.aeval T q v = 0 := by
    simpa [q, map_sub, map_pow, LinearMap.sub_apply,
      Polynomial.aeval_X] using sub_eq_zero.mpr hv.symm
  obtain ⟨a, b, hab⟩ : IsCoprime T.charpoly q := hcop r s hrs
  have heq := congrArg (fun p : Polynomial ℚ => Polynomial.aeval T p v) hab
  simpa [map_add, map_mul, Module.End.mul_apply, LinearMap.add_apply,
    T.aeval_self_charpoly, hq] using heq.symm

/-- An irreducible polynomial with a real root `> 1` is coprime to every `Xˢ - Xʳ`. -/
theorem coprime_of_irreducible_expanding (p : Polynomial ℚ) (hirr : Irreducible p)
    (β : ℝ) (hβ : 1 < β) (hroot : Polynomial.aeval β p = 0) (r s : ℕ) (hrs : r < s) :
    IsCoprime p (Polynomial.X ^ s - Polynomial.X ^ r) := by
  let q : Polynomial ℚ := Polynomial.X ^ s - Polynomial.X ^ r
  change IsCoprime p q
  apply hirr.coprime_iff_not_dvd.mpr
  rintro ⟨c, hc⟩
  have heval : Polynomial.aeval β q = 0 := by
    rw [hc, map_mul, hroot, zero_mul]
  have hlt : β ^ r < β ^ s := pow_lt_pow_right₀ hβ hrs
  have hne : β ^ s - β ^ r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
  exact hne (by simpa [q] using heval)

theorem noPeriodicVector_of_irreducible
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (T : Module.End ℚ V) (hirr : Irreducible T.charpoly)
    (β : ℝ) (hβ : 1 < β) (hroot : Polynomial.aeval β T.charpoly = 0) :
    NoPeriodicVector T :=
  noPeriodicVector_of_coprime T (coprime_of_irreducible_expanding _ hirr β hβ hroot)

/-- With no eventually periodic vector (no eigenvalue `0` or root of unity),
there is NO nonzero rational adjacency coboundary. Irreducibility is not needed:
`noPeriodicVector_of_irreducible` supplies the hypothesis in that case. -/
theorem no_coboundary_of_irreducible [Fintype A]
    {E : A → A → Prop} (σ : A → List A) (first : A → A)
    (hpath : ∀ a b, E a b → WordPath E (first a) (σ a) (first b))
    (hsucc : ∀ a, ∃ b, E a b)
    (aper : NoPeriodicVector (actionLin σ))
    {f h : A → ℚ} (hf : Coboundary E f h) : f = 0 := by
  obtain ⟨r, s, hrs, hper⟩ := coboundaries_eventually_periodic σ first hpath hsucc
  apply aper f r s hrs
  simp only [Module.End.pow_apply]
  change (action σ)^[r] f = (action σ)^[s] f
  exact hper f h hf

theorem returnBlind_eq_zero_of_irreducible [Fintype A]
    {E : A → A → Prop} (root : A)
    (hconn : ∀ a b, ∃ w, WordPath E a w b)
    (σ : A → List A) (first : A → A)
    (hpath : ∀ a b, E a b → WordPath E (first a) (σ a) (first b))
    (hsucc : ∀ a, ∃ b, E a b)
    (aper : NoPeriodicVector (actionLin σ))
    {f : A → ℚ} (hf : ReturnBlind E f) : f = 0 := by
  obtain ⟨h, hfh⟩ := returnBlind_is_coboundary root hconn hf
  exact no_coboundary_of_irreducible σ first hpath hsucc aper hfh

#print axioms no_coboundary_of_irreducible
#print axioms returnBlind_eq_zero_of_irreducible

end Foundations.Substitutions.AdjacencyCoboundary
