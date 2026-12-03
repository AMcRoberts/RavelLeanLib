import Foundations.Substitutions.ReturnLatticeCoboundary

/-! Generic finite-language, return-separation and nonsingular block arguments.
These statements quantify over an arbitrary finite-alphabet substitution. -/
namespace Foundations.Substitutions.ReturnLatticeLanguage
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.SubstitutionRecurrence
open Foundations.Substitutions.Dynamics.CoincidenceWitness
variable {A : Type*} [Fintype A] [DecidableEq A]

private instance adjacentDecidable (w : List A) (a b : A) : Decidable (Adjacent w a b) :=
  decidable_of_iff
    (∃ i j : Fin w.length, j.val = i.val + 1 ∧ w[i.val] = a ∧ w[j.val] = b) (by
      constructor
      · rintro ⟨i,j,he,ha,hb⟩
        have hj : i.val+1 < w.length := by rw [← he]; exact j.isLt
        exact ⟨i.val,hj,ha,by simpa [he] using hb⟩
      · rintro ⟨i,hi,ha,hb⟩
        exact ⟨⟨i,by omega⟩,⟨i+1,hi⟩,rfl,ha,hb⟩)

private instance sharedDecidable (w : List A) (a b : A) :
    Decidable (SharedLeftNeighbour w a b) :=
  inferInstanceAs (Decidable (∃ c, Adjacent w c a ∧ Adjacent w c b))

private def neighbourGraph (w : List A) : SimpleGraph A where
  Adj a b := SharedLeftNeighbour w a b ∧ a ≠ b
  symm := ⟨by intro a b h; obtain ⟨c,ha,hb⟩ := h.1; exact ⟨⟨c,hb,ha⟩,h.2.symm⟩⟩
  loopless := ⟨by intro a h; exact h.2 rfl⟩

private instance graphAdjDecidable (w : List A) : DecidableRel (neighbourGraph w).Adj :=
  fun a b => inferInstanceAs (Decidable (SharedLeftNeighbour w a b ∧ a ≠ b))

private theorem eqv_iff_reachable (w : List A) (a b : A) :
    Relation.EqvGen (SharedLeftNeighbour w) a b ↔ (neighbourGraph w).Reachable a b := by
  constructor
  · intro h
    induction h with
    | rel u v huv =>
        by_cases he : u = v
        · subst v; exact SimpleGraph.Reachable.refl _
        · exact ⟨SimpleGraph.Walk.cons ⟨huv,he⟩ SimpleGraph.Walk.nil⟩
    | refl u => exact SimpleGraph.Reachable.refl _
    | symm u v h ih => exact ih.symm
    | trans u v z h h' ih ih' => exact ih.trans ih'
  · intro h
    have ht := (SimpleGraph.reachable_iff_reflTransGen (G := neighbourGraph w) a b).mp h
    clear h
    induction ht with
    | refl => exact Relation.EqvGen.refl _
    | tail h edge ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ edge.1)

private instance eqvDecidable (w : List A) (a b : A) :
    Decidable (Relation.EqvGen (SharedLeftNeighbour w) a b) :=
  decidable_of_iff ((neighbourGraph w).Reachable a b) (eqv_iff_reachable w a b).symm

def letterSum (f : A → ℤ) (w : List A) : ℤ := (w.map f).sum

@[simp] theorem letterSum_nil (f : A → ℤ) : letterSum f [] = 0 := rfl
@[simp] theorem letterSum_cons (f : A → ℤ) (a : A) (w : List A) :
    letterSum f (a :: w) = f a + letterSum f w := rfl
@[simp] theorem letterSum_append (f : A → ℤ) (u v : List A) :
    letterSum f (u ++ v) = letterSum f u + letterSum f v := by
  simp [letterSum]

theorem letterSum_substitute (f : A → ℤ) (σ : Substitution A) (w : List A) :
    letterSum f (substituteWord σ w) = letterSum (fun a => letterSum f (σ a)) w := by
  induction w with
  | nil => simp
  | cons a w ih =>
      change letterSum f (σ a ++ substituteWord σ w) = _
      rw [letterSum_append, letterSum_cons, ih]

/-- Nonsingularity expressed without a determinant convention. -/
def LeftNonsingular (σ : Substitution A) : Prop :=
  ∀ f : A → ℤ, (∀ a, letterSum f (σ a) = 0) → ∀ a, f a = 0

theorem leftNonsingular_iterate (σ : Substitution A) (hσ : LeftNonsingular σ)
    (n : ℕ) : LeftNonsingular (substituteIterate σ n) := by
  induction n with
  | zero => intro f hf a; simpa [letterSum] using hf a
  | succ n ih =>
      intro f hf
      apply hσ f
      apply ih (fun a => letterSum f (σ a))
      intro a
      simpa [substituteIterate_succ, letterSum_substitute] using hf a

private theorem idxOf_le_position (w : List A) (a : A) (i : ℕ)
    (hi : i < w.length) (ha : w[i] = a) : w.idxOf a ≤ i := by
  have hm : a ∈ w.take (i + 1) := by
    rw [← ha]
    have hit : i < (w.take (i + 1)).length := by simp; omega
    have he : (w.take (i + 1))[i] = w[i] := by simp
    rw [← he]
    exact List.getElem_mem hit
  have hm' : a ∈ w := List.mem_of_mem_take hm
  have hlt := (List.mem_take_iff_idxOf_lt hm').mp hm
  omega

/-- A finite-word rank certificate forces connectivity of its right-neighbour
hypergraph. The certificate concerns returns in this very word. -/
theorem connected_of_return_separation (w : List A) (root : A)
    (hright : ∀ a, ∃ b, Adjacent w a b)
    (hsep : ∀ f : A → ℤ,
      (∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
        w[i] = w[j] → letterSum f (w.take i) = letterSum f (w.take j)) →
      ∀ a, f a = 0) :
    ∀ a b, Relation.EqvGen (SharedLeftNeighbour w) a b := by
  intro a b
  by_contra hab
  let q : A → ℤ := fun c => if Relation.EqvGen (SharedLeftNeighbour w) a c then 1 else 0
  have hq : ∀ u v, SharedLeftNeighbour w u v → q u = q v := by
    intro u v huv
    have he := Relation.EqvGen.rel u v huv
    have iff : Relation.EqvGen (SharedLeftNeighbour w) a u ↔
        Relation.EqvGen (SharedLeftNeighbour w) a v :=
      ⟨fun h => Relation.EqvGen.trans _ _ _ h he,
       fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ he)⟩
    simp only [q, iff]
  have hidx : ∀ c, w.idxOf c + 1 < w.length := by
    intro c
    obtain ⟨v, i, hi, hc, hv⟩ := hright c
    have := idxOf_le_position w c i (by omega) hc
    omega
  let next : A → A := fun c => w[w.idxOf c + 1]'(hidx c)
  have hnext : ∀ c, Adjacent w c (next c) := by
    intro c
    exact ⟨w.idxOf c, hidx c, List.getElem_idxOf (by have := hidx c; omega), rfl⟩
  let f : A → ℤ := fun c => q (next c) - q c
  have hstep : ∀ c v, Adjacent w c v → f c = q v - q c := by
    intro c v hcv
    have he := hq (next c) v ⟨c, hnext c, hcv⟩
    simp only [f, he]
  have hlen : 0 < w.length := by obtain ⟨v, i, hi, _, _⟩ := hright root; omega
  have hprefix : ∀ (i : ℕ) (hi : i < w.length),
      letterSum f (w.take i) = q w[i] - q w[0] := by
    intro i
    induction i with
    | zero => intro hi; simp
    | succ i ih =>
        intro hi
        have hip : i < w.length := by omega
        rw [List.take_succ_eq_append_getElem hip, letterSum_append]
        have hs := hstep w[i] w[i + 1] ⟨i, hi, rfl, rfl⟩
        simp only [letterSum_cons, letterSum_nil, add_zero]
        rw [ih hip, hs]
        ring
  have hf := hsep f (by
    intro i j hi hj hij
    rw [hprefix i hi, hprefix j hj, hij])
  have hadj : ∀ c v, Adjacent w c v → q c = q v := by
    intro c v hcv
    have := hstep c v hcv
    rw [hf c] at this
    omega
  have hconstant : ∀ (i : ℕ) (hi : i < w.length), q w[i] = q w[0] := by
    intro i
    induction i with
    | zero => intro hi; rfl
    | succ i ih =>
        intro hi
        have hip : i < w.length := by omega
        exact (hadj w[i] w[i + 1] ⟨i, hi, rfl, rfl⟩).symm.trans (ih hip)
  obtain ⟨va, ia, hia, ea, _⟩ := hright a
  obtain ⟨vb, ib, hib, eb, _⟩ := hright b
  have he : q a = q b := by
    rw [← ea, ← eb]
    exact (hconstant ia (by omega)).trans (hconstant ib (by omega)).symm
  have ha : q a = 1 := by simp [q, Relation.EqvGen.refl]
  have hb : q b = 0 := by simp [q, hab]
  omega

/-- A contiguous factor, with its actual surrounding words. -/
def Factor (u w : List A) : Prop := ∃ p s, w = p ++ u ++ s

theorem factor_trans {u v w : List A} (hu : Factor u v) (hv : Factor v w) :
    Factor u w := by
  obtain ⟨p, s, rfl⟩ := hu
  obtain ⟨q, t, rfl⟩ := hv
  exact ⟨q ++ p, s ++ t, by simp [List.append_assoc]⟩

theorem factor_of_mem {a : A} {w : List A} (h : a ∈ w) : Factor [a] w := by
  obtain ⟨p, s, he⟩ := List.mem_iff_append.mp h
  exact ⟨p, s, by simpa using he⟩

theorem factor_substitute (σ : Substitution A) {u w : List A} (h : Factor u w) :
    Factor (substituteWord σ u) (substituteWord σ w) := by
  obtain ⟨p, s, rfl⟩ := h
  exact ⟨substituteWord σ p, substituteWord σ s, by simp [substituteWord_append]⟩

theorem adjacent_of_factor {w : List A} {a b : A} (h : Factor [a,b] w) :
    Adjacent w a b := by
  obtain ⟨p, s, rfl⟩ := h
  refine ⟨p.length, by simp, ?_, ?_⟩ <;> simp

theorem factor_of_adjacent {w : List A} {a b : A} (h : Adjacent w a b) :
    Factor [a,b] w := by
  obtain ⟨i, hi, ha, hb⟩ := h
  refine ⟨w.take i, w.drop (i + 2), ?_⟩
  have he := List.take_append_drop i w
  have hd := List.drop_eq_getElem_cons (by omega : i < w.length)
  have hd' := List.drop_eq_getElem_cons hi
  rw [ha] at hd
  rw [hb] at hd'
  rw [hd, hd'] at he
  simpa [List.append_assoc] using he.symm

theorem iterateWord_eq (σ : Substitution A) (n : ℕ) (w : List A) :
    (substituteWord σ)^[n] w = substituteWord (substituteIterate σ n) w := by
  induction w with
  | nil =>
      induction n with
      | zero => rfl
      | succ n ih => simp [Function.iterate_succ_apply', ih]
  | cons a w ih =>
      have happ : ∀ n u v, (substituteWord σ)^[n] (u ++ v) =
          (substituteWord σ)^[n] u ++ (substituteWord σ)^[n] v := by
        intro k
        induction k with
        | zero => intro u v; rfl
        | succ k ih => intro u v; simp [Function.iterate_succ_apply', ih, substituteWord_append]
      rw [show a :: w = [a] ++ w from rfl, happ, ih]
      rw [← substituteIterate_eq_iterate]
      simp [substituteWord]

theorem iterate_add (σ : Substitution A) (n t : ℕ) (a : A) :
    substituteIterate σ (n + t) a =
      substituteWord (substituteIterate σ t) (substituteIterate σ n a) := by
  rw [Nat.add_comm n t, substituteIterate_eq_iterate, Function.iterate_add_apply,
    ← substituteIterate_eq_iterate, iterateWord_eq]

theorem factor_iterate_mono (σ : Substitution A) (root : A)
    (hpro : Factor [root] (σ root)) {n d : ℕ} (hnd : n ≤ d) :
    Factor (substituteIterate σ n root) (substituteIterate σ d root) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnd
  induction k with
  | zero => exact ⟨[], [], by simp⟩
  | succ k ih =>
      have hs : Factor (substituteIterate σ (n + k) root)
          (substituteIterate σ (n + k + 1) root) := by
        have he := iterate_add σ 1 (n+k) root
        simp only [substituteIterate_succ, substituteIterate_zero, substituteWord_singleton] at he
        have hf := factor_substitute (substituteIterate σ (n+k)) hpro
        simp only [substituteWord_singleton] at hf
        rw [← he] at hf
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hf
      simpa [Nat.add_assoc] using factor_trans (ih (by omega)) hs

theorem block_sum_zero (w : List A) (root : A) (f : A → ℤ)
    (hreturn : ∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
      w[i] = w[j] → letterSum f (w.take i) = letterSum f (w.take j))
    (u : List A) (hhead : u.head? = some root) (hfactor : Factor (u ++ [root]) w) :
    letterSum f u = 0 := by
  obtain ⟨p, s, rfl⟩ := hfactor
  cases u with
  | nil => simp at hhead
  | cons c u =>
      have hc : c = root := by simpa using hhead
      subst c
      have hi : p.length < (p ++ ((root :: u) ++ [root]) ++ s).length := by simp
      have hj : p.length + (root :: u).length <
          (p ++ ((root :: u) ++ [root]) ++ s).length := by simp
      have he := hreturn p.length (p.length + (root :: u).length) hi hj (by simp)
      have ht : (p ++ ((root :: u) ++ [root]) ++ s).take
          (p.length + (root :: u).length) = p ++ (root :: u) := by
        simp [List.take_append, List.take_add, List.append_assoc]
      rw [ht] at he
      have ht' : (p ++ ((root :: u) ++ [root]) ++ s).take p.length = p := by simp
      rw [ht', letterSum_append] at he
      omega

/-- Generic nonsingular/common-head criterion, with all block witnesses inside
one iterate. This proves connectivity before invoking the integral theorem. -/
theorem connected_of_block_rank (σ : Substitution A) (root : A)
    (hσ : LeftNonsingular σ) (d t : ℕ)
    (hright : ∀ a, ∃ b, Adjacent (substituteIterate σ d root) a b)
    (hhead : ∀ a, (substituteIterate σ t a).head? = some root)
    (hblock : ∀ a, Factor (substituteIterate σ t a ++ [root])
      (substituteIterate σ d root)) :
    ∀ a b, Relation.EqvGen (SharedLeftNeighbour (substituteIterate σ d root)) a b := by
  apply connected_of_return_separation _ root hright
  intro f hf
  apply leftNonsingular_iterate σ hσ t f
  intro a
  exact block_sum_zero _ root f hf _ (hhead a) (hblock a)

theorem connected_iterate_of_nonsingular_heads (σ : Substitution A) (root : A)
    (hσ : LeftNonsingular σ) (hpro : Factor [root] (σ root)) (D t : ℕ)
    (hright : ∀ a, ∃ b, Adjacent (substituteIterate σ D root) a b)
    (hhead : ∀ a, (substituteIterate σ t a).head? = some root) :
    (∀ a, ∃ b, Adjacent (substituteIterate σ (D+t) root) a b) ∧
    (∀ a b, Relation.EqvGen (SharedLeftNeighbour (substituteIterate σ (D+t) root)) a b) := by
  have hmono := factor_iterate_mono σ root hpro (show D ≤ D+t by omega)
  have hr : ∀ a, ∃ b, Adjacent (substituteIterate σ (D+t) root) a b := by
    intro a
    obtain ⟨b, hab⟩ := hright a
    exact ⟨b, adjacent_of_factor (factor_trans (factor_of_adjacent hab) hmono)⟩
  refine ⟨hr, connected_of_block_rank σ root hσ (D+t) t hr hhead ?_⟩
  intro a
  obtain ⟨b, hab⟩ := hright a
  have hs := factor_substitute (substituteIterate σ t) (factor_of_adjacent hab)
  simp only [substituteWord, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hs
  have he := iterate_add σ D t root
  change Factor (substituteIterate σ t a ++ substituteIterate σ t b)
      (substituteWord (substituteIterate σ t) (substituteIterate σ D root)) at hs
  rw [← he] at hs
  have hh := hhead b
  cases hb : substituteIterate σ t b with
  | nil => simp [hb] at hh
  | cons c u =>
      have hc : c = root := by simpa [hb] using hh
      subst c
      have hsub : Factor (substituteIterate σ t a ++ [root])
          (substituteIterate σ t a ++ (root :: u)) :=
        ⟨[], u, by simp [List.append_assoc]⟩
      exact factor_trans hsub (by simpa [hb] using hs)

theorem right_factor_of_mem_append {u v : List A} {a : A}
    (ha : a ∈ u) (hv : v ≠ []) : ∃ b, Factor [a,b] (u ++ v) := by
  obtain ⟨p, s, he⟩ := List.mem_iff_append.mp ha
  rw [he]
  cases s with
  | nil =>
      cases v with
      | nil => contradiction
      | cons b v => exact ⟨b, p, v, by simp [List.append_assoc]⟩
  | cons b s => exact ⟨b, p, s ++ v, by simp [List.append_assoc]⟩


end Foundations.Substitutions.ReturnLatticeLanguage
