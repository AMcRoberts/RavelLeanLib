import Foundations.Substitutions.Dynamics.SwapSheetRank
import Foundations.Substitutions.Evolution.FiniteSurvivalSlots
import Foundations.Logic.CapacityRank

/-! Ordered swaps on a shared refinement. The fixed coordinate set consists
of original letters. The live image may change. The extra coordinate none
tracks erasure, including loss of the last class. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts.SingularIndex
open Foundations.Logic Foundations.Logic.Survival
open Foundations.Substitutions.Evolution.FaceOracle
open Foundations.Substitutions.Evolution.FiniteSurvivalSlots
open PisotSpec PisotSpec.Subst PisotSpec.IntrinsicTiling
open scoped Classical
set_option autoImplicit false
noncomputable section

section PairTransport
variable {A : Type} [Fintype A] (f : ℕ → A → A)

def path : ℕ → A → A
  | 0 => id
  | k+1 => f k ∘ path k

def distinctAt (k : ℕ) : Set (A × A) := {p | path f k p.1 ≠ path f k p.2}

omit [Fintype A] in
theorem decreasing : Antitone (distinctAt f) := by
  apply antitone_nat_of_succ_le
  intro k p h
  exact fun e => h (congrArg (f k) e)

def down (k : ℕ) (p : distinctAt f (k+1)) : distinctAt f k :=
  ⟨p.val,decreasing f (Nat.le_succ k) p.property⟩

def flip (k : ℕ) (p : distinctAt f k) : distinctAt f k :=
  ⟨p.val.swap,Ne.symm p.property⟩

omit [Fintype A] in
theorem flip_twice (k : ℕ) (p : distinctAt f k) : flip f k (flip f k p) = p := rfl

omit [Fintype A] in
theorem free (k : ℕ) (p : distinctAt f k) : flip f k p ≠ p := by
  intro eq
  have same : p.val.2 = p.val.1 := congrArg (fun t => t.val.1) eq
  exact p.property (congrArg (path f k) same.symm)

omit [Fintype A] in
theorem swap_thread (b : Thread (L := fun m => ↥(distinctAt f m)) (down f)) :
    ∃ c : Thread (L := fun m => ↥(distinctAt f m)) (down f), ∀ k, c.val k = flip f k (b.val k) ∧ c.val k ≠ b.val k := by
  refine ⟨⟨fun k => flip f k (b.val k),?_⟩,fun k => ⟨rfl,free f k _⟩⟩
  intro k
  exact congrArg (flip f k) (b.property k)

theorem signed_sum {V : Type*} [AddCommGroup V] (k : ℕ) (v : A → V) :
    ∑ p : distinctAt f k, (v (path f k p.val.1) - v (path f k p.val.2)) = 0 := by
  rw [SwapSheetRank.sum_by_orbits (ι := flip f k) (hι := flip_twice f k) (free f k)]
  exact Finset.sum_eq_zero fun _ _ => sub_add_sub_cancel _ _ _ |>.trans (sub_self _)

def population (k : ℕ) := Set.range (path f k)
def push (k : ℕ) (a : population f k) : population f (k+1) :=
  ⟨f k a.val,by
    obtain ⟨x,hx⟩ := a.property
    exact ⟨x,congrArg (f k) hx⟩⟩

omit [Fintype A] in
theorem onto (k : ℕ) : Function.Surjective (push f k) := by
  rintro ⟨b,x,rfl⟩
  exact ⟨⟨path f k x,x,rfl⟩,rfl⟩

/-- The stabilizing projection is the one used by finite survival.
Every later transition between the changing images is invertible. -/
theorem stable_swaps :
    CompleteSurvival.{0,0} (L := fun m => ↥(distinctAt f m)) (down f) ∧
    ∃ L, ∀ k ≥ L,
      distinctAt f k = distinctAt f L ∧
      Function.Bijective (push f k) ∧
      ∀ p : distinctAt f k, ∃ b : Thread (L := fun m => ↥(distinctAt f m)) (down f), b.val k = p := by
  obtain ⟨cs,_⟩ := complete_survival.{0,0} (L := fun m => ↥(distinctAt f m)) (down f)
  obtain ⟨L,fixed⟩ := CapacityRank.stabilize (distinctAt f) (decreasing f)
  refine ⟨cs,L,fun k hk => ⟨fixed k hk,⟨?_,onto f k⟩,?_⟩⟩
  · rintro ⟨a,x,rfl⟩ ⟨b,y,rfl⟩ eq
    apply Subtype.ext
    by_contra ne
    have old : (x,y) ∈ distinctAt f k := ne
    have new : (x,y) ∈ distinctAt f (k+1) := by
      rw [fixed _ (hk.trans (Nat.le_succ k)),← fixed k hk]
      exact old
    exact new (congrArg Subtype.val eq)
  intro p
  have alive (l : ℕ) : p.val ∈ distinctAt f l := by
    rcases le_total l k with earlier | later
    · exact decreasing f earlier p.property
    rw [fixed l (hk.trans later),← fixed k hk]
    exact p.property
  exact ⟨⟨fun l => ⟨p.val,alive l⟩,fun _ => rfl⟩,rfl⟩

end PairTransport

section Words
variable {n : ℕ}

def readAt (seq : ℕ → Rule n) (j : ℕ → ℕ) (k : ℕ) : Option (Fin n) → Option (Fin n) :=
  fun x => x.bind fun a => (seq k a)[j k]?

theorem erased (seq : ℕ → Rule n) (j : ℕ → ℕ) (k : ℕ) :
    path (readAt seq j) k none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [path,Function.comp_apply,ih]; rfl

theorem swap_balance (a b : Fin n) : ab [a,b] = ab [b,a] := by
  ext i
  exact congrArg (fun k : ℕ => (k : ℤ)) ((List.Perm.swap b a []).count_eq i)

theorem arbitrary_swap (a b : ℕ → Fin n) (seq : List (Rule n)) :
    CompleteSurvival.{0,0} (restrictTable (fun h => swap_balance (a h) (b h)) seq) ∧
    (∃! _t : Thread (restrictTable (fun h => swap_balance (a h) (b h)) seq), True) ∧
    ∀ h k, let σ := ruleAt seq k
      ((jointMatrix σ [a h,b h] [b h,a h]).map (Int.castRingHom ℚ)).rank =
        ([a h,b h].flatMap σ.img).length := by
  obtain ⟨cs,t⟩ := table_survival (fun h => swap_balance (a h) (b h)) seq
  exact ⟨cs,t,fun h k => full_rank _ (swap_balance (a h) (b h))⟩

end Words

section Singular
variable {n : ℕ} [NeZero n]

/-- A base-n address read from the least significant end. -/
def digits : ℕ → ℕ → Fin n
  | 0, _ => 0
  | l+1, r => digits l (r / n) + ⟨r % n,Nat.mod_lt _ (NeZero.pos _)⟩

def read (a : Fin n) (l r : ℕ) := a + digits l r

def encode (a b : Fin n) (l j : ℕ) : ℕ :=
  n * j + (b - read a l j).val

theorem block (a b : Fin n) (l j : ℕ) :
    encode a b l j / n = j ∧ read a (l+1) (encode a b l j) = b := by
  let x := b - read a l j
  have div : encode a b l j / n = j := by
    unfold encode
    rw [Nat.mul_add_div (NeZero.pos n),Nat.div_eq_of_lt x.isLt,Nat.add_zero]
  have last : encode a b l j % n = x.val := by
    unfold encode
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt x.isLt]
  refine ⟨div,?_⟩
  have digit : (⟨encode a b l j % n,Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = x :=
    Fin.ext last
  rw [read,digits,div,digit,← add_assoc]
  exact add_sub_cancel _ _

theorem unique_digit (a b : Fin n) (l j : ℕ) :
    ∃! r, r / n = j ∧ read a (l+1) r = b := by
  refine ⟨_,block a b l j,fun r h => ?_⟩
  have eq := h.2
  rw [read,digits,h.1,← add_assoc] at eq
  have digit : (⟨r % n,Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = b - read a l j := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact eq
  unfold encode
  rw [← digit,← h.1,Nat.div_add_mod]

theorem ordered (a b c : Fin n) (l : ℕ) {i j : ℕ} (lt : i < j) :
    encode a b l i < encode a c l j := by
  have wrong := fun h : encode a c l j ≤ encode a b l i => Nat.div_le_div_right (c := n) h
  apply lt_of_not_ge
  intro h
  have e := wrong h
  rw [(block a c l j).1,(block a b l i).1] at e
  exact lt.not_ge e

def embed (a b : Fin n) (l j r : ℕ) := n^(l+1) * r + encode a b l j

theorem child (a b : Fin n) (l j r : ℕ) (fits : j < n^l) :
    embed a b l j r / n^(l+1) = r ∧ embed a b l j r % n^(l+1) = encode a b l j := by
  have pos := pow_pos (NeZero.pos n) (l+1)
  have bound : encode a b l j < n^(l+1) := by
    rw [pow_succ,← Nat.div_lt_iff_lt_mul (NeZero.pos n),(block a b l j).1]
    exact fits
  unfold embed
  rw [Nat.mul_add_div pos,Nat.div_eq_of_lt bound,add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt bound]
  exact ⟨rfl,rfl⟩

theorem concat (a : Fin n) (l k r z : ℕ) (hz : z < n^k) :
    read a (l+k) (n^k*r+z) = read (read a l r) k z := by
  induction k generalizing z with
  | zero =>
    rw [pow_zero] at hz
    rw [show z = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hz),
      pow_zero,one_mul,add_zero,add_zero]; simp only [read,digits,add_zero]
  | succ k ih =>
    rw [pow_succ] at hz
    rw [pow_succ']
    have bound := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr hz
    have step := ih (z / n) bound
    unfold read at step ⊢
    rw [← add_assoc l k 1,digits,digits,mul_assoc n,
      Nat.mul_add_div (NeZero.pos n),← add_assoc,step,add_assoc]
    exact congrArg (fun x => a + digits l r + (digits k (z / n) + x)) (Fin.ext (Nat.mul_add_mod _ _ _))

theorem transport (a : Fin n) (σ : Subst n) (l k r : ℕ)
    (j : Fin (σ.img (read a k r)).length) (fits : j.val < n^l) :
    let parent := read a k r
    let b := (σ.img parent).get j
    let s := embed parent b l j.val r
    s / n^(l+1) = r ∧ read a (k+(l+1)) s = b := by
  intro parent b s
  obtain ⟨div,mod⟩ := child parent b l j.val r fits
  have bound : encode parent b l j.val < n^(l+1) :=
    mod ▸ Nat.mod_lt _ (pow_pos (NeZero.pos n) (l+1))
  exact ⟨div,(concat a k (l+1) r _ bound).trans (block parent b l j.val).2⟩
/-- The actual n-letter singular substitution. -/
def thue (n : ℕ) [NeZero n] : Subst n := ⟨fun a => List.ofFn fun j : Fin n => a + j⟩

theorem width_word (u : List (Fin n)) :
    (u.flatMap (thue n).img).length = n*u.length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,mul_add,mul_one,
      show ((thue n).img a).length = n by simp [thue],add_comm]

theorem literal (k : ℕ) (a : Fin n) :
    ((thue n).iter k a).length = n^k ∧
    ∀ i : Fin ((thue n).iter k a).length, ((thue n).iter k a).get i = read a k i.val := by
  induction k with
  | zero =>
    refine ⟨by simp [Subst.iter],fun i => ?_⟩
    change Fin 1 at i
    have eq : i = 0 := Subsingleton.elim _ _
    subst i
    simp [Subst.iter,read,digits]
  | succ k ih =>
    let w := (thue n).iter k a
    change (w.flatMap (thue n).img).length = _ ∧ ∀ i, (w.flatMap (thue n).img).get i = _
    refine ⟨by rw [width_word,show w.length = _ from ih.1,pow_succ'],?_⟩
    intro i
    obtain ⟨⟨x,y⟩,rfl⟩ := (place_bijective (thue n) w).2 i
    have bound : y.val < n := by simpa [thue] using y.isLt
    have pos : (place (thue n) w ⟨x,y⟩).val = n*x.val + y.val := by
      change ((w.take x.val).flatMap (thue n).img).length + y.val = _
      rw [width_word,List.length_take,min_eq_left x.isLt.le]
    rw [pos,read,digits,Nat.mul_add_div (NeZero.pos n),Nat.div_eq_of_lt bound,add_zero]
    have digit : (⟨(n*x.val+y.val)%n,Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) =
        ⟨y.val,bound⟩ := Fin.ext ((Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt bound))
    rw [digit,← add_assoc]
    have label := OrderedSourceRefinement.embed_label (thue n) w x y
    have current : w.get x = a + digits k x.val := ih.2 x
    refine label.trans ?_
    rw [← current]
    change (List.ofFn (fun j : Fin n => w.get x + j))[y.val]'(by simpa using bound) = _
    rw [List.getElem_ofFn]

/-- At a single assigned block, every desired letter has one and only
one representative. This holds simultaneously for all source words. -/
theorem recut (a : Fin n) (l : ℕ) (u : List (Fin n)) (cap : u.length ≤ n^l) :
    ∃ E : Fin u.length ↪ Fin ((thue n).iter (l+1) a).length,
      StrictMono E ∧ ∀ j, (E j).val / n = j.val ∧
        ((thue n).iter (l+1) a).get (E j) = u.get j ∧
        ∀ i : Fin ((thue n).iter (l+1) a).length,
          i.val / n = j.val → ((thue n).iter (l+1) a).get i = u.get j → i = E j := by
  have info := literal (l+1) a
  let E (j : Fin u.length) : Fin ((thue n).iter (l+1) a).length :=
    ⟨encode a (u.get j) l j.val,by
      rw [info.1,pow_succ,← Nat.div_lt_iff_lt_mul (NeZero.pos n),(block _ _ _ _).1]
      exact j.isLt.trans_le cap⟩
  have mono : StrictMono E := fun _ _ h => ordered _ _ _ _ h
  refine ⟨⟨E,mono.injective⟩,mono,fun j => ?_⟩
  have exactAt := block a (u.get j) l j.val
  refine ⟨exactAt.1,(info.2 _).trans exactAt.2,?_⟩
  intro i atBlock hit
  apply Fin.ext
  exact (unique_digit a (u.get j) l j.val).unique
    ⟨atBlock,(info.2 i).symm.trans hit⟩ exactAt

end Singular


section Coordinates

variable {A B : Type} [Fintype A] [Fintype B]

def mean (v : A → ℂ) : ℂ := (∑ i, v i) / (Fintype.card A : ℂ)
def contrast (v : A → ℂ) (i : A) : ℂ := v i - mean v

theorem mean_transport (e : A ≃ B) (v : B → ℂ) : mean (v ∘ e) = mean v := by
  unfold mean
  rw [Fintype.card_congr e]
  exact congrArg (fun z : ℂ => z / Fintype.card B) (Equiv.sum_comp e v)

theorem commute (e : A ≃ B) (v : B → ℂ) : contrast (v ∘ e) = contrast v ∘ e := by
  funext i
  rw [contrast,mean_transport]
  rfl

theorem total_zero (v : A → ℂ) : ∑ i, contrast v i = 0 := by
  cases isEmpty_or_nonempty A with
  | inl empty => exact Finset.sum_of_isEmpty _
  | inr live =>
    have pos : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp only [contrast,mean,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_div_cancel₀ _ pos,sub_self]

def Q : (A → ℂ) →ₗ[ℂ] (A → ℂ) where
  toFun := contrast
  map_add' v w := by
    funext i
    simp only [contrast,mean,Pi.add_apply,Finset.sum_add_distrib,add_div]
    abel
  map_smul' c v := by
    funext i
    simp only [contrast,mean,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← Finset.mul_sum,
      mul_sub,mul_div_assoc]

theorem Q_squared : (Q (A := A)).comp Q = Q := by
  apply LinearMap.ext
  intro v
  funext i
  change contrast (contrast v) i = contrast v i
  rw [contrast,mean,total_zero,zero_div,sub_zero]

theorem Q_swap (v : A → ℂ) (i j : A) :
    Q (v ∘ Equiv.swap i j) = Q v ∘ Equiv.swap i j := commute _ _

theorem Q_difference (v : A → ℂ) (i j : A) :
    Q v i - Q v j = v i - v j := by
  exact sub_sub_sub_cancel_right _ _ _

theorem Q_zero (v : A → ℂ) : Q v = 0 ↔ ∀ a b, v a = v b := by
  constructor
  · intro h a b
    apply sub_eq_zero.mp
    rw [← Q_difference v a b,h]
    exact sub_self _
  intro h
  funext i
  let : Nonempty A := ⟨i⟩
  have nz : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have eq : (∑ j, v j) = ∑ _j : A, v i := Finset.sum_congr rfl fun j _ => h j i
  change v i - (∑ j, v j) / Fintype.card A = 0
  rw [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ nz,sub_self]

theorem stable_contrast (f : ℕ → A → A) :
    ∃ L, ∀ k ≥ L, ∃ e : population f k ≃ population f (k+1),
      (∀ a, (e a).val = f k a.val) ∧
      ∀ v : population f (k+1) → ℂ, Q (v ∘ e) = Q v ∘ e := by
  obtain ⟨_,L,stable⟩ := stable_swaps f
  exact ⟨L,fun k hk => ⟨Equiv.ofBijective _ (stable k hk).2.1,
    fun _ => rfl,fun _ => commute _ _⟩⟩

end Coordinates

#print axioms stable_swaps
#print axioms arbitrary_swap
#print axioms transport
#print axioms recut
#print axioms stable_contrast
#print axioms Q_squared
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts.SingularIndex
