import Foundations.Substitutions.Evolution.ClockEntry
import Foundations.Substitutions.Dynamics.PisotPrimitive

/-! Local resolution of a live replacement. The original event clock runs
unchanged. Depth is an output of the ordered occurrence geometry. -/
namespace Foundations.Substitutions.Evolution.LocalRefinement
open CausalSectors BoundaryClock AncestryMemory RefinementClock CarrierEntry
open Foundations.FirstEntryCarrier PisotSpec PisotSpec.NonunitReturnSeparation
noncomputable section
variable {n : ℕ} {σ : Subst n} {β : ℝ} {u : Fin n → ℝ}
  {S : Finset (Addr n)} {p x : Addr n}

/-- At x a different carrier can take over precisely if a lower root
has entered the causal past since the preceding producer p. -/
theorem rival (pos : ∀ i, 0 < u i) (_hp : p ∈ S) (hx : x ∈ S)
    (i : Fin n) (edge : x = p + Pi.single i 1) :
    date S u p + u i < date S u x ↔
    ∃ r ∈ Roots S, r ≤ x ∧ ¬r ≤ p ∧ observedLength u r < firstHeight S u p := by
  have h : observedLength u x = observedLength u p + u i := by rw [edge,weight_step]
  unfold date
  constructor
  · intro lt
    obtain ⟨m,le,e⟩ := origin_spec u hx
    have low : observedLength u (origin S u x) < firstHeight S u p := by linarith
    exact ⟨_,origin_root pos hx,le,fun rp => low.not_ge (first_le m rp),low⟩
  · rintro ⟨r,hr,le,_,lt⟩
    have := first_le (u:=u) hr.1 le
    linarith

/-- The prefix adds the same duration to both incoming marks.
A single unchanged deadline cannot represent both sides of this flip. -/
def exposed (a b d : ℝ) := b < a+d ∧ a+d < b+d

theorem exposed_iff (a b d : ℝ) : exposed a b d ↔ 0 < b-a ∧ b-a < d := by
  unfold exposed
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem native (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (hp : p ∈ S) (hx : x ∈ S)
    (i : Fin n) (edge : x = p + Pi.single i 1) (w : List (Fin n)) :
    exposed (date S u p + u i) (date S u x) (duration u w) ↔
      origin S u p ≠ origin S u x ∧
      date S u x < deadline S u p (x + counts w) := by
  rw [exposed_iff,switches det pol cost hp hx i edge,pending_iff hp u i edge,
    duration_counts,sub_pos]
  have e : observedLength u (x + counts w) = observedLength u x + observedLength u (counts w) := by
    simp [observedLength,mul_add,Finset.sum_add_distrib]
  rw [e,add_sub_cancel_left]

/-- All occurrences participate, including distinct positions of the same label. -/
def hits (W : ℕ → Fin n → List (Fin n)) (u : Fin n → ℝ)
    (a b : ℝ) (k : ℕ) : Set (Fin n) :=
  {i | ∃ j l r, W k j = l ++ i :: r ∧ exposed a b (duration u l)}

theorem count_prefix (pos : ∀ j, 0 < u j) (i : Fin n) (w : List (Fin n))
    (h : 0 < w.count i) :
    ∃ l r, w = l ++ i :: r ∧ ((w.count i : ℝ)-1)*u i ≤ duration u l := by
  induction w with
  | nil => simp at h
  | cons j w ih =>
    by_cases has : 0 < w.count i
    · obtain ⟨l,r,e,le⟩ := ih has
      refine ⟨j::l,r,by rw [e]; rfl,?_⟩
      rw [show duration u (j::l) = u j + duration u l from rfl]
      by_cases eq : j = i
      · subst j
        simp
        linarith
      · simp [eq]
        linarith [pos j]
    · have z : w.count i = 0 := by omega
      have eq : j = i := by
        by_contra ne
        simp [ne,z] at h
      subst j
      exact ⟨[],w,rfl,by simp [z,duration]⟩

/-- No directive order is fixed, only the expanding words' incidence counts. -/
theorem many (hn : 2 ≤ n) (prim : σ.mat.IsPrimitive) (m : ℕ) :
    ∃ k, ∀ i j, (m:ℤ)+1 ≤ (σ.mat ^ k) i j := by
  obtain ⟨s,_,hs⟩ := prim.exists_pos_pow
  induction m with
  | zero => exact ⟨s,fun i j => by have := hs i j; omega⟩
  | succ m ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k+s,fun i j => ?_⟩
    rw [pow_add,Matrix.mul_apply]
    calc
      _ ≤ (n:ℤ) * ((m:ℤ)+1) := by
        have hn' : (2:ℤ) ≤ n := by exact_mod_cast hn
        push_cast
        nlinarith
      _ = ∑ _ : Fin n, ((m:ℤ)+1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun a _ =>
        (hk i a).trans (le_mul_of_one_le_right (by have := hk i a; omega)
          (by have := hs a j; omega))

theorem depth_exists (hn : 2 ≤ n) (prim : σ.mat.IsPrimitive)
    (W : ℕ → Fin n → List (Fin n))
    (inc : ∀ k i j, ((W k j).count i : ℤ) = (σ.mat^k) i j)
    (pos : ∀ i, 0 < u i) (i : Fin n) (a b : ℝ) :
    (∃ k, i ∈ hits W u a b k) ↔ a < b := by
  constructor
  · rintro ⟨k,j,l,r,_,h⟩
    exact sub_pos.mp ((exposed_iff _ _ _).mp h).1
  · intro lt
    obtain ⟨m,hm⟩ := exists_nat_gt ((b-a)/u i)
    obtain ⟨k,hk⟩ := many hn prim m
    have c := hk i i
    rw [← inc] at c
    obtain ⟨l,r,e,le⟩ := count_prefix pos i (W k i) (by omega)
    refine ⟨k,i,l,r,e,(exposed_iff _ _ _).mpr ⟨sub_pos.mpr lt,?_⟩⟩
    have bound : (m:ℝ)+1 ≤ ((W k i).count i : ℝ) := by exact_mod_cast c
    exact ((div_lt_iff₀ (pos i)).mp hm).trans_le
      ((mul_le_mul_of_nonneg_right (by linarith : (m:ℝ) ≤ ((W k i).count i : ℝ)-1)
        (pos i).le).trans le)

/-- Initial roots alone decide whether a least live depth exists. -/
theorem trigger (hn : 2 ≤ n) (det : σ.mat.det ≠ 0)
    (pol : IsPisotPoly σ.mat.charpoly β) (cost : σ.LengthVec β u)
    (hp : p ∈ S) (hx : x ∈ S) (i : Fin n) (edge : x = p + Pi.single i 1) :
    (∃! k, i ∈ firstEntry (hits σ.iter u (date S u p + u i) (date S u x)) k) ↔
    ∃ r ∈ Roots S, r ≤ x ∧ ¬r ≤ p ∧ observedLength u r < firstHeight S u p := by
  rw [← rival cost.1 hp hx i edge,← depth_exists hn (σ.invertiblePisot_isPrimitive ⟨det,β,pol⟩)
    σ.iter (fun k a b => (σ.mat_pow_apply k a b).symm) cost.1 i]
  let H := hits σ.iter u (date S u p + u i) (date S u x)
  constructor
  · rintro ⟨k,h,_⟩
    exact ⟨k,h.1⟩
  · intro h
    let z : {x // x ∈ ⋃ k, H k} := ⟨i,Set.mem_iUnion.mpr h⟩
    exact ⟨firstTime H z,firstTime_mem H z,fun k hk =>
      (mem_firstEntry_iff_firstTime_eq H z k).mp hk |>.symm⟩

/-- The ordered product is chronological, the next directive acts on
the outside. No common ordering is needed. -/
def expand (s : ℕ → Subst n) : ℕ → Subst n
  | 0 => ⟨fun j => [j]⟩
  | k+1 => ⟨fun j => ((s k).img j).flatMap (expand s k).img⟩

theorem common_count (s : ℕ → Subst n) (same : ∀ k, (s k).mat = σ.mat)
    (k : ℕ) (i j : Fin n) :
    (((expand s k).img j).count i : ℤ) = (σ.mat ^ k) i j := by
  induction k generalizing j with
  | zero => exact (σ.mat_pow_apply 0 i j).symm
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply]
    change ((((s k).img j).flatMap (expand s k).img).count i : ℤ) = _
    rw [(expand s k).count_flatMap]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h : (((s k).img j).count a : ℤ) = σ.mat a j :=
      congrArg (fun M => M a j) (same k)
    rw [h]
    exact congrArg (fun v => v * σ.mat a j) (ih a)

theorem sadic_trigger (hn : 2 ≤ n) (s : ℕ → Subst n)
    (same : ∀ k, (s k).mat = σ.mat)
    (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (hp : p ∈ S) (hx : x ∈ S)
    (i : Fin n) (edge : x = p + Pi.single i 1) :
    (∃ k, i ∈ hits (fun d => (expand s d).img) u (date S u p + u i) (date S u x) k) ↔
    ∃ r ∈ Roots S, r ≤ x ∧ ¬r ≤ p ∧ observedLength u r < firstHeight S u p :=
  (depth_exists hn (σ.invertiblePisot_isPrimitive ⟨det,β,pol⟩) _
    (common_count s same) cost.1 i _ _).trans (rival cost.1 hp hx i edge)

open FaceOracle

/-- On the two sides of one flip, these are actual successive inverse
occurrences of one and the same Oracle face. -/
theorem inverse_slot (col : Fin n → Vec n) (s : Rule n) (i j : Fin n)
    (l r : List (Fin n)) (word : s j = l ++ i :: r) (z : Vec n) :
    retreat (j,z + width col l) col s l.length = some (i,z) := by
  have eq : (cache (FaceOracle.minus (z + width col l) (width col l))).get = z := by
    funext a
    simp [cache,Vector.get,FaceOracle.minus]
    rfl
  simp [retreat,word,eq]

theorem same_face (col : Fin n → Vec n) (s : Rule n) (i h j : Fin n)
    (l r : List (Fin n)) (word : s j = l ++ h :: i :: r) (z : Vec n) :
    let y := z + width col (l ++ [h])
    retreat (j,y) col s (l.length+1) = some (i,z) ∧
    retreat (j,y) col s l.length = some (h,z + col h) := by
  dsimp only
  constructor
  · simpa using inverse_slot col s i j (l ++ [h]) r (by simpa using word) z
  · have e : z + width col (l ++ [h]) = z + col h + width col l := by
      funext a
      simp [width]
      ring
    rw [e]
    exact inverse_slot col s h j l (i::r) word _

/-- The same predicted first depth for every legal, no-idle execution.
Both Oracle inverse slots and the replacement of a still-pending mark
are consequences. Coordinates here are the old chart basis. -/
theorem forced_event (hn : 2 ≤ n) (s : ℕ → Subst n)
    (same : ∀ k, (s k).mat = σ.mat)
    (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (cut : ConvexCut S)
    (hp : p ∈ S) (hx : x ∈ S) (i : Fin n) (edge : x = p + Pi.single i 1)
    (rivalRoot : ∃ r ∈ Roots S, r ≤ x ∧ ¬r ≤ p ∧ observedLength u r < firstHeight S u p) :
    let W := fun k => (expand s k).img
    let col := fun a : Fin n => Pi.single a (1:ℤ)
    ∃ k j h l r, W k j = l ++ h :: i :: r ∧
      (∀ T, Legal S u T → NoIdle S u T →
        i ∈ firstEntry (hits W u (T p + u i) (T x)) k) ∧
      (let y := x + width col (l ++ [h])
       retreat (j,y) col (W k) (l.length+1) = some (i,x) ∧
       retreat (j,y) col (W k) l.length = some (h,x + col h)) ∧
      origin S u p ≠ origin S u x ∧
      date S u x < deadline S u p (x + counts (l ++ [h])) := by
  intro W col
  let H := hits W u (date S u p + u i) (date S u x)
  have hit : i ∈ ⋃ k, H k := Set.mem_iUnion.mpr
    ((sadic_trigger hn s same det pol cost hp hx i edge).mpr rivalRoot)
  let z : {a // a ∈ ⋃ k, H k} := ⟨i,hit⟩
  let k := firstTime H z
  have ent : i ∈ firstEntry H k := firstTime_mem H z
  obtain ⟨j,q,r,word,e⟩ := ent.1
  have ne : q ≠ [] := by
    intro eq
    rw [eq,exposed_iff] at e
    simp [duration] at e
    linarith
  obtain ⟨l,h,eq⟩ : ∃ l h, q = l ++ [h] := by
    induction q using List.reverseRecOn with
    | nil => contradiction
    | append_singleton a b _ => exact ⟨a,b,rfl⟩
  subst q
  have w : W k j = l ++ h :: i :: r := by simpa using word
  refine ⟨k,j,h,l,r,w,?_,same_face col (W k) i h j l r w x,
    (native det pol cost hp hx i edge _).mp e⟩
  intro T legal tight
  rw [no_idle_unique cut legal tight hp,no_idle_unique cut legal tight hx]
  exact ent
end
end Foundations.Substitutions.Evolution.LocalRefinement
