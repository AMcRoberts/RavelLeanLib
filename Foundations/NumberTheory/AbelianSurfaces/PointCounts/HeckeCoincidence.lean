import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfacePopulation
import Foundations.Substitutions.Model.CoincidenceSupport

/-! The aligned unit cells of ATG.fan. A node keeps both indexed sheets.
Only actual overlapping child positions enter the transfer. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts.HeckeCoincidence
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Places ATG
open Foundations.Substitutions.Model PairedOccurrenceEnumeration
open Foundations.Substitutions.Dynamics.SurvivalMass
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {d : ℕ}

def system (d : ℕ) : SubstitutionData (Fin d) ℝ :=
  ⟨d,(fan d).img,fun _ => 1⟩

def pair (r : Fin d × Fin d) : PairState (Fin d) ℝ := ⟨r.1,r.2,0,0⟩

private theorem unit_length (l : List (Fin d)) :
    wordLength (fun _ => (1:ℝ)) l = l.length := by
  induction l with
  | nil => simp [wordLength]
  | cons a l ih => rw [wordLength,ih,List.length_cons,Nat.cast_succ,add_comm]

private theorem offset (l : List (Fin d)) (i : ℕ) (h : i < l.length) :
    prefixOffset (fun _ => (1:ℝ)) l i = i := by
  induction l generalizing i with
  | nil => exact (Nat.not_lt_zero i h).elim
  | cons a l ih =>
    cases i with
    | zero => simp [prefixOffset]
    | succ i => rw [prefixOffset,ih i (Nat.lt_of_succ_lt_succ h),Nat.cast_succ,add_comm]

theorem child (r : Fin d × Fin d) (j k : ℕ) (u : PairState (Fin d) ℝ)
    (mem : ((j,k),u) ∈ overlappingChildren (system d) (pair r)) :
    j = k ∧ ∃ h : j < d, normalise u = pair (⟨j,h⟩,⟨j,h⟩) := by
  obtain ⟨⟨a,b,x,y⟩,lo,hi⟩ := every_enumerated_child_is_legal _ _ _ _ _ mem
  obtain ⟨hj,aj⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hk,bk⟩ := List.getElem?_eq_some_iff.mp b
  simp only [system] at x y hj hk
  rw [offset _ _ hj] at x
  rw [offset _ _ hk] at y
  simp only [pair,mul_zero,zero_add] at x y
  rw [x,y] at lo hi
  change (j:ℝ) < k + (1:ℝ) at lo
  change (k:ℝ) < j + (1:ℝ) at hi
  have le : j ≤ k := Nat.le_of_lt_succ (by exact_mod_cast lo)
  have ge : k ≤ j := Nat.le_of_lt_succ (by exact_mod_cast hi)
  have same := Nat.le_antisymm le ge
  subst k
  have bound : j < d := by simpa [system,fan] using hj
  refine ⟨rfl,bound,?_⟩
  simp only [system,fan,List.getElem_ofFn] at aj bk
  simp only [normalise,separation,pair,x,y,sub_self,← aj,← bk,id_eq]

def packet (d : ℕ) (hd : 0 < d) : CompletePacket (Fin d) (Fin d × Fin d) ℝ where
  system := system d
  one_le_beta := by change (1:ℝ) ≤ d; exact_mod_cast hd
  length_positive _ := zero_lt_one
  substitution_length _ := by simp [system,fan,unit_length]
  state := pair
  state_injective := fun _ _ h => Prod.ext (congrArg PairState.plusLabel h)
    (congrArg PairState.minusLabel h)
  normalised _ := by simp [normalise,pair,separation]
  overlap _ := by simp [InteriorOverlap,pair,system]
  target _ e := (⟨e.1 % d,Nat.mod_lt _ hd⟩,⟨e.1 % d,Nat.mod_lt _ hd⟩)
  child_normalises := by
    rintro r ⟨⟨j,k⟩,u⟩ mem
    obtain ⟨_,bound,eq⟩ := child r j k u mem
    simpa only [Nat.mod_eq_of_lt bound] using eq

theorem released (hd : 0 < d) (i : (packet d hd).NC) (k : ℕ) :
    (packet d hd).ncKernel.survival () (k+1) i = 0 := by
  let C := packet d hd
  have none (j : C.NC) : C.countMatrix i.val j.val = 0 := by
    by_contra h
    obtain ⟨e,_,eq⟩ := (C.count_positive_iff_child i.val j.val).mp (Nat.pos_of_ne_zero h)
    have coin : C.coincidence (C.target i.val e.1) = true := by
      simp [C,CompletePacket.coincidence,packet,pair,separation]
    rw [eq,j.property] at coin
    contradiction
  change C.ncKernel.survival () (k+1) i = 0
  rw [Kernel.survival,Kernel.transfer]
  apply Finset.sum_eq_zero
  intro j _
  change C.neutralSurvival i j * _ = 0
  rw [CompletePacket.neutralSurvival,survivalMatrix,CompletePacket.ncCountMatrix]
  simp only [none,Nat.cast_zero,zero_mul,zero_div]

theorem support (hd : 0 < d) (k : ℕ) :
    (packet d hd).coincidenceSupport (k+1) = Finset.univ := by
  ext i
  rw [CompletePacket.mem_coincidenceSupport,released,sub_zero]
  exact iff_of_true zero_lt_one (Finset.mem_univ _)


/-- Apply the strict coincidence test to the complete indexed population.
Each entry is an ordered pair of slots before the projection. -/
def equalSlots (hd : 0 < d) : Finset (Fin d × Fin d) :=
  Finset.univ.filter (fun r => (packet d hd).coincidence r = true)

theorem strict_iff (hd : 0 < d) (a b : Fin d) :
    (a,b) ∈ equalSlots hd ↔ a = b := by
  simp [equalSlots,CompletePacket.coincidence,packet,pair,separation]

theorem no_nc (hd : 0 < d) (j : (packet d hd).NC) :
    j.val ∉ equalSlots hd := by
  intro mem
  have yes := (Finset.mem_filter.mp mem).2
  rw [j.property] at yes
  contradiction

/-- Children are checked against both actual word indices. The strict
projection is performed before extracting either coordinate. -/
def exits (hd : 0 < d) (r : Fin d × Fin d) : Finset (Fin d × Fin d) :=
  (equalSlots hd).filter fun s => ∃ e ∈ (packet d hd).children r,
    e.1 = (s.1.val,s.2.val) ∧ (packet d hd).target r e.1 = s

theorem exits_iff (hd : 0 < d) (r : Fin d × Fin d) (a b : Fin d) :
    (a,b) ∈ exits hd r ↔ a = b := by
  rw [exits,Finset.mem_filter,strict_iff]
  refine ⟨fun h => h.1,fun eq => ⟨eq,?_⟩⟩
  subst b
  let x : PairState (Fin d) ℝ := ⟨a,a,a.val,a.val⟩
  have h : a.val < (List.ofFn (id : Fin d → Fin d)).length := by
    simpa only [List.length_ofFn] using a.isLt
  have hit : (List.ofFn (id : Fin d → Fin d))[a.val]? = some a := by
    rw [List.getElem?_eq_getElem h,List.getElem_ofFn]
    rfl
  refine ⟨((a.val,a.val),x),?_,rfl,?_⟩
  · apply every_legal_child_is_enumerated
    · refine ⟨hit,hit,?_,?_⟩ <;>
        simp only [packet,pair,x,system,fan,mul_zero,zero_add,offset _ _ h]
    · simp [InteriorOverlap,packet,system,x]
  · simp only [packet,Nat.mod_eq_of_lt a.isLt,Fin.eta]

theorem strict_sum (hd : 0 < d) (r : Fin d × Fin d) (v : Fin d × Fin d → ℂ) :
    ∑ j ∈ exits hd r, v j = ∑ a : Fin d, v (a,a) := by
  have exactSet : exits hd r = Finset.univ.image (fun a : Fin d => (a,a)) := by
    ext ⟨a,b⟩
    rw [exits_iff]
    simp [eq_comm]
  rw [exactSet,Finset.sum_image]
  exact fun _ _ _ _ eq => congrArg Prod.fst eq

/-- Diagonal pairs have already met. Other pairs use only the native
positive-release test at the requested refinement. -/
def admitted (hd : 0 < d) (k : ℕ) (r : Fin d × Fin d) : Prop :=
  ∀ h : (packet d hd).coincidence r = false,
    (⟨r,h⟩ : (packet d hd).NC) ∈ (packet d hd).coincidenceSupport k

variable (K : Subgroup FiniteG) [∀ g, Fintype (Sheets K g)]

def retained (k : ℕ) (s : PointCounts.Slot K) : Prop :=
  let t := fun _ : Unit => s.1.out
  let root := start K t ()
  let incoming := Fintype.equivFin (Sheets K s.1.out) s.2
  let hd := Nat.zero_lt_of_lt root.isLt
  admitted hd k (root,incoming) ∧
    (incoming,incoming) ∈ exits hd (root,incoming)

theorem retained_succ (k : ℕ) (s : PointCounts.Slot K) : retained K (k+1) s := by
  refine ⟨fun h => ?_, (exits_iff _ _ _ _).mpr rfl⟩
  rw [support]
  exact Finset.mem_univ _

variable (op : IsOpen (K : Set FiniteG))

def filteredWindow (n k : ℕ) :=
  (window K op n).filter (retained K k)

theorem all_levels (n k : ℕ) : filteredWindow K op n (k+1) = window K op n := by
  ext s
  rw [filteredWindow,Finset.mem_filter,and_iff_left (retained_succ K k s)]

/-- The right coset determines the indexed sheet before a profile is chosen. -/
def index (b : FiniteG) : PointCounts.Slot K :=
  (slot_bijection K).surjective (QuotientGroup.mk b) |>.choose

omit [∀ g, Fintype (Sheets K g)] in
theorem index_at (b : FiniteG) :
    ∃ k : K, b = position K (index K b) * k.val := by
  have e : (QuotientGroup.mk (position K (index K b)) : FiniteG ⧸ K) = QuotientGroup.mk b :=
    ((slot_bijection K).surjective (QuotientGroup.mk b)).choose_spec
  exact ⟨⟨_,QuotientGroup.eq.mp e⟩,(mul_inv_cancel_left _ _).symm⟩

def screen (k : ℕ) (b : FiniteG) : Option (PointCounts.Slot K) :=
  if retained K k (index K b) then some (index K b) else none

theorem screen_succ (k : ℕ) (b : FiniteG) :
    screen K (k+1) b = some (index K b) :=
  if_pos (retained_succ K k _)

#print axioms all_levels
#print axioms screen_succ
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts.HeckeCoincidence
