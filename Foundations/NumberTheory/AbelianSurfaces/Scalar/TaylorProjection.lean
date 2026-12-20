/- Ravel Project, various models
Modularity of abelian surfaces over Q, prop:native-taylor-augmentation.
Polynomial projection on the whole generalized chamber. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TaylorChambers
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]

/-- The two ordered translations, viewed in the residue field. -/
def value (z : Slot → Kˣ) (w : Weyl) (i : Bool) : K :=
  if i then (readings z w).1 else (readings z w).2

def factor (T : Module.End K M) (a b : K) (k : ℕ) : Module.End K M :=
  (a^(3^k : ℕ) - b^(3^k : ℕ))⁻¹ •
    (T^(3^k : ℕ) - b^(3^k : ℕ) • (1 : Module.End K M))

theorem jet_scalar [CharP K 3] (T : Module.End K M) (a : K) (x : M)
    (m k : ℕ) (bound : m ≤ 3^k) (hit : ((T - a • 1)^m : Module.End K M) x = 0) :
    (T^(3^k : ℕ) : Module.End K M) x = a^(3^k : ℕ) • x := by
  cases subsingleton_or_nontrivial M with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    let : CharP (Module.End K M) 3 :=
      charP_of_injective_algebraMap (algebraMap K (Module.End K M)).injective 3
    have c : Commute T (a • (1 : Module.End K M)) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (Algebra.commutes a T).symm
    have e : ((T - a • 1)^(3^k : ℕ) : Module.End K M) x = 0 := by
      conv_lhs => rw [← Nat.sub_add_cancel bound,pow_add]
      rw [Module.End.mul_apply,hit,map_zero]
    rw [sub_pow_char_pow_of_commute 3 k c,smul_pow,one_pow,LinearMap.sub_apply,
      LinearMap.smul_apply,Module.End.one_apply] at e
    exact sub_eq_zero.mp e

variable [DecidableEq K]

def distinguishing (z : Slot → Kˣ) (w : Weyl) : Bool :=
  decide (value z 1 true ≠ value z w true)

theorem differs (z : Slot → Kˣ) (hz : Function.Injective z) (w : Weyl) (ne : w ≠ 1) :
    value z 1 (distinguishing z w) ≠ value z w (distinguishing z w) := by
  by_cases h : value z 1 true = value z w true
  · simp only [distinguishing,h,ne_eq,not_true_eq_false,decide_false]
    intro e
    exact ne (readings_injective z hz (Prod.ext (Units.ext h.symm) (Units.ext e.symm)))
  · simp [distinguishing,h]

def cut (z : Slot → Kˣ) (T : Bool → Module.End K M) (k : ℕ) (w : Weyl) :
    Module.End K M :=
  let i := distinguishing z w
  factor (T i) (value z 1 i) (value z w i) k

/-- No commutation of the two operators on unrelated blocks is required. -/
def projection (z : Slot → Kˣ) (T : Bool → Module.End K M) (k : ℕ) :
    List Weyl → Module.End K M
  | [] => 1
  | w :: l => cut z T k w * projection z T k l

def others : List Weyl :=
  (((List.range 4).map (fun i : ℕ => DihedralGroup.r (i : Slot))) ++
   ((List.range 4).map (fun i : ℕ => DihedralGroup.sr (i : Slot)))).filter (· != 1)

theorem mem_others (w : Weyl) : w ∈ others ↔ w ≠ 1 := by
  have mem : w ∈ ((List.range 4).map (fun i : ℕ => DihedralGroup.r (i : Slot)) ++
      (List.range 4).map (fun i : ℕ => DihedralGroup.sr (i : Slot))) := by
    cases w with
    | r i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.val_lt,by simp⟩)
    | sr i => exact List.mem_append_right _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.val_lt,by simp⟩)
  simp only [others,List.mem_filter,mem,true_and,bne_iff_ne]

theorem project_chamber [CharP K 3] (z : Slot → Kˣ) (hz : Function.Injective z)
    (T : Bool → Module.End K M) (k : ℕ) (w : Weyl) (x : M)
    (jet : ∀ i, ∃ m ≤ 3^k, ((T i - value z w i • 1)^m : Module.End K M) x = 0) :
    projection z T k others x = if w = 1 then x else 0 := by
  let s (v : Weyl) := let i := distinguishing z v
    (value z 1 i ^ (3^k : ℕ) - value z v i ^ (3^k : ℕ))⁻¹ *
      (value z w i ^ (3^k : ℕ) - value z v i ^ (3^k : ℕ))
  have act (v : Weyl) : cut z T k v x = s v • x := by
    obtain ⟨m,b,h⟩ := jet (distinguishing z v)
    simp only [cut,factor,LinearMap.smul_apply,LinearMap.sub_apply,Module.End.one_apply,
      jet_scalar _ _ _ m k b h,s,sub_smul,mul_smul]
  have prod (l : List Weyl) : projection z T k l x = (l.map s).prod • x := by
    induction l with
    | nil => simp [projection]
    | cons v l ih =>
      rw [projection,Module.End.mul_apply,ih,map_smul,act,List.map_cons,List.prod_cons,
        smul_smul,mul_comm]
  rw [prod]
  split
  next e =>
    subst w
    have one (v) (hv : v ∈ others) : s v = 1 := by
      have ne := differs z hz v ((mem_others v).mp hv)
      have diff : value z 1 (distinguishing z v) ^ (3^k : ℕ) ≠
          value z v (distinguishing z v) ^ (3^k : ℕ) :=
        fun eq => ne (iterateFrobenius_inj K 3 k eq)
      exact inv_mul_cancel₀ (sub_ne_zero.mpr diff)
    rw [List.prod_eq_one (by
      intro a ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
      exact one v hv),one_smul]
  next e =>
    have zero : s w = 0 := by simp [s]
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨w,(mem_others w).mpr e,zero⟩),zero_smul]

end Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor
