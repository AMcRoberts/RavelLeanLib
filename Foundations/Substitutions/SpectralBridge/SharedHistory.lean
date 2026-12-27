import Foundations.Substitutions.SpectralBridge.PhysicalSymbolic

/-! ## Translation at every cut -/

namespace Ravel.History
open MeasureTheory OriginalLegalWordSpace CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits Ravel.Suspension
open scoped Topology InnerProductSpace
noncomputable section

variable {n : ℕ} (σ : PisotSpec.Subst n) (ℓ : Fin n → ℝ)

/-- The ordered label sequence and the position of its marked tile. -/
def record (T : Hull σ ℓ) := (readWord σ ℓ T, start σ ℓ T)

theorem recorded_endpoint (T : Hull σ ℓ) (k : ℤ) :
    (canonicalEncode T).val.endpoint k = start σ ℓ T + elapsed σ ℓ (readWord σ ℓ T) k := by
  let C := (canonicalEncode T).val
  have e := endpoints_unique C.label ℓ 0 (fun i => C.endpoint i - C.endpoint 0)
    (sub_self _) (fun i => by rw [C.length_eq,add_sub_right_comm])
  exact (sub_eq_iff_eq_add.mp (congrFun e k)).trans (add_comm _ _)

theorem record_injective : Function.Injective (record σ ℓ) := by
  intro T U h
  have word : readWord σ ℓ T = readWord σ ℓ U := congrArg Prod.fst h
  have edge : start σ ℓ T = start σ ℓ U := congrArg Prod.snd h
  have e : canonicalEncode T = canonicalEncode U := by
    apply Subtype.ext
    apply Configuration.ext
    · exact congrArg Subtype.val word
    · funext k
      rw [recorded_endpoint,recorded_endpoint,word,edge]
  exact (canonicalDecode_encode T).symm.trans
    ((congrArg canonicalDecode e).trans (canonicalDecode_encode U))

def boundary (T : Hull σ ℓ) (k : ℤ) :=
  start σ ℓ T + elapsed σ ℓ (readWord σ ℓ T) k

theorem owner_unique (T : Hull σ ℓ) (t : ℝ) :
    ∃! k : ℤ, boundary σ ℓ T k ≤ t ∧ t < boundary σ ℓ T (k+1) := by
  let C := (canonicalEncode T).val
  obtain ⟨k,l,r⟩ := C.covers t
  have e : boundary σ ℓ T = C.endpoint := funext fun i => (recorded_endpoint σ ℓ T i).symm
  rw [e]
  refine ⟨k,⟨l,r⟩,?_⟩
  rintro j ⟨a,b⟩
  rcases lt_trichotomy j k with lt|same|gt
  · exact (not_lt_of_ge ((C.increasing.monotone (Int.add_one_le_of_lt lt)).trans l) b).elim
  · exact same
  · exact (not_lt_of_ge ((C.increasing.monotone (Int.add_one_le_of_lt gt)).trans a) r).elim

def owner (T : Hull σ ℓ) (t : ℝ) := (owner_unique σ ℓ T t).exists.choose

theorem owner_spec (T : Hull σ ℓ) (t : ℝ) :
    boundary σ ℓ T (owner σ ℓ T t) ≤ t ∧ t < boundary σ ℓ T (owner σ ℓ T t + 1) :=
  (owner_unique σ ℓ T t).exists.choose_spec

def cut (T : Hull σ ℓ) (t : ℝ) :=
  (shift σ.img (owner σ ℓ T t) (readWord σ ℓ T), boundary σ ℓ T (owner σ ℓ T t) - t)

abbrev flow := physicalFlow σ.img ℓ

/-- The cut formula uses the original physical translation, with no reference clock. -/
theorem cut_eq (T : Hull σ ℓ) (t : ℝ) :
    record σ ℓ ((flow σ ℓ).act t T) = cut σ ℓ T t := by
  let C := (canonicalEncode T).val
  let k := owner σ ℓ T t
  let A := reindex (PhysicalWordRealization.translate (-t) C) k
  obtain ⟨l,r⟩ := owner_spec σ ℓ T t
  rw [← show (canonicalEncode T).val.endpoint k = boundary σ ℓ T k from
      recorded_endpoint σ ℓ T k] at l
  rw [← show (canonicalEncode T).val.endpoint (k+1) =
      boundary σ ℓ T (k+1) from recorded_endpoint σ ℓ T (k+1)] at r
  have own : OwnsZero A 0 := by
    change C.endpoint (0+k) + -t ≤ 0 ∧ 0 < C.endpoint (0+1+k) + -t
    rw [zero_add,zero_add,add_comm (1:ℤ),← sub_eq_add_neg,← sub_eq_add_neg]
    exact ⟨sub_nonpos.mpr l,sub_pos.mpr r⟩
  let d : CanonicalEncoding σ.img ℓ := ⟨A,own⟩
  have same : canonicalDecode d = (flow σ ℓ).act t T :=
    (reindex_same_physical_tiling (PhysicalWordRealization.translate (-t) C) k).trans
      (congrArg ((flow σ ℓ).act t) (canonicalDecode_encode T))
  have e : canonicalEncode ((flow σ ℓ).act t T) = d :=
    canonical_unique _ _ ((canonicalDecode_encode _).trans same.symm)
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun b : CanonicalEncoding σ.img ℓ => b.val.label) e
  · change (canonicalEncode ((flow σ ℓ).act t T)).val.endpoint 0 = boundary σ ℓ T k - t
    rw [e]
    change (canonicalEncode T).val.endpoint (0+k) + -t = _
    rw [zero_add,recorded_endpoint]
    rfl

theorem boundary_step (T : Hull σ ℓ) (k : ℤ) :
    boundary σ ℓ T (k+1) = boundary σ ℓ T k + ℓ ((readWord σ ℓ T).val k) := by
  unfold boundary elapsed
  rw [endpoint_step,add_assoc]

theorem owner_at_boundary (T : Hull σ ℓ) (k : ℤ) :
    owner σ ℓ T (boundary σ ℓ T k) = k := by
  apply (owner_unique σ ℓ T _).unique (owner_spec σ ℓ T _)
  refine ⟨le_rfl,?_⟩
  have e : boundary σ ℓ T = (canonicalEncode T).val.endpoint :=
    funext fun j => (recorded_endpoint σ ℓ T j).symm
  rw [e]
  exact (canonicalEncode T).val.increasing (lt_add_one k)

theorem at_boundary (T : Hull σ ℓ) (k : ℤ) :
    record σ ℓ ((flow σ ℓ).act (boundary σ ℓ T k) T) =
      (shift σ.img k (readWord σ ℓ T),0) := by
  rw [cut_eq,cut,owner_at_boundary,sub_self]

theorem cut_add (T : Hull σ ℓ) (t u : ℝ) :
    cut σ ℓ T (u+t) = cut σ ℓ ((flow σ ℓ).act t T) u := by
  rw [← cut_eq,← cut_eq,(flow σ ℓ).add_act]

theorem translated_boundary (T : Hull σ ℓ) (t : ℝ) (j : ℤ) :
    boundary σ ℓ ((flow σ ℓ).act t T) j =
      boundary σ ℓ T (j+owner σ ℓ T t) - t := by
  have w := congrArg Prod.fst (cut_eq σ ℓ T t)
  have s := congrArg Prod.snd (cut_eq σ ℓ T t)
  change readWord σ ℓ ((flow σ ℓ).act t T) =
    shift σ.img (owner σ ℓ T t) (readWord σ ℓ T) at w
  change start σ ℓ ((flow σ ℓ).act t T) = boundary σ ℓ T (owner σ ℓ T t) - t at s
  rw [boundary,s,w,boundary,boundary,elapsed_add,sub_add_eq_add_sub,add_assoc,
    add_comm (elapsed σ ℓ (readWord σ ℓ T) (owner σ ℓ T t))]

theorem owner_add (T : Hull σ ℓ) (u t : ℝ) :
    owner σ ℓ T (u+t) = owner σ ℓ ((flow σ ℓ).act t T) u + owner σ ℓ T t := by
  apply (owner_unique σ ℓ T _).unique (owner_spec σ ℓ T _)
  obtain ⟨a,b⟩ := owner_spec σ ℓ ((flow σ ℓ).act t T) u
  rw [translated_boundary] at a
  rw [translated_boundary,add_right_comm _ 1] at b
  exact ⟨sub_le_iff_le_add.mp a,lt_sub_iff_add_lt.mp b⟩

end
end Ravel.History

/-! ## Pointwise modes on the same words -/

namespace Ravel.History
open MeasureTheory OriginalLegalWordSpace CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits Ravel.Suspension
open scoped Topology InnerProductSpace
noncomputable section

variable {n : ℕ} (σ : PisotSpec.Subst n) (ℓ : Fin n → ℝ)

abbrev Wave := Multiplicative ℝ →* ℂ
abbrev Tone := Multiplicative ℤ →* ℂ

def phaseAt (χ : Wave) (t : ℝ) := χ (Multiplicative.ofAdd t)

theorem phase_add (χ : Wave) (t s : ℝ) :
    phaseAt χ (t+s) = phaseAt χ t * phaseAt χ s := map_mul χ _ _

theorem phase_zero (χ : Wave) : phaseAt χ 0 = 1 := map_one χ

theorem phase_ne (χ : Wave) (t : ℝ) : phaseAt χ t ≠ 0 :=
  ((Group.isUnit (Multiplicative.ofAdd t)).map χ).ne_zero

/-- The phase on the current tile extends a boundary reading to its interior. -/
def lift (χ : Wave) (f : Words σ → ℂ) (T : Hull σ ℓ) :=
  phaseAt χ (-start σ ℓ T) * f (readWord σ ℓ T)

def PhysicalMode (χ : Wave) (g : Hull σ ℓ → ℂ) :=
  ∀ T t, g ((flow σ ℓ).act t T) = phaseAt χ t * g T

def ReturnMode (χ : Wave) (f : Words σ → ℂ) :=
  ∀ T : Hull σ ℓ, ∀ k : ℤ,
    f (shift σ.img k (readWord σ ℓ T)) =
      phaseAt χ (elapsed σ ℓ (readWord σ ℓ T) k) * f (readWord σ ℓ T)

theorem lift_at_boundary (χ : Wave) (f : Words σ → ℂ) (T : Hull σ ℓ) (k : ℤ) :
    lift σ ℓ χ f ((flow σ ℓ).act (boundary σ ℓ T k) T) =
      f (shift σ.img k (readWord σ ℓ T)) := by
  have e := at_boundary σ ℓ T k
  unfold record at e
  obtain ⟨h,z⟩ := Prod.mk.inj e
  rw [lift,h,z,neg_zero,phase_zero,one_mul]

theorem step_read (χ : Wave) (f : Words σ → ℂ) (T : Hull σ ℓ) (t : ℝ) :
    lift σ ℓ χ f ((flow σ ℓ).act t T) =
      phaseAt χ (t - boundary σ ℓ T (owner σ ℓ T t)) *
        f (shift σ.img (owner σ ℓ T t) (readWord σ ℓ T)) := by
  have e := cut_eq σ ℓ T t
  unfold record cut at e
  obtain ⟨h,z⟩ := Prod.mk.inj e
  rw [lift,h,z,neg_sub]

theorem return_iff (χ : Wave) (f : Words σ → ℂ) :
    PhysicalMode σ ℓ χ (lift σ ℓ χ f) ↔ ReturnMode σ ℓ χ f := by
  constructor
  · intro law T k
    have e := law T (boundary σ ℓ T k)
    rw [lift_at_boundary,lift,← mul_assoc,← phase_add,boundary,
      add_comm (start σ ℓ T),add_neg_cancel_right] at e
    exact e
  · intro law T t
    rw [step_read,law T,lift,← mul_assoc,← phase_add,boundary,
      sub_add_eq_sub_sub,sub_add_cancel,sub_eq_add_neg,phase_add,mul_assoc]

/-- A symbolic eigenfunction survives a change of clock precisely at
the phases which agree on its support at every actual cut. -/
theorem shared_phase (χ : Wave) (ρ : Tone) (f : Words σ → ℂ)
    (symbolic : ∀ u k, f (shift σ.img k u) = ρ (Multiplicative.ofAdd k) * f u) :
    PhysicalMode σ ℓ χ (lift σ ℓ χ f) ↔
      ∀ T : Hull σ ℓ, f (readWord σ ℓ T) ≠ 0 → ∀ k,
        ρ (Multiplicative.ofAdd k) = phaseAt χ (elapsed σ ℓ (readWord σ ℓ T) k) := by
  rw [return_iff]
  constructor
  · intro h T nz k
    exact mul_right_cancel₀ nz ((symbolic _ _).symm.trans (h T k))
  · intro h T k
    rw [symbolic]
    by_cases z : f (readWord σ ℓ T) = 0
    · rw [z,mul_zero,mul_zero]
    · rw [h T z k]

def sectionValue (g : Hull σ ℓ → ℂ) (u : Words σ) : ℂ := by
  classical
  exact if h : ∃ T : Hull σ ℓ, record σ ℓ T = (u,0) then g h.choose else 0

theorem physical_reconstruction (χ : Wave) (g : Hull σ ℓ → ℂ) (law : PhysicalMode σ ℓ χ g) :
    lift σ ℓ χ (sectionValue σ ℓ g) = g ∧ ReturnMode σ ℓ χ (sectionValue σ ℓ g) := by
  classical
  have e : lift σ ℓ χ (sectionValue σ ℓ g) = g := by
    funext T
    let B := (flow σ ℓ).act (start σ ℓ T) T
    have hit : record σ ℓ B = (readWord σ ℓ T,0) := by
      have eq := at_boundary σ ℓ T 0
      have z : shift σ.img 0 (readWord σ ℓ T) = readWord σ ℓ T :=
        Subtype.ext (funext fun i => congrArg (readWord σ ℓ T).val (add_zero i))
      rw [boundary,elapsed,endpoint_zero,add_zero,z] at eq
      exact eq
    have h : ∃ S, record σ ℓ S = (readWord σ ℓ T,0) := ⟨B,hit⟩
    rw [lift,sectionValue,dif_pos h,record_injective σ ℓ (h.choose_spec.trans hit.symm)]
    unfold B
    rw [law,← mul_assoc,← phase_add,neg_add_cancel,phase_zero,one_mul]
  refine ⟨e,(return_iff σ ℓ χ _).mp ?_⟩
  rw [e]
  exact law

end
end Ravel.History

/-! ## Letters and ordered refinement -/

namespace Ravel.History
open MeasureTheory OriginalLegalWordSpace CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits Ravel.Suspension
open scoped Topology InnerProductSpace
noncomputable section

variable {n : ℕ} (σ : PisotSpec.Subst n) (ℓ : Fin n → ℝ)

/-- A symbolic mode extends exactly when the phase agrees at every
occurring letter in its support. No constant duration is required. -/
theorem letter_test (χ : Wave) (ρ : Tone) (f : Words σ → ℂ)
    (sym : ∀ u k, f (shift σ.img k u) = ρ (Multiplicative.ofAdd k) * f u) :
    PhysicalMode σ ℓ χ (lift σ ℓ χ f) ↔
      ∀ T : Hull σ ℓ, f (readWord σ ℓ T) ≠ 0 →
        ρ (Multiplicative.ofAdd 1) = phaseAt χ (ℓ ((readWord σ ℓ T).val 0)) := by
  rw [shared_phase σ ℓ χ ρ f sym]
  constructor
  · intro all T h
    have e := all T h 1
    have z : elapsed σ ℓ (readWord σ ℓ T) 1 = ℓ ((readWord σ ℓ T).val 0) := by
      change endpoint ℓ _ 0 (0+1) = _
      rw [endpoint_step,endpoint_zero,zero_add]
    rw [z] at e
    exact e
  · intro each T h
    let u := readWord σ ℓ T
    have letter (k : ℤ) : ρ (Multiplicative.ofAdd 1) = phaseAt χ (ℓ (u.val k)) := by
      let A := (flow σ ℓ).act (boundary σ ℓ T k) T
      have e : readWord σ ℓ A = shift σ.img k u := congrArg Prod.fst (at_boundary σ ℓ T k)
      have nz : f (readWord σ ℓ A) ≠ 0 := by
        rw [e,sym]
        exact mul_ne_zero ((Group.isUnit _).map ρ).ne_zero h
      have eq := each A nz
      rw [e] at eq
      exact eq.trans (congrArg (fun j => phaseAt χ (ℓ (u.val j))) (zero_add k))
    let P (k : ℤ) := ρ (Multiplicative.ofAdd k) = phaseAt χ (elapsed σ ℓ u k)
    have link (k : ℤ) : P (k+1) ↔ P k := by
      unfold P
      rw [show Multiplicative.ofAdd (k+1) = Multiplicative.ofAdd k * Multiplicative.ofAdd (1 : ℤ)
        from rfl,map_mul,letter,elapsed,endpoint_step,phase_add]
      exact mul_left_inj' (phase_ne χ _)
    intro k
    change P k
    induction k using Int.induction_on with
    | zero =>
      unfold P
      rw [elapsed,endpoint_zero,phase_zero]
      exact map_one ρ
    | succ i hi => exact (link _).mpr hi
    | pred i hi =>
      apply (link _).mp
      rw [sub_add_cancel]
      exact hi

open PisotSpec PisotSpec.Subst PisotSpec.IntrinsicTiling PisotSpec.OrderedSourceRefinement

def massAt (d : ℕ) (a : Fin n) := len ℓ (σ.iter d a)

theorem regroup (w : List (Fin n)) (d : ℕ) :
    len (massAt σ ℓ d) w = len ℓ (w.flatMap (σ.iter d)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change massAt σ ℓ d a + len (massAt σ ℓ d) w = _
    rw [ih,List.flatMap_cons]
    unfold massAt len
    rw [List.map_append,List.sum_append]

theorem mass_step (d : ℕ) (a : Fin n) :
    len (massAt σ ℓ d) (σ.img a) = massAt σ ℓ (d+1) a := by
  rw [regroup,massAt,Nat.add_comm d 1,σ.iter_add]
  simp only [iter,List.flatMap_singleton]

theorem prefix_weight (w : List (Fin n)) (s : Slot σ w) (d : ℕ) :
    len (massAt σ ℓ d) ((w.flatMap σ.img).take (place σ w s).val) =
      len (massAt σ ℓ (d+1)) (w.take s.1.val) +
      len (massAt σ ℓ d) ((σ.img (w.get s.1)).take s.2.val) := by
  rw [IntrinsicTiling.place,embed_prefix,len,List.map_append,List.sum_append]
  apply congrArg (· + len (massAt σ ℓ d) ((σ.img (w.get s.1)).take s.2.val))
  generalize w.take s.1.val = u
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
    exact congrArg (· + _) (mass_step σ ℓ d a)

def ledger (w : List (Fin n)) (d : ℕ) :=
  ((w.map (width σ d)).sum, len (massAt σ ℓ d) w, len (massAt σ (widths ℓ) d) w)

/-- Count, signed displacement and physical width at the identical
indexed child, before or after any number of further refinements. -/
theorem same_cut (w : List (Fin n)) (s : Slot σ w) (d : ℕ) :
    ledger σ ℓ ((w.flatMap σ.img).take (place σ w s).val) d =
      ledger σ ℓ (w.take s.1.val) (d+1) +
        ledger σ ℓ ((σ.img (w.get s.1)).take s.2.val) d :=
  Prod.ext (prefix_transport σ w s d)
    (Prod.ext (prefix_weight σ ℓ w s d) (prefix_weight σ (widths ℓ) w s d))

end
end Ravel.History

/-! ## The trap constructor’s finite integer data -/

namespace Ravel.History
open MeasureTheory OriginalLegalWordSpace CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits Ravel.Suspension
open scoped Topology InnerProductSpace
noncomputable section

open PisotSpec PisotSpec.Subst PisotSpec.IntrinsicTiling PisotSpec.OrderedSourceRefinement
open PisotSpec.AlgebraicOverlapCarrier PisotSpec.SourceChoiceCounting

variable {n : ℕ} (σ : Subst n) (s : Fin n → ℝ)

/-- Use the trap constructor's integral prefix coordinates, keeping one
coordinate per letter until the final evaluation. -/
def vector (d : ℕ) (a : Fin n) : ZCoord n := ab (σ.iter d a)

def weight (z : ZCoord n) := ∑ a, s a * (z a : ℝ)

def code (d : ℕ) (w : List (Fin n)) : ZCoord n :=
  prefixZ (vector σ d) w w.length

theorem code_eq (d : ℕ) (w : List (Fin n)) :
    code σ d w = ab (w.flatMap (σ.iter d)) := by
  rw [code,prefixZ,List.take_length]
  induction w with
  | nil => exact ab_nil.symm
  | cons a w ih => rw [List.map_cons,List.sum_cons,ih,List.flatMap_cons,ab_append]; rfl

theorem code_zero (w : List (Fin n)) : code σ 0 w = ab w := by
  rw [code_eq]
  simp only [Subst.iter,List.flatMap_singleton']

theorem evaluate (d : ℕ) (w : List (Fin n)) :
    weight s (code σ d w) = len (massAt σ s d) w := by
  rw [regroup,code_eq,weight,len,sum_map_eq_ab]

theorem code_length (d : ℕ) (w : List (Fin n)) :
    ∑ i, code σ d w i = ((w.map (width σ d)).sum : ℤ) := by
  rw [code_eq,SingularTiling.sum_ab,List.length_flatMap]
  rfl

theorem read_all (d : ℕ) (w : List (Fin n)) :
    ledger σ s w d = ((∑ i, code σ d w i).toNat,weight s (code σ d w),
      weight (widths s) (code σ d w)) := by
  rw [code_length,Int.toNat_natCast,evaluate,evaluate]
  rfl

theorem cut_code (d : ℕ) (w : List (Fin n)) (j : Slot σ w) :
    code σ d ((w.flatMap σ.img).take (IntrinsicTiling.place σ w j).val) =
      code σ (d+1) (w.take j.1.val) + code σ d ((σ.img (w.get j.1)).take j.2.val) := by
  rw [IntrinsicTiling.place,embed_prefix,code_eq,List.flatMap_append,ab_append,code_eq,code_eq]
  apply congrArg (· + _)
  generalize w.take j.1.val = u
  rw [List.flatMap_assoc]
  have eq : (fun a => (σ.img a).flatMap (σ.iter d)) = σ.iter (d+1) := by
    funext a
    rw [Nat.add_comm d 1,σ.iter_add]
    simp only [Subst.iter,List.flatMap_singleton]
  rw [eq]

theorem next_letter (w : List (Fin n)) (j : ℕ) (hj : j < w.length) :
    code σ 0 (w.take (j+1)) - code σ 0 (w.take j) = Pi.single w[j] 1 := by
  rw [code_zero,code_zero,List.take_succ_eq_append_getElem hj,ab_append,ab_cons,ab_nil,
    add_zero,add_sub_cancel_left]

theorem read_separates (z y : ZCoord n) : (∀ a, weight a z = weight a y) ↔ z = y := by
  constructor
  · intro eq
    funext i
    have h := eq (Pi.single i 1)
    simp only [weight,Pi.single_apply,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',
      Finset.mem_univ,if_true] at h
    exact Int.cast_injective (α := ℝ) h
  · rintro rfl a
    rfl

variable {B : Type} [Fintype B] (word : B → List (Fin n))

/-- One source choice controls all letters at all depths. The union ranges
over choices only once per candidate, before selecting any physical lengths. -/
def blindDigits (d : ℕ) : Finset (ZCoord n) :=
  Finset.univ.biUnion fun x : Source (Fin n) B =>
    digits (SubstGraph.substOf word x).img (vector (SubstGraph.substOf word x) d)

theorem prefix_code (w : List (Fin n)) (d j : ℕ) :
    prefixZ (vector σ d) w j = code σ d (w.take j) := by
  rw [code,prefixZ,prefixZ,List.take_length]

theorem blind_pair (x : Source (Fin n) B) (a b : Fin n) (d i j : ℕ)
    (hi : i ≤ (word (x a)).length) (hj : j ≤ (word (x b)).length) :
    let τ := SubstGraph.substOf word x
    let u := (word (x a)).take i
    let v := (word (x b)).take j
    ∃ z ∈ blindDigits word d, z = code τ d v - code τ d u ∧
      ∀ r : Fin n → ℝ, weight r z = len (massAt τ r d) v - len (massAt τ r d) u := by
  intro τ u v
  refine ⟨code τ d v - code τ d u,?_,rfl,?_⟩
  · apply Finset.mem_biUnion.mpr
    refine ⟨x,Finset.mem_univ _,?_⟩
    have hit := digit_mem τ.img (vector τ d) a b i j hi hj
    rw [prefix_code,prefix_code] at hit
    exact hit
  · intro r
    rw [← evaluate,← evaluate]
    simp only [weight,Pi.sub_apply,Int.cast_sub,mul_sub,Finset.sum_sub_distrib]

omit [Fintype B] in
theorem prefix_exact (x : Source (Fin n) B) (a₀ : Fin n) (d : ℕ) (z : ZCoord n) :
    let τ := SubstGraph.substOf word x
    z ∈ prefixes τ.img (vector τ d) ↔
      ∃ a i, i ≤ (word (x a)).length ∧ z = code τ d ((word (x a)).take i) := by
  classical
  intro τ
  constructor
  · intro mem
    rcases Finset.mem_insert.mp mem with eq | other
    · exact ⟨a₀,0,Nat.zero_le _,eq.trans (by rw [List.take_zero,code_eq,List.flatMap_nil,ab_nil])⟩
    obtain ⟨a,_,hit⟩ := Finset.mem_biUnion.mp other
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hit
    exact ⟨a,i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),eq.symm.trans (prefix_code τ _ d i)⟩
  · rintro ⟨a,i,hi,rfl⟩
    rw [← prefix_code]
    exact prefix_mem τ.img _ a i hi

/-- Equality of the blind palette with the set of possible paired readings,
with both sides and all refinements using one and the same source. -/
theorem blind_exact (a₀ : Fin n) (d : ℕ) (z : ZCoord n) :
    z ∈ blindDigits word d ↔
    ∃ (x : Source (Fin n) B) (a b : Fin n) (i j : ℕ),
      i ≤ (word (x a)).length ∧ j ≤ (word (x b)).length ∧
      ∀ r : Fin n → ℝ, weight r z =
        len (massAt (SubstGraph.substOf word x) r d) ((word (x b)).take j) -
        len (massAt (SubstGraph.substOf word x) r d) ((word (x a)).take i) := by
  classical
  constructor
  · intro hz
    obtain ⟨x,_,mem⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨u,hu,vv⟩ := Finset.mem_biUnion.mp mem
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp vv
    obtain ⟨a,i,hi,rfl⟩ := (prefix_exact word x a₀ d u).mp hu
    obtain ⟨b,j,hj,rfl⟩ := (prefix_exact word x a₀ d v).mp hv
    obtain ⟨_,_,e,h⟩ := blind_pair word x a b d i j hi hj
    exact ⟨x,a,b,i,j,hi,hj,e ▸ h⟩
  · rintro ⟨x,a,b,i,j,hi,hj,h⟩
    obtain ⟨y,m,_,read⟩ := blind_pair word x a b d i j hi hj
    have eq := (read_separates z y).mp (fun r => (h r).trans (read r).symm)
    exact eq.symm ▸ m

/-- The finite signed integral length differences, obtained without a search
over possible real durations. -/
def integralValues (r : Fin n → ℤ) (d : ℕ) : Finset ℤ :=
  (blindDigits word d).image fun z => ∑ a, r a * z a

theorem integral_exact (a₀ : Fin n) (r : Fin n → ℤ) (d : ℕ) (m : ℤ) :
    m ∈ integralValues word r d ↔
    ∃ (x : Source (Fin n) B) (a b : Fin n) (i j : ℕ),
      i ≤ (word (x a)).length ∧ j ≤ (word (x b)).length ∧
      let τ := SubstGraph.substOf word x
      (m : ℝ) =
        len (massAt τ (fun t => r t) d) ((word (x b)).take j) -
        len (massAt τ (fun t => r t) d) ((word (x a)).take i) := by
  have cast (z : ZCoord n) : ((∑ a, r a * z a : ℤ) : ℝ) = weight (fun a => r a) z := by
    rw [Int.cast_sum]
    simp only [Int.cast_mul,weight]
  constructor
  · intro hm
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨x,a,b,i,j,hi,hj,h⟩ := (blind_exact word a₀ d z).mp hz
    exact ⟨x,a,b,i,j,hi,hj,(cast z).trans (h _)⟩
  · rintro ⟨x,a,b,i,j,hi,hj,h⟩
    obtain ⟨z,hz,_,e⟩ := blind_pair word x a b d i j hi hj
    exact Finset.mem_image.mpr ⟨z,hz,Int.cast_injective (α := ℝ)
      ((cast z).trans ((e _).trans h.symm))⟩

end
end Ravel.History

/-! ## Length sets before selecting a source -/

namespace Ravel.History
open MeasureTheory OriginalLegalWordSpace CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits Ravel.Suspension
open scoped Topology InnerProductSpace
noncomputable section

open PisotSpec PisotSpec.Subst PisotSpec.AlgebraicOverlapCarrier
variable {n m : ℕ} (P : Finset (ZCoord m)) (q : Fin n → ℕ)
  (A : ZCoord m →+ ZCoord m)

abbrev Images (q : Fin n → ℕ) := (a : Fin n) → Fin (q a) → Fin n

def sourceOf (x : Images q) : Subst n := ⟨fun a => List.ofFn (x a)⟩

def fits (L : Fin n → ZCoord m) (x : Images q) : Prop :=
  ∀ a, (((sourceOf q x).img a).map L).sum = A (L a)

instance fitsDec (L : Fin n → ZCoord m) (x : Images q) : Decidable (fits q A L x) := by
  unfold fits
  infer_instance

/-- Enumerate from the palette, image arities and additive expansion alone.
The word and the length assignment are chosen jointly. -/
def assemblies : Finset ((Fin n → ZCoord m) × Images q) :=
  ((Fintype.piFinset fun _ : Fin n => P) ×ˢ Finset.univ).filter fun p => fits q A p.1 p.2

def lengthSets : Finset (Finset (ZCoord m)) :=
  (assemblies P q A).image fun p => Finset.univ.image p.1

theorem propagate (L : Fin n → ZCoord m) (x : Images q) (h : fits q A L x)
    (w : List (Fin n)) :
    ((w.flatMap (sourceOf q x).img).map L).sum = A (w.map L).sum := by
  induction w with
  | nil => rw [List.flatMap_nil,List.map_nil,List.sum_nil,map_zero]
  | cons a w ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,h a,ih,
      List.map_cons,List.sum_cons,map_add]

theorem assembly_exact (L : Fin n → ZCoord m) (x : Images q) :
    (L,x) ∈ assemblies P q A ↔ (∀ a, L a ∈ P) ∧
      ∀ d a, (((sourceOf q x).iter d a).map L).sum = A^[d] (L a) := by
  simp only [assemblies,Finset.mem_filter,Finset.mem_product,Fintype.mem_piFinset,
    Finset.mem_univ,and_true]
  constructor
  · rintro ⟨mem,h⟩
    refine ⟨mem,?_⟩
    intro d a
    induction d with
    | zero => rw [Subst.iter,List.map_singleton,List.sum_singleton,Function.iterate_zero_apply]
    | succ d ih =>
      rw [Subst.iter,propagate q A L x h,ih,Function.iterate_succ_apply']
  · rintro ⟨mem,h⟩
    refine ⟨mem,?_⟩
    intro a
    have e := h 1 a
    rw [Subst.iter,Subst.iter,List.flatMap_singleton,Function.iterate_one] at e
    exact e

theorem lengths_exact (S : Finset (ZCoord m)) :
    S ∈ lengthSets P q A ↔ ∃ (L : Fin n → ZCoord m) (σ : Subst n),
      Finset.univ.image L = S ∧ (∀ a, L a ∈ P) ∧ (∀ a, (σ.img a).length = q a) ∧
      ∀ d a, ((σ.iter d a).map L).sum = A^[d] (L a) := by
  constructor
  · intro mem
    obtain ⟨⟨L,x⟩,hit,eq⟩ := Finset.mem_image.mp mem
    obtain ⟨hp,h⟩ := (assembly_exact P q A L x).mp hit
    exact ⟨L,sourceOf q x,eq,hp,fun a => List.length_ofFn,h⟩
  · rintro ⟨L,σ,eq,hp,hq,h⟩
    let x : Images q := fun a i => (σ.img a).get (Fin.cast (hq a).symm i)
    have same : sourceOf q x = σ := by
      have e (a : Fin n) (w : List (Fin n)) (hw : w.length = q a) :
          List.ofFn (fun i : Fin (q a) => w.get (Fin.cast hw.symm i)) = w := by
        generalize q a = k at hw ⊢
        subst k
        exact List.ofFn_get w
      exact congrArg Subst.mk (funext fun a => e a (σ.img a) (hq a))
    refine Finset.mem_image.mpr ⟨(L,x),(assembly_exact P q A L x).mpr ⟨hp,?_⟩,eq⟩
    rw [same]
    exact h

theorem assembly_prefix (L : Fin n → ZCoord m) (x : Images q)
    (hit : (L,x) ∈ assemblies P q A) (w : List (Fin n)) (j d : ℕ) :
    prefixZ (fun a => ((((sourceOf q x).iter d a).map L).sum)) w j =
      A^[d] (prefixZ L w j) := by
  have h := ((assembly_exact P q A L x).mp hit).2
  rw [prefixZ,prefixZ]
  simp only [h]
  generalize w.take j = v
  induction v with
  | nil =>
    rw [List.map_nil,List.map_nil,List.sum_nil]
    exact (Function.iterate_fixed (map_zero A) d).symm
  | cons a v ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih]
    have add (u v : ZCoord m) (k : ℕ) : A^[k] (u + v) = A^[k] u + A^[k] v := by
      induction k with
      | zero => rfl
      | succ k prev =>
        simp only [Function.iterate_succ_apply',prev,map_add]
    exact (add _ _ d).symm

open Foundations.FiniteAdelicCarrier.Executable

theorem beta_add (c u v : ZCoord m) : betaZ c (u+v) = betaZ c u + betaZ c v := by
  have e : nativeState (betaZ c (u+v)) = nativeState (betaZ c u + betaZ c v) := by
    rw [nativeState_betaZ,nativeState_add,nativeState_add,nativeState_betaZ,
      nativeState_betaZ,rationalBetaMul_add]
  funext i
  have ei := congrFun e i
  rw [nativeState_apply,nativeState_apply] at ei
  exact Int.cast_injective (α := ℚ) ei

def expansion (c : ZCoord m) : ZCoord m →+ ZCoord m where
  toFun := betaZ c
  map_add' := beta_add c
  map_zero' := by
    have e := beta_add c 0 0
    rw [zero_add] at e
    exact add_left_cancel ((add_zero _).trans e).symm

/-- Every set of lengths admitted in the constructor's integer box, with
no input substitution or incidence matrix. -/
theorem box_lengths (c : ZCoord m) (R : ℤ) (S : Finset (ZCoord m)) :
    S ∈ lengthSets (coefficientBox R) q (expansion c) ↔
      ∃ (L : Fin n → ZCoord m) (σ : Subst n), Finset.univ.image L = S ∧
      (∀ a i, L a i ∈ Finset.Icc (-R) R) ∧ (∀ a, (σ.img a).length = q a) ∧
      ∀ d a, ((σ.iter d a).map L).sum = (betaZ c)^[d] (L a) := by
  rw [lengths_exact]
  simp only [coefficientBox,Fintype.mem_piFinset]
  rfl

theorem assembly_read (L : Fin n → ZCoord m) (x : Images q)
    (hit : (L,x) ∈ assemblies P q A) (w : List (Fin n)) (j d : ℕ) (t : ℝ) :
    weight (fun a => realValue (L a) t) (code (sourceOf q x) d (w.take j)) =
      realValue (A^[d] (prefixZ L w j)) t := by
  rw [← assembly_prefix P q A L x hit w j d,evaluate]
  rw [realValue_prefix]
  have eq (v : List (Fin n)) :
      realValue (v.map L).sum t = len (fun a => realValue (L a) t) v := by
    induction v with
    | nil => simp only [List.map_nil,List.sum_nil,realValue,Pi.zero_apply,Int.cast_zero,
        zero_mul,Finset.sum_const_zero,len]
    | cons a v ih =>
      rw [List.map_cons,List.sum_cons,realValue_add,ih,len,len,List.map_cons,List.sum_cons]
  simp only [eq,Subst.pos,len]
  rfl

end
end Ravel.History

/-! ## The discrete component of an observation -/

namespace Ravel.History
open MeasureTheory OriginalLegalWordSpace CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits Ravel.Suspension
open scoped Topology InnerProductSpace
noncomputable section

variable {Y : Type*} [MeasurableSpace Y] {G : Type*} [CommGroup G]
    (μ : Measure Y) (P : SpectralProfile G (Lp ℂ 2 μ))
    (R : G → Y → ℂ) (f : Lp ℂ 2 μ)

/-- A finite set of actual return readings at every precision. -/
def Returns : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S : Set G, S.Finite ∧ ∀ t, ∃ s ∈ S,
    ∫ x, ‖R t x - R s x‖ ^ 2 ∂μ < ε ^ 2

theorem energy_of_reading (eq : ∀ t, ⇑(P.action t f) =ᵐ[μ] R t) (t s : G) :
    ∫ x, ‖R t x - R s x‖ ^ 2 ∂μ = ‖P.action t f - P.action s f‖ ^ 2 := by
  let d := P.action t f - P.action s f
  have e := @inner_self_eq_norm_sq_to_K ℂ (Lp ℂ 2 μ) _ _ _ d
  rw [L2.inner_def] at e
  have h : (∫ x, inner ℂ (d x) (d x) ∂μ) =
      ∫ x, ((‖R t x - R s x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (P.action t f) (P.action s f),eq t,eq s] with x hx a b
    dsimp only [d]
    rw [hx,Pi.sub_apply,a,b,inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h,integral_complex_ofReal] at e
  apply Complex.ofReal_injective
  exact e.trans (by norm_cast)

theorem returns_iff (eq : ∀ t, ⇑(P.action t f) =ᵐ[μ] R t) :
    Returns μ R ↔ AP P f := by
  constructor
  · intro h
    apply by_net
    intro ε pos
    obtain ⟨S,fin,hit⟩ := h ε pos
    refine ⟨(fun t => P.action t f) '' S,fin.image _,fun t => ?_⟩
    obtain ⟨s,hs,d⟩ := hit t
    rw [energy_of_reading μ P R f eq] at d
    exact ⟨_,⟨s,hs,rfl⟩,lt_of_not_ge fun le => d.not_ge (pow_le_pow_left₀ pos.le le 2)⟩
  · intro h ε pos
    obtain ⟨S,fin,hit⟩ := finite_net _ h ε pos
    refine ⟨S,fin,fun t => ?_⟩
    obtain ⟨s,hs,d⟩ := hit t
    refine ⟨s,hs,?_⟩
    rw [energy_of_reading μ P R f eq]
    exact pow_lt_pow_left₀ d (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)

theorem full_iff (read : Lp ℂ 2 μ → G → Y → ℂ)
    (law : ∀ v t, ⇑(P.action t v) =ᵐ[μ] read v t) :
    PureDiscreteSpectra P ↔ ∀ v, Returns μ (read v) := by
  constructor
  · intro pure v
    exact (returns_iff μ P _ v (law v)).mpr (pure_ap P pure v)
  · intro all
    apply pureDiscrete_of_compact_orbits
    intro v
    exact subset_closure (Submodule.subset_span ((returns_iff μ P _ v (law v)).mp (all v)))

/-- Use almost-everywhere equality separately at each time. -/
theorem phase_iff (eq : ∀ t, ⇑(P.action t f) =ᵐ[μ] R t) (χ : G →* ℂ) :
    (∀ t, P.action t f = χ t • f) ↔ ∀ t, ∀ᵐ x ∂μ, R t x = χ t * f x := by
  constructor
  · intro h t
    have e := eq t
    rw [h] at e
    exact e.symm.trans (Lp.coeFn_smul _ _)
  · intro h t
    have ht : R t =ᵐ[μ] (χ t • ⇑f) := h t
    exact Lp.ext ((eq t).trans (ht.trans (Lp.coeFn_smul _ _).symm))

/-- Closed span of the actual eigenvectors. -/
def discreteSpace := (Submodule.span ℂ {v | P.IsEigenfunction v}).topologicalClosure

theorem other_invariant (t : G) (v : Lp ℂ 2 μ)
    (hv : v ∈ (discreteSpace μ P)ᗮ) : P.action t v ∈ (discreteSpace μ P)ᗮ := by
  rw [Submodule.mem_orthogonal'] at hv ⊢
  intro y hy
  rw [show inner ℂ (P.action t v) y = inner ℂ v (U P t⁻¹ y) from U_adjoint P t v y]
  apply hv
  have m : Set.MapsTo (U P t⁻¹) (Submodule.span ℂ {v | P.IsEigenfunction v} : Set (Lp ℂ 2 μ))
      (Submodule.span ℂ {v | P.IsEigenfunction v} : Set (Lp ℂ 2 μ)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨_,χ,_,e⟩ := id hx
      change P.action t⁻¹ x ∈ _
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
    | smul a x _ b => rw [map_smul]; exact Submodule.smul_mem _ a b
  exact m.closure (U P t⁻¹).continuous hy

def residual : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (discreteSpace μ P)ᗮ.starProjection

theorem residual_moves (t : G) (v : Lp ℂ 2 μ) :
    residual μ P (P.action t v) = P.action t (residual μ P v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (other_invariant μ P t _ (Submodule.starProjection_apply_mem _ v)) ?_
  intro w hw
  have e : P.action t v - P.action t (residual μ P v) = U P t (v - residual μ P v) := by
    rw [map_sub]; rfl
  rw [e,U_adjoint]
  exact Submodule.starProjection_inner_eq_zero v _ (other_invariant μ P t⁻¹ w hw)

theorem no_residual_return {x : Lp ℂ 2 μ} (other : x ∈ (discreteSpace μ P)ᗮ) (bounded : AP P x) :
    x = 0 := by
  by_contra nz
  obtain ⟨y,hy,eig⟩ := eigenfunction_of_orbit P (discreteSpace μ P)ᗮ
    (Submodule.isClosed_orthogonal _) (other_invariant μ P) other nz bounded
  have mem : y ∈ discreteSpace μ P :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span eig)
  exact eig.1 (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal mem hy))

theorem residual_zero (eq : ∀ t, ⇑(P.action t f) =ᵐ[μ] R t) (live : Returns μ R) :
    residual μ P f = 0 := by
  have bounded := (returns_iff μ P R f eq).mp live
  have h := bounded.image (residual μ P).uniformContinuous
  rw [← Set.range_comp] at h
  have e : (residual μ P ∘ (fun t => P.action t f)) = fun t => P.action t (residual μ P f) :=
    funext (fun t => residual_moves μ P t f)
  rw [e] at h
  exact no_residual_return μ P (Submodule.starProjection_apply_mem _ _) h

theorem survival_iff (eq : ∀ t, ⇑(P.action t f) =ᵐ[μ] R t) :
    Returns μ R ↔ f ∈ discreteSpace μ P := by
  have closed : IsClosed (discreteSpace μ P : Set (Lp ℂ 2 μ)) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace (discreteSpace μ P) := closed.completeSpace_coe
  constructor
  · intro live
    have e := residual_zero μ P R f eq live
    rw [residual,Submodule.starProjection_orthogonal_val,sub_eq_zero] at e
    exact Submodule.starProjection_eq_self_iff.mp e.symm
  · intro mem
    exact (returns_iff μ P R f eq).mpr (ap_of_mem P f mem)

theorem split_observable (t : G) :
    f - residual μ P f ∈ discreteSpace μ P ∧
    residual μ P f ∈ (discreteSpace μ P)ᗮ ∧
    f = (f - residual μ P f) + residual μ P f ∧
    residual μ P (P.action t f) = P.action t (residual μ P f) ∧
    (AP P (residual μ P f) → residual μ P f = 0) := by
  have closed : IsClosed (discreteSpace μ P : Set (Lp ℂ 2 μ)) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace (discreteSpace μ P) := closed.completeSpace_coe
  have other : residual μ P f ∈ (discreteSpace μ P)ᗮ := Submodule.starProjection_apply_mem _ _
  refine ⟨?_,other,(sub_add_cancel _ _).symm,residual_moves μ P t f,no_residual_return μ P other⟩
  rw [residual,Submodule.starProjection_orthogonal_val,sub_sub_cancel]
  exact Submodule.starProjection_apply_mem _ _

end
end Ravel.History

/-! ## The two measured spectra -/

namespace Ravel.History
open MeasureTheory OriginalLegalWordSpace CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits Ravel.Suspension
open scoped Topology InnerProductSpace
noncomputable section

variable {n : ℕ} (σ : PisotSpec.Subst n) (ℓ : Fin n → ℝ)

/-- Only records of actual tilings are evaluated. -/
def readout (f : Hull σ ℓ → ℂ) (p : Words σ × ℝ) : ℂ := by
  classical
  exact if h : ∃ T, record σ ℓ T = p then f h.choose else 0

theorem read_cut (f : Hull σ ℓ → ℂ) (T : Hull σ ℓ) (t : ℝ) :
    readout σ ℓ f (cut σ ℓ T t) = f ((flow σ ℓ).act t T) := by
  classical
  have hit : ∃ U, record σ ℓ U = cut σ ℓ T t := ⟨_,cut_eq σ ℓ T t⟩
  rw [readout,dif_pos hit,record_injective σ ℓ (hit.choose_spec.trans (cut_eq σ ℓ T t).symm)]

/-- The two evaluations read the same letter at the index selected
by the physical endpoints. This holds for arbitrary observation functions. -/
theorem same_history (T : Hull σ ℓ) (t : ℝ) (f : Words σ → ℂ) :
    f (readWord σ ℓ ((flow σ ℓ).act t T)) =
      f (shift σ.img (owner σ ℓ T t) (readWord σ ℓ T)) :=
  congrArg f (congrArg Prod.fst (cut_eq σ ℓ T t))

def physicalRead (μ : Measure (Hull σ ℓ)) (f : Lp ℂ 2 μ) (t : Multiplicative ℝ) (T : Hull σ ℓ) :=
  readout σ ℓ f (cut σ ℓ T t.toAdd)

def symbolicRead (ν : Measure (Words σ)) (f : Lp ℂ 2 ν) (k : Multiplicative ℤ) (u : Words σ) :=
  f (shift σ.img k.toAdd u)

variable (μ : Measure (Hull σ ℓ)) (inv : ∀ t, MeasurePreserving ((flow σ ℓ).act t) μ μ)
    (ν : Measure (Words σ)) (keep : ∀ k, MeasurePreserving (shift σ.img k) ν ν)

theorem physical_action (f : Lp ℂ 2 μ) (t : Multiplicative ℝ) :
    ⇑((flowProfile (flow σ ℓ) μ inv).action t f) =ᵐ[μ] physicalRead σ ℓ μ f t := by
  have eq : physicalRead σ ℓ μ f t = f ∘ (flow σ ℓ).act t.toAdd :=
    funext fun T => read_cut σ ℓ f T t.toAdd
  rw [eq]
  exact Lp.coeFn_compMeasurePreserving _ _

theorem symbolic_action (f : Lp ℂ 2 ν) (k : Multiplicative ℤ) :
    ⇑((shiftRep σ ν keep).action k f) =ᵐ[ν] symbolicRead σ ν f k :=
  Lp.coeFn_compMeasurePreserving f (keep k.toAdd)

/-- Exact tests for each proposed character of the two actions. -/
theorem phase_pair (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) (χ : Wave) (ρ : Tone) :
    ((∀ t, (flowProfile (flow σ ℓ) μ inv).action t f = χ t • f) ↔
      ∀ t, ∀ᵐ T ∂μ, physicalRead σ ℓ μ f t T = χ t * f T) ∧
    ((∀ k, (shiftRep σ ν keep).action k g = ρ k • g) ↔
      ∀ k, ∀ᵐ u ∂ν, symbolicRead σ ν g k u = ρ k * g u) :=
  ⟨phase_iff μ _ _ f (physical_action σ ℓ μ inv f) χ,
    phase_iff ν _ _ g (symbolic_action σ ν keep g) ρ⟩

/-- Per-observable discrete spectral content, including when one or both
actions also have a nonzero orthogonal component. -/
theorem discrete_pair (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    (f ∈ discreteSpace μ (flowProfile (flow σ ℓ) μ inv) ↔
      Returns μ (physicalRead σ ℓ μ f)) ∧
    (g ∈ discreteSpace ν (shiftRep σ ν keep) ↔ Returns ν (symbolicRead σ ν g)) :=
  ⟨(survival_iff μ _ _ f (physical_action σ ℓ μ inv f)).symm,
    (survival_iff ν _ _ g (symbolic_action σ ν keep g)).symm⟩

/-- The full two-spectrum statement. No chosen clock rate, matrix condition,
or bound on accumulated discrepancies occurs in either test. -/
theorem spectra :
    (FlowSpectrum σ ℓ ↔
      ∀ (m : Measure (Hull σ ℓ)), IsProbabilityMeasure m →
        (∀ t, MeasurePreserving ((flow σ ℓ).act t) m m) →
        ∀ f, Returns m (physicalRead σ ℓ m f)) ∧
    (SymbolSpectrum σ ↔
      ∀ (m : Measure (Words σ)), IsProbabilityMeasure m →
        (∀ k, MeasurePreserving (shift σ.img k) m m) →
        ∀ f, Returns m (symbolicRead σ m f)) := by
  constructor
  · constructor
    · intro h m prob a
      exact (full_iff m _ _ (physical_action σ ℓ m a)).mp (h m a)
    · intro h m prob a
      exact (full_iff m _ _ (physical_action σ ℓ m a)).mpr (h m prob a)
  · constructor
    · intro h m prob a
      exact (full_iff m _ _ (symbolic_action σ m a)).mp (h m a)
    · intro h m prob a
      exact (full_iff m _ _ (symbolic_action σ m a)).mpr (h m prob a)

end
end Ravel.History

/-! ## Both clocks from one integral displacement -/

namespace Ravel.History
open MeasureTheory OriginalLegalWordSpace CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits Ravel.Suspension
open scoped Topology InnerProductSpace
noncomputable section

open PisotSpec PisotSpec.Subst PisotSpec.AlgebraicOverlapCarrier
variable {n : ℕ} (σ : Subst n) (s : Fin n → ℝ)

/-- Signed traversal of the very same prefix vectors, in either direction. -/
def displacement (u : Words σ) (k : ℤ) : ZCoord n :=
  if 0 ≤ k then code σ 0 (block u.val 0 k.toNat)
  else -code σ 0 (block (shift σ.img k u).val 0 (-k).toNat)

theorem index_code (u : Words σ) (k : ℤ) :
    ∑ a, displacement σ u k a = k := by
  unfold displacement
  split
  · next h => rw [code_zero,SingularTiling.sum_ab,block_length,Int.toNat_of_nonneg h]
  · next h =>
      simp only [Pi.neg_apply,Finset.sum_neg_distrib,code_zero,SingularTiling.sum_ab,
        block_length,Int.toNat_of_nonneg (neg_nonneg.mpr (le_of_not_ge h)),neg_neg]

theorem elapsed_code (u : Words σ) (k : ℤ) :
    elapsed σ s u k = weight s (displacement σ u k) := by
  have pos (v : Words σ) (j : ℤ) (h : 0 ≤ j) :
      elapsed σ s v j = weight s (code σ 0 (block v.val 0 j.toNat)) := by
    have e := elapsed_block σ s v j.toNat
    rw [Int.toNat_of_nonneg h,len,sum_map_eq_ab] at e
    rw [weight,code_zero]
    exact e
  unfold displacement
  split
  · next h => exact pos u k h
  · next h =>
      have e := elapsed_add σ s u (-k) k
      rw [neg_add_cancel,show elapsed σ s u 0 = 0 from endpoint_zero _ _ _,
        pos _ (-k) (neg_nonneg.mpr (le_of_not_ge h))] at e
      simp only [weight,Pi.neg_apply,Int.cast_neg,mul_neg,Finset.sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_right e.symm

theorem displacement_add (u : Words σ) (i k : ℤ) :
    displacement σ u (i+k) =
      displacement σ (shift σ.img k u) i + displacement σ u k := by
  apply (read_separates _ _).mp
  intro r
  rw [← elapsed_code,elapsed_add,elapsed_code,elapsed_code]
  simp only [weight,Pi.add_apply,Int.cast_add,mul_add,Finset.sum_add_distrib]

theorem clock_reading (T : Hull σ (widths s)) (t : ℝ) :
    let u := readWord σ (widths s) T
    let k := owner σ (widths s) T t
    let z := displacement σ u k
    (∑ a, z a) = k ∧ elapsed σ s u k = weight s z ∧
      record σ (widths s) ((flow σ (widths s)).act t T) =
        (shift σ.img k u, start σ (widths s) T + weight (widths s) z - t) := by
  refine ⟨index_code σ _ _,elapsed_code σ s _ _,?_⟩
  rw [cut_eq,cut,boundary,elapsed_code]

theorem active_letters (χ : Wave) (ρ : Tone) (f : Words σ → ℂ)
    (sym : ∀ u k, f (shift σ.img k u) = ρ (Multiplicative.ofAdd k) * f u) :
    PhysicalMode σ (widths s) χ (lift σ (widths s) χ f) ↔
      ∀ a : Fin n, (∃ T : Hull σ (widths s), f (readWord σ (widths s) T) ≠ 0 ∧
        (readWord σ (widths s) T).val 0 = a) →
          ρ (Multiplicative.ofAdd 1) = phaseAt χ |s a| := by
  rw [letter_test σ (widths s) χ ρ f sym]
  constructor
  · rintro h a ⟨T,hT,rfl⟩
    exact h T hT
  · intro h T hT
    exact h _ ⟨T,hT,rfl⟩

end
end Ravel.History

/-! ## Native mass from the same indexed child cuts -/

namespace Ravel.History
open MeasureTheory OriginalLegalWordSpace CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits Ravel.Suspension
open scoped Topology InnerProductSpace
noncomputable section

open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open PairedOccurrenceEnumeration LevelCarrier LevelCarrier.PacketTree
open PisotSpec.BalanceRigidity
variable {L V : Type*} [DecidableEq L] [Fintype V] [DecidableEq V]
  (C : CompletePacket L V ℝ)

def roots := Finset.univ.filter fun v => C.coincidence v = false

theorem root_iff (v : V) : v ∈ roots C ↔ C.coincidence v = false :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

def history := stationary C (roots C) (fun v h => (root_iff C v).mp h)

/-- The root population consists of every unmatched node. Multiplicities
come from the complete lists of indexed children. -/
theorem all_levels :
    (∀ d, ((history C).geometry.capacity d).det = 0) ↔ C.HasClosedNCClass := by
  rw [history,(stationary_carrier C _ _).1]
  constructor
  · rintro ⟨S,cl,i,_,hi⟩
    refine ⟨Finset.univ.filter fun v : C.NC => v.val ∈ S,
      ⟨⟨i,(cl i hi).1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩,?_⟩
    intro k hk e he
    have h := (cl _ (Finset.mem_filter.mp hk).2).2 (C.target k.val e.1)
      ((C.count_positive_iff_child _ _).mpr ⟨e,he,rfl⟩).ne'
    exact ⟨⟨_,(cl _ h).1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  · rintro ⟨S,⟨i,hi⟩,cl⟩
    refine ⟨S.image Subtype.val,?_,i.val,(root_iff C _).mpr i.property,Finset.mem_image_of_mem _ hi⟩
    intro v hv
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
    refine ⟨k.property,?_⟩
    intro j hj
    obtain ⟨e,he,eq⟩ := (C.count_positive_iff_child _ _).mp (Nat.pos_of_ne_zero hj)
    obtain ⟨u,hu,t⟩ := cl _ hk e he
    exact Finset.mem_image.mpr ⟨u,hu,t.symm.trans eq⟩

def Moving : Prop :=
  ∃ k i : C.NC, ∃ e ∈ C.children k.val, C.target k.val e.1 = i.val ∧
    separation (C.state i.val) ≠ separation (C.state k.val)

theorem motion : Moving C ↔ velocity C ≠ 0 := by
  constructor
  · rintro ⟨k,i,e,he,ht,ne⟩ zero
    have pos : 0 < C.neutralSurvival k i :=
      C.full_entry_positive_of_child _ _ ⟨e,he,ht⟩
    exact pos.ne' ((NativeMass.velocity_zero_iff C).mp zero k i ne)
  · intro nz
    by_contra none
    apply nz
    apply (NativeMass.velocity_zero_iff C).mpr
    intro k i ne
    have z : C.countMatrix k.val i.val = 0 := by
      by_contra h
      obtain ⟨e,he,t⟩ := (C.count_positive_iff_child _ _).mp (Nat.pos_of_ne_zero h)
      exact none ⟨k,i,e,he,t,ne⟩
    simp only [CompletePacket.neutralSurvival,survivalMatrix,CompletePacket.ncCountMatrix,
      z,Nat.cast_zero,zero_mul,zero_div]

theorem escape :
    (∃ d, ∀ i, 0 < (history C).geometry.capacity d i i) ↔
      ∀ i : C.NC, C.ReachesCoincidence i := by
  have e := (history C).packet_carrier (fun _ _ => Finset.univ_nonempty)
  rw [e.2.2.2,all_levels,C.closed_nc_iff_not_all_reach,not_not]

theorem mass_reduction [Nonempty C.NC] :
    (massGap C = 0 ↔ (∀ d, ((history C).geometry.capacity d).det = 0) ∨ ¬ Moving C) ∧
    (0 < massGap C ↔ (∃ d, ∀ i, 0 < (history C).geometry.capacity d i i) ∧ Moving C) ∧
    (0 < massGap C ↔ C.ncCountMatrix.charpoly.eval C.system.beta ≠ 0 ∧ Moving C) := by
  rw [all_levels,escape,packet_charpoly_test,motion,not_ne_iff]
  have pos : 0 < massGap C ↔ (∀ i : C.NC, C.ReachesCoincidence i) ∧ velocity C ≠ 0 := by
    constructor
    · intro h
      have e := not_or.mp (mt C.native_mass_zero_iff.mpr h.ne')
      exact ⟨not_not.mp (mt C.closed_nc_iff_not_all_reach.mpr e.1),e.2⟩
    · rintro ⟨paths,nz⟩
      exact (massGap_pos_iff C paths).mpr nz
  exact ⟨C.native_mass_zero_iff,pos,pos⟩

open PisotSpec PisotSpec.Subst PisotSpec.AlgebraicOverlapCarrier
variable {n : ℕ} (D : CompletePacket (Fin n) V ℝ)

def source : Subst n := ⟨D.system.word⟩

/-- Read both parent prefixes at the occurrence indices on the edge. -/
def edgeCode (v : V) (p : ℕ × ℕ) (d : ℕ) : ZCoord n :=
  code (source D) d ((D.system.word (D.state v).minusLabel).take p.2) -
    code (source D) d ((D.system.word (D.state v).plusLabel).take p.1)

theorem edge_read (v : V) (p : ℕ × ℕ) (d : ℕ) (s : Fin n → ℝ) :
    weight s (edgeCode D v p d) =
      pos (massAt (source D) s d) (D.system.word (D.state v).minusLabel) p.2 -
      pos (massAt (source D) s d) (D.system.word (D.state v).plusLabel) p.1 := by
  rw [edgeCode,show ∀ u w : ZCoord n, weight s (u - w) = weight s u - weight s w from by
    intro u w
    simp only [weight,Pi.sub_apply,Int.cast_sub,mul_sub,Finset.sum_sub_distrib]]
  rw [evaluate,evaluate]
  rfl

theorem edge_transport (v : V) (e : (ℕ × ℕ) × PairState (Fin n) ℝ) (he : e ∈ D.children v) :
    separation (D.state (D.target v e.1)) =
      D.system.beta * separation (D.state v) + weight D.system.length (edgeCode D v e.1 0) := by
  rw [← D.child_normalises v e he,edge_read]
  have zero : massAt (source D) D.system.length 0 = D.system.length := by
    funext a
    rw [massAt,Subst.iter,len,List.map_singleton,List.sum_singleton]
  rw [zero]
  obtain ⟨⟨a,b⟩,t⟩ := e
  obtain ⟨⟨_,_,hp,hm⟩,_⟩ := (mem_children_iff _ _ _ _ _).mp he
  simp only [normalise,separation,sub_zero,hp,hm,PisotMassGap.prefixOffset_eq,mul_sub,
    add_sub_add_comm]

def offsetChange : Prop :=
  ∃ v : D.NC, ∃ e ∈ D.children v.val,
    D.coincidence (D.target v.val e.1) = false ∧
      weight D.system.length (edgeCode D v.val e.1 0) ≠
        (1 - D.system.beta) * separation (D.state v.val)

theorem motion_iff : Moving D ↔ offsetChange D := by
  have test (v : V) (e : (ℕ × ℕ) × PairState (Fin n) ℝ) (he : e ∈ D.children v) :
      separation (D.state (D.target v e.1)) ≠ separation (D.state v) ↔
      weight D.system.length (edgeCode D v e.1 0) ≠
        (1 - D.system.beta) * separation (D.state v) := by
    rw [edge_transport D v e he,sub_mul,one_mul,add_comm,Ne,Ne,eq_sub_iff_add_eq]
  constructor
  · rintro ⟨v,i,e,he,ht,ne⟩
    refine ⟨v,e,he,ht.symm ▸ i.property,(test _ e he).mp ?_⟩
    rw [ht]
    exact ne
  · rintro ⟨v,e,he,hc,h⟩
    exact ⟨v,⟨_,hc⟩,e,he,rfl,(test _ e he).mpr h⟩

theorem indexed_gap [Nonempty D.NC] :
    (massGap D = 0 ↔ (∀ d, ((history D).geometry.capacity d).det = 0) ∨ ¬ offsetChange D) ∧
    (0 < massGap D ↔ (∃ d, ∀ i, 0 < (history D).geometry.capacity d i i) ∧ offsetChange D) ∧
    (0 < massGap D ↔ D.ncCountMatrix.charpoly.eval D.system.beta ≠ 0 ∧ offsetChange D) := by
  rw [← motion_iff]
  exact mass_reduction D

/-- A moving packet has an attained first positive mass, even on a
saturated history. It equals the ground mass precisely on escape. -/
theorem first_mass [Nonempty D.NC] (move : offsetChange D) :
    ∃ m : ℝ, 0 < m ∧ m * speedSquared D ∈ spectrum ℝ D.neutralH ∧
      (∀ x : ℝ, x * speedSquared D ∈ spectrum ℝ D.neutralH → 0 < x → m ≤ x) ∧
      (m = massGap D ↔ ∃ d, ∀ i, 0 < (history D).geometry.capacity d i i) ∧
      ((∀ d, ((history D).geometry.capacity d).det = 0) →
        D.neutralGroundEnergy = 0 ∧ massGap D = 0 ∧ 0 < m) := by
  have nz := (motion D).mp ((motion_iff D).mpr move)
  obtain ⟨m,pm,ev,lo,eq⟩ := D.first_positive_mass nz
  refine ⟨m,pm,ev,lo,⟨?_,?_⟩,?_⟩
  · intro e
    exact ((indexed_gap D).2.1.mp (e ▸ pm)).1
  · intro h
    exact eq (D.neutral_ground_positive_iff_access.mpr ((escape D).mp h))
  · intro h
    exact ⟨D.neutral_zero_iff_closed.mpr ((all_levels D).mp h),
      (indexed_gap D).1.mpr (Or.inl h),pm⟩

/-- One original row has unit survival at every depth exactly when all levels are singular.
There is no ground-energy convention for an empty unmatched population. -/
theorem persistent_row :
    (∀ d, ((history C).geometry.capacity d).det = 0) ↔
      ∃ i : C.NC, ∀ d, C.ncKernel.survival () d i = 1 := by
  rw [all_levels,C.closed_nc_iff_not_all_reach,not_forall]
  exact exists_congr fun i => by rw [← C.mem_escaping,C.outside_iff_full]

end
end Ravel.History

#print axioms Ravel.History.box_lengths
#print axioms Ravel.History.assembly_exact
#print axioms Ravel.History.assembly_read
#print axioms Ravel.History.blind_exact
#print axioms Ravel.History.integral_exact
#print axioms Ravel.History.cut_code
#print axioms Ravel.History.read_all
#print axioms Ravel.History.next_letter
#print axioms Ravel.History.owner_add
#print axioms Ravel.History.physical_reconstruction
#print axioms Ravel.History.active_letters
#print axioms Ravel.History.displacement_add
#print axioms Ravel.History.clock_reading
#print axioms Ravel.History.split_observable
#print axioms Ravel.History.phase_pair
#print axioms Ravel.History.discrete_pair
#print axioms Ravel.History.spectra
#print axioms Ravel.History.all_levels
#print axioms Ravel.History.motion
#print axioms Ravel.History.mass_reduction
#print axioms Ravel.History.edge_read
#print axioms Ravel.History.edge_transport
#print axioms Ravel.History.indexed_gap
#print axioms Ravel.History.first_mass
#print axioms Ravel.History.persistent_row
