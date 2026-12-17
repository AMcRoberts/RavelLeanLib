/- Ravel Project, various models
The finite coordinate for Dan Rust's common-matrix construction.
Take the inverse limit on the original letter lattice, avoiding any
choice of integral eigenbasis or maximal order. -/
import Mathlib
namespace PisotSpec.AdelicSadic
open Matrix
noncomputable section
variable {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
local notation "Z" => Fin d → ℤ

def level (n : ℕ) := LinearMap.range (Matrix.toLin' (M^n))
abbrev Residue (n : ℕ) := (Z) ⧸ level M n
def residue (n : ℕ) := (level M n).mkQ

theorem mem_level (n : ℕ) (x : Z) : x ∈ level M n ↔ ∃ y, (M^n) *ᵥ y = x := Iff.rfl
theorem level_anti : Antitone (level M) := by
  intro i j le x hx
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨y,rfl⟩ := (mem_level M (i+k) x).mp hx
  exact (mem_level M i _).mpr ⟨(M^k) *ᵥ y,by rw [pow_add,mulVec_mulVec]⟩

theorem residue_card (det : M.det ≠ 0) (n : ℕ) :
    Nat.card (Residue M n) = M.det.natAbs ^ n := by
  let f := Matrix.toLin' (M^n)
  have inj : Function.Injective f := by
    intro x y e
    apply sub_eq_zero.mp
    apply Matrix.eq_zero_of_mulVec_eq_zero (M := M^n) (by rw [det_pow]; exact pow_ne_zero _ det)
    rw [mulVec_sub,sub_eq_zero]; exact e
  let b := Pi.basisFun ℤ (Fin d)
  let g := LinearEquiv.ofInjective f inj
  let c := b.map g
  have h := AddSubgroup.index_eq_natAbs_det b (level M n).toAddSubgroup c
  rw [AddSubgroup.index_eq_card] at h
  refine h.trans ?_
  have e : b.toMatrix (fun i => ((c i).val : Z)) = M^n := by
    ext i j
    change (b.repr (f (b j))) i = _
    simp only [b,f,Pi.basisFun_repr,Pi.basisFun_apply,Matrix.toLin'_apply,Matrix.mulVec_single]
    simp
  change (b.toMatrix (fun i => (c i).val)).det.natAbs = _
  rw [e,det_pow,Int.natAbs_pow]

def restrictLevel {i j : ℕ} (h : i ≤ j) : Residue M j →ₗ[ℤ] Residue M i :=
  Submodule.factor (level_anti M h)

def coherent : AddSubgroup (∀ n, Residue M n) where
  carrier := {x | ∀ i j (h : i ≤ j), restrictLevel M h (x j) = x i}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := by
    intro x y a b i j h
    rw [Pi.add_apply,Pi.add_apply,map_add,a i j h,b i j h]
  neg_mem' := by
    intro x a i j h
    rw [Pi.neg_apply,Pi.neg_apply,map_neg,a i j h]

abbrev Internal := ↥(coherent M)
def diagonal : (Z) →+ Internal M where
  toFun z := ⟨fun n => residue M n z,fun _ _ _ => rfl⟩
  map_zero' := Subtype.ext (funext fun n => map_zero (residue M n))
  map_add' x y := Subtype.ext (funext fun n => map_add (residue M n) x y)

def read (n : ℕ) : Internal M →+ Residue M n :=
  (Pi.evalAddMonoidHom _ n).comp (coherent M).subtype

@[simp] theorem read_diag (n : ℕ) (x : Z) : read M n (diagonal M x) = residue M n x := rfl

theorem reduce_read (x : Internal M) {i j} (h : i ≤ j) :
    restrictLevel M h (read M j x) = read M i x := x.property i j h

theorem agrees_below {x y : Internal M} {i j} (h : i ≤ j)
    (eq : read M j x = read M j y) : read M i x = read M i y := by
  rw [← reduce_read M x h,eq,reduce_read]

theorem read_onto (n : ℕ) : Function.Surjective (read M n) := by
  intro y
  obtain ⟨x,rfl⟩ := (level M n).mkQ_surjective y
  exact ⟨diagonal M x,rfl⟩

theorem residue_eq (n : ℕ) (x y : Z) :
    residue M n x = residue M n y ↔ ∃ z, M^n *ᵥ z = x-y :=
  Submodule.Quotient.eq _

theorem discrete_residue (n : ℕ) : DiscreteTopology (Residue M n) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro u
  change IsOpen ((residue M n) ⁻¹' {u})
  exact isOpen_discrete _

theorem continuous_read (n : ℕ) : Continuous (read M n) :=
  (continuous_apply n).comp continuous_subtype_val

theorem closed_coherent : IsClosed (coherent M : Set (∀ n, Residue M n)) := by
  change IsClosed {x : ∀ n, Residue M n | ∀ i j (h : i ≤ j), restrictLevel M h (x j) = x i}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h => ?_
  have := discrete_residue M i
  have := discrete_residue M j
  exact isClosed_eq ((continuous_of_discreteTopology (f := restrictLevel M h)).comp
    (continuous_apply j)) (continuous_apply i)

theorem compact_internal (det : M.det ≠ 0) : CompactSpace (Internal M) := by
  have fin (n) : Finite (Residue M n) := Nat.finite_of_card_ne_zero
    ((residue_card M det n).symm ▸ pow_ne_zero n (Int.natAbs_ne_zero.mpr det))
  exact isCompact_iff_compactSpace.mp (closed_coherent M).isCompact

theorem internal_ext {x y : Internal M} (h : ∀ n, read M n x = read M n y) : x = y :=
  Subtype.ext (funext h)

end
end PisotSpec.AdelicSadic
