/- Ravel Project, various models
Smooth finite adelic vectors and descent of primitives.
The averaging takes place only in characteristic zero. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiHecke
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti

variable {B R M N : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [Field R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (ρ : B →* Module.End R M) (σ : B →* Module.End R N)

def fixed (K : Subgroup B) : Submodule R M where
  carrier := {x | ∀ k ∈ K, ρ k x = x}
  zero_mem' := by intro k _; exact map_zero _
  add_mem' := by intro x y hx hy k hk; rw [map_add,hx k hk,hy k hk]
  smul_mem' := by intro c x hx k hk; rw [map_smul,hx k hk]

def smooth : Submodule R M where
  carrier := {x | ∃ K : Subgroup B, IsOpen (K : Set B) ∧ x ∈ fixed ρ K}
  zero_mem' := ⟨⊤,isOpen_univ,(fixed ρ ⊤).zero_mem⟩
  add_mem' := by
    rintro x y ⟨K,o,h⟩ ⟨L,u,t⟩
    refine ⟨K ⊓ L,o.inter u,?_⟩
    intro k hk
    rw [map_add,h k hk.1,t k hk.2]
  smul_mem' := by
    rintro c x ⟨K,o,h⟩
    exact ⟨K,o,(fixed ρ K).smul_mem c h⟩

theorem smooth_translate (b : B) (x : M) (hx : x ∈ smooth ρ) : ρ b x ∈ smooth ρ := by
  obtain ⟨K,op,fix⟩ := hx
  let L := K.comap (MulAut.conj b⁻¹).toMonoidHom
  have e : (L : Set B) = (fun k => b⁻¹*k*b) ⁻¹' (K : Set B) := by
    ext k
    change b⁻¹*k*(b⁻¹)⁻¹ ∈ K ↔ b⁻¹*k*b ∈ K
    rw [inv_inv]
  refine ⟨L,e.symm ▸ op.preimage (by fun_prop),?_⟩
  intro k hk
  have h := fix (b⁻¹*k*b) (show k ∈ (fun k => b⁻¹*k*b) ⁻¹' (K : Set B) by rw [← e]; exact hk)
  calc
    ρ k (ρ b x) = ρ b (ρ (b⁻¹*k*b) x) := by
      simp only [← Module.End.mul_apply,← map_mul,← mul_assoc,mul_inv_cancel,one_mul]
    _ = _ := by rw [h]

omit [TopologicalSpace B] [IsTopologicalGroup B] in
theorem fixed_map (d : M →ₗ[R] N) (comm : ∀ b x, d (ρ b x) = σ b (d x))
    (K : Subgroup B) (x : M) (hx : x ∈ fixed ρ K) : d x ∈ fixed σ K := by
  intro k hk
  rw [← comm,hx k hk]

omit [IsTopologicalGroup B] in
theorem smooth_map (d : M →ₗ[R] N) (comm : ∀ b x, d (ρ b x) = σ b (d x))
    (x : M) (hx : x ∈ smooth ρ) : d x ∈ smooth σ := by
  obtain ⟨K,op,h⟩ := hx
  exact ⟨K,op,fixed_map ρ σ d comm K x h⟩

def orbitTerm (K H : Subgroup B) (x : M) (hx : x ∈ fixed ρ H) :
    K ⧸ H.subgroupOf K → M :=
  fun i => Quotient.liftOn' i (fun k : K => ρ k.val x) (by
    intro a b e
    rw [QuotientGroup.leftRel_eq] at e
    have h := hx (a.val⁻¹*b.val) e
    have r := congrArg (fun y => ρ a.val y) h
    simpa only [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left] using r.symm)

omit [TopologicalSpace B] [IsTopologicalGroup B] in
theorem orbit_sum_fixed (K H : Subgroup B) [Fintype (K ⧸ H.subgroupOf K)]
    (x : M) (hx : x ∈ fixed ρ H) :
    ∑ i, orbitTerm ρ K H x hx i ∈ fixed ρ K := by
  intro b hb
  let e : Equiv.Perm (K ⧸ H.subgroupOf K) := MulAction.toPerm (⟨b,hb⟩ : K)
  rw [map_sum]
  conv_rhs => rw [← Equiv.sum_comp e (orbitTerm ρ K H x hx)]
  apply Finset.sum_congr rfl
  intro i _
  induction i using QuotientGroup.induction_on with
  | _ k =>
    change ρ b (ρ k.val x) = ρ (b*k.val) x
    rw [map_mul,Module.End.mul_apply]

/-- In particular a class nonzero at compact level stays nonzero
modulo all smooth boundaries, even when the proposed primitive is
defined at a different, non-normal level. -/
theorem descend_primitive [CharZero R] (K : Subgroup B) (compact : IsCompact (K : Set B))
    (d : M →ₗ[R] N) (comm : ∀ b x, d (ρ b x) = σ b (d x))
    (x : M) (hx : x ∈ smooth ρ) (closed : d x ∈ fixed σ K) :
    ∃ y ∈ fixed ρ K, d y = d x := by
  obtain ⟨H,op,h⟩ := hx
  let L := H.subgroupOf K
  let : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let : Finite (K ⧸ L) := Subgroup.quotient_finite_of_isOpen L
    (Subgroup.subgroupOf_isOpen K H op)
  let := Fintype.ofFinite (K ⧸ L)
  let m : R := Fintype.card (K ⧸ L)
  have nz : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨m⁻¹ • ∑ i, orbitTerm ρ K H x h i,
    (fixed ρ K).smul_mem _ (orbit_sum_fixed ρ K H x h),?_⟩
  have e (i : K ⧸ L) : d (orbitTerm ρ K H x h i) = d x := by
    induction i using QuotientGroup.induction_on with
    | _ k => exact (comm k.val x).trans (closed k.val k.property)
  rw [map_smul,map_sum]
  simp only [e,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul R,inv_smul_smul₀ nz]
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
