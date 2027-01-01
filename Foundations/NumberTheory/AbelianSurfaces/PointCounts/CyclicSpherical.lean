import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicWords

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG
open NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "G" => GL (Fin n) 𝔸[ℚ]

theorem read_sheets (r : HeckeConstraint n S) (φ : space n) (g : G) :
    (sheets r φ).val g =
    let _ := localSheetsGLFintype r.p n r.j r.hj
    ∑ s : r.Sheet, φ.val (g * matrixAt r.p (s.out.val * glHecke r.p n r.j)) := by
  let _ := localSheetsGLFintype r.p n r.j r.hj
  rw [sheets_indexed]
  simp only [LinearMap.sum_apply,Submodule.coe_sum,Finset.sum_apply]
  exact (Fintype.equivFin r.Sheet).symm.sum_comp
    (fun s => φ.val (g * matrixAt r.p (s.out.val * glHecke r.p n r.j)))

theorem compact_transport (r : HeckeConstraint n S) (p : LocalHecke.Prime)
    (φ : space n) (hφ : IsUnramified p φ.val) : IsUnramified p (sheets r φ).val := by
  intro k hk g
  let _ := localSheetsGLFintype r.p n r.j r.hj
  rw [read_sheets,read_sheets]
  by_cases h : p = r.p
  · subst p
    rw [compact_eq] at hk
    let a := glHecke r.p n r.j
    let K := glK r.p n
    have bij : Function.Bijective (fun s : r.Sheet => (QuotientGroup.mk s.out : r.Sheet)) := by
      have iden : (fun s : r.Sheet => (QuotientGroup.mk s.out : r.Sheet)) = id :=
        funext fun s => Quotient.out_eq' s
      rw [iden]
      exact Function.bijective_id
    obtain ⟨e,perm⟩ := transport_reps K a (fun s : r.Sheet => s.out) bij ⟨k,hk⟩
    refine Eq.trans ?_ (Equiv.sum_comp e (fun s => φ.val (g * matrixAt r.p (s.out.val * a))))
    apply Finset.sum_congr rfl
    intro s _
    obtain ⟨l,hl⟩ := perm s
    change k * (s.out.val * a) = (e s).out.val * a * l.val at hl
    change φ.val (g * matrixAt r.p k * matrixAt r.p (s.out.val * a)) = _
    rw [mul_assoc,← map_mul,hl,map_mul,← mul_assoc,hφ _ (by rw [compact_eq]; exact l.property)]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_assoc,disjoint _ _ h,← mul_assoc,hφ _ hk]

theorem word_unramified [NeZero n] (w : LocalHecke.Prime) (hw : w ∈ S)
    (p : LocalHecke.Prime) (hp : p ∉ S) (rs : List (HeckeConstraint n S)) :
    IsUnramified p (word rs (seed w)).val := by
  induction rs with
  | nil => exact (form_laws w (n:=n)).2.2.2.2 p (fun h => hp (h.symm ▸ hw))
  | cons r rs ih => exact compact_transport r p _ ih

theorem orbit_unramified [NeZero n] (w : LocalHecke.Prime) (hw : w ∈ S)
    (p : LocalHecke.Prime) (hp : p ∉ S) (φ : space n) (mem : φ ∈ orbit w S) :
    IsUnramified p φ.val := by
  change φ ∈ Submodule.span ℂ _ at mem
  induction mem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨rs,rfl⟩ := hx
    exact word_unramified w hw p hp rs
  | zero => exact fun _ _ _ => rfl
  | add a b _ _ ha hb =>
    exact fun k hk g => congrArg₂ (· + ·) (ha k hk g) (hb k hk g)
  | smul c a _ ha =>
    exact fun k hk g => congrArg (c * ·) (ha k hk g)

theorem challenge_action [NeZero n] (w : LocalHecke.Prime) (hw : w ∈ S)
    (φ : space n) (mem : φ ∈ orbit w S) (r : HeckeConstraint n S) (g : G) :
    ∑ᶠ x ∈ MulAction.orbit (maximalCompact n r.p)
      (QuotientGroup.mk (heckeMatrix r.ϖ r.j) : LocalGL r.p n ⧸ maximalCompact n r.p),
      φ.val (g * matrixAt r.p x.out) = (sheets r φ).val g := by
  let _ := localSheetsGLFintype r.p n r.j r.hj
  let f := fun x : LocalGL r.p n => φ.val (g * matrixAt r.p x)
  have right (x k : LocalGL r.p n) (hk : k ∈ glK r.p n) : f (x*k) = f x := by
    unfold f
    rw [map_mul,← mul_assoc,orbit_unramified w hw _ r.hp φ mem k (by rw [compact_eq]; exact hk)]
  rw [compact_eq,uniformizer_eq _ n r.ϖ r.hϖ r.j,read_sheets]
  exact orbit_sum (glK r.p n) (glHecke r.p n r.j) f right

theorem independent_places (r t : HeckeConstraint n S) (ne : r.p ≠ t.p) :
    Commute (sheets r) (sheets t) := by
  change (sheets r).comp (sheets t) = (sheets t).comp (sheets r)
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  funext g
  let _ := localSheetsGLFintype r.p n r.j r.hj
  let _ := localSheetsGLFintype t.p n t.j t.hj
  simp only [LinearMap.comp_apply,read_sheets]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc,disjoint _ _ ne,← mul_assoc]

#print axioms orbit_unramified
#print axioms challenge_action
#print axioms independent_places
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
