import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicFrameSupport

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S
open Filter Scalar.Betti.Central
local notation "P" => LocalHecke.Prime

/-- The complementary step has an actual sheet returning to the centre. -/
theorem centre_hit (t : Rows) (ht : t.j = n-1) (hw : t.p ≠ w) :
    ∃ i : t.Sheet, (source w n).val (stepAt n t.p * point t i) = 1 := by
  obtain ⟨a,b,e⟩ := reverse_local (n:=n) t.p
  rw [← ht] at e
  let x := glHecke t.p n 1
  let c := glHecke t.p n n
  let y := a.val * glHecke t.p n t.j
  have eq : y * b.val = c * x⁻¹ := (eq_inv_mul_iff_mul_eq.mp e).symm
  have central : stepAt n t.p * matrixAt t.p (y * b.val) = centralStep n t.p := by
    rw [stepAt,← map_mul,eq,← mul_assoc]
    have h : x*c = c*x := Subgroup.mem_center_iff.mp (central_matrix t.p n) x
    change matrixAt t.p (x*c*x⁻¹) = _
    rw [h,mul_inv_cancel_right]
    rfl
  have u := source_good (n:=n) w t.p hw
  have v := source_centre w t.p (1:G)
  rw [one_mul,source_one,← central,map_mul (matrixAt t.p),← mul_assoc,
      u b.val (by rw [compact_eq]; exact b.property)] at v
  let s : t.Sheet := QuotientGroup.mk a
  let z := s.out.val * glHecke t.p n t.j
  have h : z⁻¹ * y ∈ maximalCompact n t.p := by
    rw [compact_eq]
    exact QuotientGroup.eq.mp (column_eq _ _ a)
  have law := u _ h (stepAt n t.p * matrixAt t.p z)
  rw [mul_assoc,← map_mul,mul_inv_cancel_left] at law
  exact ⟨s,law.symm.trans v⟩

theorem degree_one_vanishes (hn : 1 < n) (r : Rows) (hr : r.j = 1) :
    ∀ᶠ u : P in cofinite, (sheets r (source u n)).val 1 = 0 := by
  let _ := localSheetsGLFintype r.p n r.j r.hj
  have h : ∀ᶠ u : P in cofinite, ∀ i : r.Sheet,
      (source u n).val (point r i) = 0 := by
    apply eventually_all.mpr
    intro i
    filter_upwards [source_test hn r.p (i.out.val * glHecke r.p n 1)] with u hu
    rw [point,congrArg (fun j => matrixAt r.p (i.out.val * glHecke r.p n j)) hr]
    by_contra nz
    obtain ⟨d,hd⟩ := hu.2 nz
    exact not_scalar_clear hn r.p i.out d hd
  filter_upwards [h] with u hu
  rw [read_sheets]
  exact Finset.sum_eq_zero fun i _ => by rw [one_mul]; exact hu i

theorem return_positive (hn : 1 < n) (r t : Rows)
    (hr : r.j = 1) (ht : t.j = n-1) (same : r.p = t.p) :
    ∀ᶠ u : P in cofinite, 0 < ((sheets r (sheets t (source u n))).val 1).re := by
  let _ := localSheetsGLFintype r.p n r.j r.hj
  let _ := localSheetsGLFintype t.p n t.j t.hj
  have h : ∀ᶠ u : P in cofinite, ∀ i : r.Sheet, ∀ j : t.Sheet,
      0 ≤ ((source u n).val (point r i * point t j)).re := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    obtain ⟨p,hp,π,hπ,d,ld,hd,g⟩ := r
    obtain ⟨q,hq,τ,hτ,e,le,he,z⟩ := t
    change p = q at same
    subst q
    let a := i.out.val * glHecke p n d
    let b := j.out.val * glHecke p n e
    filter_upwards [source_test hn p (a*b)] with u hu
    change 0 ≤ ((source u n).val (matrixAt p a * matrixAt p b)).re
    rw [← map_mul]
    exact hu.1
  have step_nonneg : ∀ᶠ v : P in cofinite, ∀ j : t.Sheet,
      0 ≤ ((source v n).val (stepAt n t.p * point t j)).re := by
    apply eventually_all.mpr
    intro l
    rw [stepAt,point,← map_mul]
    exact (source_test hn t.p _).mono fun _ a => a.1
  filter_upwards [h,step_nonneg,show ∀ᶠ u : P in cofinite, u ≠ t.p from
    eventually_cofinite.mpr (by simp)] with u hu step_ok ne
  have un := source_good (n:=n) u t.p ne.symm
  have lower (i : r.Sheet) : 0 ≤ ((sheets t (source u n)).val (point r i)).re := by
    rw [read_sheets]
    dsimp only
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun j _ => hu i j
  rw [read_sheets]
  dsimp only
  rw [Complex.re_sum]
  apply Finset.sum_pos' (fun i _ => by rw [one_mul]; exact lower i)
  let s : r.Sheet := QuotientGroup.mk (1 : glK r.p n)
  refine ⟨s,Finset.mem_univ _,?_⟩
  rw [one_mul]
  change 0 < ((sheets t (source u n)).val (point r s)).re
  have hstep : (sheets t (source u n)).val (point r s) =
      (sheets t (source u n)).val (stepAt n t.p) := by
    have u' : IsUnramified r.p (source u n).val := same.symm ▸ un
    have he := by_coset r (sheets t (source u n)) (compact_transport t _ _ u') 1
    rw [Subgroup.coe_one,one_mul,congrArg (fun j => matrixAt r.p (glHecke r.p n j)) hr] at he
    exact he.trans (congrArg (sheets t (source u n)).val (congrArg (stepAt n) same))
  rw [hstep,read_sheets]
  dsimp only
  rw [Complex.re_sum]
  obtain ⟨j,hj⟩ := centre_hit u t ht ne.symm
  apply Finset.sum_pos'
  · intro l _
    exact step_ok l
  exact ⟨j,Finset.mem_univ _,by change 0 < ((source u n).val (stepAt n t.p * point t j)).re; rw [hj,Complex.one_re]; exact zero_lt_one⟩
#print axioms admittedSum_indexed
#print axioms rotation_exits_iff
#print axioms admitted_reading
#print axioms read_word
#print axioms degree_one_vanishes
#print axioms return_positive
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
