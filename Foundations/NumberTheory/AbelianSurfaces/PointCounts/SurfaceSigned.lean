import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceCenter
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceWeight

/-! The value at a right sheet is separate from its cell mean. The
diagonal and its rational shear give a signed test on the very same cell. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open Scalar Scalar.Betti Scalar.Cusp Scalar.ArithmeticDiagram ATG NumberField Matrix
open Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section

variable (K : Subgroup FiniteG)

private def axis (u : ℚˣ) : Index → ℚˣ := Sum.elim (fun _ => u) (fun _ => 1)

def dilation (u : ℚˣ) : Rational ℚ :=
  diagonalSimilitude (axis u) u (fun _ => mul_one _)

def testValue (q : Address K) : ℂ :=
  if ∃ t : ℚˣ, q = addressOf K (finiteMap ℚ (dilation t)) then 1 else 0

private theorem integral_entry (incl : K ≤ Places.integralLevel ℚ)
    (g : FiniteG) (mem : g ∈ K ⊔ Subgroup.center FiniteG) (i j l m : Index) :
    (standard _ g).val i j * (standard _ g⁻¹).val l m ∈ Places.intSubring ℚ := by
  obtain ⟨b,hb,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp mem
  obtain ⟨u,hu⟩ := center_gsp_eq_scalar hz
  have mat : (standard _ z).val = u.val • (1 : Four 𝔸ᶠ[ℚ]) := hu
  have inv : (standard _ z⁻¹).val = u.inv • (1 : Four 𝔸ᶠ[ℚ]) := by
    apply (standard _ z).isUnit.mul_right_inj.mp
    rw [map_inv,Units.mul_inv,mat,Matrix.smul_mul,Matrix.one_mul,smul_smul,u.val_inv,one_smul]
  rw [_root_.mul_inv_rev,map_mul,map_mul,Units.val_mul,Units.val_mul,mat,inv,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul,
    Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_mul_mul_comm,u.val_inv,one_mul]
  exact (Places.intSubring ℚ).mul_mem ((incl hb).1 i j) ((incl hb).2.1 l m)

private theorem half_not_integral : algebraMap ℚ 𝔸ᶠ[ℚ] (1/2) ∉ Places.intSubring ℚ := by
  intro h
  obtain ⟨n,eq⟩ := rational_integer h
  have two : n * 2 = (1:ℤ) := by
    exact_mod_cast (eq_div_iff (by norm_num : (2:ℚ) ≠ 0)).mp eq
  exact (by decide : ¬ (2:ℤ) ∣ 1) ⟨n,by rw [mul_comm,two]⟩

private theorem entry_ratio (u v : ℚˣ) (a : ℚ) :
    let g := (dilation u)⁻¹ * upper a 0 * dilation v
    (standard _ g).val (.inl 0) (.inr 0) *
    (standard _ g⁻¹).val (.inl 0) (.inl 0) = a / v.val := by
  intro g
  have inv (t : ℚˣ) : (standard _ (dilation t)⁻¹).val =
      Matrix.diagonal (fun i => ((axis t i)⁻¹ : ℚˣ).val) := by
    rw [map_inv]
    rfl
  have mat (t : ℚˣ) : (standard _ (dilation t)).val =
      Matrix.diagonal (fun i => (axis t i).val) := rfl
  have upperInv : (standard _ (upper a 0)⁻¹).val = upperMatrix (-a) (-0) := rfl
  have upperMat : (standard _ (upper a 0)).val = upperMatrix a 0 := rfl
  unfold g
  rw [mul_assoc,_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv]
  simp only [map_mul,Units.val_mul,inv,mat,upperInv,upperMat,
    Matrix.diagonal_mul,Matrix.mul_diagonal,axis,Sum.elim_inl,Sum.elim_inr,
    Units.val_one,mul_one,upperMatrix,fromBlocks_apply₁₂,fromBlocks_apply₁₁,Matrix.one_apply_eq]
  change (u.inv * a) * (v.inv * u.val) = _
  rw [mul_comm _ u.val,mul_mul_mul_comm u.inv a,u.inv_val,one_mul,div_eq_mul_inv]
  exact congrArg (a * ·) (inv_eq_of_mul_eq_one_right v.val_inv).symm

def dilationAt (a : ℚ) (ne : a ≠ 0) : FiniteG :=
  finiteMap ℚ (dilation (Units.mk0 (2*a) (mul_ne_zero (by norm_num) ne)))

theorem test_shear (incl : K ≤ Places.integralLevel ℚ) (a : ℚ) (ne : a ≠ 0) :
    testValue K (addressOf K (finiteMap ℚ (upper a 0) * dilationAt a ne)) = 0 := by
  apply if_neg
  rintro ⟨t,eq⟩
  let u := Units.mk0 (2*a) (mul_ne_zero (by norm_num) ne)
  let g := (dilation t)⁻¹ * upper a 0 * dilation u
  have mem : finiteMap ℚ g ∈ K ⊔ Subgroup.center FiniteG := by
    unfold g
    rw [mul_assoc,map_mul,map_inv,map_mul]
    exact QuotientGroup.eq.mp eq.symm
  have hit := integral_entry K incl _ mem (.inl 0) (.inr 0) (.inl 0) (.inl 0)
  rw [← map_inv] at hit
  let φ := algebraMap ℚ 𝔸ᶠ[ℚ]
  change φ ((standard _ g).val (.inl 0) (.inr 0)) *
    φ ((standard _ g⁻¹).val (.inl 0) (.inl 0)) ∈ _ at hit
  rw [← map_mul,show (standard _ g).val (.inl 0) (.inr 0) *
      (standard _ g⁻¹).val (.inl 0) (.inl 0) = a / u.val from entry_ratio t u a,
      show a / u.val = 1/2 by change a / (2*a) = _; rw [mul_comm,div_mul_eq_div_div,div_self ne]] at hit
  exact half_not_integral hit

variable [∀ g, Fintype (Sheets K g)]

theorem signed_reading {p : ℕ} {bad : Finset (Surface.Place ℚ)}
    (hc : IsCompact (K : Set FiniteG)) (incl : K ≤ Places.integralLevel ℚ)
    (L : (Stamp p bad →₀ ℂ) →ₗ[ℂ] ℂ) (a : ℚ) (ne : a ≠ 0)
    (mem : finiteMap ℚ (upper a 0) ∈ K) :
    let b := dilationAt a ne
    let P := sheetValueAt K L (testValue K) hc
    P (finiteMap ℚ (upper a 0) * b) - P b = -scale ℚ b := by
  intro b P
  have base : testValue K (addressOf K b) = 1 := if_pos ⟨_,rfl⟩
  have e := sheet_contrast K hc L (testValue K) b ⟨_,mem⟩
  change P (finiteMap ℚ (upper a 0) * b) - P b = scale ℚ b *
    (testValue K (addressOf K (finiteMap ℚ (upper a 0) * b)) - testValue K (addressOf K b)) at e
  rw [show testValue K (addressOf K (finiteMap ℚ (upper a 0) * b)) = 0 from test_shear K incl a ne,
    base,zero_sub,mul_neg,mul_one] at e
  exact e

theorem distinguish {p : ℕ} {bad : Finset (Surface.Place ℚ)}
    (op : IsOpen (K : Set FiniteG)) (hc : IsCompact (K : Set FiniteG))
    (incl : K ≤ Places.integralLevel ℚ) (L : (Stamp p bad →₀ ℂ) →ₗ[ℂ] ℂ) :
    ∃ i j : Slot K, i.1 = j.1 ∧
      sheetValueAt K L (testValue K) hc (position K i) ≠
        sheetValueAt K L (testValue K) hc (position K j) := by
  obtain ⟨a,nz,mem⟩ := integral_shear K op
  have ne : a+a ≠ 0 := by rw [← two_mul]; exact mul_ne_zero (by norm_num) nz
  let b := dilationAt (a+a) ne
  let k : K := ⟨_,mem⟩
  obtain ⟨i,⟨_,u,hu⟩,_⟩ := covers K op (k.val*b)
  obtain ⟨j,⟨_,v,hv⟩,_⟩ := covers K op b
  have cell (t : Slot K) (r : K) : DoubleCoset.mk K K (position K t * r.val) = t.1 := by
    rw [← cell_position K t]
    exact (DoubleCoset.eq K K _ _).mpr ⟨1,K.one_mem,r.val,r.property,by rw [one_mul]⟩ |>.symm
  have same : DoubleCoset.mk K K (k.val*b) = DoubleCoset.mk K K b :=
    (DoubleCoset.eq K K _ _).mpr ⟨k.val,mem,1,K.one_mem,by rw [mul_one]⟩ |>.symm
  rw [hu,hv,cell,cell] at same
  refine ⟨i,j,same,?_⟩
  have eq := signed_reading K hc incl L (a+a) ne mem
  let P := sheetValueAt K L (testValue K) hc
  have non : P (k.val*b) ≠ P b :=
    sub_ne_zero.mp (eq.trans_ne (neg_ne_zero.mpr (scale_ne b)))
  rw [hu,hv] at non
  unfold P at non
  rw [sheet_fixed K hc _ _ _ _ u.property,sheet_fixed K hc _ _ _ _ v.property] at non
  exact non

/-- Record which right sheets are on the diagonal. Every full cell
enters the window at a single cutoff. -/
def diagonalSheets : Set (Slot K) :=
  {i | testValue K (addressOf K (position K i)) = 1}

def selectedValue (s : Finset (Slot K)) (i : Slot K) : ℂ :=
  if i ∈ s then scale ℚ (position K i) else 0

def signedPart (s : Finset (Slot K)) (i : Slot K) : ℂ :=
  selectedValue K s i -
    (∑ j : Sheets K i.1.out, selectedValue K s ⟨i.1,j⟩) /
      (Fintype.card (Sheets K i.1.out) : ℂ)

theorem signed_survival {A : Surface.Variety} (M : Model A) (bad : Finset Place)
    (op : IsOpen (K : Set FiniteG)) (hc : IsCompact (K : Set FiniteG))
    (a : Thread (allDown M bad)) (L : (Stamp 1 bad →₀ ℂ) →ₗ[ℂ] ℂ) :
    ∃! h : Thread (restrictSlots K M bad op), ∀ n,
      (h.val n).1 = a.val n ∧
      (h.val n).2.val = (window K op n).filter (· ∈ diagonalSheets K) ∧
      ∀ i ∈ window K op n, sheetValueAt K L (testValue K) hc (position K i) =
        jointValue K L (position K i) + signedPart K (h.val n).2.val i := by
  let h := observeSlots K M bad op a (diagonalSheets K)
  refine ⟨h,?_,?_⟩
  · intro n
    refine ⟨rfl,rfl,?_⟩
    let S := (h.val n).2.val
    have read (i : Slot K) (hi : i ∈ window K op n) :
        selectedValue K S i = sampleSheet K (testValue K) (position K i) := by
      have eq : i ∈ S ↔ testValue K (addressOf K (position K i)) = 1 := by
        change i ∈ (window K op n).filter (· ∈ diagonalSheets K) ↔ _
        rw [Finset.mem_filter,and_iff_right hi]
        rfl
      rw [selectedValue,sampleSheet]
      by_cases mem : i ∈ S
      · rw [if_pos mem,eq.mp mem,mul_one]
      have zero : testValue K (addressOf K (position K i)) = 0 := by
        unfold testValue
        exact if_neg fun hit => mem (eq.mpr (if_pos hit))
      rw [if_neg mem,zero,mul_zero]
    intro i hi
    have all (j : Sheets K i.1.out) : (⟨i.1,j⟩ : Slot K) ∈ window K op n :=
      (in_window K op n _).mpr ((in_window K op n i).mp hi)
    let F := sampleSheet K (testValue K)
    have total : ∑ j : Sheets K i.1.out, selectedValue K S ⟨i.1,j⟩ =
        (Fintype.card (Sheets K i.1.out) : ℂ) *
          ATG.average K F (sample_fixed K hc _) (position K i) := by
      rw [position,average_eq K F (sample_fixed K hc _) (step_cell K i.1.out i.2),
        ← sheet_average K F (sample_fixed K hc _)]
      exact Finset.sum_congr rfl fun j _ => read _ (all j)
    rw [sheetValueAt,signedPart,read i hi,total,mul_div_cancel_left₀ _ (sheet_nonzero K _)]
  intro b eq
  exact Subtype.ext (funext fun n => Prod.ext (eq n).1 (Subtype.ext (eq n).2.1))

/-- The two columns are the mean section and the section retaining
individual sheets. The first row reads the mark. The second records a
within-cell difference. The entries are values on actual sections. -/
def sampleMatrix (z : FrameOrbit ℚ) (f g : sections K) (i j : Slot K) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![f.val z 1, g.val z 1;
    f.val z (position K i) - f.val z (position K j),
    g.val z (position K i) - g.val z (position K j)]

theorem signed_minor {p : ℕ} {bad : Finset (Surface.Place ℚ)}
    (op : IsOpen (K : Set FiniteG)) (hc : IsCompact (K : Set FiniteG))
    (incl : K ≤ Places.integralLevel ℚ) (L : (Stamp p bad →₀ ℂ) →ₗ[ℂ] ℂ)
    (z : FrameOrbit ℚ) (f g : sections K) (one : f.val z 1 = 1)
    (mean : f.val z = jointValue K L)
    (detail : g.val z = sheetValueAt K L (testValue K) hc) :
    ∃ i j : Slot K, i.1 = j.1 ∧ (sampleMatrix K z f g i j).det ≠ 0 ∧
      g.val z (position K i) ≠ g.val z (position K j) ∧
      ∀ w : List FiniteG, ∑ a, (g-f).val z (endpoint K w a) = 0 := by
  obtain ⟨i,j,cell,hit⟩ := distinguish K op hc incl L
  have same : f.val z (position K i) = f.val z (position K j) := by
    have e : DoubleCoset.mk K K (position K i) = DoubleCoset.mk K K (position K j) := by
      rw [cell_position,cell_position,cell]
    have eq := average_eq K (f.val z) (f.property.2.1 z) e
    have wipe (b) := sub_eq_zero.mp (stamp_uniform K hc f z L mean b)
    exact (wipe _).trans (eq.trans (wipe _).symm)
  rw [← detail] at hit
  refine ⟨i,j,cell,?_,hit,?_⟩
  · simpa [sampleMatrix,det_fin_two,one,same] using sub_ne_zero.mpr hit
  intro w
  change ∑ a, (g.val z (endpoint K w a) - f.val z (endpoint K w a)) = 0
  rw [Finset.sum_sub_distrib,detail,mean,sheet_totals K hc _ _ _ (history_transport K w),sub_self]

#print axioms signed_minor
#print axioms distinguish
#print axioms signed_survival
#print axioms test_shear
#print axioms signed_reading
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts
