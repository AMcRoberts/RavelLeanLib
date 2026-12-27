import Foundations.NumberTheory.AbelianSurfaces.ATG.Repeat
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (K : Subgroup FiniteG)
    (compact : IsCompact (K : Set FiniteG)) (v : Good p bad)

def relativeSize (b : FiniteG) := (probe 1 v b)^2 / modulus (placeOf v) b

theorem modulus_pos (b : FiniteG) : 0 < modulus (placeOf v) b := by
  apply norm_pos_iff.mpr
  intro h
  have nz := left_ne_zero_of_mul ((adelic_inv (placeOf v) (multiplier _ b)).trans_ne one_ne_zero)
  exact nz (by rw [h,map_zero])

include compact in
theorem size_max (b : FiniteG) :
    ∃ k : K, ∀ l : K, relativeSize v (b*l.val) ≤ relativeSize v (b*k.val) := by
  have cont : Continuous (fun r : FiniteG => probe 1 v (b*r)) :=
    (probe_continuous 1 v).comp (continuous_const.mul continuous_id)
  obtain ⟨a,ha,max⟩ := compact.exists_isMaxOn ⟨1,K.one_mem⟩ cont.continuousOn
  refine ⟨⟨a,ha⟩,fun l => ?_⟩
  have e (r : K) : modulus (placeOf v) (b*r.val) = modulus (placeOf v) b := by
    rw [modulus_mul,show modulus (placeOf v) r.val = 1 from
      compact_component K compact _ r.val r.property,mul_one]
  rw [relativeSize,relativeSize,e,e]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (max l.property) 2)
    (modulus_pos v b).le

def heightAt (b : FiniteG) := relativeSize v (b * (size_max K compact v b).choose.val)

theorem height_eq (b : FiniteG) : ∃ k : K, heightAt K compact v b = relativeSize v (b*k.val) :=
  ⟨_,rfl⟩

theorem le_height (b : FiniteG) (k : K) :
    relativeSize v (b*k.val) ≤ heightAt K compact v b :=
  (size_max K compact v b).choose_spec k

theorem height_level (b : FiniteG) (k : K) :
    heightAt K compact v (b*k.val) = heightAt K compact v b := by
  apply le_antisymm
  · obtain ⟨l,hl⟩ := height_eq K compact v (b*k.val)
    rw [hl,mul_assoc]
    exact le_height K compact v b (k*l)
  · obtain ⟨l,hl⟩ := height_eq K compact v b
    have h := le_height K compact v (b*k.val) (k⁻¹*l)
    simpa only [hl,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,mul_inv_cancel_left] using h

theorem height_scalar (z : FiniteG) (cent : z ∈ Subgroup.center FiniteG)
    (sc : LocalScalar (placeOf v) z) (b : FiniteG) :
    heightAt K compact v (z*b) = heightAt K compact v b := by
  obtain ⟨a,nz,col,mu⟩ := sc
  have eq (l : K) : relativeSize v (z*b*l.val) = relativeSize v (b*l.val) := by
    rw [mul_assoc,← Subgroup.mem_center_iff.mp cent]
    have pr : probe 1 v (b*l.val*z) = probe 1 v (b*l.val) * ‖a‖ := by
      simp only [probe,inv_one,one_mul]
      change ‖(standard _ (b*l.val*z)).val (.inl 0) (.inl 0) (placeOf v)‖ = _
      rw [col,norm_mul]
      rfl
    rw [relativeSize,pr,mul_pow,modulus_mul,show modulus (placeOf v) z = ‖a‖^2 by
      rw [modulus,mu,norm_pow],mul_div_mul_right _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz))]
    rfl
  obtain ⟨l,hl⟩ := height_eq K compact v (z*b)
  obtain ⟨r,hr⟩ := height_eq K compact v b
  exact le_antisymm ((hl.trans (eq l)).le.trans (le_height K compact v b l))
    ((hr.trans (eq r).symm).le.trans (le_height K compact v (z*b) r))

theorem spin_size (a : FiniteG) :
    relativeSize v (a * heckeElement ℚ p bad (v,1)) =
      relativeSize v a / ‖(localUniformizer ℚ v.val).val (placeOf v)‖ := by
  have pr : probe 1 v (a * heckeElement ℚ p bad (v,1)) = probe 1 v a := by
    rw [probe,← mul_assoc,map_mul,Units.val_mul]
    simp [heckeElement,diagonalSimilitude_matrix,probe]
  rw [relativeSize,modulus_mul,pr,relativeSize,div_mul_eq_div_div]
  rfl

variable [∀ a, Fintype (Sheets K a)]

theorem height_child (b : FiniteG) (pos : 0 < heightAt K compact v b) :
    ∃ j, heightAt K compact v b <
      heightAt K compact v (b * move K (heckeElement ℚ p bad) (v,1) j) := by
  obtain ⟨k,hk⟩ := height_eq K compact v b
  let t := heckeElement ℚ p bad (v,1)
  obtain ⟨j,hj⟩ := (sheet_full K (heckeElement ℚ p bad) (v,1)).surjective
    (QuotientGroup.mk k)
  have e := congrArg (column K t) hj
  change column K t (QuotientGroup.mk (sheetRep K (heckeElement ℚ p bad) (v,1) j)) =
    column K t (QuotientGroup.mk k) at e
  rw [column_eq,column_eq,QuotientGroup.eq] at e
  let l : K := ⟨_,e⟩
  have same : b * move K (heckeElement ℚ p bad) (v,1) j * l.val = b*k.val*t := by
    unfold move l
    rw [mul_assoc,mul_inv_cancel_left,mul_assoc]
  have ne : 0 < ‖(localUniformizer ℚ v.val).val (placeOf v)‖ := modulus_pos v t
  refine ⟨j,lt_of_lt_of_le ?_ (le_height K compact v _ l)⟩
  rw [same,spin_size,← hk,lt_div_iff₀ ne]
  exact mul_lt_of_lt_one_right pos (uniformizer_small v.val)

theorem exists_row_max (m : ℕ) :
    ∃ i : Fin (spinRow K v m).length, ∀ j,
      heightAt K compact v (spinPath K v m j) ≤ heightAt K compact v (spinPath K v m i) := by
  have card : 0 < (spinRow K v m).length := by
    rw [spinRow,row_length]
    exact pow_pos Fintype.card_pos _
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => heightAt K compact v (spinPath K v m j)) ⟨⟨0,card⟩,Finset.mem_univ _⟩
  exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩

def crest (m : ℕ) := heightAt K compact v (spinPath K v m (exists_row_max K compact v m).choose)

theorem below_crest (m : ℕ) (i : Fin (spinRow K v m).length) :
    heightAt K compact v (spinPath K v m i) ≤ crest K compact v m :=
  (exists_row_max K compact v m).choose_spec i

theorem crest_step (m : ℕ) (pos : 0 < crest K compact v m) :
    crest K compact v m < crest K compact v (m+1) := by
  let i := (exists_row_max K compact v m).choose
  obtain ⟨j,hj⟩ := height_child K compact v (spinPath K v m i) pos
  refine hj.trans_le ?_
  have le := below_crest K compact v (m+1) (address (spinRow K v m) (i,j))
  exact (congrArg (heightAt K compact v) (path_at K (heckeElement ℚ p bad) (v,1) m i j)).symm.le.trans le

theorem crest_pos (m : ℕ) : 0 < crest K compact v m := by
  induction m with
  | zero =>
    change 0 < heightAt K compact v 1
    refine lt_of_lt_of_le ?_ (le_height K compact v 1 1)
    rw [Subgroup.coe_one,mul_one,relativeSize,probe_self,one_pow]
    exact div_pos zero_lt_one (modulus_pos v 1)
  | succ m ih => exact ih.trans (crest_step K compact v m ih)

theorem crest_strict : StrictMono (crest K compact v) :=
  strictMono_nat_of_lt_succ (fun m => crest_step K compact v m (crest_pos K compact v m))
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

