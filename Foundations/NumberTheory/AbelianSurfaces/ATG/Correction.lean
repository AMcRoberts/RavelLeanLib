import Foundations.NumberTheory.AbelianSurfaces.ATG.Interpolation
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)}
    (K : Subgroup FiniteG) [∀ a, Fintype (Sheets K a)] (compact : IsCompact (K : Set FiniteG))
    (c : Label p bad → ℂ) (U : Good p bad → ℝ → ℂ)

/-- The correction vanishes on the first layer and at every even order. -/
def impulse (b : FiniteG) (v : Good p bad) :=
  if mode K v b = 1 then U v (heightAt K compact v b) else 0

def corrected (b : FiniteG) :=
  amplitude K c b + scale ℚ b * ∑ᶠ v, impulse K compact U b v

def InitialZero : Prop := ∀ v x, x ≤ crest K compact v 1 → U v x = 0

theorem corrected_level (b k : FiniteG) (hk : k ∈ K) :
    corrected K compact c U (b*k) = corrected K compact c U b := by
  have keep (v : Good p bad) : mode K v (b*k) = mode K v b := by
    simpa using mode_level K compact v b 1 ⟨k,hk⟩
  have hp (v : Good p bad) : heightAt K compact v (b*k) = heightAt K compact v b :=
    height_level K compact v b ⟨k,hk⟩
  simp only [corrected,amplitude_level K compact c _ _ hk,impulse,keep,hp,map_mul,
    scale_level K compact _ hk,mul_one]

theorem corrected_rat : CentralLaw (corrected K compact c U) := by
  intro g r h b
  have eq (v : Good p bad) : impulse K compact U (finiteMap ℚ g * b) v =
      impulse K compact U b v := by
    have cent := scalar_finite_central g r h
    have sc := local_rat g r h (placeOf v)
    rw [impulse,scalar_mode K v _ cent sc,height_scalar K compact v _ cent sc,impulse]
  simp only [corrected,eq,mul_add,← mul_assoc,← scale_central g r h b,
    ← amplitude_rational K c g r h b]

theorem corrected_center (central : CentralData K c) (b : FiniteG) (v : Good p bad) :
    corrected K compact c U (b * heckeElement ℚ p bad (v,0)) =
      part K c (v,0) * corrected K compact c U b := by
  let z := heckeElement ℚ p bad (v,0)
  have keep (u : Good p bad) : impulse K compact U (b*z) u = impulse K compact U b u := by
    have cent := central_commutes p bad v
    have sc := local_central v (placeOf u)
    rw [impulse,Subgroup.mem_center_iff.mp cent,scalar_mode K u _ cent sc,
      height_scalar K compact u _ cent sc,impulse]
  have eq : part K c (v,0) = scale ℚ z :=
    (div_eq_one_iff_eq (scale_ne _)).mp (relative_zero K c central v)
  rw [corrected,amplitude_center K c central,corrected,mul_add,map_mul,eq]
  simp only [keep,z]
  ring

def Clean (b : FiniteG) : Prop := ∀ v, impulse K compact U b v = 0

omit [∀ a, Fintype (Sheets K a)] in
theorem clean_one : Clean K compact U 1 := by
  intro v
  simp [impulse,mode_identity]

theorem clean_read {b : FiniteG} (good : Clean K compact U b) :
    corrected K compact c U b = amplitude K c b := by
  simp [corrected,good _]

theorem clean_child (init : InitialZero K compact U) (b : FiniteG) (good : Clean K compact U b)
    (v : Good p bad) (j : Fin 3) (k : K) (fresh : Unused K v b) :
    Clean K compact U (b * (k.val * heckeElement ℚ p bad (v,j))) := by
  intro u
  by_cases eq : u = v
  · subst u
    rw [impulse,mode_here K compact v j b k fresh]
    split
    · rename_i hj
      subst j
      obtain ⟨l,hl⟩ := fresh
      apply init
      apply le_of_eq_of_le _ (first_level K compact v (l*k))
      apply height_local
      simp only [Subgroup.coe_mul,coordinates_mul,hl,mul_assoc]
    · rfl
  · have h : heightAt K compact u (b * (k.val * heckeElement ℚ p bad (v,j))) =
        heightAt K compact u b := by
      refine Eq.trans (height_local K compact u ?_) (height_level K compact u b k)
      rw [coordinates_mul,coordinates_mul,off_place v u eq,mul_one,coordinates_mul]
    rw [impulse,h,mode_away K compact v u eq]
    exact good u

theorem clean_word (init : InitialZero K compact U) (w : List (Label p bad)) (b : FiniteG)
    (good : Clean K compact U b) (nd : DistinctPlaces w)
    (fresh : ∀ i ∈ w, Unused K i.1 b)
    (u : History K (w.map (heckeElement ℚ p bad))) :
    Clean K compact U (b * endpoint K (w.map (heckeElement ℚ p bad)) u) := by
  induction w generalizing b with
  | nil => change Clean K compact U (b*1); rwa [mul_one]
  | cons i w ih =>
    obtain ⟨v,j⟩ := i
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
    let k := u.1.out
    change Clean K compact U (b * (k.val * heckeElement ℚ p bad (v,j) * endpoint K _ u.2))
    rw [← mul_assoc]
    refine ih _ (clean_child K compact U init b good v j k (fresh _ List.mem_cons_self)) nd ?_ _
    intro i hi
    have ne : i.1 ≠ v := fun e => miss (List.mem_map.mpr ⟨i,hi,e⟩)
    exact unused_away K v i.1 ne j b k (fresh i (List.mem_cons_of_mem _ hi))

theorem corrected_word (central : CentralData K c) (init : InitialZero K compact U)
    (w : List (Label p bad)) (nd : DistinctPlaces w) :
    ∑ u, corrected K compact c U (endpoint K (w.map (heckeElement ℚ p bad)) u) =
      (w.map c).prod := by
  have h := fresh_word K compact c central w 1 (finite_one K) nd (fun i _ => unused_one K i.1)
  rw [amplitude_one K c central,mul_one] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro u _
  have clean := clean_word K compact U init w 1 (clean_one K compact U) nd
    (fun i _ => unused_one K i.1) u
  rw [← clean_read K compact c U clean,one_mul]

def required (v : Good p bad) (m : ℕ) :=
  (c (v,1)^m - ∑ i, amplitude K c (spinPath K v m i)) /
    scale ℚ (heckeElement ℚ p bad (v,1)) ^ m

theorem odd_change (v : Good p bad) (m : ℕ) (odd : m % 2 = 1) :
    ∑ i, corrected K compact c U (spinPath K v m i) =
      (∑ i, amplitude K c (spinPath K v m i)) +
        scale ℚ (heckeElement ℚ p bad (v,1)) ^ m *
        ∑ i, U v (heightAt K compact v (spinPath K v m i)) := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨sc,ord,off⟩ := path_data K compact v m i
  have mid : mode K v (spinPath K v m i) = 1 := by rw [mode,if_pos (by omega)]
  rw [corrected,sc,finsum_eq_single _ v]
  · rw [impulse,if_pos mid]
  · intro u ne
    simp [impulse,off u ne]

theorem all_odd (central : CentralData K c) :
    ∃ V : Good p bad → ℝ → ℂ, InitialZero K compact V ∧
      ∀ v : Good p bad, ∀ m : ℕ, m % 2 = 1 →
        ∑ i, corrected K compact c V (spinPath K v m i) = c (v,1) ^ m := by
  choose V init hit using fun v : Good p bad => row_interpolation K compact v (required K c v)
  refine ⟨V,init,fun v m odd => ?_⟩
  rw [odd_change K compact c V v m odd]
  by_cases one : m = 1
  · subst m
    have van (i : Fin (spinRow K v 1).length) :
        V v (heightAt K compact v (spinPath K v 1 i)) = 0 := init v _ (below_crest K compact v 1 i)
    simp only [van,Finset.sum_const_zero,mul_zero,add_zero,odd_sum K compact c v central 1 odd,
      pow_one,count_relative K c]
  · obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
    rw [hit v n,required,mul_div_cancel₀ _ (pow_ne_zero _ (scale_ne _))]
    ring
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

