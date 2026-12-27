import Foundations.NumberTheory.AbelianSurfaces.ATG.MixedRows
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped NumberField.AdeleRing RestrictedProduct

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)}

theorem hecke_diagonal (i : Label p bad) :
    ∃ d, (standard _ (heckeElement ℚ p bad i)).val = Matrix.diagonal d := by
  obtain ⟨v,j⟩ := i
  fin_cases j <;> simp only [heckeElement] <;> exact ⟨_,rfl⟩

theorem events_commute (i j : Label p bad) :
    Commute (heckeElement ℚ p bad i) (heckeElement ℚ p bad j) := by
  obtain ⟨d,hd⟩ := hecke_diagonal i
  obtain ⟨e,he⟩ := hecke_diagonal j
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change (standard _ (heckeElement ℚ p bad i)).val * (standard _ (heckeElement ℚ p bad j)).val =
      (standard _ (heckeElement ℚ p bad j)).val * (standard _ (heckeElement ℚ p bad i)).val
    rw [hd,he,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    exact funext fun _ => mul_comm _ _
  · exact mul_comm _ _

theorem product_order {a b : List (Label p bad)} (e : a.Perm b) :
    (a.map (heckeElement ℚ p bad)).prod = (b.map (heckeElement ℚ p bad)).prod := by
  induction e with
  | nil => rfl
  | cons i e ih => simp [ih]
  | swap i j w => simp only [List.map_cons,List.prod_cons,← mul_assoc,(events_commute j i).eq]
  | trans _ _ ih jh => exact ih.trans jh

variable (K : Subgroup FiniteG)
theorem stamp_local (v : Good p bad) {x y : FiniteG}
    (same : coordinates (placeOf v) x = coordinates (placeOf v) y) :
    stamp K p bad x v = stamp K p bad y v := by
  ext u
  apply exists_congr
  intro l
  apply exists_congr
  intro r
  have eq : coordinates (placeOf v) (l.val*x*r.val) =
      coordinates (placeOf v) (l.val*y*r.val) := by simp only [coordinates_mul,same]
  have mat : localMatrix (placeOf v) (l.val*x*r.val) =
      localMatrix (placeOf v) (l.val*y*r.val) := congrArg Prod.fst eq
  have m : (multiplier _ (l.val*x*r.val)).val (placeOf v) =
      (multiplier _ (l.val*y*r.val)).val (placeOf v) := congrArg Prod.snd eq
  rw [Reached,Reached,mat,modulus,modulus,m]

theorem absent_place (v : Good p bad) (w : List (Label p bad))
    (absent : v ∉ w.map Prod.fst) (i : Paths K w) :
    coordinates (placeOf v) (w.map (heckeElement ℚ p bad)).prod = 1 ∧
    Unused K v (endAt K w i) := by
  induction w with
  | nil => exact ⟨coordinates_one _,unused_one K v⟩
  | cons a w ih =>
    obtain ⟨u,j⟩ := a
    rw [List.map_cons,List.mem_cons,not_or] at absent
    obtain ⟨eq,l,hl⟩ := ih absent.2 i.2
    let k := i.1.out
    constructor
    · rw [List.map_cons,List.prod_cons,coordinates_mul,eq,off_place u _ absent.1,mul_one]
    · refine ⟨k*l,?_⟩
      change coordinates (placeOf v) (k.val * heckeElement ℚ p bad (u,j) * endAt K w i.2) = _
      rw [coordinates_mul,coordinates_mul,off_place u _ absent.1,mul_one,hl,
        Subgroup.coe_mul,coordinates_mul]

theorem separated_place (v : Good p bad) (w : List (Label p bad))
    (nd : DistinctPlaces w) (i : Paths K w) :
    ∃ l r : K, coordinates (placeOf v) (endAt K w i) =
      coordinates (placeOf v) (l.val*(w.map (heckeElement ℚ p bad)).prod*r.val) := by
  induction w with
  | nil => exact ⟨1,1,by change coordinates _ 1 = coordinates _ (1*1*1); rw [one_mul,one_mul]⟩
  | cons a w ih =>
    obtain ⟨u,j⟩ := a
    obtain ⟨miss,next⟩ := List.nodup_cons.mp nd
    let k := i.1.out
    change ∃ l r : K, coordinates (placeOf v) (k.val * heckeElement ℚ p bad (u,j) * endAt K w i.2) = _
    by_cases h : v = u
    · subst u
      obtain ⟨eq,l,hl⟩ := absent_place K v w miss i.2
      refine ⟨k,l,?_⟩
      simp only [List.map_cons,List.prod_cons,coordinates_mul,hl,eq,mul_one]
    · obtain ⟨l,r,eq⟩ := ih next i.2
      refine ⟨k*l,r,?_⟩
      simp only [List.map_cons,List.prod_cons,Subgroup.coe_mul,coordinates_mul,eq,
        off_place u v h,one_mul,mul_assoc]

theorem separated_stamp (w : List (Label p bad)) (nd : DistinctPlaces w) (i : Paths K w) :
    stamp K p bad (endAt K w i) = topStamp K w := by
  funext v
  obtain ⟨l,r,h⟩ := separated_place K v w nd i
  rw [stamp_local K v h,stamp_fixed]
  rfl

variable [∀ g, Fintype (Sheets K g)]

theorem path_count (w : List (Label p bad)) :
    Fintype.card (Paths K w) = (w.map (sheetCount K (heckeElement ℚ p bad))).prod := by
  induction w with
  | nil => exact Fintype.card_unit
  | cons i w ih =>
    change Fintype.card (Sheets K (heckeElement ℚ p bad i) × Paths K w) = _
    rw [Fintype.card_prod,ih,List.map_cons,List.prod_cons]
    rfl

theorem separated_row (w : List (Label p bad)) (nd : DistinctPlaces w) :
    mixedRow K w = (w.map (sheetCount K (heckeElement ℚ p bad))).prod •
      (Finsupp.single (topStamp K w) (1:ℂ)) := by
  simp only [mixedRow,separated_stamp K w nd,Finset.sum_const,Finset.card_univ,path_count]

theorem separated_order {w s : List (Label p bad)} (nd : DistinctPlaces w) (e : s.Perm w) :
    mixedRow K s = mixedRow K w := by
  have ns : DistinctPlaces s := (e.map Prod.fst).nodup_iff.mpr nd
  rw [separated_row K w nd,separated_row K s ns,(e.map _).prod_eq,topStamp,topStamp,
    product_order e]
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

