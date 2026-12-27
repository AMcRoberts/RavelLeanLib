import Foundations.NumberTheory.AbelianSurfaces.ATG.Joint
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped NumberField.AdeleRing RestrictedProduct

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)}

theorem coordinates_ext {a b : FiniteG} (eq : ∀ w, coordinates w a = coordinates w b) :
    a = b := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    ext i j : 1
    apply Subtype.ext
    funext w
    exact congrFun (congrFun (congrArg Prod.fst (eq w)) i) j
  · apply Units.ext
    apply Subtype.ext
    funext w
    exact congrArg Prod.snd (eq w)

theorem off_prime (v : Good p bad) (w : Prime) (ne : w ≠ placeOf v) (j : Fin 3) :
    coordinates w (heckeElement ℚ p bad (v,j)) = 1 := by
  have eq : evAt w (localUniformizer ℚ v.val).val = 1 :=
    RestrictedProduct.mulSingle_eq_of_ne (fun a : Prime => a.adicCompletionIntegers ℚ) _ ne
  apply Prod.ext
  · ext i l
    by_cases same : i = l
    · subst l
      rcases i with a | a <;> fin_cases a <;> fin_cases j <;>
        simp [coordinates,heckeElement,diagonalSimilitude_matrix,pow_two,eq]
    · fin_cases j <;> simp [coordinates,heckeElement,diagonalSimilitude_matrix,same]
  · fin_cases j <;> simp [coordinates,heckeElement,diagonalSimilitude_multiplier,pow_two,eq]

theorem away_conjugate (i : Label p bad) (w : Prime) (ne : w ≠ placeOf i.1) (k : FiniteG) :
    coordinates w (k * heckeElement ℚ p bad i * k⁻¹) = 1 := by
  obtain ⟨v,j⟩ := i
  rw [coordinates_mul,coordinates_mul,off_prime v w ne j,mul_one,← coordinates_mul,
    mul_inv_cancel,coordinates_one]

theorem independent_conjugates (i j : Label p bad) (diff : i.1 ≠ j.1) (g h : FiniteG) :
    Commute (g * heckeElement ℚ p bad i * g⁻¹) (h * heckeElement ℚ p bad j * h⁻¹) := by
  apply coordinates_ext
  intro w
  conv_lhs => rw [coordinates_mul]
  conv_rhs => rw [coordinates_mul]
  by_cases e : w = placeOf i.1
  · have ne : w ≠ placeOf j.1 := fun eq => diff (place_inj (e.symm.trans eq))
    rw [away_conjugate j w ne,mul_one,one_mul]
  · rw [away_conjugate i w e,one_mul,mul_one]

variable {B : Type} [Group B] (K : Subgroup B)

def conjugateStep (x : B) (s : Sheets K x) := s.out.val * x * s.out.val⁻¹

/-- Reindex the second sheet by the residual of the first. -/
theorem resolve_pair (x y : B) :
    ∃ P : Equiv.Perm (Sheets K x × Sheets K y), ∀ z, ∃ l : K,
      stepAt K x z.1 * stepAt K y z.2 =
        conjugateStep K x (P z).1 * conjugateStep K y (P z).2 * l.val := by
  choose d hd using fun i : Sheets K x => step_transport K y i.out
  let P : Equiv.Perm (Sheets K x × Sheets K y) :=
    { toFun := fun z => (z.1,d z.1 z.2)
      invFun := fun z => (z.1,(d z.1).symm z.2)
      left_inv := by rintro ⟨a,b⟩; simp
      right_inv := by rintro ⟨a,b⟩; simp }
  refine ⟨P,?_⟩
  rintro ⟨a,b⟩
  obtain ⟨l,eq⟩ := hd a b
  refine ⟨(d a b).out * l,?_⟩
  change stepAt K x a * stepAt K y b =
    conjugateStep K x a * conjugateStep K y (d a b) * ((d a b).out * l).val
  have e (u : B) (s : Sheets K u) : conjugateStep K u s * s.out.val = stepAt K u s :=
    inv_mul_cancel_right _ _
  rw [Subgroup.coe_mul,mul_assoc,← mul_assoc (conjugateStep K y _),e,← eq,← mul_assoc,e]

theorem exchange_pair (x y : B)
    (indep : ∀ g h, Commute (g*x*g⁻¹) (h*y*h⁻¹)) :
    ∃ P : (Sheets K x × Sheets K y) ≃ (Sheets K y × Sheets K x),
      ∀ z, ∃ k : K, stepAt K x z.1 * stepAt K y z.2 =
        stepAt K y (P z).1 * stepAt K x (P z).2 * k.val := by
  obtain ⟨A,a⟩ := resolve_pair K x y
  obtain ⟨B',b⟩ := resolve_pair K y x
  let P := A.trans ((Equiv.prodComm _ _).trans B'.symm)
  refine ⟨P,fun z => ?_⟩
  obtain ⟨l,hl⟩ := a z
  obtain ⟨r,hr⟩ := b (P z)
  have h : B' (P z) = ((A z).2,(A z).1) := B'.apply_symm_apply _
  rw [h] at hr
  have e : Commute (conjugateStep K x (A z).1) (conjugateStep K y (A z).2) := indep _ _
  refine ⟨r⁻¹*l,?_⟩
  rw [hl,hr,e.eq]
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,mul_inv_cancel_left]

/-- Prefixes carry a bijection of their actual histories and one residual
level element per matched pair. This relation is stable under future cuts. -/
def MatchRows (x y : List B) : Prop :=
  ∃ e : History K x ≃ History K y, ∀ i, ∃ l : K, endpoint K x i = endpoint K y (e i) * l.val

theorem match_refl (x : List B) : MatchRows K x x :=
  ⟨Equiv.refl _,fun _ => ⟨1,(mul_one _).symm⟩⟩

theorem match_trans {x y z : List B} (h : MatchRows K x y) (g : MatchRows K y z) :
    MatchRows K x z := by
  obtain ⟨E,he⟩ := h
  obtain ⟨D,hd⟩ := g
  refine ⟨E.trans D,fun i => ?_⟩
  obtain ⟨l,hl⟩ := he i
  obtain ⟨r,hr⟩ := hd (E i)
  exact ⟨r*l,by rw [hl,hr,mul_assoc]; rfl⟩

theorem match_cons (a : B) {x y : List B} (h : MatchRows K x y) :
    MatchRows K (a::x) (a::y) := by
  obtain ⟨E,he⟩ := h
  refine ⟨Equiv.prodCongr (Equiv.refl (Sheets K a)) E,fun i => ?_⟩
  obtain ⟨l,hl⟩ := he i.2
  refine ⟨l,?_⟩
  change stepAt K a i.1 * endpoint K x i.2 = stepAt K a i.1 * endpoint K y (E i.2) * l.val
  rw [hl,mul_assoc]

/-- Reindex a dependent family of continuations without conflating
histories which land on the same endpoint. -/
def follow {I J D : Type} (e : I ≃ J) (a : I → Equiv.Perm D) : I × D ≃ J × D where
  toFun z := (e z.1,a z.1 z.2)
  invFun z := (e.symm z.1,(a (e.symm z.1)).symm z.2)
  left_inv := by rintro ⟨i,j⟩; simp
  right_inv := by rintro ⟨i,j⟩; simp

def attachTwo (x y : B) (w : List B) :
    History K (x::y::w) ≃ (Sheets K x × Sheets K y) × History K w :=
  (Equiv.prodAssoc _ _ _).symm

theorem exchange_suffix (x y : B) (w : List B)
    (indep : ∀ g h, Commute (g*x*g⁻¹) (h*y*h⁻¹)) :
    MatchRows K (x::y::w) (y::x::w) := by
  obtain ⟨P,hp⟩ := exchange_pair K x y indep
  choose k hk using hp
  choose D hd using fun i => history_transport K w (k i)
  let E := (attachTwo K x y w).trans ((follow P D).trans (attachTwo K y x w).symm)
  refine ⟨E,fun i => ?_⟩
  let p := (i.1,i.2.1)
  obtain ⟨l,hl⟩ := hd p i.2.2
  refine ⟨l,?_⟩
  change stepAt K x p.1 * (stepAt K y p.2 * endpoint K w i.2.2) =
    (stepAt K y (P p).1 * (stepAt K x (P p).2 * endpoint K w (D p i.2.2))) * l.val
  rw [← mul_assoc,hk p,mul_assoc,hl]
  simp only [mul_assoc]

def cutEquiv : (x w : List B) → History K (x ++ w) ≃ History K x × History K w
  | [], _ => (Equiv.punitProd _).symm
  | a::x,w =>
    ((Equiv.refl (Sheets K a)).prodCongr (cutEquiv x w)).trans (Equiv.prodAssoc _ _ _).symm

theorem cut_eq (x w : List B) (i : History K (x ++ w)) :
    cutEquiv K x w i = split K x w i := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    exact congrArg (fun z : History K x × History K w => ((i.1,z.1),z.2)) (ih i.2)

theorem cut_endpoint (x w : List B) (i : History K (x ++ w)) :
    endpoint K (x ++ w) i =
      endpoint K x (cutEquiv K x w i).1 * endpoint K w (cutEquiv K x w i).2 := by
  induction x with
  | nil => exact (one_mul _).symm
  | cons a x ih =>
    change stepAt K a i.1 * endpoint K (x ++ w) i.2 =
      (stepAt K a i.1 * endpoint K x (cutEquiv K x w i.2).1) *
        endpoint K w (cutEquiv K x w i.2).2
    rw [ih,mul_assoc]

/-- Extend the specified matching. Exactly the same prefix appears
after projecting the extended matching back to the original cut. -/
theorem extend_matching {x y : List B} (E : History K x ≃ History K y)
    (law : ∀ i, ∃ k : K, endpoint K x i = endpoint K y (E i) * k.val) (w : List B) :
    ∃ F : History K (x ++ w) ≃ History K (y ++ w), ∀ i,
      (split K y w (F i)).1 = E (split K x w i).1 ∧
      ∃ l : K, endpoint K (x ++ w) i = endpoint K (y ++ w) (F i) * l.val := by
  choose k hk using law
  choose d hd using fun i => history_transport K w (k i)
  let F := (cutEquiv K x w).trans ((follow E d).trans (cutEquiv K y w).symm)
  refine ⟨F,fun i => ?_⟩
  let p := cutEquiv K x w i
  have eq : cutEquiv K y w (F i) = (E p.1,d p.1 p.2) := (cutEquiv K y w).apply_symm_apply _
  obtain ⟨l,hl⟩ := hd p.1 p.2
  refine ⟨?_,l,?_⟩
  · rw [← cut_eq,← cut_eq,eq]
  · rw [cut_endpoint,cut_endpoint,eq]
    change endpoint K x p.1 * endpoint K w p.2 =
      endpoint K y (E p.1) * endpoint K w (d p.1 p.2) * l.val
    rw [hk,mul_assoc,hl,mul_assoc]
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

