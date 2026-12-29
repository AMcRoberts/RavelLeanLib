import research.WilsonComponents

/-! Two subspaces of actual sections. A test may move a whole subspace
to the other component. This is independent of the representation of
a section as a combination of the Wilson records. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.Collective
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram SheetSelection
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer

def positive (u : Component) := ∃ q : ℚˣ, 0 < (q.val : ℝ) ∧ u = rational q

theorem positive.mul {a b : Component} (ha : positive a) (hb : positive b) :
    positive (a*b) := by
  obtain ⟨q,hq,rfl⟩ := ha
  obtain ⟨s,hs,rfl⟩ := hb
  exact ⟨q*s,by rw [Units.val_mul,Rat.cast_mul]; exact mul_pos hq hs,(map_mul rational q s).symm⟩

theorem positive.erase {a b : Component} (ha : positive a)
    {g : Global ℚ} (h : supported (a*b) g) : supported b g := by
  obtain ⟨q,hq,rfl⟩ := ha
  obtain ⟨c,eq,r,pos,time⟩ := h
  refine ⟨c/q,?_,(q.val:ℝ)*r,mul_pos hq pos,?_⟩
  · rw [map_div,eq_div_iff_mul_eq',mul_assoc, mul_comm b,eq]
  rw [time,Units.val_div_eq_div_val,Rat.cast_div,← mul_assoc,div_mul_cancel₀ _ hq.ne']

theorem carry_support {b : Component} {g : Global ℚ} {s k : GroupAt}
    (hk : k ∈ principalFour) (h : supported b (g*(1,k*s))) :
    supported (component s * b) g := by
  obtain ⟨q,eq,r,hr,tm⟩ := h
  change component (g.2*(k*s)) * b = _ at eq
  change realAt (g.1*1) = _ at tm
  rw [map_mul,map_mul,level_one _ hk,_root_.one_mul (component s),mul_assoc] at eq
  rw [mul_one] at tm
  exact ⟨q,eq,r,hr,tm⟩

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (v : Surface.Away ℚ p bad)
abbrev other := component (symbol v false)

theorem negative (flip : ChangesClass v) : ¬ positive (other v) := by
  rintro ⟨q,pos,e⟩
  exact flip.2 (residue_one v flip.1 q pos e)

theorem classify (flip : ChangesClass v) {a : Component} (ha : RationalClass a) :
    positive a ∨ ∃ r, positive r ∧ a = r * other v := by
  by_cases pos : positive a
  · exact Or.inl pos
  right
  obtain ⟨q,hq⟩ := ha
  obtain ⟨r,hr⟩ := spin_class v
  have qneg : (q.val : ℝ) < 0 := lt_of_le_of_ne
    (le_of_not_gt fun h => pos ⟨q,h,hq⟩) (by exact_mod_cast q.ne_zero)
  have rneg : (r.val : ℝ) < 0 := lt_of_le_of_ne
    (le_of_not_gt fun h => negative v flip ⟨r,h,hr⟩) (by exact_mod_cast r.ne_zero)
  refine ⟨rational (q/r),⟨q/r,?_,rfl⟩,?_⟩
  · rw [Units.val_div_eq_div_val,Rat.cast_div]
    exact div_pos_of_neg_of_neg qneg rneg
  unfold other
  rw [hq,hr,← map_mul,div_mul_cancel]

theorem disjoint_support (flip : ChangesClass v) (g : Global ℚ) :
    supported 1 g → ¬ supported (other v) g := by
  intro h ht
  have next : supported 1 (g*(1,symbol v false)) := by
    obtain ⟨q,e,r,pos,tm⟩ := ht
    refine ⟨q,?_,r,pos,?_⟩
    · change component (g.2 * symbol v false)*1 = _
      rw [_root_.mul_one (component _),map_mul]
      exact e
    change realAt (g.1*1) = _
    rw [mul_one,tm]
  exact negative v flip (same_arch h next)

variable (t : ℕ → GroupAt) (N : ℕ)

def sector (u : Component) : Submodule ℂ (MultiPrime.Lift t N) where
  carrier := {x | ∀ g, ¬ supported u g → adelic (level t N) x.val g = 0}
  zero_mem' := by intro g _; rw [Submodule.coe_zero,map_zero]; rfl
  add_mem' := by
    intro x y hx hy g h
    rw [Submodule.coe_add,map_add,Pi.add_apply,hx g h,hy g h,add_zero]
  smul_mem' := by
    intro a x hx g h
    rw [Submodule.coe_smul_of_tower,map_smul,Pi.smul_apply,hx g h,smul_zero]

theorem erase_sector {a b : Component} (h : positive a) :
    sector t N (a*b) ≤ sector t N b :=
  fun _ hx g hg => hx g (mt h.erase hg)

theorem sector_disjoint (flip : ChangesClass v) :
    Disjoint (sector t N 1) (sector t N (other v)) := by
  apply disjoint_iff.mpr
  apply bot_unique
  intro x hx
  change x = 0
  apply Subtype.ext
  apply adelic_injective
  rw [Submodule.coe_zero,map_zero]
  funext g
  by_cases h : supported 1 g
  · exact hx.2 g (disjoint_support v flip g h)
  exact hx.1 g h

theorem sector_action (a : GroupAt) {b : Component} {x : MultiPrime.Lift t N}
    (hx : x ∈ sector t N b) :
    analyticHecke (level t N) a x ∈ sector t N (component a*b) := by
  intro g hg
  let L := level t N
  have full : Function.Bijective (fun j : Sheets L a =>
      (QuotientGroup.mk (Quotient.out j) : Sheets L a)) := by
    rw [show (fun j : Sheets L a => (QuotientGroup.mk (Quotient.out j) : Sheets L a)) =
      id from funext fun _ => Quotient.out_eq' _]
    exact Function.bijective_id
  change adelic L (sectionHecke L a x.val) g = 0
  rw [section_translation L a _ full,Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have sub : L ≤ principalFour := inf_le_left
  exact hx (g*(1,(Quotient.out j).val*a))
    (mt (carry_support (sub (Quotient.out j).property)) hg)

theorem sector_cases (flip : ChangesClass v) (w : Paths t N)
    (h : RationalClass (component (move t N w))) :
    translated t N w ∈ sector t N 1 ∨ translated t N w ∈ sector t N (other v) := by
  have active : translated t N w ∈ sector t N (component (move t N w)) :=
    fun g absent => not_not.mp (mt (translate_support (move t N) w g) absent)
  rcases classify v flip h with pos | ⟨r,pos,e⟩
  · left
    apply erase_sector t N pos
    rw [_root_.mul_one (component _)]
    exact active
  right
  apply erase_sector t N pos
  rw [← e]
  exact active

#print axioms classify
#print axioms sector_disjoint
#print axioms sector_action
#print axioms sector_cases
end
end Foundations.Logic.Survival.ExactWilson.Local.Collective
