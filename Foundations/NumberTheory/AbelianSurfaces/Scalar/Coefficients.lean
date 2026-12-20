/- Ravel Project, various models
See docs/AbelianSurfaces.md. The coefficient triangles at degrees
−2, −1, 0, 1 are handled on cochain representatives. -/
import Mathlib
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
noncomputable section

/-- The relevant fragment of a short exact sequence of complexes
L → M → R. Maps are named by their source degree. -/
structure SmallExtension where
  L : ℤ → Type
  M : ℤ → Type
  R : ℤ → Type
  [lg : ∀ i, AddCommGroup (L i)]
  [mg : ∀ i, AddCommGroup (M i)]
  [rg : ∀ i, AddCommGroup (R i)]
  dl : ∀ i, L i →+ L (i+1)
  dm : ∀ i, M i →+ M (i+1)
  dr : ∀ i, R i →+ R (i+1)
  put : ∀ i, L i →+ M i
  drop : ∀ i, M i →+ R i
  inj : ∀ i, Function.Injective (put i)
  onto : ∀ i, Function.Surjective (drop i)
  zero : ∀ i v, drop i (put i v) = 0
  middle : ∀ i v, drop i v = 0 → ∃ w, put i w = v
  compL : ∀ i v, put (i+1) (dl i v) = dm i (put i v)
  compR : ∀ i v, drop (i+1) (dm i v) = dr i (drop i v)
  square : ∀ i v, dm (i+1) (dm i v) = 0

attribute [instance] SmallExtension.lg SmallExtension.mg SmallExtension.rg
namespace SmallExtension
variable (S : SmallExtension)

/-- Kernel at the middle cohomology: subtract a lifted coboundary
before lifting through put. The new representative is a cocycle. -/
theorem kernel (i : ℤ) (v : S.M (i+1)) (closed : S.dm (i+1) v = 0)
    (exact : ∃ r, S.drop (i+1) v = S.dr i r) :
    ∃ w : S.L (i+1), S.dl (i+1) w = 0 ∧ ∃ m, v - S.put (i+1) w = S.dm i m := by
  obtain ⟨r,hr⟩ := exact
  obtain ⟨m,hm⟩ := S.onto i r
  have ker : S.drop (i+1) (v-S.dm i m) = 0 := by
    rw [map_sub,S.compR,hm,hr,sub_self]
  obtain ⟨w,hw⟩ := S.middle _ _ ker
  refine ⟨w,S.inj _ ?_,m,?_⟩
  · rw [S.compL,hw,map_sub,closed,S.square,sub_self,map_zero]
  · rw [hw]; abel

/-- The vanishing one degree lower makes the first map injective
on cohomology. -/
theorem injection (i : ℤ)
    (van : ∀ r, S.dr (i+1) r = 0 → ∃ q, S.dr i q = r)
    (v : S.L (i+1+1))
    (exact : ∃ m, S.dm (i+1) m = S.put (i+1+1) v) :
    ∃ l, S.dl (i+1) l = v := by
  obtain ⟨m,hm⟩ := exact
  have cyc : S.dr (i+1) (S.drop (i+1) m) = 0 := by
    rw [← S.compR,hm,S.zero]
  obtain ⟨q,hq⟩ := van _ cyc
  obtain ⟨z,hz⟩ := S.onto i q
  have ker : S.drop (i+1) (m-S.dm i z) = 0 := by
    rw [map_sub,S.compR,hz,hq,sub_self]
  obtain ⟨l,hl⟩ := S.middle _ _ ker
  refine ⟨l,S.inj _ ?_⟩
  rw [S.compL,hl,map_sub,S.square,sub_zero,hm]

theorem propagate_vanishing (i : ℤ)
    (left : ∀ l, S.dl (i+1) l = 0 → ∃ x, S.dl i x = l)
    (right : ∀ r, S.dr (i+1) r = 0 → ∃ x, S.dr i x = r)
    (m : S.M (i+1)) (cyc : S.dm (i+1) m = 0) : ∃ x, S.dm i x = m := by
  obtain ⟨r,hr⟩ := right (S.drop _ m) (by rw [← S.compR,cyc,map_zero])
  obtain ⟨w,cw,z,hz⟩ := S.kernel i m cyc ⟨r,hr.symm⟩
  obtain ⟨l,hl⟩ := left _ cw
  refine ⟨z+S.put i l,?_⟩
  rw [map_add,← S.compL,hl,← hz,sub_add_cancel]

/-- Interface to cohomology presented by cycles and class maps.
The two equivalences are just the definitions of a zero class. -/
theorem exact_classes (i : ℤ) {A B C : Type} [Zero C]
    (left : S.L (i+1) → A) (middle : S.M (i+1) → B)
    (put : A → B) (drop : B → C)
    (rep : ∀ b, ∃ m, S.dm (i+1) m = 0 ∧ middle m = b)
    (lift : ∀ w, S.dl (i+1) w = 0 → put (left w) = middle (S.put _ w))
    (van : ∀ m, S.dm (i+1) m = 0 → drop (middle m) = 0 →
      ∃ r, S.drop (i+1) m = S.dr i r)
    (boundary : ∀ x y, (∃ m, x-y = S.dm i m) → middle x = middle y)
    (b : B) (zero : drop b = 0) : ∃ a, put a = b := by
  obtain ⟨m,cm,rfl⟩ := rep b
  obtain ⟨w,cw,bd⟩ := S.kernel i m cm (van _ cm zero)
  exact ⟨left w,(lift _ cw).trans (boundary _ _ bd).symm⟩

theorem inject_classes (i : ℤ) {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (left : S.L (i+1+1) → A) (middle : S.M (i+1+1) → B)
    (put : A →+ B)
    (rep : ∀ a, ∃ l, S.dl (i+1+1) l = 0 ∧ left l = a)
    (lift : ∀ l, S.dl (i+1+1) l = 0 → put (left l) = middle (S.put _ l))
    (van : ∀ m, middle m = 0 → ∃ z, S.dm (i+1) z = m)
    (boundary : ∀ l, (∃ z, S.dl (i+1) z = l) → left l = 0)
    (below : ∀ r, S.dr (i+1) r = 0 → ∃ q, S.dr i q = r) :
    Function.Injective put := by
  intro a b eq
  apply sub_eq_zero.mp
  obtain ⟨l,cl,hl⟩ := rep (a-b)
  have z : middle (S.put _ l) = 0 := by rw [← lift l cl,hl,map_sub,eq,sub_self]
  exact hl ▸ boundary _ (S.injection i below l (van _ z))
end SmallExtension
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar
