/- Ravel Project, various models
Scalar return: the connecting morphism in (5), derived from the
cochain sequence. References in docs/AbelianSurfaces.md. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Coefficients
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Assembly

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
namespace SmallExtension

variable (S : SmallExtension)

/-- Compute the connecting morphism using any cochain lift. -/
theorem connecting (i : ℤ) (z : S.R i) (cyc : S.dr i z = 0) :
    ∃ m l, S.drop i m = z ∧ S.put (i+1) l = S.dm i m ∧ S.dl (i+1) l = 0 := by
  obtain ⟨m,hm⟩ := S.onto i z
  have van : S.drop (i+1) (S.dm i m) = 0 := by rw [S.compR,hm,cyc]
  obtain ⟨l,hl⟩ := S.middle (i+1) _ van
  refine ⟨m,l,hm,hl,S.inj _ ?_⟩
  rw [S.compL,hl,S.square,map_zero]

/-- Changing the choice of lift changes the connecting representative
by a coboundary. -/
theorem independent (i : ℤ) {m n : S.M i} {a b : S.L (i+1)}
    (same : S.drop i m = S.drop i n)
    (left : S.put (i+1) a = S.dm i m) (right : S.put (i+1) b = S.dm i n) :
    ∃ t, S.dl i t = a-b := by
  obtain ⟨t,h⟩ := S.middle i (m-n) (by rw [map_sub,same,sub_self])
  exact ⟨t,S.inj _ (by rw [S.compL,h,map_sub,map_sub,left,right])⟩

/-- Exactness of the support row at the closed cell. This is constructive
at the cochain level: subtract the primitive of the connecting class. -/
theorem lift_iff (i : ℤ) {z : S.R i} {m : S.M i} {l : S.L (i+1)}
    (hm : S.drop i m = z) (hl : S.put (i+1) l = S.dm i m) :
    (∃ t, S.dl i t = l) ↔ ∃ u, S.drop i u = z ∧ S.dm i u = 0 := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨m-S.put i t,by rw [map_sub,S.zero,sub_zero,hm],
      by rw [map_sub,← S.compL,hl,sub_self]⟩
  · rintro ⟨u,hu,closed⟩
    obtain ⟨t,h⟩ := S.independent i (hm.trans hu.symm) hl
      (show S.put (i+1) 0 = S.dm i u by rw [map_zero,closed])
    exact ⟨t,by simpa using h⟩

/-- Exactness on the represented class spaces. The vanishing test
is on the adjacent complex, not the image of proper sections. -/
theorem support_row {U V W : Type} [Zero W] (i : ℤ)
    (mid : S.M i → U) (right : S.R i → V) (left : S.L (i+1) → W)
    (inc : U → V) (edge : V → W)
    (rep : ∀ v, ∃ z, S.dr i z = 0 ∧ right z = v)
    (induced : ∀ m, S.dm i m = 0 → inc (mid m) = right (S.drop i m))
    (connect : ∀ m l, S.put (i+1) l = S.dm i m →
      edge (right (S.drop i m)) = left l)
    (zeroClass : ∀ l, S.dl (i+1) l = 0 → left l = 0 → ∃ t, S.dl i t = l)
    (v : V) (closed : edge v = 0) : ∃ u, inc u = v := by
  obtain ⟨z,cyc,rfl⟩ := rep v
  obtain ⟨m,l,hm,hl,cy⟩ := S.connecting i z cyc
  have zc := connect m l hl
  rw [hm,closed] at zc
  obtain ⟨u,hu,cu⟩ := (S.lift_iff i hm hl).mp (zeroClass l cy zc.symm)
  exact ⟨mid u,by rw [induced u cu,hu]⟩

/-- Injectivity of the proper-section map by vanishing on the adjacent
cell in degree zero. -/
theorem support_injective {U V : Type} [AddCommGroup U] [AddCommGroup V] (i : ℤ)
    (mid : S.M (i+1) → U) (right : S.R (i+1) → V)
    (inc : U →+ V)
    (rep : ∀ u, ∃ m, S.dm (i+1) m = 0 ∧ mid m = u)
    (induced : ∀ m, S.dm (i+1) m = 0 → inc (mid m) = right (S.drop _ m))
    (van : ∀ r, S.dr (i+1) r = 0 → right r = 0 → ∃ s, r = S.dr i s)
    (zeroClass : ∀ m, (∃ z, S.dm i z = m) → mid m = 0)
    (adj : ∀ l, S.dl (i+1) l = 0 → ∃ t, S.dl i t = l) :
    Function.Injective inc := by
  intro a b e
  obtain ⟨m,cyc,hm⟩ := rep (a-b)
  have z : right (S.drop _ m) = 0 := by rw [← induced _ cyc,hm,map_sub,e,sub_self]
  have cl : S.dr (i+1) (S.drop _ m) = 0 := by rw [← S.compR,cyc,map_zero]
  obtain ⟨l,lc,v,hv⟩ := S.kernel i m cyc (van _ cl z)
  obtain ⟨t,ht⟩ := adj l lc
  apply sub_eq_zero.mp
  rw [← hm]
  exact zeroClass m ⟨v+S.put i t,by rw [map_add,← S.compL,ht,← hv,sub_add_cancel]⟩

end SmallExtension

/-- The finite spanning list can be selected from actual test words
even when the whole set of words is infinite. -/
theorem finite_tests {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [IsNoetherian R M] (words : Set M) :
    ∃ s : Finset M, ↑s ⊆ words ∧
      ∀ x ∈ words, ∃ a : s → R, ∑ i : s, a i • i.val = x := by
  classical
  obtain ⟨s,sub,eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R:=R) words).mp
    (IsNoetherian.noetherian _)
  refine ⟨s,sub,fun x hx => ?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun R).mp
  have r : Set.range (fun i : s => i.val) = (s : Set M) := by ext; simp
  rw [r,← eq]
  exact Submodule.subset_span hx

/-- The same finite words suffice after any specialization, including
non-flat ones. -/
theorem finite_tests_specialize {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [IsNoetherian R M] (words : Set M) :
    ∃ s : Finset M, ↑s ⊆ words ∧
      ∀ {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
        (φ : R →+* A) (f : M →ₛₗ[φ] V) (x : M), x ∈ words →
         f x ∈ Submodule.span A (f '' (s : Set M)) := by
  classical
  obtain ⟨s,sub,h⟩ := finite_tests (R:=R) words
  refine ⟨s,sub,?_⟩
  intro A V ra vg va φ f x hx
  obtain ⟨a,rfl⟩ := h x hx
  rw [map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,i.property,rfl⟩)
end Foundations.NumberTheory.AbelianSurfaces.Scalar
