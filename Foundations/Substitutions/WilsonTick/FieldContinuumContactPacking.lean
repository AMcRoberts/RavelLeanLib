import Foundations.Substitutions.WilsonTick.FieldContinuumContactPaths
import YM.Lattice.Box

/-! Independent local windows can be selected from each candidate
route before sampling the Wilson histories. -/

namespace Foundations.Substitutions.WilsonTick.Orient
open YM YM.Lattice YM.Wilson Finset
noncomputable section
variable {n : Side}

private theorem contact_window_conflict_distance (p q : Face (Per n)) (r : ℕ)
    (conflict : ¬ Disjoint (patchFaces (wilsonContactWindow p.1 r))
      (patchFaces (wilsonContactWindow q.1 r))) :
    separation q.1 p.1 ≤ 2*r+2 := by
  classical
  have hn := conflict
  rw [Finset.disjoint_left] at hn
  push Not at hn
  obtain ⟨f,hf,hf'⟩ := hn
  obtain ⟨e,he,hfe⟩ := Finset.mem_biUnion.mp hf
  obtain ⟨d,hd,hfd⟩ := Finset.mem_biUnion.mp hf'
  have iface (g : Edge (Site n)) (h : f ∈ through g) : g ∈ plaquetteSupport f := by
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp h).2
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  have p1 : separation e.1 p.1 ≤ r := (Finset.mem_filter.mp he).2
  have p2 : separation q.1 d.1 ≤ r := by
    rw [separation_comm q.1 d.1]
    exact (Finset.mem_filter.mp hd).2
  have fd := face_link_near f (iface d hfd)
  have fe := face_link_near f (iface e hfe)
  have d1 := separation_triangle q.1 d.1 p.1
  have d2 := separation_triangle d.1 f.1 p.1
  have d3 := separation_triangle f.1 e.1 p.1
  rw [separation_comm f.1 e.1] at d3
  omega

/-- Uniform bound on nearby plaquette addresses, by injection into
an integer box times the finite orientation alphabet. -/
theorem wilson_contact_footprint_card (p : Face (Per n)) (r : ℕ) :
    ((Finset.univ : Finset (Face (Per n))).filter
      (fun q => separation q.1 p.1 ≤ r)).card ≤ (box r).card * Fintype.card PlaqAxes := by
  classical
  let f := fun q : Face (Per n) => (Lattice.lift (q.1 - p.1), q.2)
  have mapsto (q : Face (Per n)) (hq : q ∈ (Finset.univ : Finset (Face (Per n))).filter
      (fun q => separation q.1 p.1 ≤ r)) :
      f q ∈ (box r) ×ˢ (Finset.univ : Finset PlaqAxes) := by
    have hr := (Finset.mem_filter.mp hq).2
    apply Finset.mem_product.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    rw [box_test]
    have bound (i : Axis) : (Lattice.lift (q.1-p.1) i).natAbs ≤ r :=
      (component_le (q.1-p.1) i).trans hr
    change (∀ i, -(r : ℤ) ≤ Lattice.lift (q.1-p.1) i) ∧
      (∀ i, Lattice.lift (q.1-p.1) i ≤ (r : ℤ))
    exact ⟨fun i => by have h := bound i; omega, fun i => by have h := bound i; omega⟩
  have inj : Function.Injective f := by
    intro q₁ q₂ h
    have c₁ : Lattice.lift (q₁.1 - p.1) = Lattice.lift (q₂.1-p.1) := congrArg Prod.fst h
    have c₂ : q₁.2 = q₂.2 := congrArg (fun x : Cover × PlaqAxes => x.2) h
    have c := congrArg (wrap n) c₁
    simp only [wrap_lift] at c
    exact Prod.ext (sub_left_injective c) c₂
  simpa only [Finset.card_product, Finset.card_univ] using
    Finset.card_le_card_of_injOn f mapsto inj.injOn

private theorem finite_disjoint_packing {I E : Type*} [DecidableEq I] (S : Finset I)
    (foot : I → Finset E) (N : I → Finset I) (M : ℕ)
    (self : ∀ i ∈ S, i ∈ N i)
    (near : ∀ i ∈ S, ∀ j ∈ S, ¬ Disjoint (foot i) (foot j) → j ∈ N i)
    (cap : ∀ i ∈ S, (N i).card ≤ M) :
    ∃ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (foot i) (foot j)) ∧
      S.card ≤ T.card * M := by
  classical
  let legal := fun T : Finset I => ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (foot i) (foot j)
  let P := S.powerset.filter legal
  have hP : P.Nonempty := ⟨∅, by simp [P, legal]⟩
  obtain ⟨T,hT,big⟩ := Finset.exists_max_image P Finset.card hP
  obtain ⟨sub,good⟩ := Finset.mem_filter.mp hT
  have hsub := Finset.mem_powerset.mp sub
  refine ⟨T,hsub,good,?_⟩
  have cover : S ⊆ T.biUnion N := by
    intro i hi
    by_cases ht : i ∈ T
    · exact Finset.mem_biUnion.mpr ⟨i,ht,self i hi⟩
    by_contra hmiss
    have dis (j : I) (hj : j ∈ T) : Disjoint (foot j) (foot i) := by
      by_contra h
      exact hmiss (Finset.mem_biUnion.mpr ⟨j,hj,near j (hsub hj) i hi h⟩)
    have ins : legal (insert i T) := by
      intro u hu v hv hne
      rcases Finset.mem_insert.mp hu with h | hu'
      · subst u
        rcases Finset.mem_insert.mp hv with h | hv'
        · exact (hne h.symm).elim
        · exact (dis _ hv').symm
      · rcases Finset.mem_insert.mp hv with h | hv'
        · subst v
          exact dis _ hu'
        · exact good _ hu' _ hv' hne
    have mem : insert i T ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hi,hsub⟩),ins⟩
    have h := big _ mem
    rw [Finset.card_insert_of_notMem ht] at h
    omega
  exact (Finset.card_le_card cover).trans
    (Finset.card_biUnion_le_card_mul T N M (fun i hi => cap i (hsub hi)))

/-- Any fixed route of distinct contacts admits a volume-independent
fraction of windows with pairwise disjoint plaquette footprints.
Selection uses only the route addresses, so the joint Gibbs moment
bound can be applied to that collection of windows. -/
theorem wilson_contact_route_packing (S : Finset (Face (Per n))) (r : ℕ) :
    ∃ T ⊆ S,
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q →
        Disjoint (patchFaces (wilsonContactWindow p.1 r)) (patchFaces (wilsonContactWindow q.1 r))) ∧
      S.card ≤ T.card * ((box (2*r+2)).card * Fintype.card PlaqAxes) := by
  let foot := fun p : Face (Per n) => patchFaces (wilsonContactWindow p.1 r)
  let N := fun p : Face (Per n) =>
    Finset.univ.filter fun q : Face (Per n) => separation q.1 p.1 ≤ 2*r+2
  apply finite_disjoint_packing S foot N
  · intro p _
    simp [N]
  · intro p _ q _ h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,contact_window_conflict_distance p q r h⟩
  · intro p _
    exact wilson_contact_footprint_card p (2*r+2)

/-- The separated windows can be selected from each fixed word in the
route sum, before integrating the Wilson configurations. -/
theorem wilson_charged_word_window_packing (C : Finset (Face (Per n)))
    (left : Finset (Edge (Site n))) (L r : ℕ) {w : List (Face (Per n))}
    (hw : w ∈ wilsonChargedContactWords C left L) :
    ∃ T ⊆ w.toFinset,
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q →
        Disjoint (patchFaces (wilsonContactWindow p.1 r)) (patchFaces (wilsonContactWindow q.1 r))) ∧
      L ≤ T.card * ((box (2*r+2)).card * Fintype.card PlaqAxes) := by
  obtain ⟨hL,nd,_⟩ := (Finset.mem_filter.mp hw).2
  obtain ⟨T,hT,dis,bound⟩ := wilson_contact_route_packing w.toFinset r
  exact ⟨T,hT,dis,by rwa [List.toFinset_card_of_nodup nd, hL] at bound⟩


end
end Foundations.Substitutions.WilsonTick.Orient
