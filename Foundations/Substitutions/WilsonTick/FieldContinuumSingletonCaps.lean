import Foundations.Substitutions.WilsonTick.FieldContinuumPlacedDecay

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped symmDiff

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

private theorem mem_pinnedInteractionSupport_inl_face {j : Fin N} {f : SmallFace a n}
    {v : PinnedLink N a n} :
    v ∈ pinnedInteractionSupport (.inr (j, .inr (.inl f)) : PinnedInteraction N a n) ↔
      v = (j.castSucc, (f.1, f.2.val.1)) ∨
      v = (j.castSucc, (forward a f.1 f.2.val.1, f.2.val.2)) ∨
      v = (j.castSucc, (forward a f.1 f.2.val.2, f.2.val.1)) ∨
      v = (j.castSucc, (f.1, f.2.val.2)) := by
  change v ∈ Finset.image (fun e : Tile a n => (j.castSucc, e))
      {(f.1, f.2.val.1), (forward a f.1 f.2.val.1, f.2.val.2),
        (forward a f.1 f.2.val.2, f.2.val.1), (f.1, f.2.val.2)} ↔ _
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨e, rfl | rfl | rfl | rfl, rfl⟩ <;> tauto
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(f.1, f.2.val.1), Or.inl rfl, rfl⟩
    · exact ⟨(forward a f.1 f.2.val.1, f.2.val.2), Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨(forward a f.1 f.2.val.2, f.2.val.1), Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨(f.1, f.2.val.2), Or.inr (Or.inr (Or.inr rfl)), rfl⟩

private theorem mem_pinnedInteractionSupport_inr_face {j : Fin N} {f : SmallFace a n}
    {v : PinnedLink N a n} :
    v ∈ pinnedInteractionSupport (.inr (j, .inr (.inr f)) : PinnedInteraction N a n) ↔
      v = (j.succ, (f.1, f.2.val.1)) ∨
      v = (j.succ, (forward a f.1 f.2.val.1, f.2.val.2)) ∨
      v = (j.succ, (forward a f.1 f.2.val.2, f.2.val.1)) ∨
      v = (j.succ, (f.1, f.2.val.2)) := by
  change v ∈ Finset.image (fun e : Tile a n => (j.succ, e))
      {(f.1, f.2.val.1), (forward a f.1 f.2.val.1, f.2.val.2),
        (forward a f.1 f.2.val.2, f.2.val.1), (f.1, f.2.val.2)} ↔ _
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨e, rfl | rfl | rfl | rfl, rfl⟩ <;> tauto
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(f.1, f.2.val.1), Or.inl rfl, rfl⟩
    · exact ⟨(forward a f.1 f.2.val.1, f.2.val.2), Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨(forward a f.1 f.2.val.2, f.2.val.1), Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨(f.1, f.2.val.2), Or.inr (Or.inr (Or.inr rfl)), rfl⟩

private def singletonPair (a : Axis) (d d' : Flat a) (hne : d' ≠ d) : Pair a :=
  if h : d.val < d'.val then ⟨(d, d'), h⟩
  else ⟨(d', d), Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (fun eq =>
    hne (Subtype.ext (Fin.ext (show d'.1.val = d.1.val from eq))))⟩

private theorem singletonPair_eq_left {d d' : Flat a} {hne : d' ≠ d} (h : d.val < d'.val) :
    (singletonPair a d d' hne).val = (d, d') := by
  simp [singletonPair, h]

private theorem singletonPair_eq_right {d d' : Flat a} {hne : d' ≠ d} (h : ¬ d.val < d'.val) :
    (singletonPair a d d' hne).val = (d', d) := by
  simp [singletonPair, h]

private theorem smallFace_ext {f g : SmallFace a n} (h1 : f.1 = g.1) (h2 : f.2.val = g.2.val) :
    f = g :=
  Prod.ext h1 (Subtype.ext h2)

private theorem tile_mem_face_iff {s : Row a n} {d : Flat a} {f : SmallFace a n} :
    ((s, d) = (f.1, f.2.val.1) ∨
      (s, d) = (forward a f.1 f.2.val.1, f.2.val.2) ∨
      (s, d) = (forward a f.1 f.2.val.2, f.2.val.1) ∨
      (s, d) = (f.1, f.2.val.2)) ↔
    ∃ (d' : Flat a) (hne : d' ≠ d),
      f = (s, singletonPair a d d' hne) ∨
      f = (s - Pi.single d' 1, singletonPair a d d' hne) := by
  rcases f with ⟨u, ⟨⟨b, c⟩, hbc⟩⟩
  have hbne : b ≠ c := fun h => by subst h; exact Nat.lt_irrefl _ hbc
  constructor
  · rintro (h1 | h2 | h3 | h4)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      refine ⟨c, hbne.symm, Or.inl (smallFace_ext rfl ?_)⟩
      simp [singletonPair, hbc]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      refine ⟨b, hbne, Or.inr (smallFace_ext ?_ ?_)⟩
      · simp [forward]
      · simp [singletonPair, show ¬ d.val < b.val from fun h => Nat.lt_asymm hbc h]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      refine ⟨c, hbne.symm, Or.inr (smallFace_ext ?_ ?_)⟩
      · simp [forward]
      · simp [singletonPair, hbc]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      refine ⟨b, hbne, Or.inl (smallFace_ext rfl ?_)⟩
      simp [singletonPair, show ¬ d.val < b.val from fun h => Nat.lt_asymm hbc h]
  · rintro ⟨d', hne, h | h⟩
    · obtain ⟨rfl, hf⟩ := Prod.mk.inj h
      have hp : (⟨(b, c), hbc⟩ : Pair a) = singletonPair a d d' hne := hf
      have hv := congrArg Subtype.val hp
      by_cases hlt : d.val < d'.val
      · rw [singletonPair_eq_left hlt] at hv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
        left; rfl
      · rw [singletonPair_eq_right hlt] at hv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
        right; right; right; rfl
    · obtain ⟨rfl, hf⟩ := Prod.mk.inj h
      have hp : (⟨(b, c), hbc⟩ : Pair a) = singletonPair a d d' hne := hf
      have hv := congrArg Subtype.val hp
      by_cases hlt : d.val < d'.val
      · rw [singletonPair_eq_left hlt] at hv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
        right; right; left; simp [forward]
      · rw [singletonPair_eq_right hlt] at hv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
        right; left; simp [forward]

private theorem other_flat_card (a : Axis) (d : Flat a) :
    (Finset.univ.filter (fun d' : Flat a => d' ≠ d)).card = 2 := by
  have hcard : Fintype.card (Flat a) = 3 := by
    rw [Fintype.card_subtype_compl]
    have h4 : Fintype.card Axis - Fintype.card { x : Axis // x = a } = 3 := by decide +revert
    exact h4
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ d), Finset.card_univ, hcard]

private theorem per_one_ne_zero (hn : 2 ≤ n.val) : (1 : Per n) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private theorem per_one_ne_neg_one (hn : 3 ≤ n.val) : (1 : Per n) ≠ -1 := by
  intro h
  have h2 : (1 : Per n) + 1 = 0 := eq_neg_iff_add_eq_zero.mp h
  have hv := congrArg ZMod.val h2
  have hmod1 : 1 % n.val = 1 := Nat.mod_eq_of_lt (by omega)
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, ZMod.val_zero, hmod1] at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private def singletonCutFacesFinset (x : PinnedLink N a n) (hx0 : 0 < x.1.val) (hxN : x.1.val < N) :
    Finset (PinnedInteraction N a n) := by
  classical
  let j_lo : Fin N := ⟨x.1.val - 1, by omega⟩
  let j_hi : Fin N := ⟨x.1.val, hxN⟩
  let s := x.2.1
  let d := x.2.2
  let others := Finset.univ.filter (fun d' : Flat a => d' ≠ d)
  exact { .inr (j_lo, .inl x.2), .inr (j_hi, .inl x.2) } ∪
    others.biUnion (fun d' =>
      if h : d' ≠ d then
        let p := singletonPair a d d' h
        { .inr (j_hi, .inr (.inl (s, p))),
          .inr (j_hi, .inr (.inl (s - Pi.single d' 1, p))),
          .inr (j_lo, .inr (.inr (s, p))),
          .inr (j_lo, .inr (.inr (s - Pi.single d' 1, p))) }
      else ∅)

private theorem singleton_cut_interactions_eq (_hn : 2 ≤ n.val)
    (x : PinnedLink N a n) (hx0 : 0 < x.1.val) (hxN : x.1.val < N) :
    pinnedCutInteractions ({x} : Finset (PinnedLink N a n)) =
      singletonCutFacesFinset x hx0 hxN := by
  classical
  let j_lo : Fin N := ⟨x.1.val - 1, by omega⟩
  let j_hi : Fin N := ⟨x.1.val, hxN⟩
  have hlo : j_lo.succ = x.1 := Fin.ext (by simp [j_lo]; omega)
  have hhi : j_hi.castSucc = x.1 := Fin.ext (by simp [j_hi])
  have hlo_ne : j_lo.castSucc ≠ x.1 := by
    intro h; have := congrArg Fin.val h; simp [j_lo] at this; omega
  have hhi_ne : j_hi.succ ≠ x.1 := by
    intro h; have := congrArg Fin.val h; simp [j_hi] at this
  ext i
  simp only [pinnedCutInteractions, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨u, hu, hu_eq⟩, ⟨v, hv, hne⟩⟩
    rw [hu_eq] at hu
    rcases i with _ | ⟨j, e | f | f⟩
    · simp only [pinnedInteractionSupport, Finset.mem_image, Finset.mem_univ, true_and] at hu
      obtain ⟨_, heq⟩ := hu
      have : (Fin.last N).val = x.1.val := congrArg (fun p : PinnedLink N a n => p.1.val) heq
      simp at this; omega
    · simp only [pinnedInteractionSupport, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu1 | hu2
      · obtain ⟨ht, rfl⟩ := Prod.mk.inj hu1
        have hj : j = j_hi := Fin.ext (by simp [j_hi, ht])
        subst hj
        simp [singletonCutFacesFinset, j_hi]
      · obtain ⟨ht, rfl⟩ := Prod.mk.inj hu2
        have hj : j = j_lo := Fin.ext (by simp [j_lo]; have := congrArg Fin.val ht; simp at this; omega)
        subst hj
        simp [singletonCutFacesFinset, j_lo]
    · rw [mem_pinnedInteractionSupport_inl_face] at hu
      have hj : j = j_hi := by
        rcases hu with h | h | h | h <;>
        exact Fin.ext (by have := congrArg (fun p : PinnedLink N a n => p.1.val) h; simp [j_hi, this])
      subst hj
      have htile : (x.2.1, x.2.2) = (f.1, f.2.val.1) ∨
          (x.2.1, x.2.2) = (forward a f.1 f.2.val.1, f.2.val.2) ∨
          (x.2.1, x.2.2) = (forward a f.1 f.2.val.2, f.2.val.1) ∨
          (x.2.1, x.2.2) = (f.1, f.2.val.2) := by
        rcases hu with h | h | h | h
        · left; exact Prod.ext (congrArg (fun p : PinnedLink N a n => p.2.1) h)
            (congrArg (fun p : PinnedLink N a n => p.2.2) h)
        · right; left; exact Prod.ext (congrArg (fun p : PinnedLink N a n => p.2.1) h)
            (congrArg (fun p : PinnedLink N a n => p.2.2) h)
        · right; right; left; exact Prod.ext (congrArg (fun p : PinnedLink N a n => p.2.1) h)
            (congrArg (fun p : PinnedLink N a n => p.2.2) h)
        · right; right; right; exact Prod.ext (congrArg (fun p : PinnedLink N a n => p.2.1) h)
            (congrArg (fun p : PinnedLink N a n => p.2.2) h)
      obtain ⟨d', hd', hf | hf⟩ := tile_mem_face_iff.mp htile <;>
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd'⟩, ?_⟩)
          simp [hd', hf, j_hi]
    · rw [mem_pinnedInteractionSupport_inr_face] at hu
      have hj : j = j_lo := by
        rcases hu with h | h | h | h <;>
        exact Fin.ext (by
          have hv := congrArg (fun p : PinnedLink N a n => p.1.val) h
          simp [j_lo] at hv ⊢
          omega)
      subst hj
      have htile : (x.2.1, x.2.2) = (f.1, f.2.val.1) ∨
          (x.2.1, x.2.2) = (forward a f.1 f.2.val.1, f.2.val.2) ∨
          (x.2.1, x.2.2) = (forward a f.1 f.2.val.2, f.2.val.1) ∨
          (x.2.1, x.2.2) = (f.1, f.2.val.2) := by
        rcases hu with h | h | h | h
        · left; exact Prod.ext (congrArg (fun p : PinnedLink N a n => p.2.1) h)
            (congrArg (fun p : PinnedLink N a n => p.2.2) h)
        · right; left; exact Prod.ext (congrArg (fun p : PinnedLink N a n => p.2.1) h)
            (congrArg (fun p : PinnedLink N a n => p.2.2) h)
        · right; right; left; exact Prod.ext (congrArg (fun p : PinnedLink N a n => p.2.1) h)
            (congrArg (fun p : PinnedLink N a n => p.2.2) h)
        · right; right; right; exact Prod.ext (congrArg (fun p : PinnedLink N a n => p.2.1) h)
            (congrArg (fun p : PinnedLink N a n => p.2.2) h)
      obtain ⟨d', hd', hf | hf⟩ := tile_mem_face_iff.mp htile <;>
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd'⟩, ?_⟩)
          simp [hd', hf, j_lo]
  · intro hi
    simp only [singletonCutFacesFinset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with (rfl | rfl) | ⟨d', hd', hmem⟩
    · refine ⟨⟨x, ?_, rfl⟩, ⟨(j_lo.castSucc, x.2), ?_, ?_⟩⟩
      · simp [pinnedInteractionSupport]; right; exact Prod.ext hlo.symm rfl
      · simp [pinnedInteractionSupport, Fin.ext_iff, j_lo]
      · intro h; exact hlo_ne (congrArg Prod.fst h)
    · refine ⟨⟨x, ?_, rfl⟩, ⟨(j_hi.succ, x.2), ?_, ?_⟩⟩
      · simp [pinnedInteractionSupport]
      · simp [pinnedInteractionSupport, j_hi]
      · intro h; exact hhi_ne (congrArg Prod.fst h)
    · rw [dif_pos hd'] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · refine ⟨⟨x, ?_, rfl⟩, ?_⟩
        · rw [mem_pinnedInteractionSupport_inl_face]
          by_cases h : x.2.2.val < d'.val
          · left; simp [j_hi, hhi, singletonPair_eq_left h]
          · right; right; right; simp [j_hi, hhi, singletonPair_eq_right h]
        · by_cases h : x.2.2.val < d'.val
          · refine ⟨(j_hi.castSucc, (x.2.1, d')), ?_, ?_⟩
            · rw [mem_pinnedInteractionSupport_inl_face]; right; right; right; simp [j_hi, singletonPair_eq_left h]
            · intro h'; exact hd' (congrArg (fun p : PinnedLink N a n => p.2.2) h')
          · refine ⟨(j_hi.castSucc, (x.2.1, d')), ?_, ?_⟩
            · rw [mem_pinnedInteractionSupport_inl_face]; left; simp [j_hi, singletonPair_eq_right h]
            · intro h'; exact hd' (congrArg (fun p : PinnedLink N a n => p.2.2) h')
      · refine ⟨⟨x, ?_, rfl⟩, ?_⟩
        · rw [mem_pinnedInteractionSupport_inl_face]
          by_cases h : x.2.2.val < d'.val
          · right; right; left; simp [j_hi, hhi, singletonPair_eq_left h, forward]
          · right; left; simp [j_hi, hhi, singletonPair_eq_right h, forward]
        · by_cases h : x.2.2.val < d'.val
          · refine ⟨(j_hi.castSucc, (x.2.1 - Pi.single d' 1, d')), ?_, ?_⟩
            · rw [mem_pinnedInteractionSupport_inl_face]; right; right; right; simp [j_hi, singletonPair_eq_left h]
            · intro h'; exact hd' (congrArg (fun p : PinnedLink N a n => p.2.2) h')
          · refine ⟨(j_hi.castSucc, (x.2.1 - Pi.single d' 1, d')), ?_, ?_⟩
            · rw [mem_pinnedInteractionSupport_inl_face]; left; simp [j_hi, singletonPair_eq_right h]
            · intro h'; exact hd' (congrArg (fun p : PinnedLink N a n => p.2.2) h')
      · refine ⟨⟨x, ?_, rfl⟩, ?_⟩
        · rw [mem_pinnedInteractionSupport_inr_face]
          by_cases h : x.2.2.val < d'.val
          · left; simp [j_lo, hlo, singletonPair_eq_left h]
          · right; right; right; simp [j_lo, hlo, singletonPair_eq_right h]
        · by_cases h : x.2.2.val < d'.val
          · refine ⟨(j_lo.succ, (x.2.1, d')), ?_, ?_⟩
            · rw [mem_pinnedInteractionSupport_inr_face]; right; right; right; simp [j_lo, singletonPair_eq_left h]
            · intro h'; exact hd' (congrArg (fun p : PinnedLink N a n => p.2.2) h')
          · refine ⟨(j_lo.succ, (x.2.1, d')), ?_, ?_⟩
            · rw [mem_pinnedInteractionSupport_inr_face]; left; simp [j_lo, singletonPair_eq_right h]
            · intro h'; exact hd' (congrArg (fun p : PinnedLink N a n => p.2.2) h')
      · refine ⟨⟨x, ?_, rfl⟩, ?_⟩
        · rw [mem_pinnedInteractionSupport_inr_face]
          by_cases h : x.2.2.val < d'.val
          · right; right; left; simp [j_lo, hlo, singletonPair_eq_left h, forward]
          · right; left; simp [j_lo, hlo, singletonPair_eq_right h, forward]
        · by_cases h : x.2.2.val < d'.val
          · refine ⟨(j_lo.succ, (x.2.1 - Pi.single d' 1, d')), ?_, ?_⟩
            · rw [mem_pinnedInteractionSupport_inr_face]; right; right; right; simp [j_lo, singletonPair_eq_left h]
            · intro h'; exact hd' (congrArg (fun p : PinnedLink N a n => p.2.2) h')
          · refine ⟨(j_lo.succ, (x.2.1 - Pi.single d' 1, d')), ?_, ?_⟩
            · rw [mem_pinnedInteractionSupport_inr_face]; left; simp [j_lo, singletonPair_eq_right h]
            · intro h'; exact hd' (congrArg (fun p : PinnedLink N a n => p.2.2) h')

private theorem singleton_cut_faces_card (hn : 2 ≤ n.val)
    (x : PinnedLink N a n) (hx0 : 0 < x.1.val) (hxN : x.1.val < N) :
    (pinnedCutInteractions ({x} : Finset (PinnedLink N a n))).card = 10 := by
  classical
  rw [singleton_cut_interactions_eq hn x hx0 hxN]
  unfold singletonCutFacesFinset
  have h1 := per_one_ne_zero hn
  let j_lo : Fin N := ⟨x.1.val - 1, by omega⟩
  let j_hi : Fin N := ⟨x.1.val, hxN⟩
  have hjne : j_lo ≠ j_hi := by
    intro h; have := congrArg Fin.val h; simp [j_lo, j_hi] at this; omega
  have hdisj : Disjoint
      ({ .inr (j_lo, .inl x.2), .inr (j_hi, .inl x.2) } : Finset (PinnedInteraction N a n))
      ((Finset.univ.filter (fun d' : Flat a => d' ≠ x.2.2)).biUnion fun d' =>
        if h : d' ≠ x.2.2 then
          let p := singletonPair a x.2.2 d' h
          { .inr (j_hi, .inr (.inl (x.2.1, p))),
            .inr (j_hi, .inr (.inl (x.2.1 - Pi.single d' 1, p))),
            .inr (j_lo, .inr (.inr (x.2.1, p))),
            .inr (j_lo, .inr (.inr (x.2.1 - Pi.single d' 1, p))) }
        else ∅) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hz2
    obtain ⟨d', hd', hz2⟩ := hz2
    rw [dif_pos hd'] at hz2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h | h | h <;> simp at h
  rw [Finset.card_union_of_disjoint hdisj]
  have hcard1 : ({ .inr (j_lo, .inl x.2), .inr (j_hi, .inl x.2) } : Finset (PinnedInteraction N a n)).card = 2 := by
    rw [Finset.card_pair]
    intro h; simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact hjne h.1
  have hdisjB : (↑(Finset.univ.filter (fun d' : Flat a => d' ≠ x.2.2)) : Set (Flat a)).PairwiseDisjoint
      (fun d' => (if h : d' ≠ x.2.2 then
          let p := singletonPair a x.2.2 d' h
          ({ .inr (j_hi, .inr (.inl (x.2.1, p))),
            .inr (j_hi, .inr (.inl (x.2.1 - Pi.single d' 1, p))),
            .inr (j_lo, .inr (.inr (x.2.1, p))),
            .inr (j_lo, .inr (.inr (x.2.1 - Pi.single d' 1, p))) } : Finset (PinnedInteraction N a n))
        else ∅)) := by
    intro d1 hd1 d2 hd2 h12
    have h1n : d1 ≠ x.2.2 := (Finset.mem_filter.mp hd1).2
    have h2n : d2 ≠ x.2.2 := (Finset.mem_filter.mp hd2).2
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    rw [dif_pos h1n] at hz1
    rw [dif_pos h2n] at hz2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    have hpne : singletonPair a x.2.2 d1 h1n ≠ singletonPair a x.2.2 d2 h2n := by
      intro hp
      have hp' := congrArg Subtype.val hp
      by_cases lt1 : x.2.2.val < d1.val <;> by_cases lt2 : x.2.2.val < d2.val
      · rw [singletonPair_eq_left lt1, singletonPair_eq_left lt2] at hp'
        exact h12 (congrArg Prod.snd hp')
      · rw [singletonPair_eq_left lt1, singletonPair_eq_right lt2] at hp'
        exact h2n (congrArg Prod.fst hp').symm
      · rw [singletonPair_eq_right lt1, singletonPair_eq_left lt2] at hp'
        exact h1n (congrArg Prod.fst hp')
      · rw [singletonPair_eq_right lt1, singletonPair_eq_right lt2] at hp'
        exact h12 (congrArg Prod.fst hp')
    rcases hz1 with rfl | rfl | rfl | rfl <;> rcases hz2 with h | h | h | h <;>
      · simp [hjne, hjne.symm] at h
        try exact hpne h.2
        try exact hpne h
  rw [Finset.card_biUnion hdisjB]
  have hcardB : ∀ d' ∈ Finset.univ.filter (fun d' : Flat a => d' ≠ x.2.2),
      (if h : d' ≠ x.2.2 then
          let p := singletonPair a x.2.2 d' h
          ({ .inr (j_hi, .inr (.inl (x.2.1, p))),
            .inr (j_hi, .inr (.inl (x.2.1 - Pi.single d' 1, p))),
            .inr (j_lo, .inr (.inr (x.2.1, p))),
            .inr (j_lo, .inr (.inr (x.2.1 - Pi.single d' 1, p))) } : Finset (PinnedInteraction N a n))
        else ∅).card = 4 := by
    intro d' hd'
    have hdn : d' ≠ x.2.2 := (Finset.mem_filter.mp hd').2
    rw [dif_pos hdn]
    have hsne : x.2.1 ≠ x.2.1 - Pi.single d' (1 : Per n) := by
      intro heq
      have hsub := congrArg (fun r : Row a n => r d') heq
      simp only [Pi.sub_apply, Pi.single_eq_same] at hsub
      exact h1 (by simpa using congrArg (fun z : Per n => x.2.1 d' - z) hsub.symm)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; simp at h; exact hsne h
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> simp [hjne.symm] at h
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> simp [hjne.symm] at h
      exact hsne h
  rw [Finset.sum_congr rfl hcardB, Finset.sum_const, smul_eq_mul, other_flat_card, hcard1]

private def singletonCutPortsFinset (x : PinnedLink N a n) (hx0 : 0 < x.1.val) (hxN : x.1.val < N) :
    Finset (PinnedLink N a n) := by
  classical
  let j_lo : Fin N := ⟨x.1.val - 1, by omega⟩
  let j_hi : Fin N := ⟨x.1.val, hxN⟩
  let t := x.1
  let s := x.2.1
  let d := x.2.2
  let others := Finset.univ.filter (fun d' : Flat a => d' ≠ d)
  exact { (j_lo.castSucc, (s, d)), (j_hi.succ, (s, d)), x } ∪
    others.biUnion (fun d' =>
      { (t, (s + Pi.single d' 1, d)),
        (t, (s - Pi.single d' 1, d)),
        (t, (s, d')),
        (t, (s + Pi.single d 1, d')),
        (t, (s - Pi.single d' 1, d')),
        (t, (s - Pi.single d' 1 + Pi.single d 1, d')) })

private theorem singleton_cut_ports_eq (hn : 2 ≤ n.val)
    (x : PinnedLink N a n) (hx0 : 0 < x.1.val) (hxN : x.1.val < N) :
    nativeCutReadSupport ({x} : Finset (PinnedLink N a n)) =
      singletonCutPortsFinset x hx0 hxN := by
  classical
  let j_lo : Fin N := ⟨x.1.val - 1, by omega⟩
  let j_hi : Fin N := ⟨x.1.val, hxN⟩
  have hlo : j_lo.succ = x.1 := Fin.ext (by simp [j_lo]; omega)
  have hhi : j_hi.castSucc = x.1 := Fin.ext (by simp [j_hi])
  unfold nativeCutReadSupport
  rw [singleton_cut_interactions_eq hn x hx0 hxN]
  ext v
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
    singletonCutFacesFinset, singletonCutPortsFinset]
  constructor
  · rintro (rfl | ⟨i, hi, hv⟩)
    · left; right; right; rfl
    · rcases hi with (rfl | rfl) | ⟨d', hd', hmem⟩
      · simp only [pinnedInteractionSupport, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · left; left; rfl
        · left; right; right; exact Prod.ext hlo rfl
      · simp only [pinnedInteractionSupport, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · left; right; right; exact Prod.ext hhi rfl
        · left; right; left; rfl
      · have hd'' : d' ∈ Finset.univ.filter (fun d' : Flat a => d' ≠ x.2.2) := hd'
        have hdn : d' ≠ x.2.2 := (Finset.mem_filter.mp hd').2
        have hhi' : (⟨x.1.val, hxN⟩ : Fin N).castSucc = x.1 := hhi
        have hlo' : (⟨x.1.val - 1, by omega⟩ : Fin N).succ = x.1 := hlo
        rw [dif_pos hdn] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · rw [mem_pinnedInteractionSupport_inl_face] at hv
          by_cases h : x.2.2.val < d'.val
          · simp only [hhi', singletonPair_eq_left h, forward] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · left; right; right; rfl
            · right; exact ⟨d', hd'', by simp⟩
            · right; exact ⟨d', hd'', by simp⟩
            · right; exact ⟨d', hd'', by simp⟩
          · simp only [hhi', singletonPair_eq_right h, forward] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · right; exact ⟨d', hd'', by simp⟩
            · right; exact ⟨d', hd'', by simp⟩
            · right; exact ⟨d', hd'', by simp⟩
            · left; right; right; rfl
        · rw [mem_pinnedInteractionSupport_inl_face] at hv
          by_cases h : x.2.2.val < d'.val
          · simp only [hhi', singletonPair_eq_left h, forward] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · right; exact ⟨d', hd'', by simp⟩
            · right; exact ⟨d', hd'', by simp⟩
            · left; right; right; simp [sub_add_cancel]
            · right; exact ⟨d', hd'', by simp⟩
          · simp only [hhi', singletonPair_eq_right h, forward] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · right; exact ⟨d', hd'', by simp⟩
            · left; right; right; simp [sub_add_cancel]
            · right; exact ⟨d', hd'', by simp⟩
            · right; exact ⟨d', hd'', by simp⟩
        · rw [mem_pinnedInteractionSupport_inr_face] at hv
          by_cases h : x.2.2.val < d'.val
          · simp only [hlo', singletonPair_eq_left h, forward] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · left; right; right; rfl
            · right; exact ⟨d', hd'', by simp⟩
            · right; exact ⟨d', hd'', by simp⟩
            · right; exact ⟨d', hd'', by simp⟩
          · simp only [hlo', singletonPair_eq_right h, forward] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · right; exact ⟨d', hd'', by simp⟩
            · right; exact ⟨d', hd'', by simp⟩
            · right; exact ⟨d', hd'', by simp⟩
            · left; right; right; rfl
        · rw [mem_pinnedInteractionSupport_inr_face] at hv
          by_cases h : x.2.2.val < d'.val
          · simp only [hlo', singletonPair_eq_left h, forward] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · right; exact ⟨d', hd'', by simp⟩
            · right; exact ⟨d', hd'', by simp⟩
            · left; right; right; simp [sub_add_cancel]
            · right; exact ⟨d', hd'', by simp⟩
          · simp only [hlo', singletonPair_eq_right h, forward] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · right; exact ⟨d', hd'', by simp⟩
            · left; right; right; simp [sub_add_cancel]
            · right; exact ⟨d', hd'', by simp⟩
            · right; exact ⟨d', hd'', by simp⟩
  · rintro ((rfl | rfl | rfl) | ⟨d', hd', hv⟩)
    · right; refine ⟨.inr (j_lo, .inl x.2), Or.inl (Or.inl rfl), ?_⟩
      simp [pinnedInteractionSupport, Fin.ext_iff, j_lo]
    · right; refine ⟨.inr (j_hi, .inl x.2), Or.inl (Or.inr rfl), ?_⟩
      simp [pinnedInteractionSupport, j_hi]
    · left; rfl
    · have hdn : d' ≠ x.2.2 := (Finset.mem_filter.mp hd').2
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · right; refine ⟨.inr (j_hi, .inr (.inl (x.2.1, singletonPair a x.2.2 d' hdn))),
          Or.inr ⟨d', hd', by simp [hdn, j_hi]⟩, ?_⟩
        rw [mem_pinnedInteractionSupport_inl_face]
        by_cases h : x.2.2.val < d'.val
        · right; right; left; simp [hhi, singletonPair_eq_left h, forward]
        · right; left; simp [hhi, singletonPair_eq_right h, forward]
      · right; refine ⟨.inr (j_hi, .inr (.inl (x.2.1 - Pi.single d' 1, singletonPair a x.2.2 d' hdn))),
          Or.inr ⟨d', hd', by simp [hdn, j_hi]⟩, ?_⟩
        rw [mem_pinnedInteractionSupport_inl_face]
        by_cases h : x.2.2.val < d'.val
        · left; simp [hhi, singletonPair_eq_left h]
        · right; right; right; simp [hhi, singletonPair_eq_right h]
      · right; refine ⟨.inr (j_hi, .inr (.inl (x.2.1, singletonPair a x.2.2 d' hdn))),
          Or.inr ⟨d', hd', by simp [hdn, j_hi]⟩, ?_⟩
        rw [mem_pinnedInteractionSupport_inl_face]
        by_cases h : x.2.2.val < d'.val
        · right; right; right; simp [hhi, singletonPair_eq_left h]
        · left; simp [hhi, singletonPair_eq_right h]
      · right; refine ⟨.inr (j_hi, .inr (.inl (x.2.1, singletonPair a x.2.2 d' hdn))),
          Or.inr ⟨d', hd', by simp [hdn, j_hi]⟩, ?_⟩
        rw [mem_pinnedInteractionSupport_inl_face]
        by_cases h : x.2.2.val < d'.val
        · right; left; simp [hhi, singletonPair_eq_left h, forward]
        · right; right; left; simp [hhi, singletonPair_eq_right h, forward]
      · right; refine ⟨.inr (j_hi, .inr (.inl (x.2.1 - Pi.single d' 1, singletonPair a x.2.2 d' hdn))),
          Or.inr ⟨d', hd', by simp [hdn, j_hi]⟩, ?_⟩
        rw [mem_pinnedInteractionSupport_inl_face]
        by_cases h : x.2.2.val < d'.val
        · right; right; right; simp [hhi, singletonPair_eq_left h]
        · left; simp [hhi, singletonPair_eq_right h]
      · right; refine ⟨.inr (j_hi, .inr (.inl (x.2.1 - Pi.single d' 1, singletonPair a x.2.2 d' hdn))),
          Or.inr ⟨d', hd', by simp [hdn, j_hi]⟩, ?_⟩
        rw [mem_pinnedInteractionSupport_inl_face]
        by_cases h : x.2.2.val < d'.val
        · right; left; simp [hhi, singletonPair_eq_left h, forward]
        · right; right; left; simp [hhi, singletonPair_eq_right h, forward]

private theorem singleton_cut_ports_card (hn : 3 ≤ n.val)
    (x : PinnedLink N a n) (hx0 : 0 < x.1.val) (hxN : x.1.val < N) :
    (nativeCutReadSupport ({x} : Finset (PinnedLink N a n))).card = 15 := by
  classical
  have hn2 : 2 ≤ n.val := by omega
  rw [singleton_cut_ports_eq hn2 x hx0 hxN]
  unfold singletonCutPortsFinset
  have h1 := per_one_ne_zero hn2
  have h1n : (1 : Per n) ≠ -1 := per_one_ne_neg_one hn
  let j_lo : Fin N := ⟨x.1.val - 1, by omega⟩
  let j_hi : Fin N := ⟨x.1.val, hxN⟩
  have htime_lo : j_lo.castSucc ≠ x.1 := by
    intro h; have := congrArg Fin.val h; simp [j_lo] at this; omega
  have htime_hi : j_hi.succ ≠ x.1 := by
    intro h; have := congrArg Fin.val h; simp [j_hi] at this
  have htime_lh : j_lo.castSucc ≠ j_hi.succ := by
    intro h; have := congrArg Fin.val h; simp [j_lo, j_hi] at this
  have hdisj : Disjoint
      ({ (j_lo.castSucc, (x.2.1, x.2.2)), (j_hi.succ, (x.2.1, x.2.2)), x } : Finset (PinnedLink N a n))
      ((Finset.univ.filter (fun d' : Flat a => d' ≠ x.2.2)).biUnion fun d' =>
        { (x.1, (x.2.1 + Pi.single d' 1, x.2.2)),
          (x.1, (x.2.1 - Pi.single d' 1, x.2.2)),
          (x.1, (x.2.1, d')),
          (x.1, (x.2.1 + Pi.single x.2.2 1, d')),
          (x.1, (x.2.1 - Pi.single d' 1, d')),
          (x.1, (x.2.1 - Pi.single d' 1 + Pi.single x.2.2 1, d')) }) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv2
    obtain ⟨d', hd', hv2⟩ := hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
    rcases hv1 with rfl | rfl | hv1_eq
    · rcases hv2 with h | h | h | h | h | h <;> exact htime_lo (congrArg Prod.fst h)
    · rcases hv2 with h | h | h | h | h | h <;> exact htime_hi (congrArg Prod.fst h)
    · rw [hv1_eq] at hv2
      rcases hv2 with h | h | h | h | h | h
      · have hs := congrArg (fun p : PinnedLink N a n => p.2.1 d') h
        simp at hs; exact h1 hs
      · have hs := congrArg (fun p : PinnedLink N a n => p.2.1 d') h
        simp only [Pi.sub_apply, Pi.single_eq_same] at hs
        exact h1 (by simpa using congrArg (fun z : Per n => x.2.1 d' - z) hs.symm)
      · exact hd' (congrArg (fun p : PinnedLink N a n => p.2.2) h).symm
      · exact hd' (congrArg (fun p : PinnedLink N a n => p.2.2) h).symm
      · exact hd' (congrArg (fun p : PinnedLink N a n => p.2.2) h).symm
      · exact hd' (congrArg (fun p : PinnedLink N a n => p.2.2) h).symm
  rw [Finset.card_union_of_disjoint hdisj]
  have hcard1 : ({ (j_lo.castSucc, (x.2.1, x.2.2)), (j_hi.succ, (x.2.1, x.2.2)), x } :
      Finset (PinnedLink N a n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; exact htime_hi (congrArg Prod.fst h)
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact htime_lh (congrArg Prod.fst h)
      · exact htime_lo (congrArg Prod.fst h)
  have hdisjB : (↑(Finset.univ.filter (fun d' : Flat a => d' ≠ x.2.2)) : Set (Flat a)).PairwiseDisjoint
      (fun d' =>
        ({ (x.1, (x.2.1 + Pi.single d' 1, x.2.2)),
          (x.1, (x.2.1 - Pi.single d' 1, x.2.2)),
          (x.1, (x.2.1, d')),
          (x.1, (x.2.1 + Pi.single x.2.2 1, d')),
          (x.1, (x.2.1 - Pi.single d' 1, d')),
          (x.1, (x.2.1 - Pi.single d' 1 + Pi.single x.2.2 1, d')) } : Finset (PinnedLink N a n))) := by
    intro d1 hd1 d2 hd2 h12
    have h1n : d1 ≠ x.2.2 := (Finset.mem_filter.mp hd1).2
    have h2n : d2 ≠ x.2.2 := (Finset.mem_filter.mp hd2).2
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
    rcases hv1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hv2 with h | h | h | h | h | h
    · have hs := congrArg (fun p : PinnedLink N a n => p.2.1 d1) h
      simp [Pi.single_eq_of_ne h12] at hs; exact h1 hs
    · have hs := congrArg (fun p : PinnedLink N a n => p.2.1 d1) h
      simp [Pi.single_eq_of_ne h12] at hs; exact h1 hs
    · exact h2n (congrArg (fun p : PinnedLink N a n => p.2.2) h).symm
    · exact h2n (congrArg (fun p : PinnedLink N a n => p.2.2) h).symm
    · exact h2n (congrArg (fun p : PinnedLink N a n => p.2.2) h).symm
    · exact h2n (congrArg (fun p : PinnedLink N a n => p.2.2) h).symm
    · have hs := congrArg (fun p : PinnedLink N a n => p.2.1 d2) h
      simp [Pi.single_eq_of_ne h12.symm] at hs; exact h1 hs
    · have hs := congrArg (fun p : PinnedLink N a n => p.2.1 d1) h
      simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h12, sub_zero] at hs
      exact h1 (by simpa using congrArg (fun z : Per n => x.2.1 d1 - z) hs)
    · exact h2n (congrArg (fun p : PinnedLink N a n => p.2.2) h).symm
    · exact h2n (congrArg (fun p : PinnedLink N a n => p.2.2) h).symm
    · exact h2n (congrArg (fun p : PinnedLink N a n => p.2.2) h).symm
    · exact h2n (congrArg (fun p : PinnedLink N a n => p.2.2) h).symm
    · exact h1n (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h1n (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h12 (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h12 (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h12 (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h12 (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h1n (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h1n (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h12 (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h12 (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h12 (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h12 (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h1n (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h1n (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h12 (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h12 (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h12 (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h12 (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h1n (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h1n (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h12 (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h12 (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h12 (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · exact h12 (congrArg (fun p : PinnedLink N a n => p.2.2) h)
  rw [Finset.card_biUnion hdisjB]
  have hcardB : ∀ d' ∈ Finset.univ.filter (fun d' : Flat a => d' ≠ x.2.2),
      ({ (x.1, (x.2.1 + Pi.single d' 1, x.2.2)),
        (x.1, (x.2.1 - Pi.single d' 1, x.2.2)),
        (x.1, (x.2.1, d')),
        (x.1, (x.2.1 + Pi.single x.2.2 1, d')),
        (x.1, (x.2.1 - Pi.single d' 1, d')),
        (x.1, (x.2.1 - Pi.single d' 1 + Pi.single x.2.2 1, d')) } : Finset (PinnedLink N a n)).card = 6 := by
    intro d' hd'
    have hdn : d' ≠ x.2.2 := (Finset.mem_filter.mp hd').2
    have hnd : x.2.2 ≠ d' := hdn.symm
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h
      have hs := congrArg (fun p : PinnedLink N a n => p.2.1 x.2.2) h
      simp [Pi.single_eq_of_ne hnd] at hs
      exact h1 hs
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · have hs := congrArg (fun p : PinnedLink N a n => p.2.1 d') h
        simp [Pi.single_eq_of_ne hdn] at hs
        exact h1 (by simpa using congrArg (fun z : Per n => x.2.1 d' - z) hs.symm)
      · have hs := congrArg (fun p : PinnedLink N a n => p.2.1 d') h
        simp [Pi.single_eq_of_ne hdn] at hs
        exact h1 (by simpa using congrArg (fun z : Per n => x.2.1 d' - z) hs.symm)
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · have hs := congrArg (fun p : PinnedLink N a n => p.2.1 x.2.2) h
        simp at hs; exact h1 hs
      · have hs := congrArg (fun p : PinnedLink N a n => p.2.1 d') h
        simp at hs
        exact h1 (by simpa using congrArg (fun z : Per n => x.2.1 d' - z) hs.symm)
      · have hs := congrArg (fun p : PinnedLink N a n => p.2.1 d') h
        simp [Pi.single_eq_of_ne hdn] at hs
        exact h1 (by simpa using congrArg (fun z : Per n => x.2.1 d' - z) hs.symm)
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h | h) <;> exact hdn.symm (congrArg (fun p : PinnedLink N a n => p.2.2) h)
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h | h | h)
      · have hs := congrArg (fun p : PinnedLink N a n => p.2.1 d') h
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at hs
        have : (1 : Per n) = -1 := add_left_cancel (a := x.2.1 d') (by simpa [sub_eq_add_neg] using hs)
        exact h1n this
      all_goals exact hdn.symm (congrArg (fun p : PinnedLink N a n => p.2.2) h)
  rw [Finset.sum_congr rfl hcardB, Finset.sum_const, smul_eq_mul, other_flat_card, hcard1]

/-- Canonical 15-port equivalence for any interior singleton link when `3 ≤ n.val`. -/
def singletonCutPortsEquiv (hn : 3 ≤ n.val)
    (x : PinnedLink N a n) (hx0 : 0 < x.1.val) (hxN : x.1.val < N) :
    Fin 15 ≃ ↥(nativeCutReadSupport ({x} : Finset (PinnedLink N a n))) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]
    exact singleton_cut_ports_card hn x hx0 hxN)).symm

/-- Canonical 10-face equivalence for any interior singleton link when `2 ≤ n.val`. -/
def singletonCutFacesEquiv (hn : 2 ≤ n.val)
    (x : PinnedLink N a n) (hx0 : 0 < x.1.val) (hxN : x.1.val < N) :
    Fin 10 ≃ ↥(pinnedCutInteractions ({x} : Finset (PinnedLink N a n))) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]
    exact singleton_cut_faces_card hn x hx0 hxN)).symm

private theorem pinned_cut_off_matches_mono (H G R : Finset (PinnedLink N a n)) :
    pinnedCutInteractionsOffMatches (H ∪ G) R ⊆ pinnedCutInteractionsOffMatches H R := by
  classical
  intro i hi
  obtain ⟨_, ⟨x, hx, hxin⟩, ⟨y, hy, hyout⟩⟩ := Finset.mem_filter.mp hi
  have hxH : x ∈ pinnedUnmatchedSupport H i := by
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hx1, fun h => hx2 (Finset.mem_union_left _ h)⟩
  have hyH : y ∈ pinnedUnmatchedSupport H i := by
    obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
    exact Finset.mem_sdiff.mpr ⟨hy1, fun h => hy2 (Finset.mem_union_left _ h)⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxH, hxin⟩, ⟨y, hyH, hyout⟩⟩

open PisotSpec.Subst in
/-- Singleton-cap specialization of `pisot_chart_caps_iterated_decay`:
no external `L`, `J`, port-equivalence, or face-equivalence hypotheses are needed.
Any time-ordered sequence of `R` blocks of `M` interior links `x r j ∈ Chart \ H`
produces compound stages `D r` (`∅` or `{x r i} ∆ {x r j}`) with uniform
survivor decay `max η (1 - R · δ · exp(-20 ε))`. -/
theorem pisot_singleton_caps_iterated_decay
    (σ : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly σ.mat.charpoly lambda)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover))
    (η ε debit : ℝ) (η0 : 0 < η) (ε0 : 0 < ε) (debit0 : 0 < debit) :
    ∃ (M depth : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (o : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 3 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N o (pisotRefinedCoverEdges σ m E)
        ∃ (B : Finset (PinnedLink N a n)) (F : HeldShellForest B),
          let H := F.frameSupport
          let U := F.onFrameSupport.frame
          NativeChartSurvivorBudget H Chart U (debit*lambda^m) ∧
          ∀ (x : ℕ → Fin M → PinnedLink N a n),
            (∀ r j, x r j ∈ Chart \ H) →
            (∀ r j, 0 < (x r j).1.val ∧ (x r j).1.val < N) →
            (∀ r i j, i < j → (x r i).1.val + 1 < (x r j).1.val) →
            (∀ s r, s < r → ∀ i k, (x s i).1.val + 1 < (x r k).1.val) →
            ∀ {β : ℝ}, 1 ≤ β →
              let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
              ∀ R : ℕ, ∃ D : ℕ → Finset (PinnedLink N a n),
                (∀ r, D r = ∅ ∨ ∃ i j : Fin M, i < j ∧
                  D r = ({x r i} : Finset (PinnedLink N a n)) ∆ {x r j}) ∧
                (∫ z, stageSurvivor β H U D R z ∂μ) ≤
                  max η (1 - (R:ℝ)*(δ*Real.exp (-(20*ε)))) := by
  classical
  obtain ⟨M, depth, δ, M0, δ0, base⟩ :=
    pisot_chart_caps_iterated_decay σ pisot irr lengths a E (Fin 15) (Fin 10) 1 η ε debit η0 ε0 debit0
  refine ⟨M, depth, δ, M0, δ0, fun m hm margin => ?_⟩
  obtain ⟨o, limit, hbase⟩ := base m hm margin
  refine ⟨o, limit, fun n N hn3 hN inside => ?_⟩
  have hn2 : 2 ≤ n.val := by omega
  obtain ⟨B, F, budget, hstep⟩ := hbase n N hn2 hN inside
  refine ⟨B, F, budget, fun x hxMem hxInt hxIn hxOut β β1 R => ?_⟩
  have hdec := hstep (fun r j => {x r j})
    (fun r j => singletonCutPortsEquiv hn3 (x r j) (hxInt r j).1 (hxInt r j).2)
    (fun r j => singletonCutFacesEquiv hn2 (x r j) (hxInt r j).1 (hxInt r j).2)
    (fun r j => Finset.singleton_subset_iff.mpr (hxMem r j))
    (fun r j => by simp)
    (fun r i j hij u hu v hv => by
      rw [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact hxIn r i j hij)
    (fun s r hsr i k u hu v hv => by
      rw [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact hxOut s r hsr i k)
    β1 R
  simpa [show (2 : ℝ) * 10 * ε = 20 * ε by ring] using hdec

open PisotSpec.Subst in
/-- Singleton-cap specialization of `pisot_target_cap_blocks_covariance_bound`:
instantiates `L = Fin 15`, `J = Fin 10`, `capSize = 1` automatically for any
schedule of interior singleton chart links `x g j ∈ Chart \ H`. -/
theorem pisot_target_singleton_cap_blocks_covariance_bound
    (σ : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly σ.mat.charpoly lambda)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover))
    (η ε debit : ℝ) (η0 : 0 < η) (ε0 : 0 < ε) (debit0 : 0 < debit) :
    ∃ (M depth : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (origin : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 3 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N origin (pisotRefinedCoverEdges σ m E)
        ∃ (S : Finset (PinnedLink N a n)) (F : HeldShellForest S),
          let H := F.frameSupport
          let U := F.onFrameSupport.frame
          ∀ (_direction : Flat a)
            (s u : Fin (N+1)) (Src D : Finset (Tile a n))
            (_srcChart : ∀ e ∈ Src, (e.1 e.2 - 0).val + 1 < n.val)
            (_endChart : ∀ e ∈ D, (e.1 e.2 - 0).val + 1 < n.val)
            (_recordSrc : ∀ e ∈ Src, let c := refinedWilsonCoreRoute σ m origin 0 n (s,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (_recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute σ m origin 0 n (u,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (f g : Leaf SUtwo a n → ℝ) (_fb : BM f) (_gb : BM g)
            {Df Dg : ℝ} (_Df0 : 0 ≤ Df) (_Dg0 : 0 ≤ Dg)
            (_fosc : ∀ X Y, |f X-f Y| ≤ Df) (_gosc : ∀ X Y, |g X-g Y| ≤ Dg)
            (_fLocal : ∀ X Y, (∀ e ∈ Src, X e = Y e) → f X = f Y)
            (_gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
            (_fInv : ∀ c X, f (repaint a X c) = f X)
            (_gInv : ∀ c X, g (repaint a X c) = g X),
            let Target := refinedWilsonSliceCoreSupport σ m origin 0 n N u D
            let Source := refinedWilsonSliceCoreSupport σ m origin 0 n N s Src
            ∀ (groups layers t_min : ℕ) (first stop : ℕ → ℕ)
              (x : ℕ → Fin M → PinnedLink N a n),
              (∀ v ∈ Target, t_min ≤ v.1.val) →
              (∀ r ∈ Target, layers < r.1.val ∧ r.1.val+layers < N) →
              (∀ l ∈ Source, ∀ r ∈ Target, l.1.val+layers < r.1.val) →
              (∀ g < groups, first g ≤ stop g ∧ stop g ≤ layers) →
              (∀ g, g + 1 < groups → stop g ≤ first (g + 1)) →
              (∀ g j, 0 < (x g j).1.val ∧ (x g j).1.val < N) →
              (∀ g < groups, ∀ j,
                (x g j).1.val + first g < t_min ∧ t_min ≤ (x g j).1.val + stop g) →
              (∀ g < groups, ∀ i j, i < j → (x g i).1.val + 1 < (x g j).1.val) →
              (∀ g < groups, ∀ j, x g j ∈ Chart \ H) →
              (∀ k < layers, ∀ e : Tile a n, (Fin.last N, e) ∉ pinnedContourLayers Target k) →
              ∀ {β : ℝ}, 1 ≤ β →
                let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
                let W := nativeRepairSurvivor β H Target U (fun _ => 1)
                |refinedWilsonCovariance β σ m origin 0 n N s u f g| ≤ (Df*Dg)/2 * η ∨
                ∃ (last : ℕ → ℕ) (P : ℕ → Finset (PinnedLink N a n)),
                  (∀ g < groups, first g ≤ last g ∧ last g < stop g ∧ P g ⊆ Chart \ H ∧
                    ∃ i j : Fin M, i < j ∧
                      P g = ({x g i} : Finset (PinnedLink N a n)) ∆ {x g j}) ∧
                  |refinedWilsonCovariance β σ m origin 0 n N s u f g| ≤
                    (Df*Dg)/2*(1 + debit*lambda^m - δ*(groups:ℝ) +
                      ∑ g ∈ Finset.range groups,
                        ∫ z, W (last g) z *
                          |nativeFramedExteriorAction β H (P g) (P g ∆ nativeFreeLayerCut H Target (last g)) U z| ∂μ) := by
  classical
  obtain ⟨M, depth, δ, M0, δ0, base⟩ :=
    pisot_target_cap_blocks_covariance_bound σ pisot irr lengths a E (Fin 15) (Fin 10) 1 η ε debit η0 ε0 debit0
  refine ⟨M, depth, δ, M0, δ0, fun m hm margin => ?_⟩
  obtain ⟨origin, limit, hbase⟩ := base m hm margin
  refine ⟨origin, limit, fun n N hn3 hN inside => ?_⟩
  have hn2 : 2 ≤ n.val := by omega
  obtain ⟨S, F, hstep⟩ := hbase n N hn2 hN inside
  refine ⟨S, F, fun direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb Df Dg
    Df0 Dg0 fosc gosc fLocal gLocal fInv gInv groups layers t_min first stop x
    later window sep rangeOK monoBlock interior datesOK spaced fit layerTerm β β1 => ?_⟩
  exact hstep hn2 direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb Df0 Dg0
    fosc gosc fLocal gLocal fInv gInv groups layers t_min first stop
    (fun g j => (x g j).1.val) (fun g j => {x g j})
    (fun g j => singletonCutPortsEquiv hn3 (x g j) (interior g j).1 (interior g j).2)
    (fun g j => singletonCutFacesEquiv hn2 (x g j) (interior g j).1 (interior g j).2)
    later window sep rangeOK monoBlock
    (fun g hg j => ⟨(interior g j).1, (datesOK g hg j).1, (datesOK g hg j).2⟩)
    spaced
    (fun g hg j v hv => by rw [Finset.mem_singleton] at hv; subst hv; rfl)
    (fun g hg j => Finset.singleton_subset_iff.mpr (fit g hg j))
    (fun g hg j => by simp)
    (fun g hg j e he => by
      rw [Finset.mem_singleton] at he
      have hlt : (x g j).1.val < N := (interior g j).2
      have hval : (Fin.last N).val = (x g j).1.val := congrArg (fun p : PinnedLink N a n => p.1.val) he
      simp at hval; omega)
    layerTerm β1

open PisotSpec.Subst in
/-- When all layers up to `layers` have no off-frame unmatched straddlers on
`nativeFreeLayerCut H Target k`, the `nativeFramedExteriorAction` sum vanishes
and `pisot_target_singleton_cap_blocks_covariance_bound` yields a pure chart-budget
exponential-layer decay bound. -/
theorem pisot_target_singleton_cap_blocks_quiet_covariance_bound
    (σ : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly σ.mat.charpoly lambda)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover))
    (η ε debit : ℝ) (η0 : 0 < η) (ε0 : 0 < ε) (debit0 : 0 < debit) :
    ∃ (M depth : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (origin : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 3 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N origin (pisotRefinedCoverEdges σ m E)
        ∃ (S : Finset (PinnedLink N a n)) (F : HeldShellForest S),
          let H := F.frameSupport
          ∀ (_direction : Flat a)
            (s u : Fin (N+1)) (Src D : Finset (Tile a n))
            (_srcChart : ∀ e ∈ Src, (e.1 e.2 - 0).val + 1 < n.val)
            (_endChart : ∀ e ∈ D, (e.1 e.2 - 0).val + 1 < n.val)
            (_recordSrc : ∀ e ∈ Src, let c := refinedWilsonCoreRoute σ m origin 0 n (s,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (_recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute σ m origin 0 n (u,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (f g : Leaf SUtwo a n → ℝ) (_fb : BM f) (_gb : BM g)
            {Df Dg : ℝ} (_Df0 : 0 ≤ Df) (_Dg0 : 0 ≤ Dg)
            (_fosc : ∀ X Y, |f X-f Y| ≤ Df) (_gosc : ∀ X Y, |g X-g Y| ≤ Dg)
            (_fLocal : ∀ X Y, (∀ e ∈ Src, X e = Y e) → f X = f Y)
            (_gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
            (_fInv : ∀ c X, f (repaint a X c) = f X)
            (_gInv : ∀ c X, g (repaint a X c) = g X),
            let Target := refinedWilsonSliceCoreSupport σ m origin 0 n N u D
            let Source := refinedWilsonSliceCoreSupport σ m origin 0 n N s Src
            ∀ (groups layers t_min : ℕ) (first stop : ℕ → ℕ)
              (x : ℕ → Fin M → PinnedLink N a n),
              (∀ v ∈ Target, t_min ≤ v.1.val) →
              (∀ r ∈ Target, layers < r.1.val ∧ r.1.val+layers < N) →
              (∀ l ∈ Source, ∀ r ∈ Target, l.1.val+layers < r.1.val) →
              (∀ g < groups, first g ≤ stop g ∧ stop g ≤ layers) →
              (∀ g, g + 1 < groups → stop g ≤ first (g + 1)) →
              (∀ g j, 0 < (x g j).1.val ∧ (x g j).1.val < N) →
              (∀ g < groups, ∀ j,
                (x g j).1.val + first g < t_min ∧ t_min ≤ (x g j).1.val + stop g) →
              (∀ g < groups, ∀ i j, i < j → (x g i).1.val + 1 < (x g j).1.val) →
              (∀ g < groups, ∀ j, x g j ∈ Chart \ H) →
              (∀ k < layers, ∀ e : Tile a n, (Fin.last N, e) ∉ pinnedContourLayers Target k) →
              (∀ k < layers, pinnedCutInteractionsOffMatches H (nativeFreeLayerCut H Target k) = ∅) →
              ∀ {β : ℝ}, 1 ≤ β →
                |refinedWilsonCovariance β σ m origin 0 n N s u f g| ≤
                  (Df*Dg)/2 * max η (1 + debit*lambda^m - δ*(groups:ℝ)) := by
  classical
  obtain ⟨M, depth, δ, M0, δ0, base⟩ :=
    pisot_target_singleton_cap_blocks_covariance_bound σ pisot irr lengths a E η ε debit η0 ε0 debit0
  refine ⟨M, depth, δ, M0, δ0, fun m hm margin => ?_⟩
  obtain ⟨origin, limit, hbase⟩ := base m hm margin
  refine ⟨origin, limit, fun n N hn3 hN inside => ?_⟩
  obtain ⟨S, F, hstep⟩ := hbase n N hn3 hN inside
  refine ⟨S, F, fun direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb Df Dg
    Df0 Dg0 fosc gosc fLocal gLocal fInv gInv groups layers t_min first stop x
    later window sep rangeOK monoBlock interior datesOK spaced fit layerTerm quiet β β1 => ?_⟩
  have hcov := hstep direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb Df0 Dg0
    fosc gosc fLocal gLocal fInv gInv groups layers t_min first stop x
    later window sep rangeOK monoBlock interior datesOK spaced fit layerTerm β1
  have dfg : 0 ≤ (Df*Dg)/2 := by positivity
  rcases hcov with h1 | ⟨last, P, hP, h2⟩
  · exact h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) dfg)
  · have hzero : ∀ g ∈ Finset.range groups,
        ∫ z, nativeRepairSurvivor β F.frameSupport (refinedWilsonSliceCoreSupport σ m origin 0 n N u D)
          F.onFrameSupport.frame (fun _ => 1) (last g) z *
          |nativeFramedExteriorAction β F.frameSupport (P g)
            (P g ∆ nativeFreeLayerCut F.frameSupport (refinedWilsonSliceCoreSupport σ m origin 0 n N u D) (last g))
            F.onFrameSupport.frame z|
          ∂wilsonStationaryPairPathLaw (a := a) (n := n) β N = 0 := by
      intro g hg
      have hg' : g < groups := Finset.mem_range.mp hg
      have hlast : last g < layers := (hP g hg').2.1.trans_le (rangeOK g hg').2
      have hsub : pinnedCutInteractionsOffMatches (F.frameSupport ∪ P g)
          (P g ∆ nativeFreeLayerCut F.frameSupport (refinedWilsonSliceCoreSupport σ m origin 0 n N u D) (last g)) = ∅ := by
        rw [symmDiff_comm, pinned_exterior_straddlers_unchanged_by_chart_edit
          F.frameSupport (P g) _ (P g) Finset.Subset.rfl]
        exact Finset.subset_empty.mp ((pinned_cut_off_matches_mono F.frameSupport (P g) _).trans
          (quiet (last g) hlast).subset)
      have hact : ∀ z, nativeFramedExteriorAction β F.frameSupport (P g)
          (P g ∆ nativeFreeLayerCut F.frameSupport (refinedWilsonSliceCoreSupport σ m origin 0 n N u D) (last g))
          F.onFrameSupport.frame z = 0 := by
        intro z
        unfold nativeFramedExteriorAction
        rw [hsub, Finset.sum_empty]
      simp [hact]
    rw [Finset.sum_eq_zero hzero, add_zero] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) dfg)

private theorem chain_time_strict_mono {K : ℕ} (l : Fin K → PinnedLink N a n)
    (hstep : ∀ k (hk : k + 1 < K), (l ⟨k, by omega⟩).1.val + 1 < (l ⟨k + 1, hk⟩).1.val) :
    ∀ (i j : Fin K), i < j → (l i).1.val + 1 < (l j).1.val := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  change i < j at hij
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i < j
    · have h1 := ih (by omega) h
      have h2 := hstep j hj
      exact lt_trans h1 (by omega)
    · have heq : i = j := by omega
      subst heq
      exact hstep i hj

private theorem chain_time_mono {K : ℕ} (l : Fin K → PinnedLink N a n)
    (hstep : ∀ k (hk : k + 1 < K), (l ⟨k, by omega⟩).1.val + 1 < (l ⟨k + 1, hk⟩).1.val) :
    ∀ (i j : Fin K), i ≤ j → (l i).1.val ≤ (l j).1.val := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (Nat.lt_of_succ_lt (chain_time_strict_mono l hstep i j hlt)).le

open PisotSpec.Subst in
/-- Chain-based singleton-cap quiet covariance bound: any single time-separated
chain `l : Fin (groups * M) → PinnedLink N a n` inside `Chart \ H` between
`first_min` (`t_min - layers`) and `t_min` automatically partitions into `groups`
blocks of `M` caps and yields the exponential-layer covariance bound. -/
theorem pisot_chain_singleton_caps_quiet_covariance_bound
    (σ : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly σ.mat.charpoly lambda)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover))
    (η ε debit : ℝ) (η0 : 0 < η) (ε0 : 0 < ε) (debit0 : 0 < debit) :
    ∃ (M depth : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (origin : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 3 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N origin (pisotRefinedCoverEdges σ m E)
        ∃ (S : Finset (PinnedLink N a n)) (F : HeldShellForest S),
          let H := F.frameSupport
          ∀ (_direction : Flat a)
            (s u : Fin (N+1)) (Src D : Finset (Tile a n))
            (_srcChart : ∀ e ∈ Src, (e.1 e.2 - 0).val + 1 < n.val)
            (_endChart : ∀ e ∈ D, (e.1 e.2 - 0).val + 1 < n.val)
            (_recordSrc : ∀ e ∈ Src, let c := refinedWilsonCoreRoute σ m origin 0 n (s,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (_recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute σ m origin 0 n (u,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (f g : Leaf SUtwo a n → ℝ) (_fb : BM f) (_gb : BM g)
            {Df Dg : ℝ} (_Df0 : 0 ≤ Df) (_Dg0 : 0 ≤ Dg)
            (_fosc : ∀ X Y, |f X-f Y| ≤ Df) (_gosc : ∀ X Y, |g X-g Y| ≤ Dg)
            (_fLocal : ∀ X Y, (∀ e ∈ Src, X e = Y e) → f X = f Y)
            (_gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
            (_fInv : ∀ c X, f (repaint a X c) = f X)
            (_gInv : ∀ c X, g (repaint a X c) = g X),
            let Target := refinedWilsonSliceCoreSupport σ m origin 0 n N u D
            let Source := refinedWilsonSliceCoreSupport σ m origin 0 n N s Src
            ∀ (groups layers t_min : ℕ) (hK0 : 0 < groups * M)
              (l : Fin (groups * M) → PinnedLink N a n),
              (∀ v ∈ Target, t_min ≤ v.1.val) →
              (∀ r ∈ Target, layers < r.1.val ∧ r.1.val+layers < N) →
              (∀ l ∈ Source, ∀ r ∈ Target, l.1.val+layers < r.1.val) →
              (∀ k : Fin (groups * M), 0 < (l k).1.val ∧ (l k).1.val < N) →
              (∀ k (hk : k + 1 < groups * M), (l ⟨k, by omega⟩).1.val + 1 < (l ⟨k + 1, hk⟩).1.val) →
              (∀ k : Fin (groups * M), l k ∈ Chart \ H) →
              (l ⟨groups * M - 1, Nat.sub_lt hK0 Nat.one_pos⟩).1.val < t_min →
              t_min ≤ (l ⟨0, hK0⟩).1.val + layers →
              (∀ k < layers, ∀ e : Tile a n, (Fin.last N, e) ∉ pinnedContourLayers Target k) →
              (∀ k < layers, pinnedCutInteractionsOffMatches H (nativeFreeLayerCut H Target k) = ∅) →
              ∀ {β : ℝ}, 1 ≤ β →
                |refinedWilsonCovariance β σ m origin 0 n N s u f g| ≤
                  (Df*Dg)/2 * max η (1 + debit*lambda^m - δ*(groups:ℝ)) := by
  classical
  obtain ⟨M, depth, δ, M0, δ0, base⟩ :=
    pisot_target_singleton_cap_blocks_quiet_covariance_bound σ pisot irr lengths a E η ε debit η0 ε0 debit0
  refine ⟨M, depth, δ, M0, δ0, fun m hm margin => ?_⟩
  obtain ⟨origin, limit, hbase⟩ := base m hm margin
  refine ⟨origin, limit, fun n N hn3 hN inside => ?_⟩
  obtain ⟨S, F, hstep⟩ := hbase n N hn3 hN inside
  refine ⟨S, F, fun direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb Df Dg
    Df0 Dg0 fosc gosc fLocal gLocal fInv gInv groups layers t_min hK0 l
    later window sep interior stepMem fit upperBound lowerBound layerTerm quiet β β1 => ?_⟩
  have hgroups : 0 < groups := Nat.pos_of_mul_pos_right hK0
  let l0 := l ⟨0, hK0⟩
  let idx (g : ℕ) (hg : g < groups) (j : Fin M) : Fin (groups * M) :=
    ⟨(groups - 1 - g) * M + j.val, by
      have hb : groups - 1 - g + 1 ≤ groups := by omega
      calc (groups - 1 - g) * M + j.val
          < (groups - 1 - g) * M + M := Nat.add_lt_add_left j.isLt _
        _ = (groups - 1 - g + 1) * M := by ring
        _ ≤ groups * M := Nat.mul_le_mul_right M hb⟩
  let x : ℕ → Fin M → PinnedLink N a n := fun g j =>
    if hg : g < groups then l (idx g hg j) else l0
  let first : ℕ → ℕ := fun g =>
    if hg : g < groups then t_min - (x g ⟨M - 1, Nat.sub_lt M0 Nat.one_pos⟩).1.val - 1 else 0
  let stop : ℕ → ℕ := fun g =>
    if hg : g < groups then t_min - (x g ⟨0, M0⟩).1.val else 0
  have hx_eq (g : ℕ) (hg : g < groups) (j : Fin M) : x g j = l (idx g hg j) := dif_pos hg
  have hfirst_eq (g : ℕ) (hg : g < groups) :
      first g = t_min - (x g ⟨M - 1, Nat.sub_lt M0 Nat.one_pos⟩).1.val - 1 := dif_pos hg
  have hstop_eq (g : ℕ) (hg : g < groups) :
      stop g = t_min - (x g ⟨0, M0⟩).1.val := dif_pos hg
  have hmono := chain_time_mono l stepMem
  have hsmono := chain_time_strict_mono l stepMem
  have hlt_tmax (g : ℕ) (hg : g < groups) (j : Fin M) : (x g j).1.val < t_min := by
    rw [hx_eq g hg j]
    have hle : idx g hg j ≤ ⟨groups * M - 1, Nat.sub_lt hK0 Nat.one_pos⟩ := by
      change (groups - 1 - g) * M + j.val ≤ groups * M - 1
      have : (groups - 1 - g) * M + j.val < groups * M := (idx g hg j).isLt
      omega
    exact lt_of_le_of_lt (hmono _ _ hle) upperBound
  have hrangeOK : ∀ g < groups, first g ≤ stop g ∧ stop g ≤ layers := by
    intro g hg
    rw [hfirst_eq g hg, hstop_eq g hg]
    have hle0M : idx g hg ⟨0, M0⟩ ≤ idx g hg ⟨M - 1, Nat.sub_lt M0 Nat.one_pos⟩ := by
      change (groups - 1 - g) * M + 0 ≤ (groups - 1 - g) * M + (M - 1)
      omega
    have hx0M : (x g ⟨0, M0⟩).1.val ≤ (x g ⟨M - 1, Nat.sub_lt M0 Nat.one_pos⟩).1.val := by
      rw [hx_eq g hg _, hx_eq g hg _]
      exact hmono _ _ hle0M
    have hge0 : (l ⟨0, hK0⟩).1.val ≤ (x g ⟨0, M0⟩).1.val := by
      rw [hx_eq g hg _]
      exact hmono _ _ (Nat.zero_le _)
    constructor
    · omega
    · omega
  have hmonoBlock : ∀ g, g + 1 < groups → stop g ≤ first (g + 1) := by
    intro g hg1
    have hg : g < groups := by omega
    rw [hstop_eq g hg, hfirst_eq (g + 1) hg1, hx_eq g hg _, hx_eq (g + 1) hg1 _]
    have hidx : idx (g + 1) hg1 ⟨M - 1, Nat.sub_lt M0 Nat.one_pos⟩ < idx g hg ⟨0, M0⟩ := by
      change (groups - 1 - (g + 1)) * M + (M - 1) < (groups - 1 - g) * M + 0
      have hsub : groups - 1 - g = (groups - 1 - (g + 1)) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]
      omega
    have hlt := hlt_tmax g hg ⟨0, M0⟩
    rw [hx_eq g hg _] at hlt
    have hs := hsmono _ _ hidx
    omega
  have hinterior : ∀ g j, 0 < (x g j).1.val ∧ (x g j).1.val < N := by
    intro g j
    by_cases hg : g < groups
    · rw [hx_eq g hg j]; exact interior _
    · dsimp [x]; rw [dif_neg hg]; exact interior _
  have hdatesOK : ∀ g < groups, ∀ j,
      (x g j).1.val + first g < t_min ∧ t_min ≤ (x g j).1.val + stop g := by
    intro g hg j
    rw [hfirst_eq g hg, hstop_eq g hg]
    have hle1 : idx g hg ⟨0, M0⟩ ≤ idx g hg j := by
      change (groups - 1 - g) * M + 0 ≤ (groups - 1 - g) * M + j.val; omega
    have hle2 : idx g hg j ≤ idx g hg ⟨M - 1, Nat.sub_lt M0 Nat.one_pos⟩ := by
      change (groups - 1 - g) * M + j.val ≤ (groups - 1 - g) * M + (M - 1)
      have := j.isLt; omega
    have h1 : (x g ⟨0, M0⟩).1.val ≤ (x g j).1.val := by
      rw [hx_eq g hg _, hx_eq g hg _]; exact hmono _ _ hle1
    have h2 : (x g j).1.val ≤ (x g ⟨M - 1, Nat.sub_lt M0 Nat.one_pos⟩).1.val := by
      rw [hx_eq g hg _, hx_eq g hg _]; exact hmono _ _ hle2
    have hlt := hlt_tmax g hg ⟨M - 1, Nat.sub_lt M0 Nat.one_pos⟩
    omega
  have hspaced : ∀ g < groups, ∀ i j : Fin M, i < j → (x g i).1.val + 1 < (x g j).1.val := by
    intro g hg i j hij
    rw [hx_eq g hg i, hx_eq g hg j]
    exact hsmono _ _ (by
      change (groups - 1 - g) * M + i.val < (groups - 1 - g) * M + j.val
      exact Nat.add_lt_add_left hij _)
  have hfit : ∀ g < groups, ∀ j, x g j ∈ nativeRailAddresses a n N origin (pisotRefinedCoverEdges σ m E) \ F.frameSupport := by
    intro g hg j
    rw [hx_eq g hg j]
    exact fit _
  exact hstep direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb Df0 Dg0
    fosc gosc fLocal gLocal fInv gInv groups layers t_min first stop x
    later window sep hrangeOK hmonoBlock hinterior hdatesOK hspaced hfit layerTerm quiet β1

/-- By `HeldShellForest.frameSupport_unique_time`, any time-separated column of
`K + 1` links in `Chart` sharing the same spatial tile `e` contains at most one
link in `F.frameSupport`, so deleting it yields a `K`-link time-separated chain
in `Chart \ F.frameSupport`. -/
theorem HeldShellForest.extract_chain_off_frameSupport
    {B Chart : Finset (PinnedLink N a n)} (F : HeldShellForest B)
    {K : ℕ} (hK : 0 < K) (p : Fin (K + 1) → PinnedLink N a n)
    (hpMem : ∀ i, p i ∈ Chart)
    (hpInt : ∀ i, 0 < (p i).1.val ∧ (p i).1.val < N)
    (hpTile : ∀ i j, (p i).2 = (p j).2)
    (hpStep : ∀ k (hk : k + 1 < K + 1), (p ⟨k, by omega⟩).1.val + 1 < (p ⟨k + 1, hk⟩).1.val) :
    ∃ l : Fin K → PinnedLink N a n,
      (∀ k, l k ∈ Chart \ F.frameSupport) ∧
      (∀ k, 0 < (l k).1.val ∧ (l k).1.val < N) ∧
      (∀ k (hk : k + 1 < K), (l ⟨k, by omega⟩).1.val + 1 < (l ⟨k + 1, hk⟩).1.val) ∧
      (p ⟨0, Nat.succ_pos K⟩).1.val ≤ (l ⟨0, hK⟩).1.val ∧
      (l ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩).1.val ≤ (p ⟨K, Nat.lt_succ_self K⟩).1.val := by
  classical
  have hsmono := chain_time_strict_mono p hpStep
  have hmono := chain_time_mono p hpStep
  by_cases hhit : ∃ i0 : Fin (K + 1), p i0 ∈ F.frameSupport
  · obtain ⟨i0, hi0⟩ := hhit
    let l : Fin K → PinnedLink N a n := fun k => p (i0.succAbove k)
    refine ⟨l, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      refine Finset.mem_sdiff.mpr ⟨hpMem _, fun hk => ?_⟩
      have heq : p (i0.succAbove k) = p i0 := F.frameSupport_unique_time hk hi0 (hpTile _ _)
      have hne : i0.succAbove k ≠ i0 := Fin.succAbove_ne i0 k
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hs := hsmono _ _ hlt
        rw [heq] at hs; omega
      · have hs := hsmono _ _ hgt
        rw [heq] at hs; omega
    · intro k; exact hpInt (i0.succAbove k)
    · intro k hk
      exact hsmono _ _ (Fin.succAbove_lt_succAbove_iff.mpr (by exact Nat.lt_succ_self k))
    · exact hmono _ _ (Nat.zero_le _)
    · exact hmono _ _ (Nat.le_of_lt_succ (i0.succAbove _).isLt)
  · push Not at hhit
    let l : Fin K → PinnedLink N a n := fun k => p ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    refine ⟨l, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; exact Finset.mem_sdiff.mpr ⟨hpMem _, hhit _⟩
    · intro k; exact hpInt _
    · intro k hk; exact hpStep k (Nat.lt_succ_of_lt hk)
    · exact le_rfl
    · exact hmono _ _ (by change K - 1 ≤ K; omega)

open PisotSpec.Subst in
set_option linter.unusedVariables false in
/-- Column-based singleton-cap quiet covariance bound: any `(groups * M + 1)`-link
time-separated column `p` inside `Chart` at a fixed spatial tile `e` (with NO
reference to `H = F.frameSupport` in the column hypotheses) automatically yields
a `groups * M`-link chain off `H` and the exponential-layer covariance bound. -/
theorem pisot_column_singleton_caps_quiet_covariance_bound
    (σ : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly σ.mat.charpoly lambda)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover))
    (η ε debit : ℝ) (η0 : 0 < η) (ε0 : 0 < ε) (debit0 : 0 < debit) :
    ∃ (M depth : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (origin : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 3 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N origin (pisotRefinedCoverEdges σ m E)
        ∃ (S : Finset (PinnedLink N a n)) (F : HeldShellForest S),
          let H := F.frameSupport
          ∀ (_direction : Flat a)
            (s u : Fin (N+1)) (Src D : Finset (Tile a n))
            (_srcChart : ∀ e ∈ Src, (e.1 e.2 - 0).val + 1 < n.val)
            (_endChart : ∀ e ∈ D, (e.1 e.2 - 0).val + 1 < n.val)
            (_recordSrc : ∀ e ∈ Src, let c := refinedWilsonCoreRoute σ m origin 0 n (s,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (_recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute σ m origin 0 n (u,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (f g : Leaf SUtwo a n → ℝ) (_fb : BM f) (_gb : BM g)
            {Df Dg : ℝ} (_Df0 : 0 ≤ Df) (_Dg0 : 0 ≤ Dg)
            (_fosc : ∀ X Y, |f X-f Y| ≤ Df) (_gosc : ∀ X Y, |g X-g Y| ≤ Dg)
            (_fLocal : ∀ X Y, (∀ e ∈ Src, X e = Y e) → f X = f Y)
            (_gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
            (_fInv : ∀ c X, f (repaint a X c) = f X)
            (_gInv : ∀ c X, g (repaint a X c) = g X),
            let Target := refinedWilsonSliceCoreSupport σ m origin 0 n N u D
            let Source := refinedWilsonSliceCoreSupport σ m origin 0 n N s Src
            ∀ (groups layers t_min : ℕ) (hK0 : 0 < groups * M)
              (p : Fin (groups * M + 1) → PinnedLink N a n),
              (∀ v ∈ Target, t_min ≤ v.1.val) →
              (∀ r ∈ Target, layers < r.1.val ∧ r.1.val+layers < N) →
              (∀ l ∈ Source, ∀ r ∈ Target, l.1.val+layers < r.1.val) →
              (∀ i : Fin (groups * M + 1), 0 < (p i).1.val ∧ (p i).1.val < N) →
              (∀ i j : Fin (groups * M + 1), (p i).2 = (p j).2) →
              (∀ k (hk : k + 1 < groups * M + 1), (p ⟨k, by omega⟩).1.val + 1 < (p ⟨k + 1, hk⟩).1.val) →
              (∀ i : Fin (groups * M + 1), p i ∈ Chart) →
              (p ⟨groups * M, Nat.lt_succ_self (groups * M)⟩).1.val < t_min →
              t_min ≤ (p ⟨0, Nat.succ_pos (groups * M)⟩).1.val + layers →
              (∀ k < layers, ∀ e : Tile a n, (Fin.last N, e) ∉ pinnedContourLayers Target k) →
              (∀ k < layers, pinnedCutInteractionsOffMatches H (nativeFreeLayerCut H Target k) = ∅) →
              ∀ {β : ℝ}, 1 ≤ β →
                |refinedWilsonCovariance β σ m origin 0 n N s u f g| ≤
                  (Df*Dg)/2 * max η (1 + debit*lambda^m - δ*(groups:ℝ)) := by
  classical
  obtain ⟨M, depth, δ, M0, δ0, base⟩ :=
    pisot_chain_singleton_caps_quiet_covariance_bound σ pisot irr lengths a E η ε debit η0 ε0 debit0
  refine ⟨M, depth, δ, M0, δ0, fun m hm margin => ?_⟩
  obtain ⟨origin, limit, hbase⟩ := base m hm margin
  refine ⟨origin, limit, fun n N hn3 hN inside => ?_⟩
  obtain ⟨S, F, hstep⟩ := hbase n N hn3 hN inside
  refine ⟨S, F, fun direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb Df Dg
    Df0 Dg0 fosc gosc fLocal gLocal fInv gInv groups layers t_min hK0 p
    later window sep hpInt hpTile hpStep hpMem hpUpper hpLower layerTerm quiet β β1 => ?_⟩
  obtain ⟨l, hlFit, hlInt, hlStep, hlLo, hlHi⟩ :=
    F.extract_chain_off_frameSupport hK0 p hpMem hpInt hpTile hpStep
  exact hstep direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb Df0 Dg0
    fosc gosc fLocal gLocal fInv gInv groups layers t_min hK0 l
    later window sep hlInt hlStep hlFit (lt_of_le_of_lt hlHi hpUpper)
    (le_trans hpLower (Nat.add_le_add_right hlLo layers)) layerTerm quiet β1

/-- Unconditional `exp (-k)` contraction on interior singleton-cap blocks in `Chart \ H`,
with no `exteriorQuiet`, no `Sadic4DCapBlockWitness`, and no `M^3` fixed-forest obstruction,
uniform in refinement `m ≥ depth`, volume `n ≥ 3`, time horizon `limit ≤ N < n`, and `β ≥ 1`. -/
theorem pisot_singleton_caps_arbitrary_rate_decay
    (σ : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly σ.mat.charpoly lambda)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover))
    (k : ℕ) (ε debit : ℝ) (ε0 : 0 < ε) (debit0 : 0 < debit) :
    ∃ (M R₀ depth : ℕ) (δ : ℝ), 0 < M ∧ 0 < R₀ ∧ 0 < δ ∧
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (o : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 3 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N o (pisotRefinedCoverEdges σ m E)
        ∃ (B : Finset (PinnedLink N a n)) (F : HeldShellForest B),
          let H := F.frameSupport
          let U := F.onFrameSupport.frame
          NativeChartSurvivorBudget H Chart U (debit * lambda ^ m) ∧
          ∀ (x : ℕ → Fin M → PinnedLink N a n),
            (∀ r j, x r j ∈ Chart \ H) →
            (∀ r j, 0 < (x r j).1.val ∧ (x r j).1.val < N) →
            (∀ r i j, i < j → (x r i).1.val + 1 < (x r j).1.val) →
            (∀ r₁ r₂, r₁ < r₂ → ∀ i j, (x r₁ i).1.val + 1 < (x r₂ j).1.val) →
            ∀ {β : ℝ}, 1 ≤ β →
              let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
              ∃ D : ℕ → Finset (PinnedLink N a n),
                (∀ r, D r = ∅ ∨ ∃ i j : Fin M, i < j ∧ D r = {x r i} ∆ {x r j}) ∧
                (∫ z, stageSurvivor β H U D R₀ z ∂μ) ≤ Real.exp (-(k : ℝ)) := by
  classical
  have η0 : 0 < Real.exp (-(k : ℝ)) := Real.exp_pos _
  obtain ⟨M, depth, δ, M0, δ0, decay⟩ :=
    pisot_singleton_caps_iterated_decay σ pisot irr lengths a E (Real.exp (-(k : ℝ))) ε debit η0 ε0 debit0
  let pay := δ * Real.exp (-(20 * ε))
  have pay0 : 0 < pay := mul_pos δ0 (Real.exp_pos _)
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (1 / pay)
  have R₀_pos : 0 < R₀ := by
    by_contra! h
    have h0 : R₀ = 0 := Nat.eq_zero_of_le_zero h
    rw [h0] at hR₀
    simp only [Nat.cast_zero] at hR₀
    have : 0 < 1 / pay := div_pos zero_lt_one pay0
    linarith
  refine ⟨M, R₀, depth, δ, M0, R₀_pos, δ0, fun m hm margin => ?_⟩
  obtain ⟨o, limit, native⟩ := decay m hm margin
  refine ⟨o, limit, fun n N hn hN inside => ?_⟩
  intro Chart
  obtain ⟨B, F, budget, step⟩ := native n N hn hN inside
  refine ⟨B, F, budget, fun x hxMem hxInt hxIn hxOut β β1 => ?_⟩
  obtain ⟨D, hD, bound⟩ := step x hxMem hxInt hxIn hxOut β1 R₀
  refine ⟨D, hD, bound.trans (max_le le_rfl ?_)⟩
  have h1 : 1 < (R₀ : ℝ) * pay := (div_lt_iff₀ pay0).mp hR₀
  have h2 : 1 - (R₀ : ℝ) * pay ≤ 0 := sub_nonpos.mpr h1.le
  exact h2.trans η0.le

/-- Global marked-arrival covariance bound on the Pisot refined chart:
using `refined_wilson_covariance_le_marked_arrival_product` with `G = Chart`
and `NativeChartSurvivorBudget H Chart U (debit * lambda ^ m)`, the exterior
interaction set `pinnedCutInteractionsOffMatches (H ∪ P k) (R k)` is proved empty
(eliminating `exteriorQuiet` and the `M^3` fixed-forest obstruction), yielding
`|refinedWilsonCovariance| ≤ (Df * Dg) / 2 * ((debit * lambda ^ m) / M)`
uniformly in `n, N, β ≥ 1`. -/
theorem pisot_marked_arrival_covariance_le_div
    (σ : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly σ.mat.charpoly lambda)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover))
    (debit : ℝ) (debit0 : 0 < debit) :
    ∃ (depth : ℕ),
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (origin : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N origin (pisotRefinedCoverEdges σ m E)
        ∃ (S : Finset (PinnedLink N a n)) (F : HeldShellForest S),
          let H := F.frameSupport
          ∀ (_direction : Flat a)
            (s u : Fin (N + 1)) (Src D : Finset (Tile a n))
            (_srcChart : ∀ e ∈ Src, (e.1 e.2 - 0).val + 1 < n.val)
            (_endChart : ∀ e ∈ D, (e.1 e.2 - 0).val + 1 < n.val)
            (_recordSrc : ∀ e ∈ Src, let c := refinedWilsonCoreRoute σ m origin 0 n (s, e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N + 1)
            (_recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute σ m origin 0 n (u, e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N + 1)
            (f g : Leaf SUtwo a n → ℝ) (_fb : BM f) (_gb : BM g)
            {Df Dg : ℝ} (_Df0 : 0 ≤ Df) (_Dg0 : 0 ≤ Dg)
            (_fosc : ∀ X Y, |f X - f Y| ≤ Df) (_gosc : ∀ X Y, |g X - g Y| ≤ Dg)
            (_fLocal : ∀ X Y, (∀ e ∈ Src, X e = Y e) → f X = f Y)
            (_gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
            (_fInv : ∀ c X, f (repaint a X c) = f X)
            (_gInv : ∀ c X, g (repaint a X c) = g X),
            let Target := refinedWilsonSliceCoreSupport σ m origin 0 n N u D
            let Source := refinedWilsonSliceCoreSupport σ m origin 0 n N s Src
            let Fixed := Source ∪ H ∪
              Finset.univ.image (fun e : Tile a n => ((0 : Fin (N + 1)), e)) ∪
              Finset.univ.image (fun e : Tile a n => (Fin.last N, e))
            ∀ (M : ℕ), 0 < M →
              (∀ e : Tile a n, (0, e) ∉ Target) →
              (∀ d < 2 * M, ∀ x ∈ Fixed, ¬ PinnedMarkedReach H (Target \ H) Chart d x) →
              ∀ {β : ℝ}, 1 ≤ β →
                |refinedWilsonCovariance β σ m origin 0 n N s u f g| ≤
                  (Df * Dg) / 2 * ((debit * lambda ^ m) / (M : ℝ)) := by
  classical
  obtain ⟨_, _, _, _, place⟩ := pisot_refined_chart_sparse_action_buffered_with_survivor σ pisot irr lengths a E
  obtain ⟨depth, atScale⟩ := place debit debit0
  refine ⟨depth, fun m hm margin => ?_⟩
  obtain ⟨origin, limit, native⟩ := atScale m hm margin
  refine ⟨origin, limit, fun n N hn hN inside => ?_⟩
  intro Chart
  obtain ⟨_, S, F, _, _, _, budget⟩ := native n N hn hN inside
  refine ⟨S, F, ?_⟩
  intro H direction s u Src D srcChart endChart recordSrc recordEnd
    f gObs fb gb Df Dg Df0 Dg0 fosc gosc fLocal gLocal fInv gInv
    Target Source Fixed M hM0 padEnd gap β β1
  have β0 : 0 ≤ β := zero_le_one.trans β1
  let H := F.frameSupport
  let U := F.onFrameSupport.frame
  have Um : Measurable U := F.onFrameSupport.continuous_frame.measurable
  let A := heldFramedMaskAction β H U
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  obtain ⟨R, P, hRP, hPdisj, _, hcov⟩ :=
    refined_wilson_covariance_le_marked_arrival_product σ m origin 0 direction n N hn
      s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb Df0 fosc gosc
      fLocal gLocal fInv gInv F M Chart β0 padEnd gap
  let R' : ℕ → Finset (PinnedLink N a n) := fun k => if hk : k < M then R ⟨k, hk⟩ else ∅
  let P' : ℕ → Finset (PinnedLink N a n) := fun k => if hk : k < M then P ⟨k, hk⟩ else ∅
  let W : ℕ → PairedHistory N a n → ℝ := fun k z =>
    ∏ j ∈ Finset.range k, |contourOdds (A (R' j) z)|
  have qB (S₀ : Finset (PinnedLink N a n)) : BM (fun z => |contourOdds (A S₀ z)|) := by
    have aB := held_framed_mask_action_bm β0 H U Um S₀
    refine ⟨(continuous_contourOdds.measurable.comp aB.1).abs, 1, fun z => ?_⟩
    rw [abs_abs]
    exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))
  have wBM (k : ℕ) : BM (W k) := by
    refine ⟨Finset.measurable_prod _ (fun j _ => (qB (R' j)).1), 1, fun z => ?_⟩
    rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _)
      (fun j _ => (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))
  have wNonneg (k : ℕ) (z : PairedHistory N a n) : 0 ≤ W k z :=
    Finset.prod_nonneg fun _ _ => abs_nonneg _
  have wLeOne (k : ℕ) (z : PairedHistory N a n) : W k z ≤ 1 :=
    Finset.prod_le_one (fun _ _ => abs_nonneg _)
      (fun j _ => (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))
  have hPsub : ∀ k < M, P' k ⊆ Chart := by
    intro k hk
    simpa only [P', dif_pos hk] using (hRP ⟨k, hk⟩).2.2.1.trans Finset.sdiff_subset
  have hPdisjH : ∀ k < M, Disjoint (P' k) H := by
    intro k hk
    simp only [P', dif_pos hk]
    exact Finset.disjoint_left.mpr fun _ hx hH =>
      (Finset.mem_sdiff.mp ((hRP ⟨k, hk⟩).2.2.1 hx)).2 hH
  have hPdisj' : ∀ j < M, ∀ k < M, j ≠ k → Disjoint (P' j) (P' k) := by
    intro j hj k hk hne
    simp only [P', dif_pos hj, dif_pos hk]
    exact hPdisj ⟨j, hj⟩ ⟨k, hk⟩ (fun h => hne (congrArg Fin.val h))
  have hRlast : ∀ k < M, ∀ e : Tile a n, (Fin.last N, e) ∉ R' k := by
    intro k hk e he
    simp only [R', dif_pos hk] at he
    have hdis := (hRP ⟨k, hk⟩).2.1
    have hmem : (Fin.last N, e) ∈ Fixed :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩)
    exact Finset.disjoint_left.mp hdis he hmem
  have hbud := budget R' P' M hPsub hPdisjH hPdisj' hRlast β1 W
    (fun k _ => wBM k) wNonneg wLeOne
  have hext0 : ∀ k ∈ Finset.range M,
      ∫ z, W k z * |nativeFramedExteriorAction β H (P' k) (R' k) U z| ∂μ = 0 := by
    intro k hk
    have hk' : k < M := Finset.mem_range.mp hk
    have hquiet : pinnedCutInteractionsOffMatches (H ∪ P' k) (R' k) = ∅ := by
      simpa only [P', R', dif_pos hk'] using (hRP ⟨k, hk'⟩).2.2.2
    simp [nativeFramedExteriorAction, hquiet]
  dsimp only [nativeFramedExteriorAction, H, U, μ] at hext0
  dsimp only at hbud
  rw [Finset.sum_eq_zero hext0, add_zero] at hbud
  have hstep_le : ∀ k ∈ Finset.range M,
      ∫ z, W M z ∂μ ≤ ∫ z, W k z * |A (R' k) z| ∂μ := by
    intro k hk
    have hk' : k < M := Finset.mem_range.mp hk
    have aB := held_framed_mask_action_bm β0 H U Um (R' k)
    obtain ⟨C₀, ac₀⟩ := aB.2
    have vB : BM (fun z => |A (R' k) z|) :=
      ⟨aB.1.abs, C₀, fun z => by simpa only [abs_abs] using ac₀ z⟩
    refine integral_mono (μ := μ) (wBM M).int ((wBM k).mul vB).int fun z => ?_
    have hsub : Finset.range (k + 1) ⊆ Finset.range M := Finset.range_mono hk'
    have hWM : W M z ≤ W (k + 1) z := by
      dsimp only [W]
      rw [← Finset.prod_sdiff hsub]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        (Finset.prod_le_one (fun _ _ => abs_nonneg _)
          (fun j _ => (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))))
    have hWk1 : W (k + 1) z = W k z * |contourOdds (A (R' k) z)| := by
      dsimp only [W]
      rw [Finset.prod_range_succ]
    have hodds : |contourOdds (A (R' k) z)| ≤ |A (R' k) z| :=
      (abs_contourOdds_le _).trans (by linarith only [Real.add_one_le_exp (-|A (R' k) z|)])
    exact hWM.trans (hWk1.le.trans (mul_le_mul_of_nonneg_left hodds (wNonneg k z)))
  have hsum_le : (M : ℝ) * ∫ z, W M z ∂μ ≤ debit * lambda ^ m := by
    have h1 : (M : ℝ) * ∫ z, W M z ∂μ = ∑ _k ∈ Finset.range M, ∫ z, W M z ∂μ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h1]
    exact (Finset.sum_le_sum hstep_le).trans hbud
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM0
  have hWM_le : ∫ z, W M z ∂μ ≤ (debit * lambda ^ m) / (M : ℝ) :=
    (le_div_iff₀' hM_pos).mpr hsum_le
  have hprod_eq : (fun z => ∏ k : Fin M, |contourOdds (A (R k) z)|) = W M := by
    funext z
    dsimp only [W]
    rw [← Fin.prod_univ_eq_prod_range (fun k => |contourOdds (A (R' k) z)|)]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [R', dif_pos k.isLt, Fin.eta]
  dsimp only at hcov
  rw [hprod_eq] at hcov
  exact hcov.trans (mul_le_mul_of_nonneg_left hWM_le (div_nonneg (mul_nonneg Df0 Dg0) (by norm_num)))

/-- Exponential-rate corollary of `pisot_marked_arrival_covariance_le_div`:
for any target `k : ℕ`, choosing `M > debit * lambda ^ m * Real.exp k` gives
`|refinedWilsonCovariance| ≤ (Df * Dg) / 2 * Real.exp (-k)` uniformly in `n, N, β ≥ 1`,
with no `exteriorQuiet` and no `M^3` fixed-forest obstruction. -/
theorem pisot_marked_arrival_covariance_exp_contraction
    (σ : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly σ.mat.charpoly lambda)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover))
    (k : ℕ) (debit : ℝ) (debit0 : 0 < debit) :
    ∃ (depth : ℕ),
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (origin : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N origin (pisotRefinedCoverEdges σ m E)
        ∃ (S : Finset (PinnedLink N a n)) (F : HeldShellForest S),
          let H := F.frameSupport
          ∀ (_direction : Flat a)
            (s u : Fin (N + 1)) (Src D : Finset (Tile a n))
            (_srcChart : ∀ e ∈ Src, (e.1 e.2 - 0).val + 1 < n.val)
            (_endChart : ∀ e ∈ D, (e.1 e.2 - 0).val + 1 < n.val)
            (_recordSrc : ∀ e ∈ Src, let c := refinedWilsonCoreRoute σ m origin 0 n (s, e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N + 1)
            (_recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute σ m origin 0 n (u, e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N + 1)
            (f g : Leaf SUtwo a n → ℝ) (_fb : BM f) (_gb : BM g)
            {Df Dg : ℝ} (_Df0 : 0 ≤ Df) (_Dg0 : 0 ≤ Dg)
            (_fosc : ∀ X Y, |f X - f Y| ≤ Df) (_gosc : ∀ X Y, |g X - g Y| ≤ Dg)
            (_fLocal : ∀ X Y, (∀ e ∈ Src, X e = Y e) → f X = f Y)
            (_gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
            (_fInv : ∀ c X, f (repaint a X c) = f X)
            (_gInv : ∀ c X, g (repaint a X c) = g X),
            let Target := refinedWilsonSliceCoreSupport σ m origin 0 n N u D
            let Source := refinedWilsonSliceCoreSupport σ m origin 0 n N s Src
            let Fixed := Source ∪ H ∪
              Finset.univ.image (fun e : Tile a n => ((0 : Fin (N + 1)), e)) ∪
              Finset.univ.image (fun e : Tile a n => (Fin.last N, e))
            ∃ M : ℕ, 0 < M ∧
              ((∀ e : Tile a n, (0, e) ∉ Target) →
              (∀ d < 2 * M, ∀ x ∈ Fixed, ¬ PinnedMarkedReach H (Target \ H) Chart d x) →
              ∀ {β : ℝ}, 1 ≤ β →
                |refinedWilsonCovariance β σ m origin 0 n N s u f g| ≤
                  (Df * Dg) / 2 * Real.exp (-(k : ℝ))) := by
  classical
  obtain ⟨depth, hbase⟩ := pisot_marked_arrival_covariance_le_div σ pisot irr lengths a E debit debit0
  refine ⟨depth, fun m hm margin => ?_⟩
  obtain ⟨origin, limit, hnat⟩ := hbase m hm margin
  refine ⟨origin, limit, fun n N hn hN inside => ?_⟩
  obtain ⟨S, F, hstep⟩ := hnat n N hn hN inside
  refine ⟨S, F, ?_⟩
  intro H direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb Df Dg
    Df0 Dg0 fosc gosc fLocal gLocal fInv gInv Target Source Fixed
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (debit * lambda ^ m * Real.exp (k : ℝ))
  let M : ℕ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_right M₀ 1)
  refine ⟨M, hM_pos, fun padEnd gap β β1 => ?_⟩
  have hbound := hstep direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb
    Df0 Dg0 fosc gosc fLocal gLocal fInv gInv M hM_pos padEnd gap β1
  have hM_real : (debit * lambda ^ m * Real.exp (k : ℝ)) < (M : ℝ) :=
    lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_left M₀ 1)
  have hM_pos_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hdiv : debit * lambda ^ m / (M : ℝ) ≤ Real.exp (-(k : ℝ)) := by
    rw [div_le_iff₀ hM_pos_real, Real.exp_neg]
    have hexp : 0 < Real.exp (k : ℝ) := Real.exp_pos _
    have hmul : debit * lambda ^ m < (M : ℝ) * (Real.exp (k : ℝ))⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (lt_div_iff₀ hexp).mpr hM_real
    exact hmul.le.trans_eq (mul_comm _ _)
  exact hbound.trans (mul_le_mul_of_nonneg_left hdiv (div_nonneg (mul_nonneg Df0 Dg0) (by norm_num)))

end

end Foundations.Substitutions.WilsonTick
