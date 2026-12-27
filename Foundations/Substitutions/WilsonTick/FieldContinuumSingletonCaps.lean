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

end

end Foundations.Substitutions.WilsonTick
