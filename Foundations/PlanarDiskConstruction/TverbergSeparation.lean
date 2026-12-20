import Mathlib
import Foundations.Homology.SingularChains
import Foundations.Homology.SingularHomologyFunctoriality
import Foundations.Homology.PrismHomotopyInvariance
import Foundations.Homology.BarycentricSubdivision
import Foundations.Homology.RelativeHomologyExcision
import Foundations.Homology.ExcisionSupportBundles
import Foundations.Homology.UnionIntersectionHomology
import Foundations.Homology.ReducedHomologyComponents
import Foundations.PolygonGeometry.Core

namespace Sources.TverbergSeparation
open Foundations.Homology.SingularChains
open Foundations.Homology.SingularHomologyFunctoriality
open Foundations.Homology.PrismHomotopyInvariance
open Foundations.Homology.BarycentricSubdivision
open Foundations.Homology.RelativeHomologyExcision
open Foundations.Homology.ExcisionSupportBundles
open Foundations.Homology.UnionIntersectionHomology
open Foundations.Homology.ReducedHomologyComponents
open Foundations.PolygonGeometry.Core

variable {X : Type*} [TopologicalSpace X]

def polygonTrace (P : PolygonLoop) : Set (ℝ × ℝ) :=
  {p | ∃ i : Fin P.vertices.length,
    p ∈ closedSegmentR
      (polygonEdgeAt P.vertices i).1
      (polygonEdgeAt P.vertices i).2}


def ComplementJoined
    (F : Set (ℝ × ℝ)) (p q : ℝ × ℝ) : Prop :=
  ∃ γ : Path p q, Set.range γ ⊆ Fᶜ


def ComplementAtLeastTwo (F : Set (ℝ × ℝ)) : Prop :=
  ∃ p q, p ∉ F ∧ q ∉ F ∧ ¬ ComplementJoined F p q


def ComplementAtMostTwo (F : Set (ℝ × ℝ)) : Prop :=
  ¬ ∃ p q r,
    p ∉ F ∧ q ∉ F ∧ r ∉ F ∧
    ¬ ComplementJoined F p q ∧
    ¬ ComplementJoined F p r ∧
    ¬ ComplementJoined F q r


def JordanSeparation (F : Set (ℝ × ℝ)) : Prop :=
  ComplementAtLeastTwo F ∧ ComplementAtMostTwo F


def VertexXGeneric (P : PolygonLoop) : Prop :=
  ∀ i j : Fin P.vertices.length,
    i ≠ j → P.vertices[i].1 ≠ P.vertices[j].1


def upwardRayCrossesEdge
    (p a b : ℝ × ℝ) : Prop :=
  ((a.1 ≤ p.1 ∧ p.1 < b.1) ∨
   (b.1 ≤ p.1 ∧ p.1 < a.1)) ∧
  p.2 <
    a.2 + ((p.1 - a.1) / (b.1 - a.1)) * (b.2 - a.2)


noncomputable def upwardCrossingCount
    (P : PolygonLoop) (p : ℝ × ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : Fin P.vertices.length =>
    upwardRayCrossesEdge p
      (polygonEdgeAt P.vertices e).1
      (polygonEdgeAt P.vertices e).2).card


noncomputable def upwardParity
    (P : PolygonLoop) (p : ℝ × ℝ) : ℕ :=
  upwardCrossingCount P p % 2


def PolygonParityLocallyConstant : Prop :=
  ∀ (P : PolygonLoop),
    IsGeometricallySimplePolygonLoop P →
    VertexXGeneric P →
    ∀ p ∉ polygonTrace P,
      ∃ ε > 0, ∀ q,
        dist p q < ε →
        q ∉ polygonTrace P →
        upwardParity P q = upwardParity P p




theorem complementJoined_symm
    (F : Set (ℝ × ℝ)) {p q : ℝ × ℝ}
    (h : ComplementJoined F p q) :
    ComplementJoined F q p := by
  rcases h with ⟨γ,hγ⟩
  refine ⟨γ.symm, ?_⟩
  rw [Path.symm_range]
  exact hγ


theorem complementJoined_trans
    (F : Set (ℝ × ℝ)) {p q r : ℝ × ℝ}
    (hpq : ComplementJoined F p q)
    (hqr : ComplementJoined F q r) :
    ComplementJoined F p r := by
  rcases hpq with ⟨γ,hγ⟩
  rcases hqr with ⟨η,hη⟩
  refine ⟨γ.trans η, ?_⟩
  rw [Path.trans_range]
  exact Set.union_subset hγ hη


theorem complementJoined_of_reach_same_pathConnected
    (F A : Set (ℝ × ℝ))
    (hA : IsPathConnected A)
    (hAF : A ⊆ Fᶜ)
    {p q a b : ℝ × ℝ}
    (ha : a ∈ A) (hb : b ∈ A)
    (hpa : ComplementJoined F p a)
    (hqb : ComplementJoined F q b) :
    ComplementJoined F p q := by
  rcases hA.joinedIn a ha b hb with ⟨γ,hγ⟩
  have hab : ComplementJoined F a b := by
    refine ⟨γ, ?_⟩
    intro x hx
    rcases hx with ⟨t,rfl⟩
    exact hAF (hγ t)
  exact complementJoined_trans F hpa
    (complementJoined_trans F hab
      (complementJoined_symm F hqb))


theorem constant_of_locally_eventually_const
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {Y : Type*}
    (f : X → Y) (h : ∀ t, ∃ U ∈ nhds t, ∀ s ∈ U, f s = f t) :
    ∀ s t, f s = f t := by
  have hlc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro x
    rw [Filter.eventually_iff_exists_mem]; exact h x
  exact fun s t => IsLocallyConstant.iff_is_const.mp hlc s t


theorem parityConstantOnComplementPath
    (hloc : PolygonParityLocallyConstant)
    (P : PolygonLoop) (hP : IsGeometricallySimplePolygonLoop P)
    (hgen : VertexXGeneric P)
    {p q : ℝ × ℝ} (γ : Path p q)
    (hγ : Set.range γ ⊆ (polygonTrace P)ᶜ) :
    upwardParity P p = upwardParity P q := by
  set f : unitInterval → ℕ := fun t => upwardParity P (γ t) with hf
  have hlocal : ∀ t : unitInterval, ∃ U ∈ nhds t, ∀ s ∈ U, f s = f t := by
    intro t
    have hmem : γ t ∉ polygonTrace P := hγ ⟨t, rfl⟩
    rcases hloc P hP hgen (γ t) hmem with ⟨ε, hε, hpar⟩
    refine ⟨γ ⁻¹' Metric.ball (γ t) ε, ?_, ?_⟩
    · exact γ.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
    · intro s hs
      have hds : dist (γ t) (γ s) < ε := by
        have := Metric.mem_ball.mp hs; rwa [dist_comm] at this
      have hsc : γ s ∉ polygonTrace P := hγ ⟨s, rfl⟩
      show upwardParity P (γ s) = upwardParity P (γ t)
      exact hpar (γ s) hds hsc
  have hconst := constant_of_locally_eventually_const f hlocal (0 : unitInterval) (1 : unitInterval)
  have h0 : f 0 = upwardParity P p := by rw [hf]; simp [γ.source]
  have h1 : f 1 = upwardParity P q := by rw [hf]; simp [γ.target]
  rw [← h0, ← h1]; exact hconst


theorem polygonComplementAtLeastTwo
    (hloc : PolygonParityLocallyConstant)
    (P : PolygonLoop) (hP : IsGeometricallySimplePolygonLoop P)
    (hgen : VertexXGeneric P)
    (hopp : ∃ p q, p ∉ polygonTrace P ∧ q ∉ polygonTrace P ∧
      upwardParity P p ≠ upwardParity P q) :
    ComplementAtLeastTwo (polygonTrace P) := by
  rcases hopp with ⟨p, q, hp, hq, hneq⟩
  refine ⟨p, q, hp, hq, ?_⟩
  rintro ⟨γ, hγ⟩
  exact hneq (parityConstantOnComplementPath hloc P hP hgen γ hγ)


theorem polygonComplementAtMostTwo_of_twoBands
    (P : PolygonLoop)
    (A B : Set (ℝ × ℝ))
    (hA : IsPathConnected A) (hB : IsPathConnected B)
    (hAF : A ⊆ (polygonTrace P)ᶜ) (hBF : B ⊆ (polygonTrace P)ᶜ)
    (hreach : ∀ p ∉ polygonTrace P,
      (∃ a ∈ A, ComplementJoined (polygonTrace P) p a) ∨
      (∃ b ∈ B, ComplementJoined (polygonTrace P) p b)) :
    ComplementAtMostTwo (polygonTrace P) := by
  rintro ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩
  set F := polygonTrace P
  rcases hreach p hp with ⟨a, ha, hpa⟩ | ⟨a, ha, hpa⟩ <;>
    rcases hreach q hq with ⟨b, hb, hqb⟩ | ⟨b, hb, hqb⟩ <;>
    rcases hreach r hr with ⟨c, hc, hrc⟩ | ⟨c, hc, hrc⟩
  · exact hpq (complementJoined_of_reach_same_pathConnected F A hA hAF ha hb hpa hqb)
  · exact hpq (complementJoined_of_reach_same_pathConnected F A hA hAF ha hb hpa hqb)
  · exact hpr (complementJoined_of_reach_same_pathConnected F A hA hAF ha hc hpa hrc)
  · exact hqr (complementJoined_of_reach_same_pathConnected F B hB hBF hb hc hqb hrc)
  · exact hqr (complementJoined_of_reach_same_pathConnected F A hA hAF hb hc hqb hrc)
  · exact hpr (complementJoined_of_reach_same_pathConnected F B hB hBF ha hc hpa hrc)
  · exact hpq (complementJoined_of_reach_same_pathConnected F B hB hBF ha hb hpa hqb)
  · exact hpq (complementJoined_of_reach_same_pathConnected F B hB hBF ha hb hpa hqb)



theorem evenExteriorPoint (P : PolygonLoop) :
    ∃ p, p ∉ polygonTrace P ∧ upwardParity P p = 0 := by
  classical
  have hne : Nonempty (Fin P.vertices.length) := ⟨⟨0, by have := P.atLeastThree; omega⟩⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ e : Fin P.vertices.length, (P.vertices.get e).2 < M := by
    refine ⟨(Finset.univ.sup' Finset.univ_nonempty
      (fun e : Fin P.vertices.length => (P.vertices.get e).2)) + 1, fun e => ?_⟩
    have := Finset.le_sup' (fun e : Fin P.vertices.length => (P.vertices.get e).2)
      (Finset.mem_univ e)
    linarith
  refine ⟨(0, M), ?_, ?_⟩
  · rintro ⟨e, t, ht, hpe⟩
    rw [Set.mem_Icc] at ht
    have hp2 : M = (1 - t) * (polygonEdgeAt P.vertices e).1.2
        + t * (polygonEdgeAt P.vertices e).2.2 := congrArg Prod.snd hpe
    have ha : (polygonEdgeAt P.vertices e).1.2 < M := hM e
    have hb : (polygonEdgeAt P.vertices e).2.2 < M := hM (polygonNextIndex P e)
    nlinarith [ht.1, ht.2, ha, hb,
      mul_nonneg (show (0:ℝ) ≤ 1 - t by linarith) (show (0:ℝ) ≤ M - (polygonEdgeAt P.vertices e).1.2 by linarith),
      mul_nonneg ht.1 (show (0:ℝ) ≤ M - (polygonEdgeAt P.vertices e).2.2 by linarith)]
  · have hcount : upwardCrossingCount P (0, M) = 0 := by
      unfold upwardCrossingCount
      simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _
      rintro ⟨hstr, hlt⟩
      simp only at hlt
      set a := (polygonEdgeAt P.vertices e).1 with hae
      set b := (polygonEdgeAt P.vertices e).2 with hbe
      have ha : a.2 < M := hM e
      have hb : b.2 < M := hM (polygonNextIndex P e)
      rcases hstr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · -- a.1 ≤ 0 < b.1
        have hba : (0:ℝ) < b.1 - a.1 := by simp only at h1 h2; linarith
        rw [show a.2 + (((0:ℝ) - a.1) / (b.1 - a.1)) * (b.2 - a.2)
              = a.2 + ((0 - a.1) * (b.2 - a.2)) / (b.1 - a.1) by ring,
            ← sub_lt_iff_lt_add', lt_div_iff₀ hba] at hlt
        simp only at h1 h2
        nlinarith [mul_pos (show (0:ℝ) < M - a.2 by linarith) h2,
          mul_nonneg (show (0:ℝ) ≤ -a.1 by linarith) (show (0:ℝ) ≤ M - b.2 by linarith), hlt]
      · -- b.1 ≤ 0 < a.1
        have hba : b.1 - a.1 < 0 := by simp only at h1 h2; linarith
        rw [show a.2 + (((0:ℝ) - a.1) / (b.1 - a.1)) * (b.2 - a.2)
              = a.2 + ((0 - a.1) * (b.2 - a.2)) / (b.1 - a.1) by ring,
            ← sub_lt_iff_lt_add', lt_div_iff_of_neg hba] at hlt
        simp only at h1 h2
        nlinarith [mul_pos (show (0:ℝ) < M - a.2 by linarith) (show (0:ℝ) < a.1 by linarith),
          mul_nonneg (show (0:ℝ) ≤ -b.1 by linarith) (show (0:ℝ) ≤ M - b.2 by linarith), hlt]
    unfold upwardParity
    rw [hcount]


noncomputable def hgt (a b p : ℝ × ℝ) : ℝ :=
  p.2 - (a.2 + ((p.1 - a.1) / (b.1 - a.1)) * (b.2 - a.2))


theorem continuous_hgt (a b : ℝ × ℝ) : Continuous (hgt a b) := by unfold hgt; fun_prop


def strad (q a b : ℝ × ℝ) : Prop :=
  (a.1 ≤ q.1 ∧ q.1 < b.1) ∨ (b.1 ≤ q.1 ∧ q.1 < a.1)


theorem urc_iff (q a b : ℝ × ℝ) :
    upwardRayCrossesEdge q a b ↔ (strad q a b ∧ hgt a b q < 0) := by
  unfold upwardRayCrossesEdge strad hgt
  constructor
  · rintro ⟨hs, ht⟩; exact ⟨hs, by linarith⟩
  · rintro ⟨hs, ht⟩; exact ⟨hs, by linarith⟩


theorem coord_dist_lt {p q : ℝ × ℝ} {ε : ℝ} (h : dist p q < ε) :
    |q.1 - p.1| < ε ∧ |q.2 - p.2| < ε := by
  rw [Prod.dist_eq, max_lt_iff] at h
  refine ⟨?_, ?_⟩
  · rw [abs_sub_comm, ← Real.dist_eq]; exact h.1
  · rw [abs_sub_comm, ← Real.dist_eq]; exact h.2


theorem strad_locally_const {p a b : ℝ × ℝ}
    (hpa : p.1 ≠ a.1) (hpb : p.1 ≠ b.1) :
    ∃ ε > 0, ∀ q : ℝ × ℝ, |q.1 - p.1| < ε → (strad q a b ↔ strad p a b) := by
  unfold strad
  rcases lt_trichotomy a.1 b.1 with hab | hab | hab
  · rcases lt_trichotomy p.1 a.1 with hp | hp | hp
    · refine ⟨a.1 - p.1, by linarith, fun q hq => ?_⟩
      rw [abs_lt] at hq
      constructor <;> rintro (⟨h1,h2⟩|⟨h1,h2⟩) <;> constructor <;> constructor <;> first | linarith | (exfalso; linarith)
    · exact absurd hp hpa
    · rcases lt_trichotomy p.1 b.1 with hpb' | hpb' | hpb'
      · refine ⟨min (p.1 - a.1) (b.1 - p.1), by simp; constructor <;> linarith, fun q hq => ?_⟩
        rw [abs_lt] at hq
        have h1 : a.1 < q.1 := by
          have := hq.1; have := min_le_left (p.1 - a.1) (b.1 - p.1); linarith
        have h2 : q.1 < b.1 := by
          have := hq.2; have := min_le_right (p.1 - a.1) (b.1 - p.1); linarith
        constructor <;> intro _ <;> exact Or.inl ⟨by linarith, by linarith⟩
      · exact absurd hpb' hpb
      · refine ⟨p.1 - b.1, by linarith, fun q hq => ?_⟩
        rw [abs_lt] at hq
        constructor <;> rintro (⟨h1,h2⟩|⟨h1,h2⟩) <;> exfalso <;> linarith
  · refine ⟨1, one_pos, fun q hq => ?_⟩
    constructor <;> rintro (⟨h1,h2⟩|⟨h1,h2⟩) <;> exfalso <;> linarith
  · rcases lt_trichotomy p.1 b.1 with hp | hp | hp
    · refine ⟨b.1 - p.1, by linarith, fun q hq => ?_⟩
      rw [abs_lt] at hq
      constructor <;> rintro (⟨h1,h2⟩|⟨h1,h2⟩) <;> exfalso <;> linarith
    · exact absurd hp hpb
    · rcases lt_trichotomy p.1 a.1 with hp2 | hp2 | hp2
      · refine ⟨min (p.1 - b.1) (a.1 - p.1), by simp; constructor <;> linarith, fun q hq => ?_⟩
        rw [abs_lt] at hq
        have h1 : b.1 < q.1 := by
          have := hq.1; have := min_le_left (p.1 - b.1) (a.1 - p.1); linarith
        have h2 : q.1 < a.1 := by
          have := hq.2; have := min_le_right (p.1 - b.1) (a.1 - p.1); linarith
        constructor <;> intro _ <;> exact Or.inr ⟨by linarith, by linarith⟩
      · exact absurd hp2 hpa
      · refine ⟨p.1 - a.1, by linarith, fun q hq => ?_⟩
        rw [abs_lt] at hq
        constructor <;> rintro (⟨h1,h2⟩|⟨h1,h2⟩) <;> exfalso <;> linarith




theorem hgt_sign_locally_const {p a b : ℝ × ℝ} (h : hgt a b p ≠ 0) :
    ∃ ε > 0, ∀ q : ℝ × ℝ, dist p q < ε → (hgt a b q < 0 ↔ hgt a b p < 0) := by
  rcases lt_or_gt_of_ne h with hlt | hgt0
  · have hopen : IsOpen ((hgt a b) ⁻¹' {x : ℝ | x < 0}) :=
      (continuous_hgt a b).isOpen_preimage _ isOpen_Iio
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen p hlt
    refine ⟨ε, hε, fun q hq => ?_⟩
    have : hgt a b q < 0 := hball (by rwa [Metric.mem_ball, dist_comm])
    simp [this, hlt]
  · have hopen : IsOpen ((hgt a b) ⁻¹' {x : ℝ | 0 < x}) :=
      (continuous_hgt a b).isOpen_preimage _ isOpen_Ioi
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen p hgt0
    refine ⟨ε, hε, fun q hq => ?_⟩
    have : (0:ℝ) < hgt a b q := hball (by rwa [Metric.mem_ball, dist_comm])
    constructor <;> intro hc <;> linarith


theorem mem_closedSegment_of_hgt_zero {p a b : ℝ × ℝ}
    (hs : strad p a b) (h0 : hgt a b p = 0) :
    p ∈ closedSegmentR a b := by
  have hne : b.1 - a.1 ≠ 0 := by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro hc <;> [(have : a.1 < b.1 := by linarith); (have : b.1 < a.1 := by linarith)] <;> linarith
  set t := (p.1 - a.1) / (b.1 - a.1) with ht
  have htmul : t * (b.1 - a.1) = p.1 - a.1 := by
    rw [ht, div_mul_cancel₀ _ hne]
  have ht01 : 0 ≤ t ∧ t ≤ 1 := by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hpos : 0 < b.1 - a.1 := by linarith
      constructor
      · rw [ht]; apply div_nonneg <;> linarith
      · rw [ht, div_le_one hpos]; linarith
    · have hnegd : b.1 - a.1 < 0 := by linarith
      constructor
      · rw [ht]; exact div_nonneg_iff.mpr (Or.inr ⟨by linarith, by linarith⟩)
      · rw [ht, div_le_iff_of_neg hnegd]; linarith
  have hy : p.2 = a.2 + t * (b.2 - a.2) := by
    have := h0; unfold hgt at this; rw [← ht] at this; linarith
  refine ⟨t, ⟨ht01.1, ht01.2⟩, ?_⟩
  apply Prod.ext
  · simp only; nlinarith [htmul]
  · simp only; linarith [hy]




theorem urc_locally_const_edge {P : PolygonLoop} {p : ℝ × ℝ}
    (hp : p ∉ polygonTrace P)
    (hcol : ∀ i : Fin P.vertices.length, p.1 ≠ (P.vertices.get i).1)
    (e : Fin P.vertices.length) :
    ∃ ε > 0, ∀ q : ℝ × ℝ, dist p q < ε →
      (upwardRayCrossesEdge q
          (polygonEdgeAt P.vertices e).1 (polygonEdgeAt P.vertices e).2
        ↔ upwardRayCrossesEdge p
          (polygonEdgeAt P.vertices e).1 (polygonEdgeAt P.vertices e).2) := by
  set a := (polygonEdgeAt P.vertices e).1 with hae
  set b := (polygonEdgeAt P.vertices e).2 with hbe
  have hpa : p.1 ≠ a.1 := hcol e
  have hpb : p.1 ≠ b.1 := hcol (polygonNextIndex P e)
  obtain ⟨ε1, hε1, hs⟩ := strad_locally_const hpa hpb
  simp only [urc_iff]
  by_cases hsp : strad p a b
  · by_cases hh0 : hgt a b p = 0
    · exact absurd ⟨e, mem_closedSegment_of_hgt_zero hsp hh0⟩ hp
    · obtain ⟨ε2, hε2, hsign⟩ := hgt_sign_locally_const hh0
      refine ⟨min ε1 ε2, lt_min hε1 hε2, fun q hq => ?_⟩
      have hsq := hs q (lt_of_lt_of_le (coord_dist_lt hq).1 (min_le_left ε1 ε2))
      have hsgn := hsign q (lt_of_lt_of_le hq (min_le_right ε1 ε2))
      rw [hsq, hsgn]
  · refine ⟨ε1, hε1, fun q hq => ?_⟩
    have hsq := hs q (lt_of_lt_of_le (coord_dist_lt hq).1 le_rfl)
    constructor
    · rintro ⟨h1, _⟩; exact absurd (hsq.mp h1) hsp
    · rintro ⟨h1, _⟩; exact absurd h1 hsp


theorem countLocalOffVertex_pointwise {P : PolygonLoop} {p : ℝ × ℝ}
    (hp : p ∉ polygonTrace P)
    (hcol : ∀ i : Fin P.vertices.length, p.1 ≠ (P.vertices.get i).1) :
    ∃ ε > 0, ∀ q : ℝ × ℝ, dist p q < ε →
      upwardCrossingCount P q
        = upwardCrossingCount P p := by
  classical
  have hne : Nonempty (Fin P.vertices.length) := ⟨⟨0, by have := P.atLeastThree; omega⟩⟩
  choose εf hεf hεprop using fun e => urc_locally_const_edge hp hcol e
  refine ⟨Finset.univ.inf' Finset.univ_nonempty εf,
    (Finset.lt_inf'_iff _).mpr (fun e _ => hεf e), fun q hq => ?_⟩
  have hmatch : ∀ e : Fin P.vertices.length,
      upwardRayCrossesEdge q
          (polygonEdgeAt P.vertices e).1 (polygonEdgeAt P.vertices e).2
        ↔ upwardRayCrossesEdge p
          (polygonEdgeAt P.vertices e).1 (polygonEdgeAt P.vertices e).2 :=
    fun e => hεprop e q (lt_of_lt_of_le hq (Finset.inf'_le εf (Finset.mem_univ e)))
  unfold upwardCrossingCount
  congr 1
  apply Finset.filter_congr
  intro e _
  simp only [hmatch e]


def CountNearVertex : Prop :=
  ∀ (P : PolygonLoop), IsGeometricallySimplePolygonLoop P → VertexXGeneric P →
    ∀ p ∉ polygonTrace P,
      (∃ i : Fin P.vertices.length, p.1 = (P.vertices.get i).1) →
      ∃ ε > 0, ∀ q, dist p q < ε → q ∉ polygonTrace P →
        upwardCrossingCount P q = upwardCrossingCount P p + 2 ∨
        upwardCrossingCount P p = upwardCrossingCount P q + 2 ∨
        upwardCrossingCount P q = upwardCrossingCount P p


theorem polygonParityLocallyConstant_of_countNear
    (hnear : CountNearVertex) : PolygonParityLocallyConstant := by
  intro P hP hgen p hp
  by_cases hv : ∃ i : Fin P.vertices.length, p.1 = (P.vertices.get i).1
  · obtain ⟨ε, hε, hc⟩ := hnear P hP hgen p hp hv
    refine ⟨ε, hε, fun q hd hq => ?_⟩
    unfold upwardParity
    rcases hc q hd hq with h | h | h <;> omega
  · push_neg at hv
    obtain ⟨ε, hε, hc⟩ := countLocalOffVertex_pointwise hp hv
    exact ⟨ε, hε, fun q hd _ => by unfold upwardParity; rw [hc q hd]⟩


theorem urc_lc_edge' {P : PolygonLoop} {p : ℝ × ℝ}
    (hp : p ∉ polygonTrace P) (e : Fin P.vertices.length)
    (hpa : p.1 ≠ (polygonEdgeAt P.vertices e).1.1)
    (hpb : p.1 ≠ (polygonEdgeAt P.vertices e).2.1) :
    ∃ ε > 0, ∀ q : ℝ × ℝ, dist p q < ε →
      (upwardRayCrossesEdge q (polygonEdgeAt P.vertices e).1 (polygonEdgeAt P.vertices e).2
        ↔ upwardRayCrossesEdge p (polygonEdgeAt P.vertices e).1 (polygonEdgeAt P.vertices e).2) := by
  set a := (polygonEdgeAt P.vertices e).1
  set b := (polygonEdgeAt P.vertices e).2
  obtain ⟨ε1, hε1, hs⟩ := strad_locally_const hpa hpb
  simp only [urc_iff]
  by_cases hsp : strad p a b
  · by_cases hh0 : hgt a b p = 0
    · exact absurd ⟨e, mem_closedSegment_of_hgt_zero hsp hh0⟩ hp
    · obtain ⟨ε2, hε2, hsign⟩ := hgt_sign_locally_const hh0
      refine ⟨min ε1 ε2, lt_min hε1 hε2, fun q hq => ?_⟩
      rw [hs q (lt_of_lt_of_le (coord_dist_lt hq).1 (min_le_left ε1 ε2)),
          hsign q (lt_of_lt_of_le hq (min_le_right ε1 ε2))]
  · refine ⟨ε1, hε1, fun q hq => ?_⟩
    have hsq := hs q (lt_of_lt_of_le (coord_dist_lt hq).1 le_rfl)
    constructor
    · rintro ⟨h1, _⟩; exact absurd (hsq.mp h1) hsp
    · rintro ⟨h1, _⟩; exact absurd h1 hsp




theorem strad_col_fst {a b : ℝ × ℝ} {v : ℝ} (hav : a.1 = v) (hbv : b.1 ≠ v) {q : ℝ × ℝ}
    (hq : |q.1 - v| < |b.1 - v|) :
    (strad q a b ↔ ((v ≤ q.1 ∧ v < b.1) ∨ (q.1 < v ∧ b.1 < v))) := by
  unfold strad
  rw [hav, abs_lt] at *
  rcases lt_or_ge q.1 v with hlt | hge <;>
    rcases lt_or_gt_of_ne hbv with hb | hb <;>
    [rw [abs_of_neg (by linarith)] at hq;
     rw [abs_of_pos (by linarith)] at hq;
     rw [abs_of_neg (by linarith)] at hq;
     rw [abs_of_pos (by linarith)] at hq] <;>
    (constructor <;> intro h <;>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
        | (left; constructor <;> linarith)
        | (right; constructor <;> linarith)
        | (exfalso; linarith))


theorem strad_col_snd {a b : ℝ × ℝ} {v : ℝ} (hbv : b.1 = v) (hav : a.1 ≠ v) {q : ℝ × ℝ}
    (hq : |q.1 - v| < |a.1 - v|) :
    (strad q a b ↔ ((v ≤ q.1 ∧ v < a.1) ∨ (q.1 < v ∧ a.1 < v))) := by
  unfold strad
  rw [hbv, abs_lt] at *
  rcases lt_or_ge q.1 v with hlt | hge <;>
    rcases lt_or_gt_of_ne hav with ha | ha <;>
    [rw [abs_of_neg (by linarith)] at hq;
     rw [abs_of_pos (by linarith)] at hq;
     rw [abs_of_neg (by linarith)] at hq;
     rw [abs_of_pos (by linarith)] at hq] <;>
    (constructor <;> intro h <;>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
        | (left; constructor <;> linarith)
        | (right; constructor <;> linarith)
        | (exfalso; linarith))



theorem prevIdx_ne_self {P : PolygonLoop} (i : Fin P.vertices.length)
    (hn : 2 < P.vertices.length) : polygonPrevIndex P i ≠ i := by
  intro h; have hv := congrArg Fin.val h
  rw [polygonPrevIndex_piecewise] at hv
  have hlt := i.isLt; split_ifs at hv <;> omega


theorem nextIdx_ne_self {P : PolygonLoop} (i : Fin P.vertices.length)
    (hn : 2 < P.vertices.length) : polygonNextIndex P i ≠ i := by
  intro h; have hv := congrArg Fin.val h
  rw [polygonNextIndex_piecewise] at hv
  have hlt := i.isLt; split_ifs at hv <;> omega


theorem edge_prev_eq {P : PolygonLoop} (i : Fin P.vertices.length) :
    polygonEdgeAt P.vertices (polygonPrevIndex P i)
      = (P.vertices.get (polygonPrevIndex P i), P.vertices.get i) := by
  have h2 : (polygonEdgeAt P.vertices (polygonPrevIndex P i)).2
      = P.vertices.get (polygonNextIndex P (polygonPrevIndex P i)) := rfl
  rw [Prod.ext_iff]
  refine ⟨rfl, ?_⟩
  rw [h2, polygonNext_polygonPrev]


theorem edge_self_eq {P : PolygonLoop} (i : Fin P.vertices.length) :
    polygonEdgeAt P.vertices i
      = (P.vertices.get i, P.vertices.get (polygonNextIndex P i)) := rfl


theorem countNearVertex_holds : CountNearVertex := by
  classical
  intro P hP hgen p hp hex
  obtain ⟨vi, hpv⟩ := hex
  have hn3 : 2 < P.vertices.length := by have := P.atLeastThree; omega
  set v := P.vertices.get vi with hvdef
  set u := P.vertices.get (polygonPrevIndex P vi) with hudef
  set w := P.vertices.get (polygonNextIndex P vi) with hwdef
  have hp1 : p.1 = v.1 := hpv
  have hane : polygonPrevIndex P vi ≠ vi := prevIdx_ne_self vi hn3
  have hvtr : v ∈ polygonTrace P := by
    refine ⟨vi, ?_⟩
    rw [edge_self_eq vi]
    exact left_mem_closedSegmentR _ _
  have hpv2 : p.2 ≠ v.2 := by
    intro h2
    apply hp
    rw [show p = v from Prod.ext hp1 h2]
    exact hvtr
  have huv : u.1 ≠ v.1 := hgen _ _ hane
  have hwv : w.1 ≠ v.1 := hgen _ _ (nextIdx_ne_self vi hn3)
  have hguv : hgt u v p ≠ 0 := by
    unfold hgt; rw [hp1, div_self (sub_ne_zero.mpr (Ne.symm huv))]
    simp only [one_mul]; intro hc; apply hpv2; linarith
  have hgvw : hgt v w p ≠ 0 := by
    unfold hgt; rw [hp1]
    simp only [sub_self, zero_div, zero_mul, add_zero]; intro hc; apply hpv2; linarith
  obtain ⟨εa, hεa, hsigna⟩ := hgt_sign_locally_const hguv
  obtain ⟨εb, hεb, hsignb⟩ := hgt_sign_locally_const hgvw
  have hoth : ∀ e ∈ (Finset.univ \ ({polygonPrevIndex P vi, vi} : Finset (Fin P.vertices.length))),
      ∃ ε > 0, ∀ q, dist p q < ε →
        (upwardRayCrossesEdge q (polygonEdgeAt P.vertices e).1 (polygonEdgeAt P.vertices e).2
          ↔ upwardRayCrossesEdge p (polygonEdgeAt P.vertices e).1
            (polygonEdgeAt P.vertices e).2) := by
    intro e he
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at he
    push_neg at he
    have hev : e ≠ vi := he.2.2
    have hepv : polygonNextIndex P e ≠ vi := by
      intro hc; apply he.2.1
      have := congrArg (polygonPrevIndex P) hc
      rwa [polygonPrev_polygonNext] at this
    refine urc_lc_edge' hp e ?_ ?_
    · show p.1 ≠ (P.vertices.get e).1
      rw [hp1]; exact (hgen e vi hev).symm
    · show p.1 ≠ (P.vertices.get (polygonNextIndex P e)).1
      rw [hp1]; exact (hgen (polygonNextIndex P e) vi hepv).symm
  choose εf hεf hεfp using fun e he => hoth e he
  have hSne : (Finset.univ \ ({polygonPrevIndex P vi, vi} : Finset (Fin P.vertices.length))).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hle
    have h1 := Finset.card_le_card hle
    have h2 : ({polygonPrevIndex P vi, vi} : Finset (Fin P.vertices.length)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have h3 := (Finset.card_univ (α := Fin P.vertices.length))
    simp only [Fintype.card_fin] at h3
    omega
  set ε0 := (Finset.univ \ ({polygonPrevIndex P vi, vi} : Finset (Fin P.vertices.length))).inf' hSne
    (fun e => if h : e ∈ (Finset.univ \ ({polygonPrevIndex P vi, vi} : Finset (Fin P.vertices.length)))
      then εf e h else 1) with hε0def
  have hε0pos : 0 < ε0 := by
    rw [hε0def, Finset.lt_inf'_iff]; intro e he; rw [dif_pos he]; exact hεf e he
  refine ⟨min (min ε0 (min εa εb)) (min |u.1 - v.1| |w.1 - v.1|),
    lt_min (lt_min hε0pos (lt_min hεa hεb))
      (lt_min (by rw [abs_pos]; exact sub_ne_zero.mpr huv)
        (by rw [abs_pos]; exact sub_ne_zero.mpr hwv)),
    fun q hq hqt => ?_⟩
  have hq_e0 : dist p q < ε0 :=
    lt_of_lt_of_le hq (le_trans (min_le_left _ _) (min_le_left _ _))
  have hq_ea : dist p q < εa :=
    lt_of_lt_of_le hq (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hq_eb : dist p q < εb :=
    lt_of_lt_of_le hq (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hpq1 := (coord_dist_lt hq).1
  have hqxv : |q.1 - v.1| < min |u.1 - v.1| |w.1 - v.1| := by
    have h := lt_of_lt_of_le hpq1 (min_le_right _ _)
    rwa [hp1] at h
  have hqxu : |q.1 - v.1| < |u.1 - v.1| := lt_of_lt_of_le hqxv (min_le_left _ _)
  have hqxw : |q.1 - v.1| < |w.1 - v.1| := lt_of_lt_of_le hqxv (min_le_right _ _)
  have hcard : ∀ r : ℝ × ℝ, upwardCrossingCount P r
      = (∑ e ∈ (Finset.univ \ ({polygonPrevIndex P vi, vi} : Finset (Fin P.vertices.length))),
          (if upwardRayCrossesEdge r (polygonEdgeAt P.vertices e).1
            (polygonEdgeAt P.vertices e).2 then 1 else 0))
        + ((if upwardRayCrossesEdge r u v then 1 else 0)
           + (if upwardRayCrossesEdge r v w then 1 else 0)) := by
    intro r
    unfold upwardCrossingCount
    rw [Finset.card_filter, ← Finset.sum_sdiff (Finset.subset_univ
      ({polygonPrevIndex P vi, vi} : Finset (Fin P.vertices.length))), Finset.sum_pair hane,
      edge_prev_eq vi, edge_self_eq vi]
  have huvq : upwardRayCrossesEdge q u v ↔ (strad q u v ∧ hgt u v p < 0) := by
    rw [urc_iff]; exact and_congr_right fun _ => hsigna q hq_ea
  have hvwq : upwardRayCrossesEdge q v w ↔ (strad q v w ∧ hgt v w p < 0) := by
    rw [urc_iff]; exact and_congr_right fun _ => hsignb q hq_eb
  have huvp : upwardRayCrossesEdge p u v ↔ (strad p u v ∧ hgt u v p < 0) := urc_iff _ _ _
  have hvwp : upwardRayCrossesEdge p v w ↔ (strad p v w ∧ hgt v w p < 0) := urc_iff _ _ _
  have hpvu : |p.1 - v.1| < |u.1 - v.1| := by
    rw [hp1, sub_self, abs_zero]; exact abs_pos.mpr (sub_ne_zero.mpr huv)
  have hpvw : |p.1 - v.1| < |w.1 - v.1| := by
    rw [hp1, sub_self, abs_zero]; exact abs_pos.mpr (sub_ne_zero.mpr hwv)
  have hspuv : strad p u v ↔ v.1 < u.1 := by
    rw [strad_col_snd (a := u) (b := v) (v := v.1) rfl huv hpvu, hp1]
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact h2
      · exact absurd h1 (lt_irrefl _)
    · intro h; exact Or.inl ⟨le_refl _, h⟩
  have hspvw : strad p v w ↔ v.1 < w.1 := by
    rw [strad_col_fst (a := v) (b := w) (v := v.1) rfl hwv hpvw, hp1]
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact h2
      · exact absurd h1 (lt_irrefl _)
    · intro h; exact Or.inl ⟨le_refl _, h⟩
  have hsquv := strad_col_snd (a := u) (b := v) (v := v.1) rfl huv hqxu
  have hsqvw := strad_col_fst (a := v) (b := w) (v := v.1) rfl hwv hqxw
  rw [hcard q, hcard p]
  have hSsum : (∑ e ∈ (Finset.univ \ ({polygonPrevIndex P vi, vi} : Finset (Fin P.vertices.length))),
        (if upwardRayCrossesEdge q (polygonEdgeAt P.vertices e).1
        (polygonEdgeAt P.vertices e).2 then 1 else 0))
      = (∑ e ∈ (Finset.univ \ ({polygonPrevIndex P vi, vi} : Finset (Fin P.vertices.length))),
        (if upwardRayCrossesEdge p (polygonEdgeAt P.vertices e).1
        (polygonEdgeAt P.vertices e).2 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro e he
    have hlt : dist p q < εf e he := by
      refine lt_of_lt_of_le hq_e0 ?_
      rw [hε0def]; exact le_trans (Finset.inf'_le _ he) (by rw [dif_pos he])
    rw [hεfp e he q hlt]
  rw [hSsum]
  rcases lt_or_gt_of_ne hpv2 with hlt | hgt0
  · -- p is below the vertex: both incident edges carry hgt < 0
    have hhuv : hgt u v p < 0 := by
      unfold hgt; rw [hp1, div_self (sub_ne_zero.mpr (Ne.symm huv))]
      simp only [one_mul]; linarith
    have hhvw : hgt v w p < 0 := by
      unfold hgt; rw [hp1]; simp only [sub_self, zero_div, zero_mul, add_zero]; linarith
    have iq_uv : (if upwardRayCrossesEdge q u v then (1:ℕ) else 0) = (if strad q u v then 1 else 0) :=
      if_congr (huvq.trans (and_iff_left hhuv)) rfl rfl
    have iq_vw : (if upwardRayCrossesEdge q v w then (1:ℕ) else 0) = (if strad q v w then 1 else 0) :=
      if_congr (hvwq.trans (and_iff_left hhvw)) rfl rfl
    have ip_uv : (if upwardRayCrossesEdge p u v then (1:ℕ) else 0) = (if v.1 < u.1 then 1 else 0) :=
      if_congr (huvp.trans ((and_iff_left hhuv).trans hspuv)) rfl rfl
    have ip_vw : (if upwardRayCrossesEdge p v w then (1:ℕ) else 0) = (if v.1 < w.1 then 1 else 0) :=
      if_congr (hvwp.trans ((and_iff_left hhvw).trans hspvw)) rfl rfl
    rw [iq_uv, iq_vw, ip_uv, ip_vw]
    rcases lt_or_ge q.1 v.1 with hqv | hqv
    · have squv : (if strad q u v then (1:ℕ) else 0) = (if u.1 < v.1 then 1 else 0) := by
        apply if_congr _ rfl rfl
        rw [hsquv]
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact absurd (lt_of_le_of_lt h1 hqv) (lt_irrefl _)
          · exact h2
        · intro h; exact Or.inr ⟨hqv, h⟩
      have sqvw : (if strad q v w then (1:ℕ) else 0) = (if w.1 < v.1 then 1 else 0) := by
        apply if_congr _ rfl rfl
        rw [hsqvw]
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact absurd (lt_of_le_of_lt h1 hqv) (lt_irrefl _)
          · exact h2
        · intro h; exact Or.inr ⟨hqv, h⟩
      rw [squv, sqvw]
      rcases lt_or_gt_of_ne huv with hu | hu <;> rcases lt_or_gt_of_ne hwv with hw | hw
      · rw [if_pos hu, if_pos hw, if_neg (not_lt.mpr hu.le), if_neg (not_lt.mpr hw.le)]; omega
      · rw [if_pos hu, if_neg (not_lt.mpr hw.le), if_neg (not_lt.mpr hu.le), if_pos hw]; omega
      · rw [if_neg (not_lt.mpr hu.le), if_pos hw, if_pos hu, if_neg (not_lt.mpr hw.le)]; omega
      · rw [if_neg (not_lt.mpr hu.le), if_neg (not_lt.mpr hw.le), if_pos hu, if_pos hw]; omega
    · have squv : (if strad q u v then (1:ℕ) else 0) = (if v.1 < u.1 then 1 else 0) := by
        apply if_congr _ rfl rfl
        rw [hsquv]
        constructor
        · rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
        · intro h
          refine Or.inl ⟨hqv, ?_⟩
          have ha : |u.1 - v.1| = u.1 - v.1 := abs_of_pos (by linarith)
          have hb : |q.1 - v.1| = q.1 - v.1 := abs_of_nonneg (by linarith)
          have hh := hqxu; rw [ha, hb] at hh; linarith
      have sqvw : (if strad q v w then (1:ℕ) else 0) = (if v.1 < w.1 then 1 else 0) := by
        apply if_congr _ rfl rfl
        rw [hsqvw]
        constructor
        · rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
        · intro h
          refine Or.inl ⟨hqv, ?_⟩
          have ha : |w.1 - v.1| = w.1 - v.1 := abs_of_pos (by linarith)
          have hb : |q.1 - v.1| = q.1 - v.1 := abs_of_nonneg (by linarith)
          have hh := hqxw; rw [ha, hb] at hh; linarith
      rw [squv, sqvw]
      right; right; rfl
  · -- p is above the vertex: neither incident edge is crossed, near p or near q
    have hhuv : ¬ hgt u v p < 0 := by
      unfold hgt; rw [hp1, div_self (sub_ne_zero.mpr (Ne.symm huv))]
      simp only [one_mul, not_lt]; linarith
    have hhvw : ¬ hgt v w p < 0 := by
      unfold hgt; rw [hp1]; simp only [sub_self, zero_div, zero_mul, add_zero, not_lt]; linarith
    have e1 : (if upwardRayCrossesEdge q u v then (1:ℕ) else 0) = 0 :=
      if_neg (by rw [huvq]; rintro ⟨_, h⟩; exact hhuv h)
    have e2 : (if upwardRayCrossesEdge q v w then (1:ℕ) else 0) = 0 :=
      if_neg (by rw [hvwq]; rintro ⟨_, h⟩; exact hhvw h)
    have e3 : (if upwardRayCrossesEdge p u v then (1:ℕ) else 0) = 0 :=
      if_neg (by rw [huvp]; rintro ⟨_, h⟩; exact hhuv h)
    have e4 : (if upwardRayCrossesEdge p v w then (1:ℕ) else 0) = 0 :=
      if_neg (by rw [hvwp]; rintro ⟨_, h⟩; exact hhvw h)
    rw [e1, e2, e3, e4]; omega



theorem polygonParityLocallyConstant_holds :
    PolygonParityLocallyConstant :=
  polygonParityLocallyConstant_of_countNear countNearVertex_holds


theorem seg_y_of_x {a b p : ℝ × ℝ} (hab : a.1 ≠ b.1) {c : ℝ}
    (hp : p ∈ closedSegmentR a b) (hpx : p.1 = c) :
    p.2 = a.2 + ((c - a.1) / (b.1 - a.1)) * (b.2 - a.2) := by
  obtain ⟨t, ht, hpe⟩ := hp
  have hx : (1 - t) * a.1 + t * b.1 = c := by rw [← hpx, hpe]
  have hy : p.2 = (1 - t) * a.2 + t * b.2 := by rw [hpe]
  have hden : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have ht' : t = (c - a.1) / (b.1 - a.1) := by
    field_simp
    nlinarith [hx]
  rw [hy, ht']
  field_simp
  ring


theorem adj_iff (P : PolygonLoop) (a b : Fin P.vertices.length) :
    polygonEdgesAdjacent P a b ↔
      (a = b ∨ polygonNextIndex P a = b ∨ polygonNextIndex P b = a) := by
  unfold polygonEdgesAdjacent
  constructor <;> rintro (h | h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))
  · exact Or.inl h
  · exact Or.inr (Or.inl (congrArg Fin.val h))
  · exact Or.inr (Or.inr (congrArg Fin.val h))


theorem leftmostVertexNonflat (P : PolygonLoop)
    (hP : IsGeometricallySimplePolygonLoop P)
    (hgen : VertexXGeneric P)
    (hnd : 3 < P.vertices.length ∨ 0 < signedArea2R P.vertices)
    (i : Fin P.vertices.length) (hi : IsLeftmostLowestVertex P i) :
    orientR (P.vertices.get (polygonPrevIndex P i)) (P.vertices.get i)
      (P.vertices.get (polygonNextIndex P i)) ≠ 0 := by
  classical
  have hn3 : 3 ≤ P.vertices.length := P.atLeastThree
  have hn2 : 2 < P.vertices.length := by omega
  set w := P.vertices.get i with hw
  set u := P.vertices.get (polygonPrevIndex P i) with hu
  set z := P.vertices.get (polygonNextIndex P i) with hz
  have hprevne : polygonPrevIndex P i ≠ i := prevIdx_ne_self i hn2
  have hnextne : polygonNextIndex P i ≠ i := nextIdx_ne_self i hn2
  have hother : ∀ j : Fin P.vertices.length, j ≠ i → w.1 < (P.vertices.get j).1 := by
    intro j hj
    rcases lt_or_eq_of_le (leftmostLowest_x_le P hi j) with h | h
    · exact h
    · exact absurd h (by have hne := hgen i j (Ne.symm hj); simpa using hne)
  have hwu : w.1 < u.1 := hother _ hprevne
  have hwz : w.1 < z.1 := hother _ hnextne
  intro hflat0
  have hnext3 : polygonNextIndex P (polygonNextIndex P (polygonNextIndex P i)) = i →
      P.vertices.length ≤ 3 := by
    intro hx
    have hv := congrArg Fin.val hx
    rw [polygonNextIndex_val, polygonNextIndex_val, polygonNextIndex_val] at hv
    simp only [Nat.mod_add_mod] at hv
    have hv' : (i.val + 3) % P.vertices.length = i.val := hv
    have hmeq : (i.val + 3) % P.vertices.length = i.val % P.vertices.length := by
      rw [hv', Nat.mod_eq_of_lt i.isLt]
    have hd3 : P.vertices.length ∣ 3 := by
      have := (Nat.modEq_iff_dvd' (Nat.le_add_right i.val 3)).mp (Nat.ModEq.symm hmeq)
      simpa using this
    exact Nat.le_of_dvd (by norm_num) hd3
  by_cases hbig : 3 < P.vertices.length
  · -- ≥ 4 vertices
    have hne_pn : polygonPrevIndex P i ≠ polygonNextIndex P i := by
      intro h
      have hv := congrArg Fin.val h
      rw [polygonPrevIndex_piecewise, polygonNextIndex_piecewise] at hv
      have := i.isLt
      split_ifs at hv <;> omega
    have hne_uz : u.1 ≠ z.1 := by
      rw [hu, hz]
      have := hgen (polygonPrevIndex P i) (polygonNextIndex P i) hne_pn
      simpa using this
    have horP : (w.1 - u.1) * (z.2 - u.2) - (w.2 - u.2) * (z.1 - u.1) = 0 := by
      have h := hflat0; unfold orientR at h; linarith
    rcases lt_or_gt_of_ne hne_uz with huz | huz
    · -- u.1 < z.1 : u ∈ [w,z] = edge i
      have hdwz : (0:ℝ) < z.1 - w.1 := by linarith
      set t := (u.1 - w.1) / (z.1 - w.1) with htdef
      have ht0 : 0 ≤ t := by rw [htdef]; apply div_nonneg <;> linarith
      have ht1 : t ≤ 1 := by rw [htdef, div_le_one hdwz]; linarith
      have hx : u.1 = (1 - t) * w.1 + t * z.1 := by
        rw [htdef]; field_simp; ring
      have hy : u.2 = (1 - t) * w.2 + t * z.2 := by
        rw [htdef]; field_simp; nlinarith [horP]
      have huseg : u ∈ closedSegmentR w z := ⟨t, ⟨ht0, ht1⟩, Prod.ext hx hy⟩
      have hnonadj : ¬ polygonEdgesAdjacent P (polygonPrevIndex P (polygonPrevIndex P i)) i := by
        rw [adj_iff]; push_neg
        refine ⟨?_, ?_, ?_⟩
        · intro h
          exact hne_pn (by
            rw [← polygonNext_polygonPrev P (polygonPrevIndex P i), h])
        · intro h
          exact hprevne (by
            rw [← polygonNext_polygonPrev P (polygonPrevIndex P i)]
            exact h)
        · intro h
          have h3i : polygonNextIndex P (polygonNextIndex P (polygonNextIndex P i)) = i := by
            rw [h, polygonNext_polygonPrev,
              polygonNext_polygonPrev]
          have hle := hnext3 h3i; omega
      have hdisj := isGeometricallySimplePolygonLoop_nonadjacent hP hnonadj
      have hue1 : u ∈ closedSegmentR
          (polygonEdgeAt P.vertices (polygonPrevIndex P (polygonPrevIndex P i))).1
          (polygonEdgeAt P.vertices (polygonPrevIndex P (polygonPrevIndex P i))).2 := by
        rw [edge_prev_eq (polygonPrevIndex P i), ← hu]
        exact right_mem_closedSegmentR _ _
      have hue2 : u ∈ closedSegmentR (polygonEdgeAt P.vertices i).1
          (polygonEdgeAt P.vertices i).2 := by
        rw [edge_self_eq i, ← hw, ← hz]; exact huseg
      exact Set.disjoint_left.mp hdisj hue1 hue2
    · -- z.1 < u.1 : z ∈ [u,w] = edge (prev i)
      have hdun : w.1 - u.1 < 0 := by linarith
      have hdun0 : w.1 - u.1 ≠ 0 := ne_of_lt hdun
      set t := (z.1 - u.1) / (w.1 - u.1) with htdef
      have ht0 : 0 ≤ t := by
        rw [htdef, div_nonneg_iff]; right; exact ⟨by linarith, by linarith⟩
      have ht1 : t ≤ 1 := by
        rw [htdef, div_le_iff_of_neg hdun]; nlinarith
      have hx : z.1 = (1 - t) * u.1 + t * w.1 := by
        rw [htdef]; field_simp; ring
      have hy : z.2 = (1 - t) * u.2 + t * w.2 := by
        rw [htdef]; field_simp; nlinarith [horP]
      have hzseg : z ∈ closedSegmentR u w := ⟨t, ⟨ht0, ht1⟩, Prod.ext hx hy⟩
      have hnonadj : ¬ polygonEdgesAdjacent P (polygonNextIndex P i) (polygonPrevIndex P i) := by
        rw [adj_iff]; push_neg
        refine ⟨?_, ?_, ?_⟩
        · intro h; exact hne_pn h.symm
        · intro h
          have h3i : polygonNextIndex P (polygonNextIndex P (polygonNextIndex P i)) = i := by
            rw [h, polygonNext_polygonPrev]
          have hle := hnext3 h3i; omega
        · intro h
          exact hnextne
            (((polygonNext_polygonPrev P i).symm.trans h).symm)
      have hdisj := isGeometricallySimplePolygonLoop_nonadjacent hP hnonadj
      have hze1 : z ∈ closedSegmentR (polygonEdgeAt P.vertices (polygonNextIndex P i)).1
          (polygonEdgeAt P.vertices (polygonNextIndex P i)).2 := by
        rw [edge_self_eq (polygonNextIndex P i), ← hz]
        exact left_mem_closedSegmentR _ _
      have hze2 : z ∈ closedSegmentR (polygonEdgeAt P.vertices (polygonPrevIndex P i)).1
          (polygonEdgeAt P.vertices (polygonPrevIndex P i)).2 := by
        rw [edge_prev_eq i, ← hu, ← hw]; exact hzseg
      exact Set.disjoint_left.mp hdisj hze1 hze2
  · -- triangle
    have h3 : P.vertices.length = 3 := by omega
    have harea : 0 < signedArea2R P.vertices := hnd.resolve_left hbig
    obtain ⟨a, b, c, habc⟩ := List.length_eq_three.mp h3
    have harea' : 0 < orientR a b c := by
      rw [habc, signedArea2R_triangle] at harea; exact harea
    have hpv := polygonPrevIndex_piecewise P i
    have hnv := polygonNextIndex_piecewise P i
    have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    have hkey : orientR u w z = orientR a b c := by
      rw [hu, hw, hz]
      rcases hcases with h0 | h0 | h0
      · have ep : polygonPrevIndex P i = ⟨2, by omega⟩ := by
          apply Fin.ext; show (polygonPrevIndex P i).val = 2
          rw [hpv, if_pos h0]; omega
        have en : polygonNextIndex P i = ⟨1, by omega⟩ := by
          apply Fin.ext; show (polygonNextIndex P i).val = 1
          rw [hnv, if_neg (show i.val + 1 ≠ P.vertices.length by omega)]; omega
        have e0 : i = ⟨0, by omega⟩ := by apply Fin.ext; exact h0
        have gu : P.vertices.get (polygonPrevIndex P i) = c := by rw [ep]; simp [habc]
        have gw : P.vertices.get i = a := by rw [e0]; simp [habc]
        have gz : P.vertices.get (polygonNextIndex P i) = b := by rw [en]; simp [habc]
        rw [gu, gw, gz]
        exact (orientR_cyclic c a b).symm
      · have ep : polygonPrevIndex P i = ⟨0, by omega⟩ := by
          apply Fin.ext; show (polygonPrevIndex P i).val = 0
          rw [hpv, if_neg (show i.val ≠ 0 by omega)]; omega
        have en : polygonNextIndex P i = ⟨2, by omega⟩ := by
          apply Fin.ext; show (polygonNextIndex P i).val = 2
          rw [hnv, if_neg (show i.val + 1 ≠ P.vertices.length by omega)]; omega
        have e0 : i = ⟨1, by omega⟩ := by apply Fin.ext; exact h0
        have gu : P.vertices.get (polygonPrevIndex P i) = a := by rw [ep]; simp [habc]
        have gw : P.vertices.get i = b := by rw [e0]; simp [habc]
        have gz : P.vertices.get (polygonNextIndex P i) = c := by rw [en]; simp [habc]
        rw [gu, gw, gz]
      · have ep : polygonPrevIndex P i = ⟨1, by omega⟩ := by
          apply Fin.ext; show (polygonPrevIndex P i).val = 1
          rw [hpv, if_neg (show i.val ≠ 0 by omega)]; omega
        have en : polygonNextIndex P i = ⟨0, by omega⟩ := by
          apply Fin.ext; show (polygonNextIndex P i).val = 0
          rw [hnv, if_pos (show i.val + 1 = P.vertices.length by omega)]
        have e0 : i = ⟨2, by omega⟩ := by apply Fin.ext; exact h0
        have gu : P.vertices.get (polygonPrevIndex P i) = b := by rw [ep]; simp [habc]
        have gw : P.vertices.get i = c := by rw [e0]; simp [habc]
        have gz : P.vertices.get (polygonNextIndex P i) = a := by rw [en]; simp [habc]
        rw [gu, gw, gz]
        exact orientR_cyclic a b c
    rw [hkey] at hflat0
    linarith



theorem oppositeParityCore (P : PolygonLoop)
    (hP : IsGeometricallySimplePolygonLoop P)
    (hgen : VertexXGeneric P)
    (i : Fin P.vertices.length) (hi : IsLeftmostLowestVertex P i)
    (horient : orientR (P.vertices.get (polygonPrevIndex P i)) (P.vertices.get i)
      (P.vertices.get (polygonNextIndex P i)) ≠ 0) :
    ∃ p q, p ∉ polygonTrace P ∧ q ∉ polygonTrace P ∧
      upwardParity P p ≠ upwardParity P q := by
  classical
  have hn3 : 3 ≤ P.vertices.length := P.atLeastThree
  have hn2 : 2 < P.vertices.length := by omega
  set w := P.vertices.get i with hw
  set u := P.vertices.get (polygonPrevIndex P i) with hu
  set z := P.vertices.get (polygonNextIndex P i) with hz
  have hprevne : polygonPrevIndex P i ≠ i := prevIdx_ne_self i hn2
  have hnextne : polygonNextIndex P i ≠ i := nextIdx_ne_self i hn2
  -- every other vertex is strictly to the right of w
  have hother : ∀ j : Fin P.vertices.length, j ≠ i → w.1 < (P.vertices.get j).1 := by
    intro j hj
    rcases lt_or_eq_of_le (leftmostLowest_x_le P hi j) with h | h
    · exact h
    · exact absurd h (by have hne := hgen i j (Ne.symm hj); simpa using hne)
  have hcu0 : w.1 < u.1 := hother _ hprevne
  have hcz0 : w.1 < z.1 := hother _ hnextne
  -- pick a column c strictly between w.1 and every other vertex x
  set S := (Finset.univ.erase i : Finset (Fin P.vertices.length)) with hSdef
  have hSne : S.Nonempty :=
    ⟨polygonNextIndex P i, Finset.mem_erase.mpr ⟨hnextne, Finset.mem_univ _⟩⟩
  set m := S.inf' hSne (fun j => (P.vertices.get j).1) with hmdef
  have hmw : w.1 < m := by
    rw [hmdef, Finset.lt_inf'_iff]
    intro j hj
    exact hother j (Finset.mem_erase.mp hj).1
  set c := (w.1 + m) / 2 with hcdef
  have hc1 : w.1 < c := by rw [hcdef]; linarith
  have hcm : c < m := by rw [hcdef]; linarith
  have hcj : ∀ j : Fin P.vertices.length, j ≠ i → c < (P.vertices.get j).1 := by
    intro j hj
    exact lt_of_lt_of_le hcm
      (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩))
  have hcu : c < u.1 := hcj _ hprevne
  have hcz : c < z.1 := hcj _ hnextne
  have hcnv : ∀ k : Fin P.vertices.length, (P.vertices.get k).1 ≠ c := by
    intro k
    by_cases hk : k = i
    · rw [hk, ← hw]; exact ne_of_lt hc1
    · exact ne_of_gt (hcj k hk)
  -- straddle only at edges prev i and i
  have hstrad : ∀ e : Fin P.vertices.length, ∀ y : ℝ,
      (((polygonEdgeAt P.vertices e).1.1 ≤ c ∧ c < (polygonEdgeAt P.vertices e).2.1) ∨
       ((polygonEdgeAt P.vertices e).2.1 ≤ c ∧ c < (polygonEdgeAt P.vertices e).1.1))
      → (e = polygonPrevIndex P i ∨ e = i) := by
    intro e y hs
    by_contra hcon
    push_neg at hcon
    have hei : e ≠ i := hcon.2
    have hnei : polygonNextIndex P e ≠ i := by
      intro hh
      exact hcon.1 (by
        have := congrArg (polygonPrevIndex P) hh
        rwa [polygonPrev_polygonNext] at this)
    have h1 : c < (polygonEdgeAt P.vertices e).1.1 := by
      show c < (P.vertices.get e).1
      exact hcj e hei
    have h2 : c < (polygonEdgeAt P.vertices e).2.1 := by
      show c < (P.vertices.get (polygonNextIndex P e)).1
      exact hcj _ hnei
    rcases hs with ⟨ha, _⟩ | ⟨hb, _⟩
    · exact absurd (lt_of_lt_of_le h1 ha) (lt_irrefl _)
    · exact absurd (lt_of_lt_of_le h2 hb) (lt_irrefl _)
  -- crossing-count near column c
  have hcount : ∀ y : ℝ, upwardCrossingCount P (c, y) =
      (if upwardRayCrossesEdge (c, y) u w then 1 else 0) +
      (if upwardRayCrossesEdge (c, y) w z then 1 else 0) := by
    intro y
    unfold upwardCrossingCount
    rw [Finset.card_filter, ← Finset.sum_sdiff
      (Finset.subset_univ ({polygonPrevIndex P i, i} : Finset (Fin P.vertices.length))),
      Finset.sum_pair hprevne, edge_prev_eq i, edge_self_eq i]
    have hzero : (∑ e ∈ (Finset.univ \ ({polygonPrevIndex P i, i} : Finset (Fin P.vertices.length))),
        (if upwardRayCrossesEdge (c, y) (polygonEdgeAt P.vertices e).1
          (polygonEdgeAt P.vertices e).2 then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      rw [if_neg]
      intro hcr
      rcases Finset.mem_sdiff.mp he with ⟨_, hne⟩
      rcases hstrad e y hcr.1 with h | h
      · exact hne (by rw [h]; exact Finset.mem_insert_self _ _)
      · exact hne (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [hzero, zero_add]
  -- the two crossing heights differ (no flat vertex)
  set Huw := u.2 + ((c - u.1) / (w.1 - u.1)) * (w.2 - u.2) with hHuw
  set Hwz := w.2 + ((c - w.1) / (z.1 - w.1)) * (z.2 - w.2) with hHwz
  have hduw : w.1 - u.1 ≠ 0 := sub_ne_zero.mpr (by linarith : w.1 ≠ u.1)
  have hdwz : z.1 - w.1 ≠ 0 := sub_ne_zero.mpr (by linarith : z.1 ≠ w.1)
  have hHne : Huw ≠ Hwz := by
    intro heq
    have hid : (Huw - Hwz) * ((w.1 - u.1) * (z.1 - w.1))
        = -((c - w.1) * orientR u w z) := by
      rw [hHuw, hHwz]
      dsimp [orientR]
      field_simp
      ring
    rw [heq, sub_self, zero_mul] at hid
    have : (c - w.1) * orientR u w z = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by linarith : c - w.1 = 0) (sub_ne_zero.mpr (by linarith : c ≠ w.1))
    · exact horient h
  -- straddle facts for the two incident edges
  have hsuw : ((u.1 ≤ c ∧ c < w.1) ∨ (w.1 ≤ c ∧ c < u.1)) := Or.inr ⟨le_of_lt hc1, hcu⟩
  have hswz : ((w.1 ≤ c ∧ c < z.1) ∨ (z.1 ≤ c ∧ c < w.1)) := Or.inl ⟨le_of_lt hc1, hcz⟩
  -- pick the odd point strictly between the two heights
  set ystar := (Huw + Hwz) / 2 with hystar
  have hcrossuw : upwardRayCrossesEdge (c, ystar) u w ↔ ystar < Huw := by
    unfold upwardRayCrossesEdge
    simp only []
    constructor
    · rintro ⟨_, hlt⟩; rw [hHuw]; exact hlt
    · intro hlt; exact ⟨hsuw, by rw [← hHuw]; exact hlt⟩
  have hcrosswz : upwardRayCrossesEdge (c, ystar) w z ↔ ystar < Hwz := by
    unfold upwardRayCrossesEdge
    simp only []
    constructor
    · rintro ⟨_, hlt⟩; rw [hHwz]; exact hlt
    · intro hlt; exact ⟨hswz, by rw [← hHwz]; exact hlt⟩
  have hpar1 : upwardParity P (c, ystar) = 1 := by
    unfold upwardParity
    rw [hcount ystar]
    rcases lt_or_gt_of_ne hHne with hlt | hgt
    · -- Huw < Hwz ; Huw < ystar < Hwz
      have h1 : ¬ ystar < Huw := by rw [hystar]; linarith
      have h2 : ystar < Hwz := by rw [hystar]; linarith
      rw [if_neg (by rw [hcrossuw]; exact h1), if_pos (by rw [hcrosswz]; exact h2)]
    · -- Hwz < Huw ; Hwz < ystar < Huw
      have h1 : ystar < Huw := by rw [hystar]; linarith
      have h2 : ¬ ystar < Hwz := by rw [hystar]; linarith
      rw [if_pos (by rw [hcrossuw]; exact h1), if_neg (by rw [hcrosswz]; exact h2)]
  -- the odd point is off the trace
  have hnotr : (c, ystar) ∉ polygonTrace P := by
    rintro ⟨e, hmem⟩
    have hne_ne : e ≠ polygonNextIndex P e := by
      intro h; have hv := congrArg Fin.val h
      rw [polygonNextIndex_piecewise] at hv; split_ifs at hv <;> omega
    have he12 : (polygonEdgeAt P.vertices e).1.1 ≠ (polygonEdgeAt P.vertices e).2.1 := by
      rw [edge_self_eq e]
      have := hgen e (polygonNextIndex P e) hne_ne
      simpa [List.get_eq_getElem] using this
    have hex : ((polygonEdgeAt P.vertices e).1.1 ≤ c ∧ c < (polygonEdgeAt P.vertices e).2.1) ∨
        ((polygonEdgeAt P.vertices e).2.1 ≤ c ∧ c < (polygonEdgeAt P.vertices e).1.1) := by
      obtain ⟨t, ht, hpe⟩ := hmem
      have hxc : (1 - t) * (polygonEdgeAt P.vertices e).1.1
          + t * (polygonEdgeAt P.vertices e).2.1 = c := (congrArg Prod.fst hpe).symm
      have ht0 : t ≠ 0 := by
        rintro rfl
        refine hcnv e ?_
        have : (polygonEdgeAt P.vertices e).1.1 = c := by nlinarith [hxc]
        exact this
      have ht1 : t ≠ 1 := by
        rintro rfl
        refine hcnv (polygonNextIndex P e) ?_
        have : (polygonEdgeAt P.vertices e).2.1 = c := by nlinarith [hxc]
        exact this
      have ht0' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have ht1' : t < 1 := lt_of_le_of_ne ht.2 ht1
      rcases lt_or_gt_of_ne he12 with hlt | hlt
      · exact Or.inl ⟨by nlinarith [hxc, hlt, ht0', ht1'], by nlinarith [hxc, hlt, ht0', ht1']⟩
      · exact Or.inr ⟨by nlinarith [hxc, hlt, ht0', ht1'], by nlinarith [hxc, hlt, ht0', ht1']⟩
    rcases hstrad e ystar hex with he | he
    · have hab : u.1 ≠ w.1 := by linarith
      have hval : ystar = Huw := by
        have hmem' := hmem
        rw [he, edge_prev_eq i] at hmem'
        have hy := seg_y_of_x hab hmem' rfl
        simpa [← hHuw] using hy
      have hcontra : ystar ≠ Huw := by
        rw [hystar]; rcases lt_or_gt_of_ne hHne with h | h <;> intro hh <;> linarith
      exact hcontra hval
    · have hab : w.1 ≠ z.1 := by linarith
      have hval : ystar = Hwz := by
        have hmem' := hmem
        rw [he, edge_self_eq i] at hmem'
        have hy := seg_y_of_x hab hmem' rfl
        simpa [← hHwz] using hy
      have hcontra : ystar ≠ Hwz := by
        rw [hystar]; rcases lt_or_gt_of_ne hHne with h | h <;> intro hh <;> linarith
      exact hcontra hval
  -- assemble with an even exterior point
  obtain ⟨pe, hpe1, hpe2⟩ := evenExteriorPoint P
  refine ⟨(c, ystar), pe, hnotr, hpe1, ?_⟩
  rw [hpar1, hpe2]
  decide



theorem oppositeParityExists (P : PolygonLoop)
    (hP : IsNormalizedCCWSimplePolygon P) (hgen : VertexXGeneric P) :
    ∃ p q, p ∉ polygonTrace P ∧ q ∉ polygonTrace P ∧
      upwardParity P p ≠ upwardParity P q := by
  obtain ⟨i, hi⟩ := polygon_exists_leftmostLowestVertex P
  exact oppositeParityCore P hP.1 hgen i hi
    (leftmostVertexNonflat P hP.1 hgen (Or.inr hP.2) i hi)


theorem complementAtLeastTwo (P : PolygonLoop)
    (hP : IsNormalizedCCWSimplePolygon P) (hgen : VertexXGeneric P) :
    ComplementAtLeastTwo (polygonTrace P) :=
  polygonComplementAtLeastTwo
    polygonParityLocallyConstant_holds
    P hP.1 hgen (oppositeParityExists P hP hgen)


end Sources.TverbergSeparation
