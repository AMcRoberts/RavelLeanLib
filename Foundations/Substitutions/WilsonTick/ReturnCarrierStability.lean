import Foundations.Substitutions.WilsonTick.ReturnCarrierRigidity
import Mathlib.Topology.Order.Compact
import YM.Slice.Mirror

/-! Uniform stability of Wilson return coordinates, independent of the
number of holonomies in the family. -/

namespace Foundations.Substitutions.WilsonTick.SU2

open Quaternion Topology
open Bridge
open scoped Quaternion

noncomputable section

private abbrev MomentIndex (I : Type*) := I ⊕ (I × I) ⊕ (I × I × I)

private def momentDefect {I : Type*} {S : Set ℍ[ℝ]} (A B : I → S) : MomentIndex I → ℝ
  | .inl i => (A i : ℍ[ℝ]).re - (B i : ℍ[ℝ]).re
  | .inr (.inl (i,j)) => ((A i : ℍ[ℝ])*(A j : ℍ[ℝ])).re - ((B i : ℍ[ℝ])*(B j : ℍ[ℝ])).re
  | .inr (.inr (i,j,k)) =>
      ((A i : ℍ[ℝ])*(A j : ℍ[ℝ])*(A k : ℍ[ℝ])).re -
        ((B i : ℍ[ℝ])*(B j : ℍ[ℝ])*(B k : ℍ[ℝ])).re

private theorem finite_return_trace_stability (I : Type*) [Fintype I]
    {S : Set ℍ[ℝ]} [CompactSpace S]
    {ε : ℝ} (e0 : 0 < ε) :
    ∃ δ > 0, ∀ (A B : I → S), (∀ j, |momentDefect A B j| ≤ δ) →
      ∃ q : S3, ∀ i, ‖transport q (A i) - (B i : ℍ[ℝ])‖ < ε := by
  let X := (I → S) × (I → S)
  let M := fun z : X => momentDefect z.1 z.2
  let D := fun z : X => ‖M z‖
  have first (i : I) : Continuous (fun z : X => (z.1 i : ℍ[ℝ])) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
  have second (i : I) : Continuous (fun z : X => (z.2 i : ℍ[ℝ])) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  have Dc : Continuous D := by
    apply Continuous.norm
    apply continuous_pi
    intro j
    rcases j with i | ⟨i,j⟩ | ⟨i,j,k⟩
    · exact (Quaternion.continuous_re.comp (first i)).sub (Quaternion.continuous_re.comp (second i))
    · exact (Quaternion.continuous_re.comp ((first i).mul (first j))).sub
        (Quaternion.continuous_re.comp ((second i).mul (second j)))
    · exact (Quaternion.continuous_re.comp (((first i).mul (first j)).mul (first k))).sub
        (Quaternion.continuous_re.comp (((second i).mul (second j)).mul (second k)))
  let Good := {z : X | ∃ q : S3, ∀ i, ‖transport q (z.1 i) - (z.2 i : ℍ[ℝ])‖ < ε}
  have Go : IsOpen Good := by
    have e : Good = ⋃ q : S3, ⋂ i : I, {z : X | ‖transport q (z.1 i) - (z.2 i : ℍ[ℝ])‖ < ε} := by
      ext z
      simp [Good]
    rw [e]
    exact isOpen_iUnion fun q => isOpen_iInter_of_finite fun i =>
      isOpen_lt (((((first i).const_mul (q : ℍ[ℝ])).mul_const (star (q : ℍ[ℝ]))).sub (second i)).norm)
        continuous_const
  have zero (z : X) (hz : D z = 0) : z ∈ Good := by
    have e : M z = 0 := norm_eq_zero.mp hz
    have eh (j : MomentIndex I) : momentDefect z.1 z.2 j = 0 := congrFun e j
    obtain ⟨q,hq,align⟩ := return_family_align (fun i => (z.1 i : ℍ[ℝ]))
      (fun i => (z.2 i : ℍ[ℝ]))
      (fun i => sub_eq_zero.mp (eh (.inl i)))
      (fun i j => sub_eq_zero.mp (eh (.inr (.inl (i,j)))))
      (fun i j k => sub_eq_zero.mp (eh (.inr (.inr (i,j,k)))))
    refine ⟨⟨q,by rw [S3,Metric.mem_sphere,dist_zero_right,hq]⟩,fun i => ?_⟩
    change ‖transport q (z.1 i) - (z.2 i : ℍ[ℝ])‖ < ε
    rwa [align i,sub_self,norm_zero]
  by_cases bad : Goodᶜ.Nonempty
  · obtain ⟨z,hz,minimum⟩ := Go.isClosed_compl.isCompact.exists_isMinOn bad Dc.continuousOn
    have pos : 0 < D z := (norm_nonneg _).lt_of_ne' (fun h => hz (zero z h))
    refine ⟨D z/2,by positivity,?_⟩
    intro A B close
    apply Classical.byContradiction
    intro contra
    have hb : (A,B) ∈ Goodᶜ := contra
    have hh : D z ≤ D (A,B) := minimum hb
    have le : D (A,B) ≤ D z/2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      (fun j => by simpa only [Real.norm_eq_abs] using close j)
    linarith only [pos,hh,le]
  · refine ⟨1,zero_lt_one,?_⟩
    intro A B _
    exact not_not.mp (fun h => bad ⟨(A,B),h⟩)

/-- Uniform stability for arbitrary families in a common compact set
of quaternions. One frame works for the entire family without a
lower bound on any commutator. -/
theorem return_trace_stability_on_compact {S : Set ℍ[ℝ]} (compact : IsCompact S)
    {ε : ℝ} (e0 : 0 < ε) :
    ∃ δ > 0, ∀ {I : Type} (A B : I → S),
      (∀ i, |(A i : ℍ[ℝ]).re - (B i : ℍ[ℝ]).re| ≤ δ) →
      (∀ i j, |((A i : ℍ[ℝ])*(A j : ℍ[ℝ])).re - ((B i : ℍ[ℝ])*(B j : ℍ[ℝ])).re| ≤ δ) →
      (∀ i j k, |((A i : ℍ[ℝ])*(A j : ℍ[ℝ])*(A k : ℍ[ℝ])).re -
        ((B i : ℍ[ℝ])*(B j : ℍ[ℝ])*(B k : ℍ[ℝ])).re| ≤ δ) →
      ∃ q : S3, ∀ i, ‖transport q (A i) - (B i : ℍ[ℝ])‖ < ε := by
  classical
  let : CompactSpace S := isCompact_iff_compactSpace.mp compact
  let r := ε/8
  have r0 : 0 < r := by unfold r; positivity
  obtain ⟨T,_,hT,net⟩ := (isCompact_univ : IsCompact (Set.univ : Set (S × S))).finite_cover_balls r0
  let K := {z : S × S // z ∈ T}
  let : Fintype K := hT.fintype
  obtain ⟨δ,δ0,stable⟩ := finite_return_trace_stability K (S := S) (ε := ε/2) (by positivity)
  refine ⟨δ,δ0,?_⟩
  intro I A B hs hp ht
  by_cases one : Nonempty I
  · let i0 := Classical.choice one
    let good := fun (z : K) i => dist (A i,B i) z.val < r
    let rep := fun z : K => if h : ∃ i, good z i then Classical.choose h else i0
    have near (i : I) : ∃ z : K, good z i ∧ good z (rep z) := by
      have h := net (Set.mem_univ (A i,B i))
      obtain ⟨z,hz,hball⟩ := Set.mem_iUnion₂.mp h
      let k : K := ⟨z,hz⟩
      have hit : ∃ j, good k j := ⟨i,hball⟩
      exact ⟨k,hball,by simp only [rep,dif_pos hit]; exact Classical.choose_spec hit⟩
    have h : ∀ j, |momentDefect (A ∘ rep) (B ∘ rep) j| ≤ δ := by
      rintro (i | ⟨i,j⟩ | ⟨i,j,k⟩)
      · exact hs (rep i)
      · exact hp (rep i) (rep j)
      · exact ht (rep i) (rep j) (rep k)
    obtain ⟨q,hq⟩ := stable _ _ h
    refine ⟨q,fun i => ?_⟩
    obtain ⟨z,hi,hrep⟩ := near i
    have distPairs : dist (A i,B i) (A (rep z),B (rep z)) < 2*r := by
      have H := dist_triangle (A i,B i) z.val (A (rep z),B (rep z))
      rw [dist_comm z.val] at H
      exact H.trans_lt (by linarith only [hi,hrep])
    have da : ‖(A i : ℍ[ℝ]) - (A (rep z) : ℍ[ℝ])‖ < 2*r := by
      have h : dist (A i) (A (rep z)) < 2*r :=
        (le_max_left _ _).trans_lt distPairs
      exact (by simpa only [Subtype.dist_eq,dist_eq_norm] using h)
    have db : ‖(B (rep z) : ℍ[ℝ]) - (B i : ℍ[ℝ])‖ < 2*r := by
      rw [norm_sub_rev]
      have h : dist (B i) (B (rep z)) < 2*r :=
        (le_max_right _ _).trans_lt distPairs
      exact (by simpa only [Subtype.dist_eq,dist_eq_norm] using h)
    have step : ‖transport q (A i) - transport q (A (rep z))‖ < 2*r := by
      rw [transport_dist _ _ _ (show ‖(q : ℍ[ℝ])‖ = 1 by simp)]
      exact da
    have core := hq z
    calc
      _ ≤ ‖transport q (A i) - transport q (A (rep z))‖ +
          (‖transport q (A (rep z)) - (B (rep z) : ℍ[ℝ])‖ +
            ‖(B (rep z) : ℍ[ℝ]) - (B i : ℍ[ℝ])‖) := by
        simp only [← dist_eq_norm]
        exact (dist_triangle _ (transport q (A (rep z))) _).trans
          (add_le_add_right (dist_triangle _ (B (rep z) : ℍ[ℝ]) _) _)
      _ < _ := by
        change ‖transport q (A (rep z)) - (B (rep z) : ℍ[ℝ])‖ < ε/2 at core
        unfold r at step db
        linarith only [step,core,db]
  · exact ⟨⟨1,by simp [S3]⟩,fun i => (one ⟨i⟩).elim⟩


/-- Uniform stability of the unit return coordinates. -/
theorem return_trace_stability {ε : ℝ} (e0 : 0 < ε) :
    ∃ δ > 0, ∀ {I : Type} (A B : I → S3),
      (∀ i, |(A i : ℍ[ℝ]).re - (B i : ℍ[ℝ]).re| ≤ δ) →
      (∀ i j, |((A i : ℍ[ℝ])*(A j : ℍ[ℝ])).re - ((B i : ℍ[ℝ])*(B j : ℍ[ℝ])).re| ≤ δ) →
      (∀ i j k, |((A i : ℍ[ℝ])*(A j : ℍ[ℝ])*(A k : ℍ[ℝ])).re -
        ((B i : ℍ[ℝ])*(B j : ℍ[ℝ])*(B k : ℍ[ℝ])).re| ≤ δ) →
      ∃ q : S3, ∀ i, ‖transport q (A i) - (B i : ℍ[ℝ])‖ < ε := by
  exact return_trace_stability_on_compact (S := S3) (isCompact_iff_compactSpace.mpr inferInstance) e0

private theorem unit_return_distance_sq (x y : S3) :
    ‖(x : ℍ[ℝ]) - (y : ℍ[ℝ])‖^2 =
      2 - 4*(x : ℍ[ℝ]).re*(y : ℍ[ℝ]).re + 2*((x : ℍ[ℝ])*(y : ℍ[ℝ])).re := by
  have xu : ‖(x : ℍ[ℝ])‖ = 1 := by simp
  have yu : ‖(y : ℍ[ℝ])‖ = 1 := by simp
  have a := norm_sq_eq (x : ℍ[ℝ])
  have b := norm_sq_eq (y : ℍ[ℝ])
  rw [xu] at a
  rw [yu] at b
  rw [norm_sq_eq]
  simp only [Quaternion.re_mul,Quaternion.re_sub,Quaternion.imI_sub,
    Quaternion.imJ_sub,Quaternion.imK_sub]
  nlinarith only [a,b]

private theorem unit_return_real_bound (x : S3) : |(x : ℍ[ℝ]).re| ≤ 1 := by
  have xu : ‖(x : ℍ[ℝ])‖ = 1 := by simp
  have e := norm_sq_eq (x : ℍ[ℝ])
  rw [xu] at e
  have square : |(x : ℍ[ℝ]).re|^2 ≤ (1 : ℝ)^2 := by
    rw [sq_abs]
    linarith only [e, sq_nonneg (x : ℍ[ℝ]).imI, sq_nonneg (x : ℍ[ℝ]).imJ,
      sq_nonneg (x : ℍ[ℝ]).imK]
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp square

private theorem unit_return_distance_bound {δ : ℝ} (A A' B B' : S3)
    (h : |(A : ℍ[ℝ]).re - (B : ℍ[ℝ]).re| ≤ δ)
    (h' : |(A' : ℍ[ℝ]).re - (B' : ℍ[ℝ]).re| ≤ δ)
    (hp : |((A : ℍ[ℝ])*(A' : ℍ[ℝ])).re - ((B : ℍ[ℝ])*(B' : ℍ[ℝ])).re| ≤ δ) :
    ‖(B : ℍ[ℝ]) - (B' : ℍ[ℝ])‖^2 ≤ ‖(A : ℍ[ℝ]) - (A' : ℍ[ℝ])‖^2 + 10*δ := by
  have d :
      |(A : ℍ[ℝ]).re*(A' : ℍ[ℝ]).re - (B : ℍ[ℝ]).re*(B' : ℍ[ℝ]).re| ≤ 2*δ := by
    rw [show (A : ℍ[ℝ]).re*(A' : ℍ[ℝ]).re - (B : ℍ[ℝ]).re*(B' : ℍ[ℝ]).re =
      ((A : ℍ[ℝ]).re - (B : ℍ[ℝ]).re)*(A' : ℍ[ℝ]).re +
        (B : ℍ[ℝ]).re*((A' : ℍ[ℝ]).re - (B' : ℍ[ℝ]).re) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have u := mul_le_mul h (unit_return_real_bound A') (abs_nonneg _) ((abs_nonneg _).trans h)
    have v := mul_le_mul (unit_return_real_bound B) h' (abs_nonneg _) zero_le_one
    linarith only [u,v]
  rw [unit_return_distance_sq,unit_return_distance_sq]
  nlinarith only [(abs_le.mp hp).1, (abs_le.mp d).2]

/-- Select a bounded number of reference returns from the first
family alone. Comparisons against those references control every
extension, uniformly in the size of the family and through
degenerations of the reference frame. -/
theorem anchored_return_trace_stability {ε : ℝ} (e0 : 0 < ε) :
    ∃ N : ℕ, ∃ δ > 0, ∀ {I : Type} (A : I → S3),
      ∃ J : Finset I, J.card ≤ N ∧ ∀ B : I → S3,
        (∀ i, |(A i : ℍ[ℝ]).re - (B i : ℍ[ℝ]).re| ≤ δ) →
        (∀ i ∈ J, ∀ j, |((A i : ℍ[ℝ])*(A j : ℍ[ℝ])).re -
          ((B i : ℍ[ℝ])*(B j : ℍ[ℝ])).re| ≤ δ) →
        (∀ i ∈ J, ∀ j ∈ J, ∀ k, |((A i : ℍ[ℝ])*(A j : ℍ[ℝ])*(A k : ℍ[ℝ])).re -
          ((B i : ℍ[ℝ])*(B j : ℍ[ℝ])*(B k : ℍ[ℝ])).re| ≤ δ) →
        ∃ q : S3, ∀ i, ‖transport q (A i) - (B i : ℍ[ℝ])‖ < ε := by
  classical
  let r := ε/16
  have r0 : 0 < r := by unfold r; positivity
  obtain ⟨T,_,hT,net⟩ := (isCompact_univ : IsCompact (Set.univ : Set S3)).finite_cover_balls r0
  let K := {z : S3 // z ∈ T}
  let : Fintype K := hT.fintype
  obtain ⟨d,d0,stable⟩ := finite_return_trace_stability K (S := S3) (ε := ε/2) (by positivity)
  let δ := min d (ε^2/640)
  have d1 : δ ≤ d := min_le_left _ _
  have d2 : δ ≤ ε^2/640 := min_le_right _ _
  refine ⟨Fintype.card K,δ,lt_min d0 (by positivity),?_⟩
  intro I A
  by_cases one : Nonempty I
  · let good (z : K) (i : I) := dist (A i) z.val < r
    let rep (z : K) : I := if h : ∃ i, good z i then Classical.choose h else Classical.choice one
    let J : Finset I := Finset.univ.image rep
    have rm (z : K) : rep z ∈ J := Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
    refine ⟨J,by simpa only [J,Finset.card_univ] using
      (Finset.card_image_le (s := (Finset.univ : Finset K)) (f := rep)),?_⟩
    intro B hs hp ht
    have h : ∀ j, |momentDefect (A ∘ rep) (B ∘ rep) j| ≤ d := by
      rintro (i | ⟨i,j⟩ | ⟨i,j,k⟩)
      · exact (hs (rep i)).trans d1
      · exact (hp (rep i) (rm i) (rep j)).trans d1
      · exact (ht (rep i) (rm i) (rep j) (rm j) (rep k)).trans d1
    obtain ⟨q,hq⟩ := stable _ _ h
    refine ⟨q,fun i => ?_⟩
    obtain ⟨z,hz,hball⟩ := Set.mem_iUnion₂.mp (net (Set.mem_univ (A i)))
    let k : K := ⟨z,hz⟩
    have hit : ∃ j, good k j := ⟨i,hball⟩
    have hrp : good k (rep k) := by
      simp only [rep,dif_pos hit]
      exact Classical.choose_spec hit
    have da : ‖(A i : ℍ[ℝ]) - (A (rep k) : ℍ[ℝ])‖ < ε/8 := by
      have e := dist_triangle (A i) z (A (rep k))
      rw [dist_comm z] at e
      have hball' : dist (A i) z < r := hball
      have hrep' : dist (A (rep k)) z < r := hrp
      have u : dist (A i) (A (rep k)) < ε/8 := e.trans_lt (by unfold r at *; linarith)
      simpa only [Subtype.dist_eq,dist_eq_norm] using u
    have db : ‖(B (rep k) : ℍ[ℝ]) - (B i : ℍ[ℝ])‖ < ε/4 := by
      have e := unit_return_distance_bound _ _ _ _ (hs (rep k)) (hs i) (hp (rep k) (rm k) i)
      rw [norm_sub_rev (A (rep k) : ℍ[ℝ])] at e
      have hh : ‖(A i : ℍ[ℝ]) - (A (rep k) : ℍ[ℝ])‖^2 < (ε/8)^2 :=
        (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr da
      exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith only [e,hh,d2])
    have dq : ‖transport q (A i) - transport q (A (rep k))‖ < ε/8 := by
      rw [transport_dist _ _ _ (show ‖(q : ℍ[ℝ])‖ = 1 by simp)]
      exact da
    have core := hq k
    change ‖transport q (A (rep k)) - (B (rep k) : ℍ[ℝ])‖ < ε/2 at core
    calc
      _ ≤ ‖transport q (A i) - transport q (A (rep k))‖ +
          (‖transport q (A (rep k)) - (B (rep k) : ℍ[ℝ])‖ +
            ‖(B (rep k) : ℍ[ℝ]) - (B i : ℍ[ℝ])‖) := by
        simp only [← dist_eq_norm]
        exact (dist_triangle _ (transport q (A (rep k))) _).trans
          (add_le_add_right (dist_triangle _ (B (rep k) : ℍ[ℝ]) _) _)
      _ < _ := by linarith only [dq,core,db,e0]
  · exact ⟨∅,by simp,fun B _ _ _ => ⟨⟨1,by simp [S3]⟩,fun i => (one ⟨i⟩).elim⟩⟩

section Wilson

open YM YM.Lattice YM.Wilson YM.Next.Foundations
open Orient

/-- A Wilson return chart chooses its anchors from the first field
at the actual common base. Tests against these anchors control
every candidate in one gauge, with a count and tolerance independent
of the period and of the size of the read set. -/
theorem wilson_anchored_trace_alignment {ε : ℝ} (e0 : 0 < ε) :
    ∃ N : ℕ, ∃ δ > 0, ∀ {n : Side} (U : Config SUtwo n) (b : Site n)
      (E : Set (Edge (Site n))), ∃ J : Finset E, J.card ≤ N ∧ ∀ V : Config SUtwo n,
      (∀ e : E, |SUtwo.price (travel U b (basedLinkWalk b e)) -
        SUtwo.price (travel V b (basedLinkWalk b e))| ≤ δ) →
      (∀ i ∈ J, ∀ e : E,
        |SUtwo.price (travel U b (basedLinkWalk b i ++ basedLinkWalk b e)) -
         SUtwo.price (travel V b (basedLinkWalk b i ++ basedLinkWalk b e))| ≤ δ) →
      (∀ i ∈ J, ∀ j ∈ J, ∀ e : E,
        |SUtwo.price (travel U b (basedLinkWalk b i ++ basedLinkWalk b j ++ basedLinkWalk b e)) -
         SUtwo.price (travel V b (basedLinkWalk b i ++ basedLinkWalk b j ++ basedLinkWalk b e))| ≤ δ) →
      ∃ t : Site n → SUtwo.El, ∀ e ∈ E,
        ‖(Orient.lift (Lattice.gauge t U e) : ℍ[ℝ]) - (Orient.lift (V e) : ℍ[ℝ])‖ < ε := by
  obtain ⟨N,δ,δ0,stable⟩ := anchored_return_trace_stability e0
  refine ⟨N,δ,δ0,?_⟩
  intro n U b E
  let L := fun (W : Config SUtwo n) e => travel W b (basedLinkWalk b e)
  let A := fun e : E => Orient.lift (L U e)
  obtain ⟨J,hJ,extend⟩ := stable A
  refine ⟨J,hJ,fun V single pair triple => ?_⟩
  let B := fun e : E => Orient.lift (L V e)
  have half (x : SUtwo.El) : (Orient.lift x : ℍ[ℝ]).re = 1-SUtwo.price x := by
    have h := price_Φ (Orient.lift x)
    rw [Φ_lift] at h
    linarith only [h]
  have bound {u v : SUtwo.El} (h : |SUtwo.price u-SUtwo.price v| ≤ δ) :
      |(Orient.lift u : ℍ[ℝ]).re - (Orient.lift v : ℍ[ℝ]).re| ≤ δ := by
    rw [half,half,show 1-SUtwo.price u-(1-SUtwo.price v) = -(SUtwo.price u-SUtwo.price v) by ring,abs_neg]
    exact h
  have hs (e : E) : |(A e : ℍ[ℝ]).re-(B e : ℍ[ℝ]).re| ≤ δ := bound (single e)
  have hp (e : E) (he : e ∈ J) (f : E) : |((A e : ℍ[ℝ])*(A f : ℍ[ℝ])).re-
      ((B e : ℍ[ℝ])*(B f : ℍ[ℝ])).re| ≤ δ := by
    have h := pair e he f
    simp_rw [travel_append,based_link_walk_closed] at h
    change |(Orient.lift (L U e) * Orient.lift (L U f) : ℍ[ℝ]).re-
      (Orient.lift (L V e) * Orient.lift (L V f) : ℍ[ℝ]).re| ≤ δ
    rw [← lift_mul,← lift_mul]
    exact bound h
  have ht (e : E) (he : e ∈ J) (f : E) (hf : f ∈ J) (g : E) : |((A e : ℍ[ℝ])*(A f : ℍ[ℝ])*(A g : ℍ[ℝ])).re-
      ((B e : ℍ[ℝ])*(B f : ℍ[ℝ])*(B g : ℍ[ℝ])).re| ≤ δ := by
    have h := triple e he f hf g
    simp_rw [travel_append,based_link_walk_closed,stop_append,based_link_walk_closed] at h
    change |(Orient.lift (L U e) * Orient.lift (L U f) * Orient.lift (L U g) : ℍ[ℝ]).re-
      (Orient.lift (L V e) * Orient.lift (L V f) * Orient.lift (L V g) : ℍ[ℝ]).re| ≤ δ
    simp_rw [← lift_mul]
    exact bound h
  obtain ⟨q,hq⟩ := extend B hs hp ht
  let k := Φ q
  let P := fun (W : Config SUtwo n) x => travel W b (torusPathFrom b x)
  let t := fun x => (P V x)⁻¹ * k * P U x
  refine ⟨t,fun e he => ?_⟩
  have h (W : Config SUtwo n) : L W e = P W e.1 * W e * (P W (e.1+step e.2))⁻¹ :=
    based_link_travel W b e
  let a₁ := (P V e.1)⁻¹
  let a₂ := P V (e.1+step e.2)
  have gU : Lattice.gauge t U e = a₁ * (k * L U e * k⁻¹) * a₂ := by
    rw [h U]
    unfold Lattice.gauge t a₁ a₂
    group
  have gV : V e = a₁ * L V e * a₂ := by
    rw [h V]
    unfold a₁ a₂
    group
  have R : ‖(Orient.lift (k*L U e*k⁻¹) : ℍ[ℝ]) - (Orient.lift (L V e) : ℍ[ℝ])‖ < ε := by
    rw [lift_mul,lift_mul,lift_inv,show Orient.lift k = q from lift_Φ q]
    exact hq ⟨e,he⟩
  rw [gU,gV]
  simp only [lift_mul,← sub_mul,← mul_sub,norm_mul,lift_norm,one_mul,mul_one]
  simpa only [lift_mul] using R

/-- Approximate trace reconstruction on the actual Wilson torus.
The tolerance is independent of the period and of the set of links
on which the field is read. The frame is one vertex gauge. -/
theorem wilson_trace_alignment {ε : ℝ} (e0 : 0 < ε) :
    ∃ δ > 0, ∀ {n : Side} (U V : Config SUtwo n) (b : Site n) (E : Set (Edge (Site n))),
      (∀ e ∈ E, |SUtwo.price (travel U b (basedLinkWalk b e)) -
        SUtwo.price (travel V b (basedLinkWalk b e))| ≤ δ) →
      (∀ e ∈ E, ∀ f ∈ E,
        |SUtwo.price (travel U b (basedLinkWalk b e ++ basedLinkWalk b f)) -
         SUtwo.price (travel V b (basedLinkWalk b e ++ basedLinkWalk b f))| ≤ δ) →
      (∀ e ∈ E, ∀ f ∈ E, ∀ g ∈ E,
        |SUtwo.price (travel U b (basedLinkWalk b e ++ basedLinkWalk b f ++ basedLinkWalk b g)) -
         SUtwo.price (travel V b (basedLinkWalk b e ++ basedLinkWalk b f ++ basedLinkWalk b g))| ≤ δ) →
      ∃ t : Site n → SUtwo.El, ∀ e ∈ E,
        ‖(Orient.lift (Lattice.gauge t U e) : ℍ[ℝ]) - (Orient.lift (V e) : ℍ[ℝ])‖ < ε := by
  obtain ⟨_,δ,δ0,select⟩ := wilson_anchored_trace_alignment e0
  refine ⟨δ,δ0,?_⟩
  intro n U V b E single pair triple
  obtain ⟨_,_,extend⟩ := select U b E
  exact extend V (fun e => single e e.2) (fun i _ e => pair i i.2 e e.2)
    (fun i _ j _ e => triple i i.2 j j.2 e e.2)

/-- Restrict the common gauge frame to a genuine time slice of the
two fields. The anchors are chosen from the first field before a
candidate return is compared. -/
theorem wilson_anchored_slice_alignment {ε : ℝ} (e0 : 0 < ε) :
    ∃ N : ℕ, ∃ δ > 0, ∀ {n : Side} (U : Config SUtwo n) (a : Axis)
      (z : Per n) (b : Site n),
      let e := fun p : Slice.Tile a n => (Slice.plane a z p.1,p.2.val)
      ∃ J : Finset (Set.range e), J.card ≤ N ∧ ∀ V : Config SUtwo n,
        (∀ i : Set.range e, |SUtwo.price (travel U b (basedLinkWalk b i)) -
          SUtwo.price (travel V b (basedLinkWalk b i))| ≤ δ) →
        (∀ i ∈ J, ∀ j : Set.range e,
          |SUtwo.price (travel U b (basedLinkWalk b i ++ basedLinkWalk b j)) -
            SUtwo.price (travel V b (basedLinkWalk b i ++ basedLinkWalk b j))| ≤ δ) →
        (∀ i ∈ J, ∀ j ∈ J, ∀ k : Set.range e,
          |SUtwo.price (travel U b (basedLinkWalk b i ++ basedLinkWalk b j ++ basedLinkWalk b k)) -
            SUtwo.price (travel V b (basedLinkWalk b i ++ basedLinkWalk b j ++ basedLinkWalk b k))| ≤ δ) →
        ∃ s : Slice.Thread SUtwo a n, ∀ p : Slice.Tile a n,
          ‖(Orient.lift (Slice.repaint a (Slice.leaves a U z).1 s p) : ℍ[ℝ]) -
            (Orient.lift ((Slice.leaves a V z).1 p) : ℍ[ℝ])‖ < ε := by
  obtain ⟨N,δ,hδ,select⟩ := wilson_anchored_trace_alignment e0
  refine ⟨N,δ,hδ,?_⟩
  intro n U a z b e
  obtain ⟨J,hJ,h⟩ := select U b (Set.range e)
  refine ⟨J,hJ,?_⟩
  intro V hs hp ht
  obtain ⟨t,ht'⟩ := h V hs hp ht
  let s : Slice.Thread SUtwo a n := fun v => t (Slice.plane a z v)
  refine ⟨s,fun p => ?_⟩
  have eq : Slice.repaint a (Slice.leaves a U z).1 s p = Lattice.gauge t U (e p) := by
    unfold s e Slice.repaint Slice.leaves Lattice.gauge
    rw [Slice.shift]
  rw [eq]
  exact ht' (e p) (Set.mem_range_self p)

end Wilson


end
end Foundations.Substitutions.WilsonTick.SU2
