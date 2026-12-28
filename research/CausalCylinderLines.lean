import research.CausalCylinderMixedStride

namespace NativePisotInterface.Singular.Past.Wilson.Orbit
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open CloverNative.Recut (half)
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p k d K : ℕ} {m o : ℕ → ℕ}
local notation "Λ" => ravelLattice g slope N p

def cleanLine (v : Letters d) (z : Sites g slope N p d)
    (σ : Equiv.Perm Axis) (S : Finset (Fin d)) (K : ℕ) :=
  (heavyLine v z σ S K).filter fun u => Function.Injective (lineSites σ z S u)

theorem step_unique {u w : ℕ} (hu : u < half N p) (hw : w < half N p)
    (eq : tsite Λ (2*u) = tsite Λ (2*w)) : u = w := by
  have len : (Λ).val = 2*half N p := ravel_lattice_even slope N p
  have same := congrArg siteTime eq
  rw [siteTime_tsite (by omega),siteTime_tsite (by omega)] at same
  omega

theorem distinct_lines (z : Sites g slope N p d) (σ : Equiv.Perm Axis)
    {S : Finset (Fin d)} (non : S.Nonempty) (proper : ∃ l, l ∉ S)
    {u w : ℕ} (hu : u < half N p) (hw : w < half N p)
    (a : Site Λ) (eq : ∀ l, lineSites σ z S u l = lineSites σ z S w l + a) : u = w := by
  obtain ⟨i,hi⟩ := non
  obtain ⟨j,hj⟩ := proper
  have n := eq j
  simp only [lineSites,if_neg hj] at n
  have zero : a = 0 := add_left_cancel (n.symm.trans (add_zero _).symm)
  have e := eq i
  rw [zero,add_zero] at e
  unfold lineSites at e
  rw [if_pos hi,if_pos hi] at e
  exact step_unique hu hw (add_left_cancel ((permuteSite σ).symm.injective e))

theorem collision_count (v : Letters d) (z : Sites g slope N p d)
    (inj : Function.Injective z) (σ : Equiv.Perm Axis) (S : Finset (Fin d)) (K : ℕ) :
    (heavyLine v z σ S K).card ≤ (cleanLine v z σ S K).card + d*d := by
  let A := heavyLine v z σ S K
  let B := cleanLine v z σ S K
  let Bad := A \ B
  have pair (u : ↥Bad) : ∃ i j, permuteSite σ (z i) + tsite Λ (2*u.val) = permuteSite σ (z j) := by
    obtain ⟨mem,miss⟩ := Finset.mem_sdiff.mp u.property
    have no : ¬ Function.Injective (lineSites σ z S u.val) :=
      fun one => miss (Finset.mem_filter.mpr ⟨mem,one⟩)
    unfold Function.Injective at no
    push Not at no
    obtain ⟨i,j,eq,ne⟩ := no
    unfold lineSites at eq
    have h := (permuteSite σ).symm.injective eq
    split_ifs at h
    · exact (ne (inj ((permuteSite σ).injective (add_right_cancel h)))).elim
    · exact ⟨i,j,h.trans (add_zero _)⟩
    · exact ⟨j,i,h.symm.trans (add_zero _)⟩
    exact (ne (inj ((permuteSite σ).injective (add_right_cancel h)))).elim
  choose i j mark using pair
  have upper (u : ↥Bad) : u.val < half N p :=
    Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp u.property).1).1
  let f : ↥Bad → Fin d × Fin d := fun u => (i u,j u)
  have fi : Function.Injective f := by
    intro u w h
    have ei : i u = i w := congrArg Prod.fst h
    have ej : j u = j w := congrArg Prod.snd h
    have e := mark u
    rw [ei,ej,← mark w] at e
    exact Subtype.ext (step_unique (upper u) (upper w) (add_left_cancel e))
  have count := Fintype.card_le_of_injective f fi
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at count
  have sub : B ⊆ A := Finset.filter_subset _ _
  change (A \ B).card ≤ _ at count
  rw [Finset.card_sdiff_of_subset sub] at count
  change A.card ≤ B.card + _
  omega


variable {v : Letters (k+1)} {t : WilsonFamily.SeparatedTest (k+1)}

def Many (g : GaugeGroup) (slope : ℝ) (v : Letters d) (t : WilsonFamily.SeparatedTest d)
    (a K N p : ℕ) (B : ℝ) :=
  ∃ z : Sites g slope N p d, t (locate (family g slope) N p z) ≠ 0 ∧
    ∃ σ : Equiv.Perm Axis, ∃ S : Finset (Fin d), S.Nonempty ∧ (∃ i, i ∉ S) ∧
      B * ((N:ℝ)+2)^a < ((cleanLine v z σ S K).card:ℝ)^(a+1)

theorem sparse_of_counts {a : ℕ} {B : ℝ} (bp : 0 < B)
    (few : ∀ᶠ j in atTop, ¬ Many g slope v t a K (m j) p B) :
    SparseLines g slope m v t K ((4*(k+1)+1)*a+1) p := by
  let q := 4*(k+1)+1
  let d := 4*(k+1)+(q*a+1)
  have de : d = (a+1)*q := by unfold d q; ring
  let E := fun (j c : ℕ) => (c:ℝ)^(a+1) ≤ B*((m j:ℝ)+2)^a
  let H := fun j => Nat.findGreatest (E j) (half (m j) p)
  let D := (k+1)*(k+1)
  let C := (d+1)*(D+1)
  let W := fun j => C * max (H j) 1
  have cp : 0 < C := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  refine ⟨W,⟨(C:ℝ)^d * (B+1)^q,by positivity,?_⟩,?_⟩
  · refine Eventually.of_forall fun j => ?_
    have eh : E j (H j) := Nat.findGreatest_spec (P := E j) (Nat.zero_le _)
      (by unfold E; rw [Nat.cast_zero,zero_pow (Nat.succ_ne_zero _)]; positivity)
    let r := (m j:ℝ)+2
    have one : 1 ≤ r := le_add_of_nonneg_of_le (Nat.cast_nonneg _) one_le_two
    have bound : ((max (H j) 1:ℕ):ℝ)^(a+1) ≤ (B+1)*r^a := by
      rw [add_mul,one_mul]
      rcases le_total (H j) 1 with low|high
      · rw [max_eq_right low,Nat.cast_one,one_pow]
        exact (one_le_pow₀ one).trans (le_add_of_nonneg_left
          (mul_nonneg bp.le (pow_nonneg (zero_le_one.trans one) _)))
      rw [max_eq_left high]
      exact le_trans eh (le_add_of_nonneg_right (pow_nonneg (zero_le_one.trans one) _))
    change (W j:ℝ)^d * r ≤ _ * r^(q*a+1)
    unfold W
    rw [Nat.cast_mul,mul_pow,pow_succ r (q*a),← mul_assoc _ _ r]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans one)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [de,pow_mul,Nat.mul_comm q a,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) bound q).trans_eq (mul_pow _ _ _)
  filter_upwards [few] with j low z live σ S non proper
  have inj : Function.Injective z := by
    intro x y h
    apply t.tsupport_subset (subset_tsupport _ live)
    exact congrArg ((family g slope).place (m j) p) h
  have small : (cleanLine v z σ S K).card ≤ H j := by
    apply Nat.le_findGreatest
    · refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      rw [Finset.card_range]
    exact le_of_not_gt fun lt => low ⟨z,live,σ,S,non,proper,lt⟩
  have h := (collision_count v z inj σ S K).trans (Nat.add_le_add_right small D)
  have factor : H j + D ≤ (D+1)*max (H j) 1 := by
    rw [Nat.succ_mul,add_comm (D * _)]
    exact Nat.add_le_add (le_max_left _ _)
      (Nat.le_mul_of_pos_right _ (le_max_right _ 1))
  refine (Nat.mul_le_mul_left d (h.trans factor)).trans_lt ?_
  change _ < (d+1)*(D+1)*max (H j) 1
  rw [Nat.mul_assoc (d+1)]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self d) (Nat.mul_pos (Nat.succ_pos D) (le_max_right (H j) 1))

def DenseLines (g : GaugeGroup) (slope : ℝ) (m : ℕ → ℕ) (v : Letters d)
    (t : WilsonFamily.SeparatedTest d) :=
  ∀ a K, ∃ p, (family g slope).suitable p t ∧ ∀ B > (0:ℝ),
    ∃ᶠ j in atTop, Many g slope v t a K (m j) p B

theorem forced_mixed (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o) (h : Active g slope m o v t) :
    DenseLines g slope m v t := by
  intro a K
  obtain ⟨p,fit,fail⟩ := active_mixed_line hg hs hm ho h K ((4*(k+1)+1)*a+1)
  exact ⟨p,fit,fun B bp small => fail (sparse_of_counts bp small)⟩

theorem line_control (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o)
    (pay : ∀ k, ∀ v : Letters (k+1), ∀ t : WilsonFamily.SeparatedTest (k+1),
      Active g slope m o v t → PersistentRows g slope m v t → DenseLines g slope m v t →
      WordBudget.ScalarTails g slope m o v t ∧ WordBudget.GroupedBands g slope m o v t) :
    CoreControl g slope m o :=
  population_control hg hs hm (fun k v t h rows => pay k v t h rows (forced_mixed hg hs hm ho h))

end
end NativePisotInterface.Singular.Past.Wilson.Orbit

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.distinct_lines

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.collision_count

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.sparse_of_counts

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.forced_mixed

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.line_control
