import research.LocalWilsonLift

/-! A fresh spin test with two occurrences on the original schedule.
The second occurrence can be taken beyond any prescribed horizon. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.ReturnTest
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
open Surface NumberField FiniteSurvivalModularity
variable {A : Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Place ℚ)} {p : ℕ} [Fact p.Prime]
    (D : ℕ → Datum A bad) (n : ℕ)

def avoid := (Finset.range n).image (fun i => (D i).place.val)
def Fresh (u : Place ℚ) := ∀ i < n, loc u ≠ loc (D i).place.val

theorem fresh_of_out (u : Place ℚ) (out : u ∉ avoid D n) : Fresh D n u := by
  intro i hi e
  exact out (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,
    Subtype.ext (congrArg (fun w : RatPlace => w.asIdeal) e.symm)⟩)

theorem as_unit (d : ℕ) (w : RatPlace) (free : ∀ i < n, w ≠ loc (D i).place.val)
    (x : Paths (towers D d) n) :
    ∃ k : principalFour, mat w (move (towers D d) n x) = mat w k.val := by
  induction n with
  | zero => exact ⟨1,rfl⟩
  | succ j ih =>
    change Option (Cosets (towers D d j)) × Paths (towers D d) j at x
    obtain ⟨a,x⟩ := x
    obtain ⟨u,hu⟩ := ih (fun i h => free i (Nat.lt_succ_of_lt h)) x
    cases a with
    | none => exact ⟨u,hu⟩
    | some a =>
      have off : (localUniformizer ℚ (D j).place.val).val w = 1 :=
        RestrictedProduct.mulSingle_eq_of_ne _ _ (free j (Nat.lt_succ_self _))
      have unit : mat w (towers D d j) = 1 := by
        rw [show towers D d j = tower (D j).place d from rfl,tower_mat,off]
        simp [Matrix.diagonal_one]
      refine ⟨(Quotient.out a) * u,?_⟩
      change mat w ((↑(Quotient.out a) * towers D d j) * move (towers D d) j x) =
        mat w (↑(Quotient.out a)*u.val)
      rw [mat_mul,mat_mul,mat_mul,unit,Matrix.mul_one,hu]

theorem spin_eq (x y : Datum A bad) (same : x.place.val = y.place.val)
    (slot : x.slot = y.slot) : x.op = y.op := by
  obtain ⟨p,bp,⟨v,hv⟩,i⟩ := x
  obtain ⟨q,bq,⟨w,hw⟩,k⟩ := y
  change v = w at same
  change i = k at slot
  subst w
  subst k
  rfl

theorem repeats (seed : Chart A) (v : Away ℚ seed.p.val bad) (j : ℕ) :
    ∃ l > j, schedule (frames seed) bad l = seed.atPlace v 1 := by
  obtain ⟨m,hm⟩ := awayEnum_surjective ℚ seed.p.val bad (some (v,1))
  let i := 2*(j+2)
  have np : ¬ i.Prime := by
    intro pr
    have e : 2 = i := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp (dvd_mul_right _ _)
    have lt : 2 < i := by
      exact lt_mul_of_one_lt_right (by decide : 0 < (2:ℕ))
        (Nat.lt_succ_of_le (Nat.succ_pos j))
    exact lt.ne e
  have big : j < i := (Nat.lt_succ_of_lt (Nat.lt_succ_self j)).trans_le
    (Nat.le_mul_of_pos_left _ (by decide))
  refine ⟨Nat.pair i m,big.trans_le (Nat.left_le_pair _ _),?_⟩
  rw [schedule,Nat.unpair_pair]
  change (frames seed i).datum bad m = _
  rw [frames,dif_neg np,Chart.datum,hm]
  rfl

theorem detecting (seed : Chart A) (d : FirstLevel A p) (v : Away ℚ p bad)
    (flip : ChangesClass v) (live : spinValue d bad v ≠ 0) :
    ∃ j, let a := schedule (frames seed) bad j
         a.place.val = v.val ∧ detects bad a := by
  let r : Nat.Primes := ⟨p,Fact.out⟩
  have fr : Nonempty (MultiPrime.Frame A r) := ⟨d.basis⟩
  have e : frames seed p = ⟨r,Classical.choice fr⟩ := by
    rw [frames,dif_pos (show Nat.Prime p from Fact.out)]
    change MultiPrime.atPrime seed r = _
    rw [MultiPrime.atPrime,dif_pos fr]
  have find (c : Chart A) : c = frames seed p →
      ∀ w : Away ℚ c.p.val bad, ∃ k, schedule (frames seed) bad k = c.atPlace w 1 := by
    rintro rfl w
    exact covers (frames seed) p w 1
  let c : Chart A := ⟨r,Classical.choice fr⟩
  obtain ⟨k,hit⟩ := find c e.symm v
  refine ⟨k,?_⟩
  rw [hit]
  refine ⟨rfl,rfl,flip,?_⟩
  rw [Datum.readback]
  unfold spinValue at live
  rw [(frame_independent bad r d.basis (Classical.choice fr)).2.2] at live
  exact live


theorem fresh_detection (seed : Chart A) (d : FirstLevel A p) (bad : Finset (Place ℚ)) :
    ¬ allComparisons A d.basis ∨ (∃ w, ¬ commonSpin ℚ A d bad w) ∨
    let S := schedule (frames seed) bad
    ∃ j, Fresh S n (S j).place.val ∧ detects bad (S j) ∧
      ∀ b : ℕ, ∃ l > b, (S l).op = (S j).op := by
  by_cases comp : allComparisons A d.basis
  · right
    by_cases spin : ∀ w, commonSpin ℚ A d bad w
    · right
      intro S
      let B := Insert.insert twoPlace (Insert.insert (overPrime seed.p) (bad ∪ avoid S n))
      have comparisons := comp ℚ B ℚ_[p] (RingHom.id _) continuous_id
      obtain ⟨w,diff⟩ := comparisons.2.1 (twist ℚ_[p]) (twist_continuous _) (twist_nontrivial _)
      have out : w.val ≠ twoPlace ∧ w.val ≠ overPrime seed.p ∧ w.val ∉ bad ∧ w.val ∉ avoid S n := by
        simpa only [B,Finset.mem_insert,Finset.mem_union,not_or] using w.property.2
      let v : Away ℚ p bad := ⟨w.val,w.property.1,out.2.2.1⟩
      let M := localMatrix A d.basis (placesFrob ℚ p bad) v
      have changeBase : Spin.extend (baseAction ℚ A d.basis) (RingHom.id ℚ_[p])
          (goodElement ℚ B w) = M := by
        change M.map (RingHom.id ℚ_[p]) = M
        rfl
      rw [changeBase] at diff
      rcases sign_at_place ℚ_[p] w out.1 with one|⟨neg,flip⟩
      · exact (diff (by rw [one,one_smul])).elim
      have nz : spinValue d bad v ≠ 0 := by
        intro zero
        apply diff
        rw [neg,neg_one_smul]
        exact even_if_zero d bad v (spin v.val) zero
      obtain ⟨j,hj⟩ := detecting seed d v flip nz
      have h : (S j).place.val = v.val := hj.1
      have away : (seed.p.val : 𝓞 ℚ) ∉ v.val.val := by
        intro mem
        let z := loc v.val
        have dz := (Central.member z (seed.p.val : ℤ)).mp (by
          rw [Int.cast_natCast]; exact mem)
        have same : Rat.HeightOneSpectrum.natGenerator z = seed.p.val :=
          (Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator z)
            seed.p.property).mp (Int.ofNat_dvd.mp dz)
        have back : z = Rat.HeightOneSpectrum.primesEquiv.symm seed.p :=
          Rat.HeightOneSpectrum.primesEquiv.injective
            ((show Rat.HeightOneSpectrum.primesEquiv z = seed.p from Subtype.ext same).trans
              (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply seed.p).symm)
        exact out.2.1 (Subtype.ext (congrArg (fun a : RatPlace => a.asIdeal) back))
      have fresh : (S j).place.val ∉ avoid S n := by rw [h]; exact out.2.2.2
      refine ⟨j,fresh_of_out S n _ fresh,hj.2,?_⟩
      intro b
      obtain ⟨l,large,hl⟩ := repeats seed (bad := bad) ⟨v.val,away,out.2.2.1⟩ b
      refine ⟨l,large,?_⟩
      change (schedule (frames seed) bad l).op = _
      rw [hl]
      exact spin_eq _ _ h.symm hj.2.1.symm
    exact Or.inl (not_forall.mp spin)
  exact Or.inl comp

#print axioms as_unit
#print axioms repeats
#print axioms detecting
#print axioms fresh_detection
end
end Foundations.Logic.Survival.ExactWilson.Local.ReturnTest
