import Mathlib

/-! Direct continuous-transfer construction for bounded continuous real
cocycles over minimal integer actions. No external continuity theorem,
source eigenfunction continuity or spectral atomlessness is assumed. -/
namespace BoundedReturnCocycle
open Set
open scoped Topology
variable {X : Type*} [TopologicalSpace X] [AddAction ℤ X]

/-- Dense original orbits force any invariant lower-semicontinuous real
observable to be constant. -/
theorem invariant_lowerSemicontinuous_constant [AddAction.IsMinimal ℤ X]
    (f : X → ℝ) (hf : LowerSemicontinuous f)
    (hinv : ∀ (n : ℤ) x, f (n +ᵥ x)=f x) (x y : X) : f x=f y := by
  have hle (a b : X) : f b ≤ f a := by
    have hs : range (fun n : ℤ => n +ᵥ a) ⊆ f ⁻¹' Iic (f a) := by
      rintro z ⟨n,rfl⟩
      exact (hinv n a).le
    have hc := closure_minimal hs (hf.isClosed_preimage (f a))
    have hd := (denseRange_vadd ℤ a).closure_range
    rw [hd] at hc
    exact hc (mem_univ b)
  exact le_antisymm (hle y x) (hle x y)

noncomputable def envelope (c : ℤ → X → ℝ) (x : X) : ℝ := ⨆ n : ℤ, c n x

/-- Reindexing ALL integer times gives the exact transfer law. -/
theorem envelope_shift (c : ℤ → X → ℝ)
    (hc : ∀ n m x, c (n+m) x=c n (m +ᵥ x)+c m x)
    (hb : ∀ x, BddAbove (range (fun n => c n x))) (m : ℤ) (x : X) :
    envelope c (m +ᵥ x)+c m x=envelope c x := by
  have hu : envelope c (m +ᵥ x) ≤ envelope c x-c m x := by
    apply ciSup_le
    intro n
    have h := le_ciSup (hb x) (n+m)
    change c (n+m) x ≤ envelope c x at h
    rw [hc n m x] at h
    linarith
  have hl : envelope c x ≤ envelope c (m +ᵥ x)+c m x := by
    apply ciSup_le
    intro n
    have h := le_ciSup (hb (m +ᵥ x)) (n-m)
    change c (n-m) (m +ᵥ x) ≤ envelope c (m +ᵥ x) at h
    have he := hc (n-m) m x
    rw [sub_add_cancel] at he
    linarith
  linarith

/-- Construct, rather than assume, a continuous transfer. The formula is
U(x)=sup_(n in Z)c(n,x). Its upper and lower envelopes have invariant
oscillation; minimality makes that oscillation constant. -/
theorem continuous_transfer [AddAction.IsMinimal ℤ X]
    (c : ℤ → X → ℝ) (hc : ∀ n m x, c (n+m) x=c n (m +ᵥ x)+c m x)
    (hcont : ∀ n, Continuous (c n))
    (hb : ∀ x, ∃ B : ℝ, ∀ n, |c n x| ≤ B) :
    Continuous (envelope c) ∧
      ∀ m x, envelope c (m +ᵥ x)+c m x=envelope c x := by
  let negc : ℤ → X → ℝ := fun n x => -c n x
  have hneg : ∀ n m x, negc (n+m) x=negc n (m +ᵥ x)+negc m x := by
    intro n m x
    dsimp [negc]
    rw [hc]
    ring
  have hbp (x : X) : BddAbove (range (fun n => c n x)) := by
    obtain ⟨B,hB⟩ := hb x
    exact ⟨B,by rintro z ⟨n,rfl⟩; exact (le_abs_self _).trans (hB n)⟩
  have hbn (x : X) : BddAbove (range (fun n => negc n x)) := by
    obtain ⟨B,hB⟩ := hb x
    exact ⟨B,by rintro z ⟨n,rfl⟩; exact (neg_le_abs _).trans (hB n)⟩
  have hp : LowerSemicontinuous (envelope c) :=
    lowerSemicontinuous_ciSup hbp (fun n => (hcont n).lowerSemicontinuous)
  have hn : LowerSemicontinuous (envelope negc) :=
    lowerSemicontinuous_ciSup hbn (fun n => (hcont n).neg.lowerSemicontinuous)
  have hosc : ∀ (m : ℤ) x, (envelope c (m +ᵥ x)+envelope negc (m +ᵥ x))=
      envelope c x+envelope negc x := by
    intro m x
    have h₁ := envelope_shift c hc hbp m x
    have h₂ := envelope_shift negc hneg hbn m x
    dsimp [negc] at h₂
    linarith
  have heq (x y : X) : envelope c x+envelope negc x=envelope c y+envelope negc y :=
    invariant_lowerSemicontinuous_constant _ (hp.add hn) hosc x y
  have hu : UpperSemicontinuous (envelope c) := by
    apply upperSemicontinuous_iff_isClosed_preimage.mpr
    intro a
    by_cases hX : Nonempty X
    · let x₀ : X := Classical.choice hX
      have hs : envelope c ⁻¹' Ici a =
          envelope negc ⁻¹' Iic (envelope c x₀+envelope negc x₀-a) := by
        ext x
        change a ≤ envelope c x ↔ envelope negc x ≤ _
        have h := heq x x₀
        constructor <;> intro ha <;> linarith
      rw [hs]
      exact hn.isClosed_preimage _
    · have hs : envelope c ⁻¹' Ici a = ∅ := by
        ext x
        exact False.elim (hX ⟨x⟩)
      rw [hs]
      exact isClosed_empty
  exact ⟨continuous_iff_lower_upperSemicontinuous.mpr ⟨hp,hu⟩,
    envelope_shift c hc hbp⟩

/-- For a minimal source, a bound along ONE orbit suffices. Each fixed
continuous cocycle coordinate extends its 2B bound from that dense orbit.
This removes an all-source-points boundedness premise from the transfer. -/
theorem uniform_bound_of_one_orbit [AddAction.IsMinimal ℤ X]
    (c : ℤ → X → ℝ) (hc : ∀ n m x, c (n+m) x=c n (m +ᵥ x)+c m x)
    (hcont : ∀ n, Continuous (c n)) (x₀ : X) (B : ℝ)
    (hb : ∀ n, |c n x₀| ≤ B) : ∀ n x, |c n x| ≤ 2*B := by
  intro n x
  have hs : range (fun m : ℤ => m +ᵥ x₀) ⊆ {y | |c n y| ≤ 2*B} := by
    rintro y ⟨m,rfl⟩
    have he := hc n m x₀
    have h₁ := hb (n+m)
    have h₂ := hb m
    have htri := abs_sub (c (n+m) x₀) (c m x₀)
    have hd : c n (m +ᵥ x₀)=c (n+m) x₀-c m x₀ := by linarith
    change |c n (m +ᵥ x₀)| ≤ 2*B
    rw [hd]
    linarith
  have hclosed : IsClosed {y | |c n y| ≤ 2*B} :=
    isClosed_le (hcont n).abs continuous_const
  have hclosure := closure_minimal hs hclosed
  rw [(denseRange_vadd ℤ x₀).closure_range] at hclosure
  exact hclosure (mem_univ x)

theorem continuous_transfer_of_one_orbit [AddAction.IsMinimal ℤ X]
    (c : ℤ → X → ℝ) (hc : ∀ n m x, c (n+m) x=c n (m +ᵥ x)+c m x)
    (hcont : ∀ n, Continuous (c n)) (x₀ : X) (B : ℝ)
    (hb : ∀ n, |c n x₀| ≤ B) :
    Continuous (envelope c) ∧
      ∀ m x, envelope c (m +ᵥ x)+c m x=envelope c x := by
  apply continuous_transfer c hc hcont
  intro x
  exact ⟨2*B,fun n => uniform_bound_of_one_orbit c hc hcont x₀ B hb n x⟩

/-- Coordinatewise construction of a complex stable transfer, using the
proved real theorem rather than an eigenfunction-continuity assumption. -/
theorem continuous_complex_transfer [AddAction.IsMinimal ℤ X]
    (c : ℤ → X → ℂ) (hc : ∀ n m x, c (n+m) x=c n (m +ᵥ x)+c m x)
    (hcont : ∀ n, Continuous (c n))
    (hb : ∀ x, ∃ B : ℝ, ∀ n, ‖c n x‖ ≤ B) :
    ∃ U : X → ℂ, Continuous U ∧ ∀ m x, U (m +ᵥ x)+c m x=U x := by
  let cr : ℤ → X → ℝ := fun n x => (c n x).re
  let ci : ℤ → X → ℝ := fun n x => (c n x).im
  have hcr : ∀ n m x, cr (n+m) x=cr n (m +ᵥ x)+cr m x := by
    intro n m x
    simp only [cr,hc,Complex.add_re]
  have hci : ∀ n m x, ci (n+m) x=ci n (m +ᵥ x)+ci m x := by
    intro n m x
    simp only [ci,hc,Complex.add_im]
  have hbr (x : X) : ∃ B : ℝ, ∀ n, |cr n x| ≤ B := by
    obtain ⟨B,hB⟩ := hb x
    exact ⟨B,fun n => (Complex.abs_re_le_norm _).trans (hB n)⟩
  have hbi (x : X) : ∃ B : ℝ, ∀ n, |ci n x| ≤ B := by
    obtain ⟨B,hB⟩ := hb x
    exact ⟨B,fun n => (Complex.abs_im_le_norm _).trans (hB n)⟩
  obtain ⟨hr,hre⟩ := continuous_transfer cr hcr (fun n => Complex.continuous_re.comp (hcont n)) hbr
  obtain ⟨hi,hie⟩ := continuous_transfer ci hci (fun n => Complex.continuous_im.comp (hcont n)) hbi
  let U : X → ℂ := fun x => ⟨envelope cr x,envelope ci x⟩
  refine ⟨U,?_,?_⟩
  · have he : U=(fun x => (envelope cr x:ℂ)+(envelope ci x:ℂ)*Complex.I) := by
      funext x
      apply Complex.ext <;> simp [U]
    rw [he]
    exact (Complex.continuous_ofReal.comp hr).add
      ((Complex.continuous_ofReal.comp hi).mul continuous_const)
  · intro m x
    apply Complex.ext
    · exact hre m x
    · exact hie m x

#print axioms invariant_lowerSemicontinuous_constant
#print axioms envelope_shift
#print axioms continuous_transfer
#print axioms uniform_bound_of_one_orbit
#print axioms continuous_transfer_of_one_orbit
#print axioms continuous_complex_transfer
end BoundedReturnCocycle
