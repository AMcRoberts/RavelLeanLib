import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicFrameReturn

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S
open Filter Scalar.Betti.Central
local notation "P" => LocalHecke.Prime
local notation "A" => GL (Fin n) ℝ
local notation "K" => integralLevelGL n

/-- For a fixed good place the first and complementary Hecke steps
distinguish the filtered source from every multiplicative profile. -/
theorem return_separates (hn : 1 < n) (p : P) :
    ∀ᶠ u : P in cofinite, ∀ (T : Finset P), p ∉ T → ∀ α : P → Fin n → ℂ,
      ¬ ∀ rs : List (HeckeConstraint n T), (word rs (source u n)).val 1 = profile α rs := by
  let r : HeckeConstraint n ∅ := ⟨p,Finset.notMem_empty _,localPi p,val_localPi p,
    1,le_rfl,NeZero.pos n,1⟩
  let t : HeckeConstraint n ∅ := ⟨p,Finset.notMem_empty _,localPi p,val_localPi p,
    n-1,Nat.le_sub_one_of_lt hn,Nat.sub_le _ _,1⟩
  filter_upwards [degree_one_vanishes hn r rfl,return_positive hn r t rfl rfl rfl] with u e pos
  intro T hp α all
  let a : HeckeConstraint n T := ⟨p,hp,localPi p,val_localPi p,1,le_rfl,NeZero.pos n,1⟩
  let b : HeckeConstraint n T := ⟨p,hp,localPi p,val_localPi p,
    n-1,Nat.le_sub_one_of_lt hn,Nat.sub_le _ _,1⟩
  have firstStep := all [a]
  change (sheets a (source u n)).val 1 = a.expected α * 1 at firstStep
  have z : a.expected α = 0 := by
    rw [mul_one] at firstStep
    exact firstStep.symm.trans e
  have both := all [a,b]
  change (sheets a (sheets b (source u n))).val 1 = a.expected α * (b.expected α * 1) at both
  rw [z,zero_mul] at both
  have v : (sheets r (sheets t (source u n))).val 1 = 0 := both
  rw [v,Complex.zero_re] at pos
  exact lt_irrefl _ pos

/-- The obstruction concerns the simultaneous chart itself, for every
algebraic reader on the sites supplied by finite survival. -/
theorem filtered_chart (hn : 1 < n) (p : P) :
    ∀ᶠ u : P in cofinite, ∀ (T : Finset P), p ∉ T → u ∈ T →
      ∃ (α : P → Fin n → ℂ) (c : ℕ → Sites n),
        (∀ m, IsCuspForm (corrected u T m (c m)).val ∧ (corrected u T m (c m)).val 1 = 1) ∧
        (∀ rs : List (HeckeConstraint n T), ∃ k, ∀ m ≥ k,
          (word rs (corrected u T m (c m))).val 1 = profile α rs) ∧
        ∀ ρ : Reader, let f := ρ.field fun m => corrected u T m (c m)
          ¬ Continuous f ∧ ¬ Continuous (fun x : A × K => frameChart f x.1 x.2) := by
  filter_upwards [return_separates hn p] with u sep
  intro T hp hu
  obtain ⟨α,c,_,live,read⟩ := correction_survival (n:=n) u hu
  refine ⟨α,c,live,read,?_⟩
  intro ρ f
  have neg : ¬ Continuous f := by
    intro co
    apply sep T hp α
    intro rs
    rw [← continuous_totals u c ρ hn hu co rs,read_word]
    obtain ⟨k,hk⟩ := read rs
    exact (ρ.agrees (y:=fun _ => profile α rs) k hk).trans (ρ.constant _)
  refine ⟨neg,fun chart => neg ?_⟩
  have left : ∀ γ g, f (ratAdele n γ * g) = f g := ρ.left _
  have eq : f = glAdelicExtend (frameChart f) := funext (adelic_eq_glAdelicExtend f left)
  exact eq.symm ▸ glAdelicExtend_continuous (frame_left f left) chart

#print axioms return_separates
/-- No choice of sites, linear reader or eigenvalues can make the current
mean correction continuous and satisfy the global equations simultaneously. -/
theorem filtered_global_test (hn : 1 < n) (p : P) :
    ∀ᶠ u : P in cofinite, ∀ (T : Finset P), p ∉ T → u ∈ T →
      ∀ (c : ℕ → Sites n) (ρ : Reader) (α : P → Fin n → ℂ),
        let f := ρ.field fun m => corrected u T m (c m)
        ¬ (Continuous f ∧ ∀ r : HeckeConstraint n T, ∀ g, equation f α r g) := by
  filter_upwards [return_separates hn p] with u sep
  intro T hp hu c ρ α f h
  obtain ⟨co,law⟩ := h
  have one : f 1 = 1 := (continuous_totals u c ρ hn hu co []).trans (source_one u)
  have all (rs : List (HeckeConstraint n T)) (g : G) :
      rawWord rs f g = profile α rs * f g := by
    induction rs generalizing g with
    | nil => exact (one_mul (f g)).symm
    | cons r rs ih =>
      let _ := localSheetsGLFintype r.p n r.j r.hj
      let F := fun a : LocalGL r.p n => f (g * matrixAt r.p a)
      have ur : IsUnramified r.p f :=
        ρ.unramified _ r.p (fun m => corrected_good u hu m _ r.p r.hp)
      have right (a b : LocalGL r.p n) (hb : b ∈ glK r.p n) : F (a*b) = F a := by
        unfold F
        rw [map_mul,← mul_assoc,ur b (by rw [compact_eq]; exact hb)]
      have e := law r g
      rw [equation,compact_eq,uniformizer_eq _ n r.ϖ r.hϖ r.j,orbit_sum _ _ F right] at e
      change (∑ s : r.Sheet, f (g * point r s)) = r.expected α * f g at e
      rw [rawWord_cons]
      change (∑ s : r.Sheet, rawWord rs f (g * point r s)) = (r.expected α * profile α rs) * f g
      simp_rw [ih]
      rw [← Finset.mul_sum,e,← mul_assoc,mul_comm (profile α rs)]
  apply sep T hp α
  intro rs
  exact (continuous_totals u c ρ hn hu co rs).symm.trans
    ((all rs 1).trans (by rw [one,mul_one]))

#print axioms filtered_global_test
#print axioms filtered_chart
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
