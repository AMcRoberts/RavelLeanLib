import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicCuspTest

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti Scalar.Betti.Central
open NumberField RamanujanBound.Statement Rat.HeightOneSpectrum Filter Topology
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "P" => LocalHecke.Prime
local notation "Params" => Fin n → Fin n → 𝔸[ℚ]
open MeasureTheory
open private unipotent_add_mat compactAdele secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

theorem unip_continuous : Continuous (fun x : Params => unipotent 1 x) := by
  rw [Units.continuous_iff]
  have entry (i j : Fin n) : Continuous (fun x : Params =>
      if i.val < 1 ∧ 1 ≤ j.val then x i j else 0) := by
    by_cases h : i.val < 1 ∧ 1 ≤ j.val
    · simp only [if_pos h]
      exact (continuous_apply j).comp (continuous_apply i)
    simp only [if_neg h]
    exact continuous_const
  constructor
  · apply continuous_matrix
    intro i j
    change Continuous (fun x : Params => (1 : Matrix (Fin n) (Fin n) 𝔸[ℚ]) i j +
      (if i.val < 1 ∧ 1 ≤ j.val then x i j else 0))
    exact continuous_const.add (entry i j)
  apply continuous_matrix
  intro i j
  change Continuous (fun x : Params => (1 : Matrix (Fin n) (Fin n) 𝔸[ℚ]) i j -
    (if i.val < 1 ∧ 1 ≤ j.val then x i j else 0))
  exact continuous_const.sub (entry i j)

theorem same_unipotent [NeZero n] (hn : 1 < n) (f : G → ℂ) (same : SameSheets S f)
    (left : ∀ γ g, f (ratAdele n γ * g) = f g) (cont : Continuous f) (x : Params) :
    f (unipotent 1 x) = f 1 := by
  let Z := {y : (Params) × G | f (unipotent 1 y.1 * y.2) = f y.2}
  have closed : IsClosed Z :=
    isClosed_eq (cont.comp ((unip_continuous.comp continuous_fst).mul continuous_snd))
      (cont.comp continuous_snd)
  have atx : (x,1) ∈ closure Z := by
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [nhds_prod_eq] at hU
    obtain ⟨W,hW,V,hV,sub⟩ := mem_prod_iff.mp hU
    obtain ⟨N,hN⟩ := sample_params x W hW
    obtain ⟨p,q,r,s,hp,lo,mid,hi,ret⟩ := close_pairs n (max N (S.sup natGenerator)) V hV
    have away (u : P) (hu : natGenerator p ≤ natGenerator u) : u ∉ S := by
      intro mem
      exact (not_lt.mpr (Finset.le_sup mem)) (((le_max_right _ _).trans_lt hp).trans_le hu)
    obtain ⟨a,b,hb,hw⟩ := hN p ((le_max_left _ _).trans_lt hp)
    let g := pairAt n p q * (pairAt n r s)⁻¹
    let y := fun i j => algebraMap ℚ 𝔸[ℚ] (a i j) + adeleAt p (b i j)
    refine ⟨(y,g),sub (show (y,g) ∈ W ×ˢ V from ⟨hw,ret⟩),?_⟩
    change f (unipotent 1 y * g) = f g
    have rat : unipotent 1 (fun i j => algebraMap ℚ 𝔸[ℚ] (a i j)) =
        ratAdele n (unipotent 1 a) := (ATG.Phase.unip_map (algebraMap ℚ 𝔸[ℚ]) 1 a).symm
    unfold y
    rw [unipotent_add_mat,rat,mul_assoc,left]
    exact shear_value hn f same left p q r s (away p le_rfl) (away q lo.le)
      (away r (lo.trans mid).le) (away s (lo.trans (mid.trans hi)).le) lo mid hi b hb
  rw [closed.closure_eq] at atx
  change f (unipotent 1 x * 1) = f 1 at atx
  rwa [mul_one] at atx

theorem cusp_test [NeZero n] (hn : 1 < n) (f : G → ℂ) (same : SameSheets S f)
    (left : ∀ γ g, f (ratAdele n γ * g) = f g) (norm : f 1 = 1)
    (cont : Continuous f) : ¬ IsCuspidal f := by
  let _ : CompactSpace (AdeleClass ℚ) := compactAdele
  let _ : SecondCountableTopology (AdeleClass ℚ) := secondCountableAdele
  let X := Fin n → Fin n → AdeleClass ℚ
  let : MeasurableSpace (AdeleClass ℚ) := borel _
  let : BorelSpace (AdeleClass ℚ) := ⟨rfl⟩
  let μ : Measure X := Measure.addHaar
  intro cusp
  have vanishes := cusp μ 1 zero_lt_one hn 1
  simp only [mul_one,same_unipotent hn f same left cont,norm,integral_const] at vanishes
  have pos : 0 < μ.real Set.univ := measureReal_univ_pos
  exact (smul_ne_zero pos.ne' (one_ne_zero : (1:ℂ) ≠ 0)) vanishes

theorem shared_incompatible [NeZero n] (hn : 1 < n) (α : P → Fin n → ℂ)
    (f : G → ℂ) (norm : f 1 = 1) (left : ∀ γ g, f (ratAdele n γ * g) = f g)
    (paths : ∀ x : List (Address n S), (primes x).Nodup →
        ∀ γ : GL (Fin n) ℚ, ∀ u : goodMoves n S, ∀ a : List (CentralStep n S), ∀ r : Rows,
          let z := ratAdele n γ * (endAtPath x * (travel a)⁻¹) * u.val
          f z = profile α (ancestor x) / volume x ∧ equation f α r z) :
    Continuous f → ¬ IsCuspidal f := by
  have same : SameSheets S f := by
    intro r x s t nd g h hg hh
    obtain ⟨a,u,eg⟩ := hg
    obtain ⟨b,v,eh⟩ := hh
    have p := (paths (⟨r,s⟩::x) nd 1 u a r).1
    have q := (paths (⟨r,t⟩::x) nd 1 v b r).1
    rw [map_one,one_mul] at p q
    rw [eg,eh]
    exact p.trans q.symm
  intro cont
  exact cusp_test hn f same left norm cont

/-- Apply the test to the existing shared function, retaining the
finite cusp interpolation and the equations that it already satisfies. -/
theorem shared_field_test [NeZero n] (hn : 1 < n) (w : P) (hw : w ∈ S) :
    ∃ (α : P → Fin n → ℂ) (f : G → ℂ),
      f 1 = 1 ∧ (∀ γ g, f (ratAdele n γ * g) = f g) ∧
      (∀ p ∉ S, IsUnramified p f) ∧
      (∀ r : Rows, r.j = n → ∀ g : G, equation f α r g) ∧
      (∀ F : Finset G, ∃ ψ : spherical n S, IsCuspForm ψ.val.val ∧ ψ.val.val 1 = 1 ∧
        (∀ r : Rows, r.j = n → ∀ g : G, equation ψ.val.val α r g) ∧
        ∀ g ∈ F, ψ.val.val g = f g) ∧
      (Continuous f → ¬ IsCuspidal f) ∧
      (∀ x : List (Address n S), (primes x).Nodup →
        ∀ γ : GL (Fin n) ℚ, ∀ u : goodMoves n S, ∀ a : List (CentralStep n S), ∀ r : Rows,
          let z := ratAdele n γ * (endAtPath x * (travel a)⁻¹) * u.val
          f z = profile α (ancestor x) / volume x ∧ equation f α r z) := by
  obtain ⟨α,f,one,left,good,top,finiteTests,paths⟩ := shared_field (n:=n) w hw
  exact ⟨α,f,one,left,good,top,finiteTests,shared_incompatible hn α f one left paths,paths⟩

theorem eigenform_separates [NeZero n] (hn : 1 < n)
    (E : FormsOfAllRanks.Statement.Eigenform n ℚ) (norm : E.φ 1 = 1) :
    ¬ SameSheets S E.φ := by
  intro same
  exact cusp_test hn _ same E.cusp.left norm E.cusp.continuous E.cusp.cuspidal

#print axioms shared_incompatible
#print axioms shared_field_test
#print axioms eigenform_separates
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
