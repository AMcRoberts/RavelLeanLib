import research.WilsonSignedCapacity

/-! Common Wilson data for every good-place chart, with the mesh and
the volume refinement fixed before choosing a place. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular
open Foundations.Logic.Survival WilsonSlots
open Foundations.NumberTheory.AbelianSurfaces
open Scalar Scalar.Betti Scalar.ArithmeticDiagram PointCounts ATG
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly
open NativePisotInterface.Singular.Past.Wilson Repoint CrossTime
open MeasureTheory Filter Topology _root_.YangMills NumberField
open scoped Classical NumberField.AdeleRing
noncomputable section

variable {A : Surface.Variety} (M : Model A) {bad : Finset Place} (v : PointCounts.Site bad)

/-- There are available charts outside any prescribed finite set. -/
theorem fresh_chart (bad : Finset Place) : Nonempty (PointCounts.Site bad) := by
  let e : ATG.Prime ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv
  let index := fun u : Place => (e (placeSpectrum ℚ u)).val
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (bad.sup index + 1)
  let w := e.symm ⟨p,prime⟩
  let u : Place := ⟨w.asIdeal,w.isMaximal⟩
  have eq : index u = p :=
    congrArg Subtype.val (e.apply_symm_apply ⟨p,prime⟩)
  refine ⟨PointCounts.site u ?_⟩
  intro hit
  have le := Finset.le_sup (f := index) hit
  rw [eq] at le
  exact (Nat.not_succ_le_self _) (hp.trans le)

section Integral
open SpinSheets
local notation "R" => 𝔸ᶠ[ℚ]

/-- Separation survives passage from level four to the actual integral
level of the Hecke equations. -/
private theorem integral_separation (k : ℕ) (i j : Fin (k+1)) (hij : i < j)
    (eq : (QuotientGroup.mk (incoming v k i) : FiniteG ⧸ Places.integralLevel ℚ) =
      QuotientGroup.mk (incoming v k j)) : False := by
  let t := tower v (k+1)
  let x := (rep v.val i.val).val
  let y := (rep v.val j.val).val
  let h := (incoming v k i)⁻¹ * incoming v k j
  have mem : h ∈ Places.integralLevel ℚ := QuotientGroup.eq.mp eq
  have rel : (x⁻¹ * y) * t = t * h := by
    change x⁻¹ * y * t = t * ((x * t)⁻¹ * (y*t))
    simp only [_root_.mul_inv_rev,mul_assoc,mul_inv_cancel_left]
  let a := (standard R h).val (.inr 0) (.inl 0)
  have mat := congrArg (fun z => (standard R z).val (.inr 0) (.inl 0)) rel
  change (standard R (x⁻¹*y*t)).val (.inr 0) (.inl 0) =
    (standard R (t*h)).val (.inr 0) (.inl 0) at mat
  rw [map_mul,map_mul,Units.val_mul,Units.val_mul] at mat
  change ((standard R ((shear (entry v.val i.val))⁻¹ * shear (entry v.val j.val))).val *
    (standard R (tower v (k+1))).val) (.inr 0) (.inl 0) =
    ((standard R (tower v (k+1))).val * (standard R h).val) (.inr 0) (.inl 0) at mat
  rw [shear_sub,spin_matrix,Matrix.mul_diagonal,Matrix.diagonal_mul] at mat
  have clean : entry v.val j.val - entry v.val i.val =
      (localUniformizer ℚ v.val).val ^ depth v.val (k+1) * a := by
    simpa [SpinSheets.lower,a] using mat
  have cap : Valued.v (a (loc v.val)) ≤ 1 := mem.1 _ _ (loc v.val)
  have ev := congrArg (fun u : R => u (loc v.val)) clean
  change entry v.val j.val (loc v.val) - entry v.val i.val (loc v.val) =
    πv v.val ^ depth v.val (k+1) * a (loc v.val) at ev
  have lt {d e : ℕ} (de : d < e) :
      WithZero.exp (-(depth v.val e : ℤ)) < WithZero.exp (-(depth v.val d : ℤ)) :=
    WithZero.exp_lt_exp.mpr (neg_lt_neg (Int.ofNat_lt.mpr (Nat.add_lt_add_left de _)))
  rw [entry_local,entry_local] at ev
  have cmp := congrArg (fun z : FieldAt v => Valued.v z) ev
  rw [Valuation.map_sub_eq_of_lt_right _ (by rw [val_pow,val_pow]; exact lt hij),
    map_mul,val_pow,val_pow] at cmp
  exact (lt i.isLt).not_ge (cmp.trans_le (mul_le_of_le_one_right zero_le cap))

theorem indexed_integral (k : ℕ) :
    Function.Injective (fun i : Fin (k+1) => (QuotientGroup.mk (incoming v k i) :
      FiniteG ⧸ Places.integralLevel ℚ)) := by
  intro i j eq
  rcases lt_trichotomy i j with lt|e|gt
  · exact (integral_separation v k i j lt eq).elim
  · exact e
  · exact (integral_separation v k j i gt eq.symm).elim
end Integral

section Common
attribute [local instance] levelSheets
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
variable (X : Surface.Variety) [GrpObj X] [IsProper X.hom] [GeometricallyIntegral X.hom]

/-- One Wilson family and one arithmetic history. The construction yields
a single time-axis reading for all good primes and all decoded grids. -/
theorem common_view (g : GaugeGroup) (hg : g.IsSimple) (s : ℝ) (hs : 0 < s)
    (A₀ : History.Family g s) (W : Recut.Tables) :
    ∃ (N : Model X) (exc : Finset Place), N.Pointed ∧ Nonempty (PointCounts.Site exc) ∧
      CompleteSurvival.{0,0} (allDown N exc) ∧ (∃! _a : Thread (allDown N exc), True) ∧
      ∃ D : MarkedSection N exc,
      ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
      ∃ row base : ℕ → History.Law, ∃ rows : Bands.Rows,
        WilsonRegularity (Orbit.meshModel g s m hm) ∧ Mesh g s m F ∧
        ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ S : Row g s m (p ∘ q) hm F,
        ∃ K : Record (allWords (grid g s) A₀) W S row base rows,
        ∃ B : Action (grid g s) A₀ K, Nonempty (Translation B) ∧
        ∃ U : rightHalf → ℂ,
          (∀ r, ∀ hr : 0 < r, U (realPoint r hr) = (S.timeRead r : ℂ)) ∧
          (∀ i extra, D.uvWeight i extra *
            (U (realPoint _ (UV.Recut.radius_positive i))).re = diagonal K.law i) ∧
          ∀ w : PointCounts.Site exc,
            (∀ k, Function.Injective (fun i : Fin (k+1) =>
              (QuotientGroup.mk (incoming w k i) : FiniteG ⧸ Places.integralLevel ℚ)) ∧
              (Matrix.diagonal (amplitude N w k)).rank = k+1 ∧
              Function.Bijective (encode N w g s k) ∧
              (∀ x : Fine.Level g s (k+1),
                down N w g s k (compile N w g s (k+1) x) =
                  compile N w g s k (Fine.forgetGrid g s k x)) ∧
              ∀ x : Fine.RowsAt g s k, ∀ i : Fin (k+1), ∀ b : FiniteG,
                ∀ t : Test exc, ∀ a u,
                (∑ r, rowAt N w k (g := g) (s := s) x i
                  (b * stepAt (Places.integralLevel ℚ) (heckeElement ℚ 1 exc t) r) a u) =
                  PointCounts.target N exc t * rowAt N w k (g := g) (s := s) x i b a u) ∧
            CompleteSurvival.{0,0} (down N w g s) ∧
            ∃! h : Thread (down N w g s),
              Fine.FullReadings g s ((historyEquiv N w g s).symm h) ∧
              (∀ a : Thread (allDown N exc), SignedCapacity.Changing ((historyEquiv N w g s).symm h) D a ∧
                SignedCapacity.MeshReadings ((historyEquiv N w g s).symm h) D K a) ∧
              scaleSet ((historyEquiv N w g s).symm h) m (p ∘ q) = {c | S.Calibrated c} ∧
              SplitRead D ((historyEquiv N w g s).symm h) m (p ∘ q) S.spectrum
                (diagonal K.law) (SpaceTime.LocalHull.price S) ∧
              (∀ V, ReadsAxis N w h m (p ∘ q) V ↔ V = U) ∧
              (∀ T : Hierarchy (Orbit.meshModel g s m hm),
                T.Properties (p ∘ q) ↔
                  (∀ d, ∀ a : Fin d → Bands.Token, ∀ t : WilsonFamily.SeparatedTest d,
                    Fine.Orders g s ((historyEquiv N w g s).symm h) m (p ∘ q) (Orbit.center ∘ a) t
                      (∫ x, t x * T.correlation none (T.project ∘ a) x)) ∧
                  T.Reconstructed ∧ T.OperatorProductExpansion ∧ T.TraceTest) ∧
              ∀ c, S.Calibrated c ↔
                0 < c ∧ UVRead (fun r => c^2 * timeReadOf U r) (CloverNative.target g) := by
  obtain ⟨N,exc,pt,_,_,surv,unique,x,y,f,unit,_,act,_⟩ := unconditional_surface_modularity X
  let D : MarkedSection N exc := ⟨origin x y,f,unit,fun i => act i.1 i.2⟩
  obtain ⟨m,hm,F,row,base,rows,reg,mesh,pick⟩ := Orbit.selection_two hg hs A₀ W
  refine ⟨N,exc,pt,fresh_chart exc,surv,unique,D,m,hm,F,row,base,rows,reg,mesh,fun p hp => ?_⟩
  obtain ⟨q,hq,S,K,B,⟨Q⟩,_⟩ := pick p hp
  refine ⟨q,hq,S,K,B,⟨Q⟩,axis S,axis_real S,?_,fun w => ?_⟩
  · intro i extra
    rw [D.uv_weight,axis_real,Complex.ofReal_re,exact_diagonal K]
  obtain ⟨finite,full,⟨h,⟨ok,_⟩,_⟩⟩ := wilson_equivalence N w g s hs
  have hit := axis_reads N w K hg hs h
  refine ⟨fun k => ⟨indexed_integral w k,(finite k).2.1,(finite k).2.2.1,(finite k).2.2.2,
    row_hecke N w (g := g) (s := s) k⟩,full,h,
    ⟨ok,(fun a => ⟨SignedCapacity.changing _ D a,SignedCapacity.mesh_readings _ D K hs a⟩),
      scales_from_history B Q hg hs _,split_read B Q hg hs D _,fun V => ⟨fun hv => reads_unique N w h hv hit,fun eq => eq.symm ▸ hit⟩,
      properties_iff N w hs h m hm (p ∘ q),calibration_iff N w K hg hs h hit⟩,?_⟩
  intro b hb
  apply (historyEquiv N w g s).symm.injective
  obtain ⟨_,_,one⟩ := Fine.fullReadings g s hs
  exact (one _ hb.1).trans (one _ ok).symm
end Common

#print axioms fresh_chart
#print axioms indexed_integral
#print axioms common_view
end
end Foundations.Logic.Survival.ExactWilson.Modular
