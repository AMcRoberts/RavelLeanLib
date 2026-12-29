import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceCompare
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceCenter
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceRefinement

/-! One integral model and one exceptional set for the entire history. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.MultiPrime ATG
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open Foundations.Logic.Survival
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.finiteCosets PointCounts.sheets

variable (A : Surface.Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem intrinsic_readings (M N : Model A) :
    ∃ exc : Finset Place, ∀ v : Site exc,
      fibre M v.val = fibre N v.val ∧
      ∀ j : Fin 3, target M exc (v,j) = target N exc (v,j) := by
  obtain ⟨d,ne,eq⟩ := Compare.same_counts M N
  refine ⟨(finite_divisors d ne).toFinset,?_⟩
  intro v
  let : v.val.val.IsMaximal := v.val.property
  let K := 𝓞 ℚ ⧸ v.val.val
  let : Field K := Ideal.Quotient.field _
  let : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
  let L := FiniteField.Extension K (ringChar K) 2
  have h₁ : count M K = count N K := eq K (outside_nonzero d ne v K)
  have h₂ : count M L = count N L := eq L (outside_nonzero d ne v L)
  have same : fibre M v.val = fibre N v.val := by
    change counts M K = counts N K
    unfold counts
    simp only [Counts.mk.injEq]
    exact ⟨trivial,h₁,h₂⟩
  exact ⟨same,fun j => congrArg (fun C => C.value j) same⟩

theorem surface_history :
    ∃ (M : Model A) (bad : Finset Place), M.Pointed ∧
      (∀ N : Model A, ∃ exc : Finset Place, ∀ v : Site exc,
        fibre M v.val = fibre N v.val ∧
        ∀ j : Fin 3, target M exc (v,j) = target N exc (v,j)) ∧
      (∀ v : Site bad, ∀ (K : Type) [Field K] [Algebra (𝓞 ℚ ⧸ v.val.val) K],
        Smooth (pullback.snd M.π (Spec.map (CommRingCat.ofHom (algebraMap ℤ K))))) ∧
      CompleteSurvival.{0,0} (allDown M bad) ∧
      (∃! _a : Thread (allDown M bad), True) ∧
      ∀ a : Thread (allDown M bad), readings M bad a = target M bad ∧
      ∀ (t : ℕ → GroupAt) (N : ℕ), let K := level t N
        ∃ (x y : ℝ) (g f : sections K) (L : (Stamp 1 bad →₀ ℂ) →ₗ[ℂ] ℂ) (o : ATG.Ordering 1 bad),
          let z := point (origin x y)
          let c := readings M bad a
          Fits K c L (anyOrdering 1 bad) ∧ Fits K c (tensorTable K L) o ∧
          (∀ r : Address K → ℂ, ∃ h : sections K,
            MarkedLaws K c o z h ∧
            (∀ b, ATG.average K (h.val z) (h.property.2.1 z) b = f.val z b) ∧
            (∀ b, h.val z b = sampleSheet K r b ↔
              ATG.average K (sampleSheet K r) (sample_fixed K (simultaneous t N).2.1 r) b = f.val z b) ∧
            ∀ b, ∀ k : K, h.val z (k.val*b) - h.val z b =
              scale ℚ b * (r (addressOf K (k.val*b)) - r (addressOf K b))) ∧
          g.val = extend x y (sheetValueAt K (tensorTable K L) (testValue K) (simultaneous t N).2.1) ∧
          MarkedLaws K c o z g ∧
          (let op := (simultaneous t N).1
           ∃! h : Thread (restrictSlots K M bad op), ∀ n,
            (h.val n).1 = a.val n ∧
            (h.val n).2.val = (window K op n).filter (· ∈ diagonalSheets K) ∧
            ∀ i ∈ window K op n, g.val z (position K i) =
              f.val z (position K i) + signedPart K (h.val n).2.val i) ∧
          (let op := (simultaneous t N).1
           let hc := (simultaneous t N).2.1
           Antitone (commonLevelAt K op) ∧
           (∀ n, IsOpen (commonLevelAt K op n : Set FiniteG) ∧
             IsCompact (commonLevelAt K op n : Set FiniteG)) ∧
           ∀ b : FiniteG, ∀ n ≥ cellIndex K op (DoubleCoset.mk K K b),
             ∀ w : List (Test bad), ∀ u : FrameOrbit ℚ,
               fineMean K op hc n (ATG.actWord K w g) u b = (ATG.actWord K w g).val u b) ∧
          (∀ b, ATG.average K (g.val z) (g.property.2.1 z) b = f.val z b) ∧
          (∀ b, ∀ k : K, g.val z (k.val*b) - g.val z b = scale ℚ b *
            (testValue K (addressOf K (k.val*b)) - testValue K (addressOf K b))) ∧
          (∀ w : List FiniteG, ∑ i, g.val z (endpoint K w i) = ∑ i, f.val z (endpoint K w i)) ∧
          (∀ r ∈ Subgroup.center (Global ℚ), ∀ b : Global ℚ,
            adelic K g (r*b) = Places.multiplierNorm ℚ r * adelic K g b) ∧
          (∃ Φ : Cusp.Ambient ℚ → ℂ, Φ ≠ 0 ∧
            (∀ b : Global ℚ, Φ (QuotientGroup.mk b⁻¹) =
              adelic K g b / Places.multiplierNorm ℚ b) ∧
            ∀ w : List (Test bad), Follows o w →
              let q : Cusp.Ambient ℚ := QuotientGroup.mk ((origin x y, (1 : FiniteG)) : Global ℚ)⁻¹
              ∑ i, Φ ((atEndpoint K w i)⁻¹ • q) = ATG.coefficient c w * Φ q) ∧
          f.val = extend x y (jointValue K (tensorTable K L)) ∧
          f.val z = jointValue K (tensorTable K L) ∧ MarkedLaws K c o z f ∧
          (let op := (simultaneous t N).1
           CompleteSurvival.{0,0} (restrictSlots K M bad op) ∧
           (∀ n, stableImage (restrictSlots K M bad op) n = {X | X.1 = a.val n}) ∧
           ∃ h : Thread (restrictSlots K M bad op),
             (∀ n, (h.val n).1 = a.val n ∧ (h.val n).2.val = window K op n) ∧
             (∀ b : FiniteG, ∃! i : Slot K,
               (∀ n ≥ cellIndex K op (DoubleCoset.mk K K b), i ∈ (h.val n).2.val) ∧
               ∃ k : K, b = position K i * k.val) ∧
             (∃ i j : Slot K, i.1 = j.1 ∧
               (∀ n ≥ cellIndex K op i.1, i ∈ (h.val n).2.val ∧ j ∈ (h.val n).2.val) ∧
               (sampleMatrix K z f g i j).det ≠ 0 ∧
               g.val z (position K i) ≠ g.val z (position K j) ∧
               ∀ w : List FiniteG, ∑ r, (g-f).val z (endpoint K w r) = 0) ∧
             (∀ n, ∀ i ∈ (h.val n).2.val, variation K f z (position K i) = 0) ∧
             ∀ g : analyticSections K, g.val.val z 1 = 1 →
               ∃ i : Slot K, (∀ n ≥ cellIndex K op i.1, i ∈ (h.val n).2.val) ∧
                 variation K g.val z (position K i) ≠ 0) ∧
          f ∉ analyticSections K ∧
          (∀ r ∈ Subgroup.center (Global ℚ), ∀ g : Global ℚ,
            adelic K f (r*g) = Places.multiplierNorm ℚ r * adelic K f g) ∧
          (∃ Φ : Cusp.Ambient ℚ → ℂ, Φ ≠ 0 ∧
            (∀ g : Global ℚ, Φ (QuotientGroup.mk g⁻¹) =
              adelic K f g / Places.multiplierNorm ℚ g) ∧
            (∀ q : Cusp.Ambient ℚ, ∀ v : Site bad,
              ∑ i, Φ ((atEndpoint K [(v,0)] i)⁻¹ • q) = ATG.coefficient c [(v,0)] * Φ q) ∧
            (∀ w : List (Test bad), Follows o w →
              let q : Cusp.Ambient ℚ := QuotientGroup.mk ((origin x y, (1 : FiniteG)) : Global ℚ)⁻¹
              ∑ i, Φ ((atEndpoint K w i)⁻¹ • q) = ATG.coefficient c w * Φ q) ∧
            (∃ j : Site bad → Fin 3, (∀ v, j v ≠ 0) ∧
              CompleteSurvival.{0,0} (restrictShared M bad K j) ∧
              (∀ n, stableImage (restrictShared M bad K j) n = {x | x.1 = a.val n}) ∧
              ∀ h : Thread (restrictShared M bad K j), arithmetic M bad K j h = a ∧
              ∀ n : ℕ, let X := (h.val n).2
                ∃ b : FiniteG,
                  (∀ v : Site bad, coordinates (placeOf v) b =
                    coordinates (placeOf v) (arrival bad K j v (finiteEntry bad K j X v))) ∧
                  ∀ i : Test bad,
                    (sectionHecke K (heckeElement ℚ 1 bad i) f).val z b = c i * f.val z b ∧
                    let q : Cusp.Ambient ℚ := QuotientGroup.mk ((origin x y,b) : Global ℚ)⁻¹
                    ∑ r, Φ ((atEndpoint K [i] r)⁻¹ • q) = ATG.coefficient c [i] * Φ q) ∧
            ∀ q : Cusp.Ambient ℚ, ∃ exc : Finset (Site bad),
              ∀ w : List (Test bad), (∀ v ∈ w.map Prod.fst, v ∉ exc) → Follows o w →
              ∑ i, Φ ((atEndpoint K w i)⁻¹ • q) = ATG.coefficient c w * Φ q) ∧
          (∀ (v : Site bad) (b : FiniteG) (u : List (Test bad)), (∀ i ∈ u, i.1 = v) →
            (ATG.actWord K u f).val z b =
              f.val z (b * (atSite v b)⁻¹) * (ATG.actWord K u f).val z (atSite v b)) ∧
          (∀ delta : Rational ℚ, ∀ k : K,
            f.val (point (archMap ℚ delta * origin x y)) (finiteMap ℚ delta * k.val) = 1) ∧
          (∀ w : List (Test bad), Follows o w →
            (ATG.actWord K w f).val z 1 = (w.map c).prod) ∧
          (∀ (w : List (Test bad)), DistinctPlaces w → ∀ (i : Paths K w)
            (u : List (Test bad)) (v : Site bad), (∀ a ∈ u, a.1 = v) → Follows o (w ++ u) →
            (ATG.actWord K u f).val z (endAt K w i) = (u.map c).prod * f.val z (endAt K w i)) ∧
          (∀ (w : List (Test bad)) (i : Paths K w) (u : List (Test bad)),
            (∀ v ∈ u.map Prod.fst, Unused K v (endAt K w i)) → Follows o u →
            (ATG.actWord K u f).val z (endAt K w i) = (u.map c).prod * f.val z (endAt K w i)) ∧
          (∀ (v : Site bad) (w : List (Test bad)),
            ∃ E : Paths K w ≃ Paths K (offPrime v w) × Paths K (atPrime v w),
              ∀ i, ∀ u : List (Test bad), (∀ a ∈ u, a.1 = v) →
                (ATG.actWord K u f).val z (endAt K w i) =
                  f.val z (endAt K (offPrime v w) (E i).1) *
                    (ATG.actWord K u f).val z (endAt K (atPrime v w) (E i).2)) ∧
          (∀ (w : List (Test bad)) (i : Paths K w) (v : Site bad),
            DistinctPlaces (atPrime v w) → ∀ u : List (Test bad),
            (∀ a ∈ u, a.1 = v) → Follows o (atPrime v w ++ u) →
              (ATG.actWord K u f).val z (endAt K w i) = (u.map c).prod * f.val z (endAt K w i)) ∧
          (∀ (a : FrameOrbit ℚ) (b : FiniteG), ∃ exc : Finset (Site bad),
            (∀ w : List (Test bad), (∀ v ∈ w.map Prod.fst, v ∉ exc) → Follows o w →
              (ATG.actWord K w f).val a b = (w.map c).prod * f.val a b) ∧
            ∀ v ∉ exc, ∀ j : Fin 3, ∀ n : ℕ,
              (((sectionHecke K (heckeElement ℚ 1 bad (v,j)))^n) f).val a b =
                c (v,j)^n * f.val a b) ∧
          ∀ s : Finset (Site bad), CompleteSurvival.{0,0} (down M bad s) ∧
            ∃! h : Thread (down M bad s),
              (∀ n, ∀ v : ↥s, ∀ hv : indexSite bad v.val ≤ n, h.val n v = a.val n ⟨v.val,hv⟩) ∧
              ∀ v : ↥s, ∀ j : Fin 3,
              ∃! a : ℤ, Carries M bad s h v j a ∧
                (a : ℂ) / (fibre M v.val.val).scale = c (v.val,j) ∧
                (∀ n : ℕ, (((sectionHecke K (heckeElement ℚ 1 bad (v.val,j)))^n) f).val z 1 =
                  ((a : ℂ) / (fibre M v.val.val).scale)^n) ∧
                ∀ (w : List (Test bad)) (i : Paths K w), Unused K v.val (endAt K w i) →
                  ∀ n : ℕ, (((sectionHecke K (heckeElement ℚ 1 bad (v.val,j)))^n) f).val z (endAt K w i) =
                    ((a : ℂ) / (fibre M v.val.val).scale)^n * f.val z (endAt K w i) := by
  obtain ⟨M,hM⟩ := pointed_model A
  obtain ⟨bad,good⟩ := smooth_places M
  obtain ⟨fullHistory,uniqueHistory,_⟩ := all_survival M bad
  refine ⟨M,bad,hM,intrinsic_readings A M,good,fullHistory,uniqueHistory,?_⟩
  intro a
  refine ⟨readings_eq M bad a,?_⟩
  intro t N K
  obtain ⟨x,y,xy⟩ := exists_pair
  have compact : IsCompact (K : Set FiniteG) := (simultaneous t N).2.1
  let c := readings M bad a
  have ident : c = target M bad := readings_eq M bad a
  have cent : CentralData K c := by rw [ident]; exact central_data M bad K
  let raw := anyOrdering 1 bad
  obtain ⟨L,fits⟩ := assign_rows K compact (observer_integral t N) raw (ATG.coefficient c)
  obtain ⟨o,ready⟩ := tensor_ordering K c raw L fits
  obtain ⟨f,ext,atMark,laws⟩ :=
    mean_section_of_table K compact c (tensorTable K L) cent o xy ready
  let assemble := fun r => section_of_table K compact c (tensorTable K L) r cent o xy ready
  obtain ⟨g,ge,gm,gl⟩ := assemble (testValue K)
  have mean (r : Address K → ℂ) (h : sections K) (eq : h.val (point (origin x y)) =
      sheetValueAt K (tensorTable K L) r compact) (b : FiniteG) :
      ATG.average K (h.val (point (origin x y))) (h.property.2.1 _) b =
      f.val (point (origin x y)) b := by
    rw [atMark]
    apply mul_left_cancel₀ (sheet_nonzero K b)
    rw [← sheet_average,eq,sheet_totals K compact _ _ _ (step_transport K b),
      sheet_average K _ (joint_level K compact _),average_bi]
    exact fun x k hk => joint_left K compact _ ⟨k,hk⟩ x
  have cov := sheet_center K compact (tensorTable K L) (testValue K) x y g ge
  refine ⟨x,y,g,f,L,o,fits,ready,?_,ge,gl,?_,?_,mean _ g gm,?_,?_,cov,?_,ext,atMark,laws,?_,
    stamp_not_analytic K f x y (simultaneous t N).1 compact _ atMark laws.1,
    full_center K _ x y f ext,?_,
    site_action K c raw L _ f (simultaneous t N).1 fits atMark,?_,follows_action K _ _ _ _ laws,
    endpoint_reading K compact c o _ f _ atMark laws,?_,
    grouped_action K c raw _ f L fits atMark,
    return_reading K compact c raw _ f L fits atMark o laws,?_,?_⟩
  · intro r
    obtain ⟨h,_,eq,ok⟩ := assemble r
    refine ⟨h,ok,mean r h eq,?_,?_⟩
    · intro b
      rw [eq,atMark]
      exact keep_values K compact _ r b
    intro b k
    rw [eq]
    exact sheet_contrast K compact _ r b k
  · intro op
    rw [gm,atMark]
    exact signed_survival K M bad op compact a (tensorTable K L)
  · intro op hc
    exact ⟨common_refines K op,fun n => ⟨common_open K op n,common_compact K op hc n⟩,
      fun b n hn w u => recover_all K op hc b n hn (ATG.actWord K w g) u⟩
  · intro b k
    rw [gm]
    exact sheet_contrast K compact _ _ b k
  · intro w
    rw [gm,atMark]
    exact sheet_totals K compact _ _ _ (history_transport K w)
  · obtain ⟨Φ,live,read⟩ := normalize_reading K g cov gl.2.1
    refine ⟨Φ,live,read,fun w ord => ?_⟩
    intro q
    apply quotient_action K g compact Φ read (origin x y,1) w c
    rw [follows_action K c o _ g gl w ord,gl.1,mul_one]
  · intro op
    obtain ⟨full,stable,h,values⟩ := full_population K op M bad a
    refine ⟨full,stable,h,values,?_,?_,?_,?_⟩
    · intro b
      simp only [(fun n => (values n).2)]
      exact covers K op b
    · have incl : K ≤ Places.integralLevel ℚ :=
        (show K ≤ principalFour from inf_le_left).trans
          (Places.congruenceLevel_le_integral ℚ fourSupport fourDepth)
      obtain ⟨i,j,he,det,ne,kill⟩ := signed_minor K op compact incl (tensorTable K L) _ f g laws.1 atMark gm
      refine ⟨i,j,he,fun n hn => ?_,det,ne,kill⟩
      · rw [(values n).2,in_window,in_window,← he]
        exact ⟨hn,hn⟩
    · exact fun _ i _ => stamp_uniform K compact f _ _ atMark (position K i)
    intro g one
    obtain ⟨i,all,ne⟩ := variation_required K op g x y one
    exact ⟨i,fun n hn => (values n).2.symm ▸ all n hn,ne⟩
  · obtain ⟨Φ,live,read⟩ := ambient_reading K _ x y f ext laws.2.1
    refine ⟨Φ,live,read,quotient_central K f compact Φ read c laws.2.2.2.1,?_,?_,?_⟩
    · intro w ord q
      apply quotient_action K f compact Φ read (origin x y,1) w c
      rw [follows_action K c o _ f laws w ord,laws.1,mul_one]
    · obtain ⟨j,nz,all⟩ := simultaneous_inputs K c raw L _ f (simultaneous t N).1
        compact fits atMark o laws
      obtain ⟨surv,common,stable⟩ := shared_survival M bad K j a
      refine ⟨j,nz,surv,stable,fun h => ⟨common h,?_⟩⟩
      intro n X
      obtain ⟨b,eq⟩ := realize_arrival bad K j X
      refine ⟨b,eq,fun i => ?_⟩
      have hit := all b i.1 (arrival_cell bad K j X b i.1 (eq i.1)) i.2
      refine ⟨hit,?_⟩
      intro q
      apply quotient_action K f compact Φ read (origin x y,b) [i] c
      rw [act_cons,show ATG.actWord K ([] : List (Test bad)) f = f from rfl,
        List.map_singleton,List.prod_singleton]
      exact hit
    intro q
    induction q using QuotientGroup.induction_on with
    | _ g =>
      obtain ⟨exc,ok⟩ := frame_readings K c o (simultaneous t N).1 raw L fits x y f ext
        atMark laws (point (g⁻¹).1) (g⁻¹).2
      refine ⟨exc,fun w away ord => ?_⟩
      simpa only [inv_inv] using quotient_action K f compact Φ read g⁻¹ w c (ok w away ord)
  · intro delta k
    rw [f.property.1]
    have fixed := f.property.2.1 (point (origin x y)) 1 k.val k.property
    rw [one_mul] at fixed
    exact fixed.trans laws.1
  · intro w i u fresh ord
    rw [tensor_action K c raw _ f L fits atMark _ (endpoint_finite K w i) u fresh,
      follows_action K c o _ f laws u ord]
  · intro a b
    obtain ⟨exc,all⟩ := frame_readings K c o (simultaneous t N).1 raw L fits x y f ext atMark laws a b
    refine ⟨exc,all,fun v hv j n => ?_⟩
    have away (r) (hr : r ∈ (List.replicate n (v,j)).map Prod.fst) : r ∉ exc := by
      rw [List.map_replicate] at hr
      rw [(List.mem_replicate.mp hr).2]
      exact hv
    have rep : OnePerPlace (List.replicate n (v,j)) := by
      intro r
      refine ⟨j,fun i hi => ?_⟩
      obtain ⟨h,eq⟩ := List.mem_filter.mp hi
      have e := (List.mem_replicate.mp (List.mem_filter.mp h).1).2
      exact Prod.ext (of_decide_eq_true eq).symm (show i.2 = j from congrArg Prod.snd e)
    simpa only [act_power,List.map_replicate,List.prod_replicate] using
      all _ away (follows_repeated o _ rep)
  intro s
  obtain ⟨h,agree,unique⟩ := all_tables M bad a s
  refine ⟨(table_survival M bad s).1,h,⟨agree,?_⟩,fun h' ok => unique h' ok.1⟩
  intro v j
  obtain ⟨a,⟨res,eq⟩,uniq⟩ := table_reading M bad s h v j
  rw [← ident] at eq uniq
  refine ⟨a,⟨res,eq,?_,?_⟩,fun b hb => uniq b ⟨hb.1,hb.2.1⟩⟩
  · intro n
    rw [eq]
    exact laws.2.2.2.2.1 (v.val,j) n
  intro w i fresh n
  rw [eq]
  exact tensor_power K c raw _ f L fits atMark o laws w i v.val fresh j n

#print axioms intrinsic_readings
#print axioms surface_history
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts
