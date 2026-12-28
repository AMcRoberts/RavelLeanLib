import research.CausalCylinderSlotSmear

namespace NativePisotInterface.Singular.Past.Wilson.Orbit
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open Waiting.ReturnPair.HistorySlots (slotSmear smear_exact)
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {s : ℝ} {d : ℕ} {m o : ℕ → ℕ} {hm : StrictMono m}
    {F : ℕ → ℝ → ℝ} (S : Row g s m o hm F)

def bareLetter (g : GaugeGroup) (a : Letter) : ℂ :=
  if ∃ u, a = plaq u then ((g.n+1:ℕ):ℂ) else 0

def bareToken (g : GaugeGroup) : Token → ℂ
  | .inl (.inl (.plaquette w)) => (∑ u, w u) * ((g.n+1:ℕ):ℂ)
  | _ => 0

theorem bare_product (g : GaugeGroup) (a : Letters d) :
    bareValue g a = ∏ i, bareLetter g (a i) := by
  unfold bareValue
  split
  · next h =>
    obtain ⟨w,rfl⟩ := h
    have e (i) : bareLetter g ((plaq ∘ w) i) = ((g.n+1:ℕ):ℂ) := if_pos ⟨w i,rfl⟩
    simp only [e,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  next h =>
    have miss : ¬ ∀ i, ∃ u, a i = plaq u := by
      intro all
      choose w hit using all
      exact h ⟨w,funext hit⟩
    obtain ⟨i,none⟩ := not_forall.mp miss
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (show bareLetter g (a i) = 0 from if_neg none)).symm

theorem linear_token (g : GaugeGroup) (v : Token) :
    ∑ a : Letter, coeff (center v) a * bareLetter g a = bareToken g v := by
  rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_option]
  rcases v with ((w|c)|c)
  · cases w <;> simp [center,bareLetter,plaq,coeff,traceCoefficient,bareToken,Finset.sum_mul]
  · simp [center,bareLetter,plaq,coeff,bareToken]
  · simp [center,bareLetter,plaq,coeff,bareToken]

theorem resolved_product (g : GaugeGroup) (v : Fin d → Token) :
    ∑ a, Bands.weight (center ∘ v) a * bareValue g a = ∏ i, bareToken g (v i) := by
  simp_rw [← linear_token, Fintype.prod_sum,bare_product,Bands.weight,Finset.prod_mul_distrib]
  rfl

def scaledSlot (v : Token) :=
  coeff (center v) none ≠ 0 ∨ coeff (center v) (some none) ≠ 0

theorem slot_support {v : Fin d → Token} {a : Letters d}
    (nz : Bands.weight (center ∘ v) a ≠ 0) (j : Fin d) :
    (∃ u, a j = plaq u) ∨ (scaledSlot (v j) ∧ promote (a j) = none) := by
  have h : coeff (center (v j)) (a j) ≠ 0 := fun zero =>
    nz (Finset.prod_eq_zero (Finset.mem_univ j) zero)
  have safe := safe_support _ _ nz j
  rcases e : a j with _|(_|(_|u))
  · exact Or.inr ⟨Or.inl (e ▸ h),rfl⟩
  · exact Or.inr ⟨Or.inr (e ▸ h),rfl⟩
  · exact False.elim (safe (by rw [e];rfl))
  · exact Or.inl ⟨u,rfl⟩

/-- At each tested configuration a different axis can isolate the scaled slot. -/
def geometricallySeparated (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d) : Prop :=
  ∀ i, scaledSlot (v i) →
    (∀ j ≠ i, ¬ scaledSlot (v j)) ∧
    ∀ p : ℕ, (∀ x ∈ tsupport t, ∀ j l, x j l ∈ Set.Ioo (-((p:ℝ)+1)) ((p:ℝ)+1)) →
      ∀ x ∈ tsupport t, ∃ r : ℝ, 0 < r ∧ ∃ l, HalfArc i p r (along l x)

theorem located {v : Fin d → Token} {t : WilsonFamily.SeparatedTest d}
    (geo : geometricallySeparated v t) : LocalWord g s (center ∘ v) t := by
  intro a nz
  by_cases plain : ∀ i, ∃ u, a i = plaq u
  · choose f hit using plain
    exact Or.inl ⟨f,funext hit⟩
  obtain ⟨i,missing⟩ := not_forall.mp plain
  obtain ⟨scale,mark⟩ := (slot_support nz i).resolve_left missing
  obtain ⟨single,arc⟩ := geo i scale
  have one : SingleScale (promote ∘ a) i := by
    refine ⟨Or.inl mark,fun j ne => ?_⟩
    obtain ⟨u,eq⟩ := (slot_support nz j).resolve_right fun h => single j ne h.1
    exact ⟨u,by rw [Function.comp_apply,eq];rfl⟩
  right
  intro p hp
  refine ⟨1,fun _ => t,fun _ => by simp,fun _ => ⟨hp,i,one,Or.inl ?_⟩⟩
  intro x mem
  obtain ⟨r,rp,l,cut⟩ := arc p ((box_iff g s t p).mp hp) x mem
  exact ⟨r,rp,l,Or.inr mark,cut⟩

#print axioms resolved_product
#print axioms located

include S in
theorem mixed_orders (hg : g.IsSimple) (hs : 0 < s) (v : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) (geo : geometricallySeparated v t) :
    let W := meshModel g s m hm
    (∀ᶠ l in atTop, W.suitable (o l) t) ∧
    ∃ row : ℕ → ℂ,
      (∀ p, W.suitable p t → ∀ J : ℕ → Type, ∀ inst : ∀ N, Fintype (J N),
        ∀ e : ∀ N, J N ≃ Fin d,
          Tendsto (fun N => @slotSmear g W N p d (J N) (inst N) (e N) v t) atTop (𝓝 (row p))) ∧
      Tendsto (fun l => row (o l)) atTop (𝓝 ((∏ i, bareToken g (v i)) * ∫ x, t x)) := by
  obtain ⟨⟨_,fit,row,mesh,outer⟩,law⟩ := local_word S hg hs (center ∘ v) (located geo)
  rw [law,resolved_product] at outer
  refine ⟨fit,row,?_,outer⟩
  intro p hp J inst e
  exact (mesh p hp).congr fun N => (smear_exact (meshModel g s m hm) N p (e N) v t).symm

theorem scaled_disjoint {v : Token} (h : scaledSlot v) (u : Directions) :
    coeff (center v) (plaq u) = 0 := by
  rcases v with ((w|c)|c)
  · cases w with
    | plaquette w => simp [scaledSlot,center,coeff] at h
    | trace c => rfl
    | zeroInDegree n => rfl
  · rfl
  · rfl

/-- Every fixed volume has the same zero row, before any mesh has been selected. -/
theorem full_mixed_mesh (hg : g.IsSimple) (hs : 0 < s) (v : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) (geo : geometricallySeparated v t)
    (i : Fin d) (hit : scaledSlot (v i)) (p : ℕ) (hp : (family g s).suitable p t) :
    Tendsto (fun N => (lattice g s).smear N p v t) atTop (𝓝 0) := by
  have term (a : Letters d) :
      Tendsto (fun N => Bands.weight (center ∘ v) a * full g s (basis ∘ a) t N p)
        atTop (𝓝 0) := by
    by_cases nz : Bands.weight (center ∘ v) a = 0
    · simp only [nz,zero_mul]
      exact tendsto_const_nhds
    have no : ¬ ∃ f : Fin d → Directions, a = plaq ∘ f := by
      rintro ⟨f,rfl⟩
      exact nz (Finset.prod_eq_zero (Finset.mem_univ i) (scaled_disjoint hit (f i)))
    have pieces := (located (g := g) (s := s) geo a nz).resolve_left no
    simpa only [mul_zero] using (pieces_mesh hg hs pieces hp).const_mul (Bands.weight (center ∘ v) a)
  have all := tendsto_finsetSum Finset.univ (fun a _ => term a)
  rw [Finset.sum_const_zero] at all
  exact all.congr fun N => (expand_full (g := g) hs (center ∘ v) t N p).symm

theorem mixed_zero (hg : g.IsSimple) (hs : 0 < s) (hm : StrictMono m) (ho : StrictMono o)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d) (geo : geometricallySeparated v t)
    (i : Fin d) (hit : scaledSlot (v i)) :
    (∀ᶠ l in atTop, (meshModel g s m hm).suitable (o l) t) ∧
      ∃ row : ℕ → ℂ, row = 0 ∧
        (∀ p, (meshModel g s m hm).suitable p t →
          Tendsto (fun N => (meshModel g s m hm).smear N p v t) atTop (𝓝 (row p))) ∧
        Tendsto (fun l => row (o l)) atTop (𝓝 0) := by
  refine ⟨?_,0,rfl,fun p hp => (full_mixed_mesh hg hs v t geo i hit p hp).comp hm.tendsto_atTop,
    tendsto_const_nhds⟩
  filter_upwards [Bands.box_eventually (Bands.probe t) ho] with l h
  exact (box_iff g s t (o l)).mpr h

#print axioms full_mixed_mesh

include S in
theorem orientation_orders (hg : g.IsSimple) (hs : 0 < s)
    (w : Fin d → Directions → ℂ) (t : WilsonFamily.SeparatedTest d) :
    let v : Fin d → Token := fun i => .inl (.inl (.plaquette (w i)))
    (∀ᶠ l in atTop, (meshModel g s m hm).suitable (o l) t) ∧
    ∃ row : ℕ → ℂ, (∀ p, (meshModel g s m hm).suitable p t →
      Tendsto (fun j => (meshModel g s m hm).smear j p v t) atTop (𝓝 (row p))) ∧
      Tendsto (fun l => row (o l)) atTop (𝓝 ((∏ i, ((∑ u, w i u) * ((g.n+1:ℕ):ℂ))) * ∫ x, t x)) := by
  intro v
  have geo : geometricallySeparated v t := by
    intro i h
    simp [v,scaledSlot,center,coeff] at h
  obtain ⟨⟨_,fit,row,mesh,outer⟩,law⟩ := local_word S hg hs (center ∘ v) (located geo)
  rw [law,resolved_product] at outer
  exact ⟨fit,row,mesh,outer⟩

#print axioms mixed_orders
#print axioms mixed_zero
#print axioms orientation_orders
end
end NativePisotInterface.Singular.Past.Wilson.Orbit
