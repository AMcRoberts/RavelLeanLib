/- Ravel Project, various models
The continuous phase map for Dan Rust and Claude's Theorem B.
Use a minimal compact marked extension and the residue count. -/
import Foundations.Substitutions.AdelicSadic.Separation
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Matrix Subst Filter Topology MeasureTheory
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat
local notation "Seq" => ℤ → Fin d
local notation "T" => Tracks F
local notation "G" => ctx.GroupSpace
abbrev ShiftSpace (F : Family d) (σ : ℕ → F.ι) := ↥(SadicSubshift F σ)
variable (σ : ℕ → F.ι)
local notation "X" => ShiftSpace F σ

instance shift_compact : CompactSpace (ShiftSpace F σ) :=
  isCompact_iff_compactSpace.mp (shift_closed σ).isCompact
instance symbolMeasurable : MeasurableSpace (ShiftSpace F σ) := borel _
instance symbolBorel : BorelSpace (ShiftSpace F σ) := ⟨rfl⟩

def iterateShift (i : ℤ) (w : X) : X := ⟨fun t => w.val (t+i),shift_at _ _ w.property i⟩

theorem shift_cont (i : ℤ) : Continuous (iterateShift σ i) :=
  by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    apply continuous_pi
    intro t
    exact (continuous_apply (t+i)).comp (continuous_subtype_val (p := fun x => x ∈ SadicSubshift F σ))

include ctx in
theorem shift_dense (w : X) : DenseRange (fun i => iterateShift σ i w) := by
  intro y
  have matchAt (n : ℕ) : ∃ i : ℤ, ∀ t : ℤ, -(n:ℤ) ≤ t → t ≤ n →
      w.val (t+i) = y.val t := by
    obtain ⟨L,hL⟩ := ctx.subshift_minimal σ (y.property (-(n:ℤ)) (2*n+1))
    obtain ⟨k,hk,e⟩ := List.infix_iff_getElem?.mp (hL w.val w.property 0)
    simp only [List.length_ofFn] at hk
    refine ⟨(n:ℤ)+k,fun t h g => ?_⟩
    have z := e (t+n).toNat (by simp only [List.length_ofFn]; omega)
    rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn]; omega),
       Option.some.injEq,List.getElem_ofFn,List.getElem_ofFn] at z
    simpa only [show (0:ℤ)+(((t+n).toNat+k:ℕ):ℤ) = t+(n+k:ℤ) by omega,
      show -(n:ℤ)+((t+n).toNat:ℤ) = t by omega] using z
  choose k hk using matchAt
  refine mem_closure_of_tendsto (x := y) (f := fun n => iterateShift σ (k n) w) (b := atTop)
    ?_ (Eventually.of_forall fun n => ⟨k n,rfl⟩)
  rw [tendsto_subtype_rng,tendsto_pi_nhds]
  intro t
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop t.natAbs] with n hn
  exact (hk n t (by omega) (by omega)).symm

theorem factor_exists (hd : 2 ≤ d) (j : Fin d) :
    ∃ f : (X) → (G), Continuous f ∧ Function.Surjective f ∧
      (∀ w i, f (iterateShift σ i w) = ctx.orbit j i (f w)) ∧
      (∀ w, ctx.reads σ j (f w) w.val) ∧
      ∃ r : (X) → (E), Continuous r ∧ (∀ w, ctx.project (r w) = f w) ∧
        ∀ w, ctx.Codes σ w.val (fun t => r (iterateShift σ t w)) := by
  obtain ⟨S,hs⟩ := ctx.minimal_exists σ
  have compact : CompactSpace S := isCompact_iff_compactSpace.mp
    ((ctx.allowed_compact σ).of_isClosed_subset hs.1.2.2.1 hs.1.1)
  let word : S → (X) := fun w => ⟨w.val.1,(hs.1.1 w.property).1⟩
  have cont : Continuous word := Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
  have inj : Function.Injective word := fun x y e =>
    Subtype.ext (ctx.same_word hd hs x.property y.property (congrArg Subtype.val e))
  obtain ⟨x,hx⟩ := hs.1.2.1
  let p : S := ⟨x,hx⟩
  let go (i : ℤ) (w : S) : S := ⟨move i w.val,hs.1.2.2.2 i w.val w.property⟩
  have onto : Function.Surjective word := by
    intro w
    exact closure_minimal (show Set.range (fun i => iterateShift σ i (word p)) ⊆ Set.range word by
      rintro _ ⟨i,rfl⟩; exact ⟨go i p,rfl⟩) (isCompact_range cont).isClosed (ctx.shift_dense σ _ w)
  let e := Equiv.ofBijective word ⟨inj,onto⟩
  let u := e.symm
  have inv (w : X) : word (u w) = w := e.apply_symm_apply w
  have uc : Continuous u := (Continuous.homeoOfEquivCompactToT2 (f := e) cont).symm.continuous
  let f : (X) → (G) := fun w => ctx.project ((u w).val.2 0)
  have fc : Continuous f := ctx.project_cont.comp
    ((continuous_apply 0).comp (continuous_snd.comp (continuous_subtype_val.comp uc)))
  have path (w : X) : ctx.Codes σ w.val (u w).val.2 := by
    have t := (hs.1.1 (u w).property).2.1
    rwa [show (u w).val.1 = w.val from congrArg Subtype.val (inv w)] at t
  have eq (w : X) (i : ℤ) : f (iterateShift σ i w) = ctx.orbit j i (f w) := by
    have h : u (iterateShift σ i w) = go i (u w) := by
      apply inj
      rw [inv]
      exact congrArg (iterateShift σ i) (inv w).symm
    unfold f
    rw [h]
    change ctx.project ((u w).val.2 (0+i)) = _
    rw [zero_add]
    exact ctx.project_steps σ w.val j (path w) i
  let r : (X) → (E) := fun w => (u w).val.2 0
  have path' (w : X) : ctx.Codes σ w.val (fun t => r (iterateShift σ t w)) := by
    have t : (fun i => r (iterateShift σ i w)) = (u w).val.2 := by
      funext i
      have h : u (iterateShift σ i w) = go i (u w) := by
        apply inj
        rw [inv]
        exact congrArg (iterateShift σ i) (inv w).symm
      unfold r
      rw [h]
      change (u w).val.2 (0+i) = _
      rw [zero_add]
    rw [t]
    exact path w
  refine ⟨f,fc,?_,eq,fun w t => ⟨_,(path w t).1,ctx.project_steps σ w.val j (path w) t⟩,
    r,(continuous_apply 0).comp (continuous_snd.comp (continuous_subtype_val.comp uc)),
    fun _ => rfl,path'⟩
  intro g
  exact closure_minimal (show Set.range (fun t => ctx.orbit j t (f (word p))) ⊆ Set.range f by
    rintro _ ⟨t,rfl⟩; exact ⟨_,eq _ t⟩) (isCompact_range fc).isClosed (ctx.orbit_dense j _ g)

def codingMap (hd : 2 ≤ d) (j : Fin d) := (ctx.factor_exists σ hd j).choose
theorem coding_cont (hd : 2 ≤ d) (j : Fin d) : Continuous (ctx.codingMap σ hd j) :=
  (ctx.factor_exists σ hd j).choose_spec.1
theorem coding_onto (hd : 2 ≤ d) (j : Fin d) : Function.Surjective (ctx.codingMap σ hd j) :=
  (ctx.factor_exists σ hd j).choose_spec.2.1
theorem coding_equiv (hd : 2 ≤ d) (j : Fin d) (w : X) (t : ℤ) :
    ctx.codingMap σ hd j (iterateShift σ t w) = ctx.orbit j t (ctx.codingMap σ hd j w) :=
  (ctx.factor_exists σ hd j).choose_spec.2.2.1 w t
theorem coding_reads (hd : 2 ≤ d) (j : Fin d) (w : X) :
    ctx.reads σ j (ctx.codingMap σ hd j w) w.val :=
  (ctx.factor_exists σ hd j).choose_spec.2.2.2.1 w
theorem coding_lift (hd : 2 ≤ d) (j : Fin d) :
    ∃ r : (X) → (E), Continuous r ∧ (∀ w, ctx.project (r w) = ctx.codingMap σ hd j w) ∧
      ∀ w, ctx.Codes σ w.val (fun t => r (iterateShift σ t w)) :=
  (ctx.factor_exists σ hd j).choose_spec.2.2.2.2

theorem coding_singleton (hd : 2 ≤ d) (hv : ctx.v = F.ell) (j : Fin d) :
    ∀ᵐ g ∂ctx.haar, ∃! w, ctx.codingMap σ hd j w = g := by
  filter_upwards [ctx.orbit_clear hd hv σ j] with g hg
  obtain ⟨w,rfl⟩ := ctx.coding_onto σ hd j g
  refine ⟨w,rfl,?_⟩
  intro v h
  have q := ctx.coding_reads σ hd j v
  rw [h] at q
  exact Subtype.ext (funext fun t => hg t _ _ (q t) (ctx.coding_reads σ hd j w t))
end
end PisotSpec.AdelicSadic.SadicGeomContext
