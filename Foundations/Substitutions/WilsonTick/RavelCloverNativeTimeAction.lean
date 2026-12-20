import Foundations.Substitutions.WilsonTick.RavelCloverNativeSpaceTime

/-! # Commuting translations on the closed span of all placed trace vectors

Time is continuous. Spatial origin changes range over the additive group
of the supplied common grid charts. No extra spectral price is assumed.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

namespace CrossTime
open Repoint
variable {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ} {A : History.Family g slope}
  {S : Row g slope m o hm F} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}
  {C : Record (allWords D A) W S row base rows}

open RealTime

variable (P : Action D A C)

def placed (a : Γ) : TraceSpace S.spectrum →ₗᵢ[ℂ] Space C.law :=
  (hull C.law).subtypeₗᵢ.comp (atOrigin P a)

def listVec (i : ℕ) := placed P (D.index i).1 (probe P.E.cut (D.index i).2)

def sectorSpace : Submodule ℂ (Space C.law) :=
  (LinearMap.range (Finsupp.linearCombination ℂ (listVec P))).topologicalClosure

instance : CompleteSpace (sectorSpace P) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem located (a : Γ) (x : TraceSpace S.spectrum) :
    placed P a x ∈ sectorSpace P := by
  refine (integer_dense P.E.hn P.E.cut).induction_on
    (p := fun z => placed P a z ∈ sectorSpace P) x
    ((Submodule.isClosed_topologicalClosure _).preimage (placed P a).continuous) ?_
  intro f
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  apply (sectorSpace P).sum_mem
  intro i _
  apply (sectorSpace P).smul_mem
  apply Submodule.le_topologicalClosure
  refine ⟨Finsupp.single (D.index.symm (a,i)) 1,?_⟩
  simp [Finsupp.linearCombination_single,listVec]

def includeAt (a : Γ) : TraceSpace S.spectrum →ₗᵢ[ℂ] sectorSpace P where
  toFun x := ⟨placed P a x,located P a x⟩
  map_add' x y := Subtype.ext (map_add _ x y)
  map_smul' z x := Subtype.ext (map_smul _ z x)
  norm_map' x := (placed P a).norm_map x

def points (i : ℕ) := includeAt P (D.index i).1 (probe P.E.cut (D.index i).2)

theorem points_dense : DenseRange (Finsupp.linearCombination ℂ (points P)) := by
  let R := LinearMap.range (Finsupp.linearCombination ℂ (listVec P))
  have sub : (R : Set (Space C.law)) ⊆ (sectorSpace P : Set (Space C.law)) := R.le_topologicalClosure
  have d := (denseRange_inclusion_iff sub).mpr (show (sectorSpace P : Set (Space C.law)) ⊆
    closure (R : Set (Space C.law)) from subset_rfl)
  change Dense (LinearMap.range (Finsupp.linearCombination ℂ (points P)) : Set (sectorSpace P))
  refine Dense.mono ?_ d
  rintro _ ⟨⟨y,x,hx⟩,rfl⟩
  refine ⟨x,Subtype.ext ?_⟩
  change (sectorSpace P).subtype (Finsupp.linearCombination ℂ (points P) x) = y
  rw [← LinearMap.comp_apply,← Finsupp.linearCombination_linear_comp]
  exact hx

private theorem carry {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (U : X →ₗᵢ[ℂ] Y)
    (f : ℕ → X) (a : ℕ →₀ ℂ) :
    U (Finsupp.linearCombination ℂ f a) = ∑ i ∈ a.support, a i • U (f i) := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]

theorem ext_on_points (U V : sectorSpace P →ₗᵢ[ℂ] sectorSpace P)
    (eq : ∀ i, U (points P i) = V (points P i)) (x : sectorSpace P) : U x = V x := by
  refine (points_dense P).induction_on (p := fun z => U z = V z) x
    (isClosed_eq U.continuous V.continuous) ?_
  intro f
  exact (carry U _ _).trans ((Finset.sum_congr rfl fun j _ =>
    congrArg (fun x => f j • x) (eq j)).trans (carry V _ _).symm)

theorem common_inner (hs : 0 < slope) (a b c : Γ) (v : ℝ) (x y : TraceSpace S.spectrum) :
    ⟪includeAt P (a+c) (act v x),includeAt P (b+c) (act v y)⟫_ℂ =
      ⟪includeAt P a x,includeAt P b y⟫_ℂ := by
  have e := (P.V c).inner_map_map (P.V a (embed_time D A C P.E (act v x)))
    (P.V b (embed_time D A C P.E (act v y)))
  rw [P.composition,P.composition] at e
  exact e.trans (covariance hs P a b x y v)

set_option maxHeartbeats 500000 in
theorem lift_step (hs : 0 < slope) (c : Γ) (v : ℝ) :
    ∃ U : sectorSpace P →ₗᵢ[ℂ] sectorSpace P,
      ∀ a x, U (includeAt P a x) = includeAt P (a+c) (act v x) := by
  let f := fun i => includeAt P ((D.index i).1+c)
    (act v (probe P.E.cut (D.index i).2))
  obtain ⟨U,rule⟩ := from_gram (points P) f (points_dense P)
    (fun i j => common_inner P hs (D.index i).1 (D.index j).1 c v
      (probe P.E.cut (D.index i).2) (probe P.E.cut (D.index j).2))
  refine ⟨U,?_⟩
  intro a x
  have e (j) : U (includeAt P a (probe P.E.cut j)) =
      includeAt P (a+c) (unitary S.spectrum v (probe P.E.cut j)) := by
    have h := rule (D.index.symm (a,j))
    simp only [points,f,Equiv.apply_symm_apply] at h
    exact h
  refine (integer_dense P.E.hn P.E.cut).induction_on
    (p := fun z => U (includeAt P a z) = includeAt P (a+c) (unitary S.spectrum v z)) x
    (isClosed_eq (U.continuous.comp (includeAt P a).continuous)
      ((includeAt P (a+c)).continuous.comp (unitary S.spectrum v).continuous)) ?_
  intro g
  exact (carry (U.comp (includeAt P a)) _ _).trans ((Finset.sum_congr rfl fun j _ =>
    congrArg (fun x => g j • x) (e j)).trans
    (carry ((includeAt P (a+c)).comp (unitary S.spectrum v).toLinearIsometry) _ _).symm)

structure Translation where
  op : Γ → ℝ → (sectorSpace P ≃ₗᵢ[ℂ] sectorSpace P)
  placed : ∀ c v a x, op c v (includeAt P a x) = includeAt P (a+c) (act v x)
  zero : ∀ x, op 0 0 x = x
  add : ∀ c d v w x, op d w (op c v x) = op (c+d) (v+w) x
  strong : ∀ c x, Continuous fun v => op c v x

theorem translations (hs : 0 < slope) : Nonempty (Translation P) := by
  choose V rule using lift_step P hs
  have zero (x) : V 0 0 x = x := by
    apply ext_on_points P (V 0 0) LinearIsometry.id
    intro i
    rw [points,rule,add_zero,identity]
    rfl
  have add (a b : Γ) (t u : ℝ) (x) : V b u (V a t x) = V (a+b) (t+u) x := by
    apply ext_on_points P ((V b u).comp (V a t)) (V (a+b) (t+u))
    intro i
    change V b u (V a t (points P i)) = _
    rw [points,rule,rule,rule,add_assoc,← composition,add_comm u t]
  let U := fun a t => LinearIsometryEquiv.ofSurjective (V a t)
    (fun x => ⟨V (-a) (-t) x,by
      exact (add (-a) a (-t) t x).trans (by rw [neg_add_cancel,neg_add_cancel,zero])⟩)
  refine ⟨U,rule,zero,add,?_⟩
  intro c x
  have cont : Continuous (fun z : sectorSpace P × ℝ => V c z.2 z.1) := by
    apply continuous_prod_of_dense_continuous_lipschitzWith _ 1 (points_dense P)
    · rintro _ ⟨f,rfl⟩
      have e (t : ℝ) : V c t (Finsupp.linearCombination ℂ (points P) f) =
          ∑ i ∈ f.support, f i • includeAt P ((D.index i).1+c)
            (act t (probe P.E.cut (D.index i).2)) :=
        (carry (V c t) _ _).trans (Finset.sum_congr rfl fun i _ =>
          congrArg (fun x => f i • x) (rule c t (D.index i).1 (probe P.E.cut (D.index i).2)))
      refine Continuous.congr ?_ (fun v => (e v).symm)
      apply continuous_finsetSum
      intro i _
      exact (continuous_const (y := f i)).smul ((includeAt P ((D.index i).1+c)).continuous.comp
        (RealTime.strong (probe P.E.cut (D.index i).2)))
    exact fun v => (V c v).isometry.lipschitz
  exact cont.comp (continuous_const.prodMk continuous_id')

theorem commute (Q : Translation P) (c : Γ) (v : ℝ) (x : sectorSpace P) :
    Q.op c 0 (Q.op 0 v x) = Q.op 0 v (Q.op c 0 x) := by
  rw [Q.add,Q.add,zero_add,add_zero,zero_add,add_zero]

theorem translated_origin (Q : Translation P) (a c : Γ) (x : TraceSpace S.spectrum) :
    (Q.op c 0 (includeAt P a x) : Space C.law) = (P.V c (atOrigin P a x) : Space C.law) := by
  rw [Q.placed,identity]
  exact congrArg Subtype.val (P.composition a c (embed_time D A C P.E x)).symm

end CrossTime
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime.translations
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime.commute

