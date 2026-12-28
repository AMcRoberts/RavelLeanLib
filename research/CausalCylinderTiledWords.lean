import Foundations.Substitutions.Dynamics.CoreTheorems
import research.CausalCylinderAssembly
import research.CausalCylinderPaths

namespace NativePisotInterface.Singular.Past.Wilson.TiledWords
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {s : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g s m o hm F} {A : History.Family g s}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  (C : Record A W S row base rows)

abbrev Word := Σ n : ℕ, Fin n → ℕ
def read (ν : History.Law) (w : Word) := physicalWord w.2 ν
def finiteLaw (A : History.Family g s) (m : ℕ → ℕ) (p j : ℕ) :=
  History.actual (sourceWords A) (m j) p

include C in
theorem mesh_one (p : ℕ) (a : Word) :
    Tendsto (fun j => read (finiteLaw A m p j) a) atTop (𝓝 (read (base p) a)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (C.built.original.mesh p)
    (BoundedContinuousFunction.mkOfCompact (⟨rawProduct a.2,raw_cont a.2⟩ : C(History.Cube,ℝ)))

include C in
theorem mesh_all (p : ℕ) :
    TendstoUniformly (fun j => read (finiteLaw A m p j)) (read (base p)) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε ep
  obtain ⟨k,M,tail⟩ := short_list (half_pos ep)
  have fixed : ∀ᶠ j in atTop, ∀ n ∈ Finset.range k, ∀ a : Fin n → Fin M,
      dist (read (base p) ⟨n,fun i => (a i).val⟩)
        (read (finiteLaw A m p j) ⟨n,fun i => (a i).val⟩) < ε := by
    apply (eventually_all_finset _).mpr
    intro n _
    apply eventually_all.mpr
    intro a
    exact ((mesh_one C p ⟨n,fun i => (a i).val⟩).eventually
      (Metric.ball_mem_nhds _ ep)).mono fun _ h => (dist_comm _ _).trans_lt h
  have grow := hm.tendsto_atTop.eventually_gt_atTop 0
  filter_upwards [fixed,grow] with j ready large
  rintro ⟨n,a⟩
  by_cases small : n < k ∧ ∀ i, a i < M
  · exact ready n (Finset.mem_range.mpr small.1) (fun i => ⟨a i,small.2 i⟩)
  have b : ‖read (base p) ⟨n,a⟩‖ ≤ ε/2 := by
    apply le_of_tendsto (mesh_one C p ⟨n,a⟩).norm
    exact grow.mono fun j h => (tail n a small (sourceWords A) h p).le
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add_of_le_of_lt b
    (tail n a small (sourceWords A) large p)).trans_eq (add_halves ε))

theorem volume_all :
    TendstoUniformly (fun k => read (base (o k))) (read C.physical) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε ep
  filter_upwards [eventually_curry_iff.mp (uniform_physical_words C _ (half_pos ep))] with k h a
  rw [dist_comm]
  refine lt_of_le_of_lt (le_of_tendsto ((mesh_one C (o k) a).dist tendsto_const_nhds) ?_)
    (half_lt_self ep)
  exact h.mono fun j hj => (hj a.1 a.2).le

#print axioms mesh_all
#print axioms volume_all
open PisotSpec PisotSpec.Subst Waiting.ReturnPair

open ResetBranching TileChains
variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

def column (U : Finset (Tile n)) (c : Tile n → ℤ) (ν : History.Law)
    (a : Tile n → Word) : ℝ := ∑ P ∈ U, (c P : ℝ) * read ν (a P)

private theorem column_eq {U : Finset (Tile n)} {P Q : Tile n} (size : U.card = 2)
    (left : P ∈ U) (right : Q ∈ U) {c : Tile n → ℤ} (l : c P = 1) (r : c Q = -1)
    (ν : History.Law) (a : Tile n → Word) :
    column U c ν a = read ν (a P) - read ν (a Q) := by
  have ne : P ≠ Q := fun eq => by subst Q; omega
  have pair : ({P,Q} : Finset (Tile n)) = U :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset left (Finset.singleton_subset_iff.mpr right)) (by simp [size,ne])
  unfold column
  rw [← pair, Finset.sum_pair ne,l,r]
  simp [sub_eq_add_neg]

private theorem column_limit {U : Finset (Tile n)} {P Q : Tile n} (size : U.card = 2)
    (left : P ∈ U) (right : Q ∈ U) {c : ℕ → Tile n → ℤ}
    (sign : ∀ᶠ j in atTop, c j P = 1 ∧ c j Q = -1)
    {ν : ℕ → History.Law} {μ : History.Law}
    (lim : TendstoUniformly (fun j => read (ν j)) (read μ) atTop) :
    TendstoUniformly (fun j => column U (c j) (ν j))
      (fun a => read μ (a P) - read μ (a Q)) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hp
  filter_upwards [Metric.tendstoUniformly_iff.mp lim _ (half_pos hp),sign] with j hj h a
  rw [column_eq size left right h.1 h.2,dist_eq_norm,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add
    (show ‖read μ (a P) - read (ν j) (a P)‖ < ε/2 by rw [← dist_eq_norm]; exact hj _)
    (show ‖read μ (a Q) - read (ν j) (a Q)‖ < ε/2 by rw [← dist_eq_norm]; exact hj _)).trans_eq
    (add_halves ε))

def PersistentColumns (σ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ) (x y : Fin n)
    (i : ℕ) (fit : UV.Recut.radius i ≤ traceRadius) : Prop :=
    ∃ N L T, (∀ H ≥ N, CriticalCarrier.Tiled σ β ℓ
      (netSheet x y C.law i fit H) L T) ∧
      ∀ d R, Below σ d T R →
        ∃ j B lo hi U, Below σ j R B ∧ lft ℓ B ≤ lo ∧ hi ≤ rgt ℓ B ∧
          ResetBranching.Family σ β ℓ (fun a b => a = b) lo hi U ∧ U.card = 2 ∧
          (∀ r t, β^r * lo ≤ t → t < β^r * hi →
            (cfg σ ℓ U r t).card = 2 ∧
            ((CriticalCarrier.columnMatrix σ ℓ U r t).map (Int.castRingHom ℚ)).rank = 2) ∧
          ∃ P ∈ U, ∃ Q ∈ U,
            let c := fun H => coef (infl σ (L+d+j) (netSheet x y C.law i fit H))
            (∀ H ≥ N, c H P = 1 ∧ c H Q = -1) ∧
            (∀ H : ℕ → ℕ, Tendsto H atTop atTop → ∀ p, TendstoUniformly (fun b => column U (c (H b)) (finiteLaw A m p b))
              (column U (c N) (base p)) atTop) ∧
            ∀ H : ℕ → ℕ, Tendsto H atTop atTop → TendstoUniformly (fun b => column U (c (H b)) (base (o b)))
              (column U (c N) C.physical) atTop

/-- The same descendant clears every horizon, and every later refinement
of that descendant stays clear. -/
def ClearedColumns (σ : Subst n) (ℓ : Fin n → ℝ) (x y : Fin n)
    (i : ℕ) (fit : UV.Recut.radius i ≤ traceRadius) : Prop :=
  ∀ L T, ∃ d R, Below σ d T R ∧
    ∀ H r B, Below σ r R B →
      Cleared ℓ (infl σ (L+d+r) (netSheet x y C.law i fit H)) (lft ℓ B) (rgt ℓ B)

private theorem clear_all (len : σ.LengthVec β ℓ) (ex : 1 < β) (x y : Fin n)
    (i : ℕ) (fit : UV.Recut.radius i ≤ traceRadius)
    (slow : ∀ H, TileChains.Slow σ ℓ (netSheet x y C.law i fit H)) :
    ClearedColumns C σ ℓ x y i fit := by
  intro L T
  obtain ⟨N,patch⟩ := stable_patch len ex x y C.law i fit L T
  have finite (b : ℕ) : ∃ d R, Below σ d T R ∧ ∀ H ≤ b,
      Cleared ℓ (infl σ (L+d) (netSheet x y C.law i fit H)) (lft ℓ R) (rgt ℓ R) := by
    induction b with
    | zero =>
      obtain ⟨d,R,below,cl⟩ := slow 0 L T
      refine ⟨d,R,below,fun H h => ?_⟩
      rw [Nat.eq_zero_of_le_zero h]
      exact cl
    | succ b ih =>
      obtain ⟨d,R,below,prev⟩ := ih
      obtain ⟨j,B,next,cl⟩ := slow (b+1) (L+d) R
      refine ⟨d+j,B,below_trans below next,fun H h => ?_⟩
      rw [← Nat.add_assoc]
      rcases h.lt_or_eq with lt|eq
      · have inside := below_inside len next
        exact ((prev H (Nat.le_of_lt_succ lt)).infl len (zero_lt_one.trans ex).le j).mono
          inside.1 inside.2
      exact eq.symm ▸ cl
  obtain ⟨d,R,below,prev⟩ := finite N
  refine ⟨d,R,below,fun H r B next => ?_⟩
  have inside := below_inside len next
  have atH : Cleared ℓ (infl σ (L+d) (netSheet x y C.law i fit H)) (lft ℓ R) (rgt ℓ R) := by
    rcases le_total H N with le|le
    · exact prev H le
    intro P nz
    by_contra! meet
    rw [patch H le d R below P meet.1 meet.2] at nz
    exact (prev N le_rfl P nz).elim meet.1.not_ge meet.2.not_ge
  exact (atH.infl len (zero_lt_one.trans ex).le r).mono inside.1 inside.2

theorem signed_tiled_limits (len : σ.LengthVec β ℓ) (ex : 1 < β) (x y : Fin n)
    (i : ℕ) (hs : 0 < s) (fit : UV.Recut.radius i ≤ traceRadius)
    : ClearedColumns C σ ℓ x y i fit ∨ PersistentColumns C σ β ℓ x y i fit := by
  by_cases slow : TileChains.Slow σ ℓ (Waiting.ReturnPair.cell x y 0 0)
  · exact Or.inl (clear_all C len ex x y i fit (signed_slow len ex x y C.law i slow fit))
  by_cases active : ∃ k, frontier C.law i fit k ≠ k+1
  case neg =>
    push Not at active
    apply Or.inl
    apply clear_all C len ex x y i fit
    intro H
    have zero : netSheet x y C.law i fit H = 0 := by
      simp [netSheet,signedRow,active]
    rw [zero]
    exact slow_zero
  right
  obtain ⟨N,L,T,tiled,below⟩ := paired_tiling len ex x y i C hs fit slow active
  refine ⟨N,L,T,tiled,?_⟩
  intro d R h
  obtain ⟨j,B,lo,hi,U,step,l,r,fam,size,⟨P,p,Q,q,sign⟩,ranks⟩ := below d R h
  refine ⟨j,B,lo,hi,U,step,l,r,fam,size,ranks,P,p,Q,q,?_⟩
  intro c
  have baseEq (ν : History.Law) :
      column U (c N) ν = fun a => read ν (a P) - read ν (a Q) :=
    funext fun a => column_eq size p q (sign N le_rfl).1 (sign N le_rfl).2 ν a
  refine ⟨sign,fun H hH b => ?_,?_⟩
  · rw [baseEq]
    exact column_limit (c := c ∘ H) size p q ((hH.eventually_ge_atTop N).mono fun b hb => sign (H b) hb)
      (mesh_all C b)
  intro H hH
  rw [baseEq C.physical]
  exact column_limit (c := c ∘ H) size p q ((hH.eventually_ge_atTop N).mono fun b hb => sign (H b) hb) (volume_all C)


#print axioms signed_tiled_limits

open PisotSpec.IntrinsicTiling PisotSpec.ATGConclusions PisotSpec.SingularTiling
open Foundations.Substitutions.Geometry.PhysicalWordRealization
open UV.Recut (radius radius_small)

/-- The mesh and volume orders are chosen once, before the substitution,
the observation cutoff, and the signed source letters. -/
theorem all_substitutions (hg : g.IsSimple) (hs : 0 < s)
    (A : History.Family g s) (W : Recut.Tables) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ, ∃ row base : ℕ → History.Law,
      ∃ rows : Bands.Rows, WilsonRegularity (model g s m hm) ∧ Mesh g s m F ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ S : Row g s m (p ∘ q) hm F, ∃ C : Record A W S row base rows,
        (∀ b, TendstoUniformly (fun j => read (finiteLaw A m b j)) (read (base b)) atTop) ∧
        TendstoUniformly (fun j => read (base (p (q j)))) (read C.physical) atTop ∧
        ∀ n : ℕ, ∀ σ : Subst n,
          (∀ k (w : List (Fin n)), Function.Bijective (place (⟨σ.iter k⟩ : Subst n) w) ∧
            ((slotMatrix (⟨σ.iter k⟩ : Subst n) w).map (Int.castRingHom ℚ)).rank =
              (w.map (IntrinsicTiling.width σ k)).sum) ∧
          ((hasTiling σ = false ∧ (∃ N, ∀ k a, IntrinsicTiling.width σ k a < N) ∧
            ∀ ℓ : Fin n → ℝ, IsEmpty (PhysicalTiling σ.img ℓ)) ∨
          (hasTiling σ = true ∧ Nonempty (PhysicalTiling σ.img (fun _ => 1)) ∧
            InvariantFlow σ (fun _ => 1) ∧
            ((∃ (b : ℝ) (l : Fin n → ℝ) (L : σ.LengthVec b l) (ex : 1 < b),
              b ∈ (incidence σ).charpoly.roots ∧ InvariantFlow σ l ∧
              (RegularPackets L ex ∨ SingularPacket L ex) ∧
              ¬ (RegularPackets L ex ∧ SingularPacket L ex) ∧
              ∀ᶠ i in atTop, ∃ fit : radius i ≤ traceRadius, ∀ x y : Fin n,
                ClearedColumns C σ l x y i fit ∨ PersistentColumns C σ b l x y i fit) ∨
            ((∀ b ∈ (incidence σ).charpoly.roots, Obstruction σ b) ∧
              ∀ b l, ¬ σ.LengthVec b l)))) := by
  obtain ⟨m,hm,F,row,base,rows,reg,mesh,_,pick⟩ := full_selection hg hs A W
  refine ⟨m,hm,F,row,base,rows,reg,mesh,?_⟩
  intro p hp
  obtain ⟨q,hq,S,C,_,_⟩ := pick p hp
  refine ⟨q,hq,S,C,mesh_all C,volume_all C,?_⟩
  intro n σ
  obtain ⟨slots,cases⟩ := Ravel.substitution_theorem σ
  refine ⟨slots,?_⟩
  rcases cases with empty | ⟨live,unit,flow,branch⟩
  · exact Or.inl empty
  refine Or.inr ⟨live,unit,flow,?_⟩
  rcases branch with ⟨b,l,L,ex,root,inv,_,packets,exclusive⟩ | excluded
  · refine Or.inl ⟨b,l,L,ex,root,inv,packets,exclusive,?_⟩
    filter_upwards [radius_small.eventually (gt_mem_nhds radius_pos)] with i fit
    exact ⟨fit.le,fun x y => signed_tiled_limits C L ex x y i hs fit.le⟩
  exact Or.inr excluded

#print axioms all_substitutions
end
end NativePisotInterface.Singular.Past.Wilson.TiledWords
