import Foundations.Substitutions.Dynamics.CriticalTiling
import Foundations.Substitutions.Dynamics.ExactATG
import Foundations.Substitutions.Dynamics.LinearCarrier
import Foundations.Substitutions.Dynamics.SplitConclusions

/-! Full critical value, integral column transport and the linear carrier.
All depths refer to the same placed source family on a descendant window. -/

namespace PisotSpec.CriticalCarrier

open Matrix Subst SplitSlow NoRealTrap ResetBranching TileChains UnmatchedDecay SingularTiling
open NonunitReturnSeparation OrderedSourceRefinement
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open CompactOriginalPhysicalSource MeasureTheory

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

/-- The row of a source records its actual descendant over the specified point. -/
noncomputable def columnMatrix (σ : Subst n) (ℓ : Fin n → ℝ)
    (S : Finset (Tile n)) (m : ℕ) (t : ℝ) :
    Matrix (↥S) (↥(cfg σ ℓ S m t)) ℤ :=
  fun P A => if tileAt σ ℓ m t P.val = A.val then 1 else 0

/-- Every column is a full integral transport. Its rank survives any
entrywise change by multiples of the same nonunit. -/
theorem column_rank (lengths : σ.LengthVec β ℓ) (expands : 1 < β)
    {S : Finset (Tile n)} {lo hi : ℝ}
    (F : Family σ β ℓ (fun a b => a = b) lo hi S)
    {m : ℕ} {t : ℝ} (l : β^m * lo ≤ t) (r : t < β^m * hi)
    {d : ℤ} (nd : ¬ IsUnit d) (Z : Matrix (↥S) (↥(cfg σ ℓ S m t)) ℤ)
    (cong : ∀ i j, d ∣ columnMatrix σ ℓ S m t i j - Z i j) :
    (Z.map (Int.castRingHom ℚ)).rank = S.card := by
  classical
  let f : ↥S → ↥(cfg σ ℓ S m t) := fun i =>
    ⟨tileAt σ ℓ m t i.val, Finset.mem_image_of_mem _ i.property⟩
  have inj : Set.InjOn (tileAt σ ℓ m t) (↑S : Set (Tile n)) :=
    Finset.card_image_iff.mp (cfg_card lengths expands (fun _ => rfl) F l r)
  have block : (columnMatrix σ ℓ S m t).submatrix id f = 1 := by
    ext i j
    have eq : tileAt σ ℓ m t i.val = tileAt σ ℓ m t j.val ↔ i = j :=
      ⟨fun h => Subtype.ext (inj i.property j.property h), by rintro rfl; rfl⟩
    simp only [Matrix.submatrix_apply,columnMatrix,id_eq,f,eq,Matrix.one_apply]
  exact le_antisymm (by simpa using Matrix.rank_le_card_height (Z.map (Int.castRingHom ℚ)))
    (by simpa using ExactATG.cut_rank_int nd cong id f block)

/-- The source-to-column map at depth m+k factors through the very same
indexed tile at depth m. -/
theorem column_comp (lengths : σ.LengthVec β ℓ) (expands : 1 < β)
    {S : Finset (Tile n)} {lo hi : ℝ}
    (F : Family σ β ℓ (fun a b => a = b) lo hi S)
    {m : ℕ} {t : ℝ} (l : β^m * lo ≤ t) (r : t < β^m * hi)
    (P : Tile n) (mem : P ∈ S) (k : ℕ) :
    tileAt σ ℓ k (β^k*t) (tileAt σ ℓ m t P) = tileAt σ ℓ (m+k) (β^k*t) P := by
  have hb := zero_lt_one.trans expands
  obtain ⟨p,a,b⟩ := tileAt_spec lengths hb F l r mem
  obtain ⟨U,q,u,v⟩ := below_exists (m := k) lengths (mul_le_mul_of_nonneg_left a (pow_pos hb k).le)
    (mul_lt_mul_of_pos_left b (pow_pos hb k))
  rw [tileAt_eq lengths q u v,tileAt_eq lengths (below_trans p q) u v]

/-- An exact tiling from the given closed chain, with columns indexed by
the original sheets at every depth. -/
def Tiled (σ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ) (X : Fin n → Lau n)
    (k : ℕ) (Q : Tile n) : Prop :=
  (∃ μ : Measure (PhysicalTiling σ.img ℓ), IsProbabilityMeasure μ ∧
      ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ) ∧
  ∀ d R, Below σ d Q R →
    ∃ j B lo hi S, Below σ j R B ∧ lft ℓ B ≤ lo ∧ hi ≤ rgt ℓ B ∧
      Family σ β ℓ (fun a b => a = b) lo hi S ∧ 2 ≤ S.card ∧
      (∀ P ∈ S, coef (infl σ (k+d+j) X) P ≠ 0) ∧
      (∀ m t, β^m * lo ≤ t → t < β^m * hi →
        (cfg σ ℓ S m t).card = S.card ∧
        ((columnMatrix σ ℓ S m t).map (Int.castRingHom ℚ)).rank = S.card ∧
        ∀ P ∈ S, ∀ h : ℕ, tileAt σ ℓ h (β^h*t) (tileAt σ ℓ m t P) =
          tileAt σ ℓ (m+h) (β^h*t) P) ∧
      ∀ P ∈ S, ∃ (m J p : ℕ) (b : ℝ) (C : Configuration σ.img ℓ),
        β^m * lo < b ∧ b < β^m * hi ∧ 0 < p ∧
        ∀ N (i : ℤ), i.natAbs ≤ N → ∃ A, Below σ (m + J + p*N) P A ∧
          A.1 = C.label i ∧ lft ℓ A = β^(J + p*N) * b + C.endpoint i

theorem tiled_iff (lengths : σ.LengthVec β ℓ) (expands : 1 < β)
    {X : Fin n → Lau n} (closed : bd X = 0) (k : ℕ) (Q : Tile n) :
    Tiled σ β ℓ X k Q ↔ critVal σ β ℓ X k Q = ℓ Q.1 := by
  rw [full_critical_tiling_iff lengths expands closed k Q]
  constructor
  · rintro ⟨flow,sheets⟩
    refine ⟨flow,fun d R h => ?_⟩
    obtain ⟨j,B,lo,hi,S,under,a,b,F,c,supp,mat,tiling⟩ := sheets d R h
    exact ⟨j,B,lo,hi,S,under,a,b,F,c,supp,fun m t l r => (mat m t l r).1,tiling⟩
  · rintro ⟨flow,sheets⟩
    refine ⟨flow,fun d R h => ?_⟩
    obtain ⟨j,B,lo,hi,S,under,a,b,F,c,supp,col,tiling⟩ := sheets d R h
    refine ⟨j,B,lo,hi,S,under,a,b,F,c,supp,?_,tiling⟩
    intro m t l r
    exact ⟨col m t l r,column_rank lengths expands F l r (d := 0) (by simp)
      (columnMatrix σ ℓ S m t) (by simp),column_comp lengths expands F l r⟩

open RecurrentLoops SlowSpan ExposedPairExclusion

/-- The exact dichotomy for the specified chain. -/
theorem non_slow_iff_tiled (lengths : σ.LengthVec β ℓ) (expands : 1 < β)
    {X : Fin n → Lau n} (closed : bd X = 0) :
    ¬ Slow σ ℓ X ↔ ∃ k Q, Tiled σ β ℓ X k Q := by
  rw [not_slow_iff]
  exact exists_congr fun k => exists_congr fun Q =>
    ((tiled_iff lengths expands closed k Q).trans
      (critVal_eq_iff lengths (zero_lt_one.trans expands))).symm

/-- The left charge vanishes on all slow closed moments and reads a nonzero
integer length relation. No splitting of the integral lattice is required. -/
def Charged (σ : Subst n) (ℓ : Fin n → ℝ) (ψ : Fin n → ℝ) (G : Fin n → ℤ) : Prop :=
  ψ ≠ 0 ∧ (∀ b, ∑ a, ψ a * (σ.mat a b : ℝ) = 0) ∧
  (∀ Z, bd Z = 0 → Slow σ ℓ Z → ∑ a, ψ a * moment ℓ Z a = 0) ∧
  G ≠ 0 ∧ (σ.mat^n) *ᵥ G = 0 ∧ observedLength ℓ G = 0 ∧ observedLength ψ G ≠ 0

theorem charged_of_tiled (pisot : IsPisotPoly σ.mat.charpoly β)
    (lengths : σ.LengthVec β ℓ) {X : Fin n → Lau n} (closed : bd X = 0)
    {k : ℕ} {Q : Tile n} (tile : Tiled σ β ℓ X k Q) :
    ∃ ψ G, Charged σ ℓ ψ G := by
  have live := (non_slow_iff_tiled lengths pisot.2.1 closed).mpr ⟨k,Q,tile⟩
  have no : ¬ OnlyLength σ β ℓ :=
    fun only => live (every_closed_slow pisot only lengths X closed)
  unfold OnlyLength at no
  push Not at no
  obtain ⟨φ,kill,other⟩ := no
  obtain ⟨ψ,nz,left,van,ann⟩ := neutral_charge pisot lengths φ kill other
  obtain ⟨a,ha⟩ := Function.ne_iff.mp nz
  obtain ⟨j,q,fac,hq,_⟩ := pisot_split pisot
  obtain ⟨E,G,w,split,gzero,es⟩ := gluing_killed fac hq (Pi.single a 1)
  have scal (m : ℕ) : ((q.coeff 0 ^ m : ℤ) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (pow_ne_zero _ hq)
  have ez := van w
  rw [← es,obs_zsmul] at ez
  have charge : observedLength ψ G ≠ 0 := by
    have eq := congrArg (observedLength ψ) split
    rw [obs_zsmul,length_single,length_add,(mul_eq_zero.mp ez).resolve_left (scal n),zero_add] at eq
    rw [← eq]
    exact mul_ne_zero (scal j) ha
  have vanish := ResetBranching.length_pow lengths n G
  rw [gzero,obs_zero] at vanish
  refine ⟨ψ,G,nz,left,ann,?_,gzero,?_,charge⟩
  · exact fun e => charge (e ▸ obs_zero ψ)
  · exact (mul_eq_zero.mp vanish.symm).resolve_left (pow_pos (zero_lt_one.trans pisot.2.1) _).ne'

/-- The charged integer carrier itself supplies a critical cycle.
The constructed words have difference G before inflation. -/
theorem cycle_of_charged (lengths : σ.LengthVec β ℓ) (expands : 1 < β)
    {ψ : Fin n → ℝ} {G : Fin n → ℤ} (h : Charged σ ℓ ψ G) :
    ∃ u v : List (Fin n), ab u - ab v = G ∧
      let Z := infl σ n (chain u 0 - chain v 0)
      bd Z = 0 ∧ ∃ k Q, Tiled σ β ℓ Z k Q := by
  obtain ⟨ne,_,ann,_,van,_,seen⟩ := h
  obtain ⟨a,_⟩ := Function.ne_iff.mp ne
  obtain ⟨u,v,diff,closed,_,live⟩ := ghost_cycle_pow a (zero_lt_one.trans expands) lengths van ψ seen ann
  exact ⟨u,v,diff,closed,(non_slow_iff_tiled lengths expands closed).mp live⟩

theorem critical_carrier_iff (pisot : IsPisotPoly σ.mat.charpoly β)
    (lengths : σ.LengthVec β ℓ) :
    (∃ X k Q, bd X = 0 ∧ Tiled σ β ℓ X k Q) ↔ ∃ ψ G, Charged σ ℓ ψ G := by
  constructor
  · rintro ⟨X,k,Q,closed,tile⟩
    exact charged_of_tiled pisot lengths closed tile
  · rintro ⟨ψ,G,h⟩
    obtain ⟨u,v,_,closed,k,Q,tile⟩ := cycle_of_charged lengths pisot.2.1 h
    exact ⟨_,k,Q,closed,tile⟩

/-- Both orders come from the actual trap construction. -/
def TiledReturn (σ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ) : Prop :=
  ∃ (d : ℕ) (a : Fin n) (y : List (Fin n)) (v : Fin n → ℤ),
    let W := σ.iter d a
    let X := chain (W ++ y) v - chain (y ++ W) v
    bd X = 0 ∧ ∃ k Q, Tiled σ β ℓ X k Q

theorem tiled_return_of_trap (lengths : σ.LengthVec β ℓ) (expands : 1 < β)
    {T : Finset (Overlap n)} (trap : σ.IsTrapSet β ℓ T)
    (o : Overlap n) (ho : o ∈ T) (real : σ.RealOverlap β ℓ o) :
    TiledReturn σ β ℓ := by
  obtain ⟨d,a,y,v,closed,live⟩ := trap_chain lengths expands trap o ho real
  exact ⟨d,a,y,v,closed,(non_slow_iff_tiled lengths expands closed).mp live⟩

theorem TiledReturn.charged (tile : TiledReturn σ β ℓ)
    (pisot : IsPisotPoly σ.mat.charpoly β) (lengths : σ.LengthVec β ℓ) :
    ∃ ψ G, Charged σ ℓ ψ G := by
  obtain ⟨_,_,_,_,closed,_,_,full⟩ := tile
  exact charged_of_tiled pisot lengths closed full

theorem TiledReturn.carrier (tile : TiledReturn σ β ℓ)
    (pisot : IsPisotPoly σ.mat.charpoly β) (lengths : σ.LengthVec β ℓ) : HasCarrier ℓ := by
  obtain ⟨_,G,_,_,_,ne,_,zero,_⟩ := tile.charged pisot lengths
  exact ⟨G,ne,zero⟩

/-- A proof of the original LCP via critical tilings, independent of a
nonsingularity test or a choice of projection. -/
theorem linearCarrierPrinciple : LinearCarrierPrinciple := by
  rintro n σ β ℓ pisot lengths ⟨T,⟨o,ho,real⟩,good,closed⟩
  exact (tiled_return_of_trap lengths pisot.2.1
    (T := T) ⟨fun a ha => (good a ha).1,fun a ha => (good a ha).2,closed⟩
    o ho real).carrier pisot lengths

theorem trap_conjecture : PisotConjectureTrap := pisot_of_LCP linearCarrierPrinciple
end PisotSpec.CriticalCarrier
