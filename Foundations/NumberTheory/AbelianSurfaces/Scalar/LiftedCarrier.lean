/- Ravel Project, various models
Lifted linear carrier principle on first coincidence histories.
The same matched pair and the same initial displacement work
simultaneously for all quotient stages and Tate depths. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ExitCarrier
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic Matrix Betti CategoryTheory AlgebraicGeometry
open PisotSpec.NonunitReturnSeparation PisotSpec.OrderedResidueSupport
open Foundations.Substitutions.Model
open scoped CategoryTheory.MonObj
noncomputable section
variable {n p : ℕ} [Fact p.Prime] (F : AdelicSadic.Family n) (a : F.ι) (i : Fin n)
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (d : FirstLevel A p)
local notation "V" => Fin n → ℤ
local notation "O" => ℤ_[p]
local notation "U" => Index → Integral A p
local notation "Q" => projectOrbit A d.basis (principalFrame A d.basis)
local notation "Y" => orbitQuotient A d.basis (principalFrame A d.basis)

/-- Read the negative of the signed second component, at the precision
transported to the actual exit depth. -/
def exitReading (s : ℕ) (c : O) (m t : ℕ) (b : Fin n) (B : ℤ) (l : ℕ)
    (u : U) : ExitSpace F l →+ (Y) m :=
  (B • positionPhase A d u (F.subst a) b s c m 0 (n*t+l)).comp
    (-(LinearMap.snd ℤ (V) (V)).toAddMonoidHom.comp (ExitSpace F l).subtype.toAddMonoidHom)

theorem exit_pullback (s : ℕ) (c : O) (scale : (F.mat.det : O)*c = (p:O)^s)
    (m t : ℕ) (b : Fin n) (B : ℤ) (l : ℕ) (u : U) (v : V) :
    exitReading F a A d s c m t b B l u (exitEquiv F l v) =
      B • positionPhase A d u (F.subst a) b s c m 0 (n*t) v := by
  have shift := residue_transport A d u (F.subst a) b s c (by rw [F.same_mat]; exact scale)
    m (n*t) l (diagonal (F.subst a).mat v)
  rw [act_diag,read_diag,read_diag] at shift
  change B • positionPhase A d u (F.subst a) b s c m 0 (n*t+l) (- -(F.mat^l *ᵥ v)) = _
  rw [neg_neg,← F.same_mat a]
  exact congrArg (fun y => B • y) shift

/-- A split embedding into the homomorphisms on the invisible history
lattice. The representative used to define the homomorphism drops out. -/
theorem split_history (v : V) (s : ℕ) (c : O) (scale : (F.mat.det : O)*c = (p:O)^s)
    (k t : ℕ) (b : Fin n) (B : ℤ) (h : (V) → ℤ)
    (normalize : ∀ m (u : U),
      B • positionPhase A d u (F.subst a) b s c m 0 (n*t) v = (Q) m (strand A u k))
    (all : ∀ m (u : U) (z : V),
      B • positionPhase A d u (F.subst a) b s c m 0 (n*t) z = h z • (Q) m (strand A u k))
    (m l : ℕ) :
    ∃ L : lost A d m k →+ (ExitSpace F l →+ (Y) (m+k)),
      Function.Injective L ∧
      (∀ x, L x (exitEquiv F l v) = x.val) ∧
      (∀ x z, L x (exitEquiv F l z) = h z • x.val) ∧
      (∀ x (u : U), (Q) (m+k) (strand A u k) = x.val →
        L x = exitReading F a A d s c (m+k) t b B l u) ∧
      (∀ x, x ≠ 0 → ¬ ∃ f : (V) →+ (Y) (m+k),
        ∀ z : ExitSpace F l, L x z = f (physicalHistory F l z.val)) := by
  obtain ⟨T,rep⟩ := loss_lifts A d m k
  let R (x : lost A d m k) := exitReading F a A d s c (m+k) t b B l (T x)
  have eval (x : lost A d m k) (z : V) :
      R x (exitEquiv F l z) = h z • x.val := by
    unfold R; rw [exit_pullback F a A d s c scale,all,rep]
  let L : lost A d m k →+ (ExitSpace F l →+ (Y) (m+k)) := {
    toFun := R
    map_zero' := by
      apply AddMonoidHom.ext
      intro z
      obtain ⟨w,rfl⟩ := (exitEquiv F l).surjective z
      rw [eval]
      exact smul_zero (h w)
    map_add' := by
      intro x y
      apply AddMonoidHom.ext
      intro z
      obtain ⟨w,rfl⟩ := (exitEquiv F l).surjective z
      rw [AddMonoidHom.add_apply,eval,eval,eval]
      exact smul_add (h w) x.val y.val }
  have recover (x : lost A d m k) : L x (exitEquiv F l v) = x.val := by
    change R x _ = _
    unfold R; rw [exit_pullback F a A d s c scale,normalize,rep]
  refine ⟨L,fun x y eq => Subtype.ext (by rw [← recover x,← recover y,eq]),recover,eval,?_,?_⟩
  · intro x u hu
    apply AddMonoidHom.ext
    intro z
    obtain ⟨w,rfl⟩ := (exitEquiv F l).surjective z
    change R x _ = _
    rw [eval,exit_pullback F a A d s c scale,all,hu]
  · rintro x nx ⟨f,hf⟩
    have e := hf (exitEquiv F l v)
    rw [recover,show physicalHistory F l (exitEquiv F l v).val = 0 from
      (exitEquiv F l v).property,map_zero] at e
    exact nx (Subtype.ext e)

theorem primitive_reading (v : V) (f : (V) →+ (Y) 0)
    (live : f v = (Q) 0 (strand A d.basis 1))
    (shape : ∀ z, ∃ t : ℤ, f z = t • (Q) 0 (strand A d.basis 1)) :
    ∃ j, ¬ (p:ℤ) ∣ v j := by
  by_contra! all
  choose z hz using all
  have e : v = (p:ℤ) • z := funext hz
  obtain ⟨t,ht⟩ := shape z
  have kill : (p:ℤ) • (Q) 0 (strand A d.basis 1) = 0 := by
    rw [natCast_zsmul,← map_nsmul,show p • strand A d.basis 1 = 0 from
      (by simpa using strand_kill A d.basis 1),map_zero]
  rw [e,map_zsmul,ht,smul_comm (p:ℤ) t,kill,smul_zero] at live
  have order := frame_diagonal_order A d 0 0
  change addOrderOf ((Q) 0 (strand A d.basis 1)) = p^1 at order
  rw [← live,addOrderOf_zero,pow_one] at order
  exact (Fact.out : p.Prime).ne_one order.symm

theorem carrier_seed (hn : 2 ≤ n) (bad : (p:ℤ) ∣ F.mat.det) :
    ∃ (v : V) (s : ℕ) (c : O) (b : Fin n) (t : ℕ → ℕ) (B : ℕ → ℤ) (h : ℕ → (V) → ℤ),
      IsOverlap F.ell (i,i,observedLength F.ell v) ∧
      (∃ j, ¬ (p:ℤ) ∣ v j) ∧ (F.mat.det : O)*c = (p:O)^s ∧
      ∀ k m (u : U),
        B k • positionPhase A d u (F.subst a) b s c m 0 (n*t k) v = (Q) m (strand A u k) ∧
        ∀ z, B k • positionPhase A d u (F.subst a) b s c m 0 (n*t k) z =
          h k z • (Q) m (strand A u k) := by
  obtain ⟨N,dec⟩ := stationary_factorization F a i hn
  obtain ⟨s,c,scale,get⟩ := dec p bad
  let w := List.replicate N a
  obtain ⟨b,pair,t,B,h,placed,eq⟩ := get w (by simp [w])
  obtain ⟨v,hv⟩ := placed
  have norm (k m : ℕ) (u : U) :
      prefixRow F a A d s c m (t k) w b (B k) u v = (Q) m (strand A u k) := by
    have e := ((eq k).2 A d m u).1
    unfold prefixTable at e
    dsimp only at e
    rw [hv] at e
    exact e
  have prim := primitive_reading A d v _ (norm 1 0 d.basis)
    (fun z => ⟨h 1 z,((eq 1).2 A d 0 d.basis).2 z⟩)
  refine ⟨v,s,c,b,t,B,h,placed_inside F a i w pair v hv,prim,scale,fun k m u => ?_⟩
  have h1 := norm k m u
  have h2 := ((eq k).2 A d m u).2
  rw [prefixRow_transport F a A d s c scale] at h1 h2
  exact ⟨h1,h2⟩

/-- A single seed, valid for every family member and every actual
first-hit history. Each depth carries the whole loss group by evaluation
on the same nonzero history vector. -/
theorem lifted_LCP (hn : 2 ≤ n) (bad : (p:ℤ) ∣ F.mat.det) :
    ∃ (P : LatticePool F) (v : V) (s : ℕ) (c : O) (b : Fin n)
      (t : ℕ → ℕ) (B : ℕ → ℤ) (h : ℕ → (V) → ℤ),
      (∃ j, ¬ (p:ℤ) ∣ v j) ∧ (F.mat.det : O)*c = (p:O)^s ∧
      ∀ α : F.ι, ∃ j : (P.packet α).NC, j.val.val = (i,i,observedLength F.ell v) ∧ P.offset j.val = v ∧
        (∃ l u, P.FirstExit α j l u) ∧
        ∀ l u, P.FirstExit α j l u →
          HasCarrier (historyLength F.ell F.beta l) ∧
          (exitEquiv F l v).val = (v,-u) ∧ ¬ HasCarrier F.ell ∧
          ∀ m k, ∃ L : lost A d m k →+ (ExitSpace F l →+ (Y) (m+k)),
            Function.Injective L ∧ (∀ x, L x (exitEquiv F l v) = x.val) ∧
            (∀ x z, L x (exitEquiv F l z) = h k z • x.val) ∧
            (∀ x (w : U), (Q) (m+k) (strand A w k) = x.val →
              L x = exitReading F a A d s c (m+k) (t k) b (B k) l w) ∧
            (∀ x, x ≠ 0 → ¬ ∃ f : (V) →+ (Y) (m+k),
              ∀ z : ExitSpace F l, L x z = f (physicalHistory F l z.val)) := by
  classical
  obtain ⟨v,s,c,b,t,B,h,ov,prim,scale,eq⟩ := carrier_seed F a i A d hn bad
  obtain ⟨P,_,mem⟩ := lattice_pool F hn i {v}
  have ne : v ≠ 0 := by
    obtain ⟨j,hj⟩ := prim
    exact fun z => hj (by rw [z,Pi.zero_apply];exact dvd_zero _)
  let x : P.Node := ⟨_,mem v (Finset.mem_singleton_self _) i i ov⟩
  refine ⟨P,v,s,c,b,t,B,h,prim,scale,fun α => ?_⟩
  have nc : ¬ coincident x.val := fun e => ne (length_faithful F a (v:=v) e.2)
  let j : (P.packet α).NC := ⟨x,(P.nc α x).mpr nc⟩
  have ev : P.offset j.val = v := P.offset_eq _ _ rfl
  refine ⟨j,rfl,ev,P.has_exit α hn j,fun l u path => ?_⟩
  obtain ⟨carrier,wit,orig⟩ := P.exit_carrier α path (ev ▸ ne)
  rw [ev] at wit
  exact ⟨carrier,wit,orig,fun m k => split_history F a A d v s c scale k (t k) b (B k) (h k)
    (fun m w => (eq k m w).1) (fun m w => (eq k m w).2) m l⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
