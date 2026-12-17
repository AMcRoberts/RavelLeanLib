/- Ravel Project, various models
Dan Rust and Claude's common-matrix S-adic manuscript, Theorem A.
The finite-place part of each address is the completion of the original
letter lattice along the powers of the common matrix. -/
import Foundations.Substitutions.AdelicSadic.Translation
namespace PisotSpec.AdelicSadic
open MeasureTheory Filter Topology SadicGeomContext Subst
open scoped ENNReal
noncomputable section
variable {d : ℕ} [NeZero d]

/-- Simultaneous geometric conclusions. The measure of a horizontal set is
the product Haar measure of its vertical prism of height one, with
the finite component normalized to mass one. -/
theorem theorem_A (F : Family d) (hd : 2 ≤ d) (σ : ℕ → F.ι) :
    let C := canonicalCtx F
    let μ := adelicVolume F.mat F.nonsingular
    (∀ i, IsCompact (C.subtile σ i) ∧ (C.subtile σ i).Nonempty ∧
      0 < C.area (C.subtile σ i) ∧
      C.area (C.subtile σ i) = C.u i / (∑ j, F.ell j * C.u j) ∧
      μ (C.prism (C.internalBoundary (C.subtile σ i)) 0 1) = 0) ∧
    (∀ h : ℝ, ∀ x : Ambient F.mat, psiR F.ell x.1 = 0 → ∃ p, C.coversAt σ h x p) ∧
    (∀ (h : ℝ) (z : Fin d → ℝ) (R : ℝ),
      {p : (Fin d → ℤ) × Fin d | Gamma F.ell h p.1 p.2 ∧ ∃ q ∈ C.subtile σ p.2,
        C.normH ((C.liftAddress p.1 + q).1-z) ≤ R}.Finite) ∧
    (∀ᵐ y ∂μ, ∀ h : ℝ, ∃! p, C.coversAt σ h (C.phase y) p) ∧
    (∀ n i, C.subtile σ i = ⋃ o, C.fragment σ n i o) ∧
    (∀ n i, ∀ r t : Occ F σ n, r ≠ t →
      μ (C.prism (C.fragment σ n i r ∩ C.fragment σ n i t) 0 1) = 0) ∧
    (∀ x : Ambient F.mat, psiR F.ell x.1 = 0 →
      ∃ z : Fin d → ℤ, indexSum z = 0 ∧ x - C.liftAddress z ∈ C.region σ) ∧
    (∀ᵐ x ∂μ, ∀ r : ℤ, ∃! p : (Fin d → ℤ) × Fin d,
      C.placed σ (C.phase x) p.1 p.2 ∧ indexSum p.1 = r) ∧
    C.moved σ = C.region σ := by
  intro C μ
  obtain ⟨_,cover,localFin,uniq⟩ := theorem_A1 F hd σ
  obtain ⟨fd,all⟩ := C.fundamental hd rfl σ
  exact ⟨fun i => ⟨C.compact_subtile σ i,C.subtile_nonempty σ i,
    C.subtile_positive hd rfl σ i,C.subtile_volume hd rfl σ i,C.boundary_null hd rfl σ i⟩,
    cover,localFin,uniq,C.fragments σ,fun n i _ _ ne => C.fragments_disjoint hd rfl σ n i ne,
    fd,all,C.exchange σ⟩

namespace SadicGeomContext
variable {F : Family d} (ctx : SadicGeomContext d F)

def domain (σ : ℕ → F.ι) (i : Fin d) := ctx.project '' ctx.subtile σ i

theorem domain_compact (σ : ℕ → F.ι) (i : Fin d) : IsCompact (ctx.domain σ i) :=
  (ctx.compact_subtile σ i).image ctx.project_cont

theorem orbit_dense (j : Fin d) (g : ctx.GroupSpace) :
    DenseRange (fun m : ℤ => g + m • ctx.project (ctx.tick j)) := by
  have h : Function.Surjective (fun x : ctx.GroupSpace => g + x) :=
    fun x => ⟨x-g,add_sub_cancel g x⟩
  exact h.denseRange.comp (ctx.dense_translation j) (by fun_prop)

theorem project_steps (σ : ℕ → F.ι) (ω : ℤ → Fin d) (j : Fin d)
    {p : ℤ → Ambient F.mat} (h : ctx.Codes σ ω p) (t : ℤ) :
    ctx.project (p t) = ctx.project (p 0) + t • ctx.project (ctx.tick j) := by
  have step (i) : ctx.project (p (i+1)) = ctx.project (p i) + ctx.project (ctx.tick j) := by
    rw [(h i).2,map_add,ctx.tick_same (ω i) j]
  induction t using Int.induction_on with
  | zero => simp
  | succ n ih => rw [step,ih,add_smul (n:ℤ) (1:ℤ) (ctx.project (ctx.tick j)),one_smul,add_assoc]
  | pred n ih =>
    have e := step (-(n:ℤ)-1)
    rw [sub_add_cancel,ih] at e
    rw [sub_smul (-(n:ℤ)) (1:ℤ) (ctx.project (ctx.tick j)),one_smul,← add_sub_assoc]
    exact eq_sub_of_add_eq e.symm

theorem orbit_coding (σ : ℕ → F.ι) (ω : ℤ → Fin d) (h : ω ∈ SadicSubshift F σ) (j : Fin d) :
    ∃ g : ctx.GroupSpace, ∀ t : ℤ, g + t • ctx.project (ctx.tick j) ∈ ctx.domain σ (ω t) := by
  obtain ⟨p,hp⟩ := ctx.coded σ ω h
  exact ⟨ctx.project (p 0),fun t => ⟨p t,(hp t).1,ctx.project_steps σ ω j hp t⟩⟩
end SadicGeomContext
end
end PisotSpec.AdelicSadic
