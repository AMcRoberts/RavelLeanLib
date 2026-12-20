/- Ravel Project, various models
Rank-one columns from actual words. A unipotent Galois element with
square-zero logarithm contributes its logarithm to the deep algebra of
every finite-index subgroup. A rank-one element together with any word
having cyclic column and cyclic row vectors fills the whole algebra.
No irreducibility of a fixed incidence matrix is used. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotAction
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DeepImage
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FibreImage
import Foundations.Substitutions.Dynamics.ForcedCharpoly
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
open Matrix
noncomputable section
namespace PisotAction
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type} [Field K]
  (S : Subalgebra K (Matrix I I K))

/-- `x` generates the whole space under `M`. -/
def Cyclic (M : Matrix I I K) (x : I → K) : Prop :=
  ∀ V : Submodule K (I → K), (∀ v ∈ V, M *ᵥ v ∈ V) → x ∈ V → V = ⊤

/-- The Krylov vectors spanning is enough. -/
theorem cyclic_of_span (M : Matrix I I K) (x : I → K)
    (h : Submodule.span K (Set.range fun a : ℕ => (M^a) *ᵥ x) = ⊤) : Cyclic M x := by
  intro V st mem
  have all (a : ℕ) : (M^a) *ᵥ x ∈ V := by
    induction a with
    | zero => simpa using mem
    | succ a ih => rw [pow_succ',← mulVec_mulVec]; exact st _ ih
  apply top_unique
  rw [← h]
  exact Submodule.span_le.mpr (by rintro _ ⟨a,rfl⟩; exact all a)

/-- **Rank-one fill.** A rank-one element `x yᵗ` and an element `M` of `S`
with `x` cyclic for `M` and `y` cyclic for `Mᵀ` force `S = ⊤`. -/
theorem spread_cyclic {M : Matrix I I K} (hm : M ∈ S) {x y : I → K}
    (cx : Cyclic M x) (cy : Cyclic Mᵀ y) (one : vecMulVec x y ∈ S) : S = ⊤ := by
  let L : Submodule K (I → K) := {
    carrier := {z | vecMulVec z y ∈ S}
    zero_mem' := by simp
    add_mem' := fun {a b} ha hb => by
      change vecMulVec (a+b) y ∈ S
      rw [add_vecMulVec]; exact S.add_mem ha hb
    smul_mem' := fun c a ha => by
      change vecMulVec (c • a) y ∈ S
      rw [smul_vecMulVec]; exact S.toSubmodule.smul_mem _ ha }
  have left : L = ⊤ := cx L (by
    intro a ha
    change vecMulVec (M *ᵥ a) y ∈ S
    rw [← mul_vecMulVec]; exact S.mul_mem hm ha) one
  have all (u v : I → K) : vecMulVec u v ∈ S := by
    let R : Submodule K (I → K) := {
      carrier := {z | vecMulVec u z ∈ S}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change vecMulVec u (a+b) ∈ S
        rw [vecMulVec_add]; exact S.add_mem ha hb
      smul_mem' := fun c a ha => by
        change vecMulVec u (c • a) ∈ S
        rw [vecMulVec_smul]; exact S.toSubmodule.smul_mem _ ha }
    have h : y ∈ R := show u ∈ L by rw [left]; trivial
    have right : R = ⊤ := cy R (by
      intro a ha
      change vecMulVec u (Mᵀ *ᵥ a) ∈ S
      rw [mulVec_transpose,← vecMulVec_mul]; exact S.mul_mem ha hm) h
    change v ∈ R
    rw [right]; trivial
  apply top_unique
  intro X _
  rw [matrix_eq_sum_single X]
  refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
  rw [show single i j (X i j) = X i j • single i j (1 : K) by
    rw [smul_single,smul_eq_mul,mul_one],single_eq_single_vecMulVec_single]
  exact S.smul_mem (all _ _) _
/-- A subspace stable under an invertible matrix is stable under its inverse. -/
theorem inv_stable {Y : Matrix I I K} (hY : IsUnit Y.det) (V : Submodule K (I → K))
    (st : ∀ v ∈ V, Y *ᵥ v ∈ V) : ∀ v ∈ V, Y⁻¹ *ᵥ v ∈ V := by
  let f : V →ₗ[K] V := (Matrix.toLin' Y).restrict (fun v hv => by
    rw [Matrix.toLin'_apply]; exact st v hv)
  have inj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    have e' : Y *ᵥ a.val = Y *ᵥ b.val := by
      have := congrArg Subtype.val e
      simpa [f,Matrix.toLin'_apply] using this
    have := congrArg (fun z => Y⁻¹ *ᵥ z) e'
    simpa only [mulVec_mulVec,Matrix.nonsing_inv_mul _ hY,one_mulVec] using this
  have surj := LinearMap.injective_iff_surjective.mp inj
  intro v hv
  obtain ⟨w,hw⟩ := surj ⟨v,hv⟩
  have e : Y *ᵥ w.val = v := by
    have := congrArg Subtype.val hw
    simpa [f,Matrix.toLin'_apply] using this
  rw [← e,mulVec_mulVec,Matrix.nonsing_inv_mul _ hY,one_mulVec]
  exact w.property

/-- **One cyclic check suffices under a polarization.** For a symplectic
similitude `X` the row vector `J u` is cyclic for `Xᵀ` whenever `u` is
cyclic for `X`. -/
theorem row_cyclic {X J : Matrix I I K} {μ : K}
    (hX : IsUnit X.det) (hJ : IsUnit J.det) (sim : Xᵀ * J * X = μ • J) {u : I → K}
    (cx : Cyclic X u) : Cyclic Xᵀ (J *ᵥ u) := by
  intro V st mem
  have hXt : IsUnit Xᵀ.det := by rwa [det_transpose]
  have back := inv_stable hXt V st
  let V' : Submodule K (I → K) := V.comap (Matrix.toLin' J)
  have um : u ∈ V' := by
    change Matrix.toLin' J u ∈ V; rw [Matrix.toLin'_apply]; exact mem
  have key (w : I → K) : J *ᵥ (X *ᵥ w) = μ • (Xᵀ⁻¹ *ᵥ (J *ᵥ w)) := by
    have e : Xᵀ⁻¹ * (Xᵀ * J * X) = J * X := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hXt,Matrix.one_mul]
    rw [sim,Matrix.mul_smul] at e
    rw [mulVec_mulVec,← e,Matrix.smul_mulVec,mulVec_mulVec]
  have stab : ∀ w ∈ V', X *ᵥ w ∈ V' := by
    intro w hw
    change Matrix.toLin' J (X *ᵥ w) ∈ V
    rw [Matrix.toLin'_apply,key]
    apply V.smul_mem
    apply back
    change Matrix.toLin' J w ∈ V at hw
    rwa [Matrix.toLin'_apply] at hw
  have top := cx V' stab um
  apply top_unique
  intro z _
  have m : J⁻¹ *ᵥ z ∈ V' := by rw [top]; trivial
  change Matrix.toLin' J (J⁻¹ *ᵥ z) ∈ V at m
  rwa [Matrix.toLin'_apply,mulVec_mulVec,Matrix.mul_nonsing_inv _ hJ,one_mulVec] at m

/-- **Skew rank-one shape.** A rank-one `u wᵗ` in the Lie algebra of an
invertible alternating form has row `w = c • J u`. -/
theorem skew_rank_one {J : Matrix I I K} (hJ : IsUnit J.det) (anti : Jᵀ = -J)
    {u w : I → K} (hu : u ≠ 0) (lie : (vecMulVec u w)ᵀ * J + J * vecMulVec u w = 0) :
    ∃ c : K, w = c • (J *ᵥ u) := by
  set a := J *ᵥ u with ha_def
  have ha : a ≠ 0 := by
    intro z; apply hu
    have := congrArg (fun v => J⁻¹ *ᵥ v) z
    simpa [a,mulVec_mulVec,Matrix.nonsing_inv_mul _ hJ] using this
  obtain ⟨k,hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra! h; exact ha (funext h)
  have va : u ᵥ* J = -a := by rw [← mulVec_transpose,anti,Matrix.neg_mulVec]
  have entry (i : I) : w i * a k = a i * w k := by
    have e := congrFun (congrFun lie i) k
    rw [transpose_vecMulVec,vecMulVec_mul,mul_vecMulVec,va] at e
    simp only [Matrix.add_apply,vecMulVec_apply,Matrix.zero_apply,Pi.neg_apply] at e
    linear_combination -e
  refine ⟨w k / a k,funext fun i => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hk]
  linear_combination entry i

/-- **Orbit fill.** A rank-one `x yᵗ` in `S` with spanning column orbit
`S x` and spanning row orbit `y Sᵗ` forces `S = ⊤`. -/
theorem spread_orbit {x y : I → K} (one : vecMulVec x y ∈ S)
    (cols : ∀ v, ∃ X ∈ S, X *ᵥ x = v) (rows : ∀ v, ∃ Y ∈ S, Yᵀ *ᵥ y = v) : S = ⊤ := by
  have all (u v : I → K) : vecMulVec u v ∈ S := by
    obtain ⟨X,hX,ex⟩ := cols u
    obtain ⟨Y,hY,ey⟩ := rows v
    have e : X * vecMulVec x y * Y = vecMulVec u v := by
      rw [mul_vecMulVec,vecMulVec_mul,ex,← mulVec_transpose,ey]
    rw [← e]
    exact S.mul_mem (S.mul_mem hX one) hY
  apply top_unique
  intro X _
  rw [matrix_eq_sum_single X]
  refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
  rw [show single i j (X i j) = X i j • single i j (1 : K) by
    rw [smul_single,smul_eq_mul,mul_one],single_eq_single_vecMulVec_single]
  exact S.smul_mem (all _ _) _

/-- **One orbit suffices under the adjoint.** If `S` is closed under
`X ↦ (J X J⁻¹)ᵀ` and `S x` spans, then the row orbit of `J x` spans. -/
theorem row_orbit {J : Matrix I I K} (hJ : IsUnit J.det)
    (adj : ∀ X ∈ S, (J * X * J⁻¹)ᵀ ∈ S) {x : I → K}
    (cols : ∀ v, ∃ X ∈ S, X *ᵥ x = v) : ∀ v, ∃ Y ∈ S, Yᵀ *ᵥ (J *ᵥ x) = v := by
  intro v
  obtain ⟨X,hX,ex⟩ := cols (J⁻¹ *ᵥ v)
  refine ⟨_,adj X hX,?_⟩
  rw [transpose_transpose,mulVec_mulVec,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hJ,
    Matrix.mul_one,← mulVec_mulVec,ex,mulVec_mulVec,Matrix.mul_nonsing_inv _ hJ,one_mulVec]

/-- **Toric fill.** A nonzero rank-one element of `S` in the Lie algebra of
the form, with `S` closed under the adjoint, forces `S = ⊤` as soon as the
column orbit of its image vector spans. -/
theorem toric_fill {J : Matrix I I K} (hJ : IsUnit J.det) (anti : Jᵀ = -J)
    (adj : ∀ X ∈ S, (J * X * J⁻¹)ᵀ ∈ S) {u w : I → K} (hu : u ≠ 0) (hw : w ≠ 0)
    (mem : vecMulVec u w ∈ S) (lie : (vecMulVec u w)ᵀ * J + J * vecMulVec u w = 0)
    (cols : ∀ v, ∃ X ∈ S, X *ᵥ u = v) : S = ⊤ := by
  obtain ⟨c,rfl⟩ := skew_rank_one hJ anti hu lie
  have hc : c ≠ 0 := by rintro rfl; exact hw (zero_smul K _)
  refine spread_orbit S mem cols fun v => ?_
  obtain ⟨Y,hY,e⟩ := row_orbit S hJ adj cols (c⁻¹ • v)
  refine ⟨Y,hY,?_⟩
  rw [Matrix.mulVec_smul,e,smul_inv_smul₀ hc]

section Exclusion
open Polynomial Module

theorem aeval_restrict {V : Type*} [AddCommGroup V] [Module K V]
    (f : Module.End K V) (W : Submodule K V) (hW : ∀ w ∈ W, f w ∈ W) (g : K[X]) (w : W) :
    ((aeval (f.restrict hW) g) w : V) = aeval f g (w : V) := by
  induction g using Polynomial.induction_on generalizing w with
  | C a => simp
  | add g h ihg ihh => simp only [map_add,LinearMap.add_apply,Submodule.coe_add,ihg,ihh]
  | monomial k a ih =>
    have l : aeval (f.restrict hW) (C a * X ^ (k+1)) =
        aeval (f.restrict hW) (C a * X ^ k) * f.restrict hW := by
      rw [pow_succ,← mul_assoc,map_mul,aeval_X]
    have r : aeval f (C a * X ^ (k+1)) = aeval f (C a * X ^ k) * f := by
      rw [pow_succ,← mul_assoc,map_mul,aeval_X]
    rw [l,r,Module.End.mul_apply,Module.End.mul_apply,ih]
    rfl

/-- **Invariant-subspace factor test.** An `f`-invariant subspace `W` of
dimension `d` containing `u` forces a monic degree-`d` factor of the
characteristic polynomial of `f` which annihilates `u`. Hence a word whose
characteristic polynomial has no such factor excludes every stopped
orbit of that dimension through `u`. -/
theorem invariant_factor {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (W : Submodule K V) (hW : ∀ w ∈ W, f w ∈ W) {u : V} (hu : u ∈ W) :
    ∃ g : K[X], g.Monic ∧ g.natDegree = finrank K W ∧ g ∣ f.charpoly ∧ aeval f g u = 0 := by
  refine ⟨(f.restrict hW).charpoly,LinearMap.charpoly_monic _,LinearMap.charpoly_natDegree _,?_,?_⟩
  · rw [Foundations.Substitutions.Dynamics.ForcedCharpoly.charpoly_eq_restrict_mul_mapQ f W hW]
    exact dvd_mul_right _ _
  · have ch := LinearMap.aeval_self_charpoly (f.restrict hW)
    have e := aeval_restrict f W hW (f.restrict hW).charpoly ⟨u,hu⟩
    rw [ch] at e
    exact e.symm
end Exclusion

section Blocks
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Rank-two monodromy block.** In a basis adapted to `P = im N = ker N`,
`N X N` only sees the corner block `X₂₁ : P → V/P`. -/
theorem monodromy_block (Nb : Matrix m n K) (X₁₁ : Matrix m m K) (X₁₂ : Matrix m n K)
    (X₂₁ : Matrix n m K) (X₂₂ : Matrix n n K) :
    Matrix.fromBlocks 0 Nb 0 0 * Matrix.fromBlocks X₁₁ X₁₂ X₂₁ X₂₂ * Matrix.fromBlocks 0 Nb 0 0 =
      Matrix.fromBlocks 0 (Nb * X₂₁ * Nb) 0 0 := by
  simp [Matrix.fromBlocks_multiply,Matrix.mul_assoc]

/-- **One-dimensional invertible corner.** If every element has corner in
`K • B₀` with `B₀` invertible, and some element has nonzero corner, then
every element with zero corner has scalar diagonal blocks. -/
theorem scalar_corner {B₀ : Matrix n n K} (hB : IsUnit B₀.det) {s : K} (hs : s ≠ 0)
    {Y₁₁ Y₂₂ : Matrix n n K} {c₁ c₂ : K}
    (left : (s • B₀) * Y₁₁ = c₁ • B₀) (right : Y₂₂ * (s • B₀) = c₂ • B₀) :
    Y₁₁ = (c₁ / s) • 1 ∧ Y₂₂ = (c₂ / s) • 1 := by
  have inv : B₀⁻¹ * B₀ = 1 := Matrix.nonsing_inv_mul _ hB
  have inv' : B₀ * B₀⁻¹ = 1 := Matrix.mul_nonsing_inv _ hB
  constructor
  · have e := congrArg (fun M => s⁻¹ • (B₀⁻¹ * M)) left
    simp only [Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,inv,Matrix.one_mul,smul_smul,
      inv_mul_cancel₀ hs,one_smul] at e
    rw [e,div_eq_inv_mul]
  · have e := congrArg (fun M => s⁻¹ • (M * B₀⁻¹)) right
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,inv',Matrix.mul_one,smul_smul,
      inv_mul_cancel₀ hs,one_smul] at e
    rw [e,div_eq_inv_mul]
end Blocks

/-- **Paired good-reduction line.** For a similitude `X`, an eigenvector `u'`
with eigenvalue `λ'` gives the left eigenvector `J u'` with eigenvalue `q/λ'`.
So the row partner of the `δ` spectral column sits at `q/δ`. -/
theorem dual_eigen {X J : Matrix I I K} {q l : K} (hl : l ≠ 0) (sim : Xᵀ * J * X = q • J)
    {u : I → K} (eig : X *ᵥ u = l • u) : Xᵀ *ᵥ (J *ᵥ u) = (q / l) • (J *ᵥ u) := by
  have e := congrArg (fun M => M *ᵥ u) sim
  simp only [← mulVec_mulVec,eig,Matrix.mulVec_smul,Matrix.smul_mulVec] at e
  have e' := congrArg (fun v => l⁻¹ • v) e
  simp only [smul_smul,inv_mul_cancel₀ hl,one_smul] at e'
  rw [e',div_eq_inv_mul,mul_comm]

section Quadratic
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (S : Subalgebra K (Matrix (ι ⊕ ι) (ι ⊕ ι) K)) {B₀ : Matrix ι ι K} (hB : IsUnit B₀.det)
  (line : ∀ Z ∈ S, ∃ t : K, Z.toBlocks₂₁ = t • B₀)

theorem corner_mul (A B C D A' B' C' D' : Matrix ι ι K) :
    (Matrix.fromBlocks A B C D * Matrix.fromBlocks A' B' C' D').toBlocks₂₁ = C * A' + D * C' := by
  rw [Matrix.fromBlocks_multiply,Matrix.toBlocks_fromBlocks₂₁]

theorem corner_br (A B C D A' B' C' D' : Matrix ι ι K) :
    (Matrix.fromBlocks A B C D * Matrix.fromBlocks A' B' C' D').toBlocks₂₂ = C * B' + D * D' := by
  rw [Matrix.fromBlocks_multiply,Matrix.toBlocks_fromBlocks₂₂]

include hB line in
/-- **Kernel shape.** With a live corner `s • B₀`, every element of `S`
with zero corner has scalar diagonal blocks. -/
theorem kernel_shape {X : Matrix (ι ⊕ ι) (ι ⊕ ι) K} (hX : X ∈ S) {s : K} (hs : s ≠ 0)
    (cx : X.toBlocks₂₁ = s • B₀) {Y : Matrix (ι ⊕ ι) (ι ⊕ ι) K} (hY : Y ∈ S)
    (cy : Y.toBlocks₂₁ = 0) :
    ∃ a b : K, ∃ C : Matrix ι ι K, Y = Matrix.fromBlocks (a • 1) C 0 (b • 1) := by
  have ex := Matrix.fromBlocks_toBlocks X
  have ey := Matrix.fromBlocks_toBlocks Y
  rw [cx] at ex; rw [cy] at ey
  obtain ⟨t₁,h₁⟩ := line _ (S.mul_mem hX hY)
  obtain ⟨t₂,h₂⟩ := line _ (S.mul_mem hY hX)
  rw [← ex,← ey,corner_mul,Matrix.mul_zero,add_zero] at h₁
  rw [← ex,← ey,corner_mul,Matrix.zero_mul,zero_add] at h₂
  obtain ⟨a,b⟩ := scalar_corner hB hs h₁ h₂
  exact ⟨t₁/s,t₂/s,Y.toBlocks₁₂,by rw [← a,← b]; exact ey.symm⟩

theorem scalar_blocks (a : K) :
    (a • 1 : Matrix (ι ⊕ ι) (ι ⊕ ι) K) = Matrix.fromBlocks (a • 1) 0 0 (a • 1) := by
  rw [← Matrix.fromBlocks_one,Matrix.fromBlocks_smul,smul_zero]

/-- Scalar-diagonal block elements satisfy `(Y - a)(Y - b) = 0`. -/
theorem kernel_quadratic (a b : K) (C : Matrix ι ι K) :
    (Matrix.fromBlocks (a • 1) C 0 (b • 1) - a • 1) *
      (Matrix.fromBlocks (a • 1) C 0 (b • 1) - b • 1) = (0 : Matrix (ι ⊕ ι) (ι ⊕ ι) K) := by
  rw [scalar_blocks,scalar_blocks,sub_eq_add_neg,sub_eq_add_neg,Matrix.fromBlocks_neg,
    Matrix.fromBlocks_neg,Matrix.fromBlocks_add,Matrix.fromBlocks_add,Matrix.fromBlocks_multiply]
  simp

/-- **Commuting kernel elements are scalar.** If `X` has invertible corner
`s • B₀` and `Y = [[a, C], [0, b]]` commutes with `X`, then `a = b` and `C = 0`. -/
theorem commuting_kernel (hB : IsUnit B₀.det) {X : Matrix (ι ⊕ ι) (ι ⊕ ι) K} {s : K} (hs : s ≠ 0)
    (cx : X.toBlocks₂₁ = s • B₀) {a b : K} {C : Matrix ι ι K}
    (comm : X * Matrix.fromBlocks (a • 1) C 0 (b • 1) = Matrix.fromBlocks (a • 1) C 0 (b • 1) * X) :
    a = b ∧ C = 0 := by
  have ex := Matrix.fromBlocks_toBlocks X
  rw [cx] at ex
  have hud : IsUnit (s • B₀).det := by
    rw [Matrix.det_smul]; exact ((isUnit_iff_ne_zero.mpr hs).pow _).mul hB
  have hne : s • B₀ ≠ 0 := by
    intro z; rw [z,Matrix.det_zero] at hud; exact not_isUnit_zero hud
  have bl := congrArg Matrix.toBlocks₂₁ comm
  have br := congrArg Matrix.toBlocks₂₂ comm
  rw [← ex,corner_mul,corner_mul,Matrix.mul_zero,add_zero,Matrix.zero_mul,zero_add] at bl
  rw [← ex,corner_br,corner_br,Matrix.zero_mul,zero_add] at br
  have ab : a = b := by
    rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul] at bl
    have e : (a - b) • (s • B₀) = 0 := by rw [sub_smul,bl,sub_self]
    rcases smul_eq_zero.mp e with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hne
  refine ⟨ab,?_⟩
  subst ab
  simp only [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul] at br
  have e : (s • B₀) * C = 0 := by
    rw [Matrix.smul_mul]; exact add_eq_right.mp br
  have := congrArg (fun M => (s • B₀)⁻¹ * M) e
  simpa only [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hud,Matrix.one_mul,Matrix.mul_zero] using this

include hB line in
/-- **Every element is quadratic** in the rank-two one-dimensional
invertible-corner case. -/
theorem quadratic_all (live : ∃ X₀ ∈ S, ∃ s : K, s ≠ 0 ∧ X₀.toBlocks₂₁ = s • B₀)
    {X : Matrix (ι ⊕ ι) (ι ⊕ ι) K} (hX : X ∈ S) :
    ∃ α β : K, X^2 = α • X + β • 1 := by
  obtain ⟨X₀,h₀,s₀,hs₀,c₀⟩ := live
  obtain ⟨t,ht⟩ := line X hX
  by_cases zt : t = 0
  · rw [zt,zero_smul] at ht
    obtain ⟨a,b,C,rfl⟩ := kernel_shape S hB line h₀ hs₀ c₀ hX ht
    have q := kernel_quadratic a b C
    refine ⟨a+b,-(a*b),?_⟩
    have e : (Matrix.fromBlocks (a • 1) C 0 (b • 1) - a • 1) *
        (Matrix.fromBlocks (a • 1) C 0 (b • 1) - b • 1) =
        (Matrix.fromBlocks (a • 1) C 0 (b • 1))^2 - ((a+b) • Matrix.fromBlocks (a • 1) C 0 (b • 1)
          + (-(a*b)) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) K)) := by
      simp only [pow_two,sub_mul,mul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
        Matrix.one_mul,smul_smul,add_smul,neg_smul,mul_comm b a]
      abel
    rw [e,sub_eq_zero] at q
    exact q
  · obtain ⟨t₂,h₂⟩ := line _ (S.pow_mem hX 2)
    set Y := X^2 - (t₂/t) • X
    have hY : Y ∈ S := S.sub_mem (S.pow_mem hX 2) (S.smul_mem hX _)
    have cY : Y.toBlocks₂₁ = 0 := by
      have l : (X^2 - (t₂/t) • X).toBlocks₂₁ = (X^2).toBlocks₂₁ - (t₂/t) • X.toBlocks₂₁ := by
        ext i j; simp [Matrix.toBlocks₂₁]
      change (X^2 - (t₂/t) • X).toBlocks₂₁ = 0
      rw [l,h₂,ht,smul_smul,div_mul_cancel₀ _ zt,sub_self]
    obtain ⟨a,b,C,eY⟩ := kernel_shape S hB line hX zt ht hY cY
    have comm : X * Y = Y * X := by
      change X * (X^2 - (t₂/t) • X) = (X^2 - (t₂/t) • X) * X
      rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,← pow_succ',← pow_succ]
    rw [eY] at comm
    obtain ⟨rfl,rfl⟩ := commuting_kernel hB zt ht comm
    refine ⟨t₂/t,a,?_⟩
    have e : X^2 - (t₂/t) • X = a • 1 := by
      change Y = a • 1; rw [eY,scalar_blocks]
    rw [← e]; abel

/-- **Exclusion.** A quadratic relation admits at most two eigenvalues;
three distinct eigenvalues of an actual word exclude the branch. -/
theorem three_eigen_excludes {I : Type*} [Fintype I] [DecidableEq I] {X : Matrix I I K} {α β : K}
    (q : X^2 = α • X + β • 1) {l₁ l₂ l₃ : K} {v₁ v₂ v₃ : I → K}
    (n₁ : v₁ ≠ 0) (n₂ : v₂ ≠ 0) (n₃ : v₃ ≠ 0)
    (e₁ : X *ᵥ v₁ = l₁ • v₁) (e₂ : X *ᵥ v₂ = l₂ • v₂) (e₃ : X *ᵥ v₃ = l₃ • v₃)
    (d₁₂ : l₁ ≠ l₂) (d₁₃ : l₁ ≠ l₃) (d₂₃ : l₂ ≠ l₃) : False := by
  have root (l : K) (v : I → K) (nv : v ≠ 0) (ev : X *ᵥ v = l • v) : l^2 = α * l + β := by
    have e := congrArg (fun M => M *ᵥ v) q
    simp only [pow_two,← mulVec_mulVec,ev,Matrix.mulVec_smul,Matrix.add_mulVec,
      Matrix.smul_mulVec,one_mulVec,smul_smul] at e
    rw [← add_smul,← sub_eq_zero,← sub_smul] at e
    rcases smul_eq_zero.mp e with h | h
    · linear_combination h
    · exact absurd h nv
  have r₁ := root l₁ v₁ n₁ e₁
  have r₂ := root l₂ v₂ n₂ e₂
  have r₃ := root l₃ v₃ n₃ e₃
  have s₁₂ : l₁ + l₂ = α := by
    have : (l₁ - l₂) * (l₁ + l₂ - α) = 0 := by linear_combination r₁ - r₂
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) d₁₂
    · linear_combination h
  have s₁₃ : l₁ + l₃ = α := by
    have : (l₁ - l₃) * (l₁ + l₃ - α) = 0 := by linear_combination r₁ - r₃
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) d₁₃
    · linear_combination h
  exact d₂₃ (by linear_combination s₁₂ - s₁₃)

end Quadratic
end PisotAction

namespace Surface
open Betti TraceComparison
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (ρ : G →* Four ℤ_[p]) (H : Subgroup G)

theorem unipotent_power {R : Type} [Ring R] (X : R) (sq : (X-1)^2 = 0) (m : ℕ) :
    X^m = 1 + (m : R) * (X-1) := by
  have e : (X-1)*X = X-1 := by
    rw [pow_two,mul_sub,mul_one,sub_eq_zero] at sq
    exact sq
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,ih,add_mul,one_mul,mul_assoc,e,Nat.cast_succ,add_mul,one_mul]
    abel

/-- **Monodromy enters the deep algebra.** If `ρ g` is unipotent with
square-zero logarithm, that logarithm lies in the rational algebra of
every finite-index subgroup. -/
theorem unipotent_deep [H.FiniteIndex] (g : G) (sq : (ρ g - 1)^2 = 0) :
    (ρ g - 1).map (algebraMap ℤ_[p] ℚ_[p]) ∈ deepAlgebra ρ H := by
  obtain ⟨n,hn,_,mem⟩ := H.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite g
  let φ := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (m := Index)
  have a : φ (ρ (g^n)) ∈ deepAlgebra ρ H :=
    Algebra.subset_adjoin (Set.mem_range_self (f := restrictedQ ρ H) ⟨_,mem⟩)
  rw [map_pow ρ,unipotent_power _ sq n,map_add,map_one,map_mul,map_natCast] at a
  have b := (deepAlgebra ρ H).sub_mem a (deepAlgebra ρ H).one_mem
  rw [add_sub_cancel_left] at b
  have nz : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have c := (deepAlgebra ρ H).toSubmodule.smul_mem ((n : ℚ_[p])⁻¹) b
  change (n : ℚ_[p])⁻¹ • ((n : Four ℚ_[p]) * φ (ρ g - 1)) ∈ deepAlgebra ρ H at c
  rw [show (n : Four ℚ_[p]) * φ (ρ g - 1) = (n : ℚ_[p]) • φ (ρ g - 1) by
    rw [Nat.cast_smul_eq_nsmul ℚ_[p],nsmul_eq_mul],inv_smul_smul₀ nz] at c
  exact c
section Marked
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (b : Module.Basis Index ℤ_[p] (Integral A p))

/-- **The monodromy column on actual markings.** If `Δ σ` is unipotent with
square-zero logarithm, the two fine markings `g` and `g σ^(pⁿ)` lie over the
same coarse marking and differ by the depth-one tuple of `Δ g * (Δ σ - 1)`. -/
theorem monodromy_fibre (n : ℕ) (g σ : Galois)
    (sq : (integralDual b (action A) σ - 1)^2 = 0) :
    matrixPoints A b (n+1) (integralDual b (action A) (g * σ^(p^n))) -
        matrixPoints A b (n+1) (integralDual b (action A) g) =
      matrixPoints A b 1 (integralDual b (action A) g * (integralDual b (action A) σ - 1)) := by
  set Δ := integralDual b (action A)
  have pw : Δ (σ^(p^n)) = 1 + ((p : ℤ_[p])^n) • (Δ σ - 1) := by
    rw [map_pow,unipotent_power _ sq,← nsmul_eq_mul,← Nat.cast_smul_eq_nsmul ℤ_[p],Nat.cast_pow]
  have e : Δ (g * σ^(p^n)) = Δ g + ((p : ℤ_[p])^n) • (Δ g * (Δ σ - 1)) := by
    rw [map_mul,pw,mul_add,mul_one,mul_smul_comm]
  have add := (pointsHom A b (n+1)).map_add (Δ g) (((p : ℤ_[p])^n) • (Δ g * (Δ σ - 1)))
  change matrixPoints A b (n+1) (Δ g + ((p : ℤ_[p])^n) • (Δ g * (Δ σ - 1))) =
    matrixPoints A b (n+1) (Δ g) + matrixPoints A b (n+1) (((p : ℤ_[p])^n) • (Δ g * (Δ σ - 1))) at add
  rw [e,add,add_sub_cancel_left,shift_points A b _ 1 n]

end Marked

end Surface
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar

#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotAction.spread_cyclic
#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.unipotent_deep
#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotAction.row_cyclic
#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.monodromy_fibre
#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotAction.toric_fill
#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotAction.invariant_factor
#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotAction.monodromy_block
#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotAction.scalar_corner
#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotAction.dual_eigen
#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotAction.kernel_shape
#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotAction.commuting_kernel
#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotAction.quadratic_all
#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotAction.three_eigen_excludes
