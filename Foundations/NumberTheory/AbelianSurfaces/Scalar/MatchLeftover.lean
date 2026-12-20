/- Ravel Project, various models
Gluing the matched cuts along the canonical backward maps, and the exact
leftover against the geometric backward map.

`match_back`: the matched cuts at consecutive depths commute with the canonical
backward map. Together they form one inverse system over the actual quotients.
`match_leftover`: on a torsion representative the matched cut differs from the
geometric backward map by `Qₘ v − pʲ Qₘ v`. On the frame summand the two agree.
`thread_back` keeps the depths of the moving thread separate from the torsion
order. The thread at depth `t+q` read at level `m+q` returns under the backward
map to the depth-`t` thread at level `m`. It is `p^(t+q)`-torsion, not
`p^q`-torsion, so the backward map does not kill it unless the depth-`t`
reading vanishes.
`leftover_thread`: on the fixed signed chain, with signed coefficient `c = δ_b`,
the leftover at any gap `j ≥ t` is the fast phase `c • Qₘ(xₜ)` itself. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CutTransport
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MovingThread
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "Q" => projectOrbit A d.basis (H)
local notation "W" => eventualKernel A d
local notation "C" => fullCut A d
variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)

/-- **Gluing along the backward map.** The matched cut at depth `m+1` followed by the
canonical backward map equals the canonical backward map followed by the matched cut at
depth `m`. -/
theorem match_back (m j k : ℕ) (le : M+k ≤ m) (x : (C) (m+1+j) k) {u v : Quad A}
    (hu : u ∈ (W)) (hv : p^k • v = 0) (e : (Q) (m+1+j) (u+v) = x.val)
    (y : (C) (m+j) k) (ey : y.val = (Q) (m+j) (p • (u+v))) :
    backRead A d m 1 (matchCut A d hm (m+1) j k (by omega) x).val =
      (matchCut A d hm m j k le y).val := by
  rw [match_formula A d hm (m+1) j k (by omega) x hu hv e, back_read,
    match_formula A d hm m j k le y (u := p • u) (v := p • v) ((W).nsmul_mem hu p)
      (by rw [smul_comm, hv, smul_zero]) (by rw [ey, smul_add])]
  congr 1
  rw [pow_one, smul_add, smul_comm p (p^j) u]

/-- **The leftover.** On a torsion representative the matched cut and the geometric
backward map differ by `Qₘ v − pʲ Qₘ v`. -/
theorem match_leftover (m j k : ℕ) (le : M+k ≤ m) (v : Quad A) (hv : p^k • v = 0)
    (x : (C) (m+j) k) (e : (Q) (m+j) v = x.val) :
    (matchCut A d hm m j k le x).val - backRead A d m j x.val =
      (Q) m v - p^j • (Q) m v := by
  rw [match_formula A d hm m j k le x (u := 0) ((W).zero_mem) hv (by rw [zero_add]; exact e),
    smul_zero, zero_add, ← e, back_read, map_nsmul]

/-- On the frame summand the matched cut is the geometric backward map. -/
theorem match_frame (m j k : ℕ) (le : M+k ≤ m) (u : Quad A) (hu : u ∈ (W))
    (x : (C) (m+j) k) (e : (Q) (m+j) u = x.val) :
    (matchCut A d hm m j k le x).val = backRead A d m j x.val := by
  rw [match_formula A d hm m j k le x (u := u) (v := 0) hu (smul_zero _)
    (by rw [add_zero]; exact e), add_zero, ← e, back_read]

variable (x : Index → Integral A p)

/-- **Depth bookkeeping.** The backward map of gap `q` carries the depth-`(t+q)` thread at
level `m+q` to the depth-`t` thread at level `m`. -/
theorem thread_back (m t q : ℕ) (c : ℤ) :
    backRead A d m q (c • (Q) (m+q) (strand A x (t+q))) = c • (Q) m (strand A x t) := by
  rw [map_zsmul, back_read, strand_drop]

/-- The depth-`(t+q)` thread lies in the kernel of the backward map of gap `q` exactly
when the depth-`t` reading vanishes. Its own torsion order is `p^(t+q)`. -/
theorem thread_back_kernel (m t q : ℕ) (c : ℤ) :
    backRead A d m q (c • (Q) (m+q) (strand A x (t+q))) = 0 ↔ c • (Q) m (strand A x t) = 0 := by
  rw [thread_back]

theorem thread_torsion (m t : ℕ) (c : ℤ) : p^t • (c • (Q) m (strand A x t)) = 0 := by
  rw [smul_comm, ← map_nsmul, strand_kill, map_zero, smul_zero]

/-- **Leftover on the fixed chain.** For the signed coefficient `c` of the chain and any
window `k ≥ t` and gap `j ≥ t`, the matched cut minus the geometric backward map, at the
depth-`t` thread, is the fast phase `c • Qₘ(xₜ)`. -/
theorem leftover_thread (m j k t : ℕ) (le : M+k ≤ m) (htk : t ≤ k) (htj : t ≤ j) (c : ℤ)
    (y : (C) (m+j) k) (e : (Q) (m+j) (c • strand A x t) = y.val) :
    (matchCut A d hm m j k le y).val - backRead A d m j y.val = c • (Q) m (strand A x t) := by
  have kill (i : ℕ) (hi : t ≤ i) : p^i • (c • strand A x t) = 0 := by
    rw [← Nat.sub_add_cancel hi, pow_add, mul_smul, smul_comm (p^t) c, strand_kill, smul_zero,
      smul_zero]
  rw [match_leftover A d hm m j k le _ (kill k htk) y e, ← map_nsmul, kill j htj, map_zero,
    sub_zero, map_zsmul]

/-- The leftover vanishes exactly when the fast phase does. With the collision law, which
makes `c • Qₘ(xₜ)` nonzero in the positive branch, the glued matched map is not the
geometric backward map on the chain. -/
theorem leftover_thread_ne (m j k t : ℕ) (le : M+k ≤ m) (htk : t ≤ k) (htj : t ≤ j) (c : ℤ)
    (y : (C) (m+j) k) (e : (Q) (m+j) (c • strand A x t) = y.val)
    (fast : c • (Q) m (strand A x t) ≠ 0) :
    (matchCut A d hm m j k le y).val ≠ backRead A d m j y.val := by
  intro h
  apply fast
  rw [← leftover_thread A d hm x m j k t le htk htj c y e, h, sub_self]

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "Q" => projectOrbit A d.basis (H)
local notation "W" => eventualKernel A d

/-! ### Fixed coordinates

**Backward coordinates erase the term.** The canonical arrow from depth `L+s` to a
fixed depth `L` is the descent of `p^s`. A cut of width `k` exists at depth `m = L+s` only
when `s ≥ k`, for instance for every fixed `L ≤ M`. Then that arrow kills every
`p^k`-torsion class. This includes the leftover and the fast phase. -/
theorem backward_erases (L s k : ℕ) (hk : k ≤ s) (v : Quad A) (hv : p^k • v = 0) :
    backRead A d L s ((Q) (L+s) v) = 0 := by
  rw [back_read, ← Nat.sub_add_cancel hk, pow_add, mul_smul, hv, smul_zero, map_zero]

/-- **Forward coordinates.** The glued relation pulled back to `A⁴ × A⁴` without the
moving kernels. Its elements are `(u + v, pʲu + v)` with `u` in the frame kernel of depth
`m+j+k` and `v` killed by `p^k`. It is the frame graph of `[pʲ]` plus the diagonal of
the `p^k`-torsion, and it is nested in the depth and the width. -/
def forwardRelation (m j k : ℕ) : AddSubgroup (Quad A × Quad A) :=
  AddMonoidHom.range
    { toFun := fun z : (K) (m+j+k) × (torsionQuad (p := p) A k) =>
        ((z.1 : Quad A) + z.2, p^j • (z.1 : Quad A) + z.2)
      map_zero' := by simp
      map_add' := fun a b => by
        simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, smul_add, Prod.mk_add_mk]
        exact Prod.ext (by abel) (by abel) }

theorem forward_mem (m j k : ℕ) (a b : Quad A) :
    (a, b) ∈ forwardRelation A d m j k ↔
      ∃ u ∈ (K) (m+j+k), ∃ v : Quad A, p^k • v = 0 ∧ a = u + v ∧ b = p^j • u + v := by
  constructor
  · rintro ⟨⟨u, v⟩, h⟩
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at h
    exact ⟨u, u.2, v, v.2, h.1.symm, h.2.symm⟩
  · rintro ⟨u, hu, v, hv, rfl, rfl⟩
    exact ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, rfl⟩

theorem forward_mono {m j k m' k' : ℕ} (hm : m + k ≤ m' + k') (hk : k ≤ k') :
    forwardRelation A d m j k ≤ forwardRelation A d m' j k' := by
  rintro ⟨a, b⟩ h
  obtain ⟨u, hu, v, hv, rfl, rfl⟩ := (forward_mem A d m j k a b).mp h
  refine (forward_mem A d m' j k' _ _).mpr ⟨u, kernel_mono A d.basis (H) (by omega) hu, v, ?_,
    rfl, rfl⟩
  rw [← Nat.sub_add_cancel hk, pow_add, mul_smul, hv, smul_zero]

/-- **The vertical fibre in forward coordinates.** Over `0` the relation consists exactly
of the elements `pʲu − u` with `u` in the frame kernel and killed by `p^k`. -/
theorem forward_fibre (m j k : ℕ) (b : Quad A) :
    (0, b) ∈ forwardRelation A d m j k ↔
      ∃ u ∈ (K) (m+j+k), p^k • u = 0 ∧ b = p^j • u - u := by
  rw [forward_mem]
  constructor
  · rintro ⟨u, hu, v, hv, h0, rfl⟩
    have hv' : v = -u := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0.symm
    subst hv'
    refine ⟨u, hu, ?_, by rw [sub_eq_add_neg]⟩
    rw [smul_neg, neg_eq_zero] at hv; exact hv
  · rintro ⟨u, hu, hk, rfl⟩
    exact ⟨u, hu, -u, by rw [smul_neg, hk, neg_zero], by rw [add_neg_cancel],
      by rw [sub_eq_add_neg]⟩

/-- In forward coordinates the vertical fibre lies in the frame kernel. The leftover
`pʲv − v` of a torsion vector `v` outside every frame kernel, such as the persistent thread
of the positive branch, is therefore not a vertical element of the forward relation.
That phase appears only after the quotient by the moving kernel. -/
theorem forward_fibre_frame (m j k : ℕ) (b : Quad A) (h : (0, b) ∈ forwardRelation A d m j k) :
    b ∈ (K) (m+j+k) := by
  obtain ⟨u, hu, -, rfl⟩ := (forward_fibre A d m j k b).mp h
  exact ((K) (m+j+k)).sub_mem (((K) (m+j+k)).nsmul_mem hu _) hu

/-- The forward relation maps onto the graph of the matched cut: projecting both
coordinates to the moving quotients gives exactly the matched pairs. -/
theorem forward_projects {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
    (m j k : ℕ) (le : M+k ≤ m) (a b : Quad A) (h : (a, b) ∈ forwardRelation A d m j k)
    (x : fullCut A d (m+j) k) (e : (Q) (m+j) a = x.val) :
    (matchCut A d hm m j k le x).val = (Q) m b := by
  obtain ⟨u, hu, v, hv, rfl, rfl⟩ := (forward_mem A d m j k a b).mp h
  exact match_formula A d hm m j k le x ⟨_, hu⟩ hv e

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "Q" => projectOrbit A d.basis (H)
local notation "W" => eventualKernel A d
local notation "C" => fullCut A d
variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)

theorem project_eq_iff (n : ℕ) (a b : Quad A) : (Q) n a = (Q) n b ↔ b - a ∈ (K) n := by
  change (QuotientAddGroup.mk a : _ ⧸ (K) n) = QuotientAddGroup.mk b ↔ _
  rw [QuotientAddGroup.eq, neg_add_eq_sub]

/-- The inverse image in `A⁴ × A⁴` of the graph of the matched cut. -/
def pullRelation (m j k : ℕ) (le : M+k ≤ m) : Set (Quad A × Quad A) :=
  {ab | ∃ x : (C) (m+j) k, (Q) (m+j) ab.1 = x.val ∧
    (matchCut A d hm m j k le x).val = (Q) m ab.2}

/-- **The pulled-back relation, both directions.** -/
theorem pull_iff (m j k : ℕ) (le : M+k ≤ m) (a b : Quad A) :
    (a, b) ∈ pullRelation A d hm m j k le ↔
      ∃ u ∈ (W), ∃ v : Quad A, p^k • v = 0 ∧ p^k • u ∈ (K) (m+j) ∧
        ∃ z ∈ (K) m, a = u + v ∧ b = p^j • u + v + z := by
  constructor
  · rintro ⟨x, ex, hx⟩
    obtain ⟨u₀, hu₀, v, hv, e₀⟩ := (full_cut_rep A d _ _ _).mp x.property
    have κ : a - (u₀ + v) ∈ (K) (m+j) := (project_eq_iff A d (m+j) _ _).mp (e₀.trans ex.symm)
    have hW : u₀ ∈ (W) := ⟨_, hu₀⟩
    refine ⟨a - v, ?_, v, hv, ?_, ?_⟩
    · have : a - v = u₀ + (a - (u₀ + v)) := by abel
      rw [this]; exact (W).add_mem hW ⟨_, κ⟩
    · have d₀ : p^k • u₀ ∈ (K) (m+j) := (depth_drop A d (m+j) k _).mpr ⟨u₀, hu₀, rfl⟩
      have : p^k • (a - v) = p^k • u₀ + p^k • (a - (u₀ + v)) := by
        rw [← smul_add]; congr 1; abel
      rw [this]
      exact ((K) (m+j)).add_mem d₀ (((K) (m+j)).nsmul_mem κ _)
    · have hf := match_formula A d hm m j k le x (u := a - v) (v := v)
        (by have : a - v = u₀ + (a - (u₀ + v)) := by abel
            rw [this]; exact (W).add_mem hW ⟨_, κ⟩) hv (by rw [sub_add_cancel]; exact ex)
      refine ⟨b - (p^j • (a - v) + v), (project_eq_iff A d m _ _).mp (hf.symm.trans hx), ?_, ?_⟩
      · abel
      · abel
  · rintro ⟨u, hu, v, hv, hku, z, hz, rfl, rfl⟩
    have mem : (Q) (m+j) (u + v) ∈ (C) (m+j) k := by
      change p^k • (Q) (m+j) (u+v) = 0
      rw [← map_nsmul, smul_add, hv, add_zero]
      exact (QuotientAddGroup.eq_zero_iff _).mpr hku
    refine ⟨⟨_, mem⟩, rfl, ?_⟩
    rw [match_formula A d hm m j k le ⟨_, mem⟩ hu hv rfl]
    exact (project_eq_iff A d m _ _).mpr (by rw [add_sub_cancel_left]; exact hz)

/-- **The shear.** Subtracting the canonical graph by `(x, y) ↦ (x, y − pʲx)` leaves
`(u + v, v − pʲv + z)`. -/
theorem shear_iff (m j k : ℕ) (le : M+k ≤ m) (a b : Quad A) :
    (a, b) ∈ pullRelation A d hm m j k le ↔
      ∃ u ∈ (W), ∃ v : Quad A, p^k • v = 0 ∧ p^k • u ∈ (K) (m+j) ∧
        ∃ z ∈ (K) m, a = u + v ∧ b - p^j • a = (v - p^j • v) + z := by
  rw [pull_iff]
  refine exists_congr fun u => and_congr_right fun _ => exists_congr fun v =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun z =>
      and_congr_right fun _ => ?_
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by rw [smul_add]; abel⟩
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    rw [smul_add] at h
    have := congrArg (· + (p^j • u + p^j • v)) h
    simp only [sub_add_cancel] at this
    rw [this]; abel

/-- **The vertical fibre over `0` is exactly `Kₘ`** (by `enter_all`). -/
theorem shear_fibre (m j k : ℕ) (le : M+k ≤ m) (b : Quad A) :
    ((0 : Quad A), b) ∈ pullRelation A d hm m j k le ↔ b ∈ (K) m := by
  rw [pull_iff]
  constructor
  · rintro ⟨u, hu, v, hv, -, z, hz, h0, rfl⟩
    have hu' : u = -v := eq_neg_of_add_eq_zero_left h0.symm
    subst hu'
    have vW : v ∈ (W) := by simpa using (W).neg_mem hu
    have vK : v ∈ (K) m :=
      kernel_mono A d.basis (H) le (enter_all A d M hm k v hv vW)
    have : p^j • -v + v + z = v - p^j • v + z := by rw [smul_neg]; abel
    rw [this]
    exact ((K) m).add_mem (((K) m).sub_mem vK (((K) m).nsmul_mem vK _)) hz
  · intro hb
    exact ⟨0, (W).zero_mem, 0, smul_zero _, by rw [smul_zero]; exact ((K) (m+j)).zero_mem,
      b, hb, by rw [add_zero], by rw [smul_zero, zero_add, zero_add]⟩

/-- **The residual rescaling is invertible on `p^k`-torsion** for `j > 0`. The explicit
inverse is `∑_{i<k} p^{ji}`. So the shear preserves the fast phase up to a unit. -/
theorem rescale_inverse {G : Type*} [AddCommGroup G] (j k : ℕ) (hj : 0 < j) (y : G)
    (hy : (p:ℤ)^k • y = 0) :
    (∑ i ∈ Finset.range k, (p:ℤ)^(j*i)) • (y - (p:ℤ)^j • y) = y := by
  have geo : (∑ i ∈ Finset.range k, (p:ℤ)^(j*i)) * (1 - (p:ℤ)^j) = 1 - (p:ℤ)^(j*k) := by
    have := geom_sum_mul ((p:ℤ)^j) k
    simp only [← pow_mul] at this
    linear_combination -this
  have kill : (p:ℤ)^(j*k) • y = 0 := by
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left k hj)
    rw [hc, pow_add, mul_comm, mul_smul, hy, smul_zero]
  rw [show y - (p:ℤ)^j • y = (1 - (p:ℤ)^j) • y by rw [sub_smul, one_smul], smul_smul, geo,
    sub_smul, one_smul, kill, sub_zero]

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "Q" => projectOrbit A d.basis (H)
local notation "W" => eventualKernel A d
local notation "C" => fullCut A d
variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)

/-! ### The residual class across levels -/

/-- The residual class: the sheared relation, read in the target quotient. It is the
matched cut minus the canonical backward map. -/
def residual (m j k : ℕ) (le : M+k ≤ m) : (C) (m+j) k →+ orbitQuotient A d.basis (H) m :=
  ((C) m k).subtype.comp (matchCut A d hm m j k le).toAddMonoidHom -
    (backRead A d m j).comp ((C) (m+j) k).subtype

theorem residual_value (m j k : ℕ) (le : M+k ≤ m) (x : (C) (m+j) k) {u v : Quad A}
    (hu : u ∈ (W)) (hv : p^k • v = 0) (e : (Q) (m+j) (u+v) = x.val) :
    residual A d hm m j k le x = (Q) m (v - p^j • v) := by
  change (matchCut A d hm m j k le x).val - backRead A d m j x.val = _
  rw [match_formula A d hm m j k le x hu hv e, ← e, back_read, ← map_sub, smul_add]
  congr 1; abel

theorem torsion_mem (k : ℕ) (v : Quad A) : v ∈ torsionQuad (p := p) A k ↔ p^k • v = 0 := by
  change (p^k • AddMonoidHom.id (Quad A)) v = 0 ↔ _
  rfl

/-- **Image of the residual.** For `j > 0` the residual maps onto the stable torsion
quotient `Qₘ(X[p^k])`. The rescaling `1 − pʲ` is undone by `∑ p^{ji}`. -/
theorem residual_range (m j k : ℕ) (le : M+k ≤ m) (hj : 0 < j) :
    (residual A d hm m j k le).range = (torsionQuad (p := p) A k).map ((Q) m) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨u, hu, v, hv, e⟩ := (full_cut_rep A d _ _ _).mp x.property
    rw [residual_value A d hm m j k le x ⟨_, hu⟩ hv e]
    refine ⟨v - p^j • v, (torsion_mem A k _).mpr ?_, rfl⟩
    rw [smul_sub, smul_comm, hv, smul_zero, sub_zero]
  · rintro ⟨w, hw, rfl⟩
    have hw' := (torsion_mem A k w).mp hw
    have hwz : (p:ℤ)^k • w = 0 := by rw [← natCast_zsmul, Nat.cast_pow] at hw'; exact hw'
    set v := (∑ i ∈ Finset.range k, (p:ℤ)^(j*i)) • w
    have hv : p^k • v = 0 := by
      rw [← natCast_zsmul, Nat.cast_pow, smul_comm, hwz, smul_zero]
    have mem : (Q) (m+j) v ∈ (C) (m+j) k := by
      change p^k • (Q) (m+j) v = 0
      rw [← map_nsmul, hv, map_zero]
    refine ⟨⟨_, mem⟩, ?_⟩
    rw [residual_value A d hm m j k le ⟨_, mem⟩ (u := 0) (W).zero_mem hv (by rw [zero_add])]
    congr 1
    have := rescale_inverse (p := p) j k hj w hwz
    rw [← natCast_zsmul, Nat.cast_pow]
    rw [show v - (p:ℤ)^j • v = (∑ i ∈ Finset.range k, (p:ℤ)^(j*i)) • (w - (p:ℤ)^j • w) by
      simp only [v, smul_sub, smul_comm ((p:ℤ)^j)]]
    exact this

/-- **Size of the residual.** At level `m = L + k` the residual image is the lost
subgroup of `CommonReturn`. Its order is `lossCount L k`. -/
theorem residual_card (L j k : ℕ) (le : M+k ≤ L+k) (hj : 0 < j) :
    Nat.card (residual A d hm (L+k) j k le).range = lossCount A d L k := by
  rw [residual_range A d hm (L+k) j k le hj]
  rfl

/-- **Compatibility across levels.** The residual commutes with the canonical backward
map of gap one on representatives. -/
theorem residual_back (m j k : ℕ) (le : M+k ≤ m) (x : (C) (m+1+j) k) (y : (C) (m+j) k)
    {u v : Quad A} (hu : u ∈ (W)) (hv : p^k • v = 0) (e : (Q) (m+1+j) (u+v) = x.val)
    (ey : y.val = (Q) (m+j) (p • (u+v))) :
    backRead A d m 1 (residual A d hm (m+1) j k (by omega) x) = residual A d hm m j k le y := by
  rw [residual_value A d hm (m+1) j k (by omega) x hu hv e, back_read,
    residual_value A d hm m j k le y (u := p • u) (v := p • v) ((W).nsmul_mem hu p)
      (by rw [smul_comm, hv, smul_zero]) (by rw [ey, smul_add])]
  congr 1
  rw [pow_one, smul_sub, smul_comm p (p^j) v]

/-- **The residual vanishes exactly on absorbed torsion.** For `j > 0` the residual of
`Qₘ₊ⱼ(u + v)` is zero iff the torsion part `v` already lies in `Kₘ`. -/
theorem residual_zero_iff (m j k : ℕ) (le : M+k ≤ m) (hj : 0 < j) (x : (C) (m+j) k)
    {u v : Quad A} (hu : u ∈ (W)) (hv : p^k • v = 0) (e : (Q) (m+j) (u+v) = x.val) :
    residual A d hm m j k le x = 0 ↔ v ∈ (K) m := by
  rw [residual_value A d hm m j k le x hu hv e]
  change (QuotientAddGroup.mk _ : _ ⧸ (K) m) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · intro h
    have hvz : (p:ℤ)^k • v = 0 := by rw [← natCast_zsmul, Nat.cast_pow] at hv; exact hv
    rw [← rescale_inverse (p := p) j k hj v hvz]
    have : v - (p:ℤ)^j • v = v - p^j • v := by rw [← natCast_zsmul, Nat.cast_pow]
    rw [this]
    exact ((K) m).zsmul_mem h _
  · intro h; exact ((K) m).sub_mem h (((K) m).nsmul_mem h _)

/-- **What stabilization forces.** Suppose the residual image at levels `L + k` is
bounded uniformly in the width `k`, at a depth where `lossCount L k = p^(r k)`. Then
`r = 0`. A bound on the vertical class across levels is therefore equivalent to the
vanishing of the stable rank. It does not weaken it. -/
theorem residual_bounded (L j r B : ℕ) (hML : M ≤ L) (hj : 0 < j)
    (hloss : ∀ k, lossCount A d L k = p^(r*k))
    (bound : ∀ k, Nat.card (residual A d hm (L+k) j k (by omega)).range ≤ B) : r = 0 := by
  by_contra hr
  have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have := bound B
  rw [residual_card A d hm L j B (by omega) hj, hloss] at this
  have : B < p^(r*B) :=
    calc B < 2^B := Nat.lt_two_pow_self
      _ ≤ p^B := Nat.pow_le_pow_left h2 B
      _ ≤ p^(r*B) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left B (by omega))
  omega

/-- **The first-entry correction on the fixed chain.** The chain residual is the fast phase.
If the corrected closed history has zero residual, the correction carries exactly the
negative fast phase. This is an additive identity. It does not make the correction
geometric. -/
theorem residual_correction (x : Index → Integral A p) (m j k t : ℕ) (le : M+k ≤ m)
    (htk : t ≤ k) (htj : t ≤ j) (c : ℤ) (y ε : (C) (m+j) k)
    (e : (Q) (m+j) (c • strand A x t) = y.val)
    (closed : residual A d hm m j k le (y + ε) = 0) :
    residual A d hm m j k le ε = -(c • (Q) m (strand A x t)) := by
  have hy : residual A d hm m j k le y = c • (Q) m (strand A x t) :=
    leftover_thread A d hm x m j k t le htk htj c y e
  rw [map_add, hy] at closed
  exact eq_neg_of_add_eq_zero_right closed

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "Q" => projectOrbit A d.basis (H)
local notation "W" => eventualKernel A d
local notation "C" => fullCut A d
local notation "Y" => principalOrbit A d
variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)

/-! ### The finite relation in quotient coordinates and the geometric block -/

include hm in
/-- **Finite image, trivial fibre.** In the coordinates `D_{m+j} × D_m` the image of
`(u, v) ↦ (Q(u+v), Q(pʲu+v))` has trivial fibre over `0`. It is the graph of a map of
degree one on the finite cut. -/
theorem image_fibre (m j k : ℕ) (le : M+k ≤ m) {u v : Quad A} (hu : u ∈ (W))
    (hv : p^k • v = 0) (h : (Q) (m+j) (u+v) = 0) : (Q) m (p^j • u + v) = 0 := by
  have := (cut_agree A d hm m j k le hu hv (W).zero_mem (smul_zero _)).mp
    (by rw [h, add_zero, map_zero])
  rwa [smul_zero, add_zero, map_zero] at this

/-- **The geometric block.** Take a scalar surface and any geometric group morphism `g` of
gap `j ≤ k`. On the image of `X[pʲ]` the matched cut and `g` differ by exactly
`Qₘ(v)`. -/
theorem geometric_block (sc : scalarEndomorphisms A) (m j k : ℕ) (le : M+k ≤ m) (hjk : j ≤ k)
    (g : (Y) (m+j) ⟶ (Y) m) [IsMonHom g] (v : Quad A) (hv : p^j • v = 0)
    (x : (C) (m+j) k) (e : (Q) (m+j) v = x.val) :
    (matchCut A d hm m j k le x).val - quotientReading A d g x.val = (Q) m v := by
  have hk : p^k • v = 0 := by
    rw [← Nat.sub_add_cancel hjk, pow_add, mul_smul, hv, smul_zero]
  rw [match_formula A d hm m j k le x (u := 0) (W).zero_mem hk (by rw [zero_add]; exact e),
    ← e, return_annihilates A d sc m j g v hv, smul_zero, zero_add, sub_zero]

/-- **Readout multiplier.** Here `e` is a scalar multiplying the matched readout, not the
degree of `g`. If the readout of a geometric morphism `g` of gap `j ≤ k` equals `e` times the
matched cut on the whole cut, then `e • X[pʲ] ⊆ Kₘ`. This consumes a lift identity and
constructs none. -/
theorem multiplier_block (sc : scalarEndomorphisms A) (m j k : ℕ) (le : M+k ≤ m) (hjk : j ≤ k)
    (g : (Y) (m+j) ⟶ (Y) m) [IsMonHom g] (e : ℕ)
    (lift : ∀ x : (C) (m+j) k, e • (matchCut A d hm m j k le x).val = quotientReading A d g x.val)
    (v : Quad A) (hv : p^j • v = 0) : e • v ∈ (K) m := by
  have hk : p^k • v = 0 := by
    rw [← Nat.sub_add_cancel hjk, pow_add, mul_smul, hv, smul_zero]
  have mem : (Q) (m+j) v ∈ (C) (m+j) k := by
    change p^k • (Q) (m+j) v = 0
    rw [← map_nsmul, hk, map_zero]
  have h := lift ⟨_, mem⟩
  rw [match_formula A d hm m j k le ⟨_, mem⟩ (u := 0) (W).zero_mem hk (by rw [zero_add]),
    smul_zero, zero_add, return_annihilates A d sc m j g v hv, ← map_nsmul] at h
  change (QuotientAddGroup.mk _ : _ ⧸ (K) m) = 0 at h
  exact (QuotientAddGroup.eq_zero_iff _).mp h

/-- A readout multiplier prime to `p` (not a geometric degree) absorbs the whole `pʲ`-torsion into `Kₘ`. -/
theorem unit_multiplier_block (sc : scalarEndomorphisms A) (m j k : ℕ) (le : M+k ≤ m) (hjk : j ≤ k)
    (g : (Y) (m+j) ⟶ (Y) m) [IsMonHom g] (e : ℕ) (cop : Nat.Coprime e p)
    (lift : ∀ x : (C) (m+j) k, e • (matchCut A d hm m j k le x).val = quotientReading A d g x.val)
    (v : Quad A) (hv : p^j • v = 0) : v ∈ (K) m := by
  have he := multiplier_block A d hm sc m j k le hjk g e lift v hv
  have cop' : Nat.Coprime e (p^j) := Nat.Coprime.pow_right j cop
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * e + b * (p^j : ℕ) = 1 := by
    refine ⟨Nat.gcdA e (p^j), Nat.gcdB e (p^j), ?_⟩
    have := Nat.gcd_eq_gcd_ab e (p^j)
    rw [cop'] at this
    push_cast at this ⊢
    linarith
  have : v = a • (e • v) + b • (p^j • v) := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul]
    push_cast at hab ⊢
    rw [hab, one_smul]
  rw [this, hv, smul_zero, add_zero]
  exact ((K) m).zsmul_mem he a

/-- **The fixed chain.** A geometric morphism of gap `j ≥ t` that agrees with the matched cut
on the depth-`t` thread kills the fast phase. -/
theorem chain_block (sc : scalarEndomorphisms A) (x : Index → Integral A p) (m j k t : ℕ)
    (le : M+k ≤ m) (hjk : j ≤ k) (htj : t ≤ j) (c : ℤ) (g : (Y) (m+j) ⟶ (Y) m) [IsMonHom g]
    (y : (C) (m+j) k) (e : (Q) (m+j) (c • strand A x t) = y.val)
    (agree : (matchCut A d hm m j k le y).val = quotientReading A d g y.val) :
    c • (Q) m (strand A x t) = 0 := by
  have hv : p^j • (c • strand A x t) = 0 := by
    rw [← Nat.sub_add_cancel htj, pow_add, mul_smul, smul_comm (p^t) c, strand_kill, smul_zero,
      smul_zero]
  have := geometric_block A d hm sc m j k le hjk g _ hv y e
  rw [agree, sub_self, map_zsmul] at this
  exact this.symm

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Betti CategoryTheory AlgebraicGeometry
noncomputable section

/-! ### Common-fibre trace of the signed source maps

The two source maps on `X × X` are `(u, v) ↦ u + v` to depth `m+j` and
`(u, v) ↦ pʲu + v` to depth `m`. The common fibre of the first map through `(u, v)`
consists of the points `(u + s, v − s)`. Along it the second map moves by `(pʲ − 1)s`.
Summing over a finite fibre direction `C` gives `|C|` times the value plus
`(pʲ − 1) Σ_C s`, and `2 Σ_C s = 0`. -/

theorem fibre_shift {G : Type*} [AddCommGroup G] (j : ℕ) (p : ℕ) (u v s : G) :
    p^j • (u + s) + (v - s) = (p^j • u + v) + ((p^j : ℤ) - 1) • s := by
  have e : ((p:ℤ)^j) • s = p^j • s := by rw [← Nat.cast_pow, natCast_zsmul]
  rw [sub_smul, one_smul, e, smul_add]; abel

theorem fibre_trace {G : Type*} [AddCommGroup G] (C : AddSubgroup G) [Fintype C] (a : G)
    (c : ℤ) :
    ∑ s : C, (a + c • (s : G)) = Fintype.card C • a + c • ∑ s : C, (s : G) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Finset.smul_sum]

theorem fibre_sum_two {G : Type*} [AddCommGroup G] (C : AddSubgroup G) [Fintype C] :
    2 • ∑ s : C, (s : G) = 0 := by
  have h : ∑ s : C, (s : G) = ∑ s : C, ((-s : C) : G) :=
    (Fintype.sum_equiv (Equiv.neg C) _ _ (fun _ => rfl)).symm
  simp only [AddSubgroup.coe_neg, Finset.sum_neg_distrib] at h
  rw [two_nsmul]
  nth_rewrite 2 [h]
  exact add_neg_cancel _

/-- **The trace along the signed fibre.** Summing the second source map over a finite
fibre direction `C` gives `|C|` times the signed value plus a term killed by `2`. The
multiplicity `|C|` does not cancel. -/
theorem signed_trace {G : Type*} [AddCommGroup G] (C : AddSubgroup G) [Fintype C]
    (j p : ℕ) (u v : G) :
    ∑ s : C, (p^j • (u + (s : G)) + (v - (s : G))) =
      Fintype.card C • (p^j • u + v) + ((p^j : ℤ) - 1) • ∑ s : C, (s : G) := by
  simp only [fibre_shift]
  exact fibre_trace C _ _

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
