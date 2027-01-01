import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicGlobalCentre

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places
open NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "G" => GL (Fin n) 𝔸[ℚ]

def source (n : ℕ) [NeZero n] : space n :=
  if hn : 1 < n then centred w hn else
    ⟨fun _ => 1,continuous_const,⟨1,fun _ => norm_one.le⟩,fun _ _ => rfl,by
      intro meas borel μ haar k lo hi
      exact (hn (lt_of_le_of_lt lo hi)).elim⟩

theorem source_one : (source w n).val 1 = 1 := by
  unfold source
  split
  · exact centred_one w _
  rfl

theorem source_good (p : LocalHecke.Prime) (ne : p ≠ w) :
    IsUnramified p (source w n).val := by
  unfold source
  split
  · exact centred_good w _ p ne
  exact fun _ _ _ => rfl

theorem source_fixed (k : G) (h : Quiet w k) (g : G) :
    (source w n).val (g*k) = (source w n).val g := by
  unfold source
  split
  · rename_i hn
    have ht1 : ht k = 1 := by
      rw [ht_compact _ h.2.1,h.1,map_one,Units.val_one,abs_one]
    exact radial_unit _ k ht1 (packet_quiet w hn k h) g
  rfl

theorem source_centre (p : LocalHecke.Prime) (g : G) :
    (source w n).val (g * centralStep n p) = (source w n).val g := by
  unfold source
  split
  · exact centred_global w _ _ _
  rfl

omit [NeZero n] in
theorem centre_comm (p : LocalHecke.Prime) (g : G) :
    centralStep n p * g = g * centralStep n p := by
  apply joint
  · rw [map_mul,map_mul,centralStep,arch_one,one_mul,mul_one]
  rw [map_mul,map_mul,centralStep,matrix_at]
  apply finite_slide
  exact (Subgroup.mem_center_iff.mp (central_matrix p n) _).symm

def sourceOrbit (S : Finset LocalHecke.Prime) : Submodule ℂ (space n) :=
  Submodule.span ℂ (Set.range (fun rs : List (HeckeConstraint n S) => word rs (source w n)))

theorem source_preserve (r : HeckeConstraint n S) :
    ∀ φ ∈ sourceOrbit (n:=n) w S, sheets r φ ∈ sourceOrbit w S := by
  intro φ hφ
  change φ ∈ Submodule.span ℂ _ at hφ
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨rs,rfl⟩ := hx
    exact Submodule.subset_span ⟨r :: rs,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem source_word_good (hw : w ∈ S)
    (p : LocalHecke.Prime) (hp : p ∉ S) (rs : List (HeckeConstraint n S)) :
    IsUnramified p (word rs (source w n)).val := by
  induction rs with
  | nil => exact source_good w p (fun h => hp (h.symm ▸ hw))
  | cons r rs ih => exact compact_transport r p _ ih

theorem source_orbit_good (hw : w ∈ S)
    (p : LocalHecke.Prime) (hp : p ∉ S) (φ : space n) (mem : φ ∈ sourceOrbit w S) :
    IsUnramified p φ.val := by
  change φ ∈ Submodule.span ℂ _ at mem
  induction mem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨rs,rfl⟩ := hx
    exact source_word_good w hw p hp rs
  | zero => exact fun _ _ _ => rfl
  | add a b _ _ ha hb =>
    exact fun k hk g => congrArg₂ (· + ·) (ha k hk g) (hb k hk g)
  | smul c a _ ha =>
    exact fun k hk g => congrArg (c * ·) (ha k hk g)

theorem source_top (hw : w ∈ S) (r : HeckeConstraint n S) (hr : r.j = n) :
    sheets r (source w n) = source w n := by
  apply Subtype.ext
  funext g
  exact (central_action r hr _ (source_good w r.p (fun e => r.hp (e.symm ▸ hw))) g).trans
    (source_centre w r.p g)

theorem source_comm (hw : w ∈ S) (r t : HeckeConstraint n S)
    (φ : space n) (mem : φ ∈ sourceOrbit w S) :
    sheets r (sheets t φ) = sheets t (sheets r φ) := by
  by_cases same : r.p = t.p
  · exact same_place r t same φ (source_orbit_good w hw _ r.hp φ mem)
  exact LinearMap.congr_fun (independent_places r t same).eq φ

#print axioms source_top
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
