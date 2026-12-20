/- Ravel Project, various models
The fourth power in the quotient estimate comes from two horizontal
coordinates and one central coordinate. No index of a lattice is used. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TranslatedVolume
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Set MeasureTheory Topology Betti
open scoped Pointwise ENNReal
noncomputable section
variable {G : Type} [Group G]
    (U : ℝ → ℝ → ℝ → G)
    (law : ∀ x y z a b c, U x y z * U a b c = U (x+a) (y+b) (z+c-y*a+x*b))

def box (x y z : ℝ) : Prop := |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1

def thick (K : Set G) : Set G :=
  {g | ∃ x y z, box x y z ∧ ∃ k ∈ K, g = U x y z * k}

include law in
theorem group_cover (n : ℕ) (x y z : ℝ) (h : box x y z) :
    ∃ i ∈ centers n, ∃ a b c, box a b c ∧
      U (n*x) (n*y) ((n:ℝ)^2*z) = U i.1 i.2.1 i.2.2 * U a b c := by
  obtain ⟨hx,hy,hz⟩ := h
  have scale (t u : ℝ) (ht : 0 ≤ t) (hu : |u| ≤ 1) : |t*u| ≤ t := by
    rw [abs_mul,abs_of_nonneg ht]; exact mul_le_of_le_one_right ht hu
  obtain ⟨⟨i,j,k⟩,mem,ha,hb,hc⟩ := cover_dilated n _ _ _
    (scale _ x (by positivity) hx) (scale _ y (by positivity) hy)
    (scale _ z (by positivity) hz)
  have bd {w : ℝ} (hw : w ∈ Ico (0:ℝ) 1) : |w| ≤ 1 :=
    (abs_of_nonneg hw.1).le.trans hw.2.le
  refine ⟨(i,j,k),mem,_,_,_,⟨bd ha,bd hb,bd hc⟩,?_⟩
  rw [law]
  dsimp
  congr 1 <;> ring

theorem thick_compact [TopologicalSpace G] [IsTopologicalGroup G]
    (cu : Continuous (fun p : ℝ × ℝ × ℝ => U p.1 p.2.1 p.2.2))
    {K : Set G} (hk : IsCompact K) : IsCompact (thick U K) := by
  let I := Icc (-1:ℝ) 1
  let V := (fun p : ℝ × ℝ × ℝ => U p.1 p.2.1 p.2.2) '' (I ×ˢ (I ×ˢ I))
  have cv : IsCompact V :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image cu
  have e : thick U K = V * K := by
    ext g
    constructor
    · rintro ⟨x,y,z,⟨hx,hy,hz⟩,k,hk,rfl⟩
      exact mul_mem_mul (show U x y z ∈ V from
        ⟨(x,y,z),⟨abs_le.mp hx,abs_le.mp hy,abs_le.mp hz⟩,rfl⟩) hk
    · rintro ⟨_,⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,rfl⟩,k,hk,rfl⟩
      exact ⟨x,y,z,⟨abs_le.mpr hx,abs_le.mpr hy,abs_le.mpr hz⟩,k,hk,rfl⟩
  rw [e]; exact cv.mul hk

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G]
  (N : Subgroup G) [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]
  (dg : Measure G) [IsFiniteMeasureOnCompacts dg] [dg.IsMulRightInvariant]
  (m : Measure (G ⧸ N)) [IsFiniteMeasureOnCompacts m]
  [m.IsOpenPosMeasure] [SMulInvariantMeasure G (G ⧸ N) m]

include law in
theorem packed_volume
    (cu : Continuous (fun p : ℝ × ℝ × ℝ => U p.1 p.2.1 p.2.2))
    (a : ℕ → G) (scale : ∀ n : ℕ, 1 ≤ n → ∀ x y z,
      a n * U x y z * (a n)⁻¹ = U (n*x) (n*y) ((n:ℝ)^2*z))
    (pres : ∀ n, 1 ≤ n → ∀ x y z : ℝ, ∀ E : Set G,
      dg ((fun b => ((a n)⁻¹ * U x y z)⁻¹ * b) ⁻¹' E) = dg E)
    {S : Set (G ⧸ N)} (hs : IsCompact S) {K L : Set G} (hl : IsCompact L)
    (stable : ∀ n, 1 ≤ n → ∀ k ∈ K, a n * k * (a n)⁻¹ ∈ L) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ S,
      (dg.restrict (thick U K)).map (fun b : G => (b*(a n)⁻¹) • x) ≤
        ((n:ℝ≥0∞)^4 * C) • m := by
  obtain ⟨c,fin,small⟩ := uniform_volume N dg m hs (thick_compact U cu hl)
  refine ⟨63*c,ENNReal.mul_ne_top (by norm_num) fin,fun n hn x hx => ?_⟩
  let δ := fun i : ℤ × ℤ × ℤ => U i.1 i.2.1 i.2.2
  have cover : ∀ b ∈ thick U K, ∃ i ∈ centers n, ∃ k ∈ thick U L,
      a n * b * (a n)⁻¹ = δ i * k := by
    rintro _ ⟨p,q,r,h,k,hk,rfl⟩
    obtain ⟨i,hi,u,v,w,hu,e⟩ := group_cover U law n p q r h
    refine ⟨i,hi,U u v w * (a n * k * (a n)⁻¹),
      ⟨u,v,w,hu,_,stable n hn k hk,rfl⟩,?_⟩
    rw [← mul_assoc (δ i),show δ i * U u v w = _ from e.symm,← scale n hn]
    group
  apply (translated_patch dg m (centers n) δ _ _ (a n) x c (fun i => pres n hn i.1 i.2.1 i.2.2) (small x hx) cover).trans
  have count : ((centers n).card : ℝ≥0∞) ≤ (n:ℝ≥0∞)^4 * 63 := by
    rw [mul_comm]
    exact_mod_cast centers_bound n hn
  refine Measure.le_iff.mpr fun E _ => ?_
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc ((n:ℝ≥0∞)^4) 63 c];
    exact mul_le_mul_left (mul_le_mul_left count _) _
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
