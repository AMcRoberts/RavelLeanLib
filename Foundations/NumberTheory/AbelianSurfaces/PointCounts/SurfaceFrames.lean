import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfacePopulation
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AdelicContinuity

/-! The frame relations forced by a left-level invariant finite profile. -/
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.Cusp Scalar.Discrete Scalar.Places NumberField Matrix
open scoped Classical NumberField.AdeleRing
noncomputable section

theorem upper_change {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (a b : R) : baseChange φ (upper a b) = upper (φ a) (φ b) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change (upperMatrix a b).map φ = upperMatrix (φ a) (φ b)
    have h : (upperPlane a b).map φ = upperPlane (φ a) (φ b) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [upperPlane]
    rw [upperMatrix,upperMatrix,Matrix.fromBlocks_map,h,
      Matrix.map_one _ (map_zero _) (map_one _),Matrix.map_zero _ (map_zero _)]
  exact map_one (Units.map φ.toMonoidHom)

theorem upper_cont {R X : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [TopologicalSpace X] {a b : X → R} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => upper (a x) (b x)) := by
  have mat {c d : X → R} (hc : Continuous c) (hd : Continuous d) :
      Continuous (fun x => upperMatrix (c x) (d x)) := by
    apply continuous_matrix
    intro i j
    cases i <;> cases j
    · exact continuous_const
    · rename_i i j
      fin_cases i <;> fin_cases j
      · exact hc
      · exact hd
      · exact hd
      · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  apply continuous_induced_rng.mpr
  apply continuous_prodMk.mpr
  exact ⟨Units.continuous_iff.mpr ⟨mat ha hb,mat ha.neg hb.neg⟩,continuous_const⟩

theorem integral_shear (K : Subgroup FiniteG) (op : IsOpen (K : Set FiniteG)) :
    ∃ a : ℚ, a ≠ 0 ∧ finiteMap ℚ (upper (a+a) 0) ∈ K := by
  have := QuotientGroup.discreteTopology op
  let F := fun x : 𝔸ᶠ[ℚ] => (QuotientGroup.mk (upper x 0) : FiniteG ⧸ K)
  have cont : Continuous F := continuous_quotient_mk'.comp (upper_cont continuous_id continuous_const)
  let B := F '' (intSubring ℚ : Set 𝔸ᶠ[ℚ])
  have fin : B.Finite := ((intSubring_isCompact ℚ).image cont).finite_of_discrete
  let H : ℕ → ↥B := fun n => ⟨F n, n, natCast_mem (intSubring ℚ) n, rfl⟩
  let := fin.fintype
  obtain ⟨n,m,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite H
  have hh : F n = F m := congrArg Subtype.val eq
  let d : ℚ := (m:ℚ) - n
  have nz : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne.symm)
  refine ⟨d/2,div_ne_zero nz (by norm_num),?_⟩
  have step : (upper (n : 𝔸ᶠ[ℚ]) 0)⁻¹ * upper (m : 𝔸ᶠ[ℚ]) 0 ∈ K := QuotientGroup.eq.mp hh
  rw [show d/2 + d/2 = d by ring]
  have e : finiteMap ℚ (upper d 0) = (upper (n : 𝔸ᶠ[ℚ]) 0)⁻¹ * upper (m : 𝔸ᶠ[ℚ]) 0 := by
    rw [eq_inv_mul_iff_mul_eq,finiteMap,upper_change,upper_add]
    simp only [d,map_zero,map_sub,map_natCast,add_zero,add_sub_cancel]
  rw [e]
  exact step

private theorem loc_cont : Continuous (localized Rat.isReal_infinitePlace) := by
  apply continuous_pi
  intro v
  rw [Subsingleton.elim v Rat.infinitePlace]
  have h := (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
    Rat.isReal_infinitePlace).isEmbedding
  apply h.continuous_iff.mpr
  have e : InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace ∘
      (fun x => localized Rat.isReal_infinitePlace x Rat.infinitePlace) = id := by
    funext x
    simp [localized]
    exact (insertReal Rat.isReal_infinitePlace).symm_apply_apply x
  rw [e]
  exact continuous_id

private theorem loc_rat (x : ℚ) :
    localized Rat.isReal_infinitePlace x = algebraMap ℚ (InfiniteAdeleRing ℚ) x := by
  funext v
  rw [Subsingleton.elim v Rat.infinitePlace]
  apply (InfinitePlace.Completion.extensionEmbedding Rat.infinitePlace).injective
  change infiniteRead Rat.infinitePlace (localized Rat.isReal_infinitePlace x) =
    infiniteRead Rat.infinitePlace (algebraMap ℚ (InfiniteAdeleRing ℚ) x)
  rw [read_localized]
  simp

theorem origin_rat (x y : ℚ) : origin x y = archMap ℚ (upper x y) := by
  rw [origin,loc_rat,loc_rat,archMap,upper_change]

theorem origin_cont : Continuous (fun xy : ℝ × ℝ => origin xy.1 xy.2) :=
  upper_cont (loc_cont.comp continuous_fst) (loc_cont.comp continuous_snd)

variable (K : Subgroup FiniteG) (f : sections K) (x y : ℝ)

theorem level_fixed (g d : Rational ℚ)
    (left : ∀ b, f.val (point (origin x y)) ((finiteMap ℚ d)⁻¹*b) =
      f.val (point (origin x y)) b) :
    f.val (point (archMap ℚ (g*d) * origin x y)) 1 =
      f.val (point (archMap ℚ g * origin x y)) 1 := by
  have atRat (r : Rational ℚ) : f.val (point (archMap ℚ r * origin x y)) 1 =
      f.val (point (origin x y)) (finiteMap ℚ r)⁻¹ := by
    simpa only [mul_inv_cancel] using f.property.1 r (origin x y) (finiteMap ℚ r)⁻¹
  rw [atRat,atRat,map_mul,_root_.mul_inv_rev]
  exact left _

theorem level_both (left : ∀ k : K, ∀ b, f.val (point (origin x y)) (k.val*b) =
      f.val (point (origin x y)) b)
    (g d : Rational ℚ) (mem : finiteMap ℚ d ∈ K) :
    f.val (point (archMap ℚ (g*d) * origin x y)) 1 =
      f.val (point (archMap ℚ g * origin x y)) 1 := by
  exact level_fixed K f x y g d (left ⟨_,K.inv_mem mem⟩)

/-- Only the one inverse shear that occurs in the conjugation is needed. -/
theorem frame_equality_of_shear (cont : Continuous (fun a : Arch ℚ => f.val (point a) 1))
    (k : Rational ℚ) (t : ℚ) (mem : finiteMap ℚ (upper t 0) ∈ K)
    (left : ∀ b, f.val (point (origin x y)) ((finiteMap ℚ (upper t 0))⁻¹*b) =
      f.val (point (origin x y)) b) :
    f.val (point (origin x y * archMap ℚ (upper t 0 * k * upper t 0))) 1 =
      f.val (point (origin x y * archMap ℚ k)) 1 := by
  let d : Rational ℚ := upper t 0
  let a := origin x y
  let F := fun g : Arch ℚ => f.val (point g) 1
  let G := fun u : ℝ × ℝ => origin u.1 u.2 * archMap ℚ k * (origin u.1 u.2)⁻¹
  have co : Continuous G := (origin_cont.mul continuous_const).mul origin_cont.inv
  have close : IsClosed {u : ℝ × ℝ | F (G u * archMap ℚ d * a) = F (G u * a)} :=
    isClosed_eq (cont.comp ((co.mul continuous_const).mul continuous_const))
      (cont.comp (co.mul continuous_const))
  have dense : DenseRange (fun r : ℚ × ℚ => ((r.1 : ℝ),(r.2 : ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have inside : Set.range (fun r : ℚ × ℚ => ((r.1 : ℝ),(r.2 : ℝ))) ⊆
      {u | F (G u * archMap ℚ d * a) = F (G u * a)} := by
    rintro _ ⟨⟨r,s⟩,rfl⟩
    let h := upper r s * k * (upper r s)⁻¹
    have rat : G (r,s) = archMap ℚ h := by
      simp only [G,h,origin_rat,map_mul,map_inv]
    change F (G (r,s) * archMap ℚ d * a) = F (G (r,s) * a)
    rw [rat,← map_mul]
    exact level_fixed K f x y h d left
  have mid : F (G (x,y) * archMap ℚ d * a) = F (G (x,y) * a) :=
    closure_minimal inside close (dense (x,y))
  have commute : archMap ℚ d * a = a * archMap ℚ d := by
    simp only [a,d,origin,archMap,upper_change,upper_add,add_comm]
  have adj : G (x,y) * a = a * archMap ℚ k := inv_mul_cancel_right _ _
  rw [mul_assoc,commute,← mul_assoc,adj] at mid
  have fixed (g : Arch ℚ) : F (archMap ℚ d * g) = F g := by
    have m := f.property.1 d g 1
    rw [mul_one] at m
    have h := f.property.2.1 (point (archMap ℚ d * g)) 1 _ mem
    rw [one_mul] at h
    exact h.symm.trans m
  change F (a * archMap ℚ (d*k*d)) = F (a * archMap ℚ k)
  rw [map_mul,map_mul,← mul_assoc,← mul_assoc,← commute,mul_assoc,mul_assoc,fixed]
  simpa only [mul_assoc] using mid

theorem frame_equality (cont : Continuous (fun a : Arch ℚ => f.val (point a) 1))
    (left : ∀ k : K, ∀ b, f.val (point (origin x y)) (k.val*b) = f.val (point (origin x y)) b)
    (k : Rational ℚ) (t : ℚ) (mem : finiteMap ℚ (upper t 0) ∈ K) :
    f.val (point (origin x y * archMap ℚ (upper t 0 * k * upper t 0))) 1 =
      f.val (point (origin x y * archMap ℚ k)) 1 := by
  exact frame_equality_of_shear K f x y cont k t mem (left ⟨_,K.inv_mem mem⟩)

#print axioms integral_shear
#print axioms frame_equality
end
end Foundations.NumberTheory.AbelianSurfaces.ATG
