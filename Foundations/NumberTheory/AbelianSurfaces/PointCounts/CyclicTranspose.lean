import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSpherical
import Mathlib.LinearAlgebra.FreeModule.PID

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix ATG PointCounts.GlobalGLn PointCounts.GLOrbitTransport Scalar Scalar.Betti
open scoped Classical Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

section Integral
variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {n : ℕ}
local notation "I" => Fin n
local notation "V" => (Fin n → R)
local notation "M" => Matrix (Fin n) (Fin n) R

def frame (b : Module.Basis I R V) : GL I R :=
  let e := Pi.basisFun R I
  ⟨e.toMatrix b,b.toMatrix e,e.toMatrix_mul_toMatrix_flip b,b.toMatrix_mul_toMatrix_flip e⟩

omit [IsDomain R] [IsPrincipalIdealRing R] in
theorem frame_entry (b : Module.Basis I R V) (i j : I) :
    (frame b).val i j = b j i := by
  simp [frame,Module.Basis.toMatrix_apply]

def flipGL (a : GL I R) : GL I R :=
  ⟨a.valᵀ,a.invᵀ,by rw [← transpose_mul,a.inv_val,transpose_one],
    by rw [← transpose_mul,a.val_inv,transpose_one]⟩

theorem smith_flip (a : M) (nz : a.det ≠ 0) :
    ∃ l r : GL I R, aᵀ = l.val * a * r.val := by
  let F := a.mulVecLin
  let E := LinearEquiv.ofInjective F (Matrix.mulVec_injective_of_det_ne_zero nz)
  obtain ⟨b,d,u,eq⟩ := Submodule.exists_smith_normal_form_of_rank_eq
    (Pi.basisFun R I) E.finrank_eq.symm
  let c := u.map E.symm
  have ev (j : I) : F (c j) = d j • b j := by
    have h := congrArg Subtype.val (E.apply_symm_apply (u j))
    exact h.trans (eq j)
  let B := frame b
  let C := frame c
  have ac : a * C.val = B.val * diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [B,C,Matrix.mul_apply,frame_entry]
    exact (congrFun (ev j) i).trans (mul_comm _ _)
  have diag : B.inv * a * C.val = diagonal d := by
    rw [mul_assoc,ac,← mul_assoc,B.inv_val,one_mul]
  have rev := congrArg Matrix.transpose diag
  rw [transpose_mul,transpose_mul,diagonal_transpose] at rev
  refine ⟨flipGL C⁻¹ * B⁻¹,C * flipGL B,?_⟩
  change aᵀ = C.invᵀ * B.inv * a * (C.val * B.valᵀ)
  calc
    aᵀ = C.invᵀ * (C.valᵀ * (aᵀ * B.invᵀ)) * B.valᵀ := by
      rw [← mul_assoc C.invᵀ,← transpose_mul,C.val_inv,transpose_one,one_mul,
        mul_assoc,← transpose_mul,B.val_inv,transpose_one,mul_one]
    _ = _ := by rw [rev,← diag]; simp only [mul_assoc]
end Integral

variable (p : LocalHecke.Prime) {n : ℕ}
local notation "K" => glK p n
local notation "O" => LocalInt p

theorem flip_mem (a : LocalGL p n) (ha : a ∈ K) : flipGL a ∈ K :=
  ⟨fun i j => ha.1 j i,fun i j => ha.2 j i⟩

theorem flip_class (a : LocalGL p n) (ha : ∀ i j, a.val i j ∈ O) :
    DoubleCoset.mk K K a = DoubleCoset.mk K K (flipGL a) := by
  let A : Matrix (Fin n) (Fin n) O := of fun i j => ⟨a.val i j,ha i j⟩
  have nz : A.det ≠ 0 := by
    intro h
    have d := (algebraMap O (LocalField p)).map_det A
    rw [h,map_zero] at d
    exact a.det.ne_zero d.symm
  obtain ⟨l,r,eq⟩ := smith_flip A nz
  let up := GeneralLinearGroup.map (algebraMap O (LocalField p)) (n:=Fin n)
  have mem (b : GL (Fin n) O) : up b ∈ K := ⟨fun i j => (b.val i j).property,
    fun i j => (b.inv i j).property⟩
  rw [DoubleCoset.eq]
  refine ⟨up l,mem l,up r,mem r,?_⟩
  apply Units.ext
  have lifted := congrArg (liftMat p) eq
  rw [map_mul,map_mul] at lifted
  exact lifted

local notation "G" => LocalGL p n

theorem flip_mul (a b : G) : flipGL (a*b) = flipGL b * flipGL a :=
  Units.ext (Matrix.transpose_mul _ _)
theorem flip_inv (a : G) : flipGL a⁻¹ = (flipGL a)⁻¹ := Units.ext rfl
theorem flip_twice (a : G) : flipGL (flipGL a) = a := Units.ext rfl

end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut.Paths
open ATG Scalar Scalar.Betti
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {G : Type} [Group G] (K : Subgroup G)
def tile (x : G) (s : Sheets K x) := s.out.val * x
def endpt (x y : G) (u : Sheets K x × Sheets K y) : G ⧸ K :=
  QuotientGroup.mk (tile K x u.1 * tile K y u.2)

theorem path_inj (x y : G) {u v : Sheets K x × Sheets K y}
    (h : endpt K x y u = endpt K x y v)
    (m : (tile K x u.1)⁻¹ * tile K x v.1 ∈ K) : u = v := by
  have firstEq : u.1 = v.1 := column_injective K x (QuotientGroup.eq.mpr m)
  apply Prod.ext firstEq
  apply column_injective K y
  apply QuotientGroup.eq.mpr
  unfold endpt at h
  rw [firstEq,QuotientGroup.eq,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left] at h
  exact h

variable (θ : G → G) (revMul : ∀ a b, θ (a*b) = θ b * θ a)
  (revMem : ∀ a ∈ K, θ a ∈ K) (revInv : ∀ a, θ a⁻¹ = (θ a)⁻¹)
  (revRev : ∀ a, θ (θ a) = a)

include revMul revMem in
theorem backwards (x y g l r : G) (hl : l ∈ K) (hr : r ∈ K)
    (cx : θ x = x) (cy : θ y = y) (rev : θ g = l*g*r)
    (u : Sheets K x × Sheets K y) (hu : endpt K x y u = QuotientGroup.mk g) :
    ∃ v : Sheets K y × Sheets K x, endpt K y x v = QuotientGroup.mk g ∧
      column K y v.1 = QuotientGroup.mk (l⁻¹ * θ ((tile K x u.1)⁻¹*g)) := by
  let a := tile K x u.1
  let b := a⁻¹ * g
  let c := l⁻¹ * θ b
  have m : (tile K y u.2)⁻¹ * b ∈ K := by
    rw [endpt,QuotientGroup.eq,_root_.mul_inv_rev,mul_assoc] at hu
    exact hu
  have cls : DoubleCoset.mk K K y = DoubleCoset.mk K K c := by
    let d := (tile K y u.2)⁻¹ * b
    have bd : b = u.2.out.val * y * d := (mul_inv_cancel_left (tile K y u.2) b).symm
    rw [DoubleCoset.eq]
    refine ⟨l⁻¹ * θ d,K.mul_mem (K.inv_mem hl) (revMem d m),
      θ u.2.out.val,revMem _ u.2.out.property,?_⟩
    unfold c
    rw [bd,revMul _ d,revMul u.2.out.val y,cy]
    simp only [mul_assoc]
  obtain ⟨s,hs⟩ := (column_iff K y c).mpr cls
  have sm : (tile K y s)⁻¹ * c ∈ K := QuotientGroup.eq.mp hs
  have back : c * θ a * r⁻¹ = g := by
    unfold c b
    rw [mul_assoc l⁻¹,← revMul,mul_inv_cancel_left,rev,← mul_assoc l⁻¹,
      inv_mul_cancel_left,mul_inv_cancel_right]
  have cls' : DoubleCoset.mk K K x = DoubleCoset.mk K K ((tile K y s)⁻¹ * g) := by
    rw [DoubleCoset.eq]
    refine ⟨_,sm,θ u.1.out.val * r⁻¹,
      K.mul_mem (revMem _ u.1.out.property) (K.inv_mem hr),?_⟩
    exact (congrArg ((tile K y s)⁻¹ * ·) back.symm).trans (by
      unfold a tile
      rw [revMul,cx]
      simp only [mul_assoc])
  obtain ⟨t,ht⟩ := (column_iff K x _).mpr cls'
  refine ⟨(s,t),?_,hs⟩
  change QuotientGroup.mk (tile K y s * tile K x t) = (QuotientGroup.mk g : G ⧸ K)
  rw [QuotientGroup.eq,_root_.mul_inv_rev,mul_assoc]
  exact QuotientGroup.eq.mp ht

include revMul revMem revInv revRev in
theorem reverse_injective (g l a b : G)
    (eq : (QuotientGroup.mk (l⁻¹ * θ (a⁻¹*g)) : G ⧸ K) =
      QuotientGroup.mk (l⁻¹ * θ (b⁻¹*g))) : a⁻¹ * b ∈ K := by
  rw [QuotientGroup.eq,revMul,revMul,← mul_assoc l⁻¹ (θ g) (θ a⁻¹),← mul_assoc l⁻¹ (θ g) (θ b⁻¹),
    _root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left,revInv,revInv,inv_inv] at eq
  have h := revMem _ eq
  rw [revMul,revInv,revRev,revRev] at h
  exact K.inv_mem_iff.mp (by rw [_root_.mul_inv_rev,inv_inv]; exact h)

include revMul revMem revInv revRev in
theorem reverse_paths (x y : G) [Fintype (Sheets K x)] [Fintype (Sheets K y)]
    (fixed : ∀ u, DoubleCoset.mk K K (endpt K x y u).out = DoubleCoset.mk K K (θ (endpt K x y u).out)) (cx : θ x = x) (cy : θ y = y) :
    ∃ e : (Sheets K x × Sheets K y) ≃ (Sheets K y × Sheets K x),
      ∀ u, endpt K y x (e u) = endpt K x y u := by
  have pick (q : G ⧸ K) : ∃ l r : K, (∃ u, endpt K x y u = q) →
      θ q.out = l.val * q.out * r.val := by
    by_cases ok : ∃ u, endpt K x y u = q
    · obtain ⟨u,rfl⟩ := ok
      obtain ⟨l,hl,r,hr,eq⟩ := (DoubleCoset.eq _ _ _ _).mp (fixed u)
      exact ⟨⟨l,hl⟩,⟨r,hr⟩,fun _ => eq⟩
    exact ⟨1,1,fun h => (ok h).elim⟩
  choose l r rev using pick
  have step (u : Sheets K x × Sheets K y) :
      ∃ v : Sheets K y × Sheets K x, endpt K y x v = endpt K x y u ∧
        column K y v.1 = QuotientGroup.mk ((l (endpt K x y u)).val⁻¹ *
          θ ((tile K x u.1)⁻¹ * (endpt K x y u).out)) := by
    let q := endpt K x y u
    obtain ⟨v,hv,h⟩ := backwards K θ revMul revMem x y q.out _ _ (l q).property (r q).property cx cy
      (rev q ⟨u,rfl⟩) u (Quotient.out_eq' q).symm
    exact ⟨v,hv.trans (Quotient.out_eq' q),h⟩
  choose f hf mid using step
  have inj : Function.Injective f := by
    intro u v eq
    have same := (hf u).symm.trans ((congrArg (endpt K y x) eq).trans (hf v))
    apply path_inj K x y same
    have h := mid u
    rw [eq,same] at h
    exact reverse_injective K θ revMul revMem revInv revRev _ _ _ _ (h.symm.trans (mid v))
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,Fintype.card_congr (Equiv.prodComm _ _)⟩
  exact ⟨Equiv.ofBijective f bij,hf⟩

end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut.Paths
namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix ATG PointCounts.GlobalGLn PointCounts.GLOrbitTransport Paths Scalar Scalar.Betti
open scoped Classical Matrix
noncomputable section
set_option autoImplicit false
variable (p : LocalHecke.Prime) {n : ℕ}
local notation "K" => glK p n
local notation "O" => LocalInt p
local notation "G" => LocalGL p n
def whole (a : G) := ∀ i j, a.val i j ∈ O

theorem whole_mul {a b : G} (ha : whole p a) (hb : whole p b) : whole p (a*b) := by
  intro i j
  rw [Units.val_mul,Matrix.mul_apply]
  exact (LocalInt p).sum_mem fun k _ => mul_mem (ha i k) (hb k j)

theorem endpoint_whole (x y : G) (hx : whole p x) (hy : whole p y)
    (u : Sheets K x × Sheets K y) : whole p (endpt K x y u).out := by
  let a := tile K x u.1 * tile K y u.2
  have h : whole p a := whole_mul p
    (whole_mul p u.1.out.property.1 hx) (whole_mul p u.2.out.property.1 hy)
  have hm : a⁻¹ * (endpt K x y u).out ∈ K :=
    QuotientGroup.eq.mp (Quotient.out_eq' (endpt K x y u)).symm
  have prod := whole_mul p h hm.1
  rw [mul_inv_cancel_left] at prod
  exact prod

theorem fundamental_whole (n j : ℕ) : whole p (glHecke p n j) := by
  intro i k
  change (diagonal (fun i : Fin n => (if i.val < j then localPi p else 1).val)) i k ∈ O
  by_cases h : i = k
  · subst k
    rw [diagonal_apply_eq]
    split
    · exact localPi_mem_int p
    · exact (LocalInt p).one_mem
  rw [diagonal_apply_ne _ h]
  exact (LocalInt p).zero_mem

theorem fundamental_flip (n j : ℕ) : flipGL (glHecke p n j) = glHecke p n j :=
  Units.ext (diagonal_transpose _)

theorem switch_sum (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) (f : G → ℂ)
    (right : ∀ a k, k ∈ K → f (a*k) = f a) :
    let x := glHecke p n i
    let y := glHecke p n j
    let _ := localSheetsGLFintype p n i hi
    let _ := localSheetsGLFintype p n j hj
    ∑ s : Sheets K x, ∑ t : Sheets K y, f (tile K x s * tile K y t) =
      ∑ t : Sheets K y, ∑ s : Sheets K x, f (tile K y t * tile K x s) := by
  intro x y instX instY
  obtain ⟨e,he⟩ := reverse_paths K flipGL (flip_mul p) (flip_mem p) (flip_inv p)
    (flip_twice p) x y (fun u => flip_class p _ (endpoint_whole p x y
      (fundamental_whole p n i) (fundamental_whole p n j) u))
    (fundamental_flip p n i) (fundamental_flip p n j)
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  refine Eq.trans ?_ (e.sum_comp (fun v => f (tile K y v.1 * tile K x v.2)))
  apply Finset.sum_congr rfl
  intro u _
  have h := QuotientGroup.eq.mp (he u)
  have eq := right (tile K y (e u).1 * tile K x (e u).2) _ h
  rw [mul_inv_cancel_left] at eq
  exact eq

open PointCounts.GlobalGLn.Challenge RamanujanBound.Statement NumberField
open scoped NumberField.AdeleRing

theorem same_place {S : Finset LocalHecke.Prime} (r t : HeckeConstraint n S)
    (same : r.p = t.p) (φ : space n) (h : IsUnramified r.p φ.val) :
    sheets r (sheets t φ) = sheets t (sheets r φ) := by
  obtain ⟨u,hu,a,ha,i,li,hi,g⟩ := r
  obtain ⟨v,hv,b,hb,j,lj,hj,z⟩ := t
  change u = v at same
  subst v
  apply Subtype.ext
  funext x
  let _ := localSheetsGLFintype u n i hi
  let _ := localSheetsGLFintype u n j hj
  let f := fun m : LocalGL u n => φ.val (x * matrixAt u m)
  have right (m k : LocalGL u n) (hk : k ∈ glK u n) : f (m*k) = f m := by
    unfold f
    rw [map_mul,← mul_assoc,h k (by rw [compact_eq]; exact hk)]
  have s := switch_sum u i j hi hj f right
  simp only [f,map_mul (matrixAt u),← mul_assoc] at s
  simp only [read_sheets]
  exact s

theorem commute_on_orbit [NeZero n] {S : Finset LocalHecke.Prime}
    (w : LocalHecke.Prime) (hw : w ∈ S) (r t : HeckeConstraint n S)
    (φ : space n) (mem : φ ∈ orbit w S) :
    sheets r (sheets t φ) = sheets t (sheets r φ) := by
  by_cases same : r.p = t.p
  · exact same_place r t same φ (orbit_unramified w hw _ r.hp φ mem)
  exact LinearMap.congr_fun (independent_places r t same).eq φ

#print axioms reverse_paths
#print axioms commute_on_orbit
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
