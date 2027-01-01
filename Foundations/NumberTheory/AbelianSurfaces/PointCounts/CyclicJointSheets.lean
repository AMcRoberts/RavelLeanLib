import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicCrossColumns
namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S
open Filter Topology
open private archEmbed arch_archEmbed finite_archEmbed finiteEmbed finite_finiteEmbed
  arch_finiteEmbed finiteEmbed_mul continuous_archEmbed continuous_finiteEmbed
  from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport



open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
namespace FullHistory
open Preselect

attribute [local instance] routeFinite
namespace HeckeGame
namespace Reverse

open Occupation Occupation.Census PointCounts.SingularIndex
namespace Singular

namespace CrossColumns
namespace JointSheets
open SheetSpan
local notation "P" => LocalHecke.Prime
variable (p : P) (d : ℕ → ℂ)
local notation "H" => LocalGL p n
local notation "K" => glK p n
local notation "Y" => glHecke p n (n-1)
local notation "D" => Sheets K Y

def data (o : D) : (H → ℂ) →ₗ[ℂ] (ℂ × ({j : D // j ≠ o} → ℂ)) where
  toFun f := (f Y⁻¹,fun i => f (Y⁻¹ * (i.val.out.val * Y)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem onto (hn : 1 < n) (ne : p ≠ w)
    (b : Fin n → ℂˣ) (hb : phiGL p b ∈ eigenspace p d n) (o : D) :
    Function.Surjective ((data p o).comp (eigenspace p d n).subtype) := by
  let _ := localSheetsGLFintype p n (n-1) (Nat.sub_le _ _)
  rintro ⟨z,v⟩
  let a := fun i : D => if h : i ≠ o then v ⟨i,h⟩ else 0
  let u := fun i : D => a i + if i = o then d (n-1)*z - ∑ j, a j else 0
  have total : ∑ i, u i = d (n-1)*z := by
    unfold u
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ o),add_sub_cancel]
  obtain ⟨f,hf,fz,read⟩ := fit w p d hn ne b hb u z total
  refine ⟨⟨_,SheetSpan.shift p d hf Y⟩,Prod.ext ?_ ?_⟩
  · change f (Y * Y⁻¹) = z
    rw [mul_inv_cancel,fz]
  funext i
  change f (Y * (Y⁻¹ * (i.val.out.val * Y))) = v i
  rw [mul_inv_cancel_left]
  exact (congrFun read i.val).trans (by simp only [u,a,dif_pos i.property,if_neg i.property,add_zero])

structure Pin (p : P) (n : ℕ) (d : ℕ → ℂ) where
  apply : (LocalGL p n → ℂ) →ₗ[ℂ] ↥(eigenspace p d n)
  parent : ∀ f, (apply f).val (glHecke p n (n-1))⁻¹ = f (glHecke p n (n-1))⁻¹
  sheet : ∀ f (i : Sheets (glK p n) (glHecke p n (n-1))), ¬ localReturn p i →
    let y := glHecke p n (n-1)
    (apply f).val (y⁻¹ * (i.out.val * y)) = f (y⁻¹ * (i.out.val * y))

  repeat_apply : ∀ f, apply (apply f).val = apply f
  finite_data : ∃ (o : Sheets (glK p n) (glHecke p n (n-1)))
    (R : (ℂ × ({j : Sheets (glK p n) (glHecke p n (n-1)) // j ≠ o} → ℂ)) →ₗ[ℂ] ↥(eigenspace p d n)),
    apply = R.comp (data p o)

theorem pin (hn : 1 < n) (ne : p ≠ w) (b : Fin n → ℂˣ)
    (hb : phiGL p b ∈ eigenspace p d n) : Nonempty (Pin p n d) := by
  let r : HeckeConstraint n ∅ := ⟨p,Finset.notMem_empty _,localPi p,val_localPi p,1,le_rfl,NeZero.pos n,1⟩
  let t : HeckeConstraint n ∅ := ⟨p,Finset.notMem_empty _,localPi p,val_localPi p,n-1,
    Nat.le_sub_one_of_lt hn,Nat.sub_le _ _,1⟩
  let s : r.Sheet := QuotientGroup.mk (1 : K)
  obtain ⟨o,ho,_⟩ := single_return r t rfl rfl rfl s
  have ret : localReturn p o := (return_local p (Finset.notMem_empty p) hn s o).mp ho
  let M := (data p o).comp (eigenspace p d n).subtype
  obtain ⟨R,hR⟩ := M.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (onto w p d hn ne b hb o))
  have eq (f : H → ℂ) : M (R (data p o f)) = data p o f := LinearMap.congr_fun hR _
  refine ⟨⟨R.comp (data p o),fun f => congrArg Prod.fst (eq f),?_,
    fun f => congrArg R (eq f),⟨o,R,rfl⟩⟩⟩
  intro f i hi y
  exact congrFun (congrArg Prod.snd (eq f)) ⟨i,fun h => hi (h.symm ▸ ret)⟩

#print axioms pin
def coord (g : G) := projGLAt n p (frame g)

def put (g : G) (x : H) := g * matrixAt p ((coord p g)⁻¹ * x)

omit [NeZero n] in
theorem coord_step (g : G) (x : H) :
    coord p (g * matrixAt p x) = coord p g * x := by
  rw [coord,frame_at,map_mul,projGLAt_embedGLAt_same]; rfl

omit [NeZero n] in
theorem coord_off (g : G) {q : P} (ne : p ≠ q) (x : LocalGL q n) :
    coord p (g * matrixAt q x) = coord p g := by
  rw [coord,frame_at,map_mul,projGLAt_embedGLAt_ne n ne,mul_one]; rfl

omit [NeZero n] in
theorem put_step (g : G) (x y : H) :
    put p (g * matrixAt p x) y = put p g y := by
  rw [put,put,coord_step,_root_.mul_inv_rev,mul_assoc,← map_mul,mul_assoc x⁻¹,mul_inv_cancel_left]

omit [NeZero n] in
theorem put_off (g : G) {q : P} (ne : p ≠ q) (x : LocalGL q n) (y : H) :
    put p (g * matrixAt q x) y = put p g y * matrixAt q x := by
  rw [put,put,coord_off p g ne,mul_assoc,mul_assoc,disjoint q p ne.symm]

variable {p d} (L : Pin p n d)

def tick (f : G → ℂ) (g : G) := (L.apply (f ∘ put p g)).val (coord p g)

omit [NeZero n] in
theorem at_p (f : G → ℂ) (g : G) (x : H) :
    tick L f (g * matrixAt p x) = (L.apply (f ∘ put p g)).val (coord p g * x) := by
  rw [tick,coord_step,show put p (g * matrixAt p x) = put p g from funext (put_step p g x)]

omit [NeZero n] in
theorem at_q (f : G → ℂ) (g : G) {q : P} (ne : p ≠ q) (x : LocalGL q n) :
    tick L f (g * matrixAt q x) =
      (L.apply (fun y => f (put p g y * matrixAt q x))).val (coord p g) := by
  rw [tick,coord_off p g ne]
  exact congrArg (fun v => (L.apply v).val (coord p g)) (funext fun y => congrArg f (put_off p g ne x y))

omit [NeZero n] in
theorem rational (f : G → ℂ) (left : ∀ γ g, f (ratAdele n γ * g) = f g) (γ : GL (Fin n) ℚ) (g : G) :
    tick L f (ratAdele n γ * g) = tick L f g := by
  have eq : coord p (ratAdele n γ * g) = coord p g := by rw [coord,frame_left]; rfl
  have move : f ∘ put p (ratAdele n γ * g) = f ∘ put p g := by
    funext x
    rw [Function.comp_apply,put,eq,mul_assoc,left]
    rfl
  rw [tick,tick,move,eq]

omit [NeZero n] in
theorem fixed (f : G → ℂ) (z : G) (az : arch n z = 1) (hz : pr p z ∈ K) (ur : IsUnramified p f)
    (h : ∀ g, f (g*z) = f g) (g : G) : tick L f (g*z) = tick L f g := by
  have eq : coord p (g*z) = coord p g * pr p z := by
    rw [coord,frame,map_mul (arch n),az,mul_one,map_mul (finite n),← mul_assoc,map_mul (projGLAt n p)]
    rfl
  let a := matrixAt p (pr p z)
  have aligned : pr p (z * a⁻¹) = 1 := by
    unfold pr a
    rw [map_mul,map_inv,matrix_at,map_mul,map_inv,projGLAt_embedGLAt_same]
    exact mul_inv_cancel _
  have move (x : H) : put p (g*z) x = put p g x * (z * a⁻¹) := by
    rw [put,put,eq,_root_.mul_inv_rev,mul_assoc (pr p z)⁻¹,map_mul (matrixAt p) (pr p z)⁻¹,
        map_inv,mul_assoc g z,← mul_assoc z,← commute_at p _ aligned,mul_assoc]
  have table : f ∘ put p (g*z) = f ∘ put p g := by
    funext x
    rw [Function.comp_apply,move,← mul_assoc]
    have hx := ur (pr p z)⁻¹ (by rw [compact_eq]; exact (glK p n).inv_mem hz) (put p g x * z)
    rw [map_inv] at hx
    exact hx.trans (h _)
  rw [tick,tick,table,eq,(L.apply _).property.1 _ ⟨_,hz⟩]


def Pinned (p : P) (x : LocalGL p n) : Prop :=
  (∃ k : glK p n, x = (glHecke p n (n-1))⁻¹ * k.val) ∨
  ((∃ k : glK p n, glHecke p n (n-1) * x = k.val * glHecke p n (n-1)) ∧
   ¬ ∃ l : glK p n, glHecke p n 1 * (glHecke p n (n-1) * x) * l.val = glHecke p n n)

omit [NeZero n] in
theorem at_pin (f : G → ℂ) (ur : IsUnramified p f) (g : G) (hit : Pinned p (coord p g)) :
    tick L f g = f g := by
  let a := f ∘ put p g
  have right (x : H) (k : K) : a (x*k.val) = a x := by
    unfold a
    simp only [Function.comp_apply,put,← mul_assoc,map_mul]
    rw [ur _ (by rw [compact_eq]; exact k.property)]
  have goal : (L.apply a).val (coord p g) = a (coord p g) := by
    rcases hit with ⟨k,h⟩ | ⟨⟨k,h⟩,no⟩
    · rw [h,(L.apply a).property.1,right,L.parent]
    let i : D := QuotientGroup.mk k
    let t : K := ⟨_,QuotientGroup.eq.mp (column_eq K Y k)⟩
    have rep : Y * coord p g = i.out.val * Y * t.val :=
      h.trans (mul_inv_cancel_left _ _).symm
    have miss : ¬ localReturn p i := by
      rintro ⟨l,hl⟩
      apply no
      refine ⟨t⁻¹*l,?_⟩
      rw [rep,Subgroup.coe_mul,Subgroup.coe_inv,← mul_assoc,← mul_assoc,mul_inv_cancel_right]
      exact hl
    have here : coord p g = Y⁻¹ * (i.out.val * Y) * t.val := by
      rw [mul_assoc,← rep,inv_mul_cancel_left]
    rw [here,(L.apply a).property.1,right]
    exact L.sheet a i miss
  refine goal.trans ?_
  change f (g * matrixAt p ((coord p g)⁻¹ * coord p g)) = _
  rw [inv_mul_cancel,map_one,mul_one]

open Rat.HeightOneSpectrum Scalar.Betti.Central
theorem shear_pin (hn : 1 < n) (x : Fin n → Fin n → LocalField p)
    (hx : ∀ i j, (natGenerator p : LocalField p) * x i j ∈ LocalInt p) :
    Pinned p (unipotent (n-1) x) := by
  refine Or.inr ⟨compact_shear p x hx,?_⟩
  rintro ⟨l,e⟩
  have h := congrArg (fun a : H => a.val (last n) (last n))
    (eq_mul_inv_iff_mul_eq.mpr e)
  let A := fun j : ℕ => diagonal (fun i : Fin n => (if i.val < j then localPi p else 1).val)
  change (A 1 * (A (n-1) * (unipotent (n-1) x).val)) (last n) (last n) =
    (A n * (l.val⁻¹).val) (last n) (last n) at h
  have lo : ¬ (last n).val < 1 := not_lt.mpr (Nat.le_sub_one_of_lt hn)
  have hi : ¬ (last n).val < n-1 := lt_irrefl _
  unfold A at h
  rw [diagonal_mul,diagonal_mul,diagonal_mul,if_neg lo,if_neg hi,if_pos (last n).isLt,
    Units.val_one,one_mul,one_mul] at h
  simp only [unipotent,Matrix.add_apply,Matrix.of_apply,hi,false_and,if_false,
    Matrix.one_apply_eq,add_zero] at h
  have lt : Valued.v (localPi p).val < 1 := by
    rw [val_localPi,← WithZero.exp_zero,WithZero.exp_lt_exp]
    decide
  have le : Valued.v ((l.val⁻¹).val (last n) (last n)) ≤ 1 := (l⁻¹).property.1 _ _
  have bad := congrArg Valued.v h
  rw [map_one,map_mul] at bad
  exact lt.ne (le_antisymm lt.le (bad.le.trans (mul_le_of_le_one_right zero_le le)))

def Covered (p : P) (x : LocalGL p n) := ∃ k : glK p n, Pinned p (x*k.val)

theorem covered_compact (hn : 1 < n) {x : H} (hx : x ∈ K) : Covered p x := by
  have base := shear_pin (p:=p) hn 0 (fun i j => by simp)
  have idn : unipotent (n-1) (0 : Fin n → Fin n → LocalField p) = 1 := by
    apply Units.ext
    ext i j
    simp [unipotent]
  rw [idn] at base
  exact ⟨⟨x⁻¹,(glK p n).inv_mem hx⟩,by change Pinned p (x*x⁻¹); rwa [mul_inv_cancel]⟩

omit [NeZero n] in
theorem own_fixed (f : G → ℂ) : IsUnramified p (tick L f) := by
  intro k hk g
  rw [compact_eq] at hk
  rw [at_p,tick]
  exact (L.apply _).property.1 _ ⟨_,hk⟩

omit [NeZero n] in
theorem preserve (f : G → ℂ) (ur : IsUnramified p f) (g : G)
    (hg : Covered p (coord p g)) : tick L f g = f g := by
  obtain ⟨k,hk⟩ := hg
  have mem : k.val ∈ maximalCompact n p := by rw [compact_eq]; exact k.property
  rw [← own_fixed L f _ mem g,← ur _ mem g]
  exact at_pin L f ur _ (by rw [coord_step]; exact hk)

def row (q : Rows) (f : G → ℂ) (g : G) :=
  let _ := localSheetsGLFintype q.p n q.j q.hj
  ∑ i : q.Sheet, f (g * point q i)

omit [NeZero n] in
theorem own_row (q : Rows) (e : q.p = p) (f : G → ℂ) (g : G) :
    row q (tick L f) g = d q.j * tick L f g := by
  obtain ⟨a,ha,π,hπ,j,lo,hi,y⟩ := q
  change a = p at e
  subst a
  let _ := localSheetsGLFintype p n j hi
  change (∑ i : Sheets K (glHecke p n j), tick L f (g * matrixAt p (i.out.val * glHecke p n j))) = _
  simp only [at_p,← mul_assoc (coord p g)]
  exact (L.apply _).property.2 j lo hi _

omit [NeZero n] in
theorem carry_row (q : Rows) (ne : p ≠ q.p) (f : G → ℂ) (a : ℂ)
    (h : ∀ g, row q f g = a * f g) (g : G) :
    row q (tick L f) g = a * tick L f g := by
  let _ := localSheetsGLFintype q.p n q.j q.hj
  let E : (H → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj (coord p g)).comp
    ((eigenspace p d n).subtype.comp L.apply)
  let v (i : q.Sheet) := fun x : H => f (put p g x * point q i)
  have eq : ∑ i, v i = a • (f ∘ put p g) := by
    funext x
    rw [Finset.sum_apply]
    exact h (put p g x)
  have child (i : q.Sheet) : tick L f (g * point q i) = E (v i) :=
    at_q L f g ne _
  unfold row
  simp_rw [child]
  rw [← map_sum,eq,map_smul]
  rfl


local notation "Cl" => (Fin n → Fin n → AdeleClass ℚ)

def evaluate (x : H) : (H → ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.proj x).comp ((eigenspace p d n).subtype.comp L.apply)


omit [NeZero n] in
theorem apply_twice (f : G → ℂ) : tick L (tick L f) = tick L f := by
  funext g
  have eq : tick L f ∘ put p g = (L.apply (f ∘ put p g)).val := by
    funext y
    rw [Function.comp_apply,put,at_p,mul_inv_cancel_left]
  rw [tick,eq,L.repeat_apply]
  rfl

omit [NeZero n] in
theorem swap_eval {ι : Type} (x : H) (M : (ι → ℂ) →ₗ[ℂ] ℂ) (f : H → ι → ℂ) :
    evaluate L x (fun a => M (f a)) = M (fun i => evaluate L x (fun a => f a i)) := by
  obtain ⟨o,R,hR⟩ := L.finite_data
  let _ := localSheetsGLFintype p n (n-1) (Nat.sub_le _ _)
  let I := {j : D // j ≠ o}
  let E : (ℂ × (I → ℂ)) →ₗ[ℂ] ℂ :=
    (LinearMap.proj x).comp ((eigenspace p d n).subtype.comp R)
  let loc := fun i : I => Y⁻¹ * (i.val.out.val * Y)
  let z : ℂ × (I → ℂ) := (1,0)
  let e := fun j : I => ((0:ℂ),fun l : I => if j = l then (1:ℂ) else 0)
  have formula (v : H → ℂ) : evaluate L x v =
      E z * v Y⁻¹ + ∑ j : I, E (e j) * v (loc j) := by
    have split : data p o v = v Y⁻¹ • z + ∑ j : I, v (loc j) • e j := by
      apply Prod.ext
      · simp [data,z,e,Prod.fst_sum]
      funext j
      simp only [data,LinearMap.coe_mk,AddHom.coe_mk,Prod.snd_add,Prod.smul_snd,
        z,smul_zero,zero_add,Prod.snd_sum,Finset.sum_apply,e,Pi.smul_apply,
        smul_eq_mul,mul_ite,mul_one,mul_zero]
      rw [Finset.sum_eq_single j]
      · rw [if_pos rfl]
      · intro i _ ne; exact if_neg ne
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hv : evaluate L x v = E (data p o v) := by unfold evaluate; rw [hR]; rfl
    rw [hv,split,map_add,map_sum,map_smul,smul_eq_mul,mul_comm (v Y⁻¹)]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm])
  have rhs : (fun i => evaluate L x (fun a => f a i)) =
      E z • f Y⁻¹ + ∑ j : I, E (e j) • f (loc j) := by
    funext i
    rw [Pi.add_apply,Finset.sum_apply]
    exact formula _
  rw [rhs,formula,map_add,map_smul,map_sum]
  simp only [map_smul,smul_eq_mul]

omit [NeZero n] in
theorem exchange {q : P} {e : ℕ → ℂ} (M : Pin q n e) (ne : p ≠ q) (f : G → ℂ) :
    tick L (tick M f) = tick M (tick L f) := by
  funext g
  have step (x : H) : tick M f (put p g x) =
      evaluate M (coord q g) (fun y => f (put q g y * matrixAt p ((coord p g)⁻¹ * x))) :=
    at_q M f g ne.symm _
  have back (y : LocalGL q n) : tick L f (put q g y) =
      evaluate L (coord p g) (fun x => f (put q g y * matrixAt p ((coord p g)⁻¹ * x))) := by
    rw [put,at_q L f g ne]
    have eq (x : H) : put p g x * matrixAt q ((coord q g)⁻¹ * y) =
        g * matrixAt q ((coord q g)⁻¹ * y) * matrixAt p ((coord p g)⁻¹ * x) := by
      rw [put,mul_assoc,disjoint p q ne,mul_assoc]
    simp_rw [eq]
    rfl
  change evaluate L (coord p g) (fun x => tick M f (put p g x)) =
    evaluate M (coord q g) (fun y => tick L f (put q g y))
  simp_rw [step,back]
  exact swap_eval L _ _ (fun x y => f (put q g y * matrixAt p ((coord p g)⁻¹ * x)))

theorem stable_coord (ne : w ≠ p) (k : ℕ) (g t : G)
    (a : LocalTypes w n → Cl) (ha : LocalSteps w g k a) (i : LocalTypes w n) (z : Cl) :
    coord p (site k (g*t) (a i+z)) = coord p (site k (g*t) z) := by
  obtain ⟨x,y,e,m⟩ := ha i
  obtain ⟨γ,h⟩ := class_shift g k x z
  have move : site k g (a i+z) = ratAdele n γ * (site k g z * matrixAt w y) := by
    rw [e,site,h,mul_assoc (unipotent k _) (unipotent k x),m,← mul_assoc (unipotent k _)]
    rfl
  have join (u : Cl) : site k (g*t) u = site k g u * t := (mul_assoc _ _ _).symm
  rw [join,join,move,mul_assoc (ratAdele n γ),coord,frame_left,coord]
  let r := site k g z
  change projGLAt n p (frame (r * matrixAt w y * t)) = projGLAt n p (frame (r*t))
  unfold frame
  rw [map_mul (arch n),map_mul (arch n),arch_one,mul_one,
    map_mul (finite n),map_mul (finite n),matrix_at,map_mul (finite n)]
  simp only [map_mul (arch n),map_mul (projGLAt n p),projGLAt_embedGLAt_ne n ne.symm,mul_one]

theorem transport_cancel (ne : w ≠ p) (f : G → ℂ) (k : ℕ) (g t : G)
    (a : LocalTypes w n → Cl) (ha : LocalSteps w g k a) (s : LocalTypes w n → ℂ)
    (l : List (LocalTypes w n)) (z : Cl) :
    let x := coord p (site k (g*t) z)
    Cancellation.product a s l (sectionAt k (g*t) (tick L f)) z =
      evaluate L x (fun y => Cancellation.product a s l
        (sectionAt k (g*(t*matrixAt p (x⁻¹*y))) f) z) := by
  induction l generalizing z with
  | nil =>
    intro x
    apply congrArg (evaluate L x)
    funext y
    change f (unipotent k _ * (g*t) * matrixAt p (x⁻¹*y)) =
      f (unipotent k _ * (g*(t*matrixAt p (x⁻¹*y))))
    rw [mul_assoc,mul_assoc]
  | cons i l ih =>
    intro x
    let B := Cancellation.product a s l (sectionAt k (g*t) (tick L f))
    let C := fun y : H => Cancellation.product a s l
      (sectionAt k (g*(t*matrixAt p (x⁻¹*y))) f)
    change B (a i+z) - s i * B z =
      evaluate L x ((fun y => C y (a i+z)) - s i • (fun y => C y z))
    rw [map_sub,map_smul,smul_eq_mul]
    have e := ih (a i+z)
    dsimp only at e
    rw [stable_coord w ne k g t a ha i z] at e
    exact congrArg₂ (· - ·) e (congrArg (s i * ·) (ih z))

def Kills (w : P) (k : ℕ) (g : G) (a : LocalTypes w n → Cl)
    (s : LocalTypes w n → ℂ) (l : List (LocalTypes w n)) (f : G → ℂ) :=
  ∀ t : G, pr w t ∈ glK w n →
    Cancellation.product a s l (sectionAt k (g*t) f) = 0

theorem strong_step (ne : w ≠ p) (f : G → ℂ) (k : ℕ) (g : G) (a : LocalTypes w n → Cl)
    (s : LocalTypes w n → ℂ) (l : List (LocalTypes w n)) (ha : LocalSteps w g k a)
    (h : Kills w k g a s l f) : Kills w k g a s l (tick L f) := by
  intro t ht
  funext z
  refine (transport_cancel w L ne f k g t a ha s l z).trans ?_
  let x := coord p (site k (g*t) z)
  have hit (y : H) : pr w (t*matrixAt p (x⁻¹*y)) ∈ glK w n := by
    rw [pr,map_mul,matrix_at,map_mul,projGLAt_embedGLAt_ne n ne,mul_one]
    exact ht
  have ze : (fun y : H => Cancellation.product a s l
      (sectionAt k (g*(t*matrixAt p (x⁻¹*y))) f) z) = 0 :=
    funext fun y => congrFun (h _ (hit y)) z
  exact (congrArg (evaluate L x) ze).trans (map_zero _)

omit [NeZero n] in
theorem away_fixed (f : G → ℂ) {q : P} (ne : p ≠ q) (ur : IsUnramified q f) :
    IsUnramified q (tick L f) := by
  intro k hk g
  rw [at_q L f g ne]
  have eq : (fun y => f (put p g y * matrixAt q k)) = f ∘ put p g := funext fun y => ur _ hk _
  rw [eq]
  rfl

structure Native (w : P) (S : Finset P) (f : G → ℂ) : Prop where
  left : ∀ γ g, f (ratAdele n γ * g) = f g
  level : levelRead w f
  good : ∀ q ∉ S, IsUnramified q f


omit [NeZero n] in
theorem advance (hp : p ∉ S) (f : G → ℂ) (h : Native w S f) :
    Native w S (tick L f) := by
  refine ⟨rational L f h.left,fun z az hz =>
    fixed L f z az (hz.1 p) (h.good p hp) (h.level z az hz),?_⟩
  intro q hq
  by_cases eq : p = q
  · subst q; exact own_fixed L f
  exact away_fixed L f eq (h.good q hq)


abbrev Good (S : Finset P) := {q : P // q ∉ S}

def index (S : Finset P) : Good S ↪ ℕ := by
  let _ : Countable P := count_places ℚ
  exact (nonempty_embedding_nat _).some

variable {α : P → Fin n → ℂ}
abbrev Family (S : Finset P) (α : P → Fin n → ℂ) :=
  ∀ q : Good S, Pin q.val n (value α q.val)

variable (A : Family S α) (f : GL (Fin n) 𝔸[ℚ] → ℂ)

def sweep (A : Family S α) (f : G → ℂ) : ℕ → G → ℂ
  | 0 => f
  | m+1 => if h : ∃ q, index S q = m then tick (A h.choose) (sweep A f m) else sweep A f m

omit [NeZero n] in
theorem run_step (m : ℕ) (q : Good S) (hq : index S q = m) :
    sweep A f (m+1) = tick (A q) (sweep A f m) := by
  have e : ∃ q, index S q = m := ⟨q,hq⟩
  rw [sweep,dif_pos e,(index S).injective (e.choose_spec.trans hq.symm)]

omit [NeZero n] in
theorem persist (Q : (G → ℂ) → Prop) (m : ℕ) (start : Q (sweep A f m))
    (next : ∀ k ≥ m, ∀ q : Good S, index S q = k → Q (sweep A f k) →
      Q (tick (A q) (sweep A f k))) (l : ℕ) (hl : m ≤ l) : Q (sweep A f l) := by
  induction l, hl using Nat.le_induction with
  | base => exact start
  | succ k le ih =>
    by_cases h : ∃ q, index S q = k
    · rw [run_step A f k h.choose h.choose_spec]
      exact next k le h.choose h.choose_spec ih
    rw [sweep,dif_neg h]
    exact ih

omit [NeZero n] in
theorem stays (h : Native w S f) (m : ℕ) : Native w S (sweep A f m) :=
  persist A f (Native w S) 0 h (fun _ _ q _ ih => advance w (A q) q.property _ ih) m
    (Nat.zero_le _)

omit [NeZero n] in
theorem done (r : Rows) (m : ℕ) (hm : index S ⟨r.p,r.hp⟩ < m) :
    ∀ g, row r (sweep A f m) g = r.expected α * sweep A f m g := by
  let q : Good S := ⟨r.p,r.hp⟩
  refine persist A f (fun v => ∀ g, row r v g = r.expected α * v g)
    (index S q + 1) ?_ ?_ m hm
  · rw [run_step A f _ q rfl]
    exact own_row (A q) r rfl _
  intro k le j eq h
  have ne : j.val ≠ r.p := by
    intro bad
    have e : j = q := Subtype.ext bad
    exact (Nat.ne_of_lt le) (congrArg (index S) e.symm |>.trans eq)
  exact carry_row (A j) r ne _ _ h

def JointWindow (S : Finset P) (g : G) := ∀ p ∉ S, Covered p (coord p g)

omit [NeZero n] in
theorem joint_identity (h : Native w S f) (g : G) (hit : JointWindow S g) (m : ℕ) :
    sweep A f m g = f g := by
  refine persist A f (fun v => v g = f g) 0 rfl ?_ m (Nat.zero_le _)
  intro k _ q _ ih
  exact (preserve (A q) _ ((stays w A f h k).good _ q.property) g (hit _ q.property)).trans ih

theorem stationary (hn : 1 < n) (h : Native w S f) (g : G) :
    ∃ m, ∀ l ≥ m, sweep A f l g = sweep A f m g := by
  have small : Set.Finite {q : Good S | ¬ coord q.val g ∈ glK q.val n} :=
    (Filter.eventually_cofinite.mp (projGLAt_eventually_glK (frame g))).preimage
      (Subtype.val_injective.injOn)
  let B := small.toFinset
  let m := B.sup (index S) + 1
  refine ⟨m,persist A f (fun v => v g = sweep A f m g) m rfl ?_⟩
  intro k le q eq ih
  have mem : coord q.val g ∈ glK q.val n := by
    by_contra bad
    have low : index S q < m :=
      Nat.lt_succ_of_le (Finset.le_sup (f:=index S) (small.mem_toFinset.mpr bad))
    exact (Nat.not_lt_of_ge le) (eq ▸ low)
  exact (preserve (A q) _ ((stays w A f h k).good _ q.property) g
    (covered_compact hn mem)).trans ih


variable (ρ : Reader)

def readout (g : G) := ρ.L (fun m => sweep A f m g)

omit [NeZero n] in
theorem native_readout (h : Native w S f) :
    Native w S (readout A f ρ) where
  left γ g := congrArg ρ.L (funext fun m => (stays w A f h m).left γ g)
  level z az hz g := congrArg ρ.L (funext fun m => (stays w A f h m).level z az hz g)
  good q hq k hk g := congrArg ρ.L (funext fun m => (stays w A f h m).good q hq k hk g)

theorem exact_value (hn : 1 < n) (h : Native w S f) (g : G) :
    ∃ m, ∀ l ≥ m, ∀ σ : Reader, readout A f σ g = sweep A f l g := by
  obtain ⟨m,stable⟩ := stationary w A f hn h g
  refine ⟨m,fun l hl σ => ?_⟩
  exact (σ.agrees (x:=fun j => sweep A f j g) (y:=fun _ => sweep A f m g)
    m stable).trans ((σ.constant _).trans (stable _ hl).symm)

omit [NeZero n] in
theorem retains (h : Native w S f) (g : G) (hit : JointWindow S g) :
    readout A f ρ g = f g :=
  (congrArg ρ.L (funext (joint_identity w A f h g hit))).trans (ρ.constant _)

omit [NeZero n] in
theorem global_row (q : Rows) (g : G) :
    row q (readout A f ρ) g = q.expected α * readout A f ρ g := by
  let _ := localSheetsGLFintype q.p n q.j q.hj
  let seq := fun i : q.Sheet => fun m => sweep A f m (g * point q i)
  change (∑ i, ρ.L (seq i)) = q.expected α • ρ.L (fun m => sweep A f m g)
  rw [← map_sum,← map_smul]
  apply ρ.agrees (index S ⟨q.p,q.hp⟩ + 1)
  intro m hm
  rw [Finset.sum_apply]
  exact done A f q m hm g

omit [NeZero n] in
theorem all_words (u : List Rows) (g : G) :
    rawWord u (readout A f ρ) g = profile α u * readout A f ρ g := by
  induction u generalizing g with
  | nil => exact (one_mul _).symm
  | cons r u ih =>
    let _ := localSheetsGLFintype r.p n r.j r.hj
    rw [rawWord_cons]
    change (∑ i : r.Sheet, rawWord u (readout A f ρ) (g * point r i)) = _
    simp only [ih,← Finset.mul_sum]
    change profile α u * row r (readout A f ρ) g = _
    rw [global_row,mul_left_comm,← mul_assoc]
    rfl

omit [NeZero n] in
theorem all_satake (h : Native w S f) (q : P) (hq : q ∉ S) :
    HasSatake q (readout A f ρ) (α q) := by
  have ur := (native_readout w A f ρ h).good q hq
  refine ⟨ur,?_⟩
  intro π hπ j lo hi g
  let _ := localSheetsGLFintype q n j hi
  let r : Rows := ⟨q,hq,π,hπ,j,lo,hi,g⟩
  change CyclicCut.equation (readout A f ρ) α r g
  let F := fun a : LocalGL q n => readout A f ρ (g * matrixAt q a)
  have right (a k : LocalGL q n) (hk : k ∈ glK q n) : F (a*k) = F a := by
    unfold F
    rw [map_mul,← mul_assoc,ur _ (by rw [compact_eq]; exact hk)]
  unfold CyclicCut.equation
  dsimp only [r]
  rw [compact_eq,uniformizer_eq _ n π hπ j,orbit_sum _ _ F right]
  exact global_row A f ρ r g

theorem full_cancel (hw : w ∈ S) (c : ℕ → Sites n) :
    FiniteCancellation w (readout A (field w c ρ) ρ) := by
  intro k lo hi g
  obtain ⟨a,s,l,ne,ha,van⟩ := cancel_at w c ρ k lo hi g
  let Q := Kills w k g a s l
  have each (m : ℕ) : Q (sweep A (field w c ρ) m) := by
    refine persist A (field w c ρ) Q 0 van ?_ m (Nat.zero_le _)
    intro j _ q _ good
    exact strong_step w (A q) (fun h => q.property (h ▸ hw)) _ k g a s l ha good
  have mem : pr w (1:G) ∈ glK w n := by
    rw [pr,map_one,map_one]
    exact (glK w n).one_mem
  let v m := sectionAt k g (sweep A (field w c ρ) m)
  refine ⟨a,s,l,ne,?_⟩
  funext z
  refine (Cancellation.through_reader a s l ρ v z).trans ?_
  have ze : (fun m => Cancellation.product a s l (v m) z) = 0 := by
    funext m
    have eq := each m 1 mem
    rw [mul_one] at eq
    exact congrFun eq z
  exact (congrArg ρ.L ze).trans (map_zero _)


theorem channel (h : Native w S f) (q : P) (hq : q ∉ S) (g : G)
    (base : coord q g = (glHecke q n (n-1))⁻¹)
    (away : ∀ r ∉ S, r ≠ q → Covered r (coord r g))
    (hn : 1 < n)
    (law : let t : Rows := ⟨q,hq,localPi q,val_localPi q,n-1,
        Nat.le_sub_one_of_lt hn,Nat.sub_le _ _,1⟩
      row t f g = t.expected α * f g) (k : glK q n) :
    readout A f ρ (g * matrixAt q (k.val * glHecke q n (n-1))) =
      f (g * matrixAt q (k.val * glHecke q n (n-1))) := by
  let r : Rows := ⟨q,hq,localPi q,val_localPi q,1,le_rfl,NeZero.pos n,1⟩
  let t : Rows := ⟨q,hq,localPi q,val_localPi q,n-1,Nat.le_sub_one_of_lt hn,Nat.sub_le _ _,1⟩
  let _ := localSheetsGLFintype t.p n t.j t.hj
  let s : r.Sheet := QuotientGroup.mk (1 : glK q n)
  obtain ⟨o,ho,unique⟩ := single_return r t rfl rfl rfl s
  have window (x : G) (e : ∀ l ≠ q, coord l x = coord l g)
      (pinX : Pinned q (coord q x)) : JointWindow S x := by
    intro l hl
    by_cases same : l = q
    · subst l
      exact ⟨1,by rw [Subgroup.coe_one,mul_one]; exact pinX⟩
    rw [e l same]
    exact away _ hl same
  have eq := retains w A f ρ h g (window g (fun _ _ => rfl)
    (Or.inl ⟨1,by rw [Subgroup.coe_one,mul_one,base]⟩))
  let x := fun i : t.Sheet => g * point t i
  have other (i : t.Sheet) (ne : i ≠ o) : readout A f ρ (x i) = f (x i) := by
    apply retains w A f ρ h
    apply window _ (fun l hl => coord_off l g hl _)
    have miss : ¬ localReturn q i := fun a =>
      ne (unique i ((return_local q hq hn s i).mpr a))
    change Pinned q (coord q (g * matrixAt q (i.out.val * glHecke q n (n-1))))
    rw [coord_step,base]
    exact Or.inr ⟨⟨i.out,by rw [mul_inv_cancel_left]⟩,by rw [mul_inv_cancel_left]; exact miss⟩
  have total : (∑ i, readout A f ρ (x i)) = ∑ i, f (x i) := by
    change row t (readout A f ρ) g = row t f g
    exact (global_row A f ρ t g).trans ((congrArg (t.expected α * ·) eq).trans law.symm)
  have omitted : readout A f ρ (x o) = f (x o) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o),← Finset.add_sum_erase _
      (fun i => f (x i)) (Finset.mem_univ o)] at total
    exact add_right_cancel (total.trans (congrArg (f (x o) + ·)
      (Finset.sum_congr rfl fun i hi => (other i (Finset.mem_erase.mp hi).1).symm)))
  let i : t.Sheet := QuotientGroup.mk k
  let y := glHecke q n (n-1)
  let u : glK q n := ⟨_,QuotientGroup.eq.mp (column_eq _ y k)⟩
  have rep : g * matrixAt q (k.val * y) = x i * matrixAt q u.val := by
    change _ = g * matrixAt q (i.out.val * y) * _
    rw [mul_assoc,← map_mul]
    exact congrArg (fun z => g * matrixAt q z) (mul_inv_cancel_left _ _).symm
  have mem : u.val ∈ maximalCompact n q := by rw [compact_eq]; exact u.property
  rw [rep,(native_readout w A f ρ h).good q hq _ mem,h.good q hq _ mem]
  by_cases hi : i = o
  · exact hi.symm ▸ omitted
  exact other i hi

theorem root_pin (hn : 1 < n) : JointWindow S (1:G) := by
  intro q _
  apply covered_compact hn
  rw [coord,root_frame,map_one]
  exact (glK q n).one_mem

theorem match_parent (hn : 1 < n) (h : Native w S f) (q : P) :
    readout A f ρ (matrixAt q (glHecke q n (n-1))⁻¹) =
      f (matrixAt q (glHecke q n (n-1))⁻¹) := by
  apply retains w A f ρ h
  intro r hr
  rw [← one_mul (matrixAt q _)]
  by_cases e : r = q
  · subst r
    rw [coord_step,coord,root_frame,map_one,one_mul]
    exact ⟨1,Or.inl ⟨1,rfl⟩⟩
  rw [coord_off r 1 e]
  exact root_pin (S:=S) hn _ hr

theorem shear_window (hn : 1 < n) (g : G)
    (hg : ∀ q ∉ S, ∃ x : Fin n → Fin n → LocalField q,
      (∀ i j, (natGenerator q : LocalField q) * x i j ∈ LocalInt q) ∧
      ∃ k : glK q n, coord q g = unipotent (n-1) x * k.val) :
    JointWindow S g := by
  intro q hq
  obtain ⟨x,hx,k,e⟩ := hg q hq
  exact ⟨k⁻¹,by rw [e,Subgroup.coe_inv,mul_inv_cancel_right]; exact shear_pin hn x hx⟩


theorem agree_sampled (hn : 1 < n) (h : Native w S f)
    (old : ∀ g, Sampled w n S g → ∀ u : List Rows, traceAt f u g = profile α u * f g) :
    ∀ g, Sampled w n S g → readout A f ρ g = f g := by
  have nv := native_readout w A f ρ h
  have eq : Matches w S (readout A f ρ) f := by
    apply match_by w _ _ nv.left nv.level h.left h.level
    intro q hq k y
    let t : Rows := ⟨q,hq,localPi q,val_localPi q,n-1,Nat.le_sub_one_of_lt hn,Nat.sub_le _ _,1⟩
    let g := matrixAt q y⁻¹
    have law := old g (.parent q hq) [t]
    rw [traceAt,exact_filter,rawWord_cons,profile,List.map_singleton,List.prod_singleton] at law
    have base : coord q g = y⁻¹ := by
      unfold g
      rw [← one_mul (matrixAt q _),coord_step,coord,root_frame,map_one,one_mul]
    have away (l : P) (hl : l ∉ S) (ne : l ≠ q) : Covered l (coord l g) := by
      unfold g
      rw [← one_mul (matrixAt q _),coord_off l 1 ne]
      exact root_pin (S:=S) hn l hl
    have e := channel w A f ρ h q hq g base away hn law k
    unfold g at e
    rw [← map_mul] at e
    exact e
  intro g hit
  induction hit with
  | root => exact retains w A f ρ h _ (root_pin hn)
  | parent q _ => exact match_parent w A f ρ hn h q
  | sheet q hq k => exact eq.1 q hq k
  | localSlot q hq x hx => exact eq.2.1 q hq x hx
  | realSlotAt q hq a m div => exact eq.2.2 q hq a m div
  | recut _ γ z az hz ih =>
    rw [nv.left,h.left,nv.level _ az hz,h.level _ az hz,ih]


def process : List (Good S) → G → ℂ
  | [] => f
  | q::l => tick (A q) (process l)

omit [NeZero n] in
theorem commute (q r : Good S) :
    tick (A q) (tick (A r) f) = tick (A r) (tick (A q) f) := by
  by_cases h : q = r
  · rw [h]
  exact exchange _ _ (fun e => h (Subtype.ext e)) f

omit [NeZero n] in
theorem slide (l : List (Good S)) (q : Good S) :
    process A (tick (A q) f) l = tick (A q) (process A f l) := by
  induction l with
  | nil => rfl
  | cons r l ih => rw [process,ih,process,commute A]

omit [NeZero n] in
theorem contains (l : List (Good S)) (q : Good S) (hq : q ∈ l) :
    tick (A q) (process A f l) = process A f l := by
  induction l with
  | nil => exact (List.not_mem_nil hq).elim
  | cons r l ih =>
    rw [process]
    rcases List.mem_cons.mp hq with h|h
    · subst r; exact apply_twice _ _
    rw [commute A,ih h]

omit [NeZero n] in
theorem process_native (h : Native w S f) (l : List (Good S)) :
    Native w S (process A f l) := by
  induction l with
  | nil => exact h
  | cons q l ih => exact advance w _ q.property _ ih

omit [NeZero n] in
theorem past (q : Good S) (l : ℕ) (le : index S q < l) :
    tick (A q) (sweep A f l) = sweep A f l := by
  refine persist A f (fun v => tick (A q) v = v) (index S q + 1) ?_ ?_ l le
  · rw [run_step A f _ q rfl,apply_twice]
  intro k _ r _ ih
  rw [commute A,ih]

theorem order_free (hn : 1 < n) (h : Native w S f) (g : G)
    (l : List (Good S)) (cover : ∀ q : Good S, q ∉ l → Covered q.val (coord q.val g)) :
    process A f l g = readout A f ρ g := by
  have same (k : ℕ) : process A (sweep A f k) l g = process A f l g := by
    refine persist A f (fun v => process A v l g = process A f l g) 0 rfl ?_ k (Nat.zero_le _)
    intro j _ q _ ih
    rw [slide]
    by_cases mem : q ∈ l
    · rw [contains A _ l q mem,ih]
    exact (preserve (A q) _ ((process_native w A _ (stays w A f h j) l).good _ q.property)
      g (cover q mem)).trans ih
  obtain ⟨m,fixedVal⟩ := exact_value w A f hn h g
  let k := max m (l.toFinset.sup (index S) + 1)
  have all (q : Good S) (hq : q ∈ l) : index S q < k :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f:=index S) (List.mem_toFinset.mpr hq)))
      (le_max_right _ _)
  have eq (b : List (Good S)) (sub : ∀ q ∈ b, q ∈ l) :
      process A (sweep A f k) b = sweep A f k := by
    induction b with
    | nil => rfl
    | cons q b ih =>
      rw [process,ih (fun r hr => sub r (List.mem_cons_of_mem _ hr)),past A f q k
        (all q (sub q List.mem_cons_self))]
  rw [← same k,eq l (fun _ e => e),fixedVal k (le_max_left _ _) ρ]



omit [NeZero n] in
theorem walk_exterior (q : P) (u : List Rows) (a : Route u)
    (out : ∀ r ∈ u, q ≠ r.p) (g : G) :
    coord q (g * walk u a) = coord q g := by
  induction u generalizing g with
  | nil => rw [walk,mul_one]
  | cons r u ih =>
    rw [walk,← mul_assoc,ih a.2 (fun t ht => out t (List.mem_cons_of_mem _ ht))]
    exact coord_off q g (out r List.mem_cons_self) _

local notation "Frames" => GL (Fin n) ℝ
omit [NeZero n] in
theorem chart_support (U : Finset Frames) :
    ∃ F : Finset P, ∀ g ∈ chartFamily U, ∀ q ∉ F, coord q g ∈ glK q n := by
  have finite : ∀ᶠ q : P in Filter.cofinite, ∀ a ∈ U,
      projGLAt n q (ratFinite n (ratFactor n a))⁻¹ ∈ glK q n :=
    (eventually_all_finite U.finite_toSet).mpr fun a _ =>
      projGLAt_eventually_glK (ratFinite n (ratFactor n a))⁻¹
  let bad := Filter.eventually_cofinite.mp finite
  refine ⟨bad.toFinset,?_⟩
  rintro g ⟨a,ha,γ,k,rfl⟩ q hq
  have ok : ∀ a ∈ U, projGLAt n q (ratFinite n (ratFactor n a))⁻¹ ∈ glK q n :=
    Classical.byContradiction fun no => hq (bad.mem_toFinset.mpr no)
  rw [coord,frame_left,frame,frame_arch,frame_finite,map_mul]
  exact (glK q n).mul_mem (ok a ha) (k.property q)

def Uniform (S : Finset P) (β : P → Fin n → ℂ)
    (T : Family S β) (raw : G → ℂ) : Prop :=
  ∀ (U : Finset Frames) (primes : Finset P),
    ∃ (F : Finset (Good S)) (m : ℕ), ∀ g ∈ chartFamily U, ∀ u : List (HeckeConstraint n S),
      (∀ r ∈ u, r.p ∈ primes) → ∀ a : Route u, let y := g * walk u a
      ∀ l : List (Good S), (∀ q ∈ F, q ∈ l) → ∀ k ≥ m, ∀ σ : Reader,
        process T raw l y = readout T raw σ y ∧ sweep T raw k y = readout T raw σ y

theorem uniform (hn : 1 < n) (h : Native w S f) : Uniform S α A f := by
  intro U primes
  obtain ⟨B,good⟩ := chart_support U
  let F := (B ∪ primes).preimage (fun q : Good S => q.val) Subtype.val_injective.injOn
  let m := F.sup (index S) + 1
  refine ⟨F,m,?_⟩
  intro g hg u inside a y l cover k le σ
  have inactive (q : Good S) (miss : q ∉ F) : Covered q.val (coord q.val y) := by
    have outside : q.val ∉ B ∪ primes := fun hq => miss (Finset.mem_preimage.mpr hq)
    rw [Finset.mem_union,not_or] at outside
    have off (r : Rows) (hr : r ∈ u) : q.val ≠ r.p := fun e => outside.2 (e.symm ▸ inside r hr)
    unfold y
    rw [walk_exterior q.val u a off]
    exact covered_compact hn (good g hg _ outside.1)
  refine ⟨order_free w A f σ hn h y l (fun q hq => inactive q (fun h => hq (cover q h))),?_⟩
  have stable (j : ℕ) (hj : k ≤ j) : sweep A f j y = sweep A f k y := by
    refine persist A f (fun v => v y = sweep A f k y) k rfl ?_ j hj
    intro r kr q eq ih
    have missing : q ∉ F := by
      intro mem
      have low : index S q < m := Nat.lt_succ_of_le (Finset.le_sup (f:=index S) mem)
      exact (Nat.not_lt_of_ge (le.trans kr)) (eq ▸ low)
    exact (preserve (A q) _ ((stays w A f h r).good _ q.property) y (inactive q missing)).trans ih
  exact ((σ.agrees (x:=fun j => sweep A f j y) (y:=fun _ => sweep A f k y) k stable).trans
    (σ.constant _)).symm


theorem batch (hw : w ∈ S) (hn : 1 < n) :
    ∃ (β : P → Fin n → ℂ) (c : ℕ → Sites n) (σ : Reader) (T : Family S β),
      let raw := field w c σ
      let v := readout T raw σ
      JointRows w ∅ β c S ∧ Uniform S β T raw ∧
      v 1 = 1 ∧ IsCuspidal v ∧ Native w S v ∧
      (∀ q ∉ S, HasSatake q v (β q)) ∧
      (∀ g : G, ∃ m, ∀ l ≥ m, ∀ τ : Reader, readout T raw τ g = sweep T raw l g) ∧
      (∀ g : G, ∀ l : List (Good S), (∀ q : Good S, q ∉ l → Covered q.val (coord q.val g)) →
        process T raw l g = v g) ∧
      (∀ g : G, JointWindow S g → v g = raw g) ∧
      (∀ g : G, (∀ q ∉ S, ∃ x : Fin n → Fin n → LocalField q,
        (∀ i j, (natGenerator q : LocalField q) * x i j ∈ LocalInt q) ∧
        ∃ k : glK q n, coord q g = unipotent (n-1) x * k.val) → v g = raw g) ∧
      (∀ r : Rows, ∀ g, rowValue β v r g = 0) ∧
      (∀ u : List Rows, ∀ g, traceAt v u g = profile β u * v g) ∧
      EveryColumn w β S v ∧ Simultaneous w c σ hw v ∧
      (∀ ys : ℕ → G, ∀ tower : Shared.Tower w (Shared.full ys S) c σ hw,
        ∀ i, ∀ u : List Rows, ∃ k, ∀ m ≥ k, ∀ y ∈ frameOrbit (Shared.frames ys i),
          ∀ a : Route u, JointWindow S (y * walk u a) →
          (stage w (tower.val m).val).val (y * walk u a) = v (y * walk u a)) ∧
      (∀ U : Finset (GL (Fin n) ℝ), ContinuousOn (fun y => fun u : List Rows => traceAt v u y)
        (frameOrbit U ∩ {g | JointWindow S g})) ∧
      (∀ g : G, Continuous (fun k : FiniteGL n => fun u : List Rows =>
        fun a : Route u => v (atFinite g k * walk u a))) ∧
      (∀ U : Finset (GL (Fin n) ℝ), ContinuousOn (fun g : G => fun u : List Rows =>
        fun a : Route u => v (g * walk u a)) (chartFamily U)) ∧
      ∀ (q : ℕ → Rows) (z : ℕ → G),
        let D' := fun i m => rowValue β (sweep T raw m) (q i) (z i)
        let X := fun i m => sweep T raw m (z i)
        Nonempty (Run D' X) ∧ ∀ k a, ¬ Reverse.Relation D' k a := by
  obtain ⟨β,c,σ,joint,one,_,left,ur,_,_,top,_,_,resolved,_⟩ := shared_selection w hw hn
  let raw := field w c σ
  have nf : Native w S raw := ⟨left,reader_level w c σ,ur⟩
  have unit := unit_at w c σ hw β one top
  have supply (q : Good S) : Nonempty (Pin q.val n (value β q.val)) := by
    obtain ⟨b,hb⟩ := recover_local (n:=n) q.val _ (unit q.val q.property)
    exact pin w q.val _ hn (fun e => q.property (e.symm ▸ hw)) b ⟨phiGL_mul_K _ b,hb⟩
  let T : Family S β := fun q => Classical.choice (supply q)
  let v := readout T raw σ
  have nv := native_readout w T raw σ nf
  have act (u : List Rows) (g : G) : traceAt v u g = profile β u * v g := by
    rw [traceAt,exact_filter]
    exact all_words T raw σ u g
  have old (g : G) (hg : Sampled w n S g) (u : List Rows) :
      traceAt raw u g = profile β u * raw g := by
    obtain ⟨B,_,_,_,_,_,sim,_,_,_,_,_,_,word,_⟩ := resolved
    have base := sim.1 g hg []
    rw [traceAt,traceAt,exact_filter,exact_filter] at base
    exact (sim.1 g hg u).symm.trans ((word u g).trans (congrArg (profile β u * ·) base))
  have same (g : G) (hg : Sampled w n S g) (u : List Rows) :
      traceAt v u g = traceAt raw u g := by
    rw [act,old g hg,show v g = raw g from agree_sampled w T raw σ hn nf old g hg]
  refine ⟨β,c,σ,T,joint,uniform w T raw hn nf,(retains w T raw σ nf 1 (root_pin hn)).trans one,
    cusp_of_finite w (full_cancel w T σ hw c),nv,all_satake w T raw σ nf,
    exact_value w T raw hn nf,order_free w T raw σ hn nf,retains w T raw σ nf,fun g hit =>
      retains w T raw σ nf g (shear_window hn g hit),?_,act,every_column w β v act,
    simultaneous w c σ hw β v one act same,?_,?_,route_continuity w v nv.level S,
    chart_routes w v nv.level S,?_⟩
  · intro r g
    rw [rowValue,act,profile,List.map_singleton,List.prod_singleton,sub_self]
  · intro ys tower i u
    obtain ⟨k,fromCut⟩ := Shared.all_coordinates w ys c σ hw tower i u
    refine ⟨k,fun m hm y hy a hit => ?_⟩
    exact (fromCut m hm y hy a).trans (retains w T raw σ nf _ hit).symm
  · intro U
    obtain ⟨d,_,_,table⟩ := frame_table w hw c σ β U ∅ ∅ 0
    have hc : Continuous (fun g => fun u : List Rows => profile β u * (stage w d).val g) :=
      continuous_pi fun u => continuous_const.mul (stage w d).property.1
    apply hc.continuousOn.congr
    intro y hy
    funext u
    exact (act u y).trans (congrArg (profile β u * ·)
      ((retains w T raw σ nf y hy.2).trans (table y hy.1).1.symm))
  intro q z D' X
  apply schedule σ D' X
  intro i
  have ze (m : ℕ) (hm : index S ⟨(q i).p,(q i).hp⟩ + 1 ≤ m) : D' i m = 0 := by
    unfold D'
    rw [rowValue,traceAt,exact_filter,rawWord_cons,sub_eq_zero]
    exact done T raw (q i) m hm (z i)
  exact (σ.agrees (x:=D' i) (y:=fun _ => 0) _ ze).trans (σ.constant 0)

#print axioms order_free
#print axioms batch

end JointSheets
end CrossColumns
end Singular
end Reverse
end HeckeGame
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace JointSheetsAudit
open Lean Foundations.NumberTheory.AbelianSurfaces.CyclicCut.Individual
private partial def visit (env : Environment) (root : Name) : StateM NameSet Unit := do
  if (← get).contains root then return
  modify (·.insert root)
  if let some c := env.find? root then
    for n in c.getUsedConstantsAsSet do
      if n.toString.startsWith "Ravel." || n.toString.contains "Foundations." || n.toString.startsWith "PisotSpec." then visit env n


set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  let root := ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.batch
  let names := ((visit env root).run {}).2.toList
  for target in [``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.uniform,``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.pin,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.onto,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.exchange,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.order_free,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.stationary,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.transport_cancel,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.full_cancel,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.carry_row,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.all_satake,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.channel,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.shear_pin,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.joint_identity,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.shared_selection, ``SheetSpan.fit, ``Shared.all_coordinates,
      ``Shared.all_words,``Shared.reread,``Shared.unique,
      ``SheetSpan.calibrate,``SheetSpan.differences,``nonreturn_orbit,``prime_slot,``compact_shear,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.every_column,
      ``split_return_at,``split_return,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.placed_cancel, ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.placed_level,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.all_residuals,``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.equations,``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.recover_local,``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.factor,``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.aligned,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.choose_reader,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.unique_read,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.finite_read,
      ``FullHistory.HeckeGame.prefix_field, ``frame_table,
      ``FullHistory.HeckeGame.Reverse.Singular.Balanced.anchored_history,
      ``FullHistory.HeckeGame.Reverse.Singular.Balanced.fill_pair,
      ``FullHistory.HeckeGame.realize, ``FullHistory.InvariantMove.available,
      ``PisotSpec.Reemission.field_mode_unique_of_boundary,
      ``FullHistory.HeckeGame.Reverse.Singular.ColumnMode.apply_both,
      ``FullHistory.HeckeGame.Reverse.Singular.Balanced.combine_local,
      ``FullHistory.HeckeGame.Reverse.Singular.Balanced.insert_row,
      ``FullHistory.HeckeGame.Reverse.Singular.Balanced.anchor,
      ``FullHistory.HeckeGame.Reverse.Singular.Balanced.survival,
      ``FullHistory.HeckeGame.Reverse.Singular.Balanced.extend,
      ``FullHistory.HeckeGame.Reverse.Singular.Balanced.boundary_dimension,
      ``FullHistory.HeckeGame.Reverse.Singular.Indexed.raw_discrepancy,
      ``FullHistory.HeckeGame.normalized_history,
      ``Foundations.Logic.Survival.complete_survival, ``FullHistory.Occupation.linked_read,
      ``exact_filter, ``accepted_iff, ``agreesAt_iff, ``FullHistory.word_history] do
    unless names.contains target do throwError "Missing {target} from {root}"
  for banned in [``FullHistory.HeckeGame.Reverse.Singular.Indexed.positive_depth,
      ``FullHistory.HeckeGame.Reverse.Singular.Indexed.transport] do
    if names.contains banned then throwError "Used aggregate transfer {banned}"
  let hits := names.filter fun name =>
    ["Galois","Faltings","Asymptotics","cusp_test","sample_params","sample_site",
      "same_unipotent","recurrent_zero","scale_read","constant_shear","close_pairs",
      "endpoint_cover","finite_frames","compactLevel"].any fun key => name.toString.contains key
  unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
  logInfo m!"{root} passed the ATG dependency audit ({names.length} project declarations)."
end JointSheetsAudit
