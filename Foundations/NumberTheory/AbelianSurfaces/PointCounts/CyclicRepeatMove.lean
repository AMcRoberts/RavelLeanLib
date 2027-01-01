import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicNonreturnOrbit

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {n : ℕ} (p : LocalHecke.Prime)
local notation "K" => (glK p n)
local notation "R" => (ResField p)
local notation "O" => (LocalInt p)
local notation "L" => (LocalField p)
local notation "Γ" => GL (Fin n) ℤ


namespace Individual
open Rat.HeightOneSpectrum Scalar.Betti.Central
variable [NeZero n]
variable (w : LocalHecke.Prime) (F : Finset LocalHecke.Prime)
local notation "Y" => glHecke p n (n-1)
local notation "X" => glHecke p n 1
local notation "D" => Sheets K Y

omit [NeZero n] in
theorem column_action (k : K) (a : D) :
    ∃ b : K, k.val * (a.out.val * Y) = (k • a : D).out.val * Y * b.val := by
  have eq : (k • a : D) = QuotientGroup.mk (k * a.out) :=
    congrArg (fun t : D => k • t) (Quotient.out_eq' a).symm
  have mem : ((k • a : D).out.val * Y)⁻¹ * (k.val * (a.out.val * Y)) ∈ K := by
    rw [eq,← mul_assoc k.val]
    exact QuotientGroup.eq.mp (column_eq _ _ (k * a.out))
  exact ⟨⟨_,mem⟩,(mul_inv_cancel_left _ _).symm⟩

def localReturn (a : D) : Prop :=
  ∃ b : K, X * (a.out.val * Y) * b.val = glHecke p n n

omit [NeZero n] in
theorem preserve_return (k u : K) (eq : X * k.val = u.val * X)
    (a : D) (hit : localReturn p (k • a)) : localReturn p a := by
  obtain ⟨b,hb⟩ := column_action p k a
  obtain ⟨d,hd⟩ := hit
  let C := glHecke p n n
  let A := a.out.val * Y
  let Z := (k • a : D).out.val * Y
  have step : u.val * (X * A) = X * Z * b.val := by
    rw [← mul_assoc,← eq,mul_assoc,show k.val * A = Z * b.val from hb,← mul_assoc X]
  have comm : u.val * C = C * u.val := Subgroup.mem_center_iff.mp (central_matrix p n) _
  refine ⟨b⁻¹ * d * u,?_⟩
  change X * A * (b.val⁻¹ * d.val * u.val) = C
  apply mul_left_cancel (a:=u.val)
  rw [← mul_assoc,step,← mul_assoc,← mul_assoc,mul_inv_cancel_right,
    show X * Z * d.val = C from hd,comm]

variable {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S

theorem return_local (hp : p ∉ S) (hn : 1 < n)
    (s : Sheets K X) (a : D) :
    let r : Rows := ⟨p,hp,localPi p,val_localPi p,1,le_rfl,NeZero.pos n,1⟩
    let t : Rows := ⟨p,hp,localPi p,val_localPi p,n-1,Nat.le_sub_one_of_lt hn,Nat.sub_le _ _,1⟩
    returnsTo r t s a ↔ localReturn p a := by
  intro r t
  let C := glHecke p n n
  let A := a.out.val * Y
  constructor
  · rintro ⟨b,e⟩
    change matrixAt p (s.out.val * X) * matrixAt p A * matrixAt p b.val = matrixAt p C at e
    rw [← map_mul,← map_mul] at e
    have h := congrArg (pr p) e
    rw [pr,pr,matrix_at,matrix_at,projGLAt_embedGLAt_same,projGLAt_embedGLAt_same] at h
    refine ⟨b * s.out,?_⟩
    change X * A * (b.val * s.out.val) = C
    have comm : s.out.val * C = C * s.out.val := Subgroup.mem_center_iff.mp (central_matrix p n) _
    apply mul_left_cancel (a:=s.out.val)
    rw [← mul_assoc,← mul_assoc,← mul_assoc,h,comm]
  rintro ⟨b,h⟩
  refine ⟨b * s.out⁻¹,?_⟩
  change matrixAt p (s.out.val * X) * matrixAt p A * matrixAt p (b.val * s.out.val⁻¹) = matrixAt p C
  rw [← map_mul,← map_mul,mul_assoc s.out.val X,mul_assoc s.out.val,
    ← mul_assoc (X*A),show X*A*b.val = C from h,← mul_assoc,
    show s.out.val * C = C * s.out.val from Subgroup.mem_center_iff.mp (central_matrix p n) _,
    mul_inv_cancel_right]

private theorem pivot_of_no_return (hp : p ∉ S) (hn : 1 < n)
    (s : Sheets K X) (z : D) (hz : ¬ localReturn p z) :
    ∃ i, i ≠ 0 ∧ (reduceK p n z.out).val i (last n) ≠ 0 := by
  let r : Rows := ⟨p,hp,localPi p,val_localPi p,1,le_rfl,NeZero.pos n,1⟩
  let t : Rows := ⟨p,hp,localPi p,val_localPi p,n-1,Nat.le_sub_one_of_lt hn,Nat.sub_le _ _,1⟩
  exact (nonreturn_pivot r t rfl rfl rfl s z).mp
    (fun hit => hz ((return_local p hp hn s z).mp hit))

private theorem conjugate_eq {H : Type} [Group H] (m a x k l : H) (act : a*x = x*l) :
    m*a*m⁻¹*(m*x*k) = m*x*k*(k⁻¹*l*k) := by
  rw [← mul_assoc,← mul_assoc,inv_mul_cancel_right,mul_assoc m a x,act,
    ← mul_assoc m x,← mul_assoc (m*x*k),← mul_assoc (m*x*k),mul_inv_cancel_right]

theorem arbitrary_first (hp : p ∉ S) (hn : 1 < n) (away : p ∉ F) (ne : p ≠ w)
    (s : Sheets K X) (a b : D) (ha : ¬ localReturn p a) (hb : ¬ localReturn p b) :
    ∃ (g : Γ) (l : K), Fixes F g ∧ deep w g ∧
      (intAt p n g).val * (s.out.val * X) = s.out.val * X * l.val ∧ l • a = b := by
  obtain ⟨c,⟨fix,dc⟩,sc⟩ := deep_reach p w F away ne 1 s
  let M := intAt p n c
  let u := M⁻¹ * s.out
  have ov : u ∈ overlap K X := QuotientGroup.eq.mp (sc.trans (Quotient.out_eq' s).symm)
  rw [mem_overlap,mul_assoc] at ov
  obtain ⟨k,ku⟩ : ∃ k : K, X * k.val = u.val * X :=
    ⟨⟨_,ov⟩,mul_inv_cancel_left _ _⟩
  have root : s.out.val * X = M.val * X * k.val := by
    rw [mul_assoc,ku,← mul_assoc]
    change _ = M.val * (M.val⁻¹ * s.out.val) * X
    rw [mul_inv_cancel_left]
  have pivot (z : D) (hz : ¬ localReturn p z) :=
    pivot_of_no_return p hp hn s (k • z) (fun h => hz (preserve_return p k u ku z h))
  obtain ⟨l,⟨g,hg,dg,act⟩,move⟩ := nonreturn_orbit p w F away ne hn _ _ (pivot a ha) (pivot b hb)
  refine ⟨c*g*c⁻¹,k⁻¹*l*k,?_,?_,?_,?_⟩
  · intro q hq
    rw [map_mul,map_mul,map_inv,fix q hq,hg q hq,mul_one,mul_inv_cancel]
  · unfold deep at dc dg ⊢
    rw [map_mul,map_mul,map_inv,dc,dg,mul_one,mul_inv_cancel]
  · rw [root,map_mul,map_mul,map_inv]
    exact conjugate_eq M.val (intAt p n g).val X k.val l.val act
  rw [mul_smul,mul_smul,move,inv_smul_smul]

#print axioms arbitrary_first
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
