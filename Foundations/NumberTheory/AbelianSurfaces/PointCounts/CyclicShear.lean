import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicReturn

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti Scalar.Betti.Central
open NumberField RamanujanBound.Statement Rat.HeightOneSpectrum Filter Topology
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 230000
variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "P" => LocalHecke.Prime
local notation "Params" => Fin n → Fin n → 𝔸[ℚ]
local notation "Addr" => Address n S
local notation "CSteps" => List (CentralStep n S)

def track (x : List Addr) (g : G) : Prop :=
  ∃ (a : CSteps) (u : goodMoves n S), g = endAtPath x * (travel a)⁻¹ * u.val

theorem track_nil : track (n:=n) (S:=S) [] 1 :=
  ⟨[],1,by change (1:G) = 1 * (1:G)⁻¹ * 1; simp⟩

theorem track_column (r : Rows) (k l : glK r.p n) :
    ∃ s : r.Sheet, ∃ u : goodMoves n S,
      matrixAt r.p (k.val * glHecke r.p n r.j * l.val) = point r s * u.val := by
  let s : r.Sheet := QuotientGroup.mk k
  let b := s.out.val * glHecke r.p n r.j
  let c := k.val * glHecke r.p n r.j * l.val
  have h : b⁻¹*c ∈ glK r.p n := by
    unfold c
    rw [← mul_assoc]
    exact (glK r.p n).mul_mem (QuotientGroup.eq.mp (column_eq _ _ k)) l.property
  have mem : matrixAt r.p (b⁻¹*c) ∈ goodMoves n S :=
    Subgroup.subset_closure ⟨r.p,r.hp,_,by rw [compact_eq]; exact h,rfl⟩
  refine ⟨s,⟨_,mem⟩,?_⟩
  change matrixAt r.p c = matrixAt r.p b * matrixAt r.p (b⁻¹*c)
  rw [← map_mul,mul_inv_cancel_left]

theorem ahead (x : List Addr) (p : P) (h : p ∉ primes x) (b : LocalGL p n) :
    Commute (matrixAt p b) (endAtPath x) := by
  induction x with
  | nil => exact Commute.one_right _
  | cons s xs ih =>
    change p ∉ s.1.p :: primes xs at h
    have ne : p ≠ s.1.p := fun e => h (List.mem_cons.mpr (.inl e))
    exact (ih fun t => h (List.mem_cons_of_mem _ t)).mul_right
      (show Commute _ (point s.1 s.2) from disjoint _ _ ne _ _)

theorem track_add {x : List Addr} {g : G} (hg : track x g)
    (r : Rows) (fresh : r.p ∉ primes x) (k l : glK r.p n) :
    ∃ s : r.Sheet, track (⟨r,s⟩::x)
      (matrixAt r.p (k.val * glHecke r.p n r.j * l.val) * g) := by
  obtain ⟨a,u,e⟩ := hg
  obtain ⟨s,v,eq⟩ := track_column r k l
  refine ⟨s,a,v*u,?_⟩
  rw [e,← mul_assoc,← mul_assoc,(ahead x r.p fresh _).eq,eq,endAtPath,
    ← mul_assoc,Subgroup.coe_mul]
  have commute : v.val * (travel a)⁻¹ = (travel a)⁻¹ * v.val :=
    (show Commute v.val (travel a) from (travel_central _ _).symm).inv_right.eq
  rw [mul_assoc _ v.val (travel a)⁻¹,commute,← mul_assoc, mul_assoc _ v.val]

theorem reverse_local [NeZero n] (p : P) :
    ∃ k l : glK p n, (glHecke p n 1)⁻¹ =
      (glHecke p n n)⁻¹ * (k.val * glHecke p n (n-1) * l.val) := by
  let σ := Equiv.swap (0 : Fin n) (last n)
  let k := glPerm p σ
  refine ⟨k,k⁻¹,?_⟩
  apply (eq_inv_mul_iff_mul_eq).mpr
  change glHecke p n n * (glHecke p n 1)⁻¹ = k.val * glHecke p n (n-1) * k.val⁻¹
  apply (eq_mul_inv_iff_mul_eq).mpr
  apply Units.ext
  apply Matrix.ext
  intro i j
  have hx : (σ i).val < n-1 ↔ i.val ≠ 0 := by
    have swap : σ 0 = last n := Equiv.swap_apply_left _ _
    have iff : σ i = last n ↔ i = 0 := by rw [← swap,Equiv.apply_eq_iff_eq]
    have il : (σ i).val < n := (σ i).isLt
    have val : (σ i).val = n-1 ↔ i.val = 0 := by
      change (σ i).val = (last n).val ↔ i.val = (0 : Fin n).val
      rw [← Fin.ext_iff,← Fin.ext_iff,iff]
    omega
  change ((diagonal fun a : Fin n => (if a.val < n then localPi p else 1).val) *
    (diagonal fun a : Fin n => (if a.val < 1 then localPi p else 1).inv) * k.val.val) i j =
    (k.val.val * (diagonal fun a : Fin n => (if a.val < n-1 then localPi p else 1).val)) i j
  rw [Matrix.mul_assoc,Matrix.diagonal_mul,Matrix.diagonal_mul,Matrix.mul_diagonal,if_pos i.isLt]
  have perm : k.val.val i j = if σ i = j then 1 else 0 := rfl
  rw [perm]
  by_cases eq : σ i = j
  · rw [if_pos eq]
    subst j
    by_cases hi : i.val = 0
    · rw [if_pos (show i.val < 1 by omega),if_neg (mt hx.mp (not_not.mpr hi)),mul_one,
        (localPi p).val_inv,one_mul,Units.val_one]
    rw [if_neg (show ¬ i.val < 1 by omega),if_pos (hx.mpr hi),mul_one,one_mul,
      show (1 : (LocalField p)ˣ).inv = 1 from rfl,mul_one]
  rw [if_neg eq,mul_zero,mul_zero,zero_mul]

theorem extend_back [NeZero n] (hn : 1 < n) {x : List Addr} {g : G} (h : track x g)
    (p : P) (hp : p ∉ S) (fresh : p ∉ primes x) :
    ∃ s : Addr, s.1.p = p ∧ track (s::x) ((stepAt n p)⁻¹ * g) := by
  let r : Rows := ⟨p,hp,localPi p,val_localPi p,n-1,by omega,by omega,1⟩
  let c : CentralStep n S :=
    ⟨⟨p,hp,localPi p,val_localPi p,n,NeZero.pos n,le_rfl,1⟩,rfl⟩
  obtain ⟨k,l,e⟩ := reverse_local (n:=n) p
  obtain ⟨s,a,u,eq⟩ := track_add h r fresh k l
  refine ⟨⟨r,s⟩,rfl,a ++ [c],u,?_⟩
  have st : (stepAt n p)⁻¹ = (move c)⁻¹ *
      matrixAt p (k.val * glHecke p n (n-1) * l.val) := by
    rw [stepAt,← map_inv,e,map_mul,map_inv]
    rfl
  have prod : travel (a ++ [c]) = travel a * move c := by
    simp only [travel,List.map_append,List.map_cons,List.map_nil,List.prod_append,
      List.prod_cons,List.prod_nil,mul_one]
  have left : Commute (move c) (endAtPath (⟨r,s⟩::x)) := move_central _ _
  rw [st,mul_assoc]
  change (move c)⁻¹ * (matrixAt r.p (k.val * glHecke r.p n r.j * l.val) * g) = _
  rw [eq,prod,_root_.mul_inv_rev,← mul_assoc,← mul_assoc,left.inv_left.eq,mul_assoc _ (move c)⁻¹]

theorem extend_front [NeZero n] {x : List Addr} {g : G} (h : track x g)
    (p : P) (hp : p ∉ S) (fresh : p ∉ primes x) :
    ∃ s : Addr, s.1.p = p ∧ track (s::x) (stepAt n p * g) := by
  let r : Rows := ⟨p,hp,localPi p,val_localPi p,1,le_rfl,NeZero.pos n,1⟩
  obtain ⟨s,e⟩ := track_add h r fresh 1 1
  rw [Subgroup.coe_one,one_mul,mul_one] at e
  exact ⟨⟨r,s⟩,rfl,e⟩

def ratio (p q r s : P) :=
  (globalPrime p)⁻¹ * (globalPrime q * ((globalPrime s)⁻¹ * globalPrime r))

def cycleAt (n : ℕ) (p q r s : P) :=
  stepAt n p * ((stepAt n q)⁻¹ * (stepAt n s * (stepAt n r)⁻¹))

theorem pair_eq (p q : P) : pairAt n p q =
    ratAdele n (front n ((globalPrime p)⁻¹ * globalPrime q)) * (stepAt n p * (stepAt n q)⁻¹) := by
  rw [pairAt,rescaleAt,rescaleAt,_root_.mul_inv_rev,map_inv (ratAdele n) (front n (globalPrime q)),inv_inv,
    map_mul (front n),map_mul (ratAdele n),map_inv (front n),mul_assoc,mul_assoc,
    ((rat_comm (n:=n) (globalPrime q) q).inv_right).eq.symm,
    ← mul_assoc (stepAt n p), (rat_comm (n:=n) (globalPrime q) p).eq.symm,mul_assoc]

theorem cycle_eq (p q r s : P) : pairAt n p q * (pairAt n r s)⁻¹ =
    ratAdele n (front n (ratio p q r s)) * cycleAt n p q r s := by
  let b := (globalPrime s)⁻¹ * globalPrime r
  have c := (rat_comm (n:=n) b p).mul_right (rat_comm (n:=n) b q).inv_right
  have rev : (pairAt n r s)⁻¹ = pairAt n s r := by rw [pairAt,pairAt,_root_.mul_inv_rev,inv_inv]
  rw [rev]
  change pairAt n p q * pairAt n s r = _
  rw [pair_eq,pair_eq,← mul_assoc,mul_assoc _ (stepAt n p * _),c.eq.symm,
    ← mul_assoc _ (ratAdele n (front n b)),← map_mul (ratAdele n),← map_mul (front n)]
  simp only [ratio,b,cycleAt,mul_assoc]

theorem local_shear (p : P) (a : ℚˣ) (x : Fin n → Fin n → LocalField p) :
    unipotent 1 (fun i j => adeleAt p (x i j)) * ratAdele n (front n a) =
    ratAdele n (front n a) * matrixAt p
      (unipotent 1 (fun i j => (algebraMap ℚ (LocalField p) a.val)⁻¹ * x i j)) := by
  rw [lift_unip]
  apply joint
  · rw [map_mul,map_mul,arch_one,arch_one,one_mul,mul_one]
  rw [map_mul,map_mul,matrix_at,matrix_at]
  apply finite_slide
  change unipotent 1 x * pr p (ratAdele n (front n a)) =
    pr p (ratAdele n (front n a)) * _
  rw [pr_rat,front_map]
  let t := Units.map (algebraMap ℚ (LocalField p)).toMonoidHom a
  apply Units.ext
  apply Matrix.ext
  intro i j
  change ((unipotent 1 x).val * diagonal (fun i : Fin n => (if i.val < 1 then t else 1).val)) i j =
    (diagonal (fun i : Fin n => (if i.val < 1 then t else 1).val) *
      (unipotent 1 (fun i j => t.val⁻¹ * x i j)).val) i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases e : i = j
  · subst j
    simp only [unipotent,Matrix.add_apply,Matrix.of_apply,if_neg (show ¬(i.val < 1 ∧ 1 ≤ i.val) by omega),add_zero,Matrix.one_apply_eq,one_mul,mul_one]
  by_cases hit : i.val < 1 ∧ 1 ≤ j.val
  · simp [unipotent,e,hit,not_lt.mpr hit.2]
  simp only [unipotent,Matrix.add_apply,Matrix.of_apply,if_neg hit,Matrix.one_apply_ne e,
    add_zero,zero_mul,mul_zero]

theorem shear_mem (p q r s : P) (hq : p ≠ q) (hr : p ≠ r) (hs : p ≠ s)
    (x : Fin n → Fin n → LocalField p)
    (hx : ∀ i j, (natGenerator p : LocalField p) * x i j ∈ LocalInt p) :
    unipotent 1 (fun i j => (algebraMap ℚ (LocalField p) (ratio p q r s).val)⁻¹ * x i j)
      ∈ glK p n := by
  let F := algebraMap ℚ (LocalField p)
  have v (a : P) (ne : p ≠ a) :
      Valued.v (F (globalPrime a).val) = 1 := by
    change Valued.v (F (natGenerator a)) = 1
    rw [map_natCast,gen_else a p ne]
  let t := globalPrime q * ((globalPrime s)⁻¹ * globalPrime r)
  have ok : Valued.v (F t.val) = 1 := by
    rw [show t = _ * _ from rfl,Units.val_mul,Units.val_mul,Units.val_inv_eq_inv_val,
      map_mul F,map_mul F,map_inv₀ F,map_mul,map_mul,map_inv₀,v q hq,v s hs,v r hr,inv_one,one_mul,one_mul]
  have good (i j : Fin n) : (F (ratio p q r s).val)⁻¹ * x i j ∈ LocalInt p := by
    change (F ((globalPrime p)⁻¹ * t).val)⁻¹ * x i j ∈ LocalInt p
    rw [Units.val_mul,Units.val_inv_eq_inv_val,map_mul,map_inv₀,_root_.mul_inv_rev,
      inv_inv,mul_assoc,show F (globalPrime p).val = (natGenerator p : LocalField p) from map_natCast F _]
    apply mul_mem _ (hx i j)
    change Valued.v (F t.val)⁻¹ ≤ 1
    rw [map_inv₀,ok,inv_one]
  rw [← compact_eq]
  let y : Fin n → Fin n → LocalInt p := fun i j => ⟨_,good i j⟩
  exact ⟨unipotent 1 y,unip_map _ _ _⟩

def SameSheets (S : Finset P) (f : G → ℂ) : Prop :=
  ∀ (r : HeckeConstraint n S) (x : List (Address n S)) (s t : r.Sheet),
    (r.p :: primes x).Nodup → ∀ g h, track (⟨r,s⟩::x) g → track (⟨r,t⟩::x) h → f g = f h

theorem shear_value [NeZero n] (hn : 1 < n) (f : G → ℂ) (same : SameSheets S f)
    (left : ∀ γ g, f (ratAdele n γ * g) = f g)
    (p q r s : P) (hp : p ∉ S) (hq : q ∉ S) (hr : r ∉ S) (hs : s ∉ S)
    (lo : natGenerator p < natGenerator q) (mid : natGenerator q < natGenerator r)
    (hi : natGenerator r < natGenerator s)
    (x : Fin n → Fin n → LocalField p)
    (hx : ∀ i j, (natGenerator p : LocalField p) * x i j ∈ LocalInt p) :
    let g := pairAt n p q * (pairAt n r s)⁻¹
    f (unipotent 1 (fun i j => adeleAt p (x i j)) * g) = f g := by
  intro g
  have nd : [p,q,s,r].Nodup := by
    have ne {u v : P} (h : natGenerator u < natGenerator v) : u ≠ v :=
      fun e => h.ne (congrArg natGenerator e)
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,or_false,
      not_or]
    exact ⟨⟨ne lo,ne (lo.trans (mid.trans hi)),ne (lo.trans mid)⟩,
      ⟨ne (mid.trans hi),ne mid⟩,(ne hi).symm,id,trivial⟩
  obtain ⟨i,ei,ti⟩ := extend_back (n:=n) hn track_nil r hr (by simp [primes])
  rw [mul_one] at ti
  obtain ⟨j,ej,tj⟩ := extend_front ti s hs (by
    simp only [primes,List.map_cons,List.map_nil,ei]; exact (List.nodup_cons.mp
      (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).1)
  obtain ⟨k,ek,tk⟩ := extend_back hn tj q hq (by
    simp only [primes,List.map_cons,List.map_nil,ei,ej]; exact (List.nodup_cons.mp
      (List.nodup_cons.mp nd).2).1)
  let a : Rows := ⟨p,hp,localPi p,val_localPi p,1,le_rfl,NeZero.pos n,1⟩
  have nd' : (a.p :: primes [k,j,i]).Nodup := by
    simp only [primes,List.map_cons,List.map_nil,ei,ej,ek]; exact nd
  let u : glK p n := ⟨_,shear_mem p q r s (by rintro rfl; omega)
    (by rintro rfl; omega) (by rintro rfl; omega) x hx⟩
  obtain ⟨b,hb⟩ := track_add tk a (List.nodup_cons.mp nd').1 u 1
  obtain ⟨c,hc⟩ := track_add tk a (List.nodup_cons.mp nd').1 1 1
  rw [Subgroup.coe_one,mul_one,map_mul (matrixAt a.p)] at hb
  rw [Subgroup.coe_one,mul_one,one_mul] at hc
  unfold g
  rw [cycle_eq,← mul_assoc,local_shear,mul_assoc,left,left,cycleAt,← mul_assoc]
  exact same a _ b c nd' _ _ hb hc
#print axioms shear_value
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
