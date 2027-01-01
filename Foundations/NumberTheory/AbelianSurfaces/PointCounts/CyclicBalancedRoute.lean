import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicColumnRigidity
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

namespace Balanced
local notation "P" => LocalHecke.Prime

section Local
variable (p : LocalHecke.Prime)
local notation "D" => glHecke p n
local notation "U" => (LocalField p)ˣ

def diagEntry (j : ℕ) (i : Fin n) : U := if i.val < j then localPi p else 1

omit [NeZero n] in
theorem diag_mul (a b : Fin n → U) :
    glDiag p a * glDiag p b = glDiag p (fun i => a i * b i) := by
  apply Units.ext
  change Matrix.diagonal (fun i => (a i).val) * Matrix.diagonal (fun i => (b i).val) = _
  rw [Matrix.diagonal_mul_diagonal]
  rfl

omit [NeZero n] in
theorem perm_diag (σ : Equiv.Perm (Fin n)) (j : ℕ) :
    (glPerm p σ).val * D j * (glPerm p σ).val⁻¹ =
      glDiag p (fun i => diagEntry p j (σ i)) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply Units.ext
  apply Matrix.ext
  intro i k
  let M : Matrix (Fin n) (Fin n) (LocalField p) := (glPerm p σ).val.val
  change (M * Matrix.diagonal (fun b : Fin n => (diagEntry p j b).val)) i k =
    (Matrix.diagonal (fun b : Fin n => (diagEntry p j (σ b)).val) * M) i k
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  have entry : M i k = if σ i = k then 1 else 0 := rfl
  rw [entry]
  by_cases eq : σ i = k
  · rw [if_pos eq,eq,one_mul,mul_one]
  rw [if_neg eq,zero_mul,mul_zero]

def rotateBy (a : Fin n) : Equiv.Perm (Fin n) where
  toFun i := i - a
  invFun i := i + a
  left_inv i := sub_add_cancel i a
  right_inv i := add_sub_cancel_right i a

theorem entry_rule (a i : Fin n) (j : ℕ) (hj : j ≤ n) :
    diagEntry p j (rotateBy a i) * diagEntry p a.val i =
    if a.val + j ≤ n then diagEntry p (a.val+j) i
    else diagEntry p (a.val+j-n) i * diagEntry p n i := by
  have idx : (rotateBy a i).val = (i-a).val := rfl
  unfold diagEntry
  rw [idx,if_pos i.isLt]
  rcases lt_or_ge i.val a.val with h|h
  · have e : (i-a).val < j ↔ n + i.val < a.val + j := by
      rw [Fin.coe_sub_iff_lt.mpr (show i < a from h),
        Nat.sub_lt_iff_lt_add (a.isLt.le.trans (Nat.le_add_right _ _)),Nat.add_comm j]
    rw [if_pos h]
    by_cases small : a.val + j ≤ n
    · have miss := (not_lt_of_ge (small.trans (Nat.le_add_right n i.val)))
      rw [if_pos small,if_neg (mt e.mp miss),if_pos (h.trans_le (Nat.le_add_right _ _)),one_mul]
    rw [if_neg small]
    have iff' : (i-a).val < j ↔ i.val < a.val+j-n := by
      rw [e,Nat.lt_sub_iff_add_lt,Nat.add_comm i.val]
    simp only [iff']
  · have e : (i-a).val < j ↔ i.val < a.val + j := by
      rw [Fin.sub_val_of_le (show a ≤ i from h),Nat.sub_lt_iff_lt_add h,Nat.add_comm j]
    simp only [if_neg (not_lt_of_ge h),mul_one,e]
    by_cases small : a.val+j ≤ n
    · rw [if_pos small]
    have short : a.val + j - n ≤ i.val :=
      Nat.sub_le_iff_le_add.mpr (Nat.add_le_add h hj)
    rw [if_neg small,if_pos (i.isLt.trans (lt_of_not_ge small)),
      if_neg (not_lt_of_ge short),one_mul]

theorem combine_local {a j : ℕ} (ha : a ≤ n) (pos : 1 ≤ j) (hj : j ≤ n) :
    ∃ (k : glK p n) (d : ℕ), 1 ≤ d ∧ d ≤ n ∧
      (k.val * D j * k.val⁻¹ * D a = D d ∨
       k.val * D j * k.val⁻¹ * D a = D d * D n) := by
  rcases lt_or_eq_of_le ha with lt|eq
  · let b : Fin n := ⟨a,lt⟩
    let k := glPerm p (rotateBy b)
    have e : k.val * D j * k.val⁻¹ * D a =
        glDiag p (fun i => diagEntry p j (rotateBy b i) * diagEntry p b.val i) := by
      rw [← diag_mul,← perm_diag]
      rfl
    by_cases small : a+j ≤ n
    · refine ⟨k,a+j,pos.trans (Nat.le_add_left _ _),small,Or.inl ?_⟩
      rw [e]
      exact congrArg (glDiag p) (funext fun i =>
        (entry_rule p b i j hj).trans (if_pos small))
    refine ⟨k,a+j-n,Nat.sub_pos_of_lt (lt_of_not_ge small),
      Nat.sub_le_iff_le_add.mpr (Nat.add_le_add ha hj),Or.inr ?_⟩
    rw [e]
    exact (congrArg (glDiag p) (funext fun i =>
      (entry_rule p b i j hj).trans (if_neg small))).trans (diag_mul p _ _).symm
  subst a
  exact ⟨1,j,pos,hj,Or.inr (by rw [Subgroup.coe_one,one_mul,inv_one,mul_one])⟩
end Local

omit [NeZero n] in
theorem carry (p : LocalHecke.Prime) (ts : List Rows) (a : Route ts) (k : glK p n) :
    ∃ (b : Route ts) (l : glK p n),
      matrixAt p k.val * walk ts a = walk ts b * matrixAt p l.val := by
  induction ts generalizing k with
  | nil => exact ⟨(),k,(mul_one _).trans (one_mul _).symm⟩
  | cons r ts ih =>
    change r.Sheet × Route ts at a
    by_cases e : p = r.p
    · subst p
      obtain ⟨l,eq⟩ := shift_column r.p (glHecke r.p n r.j) k a.1
      obtain ⟨b,t,rest⟩ := ih a.2 l
      refine ⟨(k • a.1,b),t,?_⟩
      change matrixAt r.p k.val * (point r a.1 * walk ts a.2) =
        (point r (k • a.1) * walk ts b) * matrixAt r.p t.val
      rw [← mul_assoc,point,← map_mul,eq,map_mul (matrixAt r.p) _ l.val,mul_assoc,rest,mul_assoc]
      rfl
    obtain ⟨b,l,rest⟩ := ih a.2 k
    refine ⟨(a.1,b),l,?_⟩
    change matrixAt p k.val * (point r a.1 * walk ts a.2) =
      (point r a.1 * walk ts b) * matrixAt p l.val
    rw [← mul_assoc,point,CyclicCut.disjoint p r.p e,mul_assoc,rest,mul_assoc]

def emitted (ts : List Rows) (x : G) :=
  ∃ (a : Route ts) (k : goodMoves n S), x = walk ts a * k.val

def rotateStep (q : Rows) (k : glK q.p n) : G :=
  matrixAt q.p (k.val * glHecke q.p n q.j * k.val⁻¹)

omit [NeZero n] in
theorem emit {ts : List Rows} {x : G} (hx : emitted ts x) (q : Rows) (k : glK q.p n) :
    emitted (q::ts) (rotateStep q k * x) := by
  obtain ⟨a,u,rfl⟩ := hx
  let s : q.Sheet := QuotientGroup.mk k
  let t := s.out.val * glHecke q.p n q.j
  let v := k.val * glHecke q.p n q.j * k.val⁻¹
  have mem : t⁻¹ * v ∈ glK q.p n := by
    unfold v
    rw [← mul_assoc]
    exact (glK q.p n).mul_mem (QuotientGroup.eq.mp (column_eq _ _ k))
      ((glK q.p n).inv_mem k.property)
  let l : glK q.p n := ⟨t⁻¹ * v,mem⟩
  obtain ⟨b,g,rest⟩ := carry q.p ts a l
  have eq : rotateStep q k = point q s * matrixAt q.p l.val := by
    change matrixAt q.p v = matrixAt q.p t * matrixAt q.p (t⁻¹ * v)
    rw [← map_mul,mul_inv_cancel_left]
  have good : matrixAt q.p g.val ∈ goodMoves n S :=
    Subgroup.subset_closure ⟨q.p,q.hp,_,by rw [compact_eq]; exact g.property,rfl⟩
  refine ⟨(s,b),⟨_,(goodMoves n S).mul_mem good u.property⟩,?_⟩
  change _ = (point q s * walk ts b) * (matrixAt q.p g.val * u.val)
  rw [eq,← mul_assoc _ (walk ts a),mul_assoc _ (matrixAt q.p l.val),rest]
  simp only [mul_assoc]

def step (q : Rows) := matrixAt q.p (glHecke q.p n q.j)
def base (ts : List Rows) := (ts.map step).prod
def places (ts : List Rows) := ts.map HeckeConstraint.p

omit [NeZero n] in
theorem base_cons (q : Rows) (ts : List Rows) : base (q::ts) = step q * base ts := rfl

theorem insert_row (q : Rows) (ts : List Rows) (unique : (places ts).Nodup) :
    ∃ (k : glK q.p n) (ys : List Rows) (a : Steps),
      (places ys).Nodup ∧ (∀ p ∈ places ys, p = q.p ∨ p ∈ places ts) ∧
      rotateStep q k * base ts = base ys * travel a := by
  induction ts with
  | nil =>
    refine ⟨1,[q],[],List.nodup_singleton _,fun p h =>
      Or.inl (List.mem_singleton.mp h),?_⟩
    change matrixAt q.p ((1 : glK q.p n).val * glHecke q.p n q.j * (1 : glK q.p n).val⁻¹) * 1 =
      (matrixAt q.p (glHecke q.p n q.j) * 1) * 1
    rw [Subgroup.coe_one,one_mul,inv_one,mul_one,mul_one,mul_one,mul_one]
  | cons r ts ih =>
    change (r.p :: places ts).Nodup at unique
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    by_cases same : q.p = r.p
    · obtain ⟨k,d,hd,le,eq⟩ := combine_local q.p (n:=n) r.hj q.lo q.hj
      let s : Rows := ⟨q.p,q.hp,q.ϖ,q.hϖ,d,hd,le,q.g⟩
      have ok : (places (s::ts)).Nodup :=
        List.nodup_cons.mpr ⟨show q.p ∉ places ts from same.symm ▸ fresh,nd⟩
      have sub (p) (h : p ∈ places (s::ts)) : p = q.p ∨ p ∈ places (r::ts) := by
        rcases List.mem_cons.mp h with h|h
        · exact Or.inl h
        exact Or.inr (List.mem_cons_of_mem _ h)
      have e : step r = matrixAt q.p (glHecke q.p n r.j) := by rw [step,same]
      rcases eq with direct | extra
      · refine ⟨k,s::ts,[],ok,sub,?_⟩
        rw [base_cons,e,← mul_assoc,rotateStep,← map_mul,direct,base_cons]
        exact (mul_one _).symm
      let z : CentralStep n S :=
        ⟨⟨q.p,q.hp,q.ϖ,q.hϖ,n,NeZero.pos n,le_rfl,q.g⟩,rfl⟩
      refine ⟨k,s::ts,[z],ok,sub,?_⟩
      rw [base_cons,e,← mul_assoc,rotateStep,← map_mul,extra,map_mul,base_cons]
      change (step s * CyclicCut.move z) * base ts =
        step s * base ts * (CyclicCut.move z * 1)
      rw [mul_one,mul_assoc,move_central,mul_assoc]
    obtain ⟨k,ys,a,ny,sub,eq⟩ := ih nd
    have miss : r.p ∉ places ys := by
      intro hr
      exact (sub _ hr).elim (fun e => same e.symm) fresh
    refine ⟨k,r::ys,a,List.nodup_cons.mpr ⟨miss,ny⟩,?_,?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with h|h
      · exact Or.inr (List.mem_cons.mpr (Or.inl h))
      exact (sub p h).imp_right (List.mem_cons_of_mem _)
    have swap : rotateStep q k * step r = step r * rotateStep q k :=
      CyclicCut.disjoint _ _ same _ _
    rw [base_cons,base_cons,← mul_assoc,swap,mul_assoc,eq,mul_assoc]

theorem balanced (u : List Rows) :
    ∃ (ts : List Rows) (a : Steps), (places ts).Nodup ∧ emitted u (base ts * travel a) := by
  induction u with
  | nil => exact ⟨[],[],List.nodup_nil,(),1,rfl⟩
  | cons r u ih =>
    obtain ⟨ts,a,nd,h⟩ := ih
    obtain ⟨k,ys,b,ny,_,eq⟩ := insert_row r ts nd
    have add := emit h r k
    rw [← mul_assoc,eq,mul_assoc] at add
    refine ⟨ys,b ++ a,ny,?_⟩
    rw [travel,List.map_append,List.prod_append]
    exact add

omit [NeZero n] in
theorem base_track (ts : List Rows) (nd : (places ts).Nodup) :
    ∃ l : List Addr, primes l = places ts ∧ track l (base ts) := by
  induction ts with
  | nil => exact ⟨[],rfl,track_nil⟩
  | cons r ts ih =>
    change (r.p :: places ts).Nodup at nd
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨l,eq,h⟩ := ih rest
    obtain ⟨s,child⟩ := track_add h r (by rw [eq]; exact fresh) 1 1
    refine ⟨⟨r,s⟩::l,congrArg (r.p :: ·) eq,?_⟩
    rw [Subgroup.coe_one,one_mul,mul_one] at child
    exact child

omit [NeZero n] in
theorem on_orbit (x : G) (a : Steps) (k : goodMoves n S) :
    x * (travel a)⁻¹ * k.val ∈ orbitAt w S x := by
  refine ⟨1,a,k,1,1,map_one _,?_,zero_lt_one,?_⟩
  · rw [map_one]
    exact Filter.Eventually.self_of_nhds (level_near w)
  rw [dilation_one,map_one,one_mul,mul_one,mul_one]

/-- The balanced route exists in every word, including arbitrary
repetitions of the same prime at different Hecke degrees. -/
theorem anchor (u : List Rows) :
    ∃ a : Route u, Reached w ∅ S (walk u a) := by
  obtain ⟨ts,b,nd,a,k,e⟩ := balanced u
  obtain ⟨l,eq,h⟩ := base_track ts nd
  obtain ⟨d,v,hd⟩ := h
  have clean : Preselect.clean ∅ l :=
    ⟨eq.symm ▸ nd,fun _ _ => Finset.notMem_empty _⟩
  have hit : Reached w ∅ S (base ts) := by
    rw [hd]
    exact .target (.move (.path l clean) (on_orbit w _ d v))
  have offset : base ts = walk u a * (travel b)⁻¹ * k.val := by
    have comm : Commute k.val (travel b) := (travel_central _ _).symm
    rw [mul_assoc,← comm.inv_right.eq,← mul_assoc,← e,mul_inv_cancel_right]
  have within : base ts ∈ orbitAt w S (walk u a) := by
    rw [offset]
    exact on_orbit w _ b k
  exact ⟨a,.link hit (.symm (.orbit _ _ within))⟩

omit [NeZero n] in
theorem commute_step (a b : Rows) : Commute (step a) (step b) := by
  by_cases e : a.p = b.p
  · change matrixAt a.p _ * matrixAt b.p _ = matrixAt b.p _ * matrixAt a.p _
    rw [e,← map_mul,← map_mul,glHecke,glHecke,diag_mul,diag_mul]
    exact congrArg (fun d => matrixAt b.p (glDiag b.p d)) (funext fun i => mul_comm _ _)
  exact CyclicCut.disjoint _ _ e _ _

omit [NeZero n] in
theorem commute_base (xs ys : List Rows) : Commute (base xs) (base ys) := by
  have one (x : Rows) : Commute (step x) (base ys) := by
    induction ys with
    | nil => exact Commute.one_right _
    | cons y ys ih => exact (commute_step x y).mul_right ih
  induction xs with
  | nil => exact Commute.one_left _
  | cons x xs ih => exact (one x).mul_left ih

omit [NeZero n] in
theorem integral_good (k : goodMoves n S) : finite n k.val ∈ integralLevelGL n := by
  have sub : goodMoves n S ≤ (integralLevelGL n).comap (finite n) := by
    unfold goodMoves
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨p,hp,b,hb,rfl⟩
    rw [compact_eq] at hb
    change finite n (matrixAt p b) ∈ integralLevelGL n
    rw [matrix_at]
    exact (embedIntegralGL n p ⟨b,hb⟩).property
  exact sub k.property

omit [NeZero n] in
theorem turn_good (r : Rows) (k : goodMoves n S) (l : glK r.p n) :
    ∃ (s : r.Sheet) (v : goodMoves n S), k.val * rotateStep r l = point r s * v.val := by
  let a : glK r.p n := ⟨pr r.p k.val,integral_good k r.p⟩
  have mem : matrixAt r.p a.val ∈ goodMoves n S :=
    Subgroup.subset_closure ⟨r.p,r.hp,_,by rw [compact_eq]; exact a.property,rfl⟩
  let d : goodMoves n S := k * (⟨_,mem⟩ : goodMoves n S)⁻¹
  have off : pr r.p d.val = 1 := by
    change pr r.p (k.val * (matrixAt r.p a.val)⁻¹) = 1
    rw [pr,map_mul (finite n),map_inv (finite n),matrix_at,map_mul,map_inv,
      projGLAt_embedGLAt_same]
    exact mul_inv_cancel _
  have prod : d.val * matrixAt r.p a.val = k.val := inv_mul_cancel_right _ _
  obtain ⟨s,v,eq⟩ := track_column r (a*l) l⁻¹
  refine ⟨s,d*v,?_⟩
  rw [← prod,mul_assoc,rotateStep,← map_mul,← mul_assoc,← mul_assoc]
  change d.val * matrixAt r.p ((a*l).val * glHecke r.p n r.j * (l⁻¹).val) = _
  rw [eq,← mul_assoc,point,← commute_at _ _ off,mul_assoc]
  rfl

def Normal (S : Finset P) (x : G) :=
  ∃ (ts : List (HeckeConstraint n S)) (a : List (CentralStep n S)) (k : goodMoves n S),
    (places ts).Nodup ∧ base ts * travel a = x * k.val

omit [NeZero n] in
theorem initial : Normal S (1 : G) := ⟨[],[],1,List.nodup_nil,rfl⟩

omit [NeZero n] in
theorem normal_reached {x : G} (h : Normal S x) : Reached w ∅ S x := by
  obtain ⟨ts,b,k,nd,e⟩ := h
  obtain ⟨l,eq,d,v,hd⟩ := base_track ts nd
  have clean : Preselect.clean ∅ l :=
    ⟨eq.symm ▸ nd,fun _ _ => Finset.notMem_empty _⟩
  have hit : Reached w ∅ S (base ts) := by
    rw [hd]
    exact .target (.move (.path l clean) (on_orbit w _ d v))
  have offset : base ts = x * (travel b)⁻¹ * k.val := by
    have comm : Commute k.val (travel b) := (travel_central _ _).symm
    rw [mul_assoc,← comm.inv_right.eq,← mul_assoc,← e,mul_inv_cancel_right]
  have within : base ts ∈ orbitAt w S x := offset.symm ▸ on_orbit w x b k
  exact .link hit (.symm (.orbit _ _ within))

theorem extend {x : G} (h : Normal S x) (q : Rows) :
    ∃ s : q.Sheet, Normal S (x * point q s) := by
  obtain ⟨ts,a,k,nd,hx⟩ := h
  obtain ⟨l,ys,b,ny,_,eq⟩ := insert_row q ts nd
  have exchange : Commute (rotateStep q l) (base ts) := by
    have both : Commute (rotateStep q l * base ts) (base ts) := by
      rw [eq]
      exact (commute_base ys ts).mul_left (travel_central b (base ts))
    exact mul_right_cancel (b := base ts) (both.eq.trans (mul_assoc _ _ _).symm)
  obtain ⟨s,v,hv⟩ := turn_good q k l
  refine ⟨s,ys,b ++ a,v,ny,?_⟩
  calc
    base ys * travel (b ++ a) = base ys * travel b * travel a := by
      rw [travel,List.map_append,List.prod_append,mul_assoc]; rfl
    _ = rotateStep q l * base ts * travel a := by rw [eq]
    _ = base ts * travel a * rotateStep q l := by
      rw [exchange.eq,mul_assoc,← travel_central,mul_assoc]
    _ = x * point q s * v.val := by rw [hx,mul_assoc,hv,mul_assoc]

section Schedule
variable (r : ℕ → HeckeConstraint n S)

/-- A level records the retained occurrences in reverse chronological order.
The filter checks the entire accumulated endpoint after adding the new digit. -/
def paths : ℕ → Finset (List Addr)
  | 0 => {[]}
  | m+1 =>
    let _ := localSheetsGLFintype (r m).p n (r m).j (r m).hj
    ((paths m).biUnion fun l =>
      Finset.univ.image fun s : (r m).Sheet => (⟨r m,s⟩ : Addr)::l).filter
      fun l => Normal S (endAtPath l)

abbrev Level (m : ℕ) := ↥(paths r m)

omit [NeZero n] in
theorem path_step (m : ℕ) (l : List Addr) :
    l ∈ paths r (m+1) ↔ (∃ a ∈ paths r m, ∃ s : (r m).Sheet,
       (⟨r m,s⟩ : Addr)::a = l) ∧ Normal S (endAtPath l) := by
  let _ := localSheetsGLFintype (r m).p n (r m).j (r m).hj
  rw [paths]
  simp only [Finset.mem_filter,Finset.mem_biUnion,Finset.mem_image,Finset.mem_univ,true_and]

omit [NeZero n] in
theorem normal (m : ℕ) (l : Level r m) : Normal S (endAtPath l.val) := by
  cases m with
  | zero =>
    have e : l.val = [] := Finset.mem_singleton.mp l.property
    rw [e]
    exact initial
  | succ m => exact ((path_step r m _).mp l.property).2

def drop (m : ℕ) (l : Level r (m+1)) : Level r m := by
  refine ⟨l.val.tail,?_⟩
  obtain ⟨a,ha,s,eq⟩ := ((path_step r m _).mp l.property).1
  rw [← eq,List.tail_cons]
  exact ha

theorem drop_onto (m : ℕ) : Function.Surjective (drop r m) := by
  intro a
  obtain ⟨s,h⟩ := extend (normal r m a) (r m)
  exact ⟨⟨(⟨r m,s⟩ : Addr)::a.val,
    (path_step r m _).mpr ⟨⟨a.val,a.property,s,rfl⟩,h⟩⟩,rfl⟩

abbrev History := Thread (L := Level r) (drop r)

theorem survival :
    CompleteSurvival.{0,0} (L := Level r) (drop r) ∧ Nonempty (History r) ∧
      ∀ k, ∀ a : Level r k, ∃ b : History r, b.val k = a := by
  have cs := (complete_survival.{0,0} (L := Level r) (drop r)).1
  have live (m : ℕ) : Nonempty (Level r m) := by
    induction m with
    | zero => exact ⟨⟨[],Finset.mem_singleton_self _⟩⟩
    | succ m ih =>
      obtain ⟨a⟩ := ih
      obtain ⟨d,_⟩ := drop_onto r m a
      exact ⟨d⟩
  refine ⟨cs,cs.existence.mpr live,?_⟩
  intro k a
  apply (cs.extension k a).mpr
  intro j
  induction j with
  | zero =>
    refine ⟨a,?_⟩
    unfold project
    open CategoryTheory in
      rw [show (homOfLE (Nat.le_add_right k 0)).op = 𝟙 (Opposite.op k) from
        Subsingleton.elim _ _,(diagram (drop r)).map_id (Opposite.op k)]
    rfl
  | succ j ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨d,hd⟩ := drop_onto r (k+j) b
    refine ⟨d,?_⟩
    rw [project_comp (drop r) (Nat.le_add_right k j) (Nat.le_succ _),project_next,hd,hb]

omit [NeZero n] in
theorem recorded (b : History r) (m : ℕ) :
    ∃ s : (r m).Sheet, (b.val (m+1)).val = (⟨r m,s⟩ : Addr)::(b.val m).val := by
  obtain ⟨a,_,s,eq⟩ := ((path_step r m _).mp (b.val (m+1)).property).1
  have old : (b.val (m+1)).val.tail = (b.val m).val :=
    congrArg Subtype.val (b.property m)
  rw [← eq,List.tail_cons] at old
  exact ⟨s,eq.symm.trans (congrArg ((⟨r m,s⟩ : Addr) :: ·) old)⟩

end Schedule

section Boundary
variable (r : ℕ) [NeZero r]

def atSheet (i : Fin r) : Rigidity.totals r →ₗ[ℂ] ℂ :=
  (LinearMap.proj i).domRestrict (Rigidity.totals r)

/-- An anchored class removes a further dimension from the signed modes
unless there was only one class to begin with. -/
theorem boundary_dimension (i : Fin r) :
    Module.finrank ℂ (LinearMap.ker (atSheet r i)) = r - 2 := by
  have dim := Rigidity.dimensions r
  have rk := LinearMap.finrank_range_add_finrank_ker (atSheet r i)
  rcases lt_or_eq_of_le (show 1 ≤ r from NeZero.pos r) with lt|eq
  · obtain ⟨j,ne⟩ : ∃ j : Fin r, j ≠ i := by
      have big : 1 < Fintype.card (Fin r) := (Fintype.card_fin _).symm ▸ lt
      let _ := Fintype.one_lt_card_iff_nontrivial.mp big
      exact exists_ne i
    have onto : Function.Surjective (atSheet r i) := by
      intro a
      let v : Fin r → ℂ := Pi.single i a - Pi.single j a
      have mem : v ∈ Rigidity.totals r := by
        rw [Rigidity.totals_eq,LinearMap.mem_ker]
        funext k
        rw [Rigidity.transfer_at]
        simp only [v,Pi.sub_apply,Finset.sum_sub_distrib,Pi.single_apply,Finset.sum_ite_eq',
          Finset.mem_univ,if_true,sub_self,Pi.zero_apply]
      refine ⟨⟨v,mem⟩,?_⟩
      change v i = a
      unfold v
      rw [Pi.sub_apply,Pi.single_eq_same,
        Pi.single_eq_of_ne (Ne.symm ne),sub_zero]
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_self,add_comm] at rk
    rw [← rk,add_assoc] at dim
    exact (Nat.add_sub_cancel _ 2).symm.trans (congrArg (· - 2) dim)
  have small : Module.finrank ℂ (Rigidity.totals r) = 0 :=
    Nat.add_right_cancel (dim.trans eq.symm)
  have ker : Module.finrank ℂ (LinearMap.ker (atSheet r i)) ≤ 0 :=
    (Submodule.finrank_le _).trans small.le
  exact (Nat.eq_zero_of_le_zero ker).trans (by rw [← eq])

end Boundary

/-- A single normalized history supplies the marked output for every
word and for every prefix of any infinite schedule of Hecke insertions. -/
theorem anchored_history (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (e : ℕ → Sites n),
      JointRows w ∅ α e S ∧ (∀ m, (stage w (e m)).val 1 = 1) ∧
      ∀ ρ : Reader, let f := ρ.field fun m => stage w (e m)
        f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ g, f (ratAdele n γ * g) = f g) ∧
        (∀ p ∉ S, IsUnramified p f) ∧
        (∀ g, Continuous (fun k : FiniteGL n => f (atFinite g k))) ∧
        (∀ q : Rows, ∀ x, Reached w ∅ S x ∨ q.j = n → CyclicCut.equation f α q x) ∧
        (∀ x : G, Reached w ∅ S x → ∀ u : List Rows, rawWord u f x = profile α u * f x) ∧
        (∀ seq : ℕ → Rows,
          CompleteSurvival.{0,0} (L := Level seq) (drop seq) ∧ Nonempty (History seq) ∧
          ∀ m, ∀ l : Level seq m, ∃ b : History seq, b.val m = l ∧
            ∀ k, (∃ s : (seq k).Sheet,
                (b.val (k+1)).val = (⟨seq k,s⟩ : Addr)::(b.val k).val) ∧
              (∀ q : Rows, CyclicCut.equation f α q (endAtPath (b.val k).val)) ∧
              ∀ v : List Rows, rawWord v f (endAtPath (b.val k).val) =
                profile α v * f (endAtPath (b.val k).val)) ∧
        ∀ u : List Rows, ∃ a : Route u,
          let r := width w ∅ u
          let i := Occupation.Census.phase w ∅ u a
          Module.finrank ℂ (LinearMap.ker (atSheet r i)) = r - 2 ∧
          (∀ d : Route u, Occupation.Census.phase w ∅ u d = i →
            ∀ q : Rows, CyclicCut.equation f α q (walk u d)) ∧
          ∀ q : Rows,
            let A := Indexed.coordinates w ∅ u [] f 1
            let B := Indexed.coordinates w ∅ u [q] f 1
            ∃ h : B - q.expected α • A ∈ Rigidity.totals r,
              (⟨B - q.expected α • A,h⟩ : Rigidity.totals r) ∈ LinearMap.ker (atSheet r i) ∧
              ∀ (x : Set.Ico (0:ℝ) 1) (m : ℕ) (label : Fin r),
                let p := Column.lies r x m
                ColumnMode.observed r p B (i,label) =
                  q.expected α * ColumnMode.observed r p A (i,label) := by
  obtain ⟨α,e,h,norm,run⟩ := normalized_history w ∅ hw hn
  refine ⟨α,e,h,norm,?_⟩
  intro ρ f
  obtain ⟨one,cusp,left,ur,ct,words,eq⟩ := run ρ
  refine ⟨one,cusp,left,ur,ct,eq,words,?_,?_⟩
  · intro seq
    obtain ⟨cs,live,go⟩ := survival seq
    refine ⟨cs,live,?_⟩
    intro m l
    obtain ⟨b,hit⟩ := go m l
    refine ⟨b,hit,?_⟩
    intro k
    have ok := normal_reached w (normal seq k (b.val k))
    exact ⟨recorded seq b k,fun q => eq q _ (Or.inl ok),words _ ok⟩
  intro u
  obtain ⟨a,ha⟩ := anchor w u
  refine ⟨a,?_⟩
  intro r i
  have pass (d : Route u) (hd : Occupation.Census.phase w ∅ u d = i) :
      ∀ q : Rows, CyclicCut.equation f α q (walk u d) :=
    fun q => eq q _ (Or.inl (.link ha ((phase_eq w ∅ u _ _).mp hd.symm)))
  refine ⟨boundary_dimension r i,pass,?_⟩
  intro q A B
  have root : Reached w ∅ S (1:G) :=
    .target (.path [] ⟨List.nodup_nil,fun _ h => False.elim (List.not_mem_nil h)⟩)
  have total : ∑ j, B j = q.expected α * ∑ j, A j := by
    unfold A B
    rw [Indexed.total_at,Indexed.total_at,words _ root,words _ root,List.append_nil,
      profile,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
      profile,mul_comm _ (q.expected α),mul_assoc]
  have mem : B - q.expected α • A ∈ Rigidity.totals r := by
    rw [Rigidity.totals_eq,LinearMap.mem_ker]
    funext b
    rw [Rigidity.transfer_at]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,
      ← Finset.mul_sum,Pi.zero_apply]
    exact sub_eq_zero.mpr total
  have hit : B i - q.expected α * A i = 0 := by
    have hv := congrFun (Indexed.raw_discrepancy w ∅ u α e hw h ρ q) i
    have paid := (at_reader w hw α e q _ ρ).mp
      (pass (Occupation.Census.rep w ∅ u i) (phase_rep w ∅ u _) q)
    refine hv.trans ?_
    rw [load,map_smul]
    exact (congrArg (_ • ·) paid).trans (smul_zero _)
  refine ⟨mem,hit,?_⟩
  intro y m label p
  exact ColumnMode.at_source r p A B (q.expected α) i label hit


/-- If a word has only two classes the anchor and a single exact fill
settle every sheet, regardless of depth or prime repetition. -/
theorem fill_pair (u : List Rows) (narrow : width w ∅ u ≤ 2) (d : Route u) :
    Reached w ∅ S (walk u d) := by
  obtain ⟨a,ha⟩ := anchor w u
  let lab := Occupation.Census.phase w ∅ u
  by_cases same : lab a = lab d
  · exact .link ha ((phase_eq w ∅ u _ _).mp same)
  have full : (Finset.univ : Finset (Fin (width w ∅ u))) = {lab a,lab d} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_pair same,Finset.card_univ,Fintype.card_fin]
    exact narrow
  have root : Target w ∅ S (1 : G) :=
    .path [] ⟨List.nodup_nil,fun _ h => False.elim (List.not_mem_nil h)⟩
  rw [← one_mul (walk u d)]
  apply Reached.fill 1 u d (.target root)
  intro b outside
  rw [one_mul,one_mul] at outside
  rw [one_mul]
  have here : lab b ∈ ({lab a,lab d} : Finset _) := by rw [← full]; exact Finset.mem_univ _
  rcases Finset.mem_insert.mp here with eq | eq
  · exact .link ha ((phase_eq w ∅ u _ _).mp eq.symm)
  exact (outside ((phase_eq w ∅ u _ _).mp (Finset.mem_singleton.mp eq))).elim

/-- Positions normalized by the diagonal algorithm or by exhaustion of
the two columns, along with the already admitted positions. -/
def SitesWon (w : LocalHecke.Prime) (n : ℕ) (S : Finset P) :=
  {x : GL (Fin n) 𝔸[ℚ] // Normal S x ∨ Reached w ∅ S x ∨
    ∃ (u : List (HeckeConstraint n S)) (d : Route u), width w ∅ u ≤ 2 ∧ x = walk u d}

theorem settled (x : SitesWon w n S) : Reached w ∅ S x.val := by
  rcases x.property with norm | h | ⟨u,d,small,eq⟩
  · exact normal_reached w norm
  · exact h
  rw [eq]
  exact fill_pair w u small d

theorem winning_history (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (e : ℕ → Sites n),
      JointRows w ∅ α e S ∧ (∀ m, (stage w (e m)).val 1 = 1) ∧
      (∀ seq : ℕ → Rows, Nonempty (History seq) ∧
        ∀ b : History seq, ∀ k, Normal S (endAtPath (b.val k).val)) ∧
      (∀ ρ : Reader, let f := ρ.field fun m => stage w (e m)
        f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ x, f (ratAdele n γ * x) = f x) ∧
        (∀ p ∉ S, IsUnramified p f) ∧
        (∀ x, Continuous (fun t : FiniteGL n => f (atFinite x t))) ∧
        (∀ x : SitesWon w n S, ∀ q : Rows, CyclicCut.equation f α q x.val) ∧
        ∀ u : List Rows, ∃ a : Route u,
          let r := width w ∅ u
          let i := Occupation.Census.phase w ∅ u a
          Module.finrank ℂ (LinearMap.ker (atSheet r i)) = r - 2 ∧
          ∀ q : Rows, ∀ (x : Set.Ico (0:ℝ) 1) (m : ℕ) (label : Fin r),
            let p := Column.lies r x m
            ColumnMode.observed r p (Indexed.coordinates w ∅ u [q] f 1) (i,label) =
              q.expected α * ColumnMode.observed r p (Indexed.coordinates w ∅ u [] f 1) (i,label)) ∧
      ∀ (q : ℕ → Rows) (y : ℕ → SitesWon w n S),
        let z := fun i => (y i).val
        let D := checks w α e q z
        let X := samples w e z
        (∃ t : Run D X, ∃ ρ : Reader, (∀ i, ρ.L (D i) = 0) ∧
          ∀ k (i : Fin k), (t.val k).val i = true ↔ ρ.L (X i) = 0) ∧
        (∀ k, ∃ l, ∀ m ≥ l, ∀ a : Fin k → ℂ, ∑ i, a i * D i m = 0) ∧
        (∀ k b, ¬ Reverse.Relation D k b) := by
  obtain ⟨α,e,joint,norm,laws⟩ := anchored_history w hw hn
  refine ⟨α,e,joint,norm,fun seq => ⟨(survival seq).2.1,fun b k => normal seq k (b.val k)⟩,?_,?_⟩
  · intro ρ f
    obtain ⟨one,cusp,left,ur,ct,pass,_,_,across⟩ := laws ρ
    refine ⟨one,cusp,left,ur,ct,fun x q => pass q _ (Or.inl (settled w x)),?_⟩
    intro u
    obtain ⟨a,dim,_,read⟩ := across u
    exact ⟨a,dim,fun q => (read q).choose_spec.2⟩
  intro q y z D X
  have every (i : ℕ) : D i ∈ transient := by
    apply (reader_separation _).mp
    intro ρ
    obtain ⟨_,_,_,_,_,pass,_⟩ := laws ρ
    exact (at_reader w hw α e (q i) (z i) ρ).mp (pass _ _ (Or.inl (settled w (y i))))
  have common (k : ℕ) : ∃ l, ∀ m ≥ l, ∀ a : Fin k → ℂ, ∑ i, a i * D i m = 0 := by
    obtain ⟨l,ok⟩ := InvariantMove.available (InvariantMove.prefixRows D k)
    refine ⟨l,?_⟩
    intro m hm a
    apply Finset.sum_eq_zero
    intro i _
    exact mul_eq_zero_of_right _ (ok m hm _ (InvariantMove.coordinate _ i) (every i))
  have no (k : ℕ) (b : Fin (k+1) → ℂ) : ¬ Reverse.Relation D k b := by
    rintro ⟨l,rel⟩
    obtain ⟨h,zeroAt⟩ := common (k+1)
    exact one_ne_zero ((rel _ (le_max_left l h)).symm.trans
      (zeroAt _ (le_max_right l h) b))
  have live : Nonempty (Run D X) := by
    apply (complete_survival.{0,0} (L := HeckeGame.Level D X) (forget D X)).1.existence.mpr
    intro k
    obtain ⟨ρ⟩ := reader_exists
    exact (playable D X k).mpr ⟨ρ,fun i => ρ.erase _ (every i)⟩
  obtain ⟨t⟩ := live
  exact ⟨⟨t,realize D X t⟩,common,no⟩

#print axioms fill_pair
#print axioms winning_history

#print axioms anchor
#print axioms survival
#print axioms anchored_history
end Balanced
end Singular
end Reverse
end HeckeGame
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace BalancedAudit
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
  let root := ``FullHistory.HeckeGame.Reverse.Singular.Balanced.winning_history
  let names := ((visit env root).run {}).2.toList
  for target in [``FullHistory.HeckeGame.Reverse.Singular.Balanced.anchored_history,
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
end BalancedAudit
