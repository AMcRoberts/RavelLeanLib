import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicHeckeCovariance
import Foundations.Substitutions.Dynamics.ATGCriticalCarrier
import Foundations.Substitutions.Dynamics.ExchangeReemission
import Foundations.Substitutions.Dynamics.LevelCarrier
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

namespace Column
open PisotSpec.ResetBranching PisotSpec.CriticalCarrier PisotSpec.OrderedResidueSupport
open PisotSpec.NonunitReturnSeparation
variable (r : ℕ) [NeZero r]

def origins : Finset (Tile r) :=
  Finset.univ.image fun a : Fin r => (a,(0 : Fin r → ℤ))

theorem lengths : (thue r).LengthVec (r : ℝ) (fun _ => 1) := by
  refine ⟨fun _ => one_pos,?_⟩
  intro b
  simp only [PisotSpec.Subst.mat,Rigidity.multiplicity,Nat.cast_one,Int.cast_one,one_mul,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem family : Family (thue r) (r : ℝ) (fun _ => 1) (fun a b => a = b) 0 1
    (origins r) := by
  refine ⟨zero_lt_one,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    simp only [lft,rgt,observedLength,Pi.zero_apply,Int.cast_zero,mul_zero,Finset.sum_const_zero,
      zero_add,le_refl,and_self]
  intro p hp q hq ne m a b ha hb _ _ pos same
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨s,hs,rfl⟩ := ha
  obtain ⟨t,ht,rfl⟩ := hb
  simp only [Matrix.mulVec_zero,zero_add] at pos
  have idx : (s : ℤ) = t := (PisotSpec.SingularTiling.sum_cut _ hs.le).symm.trans
    ((congrArg (fun v : Fin r → ℤ => ∑ k, v k) pos).trans
      (PisotSpec.SingularTiling.sum_cut _ ht.le))
  have st : s = t := Int.ofNat_inj.mp idx
  subst t
  have lab : PointCounts.SingularIndex.read i m s = PointCounts.SingularIndex.read j m s :=
    ((literal m i).2 ⟨s,hs⟩).symm.trans (same.trans ((literal m j).2 ⟨s,ht⟩))
  exact ne (Prod.ext (add_right_cancel lab) rfl)

def start : Fin r ≃ ↥(origins r) where
  toFun i := ⟨(i,0),Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  invFun a := a.val.1
  left_inv _ := rfl
  right_inv a := by
    apply Subtype.ext
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp a.property
    change (a.val.1,(0 : Fin r → ℤ)) = a.val
    rw [← h]

abbrev At (m : ℕ) (x : ℝ) := ↥(cfg (thue r) (fun _ => 1) (origins r) m x)
def step (m : ℕ) (x : ℝ) (a : ↥(origins r)) : At r m x :=
  ⟨tileAt (thue r) (fun _ => 1) m x a.val,Finset.mem_image_of_mem _ a.property⟩

def proper (m : ℕ) (x : ℝ) := (r : ℝ)^m * 0 ≤ x ∧ x < (r : ℝ)^m * 1

theorem onto (m : ℕ) (x : ℝ) : Function.Surjective (step r m x) := by
  intro y
  obtain ⟨z,hz,e⟩ := Finset.mem_image.mp y.property
  exact ⟨⟨z,hz⟩,Subtype.ext e⟩

theorem bijective {m : ℕ} {x : ℝ} (p : proper r m x) :
    Function.Bijective (step r m x) := by
  refine ⟨?_,onto r m x⟩
  rcases lt_or_eq_of_le (show 1 ≤ r from NeZero.pos r) with h|h
  · have ex : 1 < (r : ℝ) := by exact_mod_cast h
    have eq := cfg_card (lengths r) ex (fun _ => rfl) (family r) p.1 p.2
    have inj := Finset.card_image_iff.mp eq
    exact fun a b ab => Subtype.ext (inj a.property b.property (congrArg Subtype.val ab))
  have one : Fintype.card ↥(origins r) = 1 :=
    (Fintype.card_congr (start r)).symm.trans ((Fintype.card_fin _).trans h.symm)
  obtain ⟨a,ha⟩ := Fintype.card_eq_one_iff.mp one
  exact fun b c _ => (ha b).trans (ha c).symm

def place {m : ℕ} {x : ℝ} (p : proper r m x) : Fin r ≃ At r m x :=
  (start r).trans (Equiv.ofBijective _ (bijective r p))

theorem rank {m : ℕ} {x : ℝ} (p : proper r m x) :
    ((columnMatrix (thue r) (fun _ => 1) (origins r) m x).map
      (Int.castRingHom ℚ)).rank = r := by
  have card : (origins r).card = r := by
    rw [← Fintype.card_coe,Fintype.card_congr (start r).symm,Fintype.card_fin]
  rcases lt_or_eq_of_le (show 1 ≤ r from NeZero.pos r) with h|_
  · have ex : 1 < (r : ℝ) := by exact_mod_cast h
    exact (column_rank (lengths r) ex (family r) p.1 p.2 (d := 0) (by simp)
      _ (fun _ _ => by rw [sub_self])).trans card
  refine Eq.trans ?_ ((Fintype.card_coe _).trans card)
  apply Foundations.Substitutions.Evolution.FiniteSurvivalSlots.rank_of_pivots _ (step r m x)
  ext a b
  have idx : tileAt (thue r) (fun _ => 1) m x a.val = (step r m x b).val ↔ a = b :=
    ⟨fun eq => (bijective r p).1 (Subtype.ext eq),fun eq => by rw [eq]; rfl⟩
  simp only [Matrix.submatrix_apply,columnMatrix,id_eq,idx,Matrix.one_apply]

/-- Apply the original integral column matrix, with the source index
kept separate from the label at the receiving position. -/
def push {m : ℕ} {x : ℝ} (v : Fin r → ℂ) (y : At r m x) : ℂ :=
  ∑ i : Fin r, v i * (columnMatrix (thue r) (fun _ => 1) (origins r) m x (start r i) y : ℂ)

theorem recover {m : ℕ} {x : ℝ} (p : proper r m x) (v : Fin r → ℂ) (i : Fin r) :
    push r v (place r p i) = v i := by
  have entry (j : Fin r) :
      columnMatrix (thue r) (fun _ => 1) (origins r) m x (start r j) (place r p i) =
        if j = i then 1 else 0 := by
    have h : tileAt (thue r) (fun _ => 1) m x (start r j).val = (place r p i).val ↔ j = i :=
      ⟨fun eq => (place r p).injective (Subtype.ext eq),fun e => by subst j; rfl⟩
    simp only [columnMatrix,h]
  simp only [push,entry,apply_ite Int.cast,Int.cast_one,Int.cast_zero,mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem physical_comp {m : ℕ} {x : ℝ} (p : proper r m x) (i : Fin r) (k : ℕ) :
    tileAt (thue r) (fun _ => 1) k ((r:ℝ)^k*x) (place r p i).val =
      tileAt (thue r) (fun _ => 1) (m+k) ((r:ℝ)^k*x) (start r i).val := by
  rcases lt_or_eq_of_le (show 1 ≤ r from NeZero.pos r) with h|_
  · have ex : 1 < (r : ℝ) := by exact_mod_cast h
    exact column_comp (lengths r) ex (family r) p.1 p.2 _ (start r i).property k
  have hb : 0 < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  obtain ⟨base,left,right⟩ := tileAt_spec (lengths r) hb (family r) p.1 p.2 (start r i).property
  obtain ⟨t,child,a,b⟩ := below_exists (m := k) (lengths r)
    (mul_le_mul_of_nonneg_left left (pow_pos hb k).le)
    (mul_lt_mul_of_pos_left right (pow_pos hb k))
  exact (PisotSpec.UnmatchedDecay.tileAt_eq (lengths r) child a b).trans
    (PisotSpec.UnmatchedDecay.tileAt_eq (lengths r) (below_trans base child) a b).symm

variable (x : Set.Ico (0:ℝ) 1)

abbrev Along (m : ℕ) := At r m ((r:ℝ)^m * x.val)

theorem lies (m : ℕ) : proper r m ((r:ℝ)^m * x.val) := by
  have h := pow_pos (show 0 < (r:ℝ) from Nat.cast_pos.mpr (NeZero.pos r)) m
  exact ⟨mul_le_mul_of_nonneg_left x.property.1 h.le,mul_lt_mul_of_pos_left x.property.2 h⟩

def down (m : ℕ) (y : Along r x (m+1)) : Along r x m :=
  place r (lies r x m) ((place r (lies r x (m+1))).symm y)

abbrev History := Thread (L := Along r x) (down r x)

def follow (i : Fin r) : History r x :=
  ⟨fun m => place r (lies r x m) i,fun m => by
    simp only [down,Equiv.symm_apply_apply]⟩

theorem ancestry (i : Fin r) (m k : ℕ) :
    tileAt (thue r) (fun _ => 1) k ((r:ℝ)^(m+k)*x.val) ((follow r x i).val m).val =
      ((follow r x i).val (m+k)).val := by
  have eq := physical_comp r (lies r x m) i k
  rw [← mul_assoc,← pow_add,add_comm k m] at eq
  exact eq

theorem histories :
    CompleteSurvival.{0,0} (L := Along r x) (down r x) ∧
    ∀ m (y : Along r x m), ∃! b : History r x, b.val m = y := by
  have cs := (complete_survival.{0,0} (L := Along r x) (down r x)).1
  refine ⟨cs,?_⟩
  intro m y
  let i := (place r (lies r x m)).symm y
  have hit : (follow r x i).val m = y := (place r _).apply_symm_apply y
  refine ⟨follow r x i,hit,?_⟩
  intro b hb
  have agree : b.val m = (follow r x i).val m := hb.trans hit.symm
  apply Subtype.ext
  funext k
  rcases le_total k m with le|le
  · exact agree_below agree k le
  induction k, le using Nat.le_induction with
  | base => exact agree
  | succ k le ih =>
    have h : down r x k (b.val (k+1)) = down r x k ((follow r x i).val (k+1)) :=
      (b.property k).trans (ih.trans ((follow r x i).property k).symm)
    exact (place r (lies r x (k+1))).symm.injective ((place r (lies r x k)).injective h)

/-- The descendant at an original occurrence, retaining both its label
and its integer prefix position. -/
def child (z : Tile r) (k : ℕ) (j : Fin ((thue r).iter k z.1).length) : Tile r :=
  (((thue r).iter k z.1).get j, ((thue r).mat^k) *ᵥ z.2 + cut ((thue r).iter k z.1) j)

theorem under (z : Tile r) (k : ℕ) (j : Fin ((thue r).iter k z.1).length) :
    Below (thue r) k z (child r z k j) := ⟨j.val,j.isLt,rfl⟩

theorem parent {m : ℕ} {t : ℝ} (p : proper r m t) (i : Fin r) :
    Below (thue r) m (start r i).val (place r p i).val :=
  (tileAt_spec (lengths r) (Nat.cast_pos.mpr (NeZero.pos r)) (family r)
    p.1 p.2 (start r i).property).1

theorem locate {m : ℕ} {t : ℝ} (p : proper r m t) (i : Fin r) (k : ℕ)
    (j : Fin ((thue r).iter k (place r p i).val.1).length) :
    let z := child r (place r p i).val k j
    let s := lft (fun _ => 1) z
    ∃ h : proper r (m+k) s, (place r h i).val = z := by
  intro z s
  have below : Below (thue r) (m+k) (start r i).val z :=
    below_trans (parent r p i) (under r _ k j)
  obtain ⟨lo,hi⟩ := below_inside (lengths r) below
  have a : lft (fun _ => 1) (start r i).val = 0 := by
    change (∑ j : Fin r, (1:ℝ) * ((0 : Fin r → ℤ) j : ℝ)) = 0
    simp only [Pi.zero_apply,Int.cast_zero,mul_zero,Finset.sum_const_zero]
  have b : rgt (fun _ => 1) (start r i).val = 1 := by
    change lft (fun _ => 1) (start r i).val + 1 = 1
    rw [a,zero_add]
  rw [a] at lo
  rw [b] at hi
  have pos : s < rgt (fun _ => 1) z := lt_add_of_pos_right _ one_pos
  have hp : proper r (m+k) s :=
    ⟨lo,pos.trans_le hi⟩
  exact ⟨hp,PisotSpec.UnmatchedDecay.tileAt_eq (lengths r) below le_rfl pos⟩

def next {m : ℕ} {t : ℝ} (p : proper r m t) (i : Fin r) (k : ℕ)
    (j : Fin ((thue r).iter k (place r p i).val.1).length) :
    At r (m+k) (lft (fun _ => 1) (child r (place r p i).val k j)) :=
  ⟨child r (place r p i).val k j,by
    have eq := (locate r p i k j).choose_spec
    have mem := (place r (locate r p i k j).choose i).property
    rw [eq] at mem
    exact mem⟩

theorem next_value {m : ℕ} {t : ℝ} (p : proper r m t) (v : Fin r → ℂ) (i : Fin r) (k : ℕ)
    (j : Fin ((thue r).iter k (place r p i).val.1).length) :
    push r v (next r p i k j) = v i := by
  have eq : next r p i k j = place r (locate r p i k j).choose i :=
    Subtype.ext (locate r p i k j).choose_spec.symm
  rw [eq,recover]

theorem covariance {m : ℕ} {t : ℝ} (p : proper r m t) (v : Fin r → ℂ) (i : Fin r) (k : ℕ) :
    (∑ j, push r v (next r p i k j)) = (r : ℂ)^k * push r v (place r p i) := by
  simp only [next_value,recover,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    (literal k (place r p i).val.1).1,nsmul_eq_mul,Nat.cast_pow]

end Column
namespace Fibres
variable (F : Finset LocalHecke.Prime) (u : List (HeckeConstraint n S))

local notation "W" => width w F u
local notation "I" => Fin W
variable (x : Set.Ico (0:ℝ) 1)

abbrev Places (m : ℕ) := Column.Along W x m

def cells (m : ℕ) := Column.place W (Column.lies W x m)

abbrev RoutesAt (m : ℕ) :=
  Σ y : Places w F u x m, Lifts w F u ((cells w F u x m).symm y)

def decode (m : ℕ) : RoutesAt w F u x m ≃ Route u :=
  (Equiv.sigmaCongrLeft (β := Lifts w F u) (cells w F u x m).symm).trans
    (Equiv.sigmaFiberEquiv (Occupation.Census.phase w F u))

/-- The route, not merely its endpoint or class, is the source index. -/
def liftReading (m : ℕ) (v : List Rows) (f : G → ℂ) (z : G) (y : RoutesAt w F u x m) :=
  traceAt f v (z * walk u (decode w F u x m y))

omit [NeZero n] in
theorem sheet_sum (m : ℕ) (v : List Rows) (f : G → ℂ) (z : G) (y : Places w F u x m) :
    (∑ a : Lifts w F u ((cells w F u x m).symm y), liftReading w F u x m v f z ⟨y,a⟩) =
      Column.push W (Indexed.coordinates w F u v f z) y := by
  change Indexed.coordinates w F u v f z ((cells w F u x m).symm y) = _
  have eq := Column.recover W (Column.lies W x m) (Indexed.coordinates w F u v f z)
    ((cells w F u x m).symm y)
  change Column.push W _ (cells w F u x m ((cells w F u x m).symm y)) = _ at eq
  rw [Equiv.apply_symm_apply] at eq
  exact eq.symm

omit [NeZero n] in
theorem total (m : ℕ) (v : List Rows) (f : G → ℂ) (z : G) :
    ∑ y, liftReading w F u x m v f z y = rawWord (u ++ v) f z := by
  rw [Fintype.sum_sigma]
  simp_rw [sheet_sum]
  rw [← (cells w F u x m).sum_comp]
  unfold cells
  simp_rw [Column.recover]
  exact Indexed.total_at w F u v f z

omit [NeZero n] in
theorem transported (m : ℕ) (v : List Rows) (f : G → ℂ) (z : G) (a : Route u) :
    liftReading w F u x m v f z ((decode w F u x m).symm a) =
      rawWord v f (z * walk u a) := by
  rw [liftReading,Equiv.apply_symm_apply,traceAt,exact_filter]

end Fibres

/-- Exact signed transport on the normalized game. The source readings
are evaluated at actual indexed sheets before the sum in each column. -/
theorem column_history (F : Finset LocalHecke.Prime) (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (c : ℕ → Sites n),
      JointRows w F α c S ∧ (∀ m, (stage w (c m)).val 1 = 1) ∧
      (∀ (r : ℕ → Rows) (y : ℕ → G), CompleteSurvival.{0,0}
        (L := Arena w α c r y) (restrict w α c r y)) ∧
      ∀ ρ : Reader, let f := ρ.field fun m => stage w (c m)
        f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ g, f (ratAdele n γ * g) = f g) ∧
        (∀ p ∉ S, IsUnramified p f) ∧
        (∀ z, Continuous (fun t : FiniteGL n => f (atFinite z t))) ∧
        ∀ (u : List Rows) (q : Rows) (x : Set.Ico (0:ℝ) 1),
          let r := width w F u
          let A := Indexed.coordinates w F u [] f 1
          let B := Indexed.coordinates w F u [q] f 1
          CompleteSurvival.{0,0} (L := Column.Along r x) (Column.down r x) ∧
          ∀ m : ℕ,
            let p := Column.lies r x m
            ((PisotSpec.CriticalCarrier.columnMatrix (thue r) (fun _ => 1)
              (Column.origins r) m ((r:ℝ)^m * x.val)).map (Int.castRingHom ℚ)).rank = r ∧
            (∀ y : Column.Along r x m, ∃! b : Column.History r x, b.val m = y) ∧
            (∀ a : Route u, ∀ v : List Rows, ∀ z : G,
              Fibres.liftReading w F u x m v f z ((Fibres.decode w F u x m).symm a) =
                rawWord v f (z * walk u a)) ∧
            (∀ z, Reached w F S z →
              (∑ y, Fibres.liftReading w F u x m [q] f z y) =
                q.expected α * ∑ y, Fibres.liftReading w F u x m [] f z y) ∧
            ∀ i : Fin r,
              let parent := (Column.follow r x i).val m
              (∀ k, PisotSpec.ResetBranching.tileAt (thue r) (fun _ => 1)
                k ((r:ℝ)^(m+k) * x.val) parent.val = ((Column.follow r x i).val (m+k)).val) ∧
              (∀ k, (∑ j, Column.push r A (Column.next r p i k j)) =
                    (r:ℂ)^k * Column.push r A parent ∧
                (∑ j, Column.push r B (Column.next r p i k j)) =
                    (r:ℂ)^k * Column.push r B parent) ∧
              Column.push r B parent - q.expected α * Column.push r A parent =
                ρ.L (load w F α c u q i) := by
  obtain ⟨α,c,joint,norm,laws,games,_⟩ := normalized_game w F hw hn
  refine ⟨α,c,joint,norm,fun r y => (games r y).1,?_⟩
  intro ρ f
  obtain ⟨one,cusp,left,ur,ct,_,known⟩ := laws ρ
  refine ⟨one,cusp,left,ur,ct,?_⟩
  intro u q x r A B
  obtain ⟨cs,unique⟩ := Column.histories r x
  refine ⟨cs,?_⟩
  intro m p
  refine ⟨Column.rank r p,unique m,fun a v z => Fibres.transported w F u x m v f z a,?_,?_⟩
  · intro z hz
    rw [Fibres.total,Fibres.total,known z hz,known z hz,List.append_nil,
      profile,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
      profile,mul_comm _ (q.expected α),mul_assoc]
  intro i parent
  refine ⟨Column.ancestry r x i m,fun k => ⟨Column.covariance r p A i k,
    Column.covariance r p B i k⟩,?_⟩
  change Column.push r B (Column.place r p i) -
    q.expected α * Column.push r A (Column.place r p i) = _
  rw [Column.recover,Column.recover]
  exact congrFun (Indexed.raw_discrepancy w F u α c hw joint ρ q) i

#print axioms Column.rank
#print axioms Column.ancestry
#print axioms Column.covariance
#print axioms column_history
end Singular
end Reverse
end HeckeGame
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace ColumnAudit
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
  let root := ``FullHistory.HeckeGame.Reverse.Singular.column_history
  let names := ((visit env root).run {}).2.toList
  for target in [``FullHistory.HeckeGame.normalized_game,
      ``PisotSpec.CriticalCarrier.column_rank, ``PisotSpec.CriticalCarrier.column_comp,
      ``PisotSpec.ExactATG.cut_rank_int,
      ``FullHistory.HeckeGame.Reverse.Singular.Column.histories,
      ``FullHistory.HeckeGame.Reverse.Singular.Column.covariance,
      ``FullHistory.HeckeGame.Reverse.Singular.Column.recover,
      ``FullHistory.HeckeGame.Reverse.Singular.Fibres.sheet_sum,
      ``FullHistory.HeckeGame.Reverse.Singular.Fibres.transported,
      ``FullHistory.HeckeGame.Reverse.Singular.Indexed.raw_discrepancy,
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
end ColumnAudit
