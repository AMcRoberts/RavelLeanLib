import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicRepresentativeReadings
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

local notation "A" => GL (Fin n) ℝ


open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
local notation "P" => LocalHecke.Prime
namespace FullHistory
open Preselect

attribute [local instance] routeFinite
namespace HeckeGame

/-- Composition stays on the same original sequence of stages. -/
def combine (readers : ℕ → Reader) (outer : Reader) : Reader where
  L := {
    toFun := fun x => outer.L (fun k => (readers k).L x)
    map_add' := by
      intro x y
      have h : (fun k => (readers k).L (x+y)) =
          (fun k => (readers k).L x) + (fun k => (readers k).L y) :=
        funext fun k => map_add _ x y
      rw [h,map_add]
    map_smul' := by
      intro a x
      have h : (fun k => (readers k).L (a • x)) = a • (fun k => (readers k).L x) :=
        funext fun k => map_smul _ a x
      rw [h,map_smul]
      rfl }
  norm := (congrArg outer.L (show (fun k => (readers k).L 1) = 1 from
    funext fun k => (readers k).norm)).trans outer.norm
  erase := fun x hx => (congrArg outer.L (show (fun k => (readers k).L x) = 0 from
    funext fun k => (readers k).erase _ hx)).trans (map_zero _)

variable (D X : ℕ → ℕ → ℂ)

/-- The only choices are which marked evaluations vanish. All scheduled
equations must hold simultaneously, including the origin normalization. -/
def Level (k : ℕ) := {s : Fin k → Bool // ∃ ρ : Reader, ρ.L 1 = 1 ∧
  ∀ i : Fin k, ρ.L (D i) = 0 ∧ (s i = true ↔ ρ.L (X i) = 0)}

instance (k : ℕ) : Finite (Level D X k) := by
  unfold Level
  infer_instance

def forget (k : ℕ) (p : Level D X (k+1)) : Level D X k := by
  refine ⟨fun i => p.val i.castSucc,?_⟩
  obtain ⟨ρ,h,valid⟩ := p.property
  exact ⟨ρ,h,fun i => valid i.castSucc⟩

abbrev Run := Thread (L := Level D X) (forget D X)

theorem realize (t : Run D X) :
    ∃ ρ : Reader, (∀ i, ρ.L (D i) = 0) ∧
      ∀ k (i : Fin k), (t.val k).val i = true ↔ ρ.L (X i) = 0 := by
  choose readers _norm legal using fun k => (t.val k).property
  let v (i k : ℕ) := (readers k).L (X i)
  obtain ⟨outer,sep⟩ := PairMove.separate v
  refine ⟨combine readers outer,?_,?_⟩
  · intro i
    apply outer.erase
    exact ⟨i+1,fun k hk => (legal k ⟨i,hk⟩).1⟩
  intro k i
  have fixed (m : ℕ) (le : k ≤ m) :
      (t.val m).val (i.castLE le) = (t.val k).val i := by
    induction m, le using Nat.le_induction with
    | base => rfl
    | succ m le ih =>
      exact (congrFun (congrArg Subtype.val (t.property m)) (i.castLE le)).trans ih
  change _ ↔ outer.L (v i) = 0
  rw [sep]
  constructor
  · intro hit
    exact ⟨k,fun m hm => (legal m (i.castLE hm)).2.mp ((fixed m hm).trans hit)⟩
  · rintro ⟨l,h⟩
    let le := le_max_left k l
    exact (fixed (max k l) le).symm.trans
      ((legal _ (i.castLE le)).2.mpr (h _ (le_max_right k l)))

theorem playable (k : ℕ) :
    Nonempty (Level D X k) ↔ ∃ ρ : Reader, ∀ i : Fin k, ρ.L (D i) = 0 := by
  constructor
  · rintro ⟨s,ρ,_,h⟩
    exact ⟨ρ,fun i => (h i).1⟩
  rintro ⟨ρ,h⟩
  exact ⟨⟨fun i => decide (ρ.L (X i) = 0),ρ,ρ.norm,fun i => ⟨h i,decide_eq_true_iff⟩⟩⟩

/-- A first empty level supplies an exact finite linear relation against
the normalization mark, valid on the actual stages. -/
theorem certificate (k : ℕ) (h : IsEmpty (Level D X k)) :
    ∃ c : Fin k → ℂ, ∃ j, ∀ m ≥ j, ∑ i, c i * D i m = 1 := by
  let v := InvariantMove.prefixRows D k
  let U := transient ⊔ Submodule.span ℂ (Set.range v)
  have hit : (1 : ℕ → ℂ) ∈ U := by
    by_contra outside
    obtain ⟨l,eq,one⟩ := LinearMap.exists_extend_of_notMem
      (0 : Module.Dual ℂ U) outside (1 : ℂ)
    have vanish (x) (hx : x ∈ U) : l x = 0 := LinearMap.congr_fun eq (⟨x,hx⟩ : U)
    let ρ : Reader := ⟨l,one,fun x hx => vanish x (Submodule.mem_sup_left hx)⟩
    apply h.false
    apply Classical.choice
    apply (playable D X k).mpr
    exact ⟨ρ,fun i => vanish _ (Submodule.mem_sup_right
      (Submodule.subset_span (show v i ∈ Set.range v from Set.mem_range_self i)))⟩
  obtain ⟨x,⟨j,hj⟩,y,hy,eq⟩ := Submodule.mem_sup.mp hit
  rw [Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨c,hc⟩ := hy
  refine ⟨c,j,?_⟩
  intro m hm
  have e := congrFun eq m
  rw [Pi.add_apply,hj _ hm,zero_add,← hc,Finset.sum_apply] at e
  exact e

/-- The terminal verdict uses a single reader, even though each test level
can choose a different witness. -/
theorem play :
    CompleteSurvival.{0,0} (L := Level D X) (forget D X) ∧
    ((∃ t : Run D X, ∃ ρ : Reader, (∀ i, ρ.L (D i) = 0) ∧
      ∀ k (i : Fin k), (t.val k).val i = true ↔ ρ.L (X i) = 0) ∨
    (∃ k, FirstEmpty (Level D X) k ∧
      ∃ c : Fin k → ℂ, ∃ j, ∀ m ≥ j, ∑ i, c i * D i m = 1)) := by
  obtain ⟨cs,out⟩ := complete_survival.{0,0} (L := Level D X) (forget D X)
  refine ⟨cs,?_⟩
  rcases out with live | empty
  · obtain ⟨t⟩ := live
    exact Or.inl ⟨t,realize D X t⟩
  obtain ⟨⟨k,first,_⟩,_⟩ := empty
  exact Or.inr ⟨k,first,certificate D X k (first.2 k le_rfl)⟩

variable (α : LocalHecke.Prime → Fin n → ℂ) (c : ℕ → Sites n)
    (r : ℕ → HeckeConstraint n S) (y : ℕ → GL (Fin n) 𝔸[ℚ])

def samples (i m : ℕ) := (stage w (c m)).val (y i)
abbrev Arena := Level (checks w α c r y) (samples w c y)
abbrev restrict := forget (checks w α c r y) (samples w c y)

/-- The equations required by a legal prefix are the actual double-coset
equations on the same field. -/
theorem legal (hw : w ∈ S) (k : ℕ) :
    Nonempty (Arena w α c r y k) ↔
      ∃ ρ : Reader, ∀ i : Fin k, CyclicCut.equation
        (ρ.field fun m => stage w (c m)) α (r i) (y i) := by
  rw [playable]
  apply exists_congr
  intro ρ
  exact forall_congr' fun i => (at_reader w hw α c (r i) (y i) ρ).symm

/-- Every legal prefix has a single finite realization past any requested
cut, with all individual sheet readings preserved. -/
theorem prefix_field (hw : w ∈ S) (norm : ∀ m, (stage w (c m)).val 1 = 1)
    (k : ℕ) (s : Arena w α c r y k) (start : ℕ) :
    ∃ (ρ : Reader) (d : Sites n),
      (∃ a : {m : ℕ // start ≤ m} →₀ ℂ, d = a.sum fun m z => z • c m.val) ∧
      IsCuspForm (stage w d).val ∧ (stage w d).val 1 = 1 ∧
      ∀ i : Fin k, (s.val i = true ↔ (stage w d).val (y i) = 0) ∧
        CyclicCut.equation (stage w d).val α (r i) (y i) ∧
        ∀ b : Route [r i], (stage w d).val (y i * walk [r i] b) =
          ρ.field (fun m => stage w (c m)) (y i * walk [r i] b) := by
  obtain ⟨ρ,_,ok⟩ := s.property
  let f := ρ.field fun m => stage w (c m)
  let U := Finset.univ.image fun i : Fin k => frameIndex (y i)
  let W := Finset.univ.image fun i : Fin k => [r i]
  let Q := Finset.univ.image fun i : Fin k => r i
  obtain ⟨d,coef,one,table⟩ := frame_table w hw c ρ α U W Q start
  have mark : (stage w d).val 1 = 1 :=
    one.trans ((congrArg ρ.L (funext norm)).trans (ρ.constant 1))
  obtain ⟨ct,bd,left,cusp⟩ := (stage w d).property
  refine ⟨ρ,d,coef,⟨fun h => one_ne_zero (mark.symm.trans (congrFun h 1)),ct,bd,left,cusp⟩,
    mark,?_⟩
  intro i
  have hy : y i ∈ frameOrbit U := index_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨base,words,_⟩ := table _ hy
  obtain ⟨sites,wordEq⟩ := words [r i] (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have eq : CyclicCut.equation f α (r i) (y i) :=
    (at_reader w hw α c _ _ ρ).mpr (ok i).1
  have reading := (equation_of_read w hw c ρ (r i) (y i) α).mp eq
  refine ⟨?_,?_,sites⟩
  · rw [base]
    exact (ok i).2
  · have ur : IsUnramified (r i).p (stage w d).val := blend_unramified w hw d _ (r i).hp
    rw [CyclicCut.equation,as_sum _ _ ur,base]
    exact wordEq.trans ((exact_filter _ _ _).trans reading)

open Occupation

/-- Recut at any occupied base, with any prefix and any continuation.
All children outside the selected class must already be settled. -/
inductive Reached (w : LocalHecke.Prime) (F S : Finset LocalHecke.Prime) : G → Prop where
  | target {x} : Target w F S x → Reached w F S x
  | link {x z} : Reached w F S x → Link w F S x z → Reached w F S z
  | fill (x : G) (u : List (HeckeConstraint n S)) (a : Route u) :
      Reached w F S x →
      (∀ b : Route u, ¬ Link w F S (x * walk u b) (x * walk u a) →
         Reached w F S (x * walk u b)) →
      Reached w F S (x * walk u a)

variable (F : Finset LocalHecke.Prime)

theorem reaches_occupied (k : ℕ) (x : G) (hx : x ∈ covered w F S n k) :
    Reached w F S x := by
  induction k generalizing x with
  | zero =>
    obtain ⟨z,hz,l⟩ := hx
    exact .link (.target hz) l.symm
  | succ k ih =>
    rcases hx with old | ⟨u,a,l,full⟩
    · exact ih x old
    let U := {b : Route u | walk u b ∈ covered w F S n k ∨ Link w F S (walk u b) (walk u a)}
    have top : Foundations.Logic.CapacityRank.rank (Set.univ : Set (Route u)) =
        Fintype.card (Route u) := by
      rw [Foundations.Logic.CapacityRank.rank,Foundations.Logic.CapacityRank.projector,
        Matrix.trace_diagonal]
      simp only [Set.mem_univ,if_true,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
    have all := Foundations.Logic.CapacityRank.eq_of_rank (Set.subset_univ U)
      (top.trans full.symm).le
    have root : Target w F S (1 : G) :=
      Target.path [] ⟨List.nodup_nil,fun _ h => False.elim (List.not_mem_nil h)⟩
    refine Reached.link ?_ l.symm
    rw [← one_mul (walk u a)]
    apply Reached.fill _ u a (.target root)
    intro b hb
    rw [one_mul,one_mul] at hb
    rw [one_mul]
    have mem : b ∈ U := all.symm ▸ Set.mem_univ b
    exact ih _ (mem.resolve_right hb)

omit [NeZero n] in
theorem raw_append (u v : List Rows) (f : G → ℂ) (x : G) :
    rawWord (u ++ v) f x = rawWord u (rawWord v f) x := by
  induction u generalizing x with
  | nil => rfl
  | cons q u ih =>
    let _ := localSheetsGLFintype q.p n q.j q.hj
    rw [List.cons_append,rawWord_cons,rawWord_cons q u]
    exact Finset.sum_congr rfl fun a _ => ih _

def errorWord (v : List Rows) (f : G → ℂ) (x : G) :=
  rawWord v f x - profile α v * f x

omit [NeZero n] in
theorem filtered_total (u v : List Rows) (f : G → ℂ) (x : G)
    (known : ∀ t : List Rows, rawWord t f x = profile α t * f x) :
    (∑ a : Route u, ∑ b : Route u with accepted u a b,
      errorWord α v f (x * walk u b)) = 0 := by
  rw [exact_filter,counted]
  simp only [errorWord,Finset.sum_sub_distrib,← Finset.mul_sum,← counted,
    ← raw_append,known,profile,List.map_append,List.prod_append]
  rw [mul_comm _ ((v.map (HeckeConstraint.expected α)).prod),mul_assoc,sub_self]

theorem normalized_history (hw : w ∈ S) (hn : 1 < n) :
    ∃ (β : LocalHecke.Prime → Fin n → ℂ) (e : ℕ → Sites n),
      JointRows w F β e S ∧ (∀ m, (stage w (e m)).val 1 = 1) ∧
      ∀ ρ : Reader, let f := ρ.field fun m => stage w (e m)
        f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ x, f (ratAdele n γ * x) = f x) ∧
        (∀ p ∉ S, IsUnramified p f) ∧
        (∀ x, Continuous (fun t : FiniteGL n => f (atFinite x t))) ∧
        (∀ x, Reached w F S x → ∀ u : List Rows, rawWord u f x = profile β u * f x) ∧
        ∀ (q : Rows) (x : G), Reached w F S x ∨ q.j = n → CyclicCut.equation f β q x := by
  obtain ⟨β,_,e,joint,_,norm,words⟩ := word_history w F hw hn
  refine ⟨β,e,joint,norm,?_⟩
  intro ρ f
  have one : f 1 = 1 := (congrArg ρ.L (funext norm)).trans (ρ.constant _)
  have ur (p) (hp : p ∉ S) (m) : IsUnramified p (stage w (e m)).val :=
    blend_unramified w hw _ _ hp
  have err (v : List Rows) (x : G) : errorWord β v f x =
      ρ.L (fun m => defect w β v x (e m)) := by
    unfold errorWord f
    rw [read_word]
    let a := fun m => (word v (stage w (e m))).val x
    let b := fun m => (stage w (e m)).val x
    change ρ.L a - profile β v * ρ.L b = ρ.L (a - profile β v • b)
    rw [map_sub,map_smul,smul_eq_mul]
  have linked (v : List Rows) {x z : G} (l : Link w F S x z) :
      errorWord β v f x = errorWord β v f z := by
    induction l with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ij => exact ih.trans ij
    | orbit x y h =>
      rw [err,err]
      apply congrArg ρ.L
      funext m
      have old : (stage w (e m)).val y = (stage w (e m)).val x :=
        word_orbit w hw _ [] x y h
      simp only [defect,LinearMap.coe_mk,AddHom.coe_mk,word_orbit w hw _ v x y h,old]
    | turn u g a =>
      obtain ⟨k,hk⟩ := fixed_words w F u hw β e joint v
      rw [err,err]
      exact ρ.agrees k fun m hm => (hk m hm g a).symm
  have paid (x : G) (hx : Reached w F S x) (v : List Rows) :
      rawWord v f x = profile β v * f x := by
    induction hx generalizing v with
    | @target x h =>
      obtain ⟨k,hk⟩ := words x h v
      apply sub_eq_zero.mp
      change errorWord β v f x = 0
      rw [err]
      exact ρ.erase _ ⟨k,fun m hm => sub_eq_zero.mpr (hk m hm)⟩
    | @link x z _ h ih =>
      apply sub_eq_zero.mp
      change errorWord β v f z = 0
      rw [← linked v h]
      exact sub_eq_zero.mpr (ih v)
    | fill y u a _ _ prior rest =>
      apply sub_eq_zero.mp
      by_contra bad
      obtain ⟨b,ne,miss⟩ := distinct_endpoint u y (errorWord β v f)
        (filtered_total β u v f y prior) a bad
      exact miss (sub_eq_zero.mpr (rest b (fun l => ne (linked v l)) v))
  refine ⟨one,cusp w e ρ,ρ.left _,fun p hp => ρ.unramified _ p (ur p hp),
    finite_cont w e ρ,paid,?_⟩
  intro q x valid
  rcases valid with hit | top
  · exact (equation_of_read w hw e ρ q x β).mpr
      ((paid x hit [q]).trans (congrArg (· * f x) (mul_one _)))
  have root : Target w F S (1 : G) :=
    Target.path [] ⟨List.nodup_nil,fun _ h => False.elim (List.not_mem_nil h)⟩
  have action (m : ℕ) (z : G) : (sheets q (stage w (e m))).val z =
      (stage w (e m)).val z :=
    (central_action q top _ (ur _ q.hp m) z).trans (blend_global w _ _ _)
  have unit : q.expected β = 1 := by
    obtain ⟨k,hk⟩ := words _ root [q]
    have eq := hk k le_rfl
    change (sheets q _).val _ = (q.expected β * 1) * _ at eq
    rw [action,norm,mul_one,mul_one] at eq
    exact eq.symm
  refine ρ.apply_equation _ β q x (ur _ q.hp) 0 (fun m _ => ?_)
  rw [CyclicCut.equation,as_sum _ _ (ur _ q.hp m),action,unit,one_mul]

/-- An arbitrary family of equations on one normalized history is tested
by the same finite game. No enumeration of the adelic group is needed. -/
theorem all_indices {I : Type} (v : I → ℕ → ℂ) (marks : I → ℕ → ℂ) :
    (∃ ρ : Reader, ∀ i, ρ.L (v i) = 0) ∨
    (∃ s : ℕ → I, ∃ k, FirstEmpty (Level (v ∘ s) (marks ∘ s)) k ∧
      ∃ a : Fin k → ℂ, ∃ l, ∀ m ≥ l, ∑ i, a i * v (s i) m = 1) := by
  let U := transient ⊔ Submodule.span ℂ (Set.range v)
  by_cases hit : (1 : ℕ → ℂ) ∈ U
  · obtain ⟨x,hx,y,hy,eq⟩ := Submodule.mem_sup.mp hit
    obtain ⟨b,hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
    have obstruction (ρ : Reader) (ok : ∀ i ∈ b.support, ρ.L (v i) = 0) : False := by
      have annihilate : ρ.L y = 0 := by
        rw [← hb,Finsupp.sum,map_sum]
        exact Finset.sum_eq_zero fun i hi => by rw [map_smul,ok i hi,smul_zero]
      have clash := congrArg ρ.L eq
      rw [map_add,ρ.erase x hx,annihilate,zero_add,ρ.norm] at clash
      exact one_ne_zero clash.symm
    have live : Nonempty ↥b.support := by
      by_contra no
      obtain ⟨ρ⟩ := reader_exists
      exact obstruction ρ fun i hi => (no ⟨⟨i,hi⟩⟩).elim
    let _ : Nonempty ↥b.support := live
    let _ : Encodable ↥b.support := Encodable.ofCountable _
    let code := Encodable.encode (α := ↥b.support)
    let s := fun j => (Function.invFun code j).val
    rcases (play (v ∘ s) (marks ∘ s)).2 with win | lost
    · obtain ⟨_,ρ,ok,_⟩ := win
      apply (obstruction ρ ?_).elim
      intro i hi
      have h := ok (code ⟨i,hi⟩)
      dsimp only [Function.comp_apply,s] at h
      rw [Function.leftInverse_invFun (show Function.Injective code from Encodable.encode_injective)] at h
      exact h
    exact Or.inr ⟨s,lost⟩
  obtain ⟨l,eq,one⟩ := LinearMap.exists_extend_of_notMem
    (0 : Module.Dual ℂ U) hit (1 : ℂ)
  have vanish (x) (hx : x ∈ U) : l x = 0 := LinearMap.congr_fun eq (⟨x,hx⟩ : U)
  let ρ : Reader := ⟨l,one,fun x hx => vanish x (Submodule.mem_sup_left hx)⟩
  exact Or.inl ⟨ρ,fun i => vanish _ (Submodule.mem_sup_right
    (Submodule.subset_span (Set.mem_range_self i)))⟩

/-- Every reached equation participates at each level. The remaining
demands range over all good places, degrees, uniformizers and arguments. -/
theorem normalized_game (hw : w ∈ S) (hn : 1 < n) :
    ∃ (β : LocalHecke.Prime → Fin n → ℂ) (e : ℕ → Sites n),
      JointRows w F β e S ∧ (∀ m, (stage w (e m)).val 1 = 1) ∧
      (∀ ρ : Reader, let f := ρ.field fun m => stage w (e m)
        f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ x, f (ratAdele n γ * x) = f x) ∧
        (∀ p ∉ S, IsUnramified p f) ∧
        (∀ x, Continuous (fun t : FiniteGL n => f (atFinite x t))) ∧
        (∀ k, ∀ x ∈ covered w F S n k, ∀ q : Rows, CyclicCut.equation f β q x) ∧
        (∀ x, Reached w F S x → ∀ u : List Rows, rawWord u f x = profile β u * f x)) ∧
      (∀ (q : ℕ → Rows) (z : ℕ → G),
        CompleteSurvival.{0,0} (L := Arena w β e q z) (restrict w β e q z) ∧
        (∀ k, (∀ i : Fin k, Reached w F S (z i) ∨ (q i).j = n) →
          Nonempty (Arena w β e q z k)) ∧
        ∀ k, ∀ s : Arena w β e q z k, ∀ start,
          ∃ d : Sites n, (∃ a : {m : ℕ // start ≤ m} →₀ ℂ,
            d = a.sum fun m t => t • e m.val) ∧
            IsCuspForm (stage w d).val ∧ (stage w d).val 1 = 1 ∧
            ∀ i : Fin k, (s.val i = true ↔ (stage w d).val (z i) = 0) ∧
              CyclicCut.equation (stage w d).val β (q i) (z i)) ∧
      ((∃ ρ : Reader, ∀ q : Rows, ∀ x : G,
          CyclicCut.equation (ρ.field fun m => stage w (e m)) β q x) ∨
       (∃ (q : ℕ → Rows) (z : ℕ → G),
          (∀ i, ¬ Reached w F S (z i) ∧ (q i).j < n) ∧
          ∃ k, FirstEmpty (Arena w β e q z) k ∧
            ∃ a : Fin k → ℂ, ∃ l, ∀ m ≥ l,
              ∑ i, a i * (residual w (q i) ((q i).expected β) (e m)).val (z i) = 1)) := by
  obtain ⟨β,e,joint,norm,laws⟩ := normalized_history w F hw hn
  refine ⟨β,e,joint,norm,?_,?_,?_⟩
  · intro ρ f
    obtain ⟨one,cusp,left,ur,ct,words,ok⟩ := laws ρ
    exact ⟨one,cusp,left,ur,ct,fun k x h q =>
      ok q x (Or.inl (reaches_occupied w F k x h)),words⟩
  · intro q z
    refine ⟨(play (checks w β e q z) (samples w e z)).1,?_,?_⟩
    · intro k h
      obtain ⟨ρ⟩ := reader_exists
      exact (legal w β e q z hw k).mpr ⟨ρ,fun i =>
        (laws ρ).2.2.2.2.2.2 _ _ (h i)⟩
    intro k s start
    obtain ⟨_,d,co,cu,one,hit⟩ := prefix_field w β e q z hw norm k s start
    exact ⟨d,co,cu,one,fun i => ⟨(hit i).1,(hit i).2.1⟩⟩
  let I := {t : Rows × G // ¬ Reached w F S t.2 ∧ t.1.j < n}
  let v := fun (i : I) (m : ℕ) =>
    (residual w i.val.1 (i.val.1.expected β) (e m)).val i.val.2
  let mark := fun (i : I) (m : ℕ) => (stage w (e m)).val i.val.2
  rcases all_indices v mark with win | loss
  · obtain ⟨ρ,h⟩ := win
    refine Or.inl ⟨ρ,?_⟩
    intro q x
    by_cases pass : Reached w F S x ∨ q.j = n
    · exact (laws ρ).2.2.2.2.2.2 q x pass
    have lo : q.j < n := lt_of_le_of_ne q.hj (fun eq => pass (Or.inr eq))
    exact (at_reader w hw β e q x ρ).mpr (h ⟨(q,x),fun hx => pass (Or.inl hx),lo⟩)
  obtain ⟨s,k,hk,a,l,h⟩ := loss
  exact Or.inr ⟨fun i => (s i).val.1,fun i => (s i).val.2,fun i => (s i).property,
    k,hk,a,l,h⟩

#print axioms realize
#print axioms prefix_field
#print axioms normalized_history
#print axioms normalized_game
end HeckeGame
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace HeckeGameAudit
open Lean Foundations.NumberTheory.AbelianSurfaces.CyclicCut.Individual
private partial def visit (env : Environment) (root : Name) : StateM NameSet Unit := do
  if (← get).contains root then return
  modify (·.insert root)
  if let some c := env.find? root then
    for n in c.getUsedConstantsAsSet do
      if n.toString.contains "Foundations." || n.toString.startsWith "PisotSpec." then visit env n


set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  let root := ``FullHistory.HeckeGame.normalized_game
  let names := ((visit env root).run {}).2.toList
  for target in [``Foundations.Logic.Survival.complete_survival,
      ``FullHistory.word_history, ``FullHistory.keeps, ``FullHistory.JointRows,
      ``FullHistory.HeckeGame.realize, ``FullHistory.HeckeGame.prefix_field,
      ``FullHistory.HeckeGame.all_indices, ``FullHistory.HeckeGame.filtered_total,
      ``FullHistory.HeckeGame.reaches_occupied, ``FullHistory.HeckeGame.certificate,
      ``FullHistory.Occupation.fixed_words, ``FullHistory.PairMove.joint_dual,
      ``Foundations.Logic.CapacityRank.eq_of_rank, ``frame_table, ``joint_cut, ``exact_filter,
      ``Preselect.target_words] do
    unless names.contains target do throwError "Missing {target} from {root}"
  let hits := names.filter fun name =>
    ["Galois","Faltings","Asymptotics","cusp_test","sample_params","sample_site",
      "same_unipotent","recurrent_zero","scale_read","constant_shear","close_pairs",
      "endpoint_cover","finite_frames","compactLevel"].any fun key => name.toString.contains key
  unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
  logInfo m!"{root} passed the ATG dependency audit ({names.length} project declarations)."
end HeckeGameAudit
