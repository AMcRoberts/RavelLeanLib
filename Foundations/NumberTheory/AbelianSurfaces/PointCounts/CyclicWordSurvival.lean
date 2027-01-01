import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicInvariantMoves
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicFullSchedule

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
local notation "K" => integralLevelGL n


open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
local notation "P" => LocalHecke.Prime
namespace FullHistory
open Preselect

open InvariantMove (Fixed prefixRows earlier available)

/-- Each finite record is realized by a single actual stage beyond its horizon. -/
def traces (D : ℕ → ℕ → ℂ) (k : ℕ) :=
  {s : Fin k → Bool // ∃ m ≥ k, Fixed (prefixRows D k) m ∧ ∀ i, s i = true ↔ D i m = 0}

instance (D : ℕ → ℕ → ℂ) (k : ℕ) : Finite (traces D k) := by
  unfold traces
  infer_instance

def truncate (D : ℕ → ℕ → ℂ) (k : ℕ) (s : traces D (k+1)) : traces D k := by
  refine ⟨fun i => s.val i.castSucc,?_⟩
  obtain ⟨m,hm,inv,eq⟩ := s.property
  exact ⟨m,(Nat.le_succ k).trans hm,earlier D (Nat.le_succ k) inv,fun i => eq i.castSucc⟩

theorem trace_survival (D : ℕ → ℕ → ℂ) :
    ∃ (t : Thread (L := traces D) (truncate D)) (j : ℕ → ℕ),
      (∀ k, k ≤ j k) ∧ (∀ k, Fixed (prefixRows D k) (j k)) ∧ ∀ i, ∀ k > i,
        ((t.val (i+1)).val (Fin.last i) = true ↔ D i (j k) = 0) := by
  have cs := (complete_survival.{0,0} (L := traces D) (truncate D)).1
  have live (k : ℕ) : Nonempty (traces D k) := by
    obtain ⟨l,h⟩ := available (prefixRows D k)
    let m := max k l
    refine ⟨⟨fun i => decide (D i m = 0),m,le_max_left _ _,h m (le_max_right _ _),fun i => ?_⟩⟩
    exact decide_eq_true_iff
  obtain ⟨t⟩ := cs.existence.mpr live
  choose j hj inv read using fun k => (t.val k).property
  refine ⟨t,j,hj,inv,?_⟩
  intro i k h
  have fixed : (t.val k).val ⟨i,h⟩ = (t.val (i+1)).val (Fin.last i) := by
    induction k, h using Nat.le_induction with
    | base => rfl
    | succ k h ih =>
      exact (congrFun (congrArg Subtype.val (t.property k)) ⟨i,h⟩).trans ih
  rw [← fixed]
  exact read k ⟨i,h⟩

attribute [local instance] routeFinite

omit [NeZero n] in
theorem native_word (ts : List Rows) (φ : space n) (y : G) :
    (word ts φ).val y = rawWord ts φ.val y := by
  induction ts generalizing y with
  | nil => rfl
  | cons r ts ih =>
    let _ := localSheetsGLFintype r.p n r.j r.hj
    rw [word,LinearMap.comp_apply,read_sheets,rawWord_cons]
    exact Finset.sum_congr rfl fun s _ => ih (y * point r s)

theorem propagate (ts : List Rows) (q : Rows) (a : ℂ) (c : Sites n) (y : G) :
    (word ts (residual w q a c)).val y =
      (word (ts ++ [q]) (stage w c)).val y - a * (word ts (stage w c)).val y := by
  have append (u : List Rows) :
      word (u ++ [q]) (stage w c) = word u (sheets q (stage w c)) := by
    induction u with
    | nil => rfl
    | cons r u ih => rw [List.cons_append,word,LinearMap.comp_apply,ih]; rfl
  rw [append,residual,map_sub,map_smul]
  rfl

theorem filtered_sum (ts : List Rows) (q : Rows) (a : ℂ) (c : Sites n) (y : G) :
    (∑ i : Route ts, ∑ j : Route ts with accepted ts i j,
        (residual w q a c).val (y * walk ts j)) =
    (word (ts ++ [q]) (stage w c)).val y - a * (word ts (stage w c)).val y := by
  rw [exact_filter,← native_word,propagate]

def checks (α : LocalHecke.Prime → Fin n → ℂ) (a : ℕ → Sites n)
    (r : ℕ → Rows) (y : ℕ → G) (i m : ℕ) :=
  (residual w (r i) ((r i).expected α) (a m)).val (y i)

theorem universal_read (hw : w ∈ S) (α : LocalHecke.Prime → Fin n → ℂ)
    (c : ℕ → Sites n) (q : Rows) (g : G) :
    (∀ ρ : Reader, CyclicCut.equation (ρ.field fun m => stage w (c m)) α q g) ↔
      (fun m => (residual w q (q.expected α) (c m)).val g) ∈ transient := by
  rw [← reader_separation]
  apply forall_congr'
  intro ρ
  let x := fun m => (word [q] (stage w (c m))).val g
  let z := fun m => (stage w (c m)).val g
  have eq : (fun m => (residual w q (q.expected α) (c m)).val g) =
      x - q.expected α • z := rfl
  have law := equation_of_read w hw c ρ q g α
  dsimp only at law
  rw [eq,map_sub,map_smul,smul_eq_mul,sub_eq_zero,law]
  rw [read_word]
  rfl

/- Multiple copies of one endpoint cannot pay for a surviving failure. -/
omit [NeZero n] in
theorem distinct_endpoint (ts : List Rows) (g : G) (v : G → ℂ)
    (filtered : (∑ a : Route ts, ∑ d : Route ts with accepted ts a d,
      v (g * walk ts d)) = 0) (a : Route ts) (ha : v (g * walk ts a) ≠ 0) :
    ∃ d : Route ts, v (g * walk ts d) ≠ v (g * walk ts a) ∧ v (g * walk ts d) ≠ 0 := by
  rw [exact_filter,counted] at filtered
  by_contra no
  let y := g * walk ts a
  let R := Finset.univ.filter (fun d : Route ts => v (g * walk ts d) = v y)
  have mem : a ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have keep : (∑ d ∈ R, v (g * walk ts d)) = ∑ d : Route ts, v (g * walk ts d) := by
    apply Finset.sum_subset (Finset.subset_univ R)
    intro d hd outside
    by_contra nz
    exact no ⟨d,fun e => outside (Finset.mem_filter.mpr ⟨hd,e⟩),nz⟩
  have eq : (∑ _d ∈ R, v y) = 0 := by
    rw [← filtered,← keep]
    exact Finset.sum_congr rfl fun d hd => (Finset.mem_filter.mp hd).2.symm
  rw [Finset.sum_const,nsmul_eq_mul] at eq
  have nz : (R.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨a,mem⟩).ne'
  exact mul_ne_zero nz ha eq

theorem simultaneous_survival (F : Finset LocalHecke.Prime) (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (b e : ℕ → Sites n),
      JointRows w F α e S ∧
      (∀ m, Protect w S F (b m) (e m) ∧ (stage w (e m)).val 1 = 1) ∧
      ∀ (r : ℕ → Rows) (y : ℕ → G),
      let D := checks w α e r y
      ∃ (t : Thread (L := traces D) (truncate D)) (j : ℕ → ℕ),
        let c := e ∘ j
        (∀ k, k ≤ j k) ∧
        (∀ k, Fixed (prefixRows D k) (j k)) ∧
        (∀ i, ∀ k > i, ((t.val (i+1)).val (Fin.last i) = true ↔ D i (j k) = 0)) ∧
        (∀ ρ : Reader, let f := ρ.field fun m => stage w (c m)
          f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ g, f (ratAdele n γ * g) = f g) ∧
          (∀ p ∉ S, IsUnramified p f)) ∧
        (∀ i, ((t.val (i+1)).val (Fin.last i) = true ↔
          ∀ ρ : Reader, CyclicCut.equation (ρ.field fun m => stage w (c m)) α (r i) (y i))) ∧
        (∀ i, Target w F S (y i) → (t.val (i+1)).val (Fin.last i) = true) ∧
        ∀ g, Target w F S g → ∀ ts : List Rows, ∀ q : Rows, ∃ k, ∀ m ≥ k,
          (∑ a : Route ts, ∑ d : Route ts with accepted ts a d,
            (residual w q (q.expected α) (c m)).val (g * walk ts d)) = 0 := by
  obtain ⟨α,b,e,support,keep,norm,words⟩ := word_history w F hw hn
  refine ⟨α,b,e,support,fun m => ⟨keep m,norm m⟩,?_⟩
  intro r y D
  obtain ⟨t,j,late,inv,hit⟩ := trace_survival D
  refine ⟨t,j,?_⟩
  intro c
  refine ⟨late,inv,hit,?_,?_,?_,?_⟩
  · intro ρ f
    have h : (fun m => (stage w (c m)).val 1) = fun _ : ℕ => (1:ℂ) :=
      funext fun m => norm (j m)
    exact ⟨(congrArg ρ.L h).trans (ρ.constant 1),cusp w c ρ,ρ.left _,
      fun p hp => ρ.unramified _ p (fun m => blend_unramified w hw _ _ hp)⟩
  · intro i
    rw [universal_read w hw]
    constructor
    · exact fun ok => ⟨i+1,fun m hm => (hit i m hm).mp ok⟩
    · rintro ⟨k,hk⟩
      exact (hit i (max (i+1) k) (Nat.lt_of_succ_le (le_max_left (i+1) k))).mpr (hk _ (le_max_right _ _))
  · intro i hi
    obtain ⟨k,hk⟩ := words (y i) hi [r i]
    let m := max (i+1) k
    apply (hit i m (Nat.lt_of_succ_le (le_max_left (i+1) k))).mpr
    have h := hk (j m) ((le_max_right _ _).trans (late m))
    change _ = ((r i).expected α * 1) * _ at h
    rw [mul_one] at h
    exact sub_eq_zero.mpr h
  · intro g hg ts q
    obtain ⟨k,hk⟩ := words g hg ts
    obtain ⟨l,hl⟩ := words g hg (ts ++ [q])
    refine ⟨max k l,fun m hm => ?_⟩
    obtain ⟨a,d⟩ := max_le_iff.mp (hm.trans (late m))
    unfold c
    rw [filtered_sum,Function.comp_apply,hl _ d,hk _ a,profile,List.map_append,
      List.prod_append,List.map_singleton,List.prod_singleton,profile,mul_comm _ (q.expected α),
      mul_assoc,sub_self]


omit [NeZero n] in
/-- Enumerate endpoints by their native block, retaining the original
route map even for repeated visits to a single point. -/
theorem schedule (base : Rows) (ys : ℕ → G) :
    ∃ (r : ℕ → Rows) (y : ℕ → G), ∀ (i : ℕ) (ts : List Rows)
      (a : Route ts) (q : Rows), ∃ k,
        label (r k) = label q ∧ y k = ys i * walk ts a := by
  let I := Σ m : ℕ, ↥(ends (blocks n S m))
  let L := Set.range (label (n:=n) (S:=S))
  let loc (q : Rows) : L := ⟨label q,q,rfl⟩
  have entry (ts : List Rows) (a : Route ts) : ∃ u : I, u.2.val = walk ts a := by
    obtain ⟨k,h⟩ := covers_sites ts
    have mem := Shared.walk_site ts a 1
    rw [one_mul] at mem
    exact ⟨⟨k,_,h k le_rfl _ mem⟩,rfl⟩
  obtain ⟨u,_⟩ := entry [] ()
  let _ : Nonempty (ℕ × I × ↥L) := ⟨0,u,loc base⟩
  let _ : Countable ↥L := (rowLabels n S).injective.countable
  let _ : Encodable (ℕ × I × ↥L) := Encodable.ofCountable _
  let code := Encodable.encode (α := ℕ × I × ↥L)
  let get := Function.invFun code
  refine ⟨fun k => canon (get k).2.2,fun k => ys (get k).1 * (get k).2.1.2.val,?_⟩
  intro i ts a q
  obtain ⟨z,hz⟩ := entry ts a
  refine ⟨code (i,z,loc q),?_⟩
  dsimp only [get]
  rw [Function.leftInverse_invFun (show Function.Injective code from Encodable.encode_injective)]
  exact ⟨(loc q).property.choose_spec,congrArg (ys i * ·) hz⟩

theorem paired_history (F : Finset LocalHecke.Prime) (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (e : ℕ → Sites n),
      JointRows w F α e S ∧
      (∀ m, (stage w (e m)).val 1 = 1) ∧
      ∀ ys : ℕ → G, ∃ j : ℕ → ℕ, let c := e ∘ j
        (∀ k, k ≤ j k) ∧
        (∀ ρ : Reader, let f := ρ.field fun m => stage w (c m)
          f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ a, f (ratAdele n γ * a) = f a) ∧
          (∀ p ∉ S, IsUnramified p f)) ∧
        ∀ (i : ℕ) (ts : List Rows) (q : Rows),
          let z := fun a => ys i * walk ts a
          let pass := fun a => ∀ ρ : Reader, CyclicCut.equation
            (ρ.field fun m => stage w (c m)) α q (z a)
          (∃ k, ∀ m ≥ k, ∀ a, pass a ↔
            (residual w q (q.expected α) (c m)).val (z a) = 0) ∧
          (∀ a, Target w F S (z a) → pass a) ∧
          (q.j = n → ∀ a, pass a) ∧
          (Target w F S (ys i) → ∃ k, ∀ m ≥ k, ∀ a, ¬ pass a →
            ∃ d, z d ∉ orbitAt w S (z a) ∧ ¬ pass d ∧
              (residual w q (q.expected α) (c m)).val (z d) ≠
              (residual w q (q.expected α) (c m)).val (z a)) := by
  obtain ⟨α,b,e,support,keep,run⟩ := simultaneous_survival w F hw hn
  refine ⟨α,e,support,fun m => (keep m).2,?_⟩
  intro ys
  by_cases inhabited : Nonempty (HeckeConstraint n S)
  case neg =>
    refine ⟨id,fun k => le_rfl,?_,fun _ _ q => (inhabited ⟨q⟩).elim⟩
    intro ρ
    have h : (fun m => (stage w (e m)).val 1) = fun _ : ℕ => (1:ℂ) :=
      funext fun m => (keep m).2
    exact ⟨(congrArg ρ.L h).trans (ρ.constant 1),cusp w e ρ,ρ.left _,
      fun p hp => ρ.unramified _ p (fun m => blend_unramified w hw _ _ hp)⟩
  obtain ⟨base⟩ := inhabited
  obtain ⟨r,y,address⟩ := schedule base ys
  obtain ⟨t,j,late,_,hit,live,matchRow,ok,total⟩ := run r y
  refine ⟨j,?_⟩
  intro c
  refine ⟨late,live,?_⟩
  intro i ts q z pass
  choose idx matchLabel pointEq using fun a => address i ts a q
  let cut := Finset.univ.sup fun a => idx a + 1
  have fixed (m : ℕ) (hm : cut ≤ m) (a : Route ts) :
      pass a ↔ (residual w q (q.expected α) (c m)).val (z a) = 0 := by
    have h : idx a < m := (Finset.le_sup (f := fun a => idx a + 1)
      (Finset.mem_univ a)).trans hm
    have st := hit (idx a) m h
    have law := matchRow (idx a)
    rw [universal_read w hw] at law
    unfold checks at st
    obtain ⟨op,ev⟩ := same_label (r (idx a)) q (matchLabel a)
    simp only [residual,op,ev,pointEq a] at st law
    unfold pass
    rw [universal_read w hw]
    exact law.symm.trans st
  refine ⟨⟨cut,fixed⟩,?_,?_,?_⟩
  · intro a ha
    apply (fixed cut le_rfl a).mpr
    have h : idx a < cut := Finset.le_sup (f := fun a => idx a + 1) (Finset.mem_univ a)
    have st := (hit (idx a) cut h).mp (ok _ (by rw [pointEq a]; exact ha))
    obtain ⟨op,ev⟩ := same_label (r (idx a)) q (matchLabel a)
    unfold checks residual at st
    rw [pointEq a,op,ev] at st
    exact st
  · intro top a
    have atRoot : Target w F S (1 : G) :=
      Target.path [] ⟨List.nodup_nil,fun _ bad => False.elim (List.not_mem_nil bad)⟩
    have action (l : ℕ) (x : G) : (sheets q (stage w (c l))).val x =
        (stage w (c l)).val x := by
      have ur : IsUnramified q.p (stage w (c l)).val := blend_unramified w hw _ _ q.hp
      exact (central_action q top _ ur x).trans (blend_global w _ _ _)
    obtain ⟨k,hk⟩ := total 1 atRoot [] q
    have root := hk k le_rfl
    rw [exact_filter] at root
    change (sheets q (stage w (c k))).val 1 - q.expected α * (stage w (c k)).val 1 = 0 at root
    have norm : (stage w (c k)).val 1 = 1 := (keep (j k)).2
    rw [action,norm,mul_one,sub_eq_zero] at root
    apply (fixed cut le_rfl a).mpr
    change (sheets q (stage w (c cut))).val (z a) -
      q.expected α * (stage w (c cut)).val (z a) = 0
    rw [action,← root,one_mul,sub_self]
  intro hg
  obtain ⟨k,hk⟩ := total (ys i) hg ts q
  refine ⟨max k cut,?_⟩
  intro m hm a ha
  obtain ⟨hk',hc⟩ := max_le_iff.mp hm
  have eq := fixed m hc
  let v := (residual w q (q.expected α) (c m)).val
  obtain ⟨d,ne,diff⟩ := distinct_endpoint ts (ys i) v (hk m hk') a
    (fun h => ha ((eq a).mpr h))
  refine ⟨d,?_,fun h => diff ((eq d).mp h),ne⟩
  intro same
  apply ne
  change (residual w q (q.expected α) (c m)).val (z d) =
    (residual w q (q.expected α) (c m)).val (z a)
  have old : (stage w (c m)).val (z d) = (stage w (c m)).val (z a) :=
    word_orbit w hw (c m) [] _ _ same
  rw [residual_apply,residual_apply,word_orbit w hw (c m) [q] _ _ same,old]

#print axioms reader_separation
#print axioms word_history
#print axioms trace_survival
#print axioms simultaneous_survival
#print axioms paired_history
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut



namespace WordHistoryAudit
open Lean Foundations.NumberTheory.AbelianSurfaces.CyclicCut.Individual
private partial def visit (env : Environment) (root : Name) : StateM NameSet Unit := do
  if (← get).contains root then return
  modify (·.insert root)
  if let some c := env.find? root then
    for n in c.getUsedConstantsAsSet do
      if n.toString.contains "Foundations." then visit env n


set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  let root := ``FullHistory.paired_history
  let names := ((visit env root).run {}).2.toList
  for target in [``Foundations.Logic.Survival.complete_survival,
      ``FullHistory.trace_survival, ``FullHistory.schedule,
      ``FullHistory.simultaneous_survival, ``FullHistory.distinct_endpoint,
      ``FullHistory.word_history, ``FullHistory.reader_separation,
      ``FullHistory.filtered_sum, ``exact_filter, ``Preselect.target_words,
      ``joint_cut, ``Shared.walk_site] do
    unless names.contains target do throwError "Missing {target} from {root}"
  let hits := names.filter fun name =>
    ["Galois","Faltings","Asymptotics","cusp_test","sample_params","sample_site",
      "same_unipotent","recurrent_zero","scale_read","constant_shear","close_pairs",
      "endpoint_cover","finite_frames","compactLevel"].any fun key => name.toString.contains key
  unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
  logInfo m!"{root} passed the ATG dependency audit ({names.length} project declarations)."
end WordHistoryAudit
