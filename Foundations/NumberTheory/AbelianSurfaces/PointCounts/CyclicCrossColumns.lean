import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSheetSpan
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

abbrev Sequences := ℕ → ℂ
abbrev States := Sequences ⧸ transient
abbrev mark : States := transient.mkQ 1

theorem live : mark ≠ 0 := by
  change transient.mkQ 1 ≠ 0
  rw [Ne,← LinearMap.mem_ker,Submodule.ker_mkQ]
  rintro ⟨m,h⟩
  exact one_ne_zero (h m le_rfl)

def quotientRead (ρ : Reader) : Module.Dual ℂ States :=
  transient.liftQ ρ.L (fun v h => LinearMap.mem_ker.mpr (ρ.erase v h))

theorem marked (ρ : Reader) : quotientRead ρ mark = 1 := ρ.norm

variable {J : Type} (v : J → Sequences)
def paid (ρ : Reader) : Submodule ℂ States :=
  Submodule.span ℂ ((transient.mkQ ∘ v) '' {i | ρ.L (v i) = 0})

/-- One selection for all columns at once. The unmarked basis elements
are actual residuals. The marked coefficient is extracted only after
all relations on the original sequence have been imposed. -/
theorem choose_reader :
    ∃ ρ : Reader, ∀ i,
      transient.mkQ (v i) - ρ.L (v i) • mark ∈ paid v ρ := by
  let T := insert mark (Set.range (transient.mkQ ∘ v))
  have ind : LinearIndepOn ℂ id ({mark} : Set States) :=
    by rw [linearIndepOn_singleton_iff]; exact live
  have sub : ({mark} : Set States) ⊆ T := Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  let B := ind.extend sub
  let U := Submodule.span ℂ (B \ {mark})
  have out : mark ∉ U := by
    have h := (ind.linearIndepOn_extend sub).notMem_span
      (ind.subset_extend sub (Set.mem_singleton mark))
    rw [Set.image_id] at h
    exact h
  obtain ⟨l,kill,unit⟩ := LinearMap.exists_extend_of_notMem
    (0 : Module.Dual ℂ U) out (1 : ℂ)
  let ρ : Reader := {
    L := l.comp transient.mkQ
    norm := unit
    erase := fun x h => by
      have z : transient.mkQ x = 0 := by
        rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
        exact h
      exact (congrArg l z).trans (map_zero l) }
  let clear : Module.End ℂ States := LinearMap.id - l.smulRight mark
  have safe : Submodule.span ℂ B ≤ (paid v ρ).comap clear := by
    apply Submodule.span_le.mpr
    intro x hx
    change x - l x • mark ∈ paid v ρ
    by_cases eq : x = mark
    · rw [eq,unit,one_smul,sub_self]
      exact Submodule.zero_mem _
    have mem : x ∈ U := Submodule.subset_span ⟨hx,eq⟩
    have z : l x = 0 := LinearMap.congr_fun kill (⟨x,mem⟩ : U)
    rw [z,zero_smul,sub_zero]
    have row : x ∈ Set.range (transient.mkQ ∘ v) :=
      (Set.mem_insert_iff.mp (ind.extend_subset sub hx)).resolve_left eq
    obtain ⟨i,rfl⟩ := row
    exact Submodule.subset_span ⟨i,z,rfl⟩
  refine ⟨ρ,fun i => ?_⟩
  have mem : transient.mkQ (v i) ∈ T :=
    Set.mem_insert_of_mem _ ⟨i,rfl⟩
  exact safe (ind.subset_span_extend sub mem)

theorem unique_read (ρ σ : Reader)
    (closed : ∀ i, transient.mkQ (v i) - ρ.L (v i) • mark ∈ paid v ρ)
    (keep : ∀ i, ρ.L (v i) = 0 → σ.L (v i) = 0) :
    ∀ i, σ.L (v i) = ρ.L (v i) := by
  have sub : paid v ρ ≤ LinearMap.ker (quotientRead σ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact LinearMap.mem_ker.mpr (keep i hi)
  intro i
  have eq := LinearMap.mem_ker.mp (sub (closed i))
  rw [map_sub,map_smul,marked,smul_eq_mul,mul_one,sub_eq_zero] at eq
  exact eq

/-- Every reading fixed by the joint selection is fixed by finitely
many of its passing equations, independently of the size of J. -/
theorem finite_read (ρ : Reader)
    (closed : ∀ i, transient.mkQ (v i) - ρ.L (v i) • mark ∈ paid v ρ) (i : J) :
    ∃ s : Finset J, (∀ j ∈ s, ρ.L (v j) = 0) ∧
      ∀ σ : Reader, (∀ j ∈ s, σ.L (v j) = 0) → σ.L (v i) = ρ.L (v i) := by
  obtain ⟨T,sub,h⟩ := Submodule.mem_span_finite_of_mem_span (closed i)
  have lift (t : ↥T) : ∃ j : J, ρ.L (v j) = 0 ∧ transient.mkQ (v j) = t.val :=
    sub t.property
  choose j ok eq using lift
  refine ⟨Finset.univ.image j,?_,?_⟩
  · intro a ha
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ha
    exact ok t
  intro σ hs
  have clear : Submodule.span ℂ (↑T : Set States) ≤ LinearMap.ker (quotientRead σ) := by
    apply Submodule.span_le.mpr
    intro t ht
    apply LinearMap.mem_ker.mpr
    have ev : transient.mkQ (v (j ⟨t,ht⟩)) = t := eq ⟨t,ht⟩
    rw [← ev]
    exact hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have out := LinearMap.mem_ker.mp (clear h)
  rw [map_sub,map_smul,marked,smul_eq_mul,mul_one,sub_eq_zero] at out
  exact out

theorem mark_survives (ρ : Reader) : (paid v ρ).mkQ mark ≠ 0 := by
  have vanish : paid v ρ ≤ LinearMap.ker (quotientRead ρ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact LinearMap.mem_ker.mpr hj
  intro eq
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at eq
  exact one_ne_zero ((marked ρ).symm.trans (LinearMap.mem_ker.mp (vanish eq)))

def allRows (α : LocalHecke.Prime → Fin n → ℂ) (c : ℕ → Sites n)
    (i : Rows × G) : Sequences :=
  fun m => (residual w i.1 (i.1.expected α) (c m)).val i.2

def field (c : ℕ → Sites n) (ρ : Reader) := ρ.field fun m => stage w (c m)

theorem row_read (α : LocalHecke.Prime → Fin n → ℂ) (c : ℕ → Sites n)
    (ρ : Reader) (i : Rows × G) :
    rowValue α (field w c ρ) i.1 i.2 = ρ.L (allRows w α c i) := by
  rw [rowValue,traceAt,exact_filter,field,read_word]
  let a := fun m => (word [i.1] (stage w (c m))).val i.2
  let b := fun m => (stage w (c m)).val i.2
  change ρ.L a - i.1.expected α * ρ.L b = ρ.L (a - i.1.expected α • b)
  rw [map_sub,map_smul,smul_eq_mul]

local notation "P" => LocalHecke.Prime

def value (α : P → Fin n → ℂ) (p : P) (j : ℕ) : ℂ :=
  (Real.sqrt (p.asIdeal.absNorm : ℝ) : ℂ) ^ (j*(n-j)) *
    ∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α p i

def LocalLaw (p : P) (d : ℕ → ℂ) (b : Fin n → ℂˣ) : Prop :=
  ∀ j, 1 ≤ j → ∀ (_ : j ≤ n) [Fintype (Sheets (glK p n) (glHecke p n j))],
    ∀ g : LocalGL p n, (∑ s : Sheets (glK p n) (glHecke p n j),
      phiGL p b (g * s.out.val * glHecke p n j)) = d j * phiGL p b g

open Polynomial in
theorem recover_local (p : P) (d : ℕ → ℂ) (top : d n = 1) :
    ∃ b : Fin n → ℂˣ, LocalLaw p d b := by
  let q : ℂ := qNorm p
  have nz : q ≠ 0 := Nat.cast_ne_zero.mpr (qNorm_pos p).ne'
  let c (i : Fin n) := (-1 : ℂ)^(n-i.val) * (q ^ Nat.choose (n-i.val) 2 * d (n-i.val))
  let T : ℂ[X] := X^n + ∑ i : Fin n, C (c i) * X^i.val
  have mon : T.Monic := monic_X_pow_add (degree_sum_fin_lt c)
  have deg : T.natDegree = n := by
    unfold T
    rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt c),
      natDegree_X_pow]
  have coeff (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ n) :
      T.coeff (n-j) = (-1 : ℂ)^j * (q ^ Nat.choose j 2 * d j) := by
    have lt : n-j < n := Nat.sub_lt (NeZero.pos n) lo
    let i : Fin n := ⟨n-j,lt⟩
    unfold T
    rw [coeff_add,coeff_X_pow,if_neg lt.ne,zero_add,finsetSum_coeff,
      Finset.sum_eq_single i]
    · rw [coeff_C_mul_X_pow,if_pos rfl]
      unfold c
      rw [show n - i.val = j from Nat.sub_sub_self hi]
    · intro a _ ne
      rw [coeff_C_mul_X_pow,if_neg (fun h => ne (Fin.ext h.symm))]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  have h0 : T.eval 0 ≠ 0 := by
    have h := coeff n (NeZero.pos n) le_rfl
    rw [Nat.sub_self,top,mul_one] at h
    rw [← coeff_zero_eq_eval_zero,h]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ nz)
  obtain ⟨b,law,_⟩ := exists_glHecke_eigen_of_poly p n T mon deg h0
  refine ⟨b,?_⟩
  intro j lo hi inst g
  rw [law j hi g,coeff j lo hi,← mul_assoc ((-1 : ℂ)^j),← mul_pow,
    neg_mul_neg,one_mul,one_pow,one_mul]
  exact congrArg (· * phiGL p b g) (inv_mul_cancel_left₀ (pow_ne_zero _ nz) _)

def frame (g : G) : FiniteGL n := (ratFinite n (ratFactor n (arch n g)))⁻¹ * finite n g

omit [NeZero n] in
theorem frame_left (γ : GL (Fin n) ℚ) (g : G) :
    frame (ratAdele n γ * g) = frame g := by
  rw [frame,frame,map_mul,arch_ratAdele,ratFactor_rat_mul,map_mul (ratFinite n),
    map_mul (finite n),finite_ratAdele,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left]

omit [NeZero n] in
theorem frame_at (p : P) (g : G) (x : LocalGL p n) :
    frame (g * matrixAt p x) = frame g * embedGLAt n p x := by
  rw [frame,frame,map_mul,arch_one,mul_one,map_mul,matrix_at,mul_assoc]

def strip (g : G) : G :=
  finiteEmbed ((frame g)⁻¹ * embedGLAt n w (projGLAt n w (frame g)))

omit [NeZero n] in
theorem keep (g : G) : pr w (strip w g) = 1 := by
  rw [pr,strip,finite_finiteEmbed,map_mul,map_inv,projGLAt_embedGLAt_same,inv_mul_cancel]

omit [NeZero n] in
theorem off (g : G) {p : P} (ne : w ≠ p) (x : LocalGL p n) :
    g * matrixAt p x * strip w (g * matrixAt p x) = g * strip w g := by
  have e : finiteEmbed (embedGLAt n p x) = matrixAt p x := by
    apply Foundations.NumberTheory.AbelianSurfaces.CyclicCut.joint
    · rw [arch_finiteEmbed,arch_one]
    rw [finite_finiteEmbed,matrix_at]
  rw [strip,frame_at,map_mul (projGLAt n w),projGLAt_embedGLAt_ne n ne,mul_one,
    _root_.mul_inv_rev,mul_assoc,strip,← e,← finiteEmbed_mul,mul_assoc, mul_inv_cancel_left]


variable (b : (p : P) → SheetSpan.Kernel p n)
def entry (g : G) (p : P) : ℂ :=
  if p = w then 1 else (b p).read (projGLAt n p (frame g))

def weight (g : G) := ∏ᶠ p, entry w b g p

omit [NeZero n] in
theorem support (g : G) : Function.HasFiniteMulSupport (entry w b g) := by
  change Set.Finite {p | ¬ entry w b g p = 1}
  apply Filter.eventually_cofinite.mp
  filter_upwards [projGLAt_eventually_glK (frame g)] with p hp
  unfold entry
  by_cases e : p = w
  · exact if_pos e
  rw [if_neg e]
  have h := (b p).fixed 1 ⟨_,hp⟩
  rw [one_mul,(b p).unit] at h
  exact h

omit [NeZero n] in
theorem weight_step (g : G) {p : P} (ne : w ≠ p) (x : LocalGL p n) :
    weight w b (g * matrixAt p x) =
      (b p).read (projGLAt n p (frame g) * x) *
      ∏ᶠ u, ∏ᶠ (_ : u ≠ p), entry w b g u := by
  rw [weight,← mul_finprod_cond_ne p (support w b _)]
  refine congrArg₂ (· * ·) ?_ (finprod_congr fun u => finprod_congr fun hu => ?_)
  · rw [entry,if_neg (Ne.symm ne),frame_at,map_mul,projGLAt_embedGLAt_same]
  rw [entry,entry,frame_at,map_mul,projGLAt_embedGLAt_ne n hu,mul_one]

variable (c : ℕ → Sites n) (ρ : Reader)

/-- Read a single stage without applying the reader. -/
def placedStage (m : ℕ) (g : G) :=
  weight w b g * (stage w (c m)).val (g * strip w g)

/-- Apply the split on the individual stage before reading the sequence. -/
def placed (g : G) : ℂ :=
  ρ.L (fun m => placedStage w b c m g)

theorem placed_read (g : G) :
    placed w b c ρ g = weight w b g * field w c ρ (g * strip w g) :=
  map_smul ρ.L (weight w b g) (fun m => (stage w (c m)).val (g * strip w g))

theorem factor (g : G) {p : P} (ne : w ≠ p) (x : LocalGL p n) :
    placed w b c ρ (g * matrixAt p x) =
      (b p).read (projGLAt n p (frame g) * x) *
        ((∏ᶠ u, ∏ᶠ (_ : u ≠ p), entry w b g u) * field w c ρ (g * strip w g)) := by
  rw [placed_read,off w g ne,weight_step w b g ne,mul_assoc]

theorem unramified (p : P) (ne : w ≠ p) : IsUnramified p (placed w b c ρ) := by
  intro x hx g
  rw [compact_eq] at hx
  have base := factor w b c ρ g ne 1
  rw [map_one,mul_one,mul_one] at base
  rw [factor w b c ρ g ne,base,(b p).fixed _ ⟨x,hx⟩]

theorem words (hw : w ∈ S) (α : P → Fin n → ℂ)
    (law : ∀ p ∉ S, (b p).read ∈ SheetSpan.eigenspace p (value α p) n) (u : List Rows) (g : G) :
    rawWord u (placed w b c ρ) g = profile α u * placed w b c ρ g := by
  induction u generalizing g with
  | nil => exact (one_mul _).symm
  | cons r u ih =>
    let _ := localSheetsGLFintype r.p n r.j r.hj
    have ne : w ≠ r.p := fun eq => r.hp (eq ▸ hw)
    have base := factor w b c ρ g ne 1
    rw [map_one,mul_one,mul_one] at base
    have single : ∑ i : r.Sheet, placed w b c ρ (g * point r i) =
        r.expected α * placed w b c ρ g := by
      simp only [point,factor w b c ρ g ne,← mul_assoc (projGLAt n r.p (frame g))]
      rw [← Finset.sum_mul,(law r.p r.hp).2 r.j r.lo r.hj,base,mul_assoc]
      rfl
    rw [rawWord_cons]
    change (∑ i : r.Sheet, rawWord u (placed w b c ρ) (g * point r i)) = _
    simp only [ih,← Finset.mul_sum]
    rw [single,mul_left_comm,← mul_assoc]
    rfl

theorem equations (hw : w ∈ S) (α : P → Fin n → ℂ)
    (law : ∀ p ∉ S, (b p).read ∈ SheetSpan.eigenspace p (value α p) n) (r : Rows) (g : G) :
    equation (placed w b c ρ) α r g := by
  let _ := localSheetsGLFintype r.p n r.j r.hj
  let F := fun a : LocalGL r.p n => placed w b c ρ (g * matrixAt r.p a)
  have right (a d : LocalGL r.p n) (hd : d ∈ glK r.p n) : F (a*d) = F a := by
    unfold F
    rw [map_mul,← mul_assoc,unramified w b c ρ r.p (fun eq => r.hp (eq ▸ hw)) d
      (by rw [compact_eq]; exact hd)]
  have h := words w b c ρ hw α law [r] g
  rw [rawWord_cons,profile,List.map_singleton,List.prod_singleton] at h
  rw [equation,compact_eq,uniformizer_eq _ n r.ϖ r.hϖ r.j,orbit_sum _ _ F right]
  exact h



omit [NeZero n] in
theorem root_frame : frame (1 : G) = 1 := by
  rw [frame,map_one,ratFactor_one,map_one,inv_one,map_one,one_mul]

theorem aligned (g : G) (h : ∀ p ≠ w, projGLAt n p (frame g) ∈ glK p n) :
    placed w b c ρ g = field w c ρ g := by
  have unit : weight w b g = 1 := by
    apply finprod_eq_one_of_forall_eq_one
    intro p
    by_cases e : p = w
    · exact if_pos e
    rw [entry,if_neg e]
    have a := (b p).fixed 1 ⟨_,h p e⟩
    rw [one_mul,(b p).unit] at a
    exact a
  have deep : levelFour w (finite n (strip w g)) := by
    constructor
    · apply (mem_integralLevelGL_iff _).mpr
      intro p
      by_cases e : p = w
      · subst p
        rw [show projGLAt n w (finite n (strip w g)) = 1 from keep w g]
        exact (glK w n).one_mem
      rw [strip,finite_finiteEmbed,map_mul,map_inv,projGLAt_embedGLAt_ne n e,mul_one]
      exact (glK p n).inv_mem (h p e)
    refine ⟨0,?_⟩
    rw [show projGLAt n w (finite n (strip w g)) = 1 from keep w g,Units.val_one,map_zero,smul_zero,add_zero]
  rw [placed_read,unit,one_mul]
  apply congrArg ρ.L
  exact funext fun m => smooth_stage w (c m) _ (arch_finiteEmbed _) deep g

theorem placed_left (γ : GL (Fin n) ℚ) (g : G) :
    placed w b c ρ (ratAdele n γ * g) = placed w b c ρ g := by
  have h : weight w b (ratAdele n γ * g) = weight w b g := by
    unfold weight entry
    rw [frame_left]
  rw [placed_read,placed_read,h,strip,frame_left,mul_assoc]
  exact congrArg (weight w b g * ·) (ρ.left (fun m => stage w (c m)) γ _)


/- A move at w has no action on the complementary tensor factors. -/
omit [NeZero n] in
theorem local_fixed (g : G) (y : LocalGL w n) :
    strip w (g * matrixAt w y) = strip w g ∧
    weight w b (g * matrixAt w y) = weight w b g := by
  constructor
  · rw [strip,strip,frame_at,map_mul (projGLAt n w),projGLAt_embedGLAt_same,
      map_mul (embedGLAt n w),_root_.mul_inv_rev]
    have comm : embedGLAt n w y * ((frame g)⁻¹ * embedGLAt n w (projGLAt n w (frame g))) =
        ((frame g)⁻¹ * embedGLAt n w (projGLAt n w (frame g))) * embedGLAt n w y := by
      apply finite_slide
      rw [map_mul,map_inv,projGLAt_embedGLAt_same,inv_mul_cancel,mul_one,one_mul]
    rw [mul_assoc,← mul_assoc (frame g)⁻¹,← comm,inv_mul_cancel_left]
  apply finprod_congr
  intro p
  by_cases e : p = w
  · rw [entry,entry,if_pos e,if_pos e]
  rw [entry,entry,frame_at,map_mul,projGLAt_embedGLAt_ne n e,mul_one]

local notation "Cl" => (Fin n → Fin n → AdeleClass ℚ)
def site (k : ℕ) (g : G) (z : Cl) := unipotent k (fun i j => (z i j).out) * g

theorem along (k : ℕ) (g : G) (a : LocalTypes w n → Cl) (ha : LocalSteps w g k a)
    (i : LocalTypes w n) (z : Cl) :
    strip w (site k g (a i + z)) = strip w (site k g z) ∧
    weight w b (site k g (a i + z)) = weight w b (site k g z) := by
  obtain ⟨x,y,hx,e⟩ := ha i
  obtain ⟨γ,hγ⟩ := class_shift g k x z
  have move : site k g (a i + z) = ratAdele n γ * (site k g z * matrixAt w y) := by
    rw [hx,site,hγ,mul_assoc (unipotent k _) (unipotent k x),e,← mul_assoc (unipotent k _)]
    rfl
  have stripLeft (h : G) : strip w (ratAdele n γ * h) = strip w h := by
    rw [strip,strip,frame_left]
  have weightLeft (h : G) : weight w b (ratAdele n γ * h) = weight w b h := by
    unfold weight entry
    rw [frame_left]
  rw [move,stripLeft,weightLeft]
  exact local_fixed w b _ _

/-- Use the same difference operators as the original stage, with the
actual shift support supplied by the original local-move witnesses. -/
theorem transport_product (k : ℕ) (g : G) (a : LocalTypes w n → Cl)
    (ha : LocalSteps w g k a) (s : LocalTypes w n → ℂ) (l : List (LocalTypes w n)) (z : Cl) :
    Cancellation.product a s l (sectionAt k g (placed w b c ρ)) z =
    weight w b (site k g z) * Cancellation.product a s l
      (sectionAt k (g * strip w (site k g z)) (field w c ρ)) z := by
  induction l generalizing z with
  | nil =>
    change placed w b c ρ (site k g z) =
      weight w b (site k g z) * field w c ρ (site k (g * strip w (site k g z)) z)
    rw [placed_read,site,site,mul_assoc]
  | cons i l ih =>
    let t := strip w (site k g z)
    let A := Cancellation.product a s l (sectionAt k g (placed w b c ρ))
    let B := Cancellation.product a s l (sectionAt k (g*t) (field w c ρ))
    change A (a i + z) - s i * A z = weight w b (site k g z) * (B (a i + z) - s i * B z)
    obtain ⟨hs,hw⟩ := along w b k g a ha i z
    unfold A B t
    rw [ih (a i + z),ih z,hs,hw,mul_sub,mul_left_comm (s i)]

theorem placed_cancel : FiniteCancellation w (placed w b c ρ) := by
  intro k lo hi g
  obtain ⟨a,s,l,ne,ha,van⟩ := cancel_at w c ρ k lo hi g
  refine ⟨a,s,l,ne,?_⟩
  funext z
  have mem : pr w (strip w (site k g z)) ∈ glK w n := by
    rw [keep]
    exact (glK w n).one_mem
  rw [transport_product w b c ρ k g a ha,field,van _ mem,Pi.zero_apply,mul_zero]


theorem placed_level (z : G) (za : arch n z = 1) (hz : levelFour w (finite n z)) (g : G) :
    placed w b c ρ (g*z) = placed w b c ρ g := by
  have fr : frame (g*z) = frame g * finite n z := by
    rw [frame,frame,map_mul,za,mul_one,map_mul,mul_assoc]
  have hw : weight w b (g*z) = weight w b g := by
    apply finprod_congr
    intro p
    rw [entry,entry,fr,map_mul,(b p).fixed _ ⟨_,hz.1 p⟩]
  have move : g*z*strip w (g*z) = g*strip w g * matrixAt w (pr w z) := by
    apply Foundations.NumberTheory.AbelianSurfaces.CyclicCut.joint
    · unfold strip
      rw [map_mul,map_mul,za,mul_one,arch_finiteEmbed,mul_one,map_mul,arch_one,mul_one,
        map_mul,arch_finiteEmbed,mul_one]
    unfold strip
    rw [map_mul,map_mul,finite_finiteEmbed,fr,map_mul (projGLAt n w),
      map_mul (embedGLAt n w),_root_.mul_inv_rev,mul_assoc,mul_assoc (finite n z)⁻¹,
      mul_inv_cancel_left,map_mul (finite n),map_mul (finite n),finite_finiteEmbed,matrix_at]
    simp only [pr,mul_assoc]
  have deep : levelFour w (finite n (matrixAt w (pr w z))) := by
    rw [matrix_at]
    refine ⟨(embedGLAt_mem_integralLevelGL n w _).mpr (hz.1 w),?_⟩
    rw [projGLAt_embedGLAt_same]
    exact hz.2
  rw [placed_read,placed_read,hw,move]
  exact congrArg (weight w b g * ·) (congrArg ρ.L
    (funext fun m => smooth_stage w (c m) _ (arch_one _ _) deep _))

theorem unit_at (hw : w ∈ S) (α : P → Fin n → ℂ)
    (one : field w c ρ 1 = 1)
    (top : ∀ r : Rows, r.j = n → ∀ g, equation (field w c ρ) α r g) :
    ∀ p ∉ S, value α p n = 1 := by
  have unit (p : P) (hp : p ∉ S) : value α p n = 1 := by
    let r : Rows := ⟨p,hp,localPi p,val_localPi p,n,NeZero.pos n,le_rfl,1⟩
    have h := (equation_of_read w hw c ρ r 1 α).mp (top r rfl 1)
    have act (m : ℕ) : (word [r] (stage w (c m))).val 1 = (stage w (c m)).val 1 := by
      change (sheets r (stage w (c m))).val 1 = _
      have good : IsUnramified r.p (stage w (c m)).val := blend_unramified w hw (c m) p hp
      rw [central_action r rfl _ good]
      exact blend_global w _ p _
    rw [read_word,show ρ.L (fun m => (word [r] (stage w (c m))).val 1) = 1 from
      (congrArg ρ.L (funext act)).trans one,show ρ.field (fun m => stage w (c m)) 1 = 1 from one,
      mul_one] at h
    exact h.symm
  exact unit

theorem parameters (hw : w ∈ S) (hn : 1 < n) (α : P → Fin n → ℂ)
    (reached : ∀ g : G, Reached w ∅ S g → ∀ u : List Rows,
      rawWord u (field w c ρ) g = profile α u * field w c ρ g)
    (one : field w c ρ 1 = 1)
    (top : ∀ r : Rows, r.j = n → ∀ g, equation (field w c ρ) α r g) :
    (∀ p ∉ S, value α p n = 1) ∧
    ∃ B : (p : P) → SheetSpan.Kernel p n, ∀ p ∉ S,
      (B p).read ∈ SheetSpan.eigenspace p (value α p) n ∧
      SheetSpan.Measured p (field w c ρ) (B p) := by
  have unit := unit_at w c ρ hw α one top
  refine ⟨unit,?_⟩
  have atP (p : P) : ∃ v : SheetSpan.Kernel p n, p ∉ S →
      v.read ∈ SheetSpan.eigenspace p (value α p) n ∧ SheetSpan.Measured p (field w c ρ) v := by
    by_cases hp : p ∈ S
    · exact ⟨⟨fun _ => 1,rfl,fun _ _ => rfl⟩,fun h => (h hp).elim⟩
    obtain ⟨v,hv⟩ := recover_local (n:=n) p (value α p) (unit p hp)
    have ev : phiGL p v ∈ SheetSpan.eigenspace p (value α p) n := ⟨phiGL_mul_K p v,hv⟩
    let t : Rows := ⟨p,hp,localPi p,val_localPi p,n-1,Nat.le_sub_one_of_lt hn,Nat.sub_le _ _,1⟩
    let Y := glHecke p n (n-1)
    have h := reached _ (SheetSpan.parent (n:=n) w p hp hn).1 [t]
    rw [rawWord_cons,profile,List.map_singleton,List.prod_singleton] at h
    have ur : IsUnramified p (field w c ρ) :=
      ρ.unramified _ p (fun m => blend_unramified w hw (c m) p hp)
    have total : let _ := localSheetsGLFintype p n (n-1) (Nat.sub_le _ _)
        ∑ i : Sheets (glK p n) Y, field w c ρ (matrixAt p (Y⁻¹ * (i.out.val * Y))) =
          value α p (n-1) * field w c ρ (matrixAt p (Y⁻¹)) := by
      simp only [map_mul (matrixAt p)]
      simp only [point, map_mul (matrixAt t.p)] at h
      exact h
    obtain ⟨M,law,fit⟩ := SheetSpan.calibrate w p (value α p) hn
      (fun eq => hp (eq.symm ▸ hw)) v ev _ one ur total
    exact ⟨M,fun _ => ⟨law,fit⟩⟩
  exact Classical.axiomOfChoice atP


open Rat.HeightOneSpectrum Scalar.Betti.Central

theorem local_read (p : P) (ne : w ≠ p) (x : LocalGL p n) :
    placed w b c ρ (matrixAt p x) = (b p).read x * placed w b c ρ 1 := by
  have base := factor w b c ρ 1 ne 1
  have step := factor w b c ρ 1 ne x
  rw [map_one,mul_one,root_frame,map_one,mul_one,(b p).unit,one_mul] at base
  rw [one_mul,root_frame,map_one,one_mul] at step
  rw [step,base]

def Matches (S : Finset P) (u v : G → ℂ) : Prop :=
  (∀ p ∉ S, ∀ k : glK p n,
    let Y := glHecke p n (n-1)
    u (matrixAt p (Y⁻¹ * (k.val * Y))) = v (matrixAt p (Y⁻¹ * (k.val * Y)))) ∧
  (∀ p ∉ S, ∀ x : Fin n → Fin n → LocalField p,
    (∀ i j, (natGenerator p : LocalField p) * x i j ∈ LocalInt p) →
    u (matrixAt p (unipotent (n-1) x)) = v (matrixAt p (unipotent (n-1) x))) ∧
  (∀ p ∉ S, ∀ (a : Fin n → Fin n → ℤ) (m : ℕ), modulus w ∣ m →
    let y := unipotent (n-1) (realSlot a (m / (natGenerator p : ℝ)))
    u y = v y)

omit [NeZero n] in
theorem match_by (u v : G → ℂ)
    (lu : ∀ γ g, u (ratAdele n γ * g) = u g) (eu : levelRead w u)
    (lv : ∀ γ g, v (ratAdele n γ * g) = v g) (ev : levelRead w v)
    (sheet : ∀ p ∉ S, ∀ k : glK p n,
      let Y := glHecke p n (n-1)
      u (matrixAt p (Y⁻¹ * (k.val * Y))) = v (matrixAt p (Y⁻¹ * (k.val * Y)))) :
    Matches w S u v := by
  have shear (p : P) (hp : p ∉ S) (x : Fin n → Fin n → LocalField p)
      (hx : ∀ i j, (natGenerator p : LocalField p) * x i j ∈ LocalInt p) :
      u (matrixAt p (unipotent (n-1) x)) =
        v (matrixAt p (unipotent (n-1) x)) := by
    obtain ⟨k,hk⟩ := compact_shear p x hx
    have eq := sheet p hp k
    dsimp only at eq
    rw [← hk,inv_mul_cancel_left] at eq
    exact eq
  refine ⟨sheet,shear,?_⟩
  intro p hp a m dvd y
  unfold y
  rw [prime_slot w u lu eu _ a p m dvd,
    prime_slot w v lv ev _ a p m dvd]
  apply shear p hp
  intro i j
  have nz : (natGenerator p : LocalField p) ≠ 0 := by
    intro eq
    have bad := gen_val p
    rw [eq,map_zero] at bad
    exact WithZero.exp_ne_zero bad.symm
  rw [Pi.smul_apply,Pi.smul_apply,mul_smul_comm,mul_div_cancel₀ _ nz]
  exact nsmul_mem (by simp) _

theorem match_read (hw : w ∈ S) (one : placed w b c ρ 1 = 1)
    (fit : ∀ p ∉ S, SheetSpan.Measured p (field w c ρ) (b p)) :
    Matches w S (placed w b c ρ) (field w c ρ) := by
  have sheet (p : P) (hp : p ∉ S) (k : glK p n) :
      let Y := glHecke p n (n-1)
      placed w b c ρ (matrixAt p (Y⁻¹ * (k.val * Y))) =
        field w c ρ (matrixAt p (Y⁻¹ * (k.val * Y))) := by
    intro Y
    rw [local_read w b c ρ p (fun e => hp (e ▸ hw)),one,mul_one]
    exact (fit p hp).2 k
  exact match_by w _ _ (placed_left w b c ρ) (placed_level w b c ρ)
    (ρ.left _) (reader_level w c ρ) sheet

omit [NeZero n] in
theorem trace_left (u : List Rows) (f : G → ℂ) (h : ∀ γ g, f (ratAdele n γ * g) = f g) :
    ∀ γ g, traceAt f u (ratAdele n γ * g) = traceAt f u g := by
  intro γ g
  rw [traceAt,traceAt,exact_filter,exact_filter,raw_left u f h]

theorem field_level (hw : w ∈ S) (u : List Rows) :
    levelRead w (traceAt (field w c ρ) u) := by
  intro z az hz g
  rw [traceAt,traceAt,exact_filter,exact_filter,field,read_word,read_word]
  apply congrArg ρ.L
  funext m
  exact smooth_word w u ⟨_,blend_unramified w hw (c m)⟩ (smooth_stage w (c m)) z az hz g

theorem match_words (hw : w ∈ S) (hn : 1 < n) (α : P → Fin n → ℂ)
    (reached : ∀ g : G, Reached w ∅ S g → ∀ u : List Rows,
      rawWord u (field w c ρ) g = profile α u * field w c ρ g)
    (act : ∀ u : List Rows, ∀ g : G, traceAt (placed w b c ρ) u g =
      profile α u * placed w b c ρ g)
    (one : placed w b c ρ 1 = 1)
    (fit : ∀ p ∉ S, SheetSpan.Measured p (field w c ρ) (b p))
    (u : List Rows) :
    Matches w S (traceAt (placed w b c ρ) u) (traceAt (field w c ρ) u) := by
  have levelV : levelRead w (traceAt (placed w b c ρ) u) := by
    intro z az hz g
    rw [act,act,placed_level w b c ρ z az hz]
  apply match_by w (traceAt (placed w b c ρ) u) (traceAt (field w c ρ) u) (trace_left u _ (placed_left w b c ρ)) levelV
    (trace_left u _ (ρ.left _)) (field_level w c ρ hw u)
  intro p hp k Y
  have same := (match_read w b c ρ hw one fit).1 p hp k
  dsimp only at same
  rw [act,same,traceAt,exact_filter]
  exact (reached _ ((SheetSpan.parent w p hp hn).2 k) u).symm

theorem translated_continuity (v : G → ℂ) (lev : levelRead w v) (g t : G) :
    Continuous (fun k : FiniteGL n => v (atFinite g k * t)) := by
  let twist := fun k : FiniteGL n => (finite n t)⁻¹ * k * finite n t
  have hc : Continuous twist := (continuous_const.mul continuous_id).mul continuous_const
  have eq (k : FiniteGL n) : atFinite g k * t = atFinite (g*t) (twist k) := by
    apply Foundations.NumberTheory.AbelianSurfaces.CyclicCut.joint
    · simp only [atFinite,map_mul,arch_finiteEmbed,mul_one]
    simp only [atFinite,map_mul,finite_finiteEmbed,twist,mul_assoc,mul_inv_cancel_left]
  have cont := (finite_cont_of_level w _ lev (g*t)).comp hc
  exact cont.congr fun k => congrArg (v) (eq k).symm

set_option maxHeartbeats 2400000 in
/-- One product topology for all words, all repeated primes and all routes. -/
theorem route_continuity (v : G → ℂ) (lev : levelRead w v) (S : Finset P) (g : G) :
    Continuous (fun k : FiniteGL n => fun u : List (HeckeConstraint n S) =>
      fun a : Route u => v (atFinite g k * walk u a)) := by
  exact continuous_pi fun u => continuous_pi fun a => translated_continuity w v lev g (walk u a)


open private continuous_arch continuous_finite from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
local notation "RealFrames" => GL (Fin n) ℝ
def chartAt (a : RealFrames) : Set G :=
  {g | ∃ γ : GL (Fin n) ℚ, ∃ u : integralLevelGL n, g = ratAdele n γ * framePoint a u}

def chartFamily (U : Finset RealFrames) : Set G := {g | ∃ a ∈ U, g ∈ chartAt a}

/- One real coordinate is locally selected on every rational recut of a
finite set of frames, without restricting the finite component or the word. -/
omit [NeZero n] in
theorem isolate_frame (a : RealFrames) (g : G) :
    ∀ᶠ y in 𝓝 g, y ∈ chartAt a → arch n y = arch n g := by
  let f := fun x : G × G => (arch n x.1 * a⁻¹)⁻¹ * (arch n x.2 * a⁻¹)
  let q := fun x : G × G => (finite n x.1)⁻¹ * finite n x.2
  have hf : Continuous f := ((continuous_arch.comp continuous_fst).mul continuous_const).inv.mul
    ((continuous_arch.comp continuous_snd).mul continuous_const)
  have hq : Continuous q := (continuous_finite.comp continuous_fst).inv.mul
    (continuous_finite.comp continuous_snd)
  have ea : f ⁻¹' window n ∈ 𝓝 (g,g) := by
    apply hf.continuousAt
    rw [show f (g,g) = 1 from inv_mul_cancel _]
    exact near_identity n
  have ek : q ⁻¹' (integralLevelGL n : Set (FiniteGL n)) ∈ 𝓝 (g,g) := by
    apply hq.continuousAt
    rw [show q (g,g) = 1 from inv_mul_cancel _]
    exact (integralLevelGL_isOpen n).mem_nhds (integralLevelGL n).one_mem
  obtain ⟨V,hV,W,hW,inside⟩ := mem_nhds_prod_iff.mp (inter_mem ea ek)
  by_cases found : ∃ z ∈ W, z ∈ chartAt a
  · obtain ⟨z,hz,δ,v,rfl⟩ := found
    have unique : ∀ᶠ y in 𝓝 g, y ∈ chartAt a → arch n y = ratArch n δ * a := by
      filter_upwards [hV] with y hy
      rintro ⟨γ,u,rfl⟩
      obtain ⟨h₁,h₂⟩ := inside (show (ratAdele n γ * framePoint a u,
        ratAdele n δ * framePoint a v) ∈ V ×ˢ W from ⟨hy,hz⟩)
      have small : ratArch n (γ⁻¹ * δ) ∈ window n := by
        change f (_,_) ∈ window n at h₁
        simp only [f,map_mul,arch_ratAdele,frame_arch,mul_inv_cancel_right] at h₁
        rw [map_mul,map_inv]
        exact h₁
      have good : ratFinite n (γ⁻¹ * δ) ∈ integralLevelGL n := by
        change q (_,_) ∈ integralLevelGL n at h₂
        simp only [q,map_mul,finite_ratAdele,frame_finite,_root_.mul_inv_rev] at h₂
        have mem := (integralLevelGL n).mul_mem ((integralLevelGL n).mul_mem u.property h₂)
          ((integralLevelGL n).inv_mem v.property)
        rw [← mul_assoc u.val,mul_inv_cancel_left,← mul_assoc _ _ v.val,mul_inv_cancel_right] at mem
        rw [map_mul,map_inv]
        exact mem
      have eq := inv_mul_eq_one.mp (no_repeat _ good small)
      rw [map_mul,arch_ratAdele,frame_arch,eq]
    by_cases h : arch n g = ratArch n δ * a
    · rw [h]; exact unique
    have diff := (isOpen_ne_fun continuous_arch (continuous_const (y:=ratArch n δ * a))).mem_nhds h
    filter_upwards [unique,diff] with y hy ne using fun hit => (ne (hy hit)).elim
  filter_upwards [hW] with y hy using fun hit => (found ⟨y,hy,hit⟩).elim

set_option maxHeartbeats 2500000 in
theorem chart_routes (v : G → ℂ) (lev : levelRead w v) (S : Finset P) (U : Finset RealFrames) :
    ContinuousOn (fun y : G => fun u : List (HeckeConstraint n S) =>
      fun a : Route u => v (y * walk u a)) (chartFamily U) := by
  intro g hg
  let t := fun y : G => (finite n g)⁻¹ * finite n y
  have ht : Continuous t := continuous_const.mul continuous_finite
  have steady : ∀ᶠ y in 𝓝 g, ∀ a ∈ U, y ∈ chartAt a → arch n y = arch n g :=
    (eventually_all_finite U.finite_toSet).mpr (fun a _ => isolate_frame a g)
  apply ((route_continuity w v lev S g).comp ht).continuousWithinAt.congr_of_eventuallyEq_of_mem _ hg
  filter_upwards [mem_nhdsWithin_of_mem_nhds steady,self_mem_nhdsWithin] with y e hy
  obtain ⟨a,ha,h⟩ := hy
  have eq : atFinite g (t y) = y := by
    apply Foundations.NumberTheory.AbelianSurfaces.CyclicCut.joint
    · rw [atFinite,map_mul,arch_finiteEmbed,mul_one,e a ha h]
    rw [atFinite,map_mul,finite_finiteEmbed]
    exact mul_inv_cancel_left _ _
  change (fun u : List (HeckeConstraint n S) => fun a : Route u => v (y * walk u a)) =
    (fun u : List (HeckeConstraint n S) => fun a : Route u => v (atFinite g (t y) * walk u a))
  rw [eq]

theorem return_flux (hw : w ∈ S) (α : P → Fin n → ℂ)
    (law : ∀ p ∉ S, (b p).read ∈ SheetSpan.eigenspace p (value α p) n)
    (unit : ∀ p ∉ S, value α p n = 1)
    (r t : Rows) (hr : r.j = 1) (ht : t.j = n-1) (same : r.p = t.p)
    (u : List Rows) (g : G) :
    let v := placed w b c ρ
    outside r t u v g = (profile α (r::t::u) - (r.degree : ℂ) * profile α u) * v g := by
  intro v
  have ur := unramified w b c ρ r.p (fun eq => r.hp (eq ▸ hw))
  have central : v (g * centralStep n r.p) = v g := by
    let q : Rows := ⟨r.p,r.hp,r.ϖ,r.hϖ,n,NeZero.pos n,le_rfl,1⟩
    let _ := localSheetsGLFintype q.p n q.j q.hj
    have center : glHecke q.p n q.j ∈ Subgroup.center (LocalGL q.p n) :=
      central_matrix r.p n
    let _ : Subsingleton q.Sheet := central_singleton _ _ center
    let i : q.Sheet := QuotientGroup.mk (1 : glK q.p n)
    have hit : rawWord [q] v g = q.expected α * v g := by
      rw [show v = placed w b c ρ from rfl,words w b c ρ hw α law,
        profile,List.map_singleton,List.prod_singleton]
    rw [rawWord_cons,show q.expected α = 1 from unit r.p r.hp,one_mul] at hit
    have h : v (g * point q i) = v g := (Fintype.sum_subsingleton
      (fun j : q.Sheet => v (g * point q j)) i).symm.trans hit
    have mem : i.out.val ∈ maximalCompact n r.p := by rw [compact_eq]; exact i.out.property
    have eq : point q i = centralStep n r.p * matrixAt r.p i.out.val := by
      rw [point,Subgroup.mem_center_iff.mp center i.out.val,map_mul]
      rfl
    rw [eq,← mul_assoc] at h
    exact (ur _ mem _).symm.trans h
  have back (i : r.Sheet) (j : t.Sheet) (h : returnsTo r t i j) :
      rawWord u v (g * point r i * point t j) = rawWord u v g := by
    obtain ⟨k,hk⟩ := h
    have m := ur k.val (by rw [compact_eq]; exact k.property) (g * point r i * point t j)
    rw [mul_assoc g (point r i),mul_assoc g,hk,← mul_assoc g (point r i)] at m
    unfold v
    rw [words w b c ρ hw α law,words w b c ρ hw α law,← m]
    exact congrArg (profile α u * ·) central
  rw [split_return_at v r t hr ht same u g back]
  unfold v
  rw [words w b c ρ hw α law,words w b c ρ hw α law,sub_mul,mul_assoc]


def EveryColumn (α : P → Fin n → ℂ) (S : Finset P) (v : G → ℂ) : Prop :=
  ∀ (F : Finset P) (u t : List (HeckeConstraint n S)) (g : G),
    let r := width w F u
    let A := Indexed.coordinates w F u [] v g
    let B := Indexed.coordinates w F u t v g
    B - profile α t • A = 0 ∧
      ∀ (x : Set.Ico (0:ℝ) 1) (m : ℕ) (i j : Fin r),
        let p := Column.lies r x m
        ColumnMode.observed r p B (i,j) = profile α t * ColumnMode.observed r p A (i,j)

omit [NeZero n] in
theorem every_column (α : P → Fin n → ℂ) (v : G → ℂ)
    (act : ∀ t : List Rows, ∀ g, traceAt v t g = profile α t * v g) :
    EveryColumn w α S v := by
  intro F u t g r A B
  have all : B - profile α t • A = 0 := by
    funext i
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,sub_eq_zero]
    unfold A B Indexed.coordinates
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [act,act]
    exact congrArg (profile α t * ·) (one_mul _).symm
  refine ⟨all,?_⟩
  intro x m i j p
  exact ColumnMode.at_source r p A B (profile α t) i j (congrFun all i)

theorem schedule (D X : ℕ → Sequences) (van : ∀ i, ρ.L (D i) = 0) :
    Nonempty (Run D X) ∧ ∀ k b, ¬ Reverse.Relation D k b := by
  have live (k : ℕ) : Nonempty (HeckeGame.Level D X k) :=
    (playable D X k).mpr ⟨ρ,fun i => van i⟩
  refine ⟨(complete_survival.{0,0} (L := HeckeGame.Level D X)
    (forget D X)).1.existence.mpr live,?_⟩
  intro k b rel
  obtain ⟨l,h⟩ := rel
  have hsum : (∑ i : Fin (k+1), b i • D i) - (1 : Sequences) ∈ transient := by
    refine ⟨l,fun m hm => ?_⟩
    rw [Pi.sub_apply,Finset.sum_apply,Pi.one_apply,sub_eq_zero]
    exact h m hm
  have hzero := ρ.erase _ hsum
  rw [map_sub,map_sum,ρ.norm,sub_eq_zero] at hzero
  refine (one_ne_zero : (1 : ℂ) ≠ 0) ?_
  refine hzero.symm.trans (Finset.sum_eq_zero fun i _ => ?_)
  have zero : ρ.L (D i) = 0 := van i
  rw [map_smul,zero,smul_zero]


/-- Sites where the full, unprojected word trace can be read on the
original history. The prime, sheet, and numerator may all vary. -/
inductive Sampled (w : P) (n : ℕ) [NeZero n] (S : Finset P) :
    GL (Fin n) 𝔸[ℚ] → Prop where
  | root : Sampled w n S 1
  | parent (p : P) (hp : p ∉ S) :
      Sampled w n S (matrixAt p ((glHecke p n (n-1))⁻¹))
  | sheet (p : P) (hp : p ∉ S) (k : glK p n) :
      Sampled w n S (matrixAt p ((glHecke p n (n-1))⁻¹ * (k.val * glHecke p n (n-1))))
  | localSlot (p : P) (hp : p ∉ S) (x : Fin n → Fin n → LocalField p)
      (hx : ∀ i j, (natGenerator p : LocalField p) * x i j ∈ LocalInt p) :
      Sampled w n S (matrixAt p (unipotent (n-1) x))
  | realSlotAt (p : P) (hp : p ∉ S) (a : Fin n → Fin n → ℤ) (m : ℕ) (div : modulus w ∣ m) :
      Sampled w n S (unipotent (n-1) (realSlot a (m / (natGenerator p : ℝ))))

  | recut {g : GL (Fin n) 𝔸[ℚ]} (h : Sampled w n S g) (γ : GL (Fin n) ℚ)
      (z : GL (Fin n) 𝔸[ℚ]) (az : arch n z = 1) (hz : levelFour w (finite n z)) :
      Sampled w n S (ratAdele n γ * (g*z))

def Simultaneous (hw : w ∈ S) (v : G → ℂ) : Prop :=
  (∀ g : G, Sampled w n S g → ∀ u : List Rows,
    traceAt v u g = traceAt (field w c ρ) u g) ∧
  (∀ U : Finset (GL (Fin n) ℝ),
    ContinuousOn (fun g => fun u : List Rows => traceAt v u g)
      (frameOrbit U ∩ {g | Sampled w n S g})) ∧
  ∀ ys : ℕ → G, ∃! T : Shared.Tower w (Shared.full ys S) c ρ hw,
    (∀ m, IsCuspForm (stage w (T.val m).val).val ∧ (stage w (T.val m).val).val 1 = 1) ∧
    (∀ m k, m ≤ k → Shared.proj w (Shared.full ys S) c (m+1) (T.val k).val = (T.val m).val) ∧
    (∀ i, ∀ u : List Rows, ∃ l, ∀ m ≥ l, ∀ y ∈ frameOrbit (Shared.frames ys i),
      Sampled w n S y → (word u (stage w (T.val m).val)).val y = traceAt v u y) ∧
    ∀ σ : Reader, ∀ i, ∀ y ∈ frameOrbit (Shared.frames ys i), Sampled w n S y →
      ∀ u : List Rows, rawWord u (σ.field fun m => stage w (T.val m).val) y = traceAt v u y

theorem simultaneous (hw : w ∈ S) (α : P → Fin n → ℂ) (v : G → ℂ)
    (one : field w c ρ 1 = 1)
    (act : ∀ u : List Rows, ∀ g, traceAt v u g = profile α u * v g)
    (same : ∀ g : G, Sampled w n S g → ∀ u : List Rows,
      traceAt v u g = traceAt (field w c ρ) u g) : Simultaneous w c ρ hw v := by
  refine ⟨same,?_,?_⟩
  · intro U
    obtain ⟨d,_,_,table⟩ := frame_table w hw c ρ α U ∅ ∅ 0
    have hc : Continuous (fun g => fun u : List Rows => profile α u * (stage w d).val g) :=
      continuous_pi fun u => continuous_const.mul (stage w d).property.1
    apply hc.continuousOn.congr
    intro y hy
    funext u
    have e := same y hy.2 []
    rw [traceAt,traceAt,exact_filter,exact_filter] at e
    have eq : v y = field w c ρ y := e
    exact (act u y).trans (congrArg (profile α u * ·) (eq.trans (table y hy.1).1.symm))
  intro ys
  let W := Shared.full ys S
  obtain ⟨_,⟨T⟩⟩ := Shared.survives w W c ρ hw
  refine ⟨T,⟨fun m => Shared.cusp_stage w W c ρ hw T m one,
    fun _ _ le => Shared.compatible w W c ρ hw T le,?_,?_⟩,?_⟩
  · intro i u
    obtain ⟨l,h⟩ := Shared.all_words w ys c ρ hw T i u
    refine ⟨l,fun m hm y hy hit => ?_⟩
    rw [same y hit,traceAt,exact_filter]
    exact h m hm y hy
  · intro σ i y hy hit u
    rw [same y hit,traceAt,exact_filter]
    exact Shared.reread w ys c ρ hw T σ i y hy u
  intro t _
  exact (Shared.unique w W c ρ hw).unique (Shared.canonical w W c ρ hw t)
    (Shared.canonical w W c ρ hw T)

def Resolved (α : P → Fin n → ℂ) (hw : w ∈ S) : Prop :=
    ∃ B : (p : P) → SheetSpan.Kernel p n, let v := placed w B c ρ
      v 1 = 1 ∧ IsCuspidal v ∧
      (∀ γ g, v (ratAdele n γ * g) = v g) ∧
      (∀ g, Continuous (fun t : FiniteGL n => v (atFinite g t))) ∧
      (∀ g, (∀ p ≠ w, projGLAt n p (frame g) ∈ glK p n) → v g = field w c ρ g) ∧
      Simultaneous w c ρ hw v ∧
      Matches w S v (field w c ρ) ∧
      (∀ u : List Rows, Matches w S (traceAt v u) (traceAt (field w c ρ) u)) ∧
      (∀ g : G, Continuous (fun k : FiniteGL n => fun u : List Rows =>
        fun a : Route u => v (atFinite g k * walk u a))) ∧
      (∀ U : Finset RealFrames, ContinuousOn (fun y : G => fun u : List Rows =>
        fun a : Route u => v (y * walk u a)) (chartFamily U)) ∧
      (∀ p ∉ S, HasSatake p v (α p)) ∧
      (∀ r : Rows, ∀ g, rowValue α v r g = 0) ∧
      (∀ u : List Rows, ∀ g, traceAt v u g = profile α u * v g) ∧
      EveryColumn w α S v ∧
      (∀ m, EveryColumn w α S (placedStage w B c m)) ∧
      (∀ m, ∀ r : Rows, ∀ g, rowValue α (placedStage w B c m) r g = 0) ∧
      (∀ (q : ℕ → Rows) (z : ℕ → G),
        let D := fun i m => rowValue α (placedStage w B c m) (q i) (z i)
        let X := fun i m => placedStage w B c m (z i)
        Nonempty (Run D X) ∧ ∀ k b, ¬ Reverse.Relation D k b) ∧
      (∀ r t : Rows, r.j = 1 → t.j = n-1 → r.p = t.p → ∀ u : List Rows, ∀ g,
        outside r t u v g = (profile α (r::t::u) - (r.degree : ℂ) * profile α u) * v g) ∧
      (∀ u : List Rows, traceAt v u 1 = traceAt (field w c ρ) u 1) ∧
      (∀ r t : Rows, r.j = 1 → t.j = n-1 → r.p = t.p → ∀ u : List Rows,
        outside r t u v 1 = outside r t u (field w c ρ) 1)

theorem all_residuals (hw : w ∈ S) (hn : 1 < n) (α : P → Fin n → ℂ)
    (reached : ∀ g : G, Reached w ∅ S g → ∀ u : List Rows,
      rawWord u (field w c ρ) g = profile α u * field w c ρ g)
    (one : field w c ρ 1 = 1)
    (top : ∀ r : Rows, r.j = n → ∀ g, equation (field w c ρ) α r g) :
    Resolved w c ρ α hw := by
  obtain ⟨unit,B,both⟩ := parameters w c ρ hw hn α reached one top
  have root := reached 1 (Balanced.normal_reached w Balanced.initial)
  have law := fun p hp => (both p hp).1
  have act (u : List Rows) (g : G) : traceAt (placed w B c ρ) u g =
      profile α u * placed w B c ρ g := by
    rw [traceAt,exact_filter]
    exact words w B c ρ hw α law u g
  have stageAct (m : ℕ) (u : List Rows) (g : G) :
      traceAt (placedStage w B c m) u g = profile α u * placedStage w B c m g := by
    have const : placed w B (fun _ => c m) ρ = placedStage w B c m := by
      funext y
      exact ρ.constant _
    rw [← const,traceAt,exact_filter]
    exact words w B (fun _ => c m) ρ hw α law u g
  have rows (m : ℕ) (r : Rows) (g : G) : rowValue α (placedStage w B c m) r g = 0 := by
    rw [rowValue,stageAct m,profile,List.map_singleton,List.prod_singleton,sub_self]
  have atOne : placed w B c ρ 1 = field w c ρ 1 :=
    aligned w B c ρ 1 (fun p _ => by rw [root_frame,map_one]; exact (glK p n).one_mem)
  have mw := match_words w B c ρ hw hn α reached act (atOne.trans one) (fun p hp => (both p hp).2)
  have same (g : G) (hit : Sampled w n S g) (u : List Rows) :
      traceAt (placed w B c ρ) u g = traceAt (field w c ρ) u g := by
    induction hit with
    | root =>
      rw [act,atOne,traceAt,exact_filter,root]
    | parent p hp =>
      rw [act,local_read w B c ρ p (fun e => hp (e ▸ hw)),atOne,one,mul_one,
        (both p hp).2.1,traceAt,exact_filter]
      exact (reached _ (SheetSpan.parent w p hp hn).1 u).symm
    | sheet p hp k => exact (mw u).1 p hp k
    | localSlot p hp x hx => exact (mw u).2.1 p hp x hx
    | realSlotAt p hp a m div => exact (mw u).2.2 p hp a m div
    | @recut y _ γ z az hz ih =>
      have left : ∀ γ g, field w c ρ (ratAdele n γ * g) = field w c ρ g := ρ.left _
      rw [trace_left u _ (placed_left w B c ρ),trace_left u _ left,field_level w c ρ hw u z az hz,
        act,placed_level w B c ρ z az hz]
      exact (act u y).symm.trans ih
  refine ⟨B,atOne.trans one,cusp_of_finite w (placed_cancel w B c ρ),placed_left w B c ρ,
    finite_cont_of_level w _ (placed_level w B c ρ),aligned w B c ρ,
    simultaneous w c ρ hw α _ one act same,
    match_read w B c ρ hw (atOne.trans one) (fun p hp => (both p hp).2),
    mw,
    route_continuity w _ (placed_level w B c ρ) S,chart_routes w _ (placed_level w B c ρ) S,?_,?_,act,
    every_column w α _ act,fun m => every_column w α _ (stageAct m),rows,?_,
    return_flux w B c ρ hw α law unit,?_,?_⟩
  · intro p hp
    refine ⟨unramified w B c ρ p (fun eq => hp (eq ▸ hw)),?_⟩
    intro π hπ j lo hi g
    exact equations w B c ρ hw α law ⟨p,hp,π,hπ,j,lo,hi,g⟩ g
  · intro r g
    rw [rowValue,act,profile,List.map_singleton,List.prod_singleton,sub_self]
  · intro q z D X
    apply schedule ρ D X
    intro i
    have vanish : D i = 0 := funext fun m => rows m (q i) (z i)
    rw [vanish,map_zero]
  · intro u
    rw [act,atOne,traceAt,exact_filter,root]
  intro r t hr ht same u
  have old := split_return w hw c ρ r t hr ht same u 1
  rw [return_flux w B c ρ hw α law unit r t hr ht same u 1,atOne]
  refine Eq.trans ?_ old.symm
  change _ = rawWord (r::t::u) (field w c ρ) 1 - (r.degree : ℂ) * rawWord u (field w c ρ) 1
  rw [root,root,sub_mul,mul_assoc]

/-- Shared selection at every adelic argument. Finite supports are chosen
from actual passing rows, and can cross the boundaries between words. -/
theorem shared_selection (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (c : ℕ → Sites n) (ρ : Reader),
      let f := field w c ρ
      let V := allRows (S:=S) w α c
      let proj := (paid V ρ).mkQ
      JointRows w ∅ α c S ∧ f 1 = 1 ∧ IsCuspidal f ∧
      (∀ γ x, f (ratAdele n γ * x) = f x) ∧
      (∀ p ∉ S, IsUnramified p f) ∧
      (∀ x, Continuous (fun k : FiniteGL n => f (atFinite x k))) ∧
      (∀ x : Balanced.SitesWon w n S, ∀ q : Rows, CyclicCut.equation f α q x.val) ∧
      (∀ q : Rows, q.j = n → ∀ x : G, CyclicCut.equation f α q x) ∧
      (∀ seq : ℕ → Rows,
          CompleteSurvival.{0,0} (L := Balanced.Level seq) (Balanced.drop seq) ∧ Nonempty (Balanced.History seq) ∧
          ∀ m, ∀ l : Balanced.Level seq m, ∃ b : Balanced.History seq, b.val m = l ∧
            ∀ k, (∃ s : (seq k).Sheet,
                (b.val (k+1)).val = (⟨seq k,s⟩ : Addr)::(b.val k).val) ∧
              (∀ q : Rows, CyclicCut.equation f α q (endAtPath (b.val k).val)) ∧
              ∀ v : List Rows, rawWord v f (endAtPath (b.val k).val) =
                profile α v * f (endAtPath (b.val k).val)) ∧
        (∀ u : List Rows, ∃ a : Route u,
          let r := width w ∅ u
          let i := Occupation.Census.phase w ∅ u a
          Module.finrank ℂ (LinearMap.ker (Balanced.atSheet r i)) = r - 2 ∧
          (∀ d : Route u, Occupation.Census.phase w ∅ u d = i →
            ∀ q : Rows, CyclicCut.equation f α q (walk u d)) ∧
          ∀ q : Rows,
            let A := Indexed.coordinates w ∅ u [] f 1
            let B := Indexed.coordinates w ∅ u [q] f 1
            ∃ h : B - q.expected α • A ∈ Rigidity.totals r,
              (⟨B - q.expected α • A,h⟩ : Rigidity.totals r) ∈ LinearMap.ker (Balanced.atSheet r i) ∧
              ∀ (x : Set.Ico (0:ℝ) 1) (m : ℕ) (label : Fin r),
                let p := Column.lies r x m
                ColumnMode.observed r p B (i,label) =
                  q.expected α * ColumnMode.observed r p A (i,label)) ∧
      Resolved w c ρ α hw ∧
      proj mark ≠ 0 ∧
      (∀ i : Rows × G, proj (transient.mkQ (V i)) = rowValue α f i.1 i.2 • proj mark) ∧
      (∀ i : Rows × G, ∃ T : Finset (Rows × G),
        (∀ j ∈ T, CyclicCut.equation f α j.1 j.2) ∧
          ∀ σ : Reader, (∀ j ∈ T, CyclicCut.equation (field w c σ) α j.1 j.2) →
            rowValue α (field w c σ) i.1 i.2 = rowValue α f i.1 i.2) ∧
      (∀ σ : Reader, (∀ (q : Rows) x, CyclicCut.equation f α q x →
        CyclicCut.equation (field w c σ) α q x) →
        ∀ (q : Rows) x, CyclicCut.equation (field w c σ) α q x ↔ CyclicCut.equation f α q x) ∧
      (∀ (U : Finset (GL (Fin n) ℝ)) (W : Finset (List Rows)) (Q : Finset Rows)
        (start : ℕ), ∃ d : Sites n,
          (∃ a : {m : ℕ // start ≤ m} →₀ ℂ, d = a.sum fun m b => b • c m.val) ∧
          IsCuspForm (stage w d).val ∧ (stage w d).val 1 = 1 ∧
          ∀ y ∈ frameOrbit U, (stage w d).val y = f y ∧
          (∀ u ∈ W, ∀ b : Route u, (stage w d).val (y * walk u b) = f (y * walk u b)) ∧
          ∀ q ∈ Q, rowValue α (stage w d).val q y = rowValue α f q y ∧
            ∀ b : Route [q], (stage w d).val (y * walk [q] b) = f (y * walk [q] b)) ∧
      (∀ (q : ℕ → Rows) (z : ℕ → G), (∀ i, CyclicCut.equation f α (q i) (z i)) →
        let D := checks w α c q z
        let X := samples w c z
        Nonempty (Run D X) ∧
        (∀ t : Run D X, ∃ σ : Reader, (∀ i, CyclicCut.equation (field w c σ) α (q i) (z i)) ∧
          ∀ k (i : Fin k), (t.val k).val i = true ↔ σ.L (X i) = 0) ∧
        (∀ k b, ¬ Reverse.Relation D k b) ∧
        (∀ k, ∃ l, ∀ m ≥ l, ∀ i : Fin k, Reached w ∅ S (z i) ∨ (q i).j = n → D i m = 0) ∧
        ∀ k, ∀ start, ∃ d : Sites n,
          (∃ a : {m : ℕ // start ≤ m} →₀ ℂ, d = a.sum fun m b => b • c m.val) ∧
          IsCuspForm (stage w d).val ∧ (stage w d).val 1 = 1 ∧
          ∀ i : Fin k, CyclicCut.equation (stage w d).val α (q i) (z i)) := by
  obtain ⟨α,c,joint,norm,laws⟩ := Balanced.anchored_history w hw hn
  let V := allRows (S:=S) w α c
  obtain ⟨ρ,select⟩ := choose_reader V
  refine ⟨α,c,ρ,?_⟩
  intro f _ proj
  obtain ⟨one,cusp,left,ur,ct,pass,reached,threads,word⟩ := laws ρ
  have iffAt (σ : Reader) (i : Rows × G) :
      CyclicCut.equation (field w c σ) α i.1 i.2 ↔ σ.L (V i) = 0 :=
    at_reader w hw α c _ _ σ
  refine ⟨joint,one,cusp,left,ur,ct,
    fun x q => pass q _ (Or.inl (Balanced.settled w x)),
    fun q h x => pass q x (Or.inr h),threads,word,
    all_residuals w c ρ hw hn α reached one (fun r hr g => pass r g (Or.inr hr)),mark_survives V ρ,?_,?_,?_,?_,?_⟩
  · intro i
    have h := LinearMap.mem_ker.mp (show transient.mkQ (V i) - ρ.L (V i) • mark ∈
        LinearMap.ker proj from by unfold proj; rw [Submodule.ker_mkQ]; exact select i)
    rw [map_sub,map_smul,sub_eq_zero] at h
    have eq : rowValue α f i.1 i.2 = ρ.L (V i) := row_read w α c ρ i
    rw [eq]
    exact h
  · intro i
    obtain ⟨T,win,keep⟩ := finite_read V ρ select i
    refine ⟨T,fun j hj => (iffAt ρ j).mpr (win j hj),?_⟩
    intro σ holds
    exact (row_read w α c σ i).trans
      ((keep σ (fun j hj => (iffAt σ j).mp (holds j hj))).trans (row_read w α c ρ i).symm)
  · intro σ sub q x
    have eq := unique_read V ρ σ select (fun i h => (iffAt σ i).mp
      (sub _ _ ((iffAt ρ i).mpr h))) (q,x)
    exact (iffAt σ (q,x)).trans ((iff_of_eq (congrArg (· = 0) eq)).trans (iffAt ρ (q,x)).symm)
  · intro U W Q start
    obtain ⟨d,coef,atOne,table⟩ := frame_table w hw c ρ α U
      (W ∪ Q.image (fun r => [r])) Q start
    have e : (stage w d).val 1 = 1 := atOne.trans one
    obtain ⟨ctd,bd,leftd,cd⟩ := (stage w d).property
    refine ⟨d,coef,⟨fun h => one_ne_zero (e.symm.trans (congrFun h 1)),ctd,bd,leftd,cd⟩,e,?_⟩
    intro y hy
    obtain ⟨base,words,raw⟩ := table y hy
    refine ⟨base,fun u hu => (words u (Finset.mem_union_left _ hu)).1,?_⟩
    intro q hq
    refine ⟨?_,(words [q] (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))).1⟩
    rw [rowValue,trace_stage]
    exact raw q hq
  intro q z hits D X
  obtain ⟨⟨thread⟩,no⟩ := schedule ρ D X (fun i => (iffAt ρ (q i,z i)).mp (hits i))
  refine ⟨⟨thread⟩,?_,no,?_,?_⟩
  · intro t
    obtain ⟨σ,ok,read⟩ := realize D X t
    exact ⟨σ,fun i => (iffAt σ (q i,z i)).mpr (ok i),read⟩
  · intro k
    obtain ⟨l,ok⟩ := InvariantMove.available (InvariantMove.prefixRows D k)
    refine ⟨l,fun m hm i hi => ok m hm _ (InvariantMove.coordinate _ i) ?_⟩
    apply (reader_separation _).mp
    intro σ
    obtain ⟨_,_,_,_,_,holds,_⟩ := laws σ
    exact (iffAt σ (q i,z i)).mp (holds _ _ hi)
  intro k start
  let s := thread.val k
  obtain ⟨_,d,coeff,cu,atOne,good⟩ := prefix_field w α c q z hw norm k s start
  exact ⟨d,coeff,cu,atOne,fun i => (good i).2.1⟩

#print axioms all_residuals
#print axioms choose_reader
#print axioms finite_read
#print axioms shared_selection
end CrossColumns
end Singular
end Reverse
end HeckeGame
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace CrossColumnAudit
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
  let root := ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.shared_selection
  let names := ((visit env root).run {}).2.toList
  for target in [``Shared.all_words,``Shared.reread,``Shared.unique,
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
end CrossColumnAudit
