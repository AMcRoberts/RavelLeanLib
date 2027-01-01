import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicCancellation

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S

omit [NeZero n] in
theorem sheets_weaken {U : Finset LocalHecke.Prime} (inc : S ⊆ U)
    (f : G → ℂ) (h : SameSheets S f) : SameSheets U f := by
  let row (r : HeckeConstraint n U) : Rows :=
    ⟨r.p,fun hp => r.hp (inc hp),r.ϖ,r.hϖ,r.j,r.lo,r.hj,r.g⟩
  let addr (a : Address n U) : Addr := ⟨row a.1,a.2⟩
  let step (a : CentralStep n U) : CentralStep n S := ⟨row a.val,a.property⟩
  have sub : goodMoves n U ≤ goodMoves n S := by
    apply Subgroup.closure_mono
    rintro _ ⟨p,hp,k,hk,rfl⟩
    exact ⟨p,fun z => hp (inc z),k,hk,rfl⟩
  have point_eq (x : List (Address n U)) : endAtPath (x.map addr) = endAtPath x := by
    induction x with
    | nil => rfl
    | cons a l ih => rw [List.map_cons,endAtPath,endAtPath,ih]; rfl
  have tr (x : List (Address n U)) (g : G) (live : track x g) : track (x.map addr) g := by
    obtain ⟨a,u,e⟩ := live
    refine ⟨a.map step,⟨_,sub u.property⟩,?_⟩
    rw [point_eq,e,travel,travel,List.map_map]
    rfl
  intro r x s t nd g b hg hb
  have eq : primes (x.map addr) = primes x := by rw [primes,primes,List.map_map]; rfl
  exact h (row r) (x.map addr) s t (by rw [eq]; exact nd) g b
    (tr (⟨r,s⟩::x) g hg) (tr (⟨r,t⟩::x) b hb)

theorem fresh_contrast (hn : 1 < n) (f : G → ℂ)
    (h : SameSheets S (f - (source w n).val)) (T : Finset LocalHecke.Prime) :
    ¬ SameSheets T f := by
  intro flat
  have d := sheets_weaken (Finset.subset_union_left (s₁:=S) (s₂:=T)) _ h
  have v := sheets_weaken (Finset.subset_union_right (s₁:=S) (s₂:=T)) _ flat
  have same : SameSheets (S ∪ T) (source w n).val := by
    intro r x s t nd g b hg hb
    have e := d r x s t nd g b hg hb
    rw [Pi.sub_apply,Pi.sub_apply,v r x s t nd g b hg hb] at e
    exact sub_right_inj.mp e
  obtain ⟨co,_,left,z⟩ := (source w n).property
  exact cusp_test hn _ same left (source_one w) co z

variable (c : ℕ → Sites n) (ρ : Reader)

theorem read_contrast (hw : w ∈ S) :
    SameSheets S (ρ.field (fun m => corrected w S m (c m)) - (source w n).val) := by
  intro r x s t nd g h hg hh
  obtain ⟨i,hi⟩ := active_cut (ancestor (⟨r,s⟩::x))
  rw [Pi.sub_apply,Pi.sub_apply,Reader.field,Reader.field,
    ← ρ.constant ((source w n).val g),← ρ.constant ((source w n).val h),← map_sub,← map_sub]
  apply ρ.agrees i
  intro m hm
  have a := corrected_track w hw m (c m) (⟨r,s⟩::x) nd (hi m hm _ rfl) g hg
  have b := corrected_track w hw m (c m) (⟨r,t⟩::x) nd (hi m hm _ rfl) h hh
  exact a.trans b.symm

open PointCounts.HeckeCoincidence

/- Every incoming pair releases at positive depth. The scalar reading
uses precisely its strict child exits, even for unequal incoming indices. -/
omit [NeZero n] in
theorem admitted_reading (r : Rows) (k : ℕ) (b : Fin r.degree × Fin r.degree)
    (v : r.Sheet → ℂ) :
    PointCounts.HeckeCoincidence.admitted r.degree_pos (k+1) b ∧
    (admittedSum r v =
      let _ := localSheetsGLFintype r.p n r.j r.hj
      ∑ e ∈ exits r.degree_pos b, v ((Fintype.equivFin r.Sheet).symm e.1)) := by
  let _ := localSheetsGLFintype r.p n r.j r.hj
  constructor
  · intro h
    rw [PointCounts.HeckeCoincidence.support]
    exact Finset.mem_univ _
  · rw [admittedSum_indexed]
    exact (strict_sum r.degree_pos b
      (fun e => v ((Fintype.equivFin r.Sheet).symm e.1))).symm

def rawWord (rs : List Rows) (f : G → ℂ) : G → ℂ :=
  match rs with
  | [] => f
  | r :: ts =>
    fun g => admittedSum r fun i => rawWord ts f (g * point r i)

omit [NeZero n] in
theorem rawWord_cons (r : Rows) (ts : List Rows) (f : G → ℂ) :
    rawWord (r :: ts) f =
    let _ := localSheetsGLFintype r.p n r.j r.hj
    fun g => ∑ i : r.Sheet, rawWord ts f (g * point r i) := by
  let _ := localSheetsGLFintype r.p n r.j r.hj
  funext g
  rw [rawWord]
  dsimp only
  rw [admittedSum_indexed]
  exact (Fintype.equivFin r.Sheet).symm.sum_comp (fun i => rawWord ts f (g * point r i))

omit [NeZero n] in
theorem read_word (φ : ℕ → space n) (rs : List Rows) (g : G) :
    rawWord rs (ρ.field φ) g = ρ.L (fun m => (word rs (φ m)).val g) := by
  induction rs generalizing g with
  | nil => rfl
  | cons r rs ih =>
    let _ := localSheetsGLFintype r.p n r.j r.hj
    let F (s : r.Sheet) := fun m => (word rs (φ m)).val (g * point r s)
    rw [rawWord_cons]
    simp_rw [ih]
    change (∑ s : r.Sheet, ρ.L (F s)) = _
    rw [← map_sum]
    apply congrArg ρ.L
    funext m
    rw [Finset.sum_apply,word,LinearMap.comp_apply,read_sheets]
    rfl


theorem corrected_field (hw : w ∈ S) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (f : G → ℂ),
      (∃ (d : ℕ → Sites n) (reader : Reader), f = reader.field (fun m => corrected w S m (d m))) ∧
      f 1 = 1 ∧ FiniteCancellation w f ∧ IsCuspidal f ∧ (∀ γ g, f (ratAdele n γ * g) = f g) ∧
      (∀ p ∉ S, IsUnramified p f) ∧
      (∀ r : Rows, r.j = n → ∀ g, equation f α r g) ∧
      (∀ rs : List Rows, rawWord rs f 1 = profile α rs) ∧
      (∀ r : Rows, ∀ γ : GL (Fin n) ℚ, ∀ u : goodMoves n S, ∀ a : Steps,
        equation f α r (ratAdele n γ * (travel a)⁻¹ * u.val)) ∧
      (1 < n → ∀ T : Finset LocalHecke.Prime, ¬ SameSheets T f) ∧
      ∀ x : List Addr, (primes x).Nodup → ∀ g : G, track x g →
        f g = (source w n).val g + (profile α (ancestor x) -
          (word (ancestor x) (source w n)).val 1) / volume x := by
  obtain ⟨α,c,top,live,read⟩ := correction_survival (n:=n) w hw
  obtain ⟨ρ⟩ := reader_exists
  let φ := fun m => corrected w S m (c m)
  let f := ρ.field φ
  have ur (p : LocalHecke.Prime) (hp : p ∉ S) (m : ℕ) :
      IsUnramified p (φ m).val := corrected_good w hw m _ p hp
  have cent (m : ℕ) : (⟨φ m,fun p hp => ur p hp m⟩ : spherical n S) ∈ centralSpace n S :=
    corrected_central w m (c m)
  have one : f 1 = 1 := (ρ.agrees (x:=fun m => (φ m).val 1) (y:=fun _ => 1)
    0 (fun m _ => (live m).2)).trans (ρ.constant 1)
  refine ⟨α,f,⟨c,ρ,rfl⟩,one,corrected_cancellation w c ρ,corrected_cuspidal w c ρ,ρ.left φ,
    fun p hp => ρ.unramified φ p (ur p hp),?_,?_,?_,?_,?_⟩
  · intro r hr g
    refine ρ.apply_equation φ α r g (ur _ r.hp) 0 (fun m _ => ?_)
    have u := ur _ r.hp m
    rw [equation,as_sum _ _ u,central_action r hr _ u,top r hr,one_mul]
    exact corrected_central w _ _ _ _
  · intro rs
    obtain ⟨k,hk⟩ := read rs
    unfold f
    rw [read_word]
    exact (ρ.agrees (y:=fun _ => profile α rs) k hk).trans (ρ.constant _)
  · intro r γ u a
    obtain ⟨k,hk⟩ := read [r]
    refine ρ.apply_equation φ α r _ (ur _ r.hp) k (fun m hm => ?_)
    have stay (rs : List Rows) :
        (word rs (φ m)).val (ratAdele n γ * (travel a)⁻¹ * u.val) =
        (word rs (φ m)).val 1 := by
      rw [same_value _ (homogeneous_word _ (fun p hp => ur p hp m) rs)]
      have e := fixed_read _ (cent m) a rs 1
      rwa [one_mul] at e
    rw [equation,as_sum _ _ (ur _ r.hp m)]
    exact (stay [r]).trans ((hk m hm).trans
      (congrArg (r.expected α * ·) ((stay []).trans (live m).2).symm))
  · intro hn T
    exact fresh_contrast w hn _ (read_contrast w c ρ hw) T
  intro x nd g hg
  obtain ⟨i,hi⟩ := active_cut (ancestor x)
  obtain ⟨j,hj⟩ := read (ancestor x)
  let z := (source w n).val g + (profile α (ancestor x) -
    (word (ancestor x) (source w n)).val 1) / volume x
  refine (ρ.agrees (x:=fun m => (φ m).val g) (y:=fun _ => z) (max i j)
    (fun m hm => ?_)).trans (ρ.constant _)
  obtain ⟨mi,mj⟩ := max_le_iff.mp hm
  have h := corrected_track w hw m (c m) x nd (hi m mi x rfl) g hg
  rw [← corrected_total w hw,hj m mj] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

#print axioms corrected_field
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
