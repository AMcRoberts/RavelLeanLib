import Implementation.Substitutions.SourceSolenoidCoordinates

/-! Indexed geometric configurations of the actual Parry substitution.
The index marks a seed tile; it is not a phase coordinate. Translation moves
physical endpoints, not substitution levels or symbolic shift time. -/
namespace Implementation.Substitutions.SourceCoordinates
open Foundations Foundations.WordSubstitution Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable

def legalWord (p : ParrySourceParam) (w : List (Fin p.scan.N)) : Prop :=
  ∃ d b, w.IsInfix (substituteIterate
    (derivedSubstitution (parrySchema.at () ()) p) d b)

/-- A labelled, ordered partition of the real line by legal Parry tiles.
Half-open ownership selects a tile at a shared endpoint without asserting
that a solenoid phase selects a unique configuration. -/
structure TilingConfiguration (p : ParrySourceParam) where
  label : ℤ → Fin p.scan.N
  endpoint : ℤ → ℝ
  increasing : StrictMono endpoint
  length_eq : ∀ i, endpoint (i+1) = endpoint i + tileLength p (label i)
  covers : ∀ x, ∃ i, endpoint i ≤ x ∧ x < endpoint (i+1)
  legal : ∀ i n, legalWord p ((List.range n).map fun j => label (i + (j : ℤ)))

noncomputable def translateConfiguration (p : ParrySourceParam) (t : ℝ)
    (C : TilingConfiguration p) : TilingConfiguration p where
  label := C.label
  endpoint i := C.endpoint i + t
  increasing := by intro i j hij; simpa [add_comm] using add_lt_add_right (C.increasing hij) t
  length_eq := by intro i; rw [C.length_eq]; ring
  covers := by
    intro x
    obtain ⟨i,hi,hj⟩ := C.covers (x-t)
    exact ⟨i,by linarith,by linarith⟩
  legal := C.legal

@[ext] theorem TilingConfiguration.ext {p : ParrySourceParam}
    {C D : TilingConfiguration p} (hl : C.label = D.label)
    (he : C.endpoint = D.endpoint) : C = D := by
  cases C; cases D; cases hl; cases he; rfl

instance configurationTopology (p : ParrySourceParam) : TopologicalSpace (TilingConfiguration p) :=
  TopologicalSpace.induced (fun C => (C.label,C.endpoint)) inferInstance

theorem translateConfiguration_continuous (p : ParrySourceParam) (t : ℝ) :
    Continuous (translateConfiguration p t) := by
  apply continuous_induced_rng.mpr
  have hc : Continuous (fun C : TilingConfiguration p => (C.label,C.endpoint)) :=
    continuous_induced_dom
  have hl := continuous_fst.comp hc
  have he := continuous_snd.comp hc
  change Continuous (fun C : TilingConfiguration p =>
    (C.label,fun i => C.endpoint i+t))
  exact hl.prodMk (continuous_pi fun i => ((continuous_apply i).comp he).add continuous_const)

noncomputable def tilingFlow (p : ParrySourceParam) : RealFlow (TilingConfiguration p) where
  act := translateConfiguration p
  zero_act := by intro C; apply TilingConfiguration.ext; rfl; funext i; simp [translateConfiguration]
  add_act := by
    intro s t C
    apply TilingConfiguration.ext
    · rfl
    · funext i; simp only [translateConfiguration]; ring

def tileSet (p : ParrySourceParam) (C : TilingConfiguration p) :
    Set (ℝ × Fin p.scan.N) := Set.range fun i => (C.endpoint i,C.label i)

def configurationSetoid (p : ParrySourceParam) : Setoid (TilingConfiguration p) where
  r C D := tileSet p C = tileSet p D
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h g => h.trans g⟩

/-- Actual unindexed physical configurations. Keeping an integer-marked tile
as part of the dynamical state would introduce a spurious marking coordinate;
the seed retains its mark, but the flow acts on this quotient. -/
def PhysicalTiling (p : ParrySourceParam) := Quotient (configurationSetoid p)

instance physicalTilingTopology (p : ParrySourceParam) : TopologicalSpace (PhysicalTiling p) :=
  inferInstanceAs (TopologicalSpace (Quotient (configurationSetoid p)))

theorem tileSet_translate (p : ParrySourceParam) (C : TilingConfiguration p) (t : ℝ) :
    tileSet p (translateConfiguration p t C) =
      (fun x : ℝ × Fin p.scan.N => (x.1+t,x.2)) '' tileSet p C := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(C.endpoint i,C.label i),⟨i,rfl⟩,rfl⟩
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

noncomputable def physicalTranslate (p : ParrySourceParam) (t : ℝ) :
    PhysicalTiling p → PhysicalTiling p :=
  Quotient.map (translateConfiguration p t) (by
    intro C D h
    change tileSet p (translateConfiguration p t C) = tileSet p (translateConfiguration p t D)
    rw [tileSet_translate,tileSet_translate]
    exact congrArg _ h)

theorem physicalTranslate_continuous (p : ParrySourceParam) (t : ℝ) :
    Continuous (physicalTranslate p t) := by
  apply continuous_quot_map _ (translateConfiguration_continuous p t)
  intro C D h
  change tileSet p (translateConfiguration p t C) = tileSet p (translateConfiguration p t D)
  rw [tileSet_translate,tileSet_translate]
  exact congrArg _ h

noncomputable def physicalTilingFlow (p : ParrySourceParam) : RealFlow (PhysicalTiling p) where
  act := physicalTranslate p
  zero_act := by
    intro x
    induction x using Quotient.inductionOn with
    | h C =>
      change Quotient.mk _ ((tilingFlow p).act 0 C) = Quotient.mk _ C
      rw [(tilingFlow p).zero_act]
  add_act := by
    intro s t x
    induction x using Quotient.inductionOn with
    | h C =>
      change Quotient.mk _ ((tilingFlow p).act (s+t) C) =
        Quotient.mk _ ((tilingFlow p).act s ((tilingFlow p).act t C))
      rw [(tilingFlow p).add_act]

/-- A window queries actual tiles of the selected universe, including tiles
meeting the window endpoints. -/
def windowTiles (p : ParrySourceParam) (C : TilingConfiguration p) (lo hi : ℝ) : Set ℤ :=
  {i | C.endpoint i < hi ∧ lo < C.endpoint (i+1)}

theorem window_translate (p : ParrySourceParam) (C : TilingConfiguration p)
    (lo hi t : ℝ) :
    windowTiles p (translateConfiguration p t C) (lo+t) (hi+t) = windowTiles p C lo hi := by
  ext i
  simp [windowTiles,translateConfiguration]

theorem windowTiles_finite (p : ParrySourceParam) (C : TilingConfiguration p)
    (lo hi : ℝ) : (windowTiles p C lo hi).Finite := by
  obtain ⟨a,ha,-⟩ := C.covers lo
  obtain ⟨b,-,hb⟩ := C.covers hi
  apply (Set.finite_Icc a b).subset
  intro i hiw
  change C.endpoint i < hi ∧ lo < C.endpoint (i+1) at hiw
  constructor
  · by_contra h
    have hia : i+1 ≤ a := by omega
    have hmono := C.increasing.monotone hia
    linarith
  · by_contra h
    have hbi : b+1 ≤ i := by omega
    have hmono := C.increasing.monotone hbi
    linarith

theorem owningTile_unique (p : ParrySourceParam) (C : TilingConfiguration p)
    (x : ℝ) {i j : ℤ}
    (hi : C.endpoint i ≤ x ∧ x < C.endpoint (i+1))
    (hj : C.endpoint j ≤ x ∧ x < C.endpoint (j+1)) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have hle : i+1 ≤ j := by omega
    have h := C.increasing.monotone hle
    linarith
  · exact hij
  · have hle : j+1 ≤ i := by omega
    have h := C.increasing.monotone hle
    linarith

/-- The seed is a configuration together with its marked tile. A phase-only
seed is a different interface and needs a proved lift/address correspondence. -/
structure UniverseSeed (p : ParrySourceParam) where
  configuration : TilingConfiguration p
  anchor : ℤ

noncomputable def anchoredConfiguration (p : ParrySourceParam) (s : UniverseSeed p) :=
  translateConfiguration p (-s.configuration.endpoint s.anchor) s.configuration

theorem anchor_at_zero (p : ParrySourceParam) (s : UniverseSeed p) :
    (anchoredConfiguration p s).endpoint s.anchor = 0 := by
  simp [anchoredConfiguration,translateConfiguration]

def seedPhysicalConfiguration (p : ParrySourceParam) (s : UniverseSeed p) : PhysicalTiling p :=
  Quotient.mk _ s.configuration

theorem physical_seed_translation (p : ParrySourceParam) (s : UniverseSeed p) (t : ℝ) :
    (physicalTilingFlow p).act t (seedPhysicalConfiguration p s) =
      Quotient.mk _ (translateConfiguration p t s.configuration) := rfl

end Implementation.Substitutions.SourceCoordinates
