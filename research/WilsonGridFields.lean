import research.WilsonExitTotals

/-! Every retained grid of a finite prefix acts on the same sample space.
The vacuum uses the common prior. A single density operator supplies the
change of Wilson law, while each local field carries one central mesh factor. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection
open Foundations.Logic.Survival WilsonSlots
open Foundations.NumberTheory.AbelianSurfaces Scalar Scalar.Betti Scalar.ArithmeticDiagram ATG
open Foundations.Substitutions.WilsonTick CloverNative Bands Bands.Wordwise
open _root_.YangMills
open scoped Classical InnerProductSpace
noncomputable section

namespace GridFields
abbrev H (n : ℕ) := EuclideanSpace ℂ (Fin n)
variable {n d : ℕ}

def column (z : Fin n → ℂ) : Module.End ℂ (H n) where
  toFun x := WithLp.toLp 2 (fun i => z i * x i)
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' c x := by ext i; exact mul_left_comm _ _ _

theorem apply_column (z : Fin n → ℂ) (x : H n) (i : Fin n) :
    column z x i = z i * x i := rfl

theorem commute (z w : Fin n → ℂ) : Commute (column z) (column w) := by
  change column z * column w = column w * column z
  ext x i
  exact mul_left_comm (z i) (w i) (x i)

theorem adjoint (z : Fin n → ℂ) (x y : H n) :
    ⟪column z x,y⟫_ℂ = ⟪x,column (fun i => star (z i)) y⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply,RCLike.inner_apply,apply_column,apply_column,map_mul]
  exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

def vacuum (w : stdSimplex ℝ (Fin n)) : H n :=
  WithLp.toLp 2 fun i => (Real.sqrt (w.val i) : ℂ)

theorem pairing (w : stdSimplex ℝ (Fin n)) (z : Fin n → ℂ) :
    ⟪vacuum w,column z (vacuum w)⟫_ℂ = ∑ i, (w.val i : ℂ) * z i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply,apply_column]
  change z i * (Real.sqrt (w.val i) : ℂ) * star (Real.sqrt (w.val i) : ℂ) = _
  rw [Complex.star_def,Complex.conj_ofReal,mul_assoc,← pow_two,
    ← Complex.ofReal_pow,Real.sq_sqrt (w.property.1 i),mul_comm]

theorem unit (w : stdSimplex ℝ (Fin n)) : ⟪vacuum w,vacuum w⟫_ℂ = 1 := by
  have fixed : column (fun _ => 1) (vacuum w) = vacuum w := by ext i; exact one_mul _
  have h := pairing w (fun _ => 1)
  rw [fixed] at h
  simp only [mul_one,← Complex.ofReal_sum,w.property.2,Complex.ofReal_one] at h
  exact h

theorem product (f : Fin d → Fin n → ℂ) :
    (List.ofFn fun i => column (f i)).prod = column (fun j => ∏ i, f i j) := by
  induction d with
  | zero =>
    rw [List.ofFn_zero,List.prod_nil]
    ext x j
    change x j = (∏ i, f i j) * x j
    rw [Fin.prod_univ_zero,one_mul]
  | succ d ih =>
    rw [List.ofFn_succ,List.prod_cons,ih (fun i => f i.succ)]
    ext x j
    change f 0 j * ((∏ i : Fin d, f i.succ j) * x j) = (∏ i, f i j) * x j
    rw [Fin.prod_univ_succ,mul_assoc]

variable {g : GaugeGroup} {s : ℝ} {N p : ℕ} (R : FiniteRow g s N p n)

def density := column (fun i => ((Real.exp
  (-(ravelWilsonFamily g s).beta N p * wilsonEnergy (R.field i)) / R.partition : ℝ) : ℂ))

theorem expectation (f : Fin n → ℂ) :
    ⟪vacuum R.prior,(density R * column f) (vacuum R.prior)⟫_ℂ =
      ∑ i, (R.mass i : ℂ) * f i := by
  let z := fun i => ((Real.exp (-(ravelWilsonFamily g s).beta N p *
    wilsonEnergy (R.field i)) / R.partition : ℝ) : ℂ)
  have eq : density R * column f = column (fun i => z i * f i) := by
    ext x i
    exact (mul_assoc (z i) (f i) (x i)).symm
  rw [eq,pairing]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,FiniteRow.mass,FiniteRow.charge,mul_div_assoc,Complex.ofReal_mul]

end GridFields
open GridFields

variable {X : Surface.Variety} {M : PointCounts.Model X} {bad : Finset PointCounts.Place}
  (D : MarkedSection M bad) {g : GaugeGroup} {s : ℝ} {N p n d : ℕ} (R : FiniteRow g s N p n)

def localValue (e : ℕ) (v : Token) (y : Site (ravelLattice g s N p)) (i : Fin n) :=
  D.weight N 1 e * R.insert (traceNormalization g s N) v y i

def gridField (e : ℕ) (v : Token) (y : Site (ravelLattice g s N p)) :=
  column (D.localValue R e v y)

def gridProduct (e : Fin d → ℕ) (v : Fin d → Token) (x : Sites g s N p d) :=
  (List.ofFn fun i => D.gridField R (e i) (v i) (x i)).prod

/-- The arithmetic read depth of every insertion may be chosen independently. -/
theorem grid_product (e : Fin d → ℕ) (v : Fin d → Token) (x : Sites g s N p d) (k : ℕ) :
    ⟪vacuum R.prior,(density R * D.gridProduct R e v x) (vacuum R.prior)⟫_ℂ =
      D.weight N d k * R.word (traceNormalization g s N) v x := by
  have op : D.gridProduct R e v x =
      column (fun j => ∏ i, D.localValue R (e i) (v i) (x i) j) :=
    GridFields.product (fun i => D.localValue R (e i) (v i) (x i))
  rw [op,expectation,FiniteRow.word,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [localValue,D.mesh_weight g s,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,mul_one,← pow_mul]
  exact mul_left_comm _ _ _

def gridProbe (e : Fin d → ℕ) (v : Fin d → Token) (f : Sites g s N p d → ℂ) :=
  ∑ x, f x • (density R * D.gridProduct R e v x)

theorem grid_probe (e : Fin d → ℕ) (v : Fin d → Token) (f : Sites g s N p d → ℂ) (k : ℕ) :
    ⟪vacuum R.prior,D.gridProbe R e v f (vacuum R.prior)⟫_ℂ =
      D.weight N d k * ∑ x, f x * R.word (traceNormalization g s N) v x := by
  rw [gridProbe,LinearMap.sum_apply,inner_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [LinearMap.smul_apply,inner_smul_right,D.grid_product R e v x k,mul_left_comm]

variable (chart : PointCounts.Site bad) (h : Thread (down M chart g s))
attribute [local instance] levelSheets
local notation "L" => Places.integralLevel ℚ

/-- Left translation on the actual marked section, evaluated on the
ordered field operator before the vacuum expectation. -/
def fieldAt (k : ℕ) (i : Fin (k+1)) (e : FiniteG → ℕ) (T : Module.End ℂ (H n))
    (b : FiniteG) : Module.End ℂ (H n) :=
  D.read (incoming chart k i * b) (e (incoming chart k i * b)) • T

theorem hecke_fields (k : ℕ) (i : Fin (k+1)) (e : FiniteG → ℕ) (T : Module.End ℂ (H n))
    (a : Thread (PointCounts.allDown M bad)) (b : FiniteG) (t : PointCounts.Test bad) :
    (∑ r, D.fieldAt chart k i e T (b * stepAt L (heckeElement ℚ 1 bad t) r)) =
      PointCounts.readings M bad a t • D.fieldAt chart k i e T b := by
  simp only [fieldAt,← mul_assoc,← Finset.sum_smul,D.hecke a t _ e, smul_smul]


/-- All arities and all mesh and volume pairs admitted in a prefix act on
one Hilbert space. The same vector evaluates both site products and the
unrestricted smeared readings at any subsequent recovery depth. -/
def FieldTables : Prop :=
  ∀ k, ∃ n, ∃ w : stdSimplex ℝ (Fin n), ∃ V : Fin n → Fine.ConfigStream g,
    ⟪vacuum w,vacuum w⟫_ℂ = 1 ∧
    ∀ d N p, ∀ present : gridIndex (d,N,p) ≤ k,
      let R := Fine.population g s w V (d,N,p)
      R.amplitude = CloverNative.scale g s N p ∧
      ∀ e : Fin d → ℕ, ∀ v : Fin d → Token,
        (∀ y : Sites g s N p d, ∀ extra depth,
          ⟪vacuum w,(density R * D.gridProduct R e v y) (vacuum w)⟫_ℂ =
            D.weight N d extra * D.onGrid chart h (d,N,p) extra depth v y) ∧
        ∀ t : WilsonFamily.SeparatedTest d, ∀ extra depth,
          let T := D.gridProbe R e v
            (D.translationProjection depth (fun y => t (locate (family g s) N p y)))
          let i : Fin (k+1) := ⟨gridIndex (d,N,p), Nat.lt_succ_of_le present⟩
          ⟪vacuum w,T (vacuum w)⟫_ℂ = Fine.tableSmear g s ((historyEquiv M chart g s).symm h) N p v t extra ∧
          ∀ u : FiniteG → ℕ,
            ⟪vacuum w,D.fieldAt chart k i u T 1 (vacuum w)⟫_ℂ / amplitude M chart k i =
              Fine.tableSmear g s ((historyEquiv M chart g s).symm h) N p v t extra ∧
            ∀ a : Thread (PointCounts.allDown M bad), ∀ b : FiniteG, ∀ test : PointCounts.Test bad,
              (∑ r, D.fieldAt chart k i u T (b * stepAt L (heckeElement ℚ 1 bad test) r)) =
                PointCounts.readings M bad a test • D.fieldAt chart k i u T b

theorem field_tables (hs : 0 < s) : D.FieldTables chart h := by
  intro k
  obtain ⟨n,w,V,data⟩ := Fine.finite_prefix g s k ((((historyEquiv M chart g s).symm h)).val k)
  have all (z : Fine.Grid) (hz : gridIndex z ≤ k) :
      let R := Fine.population g s w V z
      R.amplitude = CloverNative.scale g s z.2.1 z.2.2 ∧
        ∀ v x, R.word (traceNormalization g s z.2.1) v x = Fine.moments g s z v x := by
    let j : Fin (k+1) := ⟨gridIndex z,Nat.lt_succ_of_le hz⟩
    have pre :
        let y := gridIndex.symm (gridIndex z)
        let R := Fine.population g s w V y
        R.amplitude = CloverNative.scale g s y.2.1 y.2.2 ∧
          ∀ v x, R.word (traceNormalization g s y.2.1) v x = Fine.moments g s y v x :=
      ⟨(data j).2.1,fun v x => ((data j).2.2.1 v x).symm.trans
        (Fine.level_exact g s hs ((((historyEquiv M chart g s).symm h)).val k) j v x)⟩
    rwa [Equiv.symm_apply_apply] at pre
  refine ⟨n,w,V,GridFields.unit w,fun d N p hz => ?_⟩
  intro R
  obtain ⟨size,agree⟩ := all (d,N,p) hz
  refine ⟨size,fun e v => ⟨fun y extra depth => ?_,fun t extra depth => ?_⟩⟩
  · refine (D.grid_product R e v y extra).trans ?_
    rw [D.onGrid_read chart h hs,Fine.read_eq g s hs]
    exact congrArg (D.weight N d extra * ·) (agree v y)
  · intro T i
    have read : ⟪vacuum w,T (vacuum w)⟫_ℂ = Fine.tableSmear g s ((historyEquiv M chart g s).symm h) N p v t extra := by
      refine (D.grid_probe R e v (D.translationProjection depth
        (fun y => t (locate (family g s) N p y))) extra).trans ?_
      rw [← D.projected_full ((historyEquiv M chart g s).symm h) hs N p extra depth,testRead,Fine.entry_exact g s hs]
      exact congrArg (D.weight N d extra * ·) (Finset.sum_congr rfl fun y _ =>
        congrArg (_ * ·) (agree v y))
    refine ⟨read,fun u => ⟨?_,D.hecke_fields chart k i u T⟩⟩
    rw [fieldAt,mul_one,D.incoming_read,LinearMap.smul_apply,inner_smul_right,
      mul_div_cancel_left₀ _ (amplitude_ne M chart k i),read]

end
end Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection

#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.GridFields.adjoint
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.GridFields.commute
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.grid_product
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.field_tables
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.hecke_fields
