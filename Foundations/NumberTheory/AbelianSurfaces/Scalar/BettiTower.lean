/- Ravel Project, various models
The same equivariant cochains at fixed level and in the smooth tower. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiGlobal
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open CategoryTheory AlgebraicTopology Simplicial CategoryTheory.Preadditive
noncomputable section

variable {Γ A B R V : Type} [Group Γ] [Group A] [Group B]
    [Field R] [AddCommGroup V] [Module R V]
    (α : Γ →* A) (β : Γ →* B) (τ : Γ →* Module.End R V)
    (X : Type) [TopologicalSpace X] [MulAction A X] [ContinuousConstSMul A X]

abbrev raw (n : ℕ) := ↥(cochains α β τ ⊥ X ⦋n⦌)

def differential (K : Subgroup B) (n : ℕ) :
    cochains α β τ K X ⦋n⦌ →ₗ[R] cochains α β τ K X ⦋n+1⦌ :=
  (AlternatingCofaceMapComplex.objD (geometric α β τ K X) n).hom

theorem squares (K : Subgroup B) (n : ℕ) (x : cochains α β τ K X ⦋n⦌) :
    differential α β τ X K (n+1) (differential α β τ X K n x) = 0 :=
  congrArg (fun f => ModuleCat.Hom.hom f x)
    (AlternatingCofaceMapComplex.d_squared (geometric α β τ K X) n)

def shift (n : SimplexCategory) : B →* Module.End R (cochains α β τ ⊥ X n) where
  toFun t := {
    toFun := fun f => ⟨fun s b => f.val s (b*t),by
      constructor
      · intro γ s b; dsimp only; rw [mul_assoc]; exact f.property.1 _ _ _
      · intro s b k h; rw [show k = 1 from h,mul_one]⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_one' := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext s b
    change f.val s (b*1) = f.val s b
    rw [mul_one]
  map_mul' g h := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext s b
    change f.val s (b*(g*h)) = f.val s (b*g*h)
    rw [mul_assoc]

def includeLevel (K : Subgroup B) (n : SimplexCategory) :
    cochains α β τ K X n →ₗ[R] cochains α β τ ⊥ X n where
  toFun f := ⟨f.val,f.property.1,fun s b k hk => f.property.2 s b k ((show (⊥ : Subgroup B) ≤ K from bot_le) hk)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem range_level (K : Subgroup B) (n : SimplexCategory) :
    LinearMap.range (includeLevel α β τ X K n) = fixed (shift α β τ X n) K := by
  ext x
  constructor
  · rintro ⟨f,rfl⟩ k hk
    exact Subtype.ext (funext fun s => funext fun b => f.property.2 s b k hk)
  · intro h
    refine ⟨⟨x.val,x.property.1,?_⟩,rfl⟩
    intro s b k hk
    exact congrArg (fun f : cochains α β τ ⊥ X n => f.val s b) (h k hk)

def shiftNat (g : B) : geometric α β τ ⊥ X ⟶ geometric α β τ ⊥ X where
  app n := ModuleCat.ofHom (shift α β τ X n g)
  naturality _ _ _ := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro; rfl

def levelNat (K : Subgroup B) : geometric α β τ K X ⟶ geometric α β τ ⊥ X where
  app n := ModuleCat.ofHom (includeLevel α β τ X K n)
  naturality _ _ _ := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro; rfl

theorem natural {K H : Subgroup B} (f : geometric α β τ K X ⟶ geometric α β τ H X)
    (n : ℕ) (x : cochains α β τ K X ⦋n⦌) :
    differential α β τ X H n ((f.app ⦋n⦌).hom x) =
      (f.app ⦋n+1⦌).hom (differential α β τ X K n x) := by
  have e : f.app ⦋n⦌ ≫ AlternatingCofaceMapComplex.objD (geometric α β τ H X) n =
      AlternatingCofaceMapComplex.objD (geometric α β τ K X) n ≫ f.app ⦋n+1⦌ := by
    simp only [AlternatingCofaceMapComplex.objD,comp_sum,sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [comp_zsmul,zsmul_comp]
    exact congrArg _ (f.naturality (SimplexCategory.δ i)).symm
  exact congrArg (fun t => ModuleCat.Hom.hom t x) e

theorem shift_d (n : ℕ) (g : B) (x : raw α β τ X n) :
    differential α β τ X ⊥ n (shift α β τ X ⦋n⦌ g x) =
      shift α β τ X ⦋n+1⦌ g (differential α β τ X ⊥ n x) :=
  natural α β τ X (shiftNat α β τ X g) n x

theorem include_d (K : Subgroup B) (n : ℕ) (x : cochains α β τ K X ⦋n⦌) :
    differential α β τ X ⊥ n (includeLevel α β τ X K ⦋n⦌ x) =
      includeLevel α β τ X K ⦋n+1⦌ (differential α β τ X K n x) :=
  natural α β τ X (levelNat α β τ X K) n x

variable [TopologicalSpace B] [IsTopologicalGroup B]
abbrev Tower (n : ℕ) :=
  ↥(globalClasses (shift α β τ X ⦋n⦌) (shift α β τ X ⦋n+1⦌)
    (differential α β τ X ⊥ n) (differential α β τ X ⊥ (n+1)))

def towerAction (n : ℕ) : B →* Module.End R (Tower α β τ X n) :=
  translateClass _ _ _ _ (shift_d α β τ X n) (by
    intro g x hx
    rw [shift_d,hx,map_zero])

theorem tower_smooth (n : ℕ) (z : Tower α β τ X n) :
    z ∈ smooth (towerAction α β τ X n) := by
  unfold towerAction
  apply all_smooth

variable (K : Subgroup B) (op : IsOpen (K : Set B))

omit [IsTopologicalGroup B] in
include op in
theorem smooth_include (n : SimplexCategory) (f : cochains α β τ K X n) :
    includeLevel α β τ X K n f ∈ smooth (shift α β τ X n) :=
  ⟨K,op,by rw [← range_level]; exact ⟨f,rfl⟩⟩

def realize (op : IsOpen (K : Set B)) (n : ℕ) (x : cochains α β τ K X ⦋n+1⦌)
    (hx : differential α β τ X K (n+1) x = 0) : Tower α β τ X n :=
  globalClass _ _ _ _ (includeLevel α β τ X K _ x) (smooth_include α β τ X K op _ x)
    (by rw [include_d,hx,map_zero])

theorem realize_zero [CharZero R] (op : IsOpen (K : Set B))
    (compact : IsCompact (K : Set B)) (n : ℕ) (x : cochains α β τ K X ⦋n+1⦌)
    (hx : differential α β τ X K (n+1) x = 0) :
    realize α β τ X K op n x hx = 0 ↔
      ∃ y, differential α β τ X K n y = x := by
  unfold realize
  have fx : includeLevel α β τ X K _ x ∈ fixed (shift α β τ X _) K := by
    rw [← range_level]; exact ⟨x,rfl⟩
  rw [class_zero_iff _ _ _ _ (shift_d α β τ X n) K compact op _ fx]
  constructor
  · rintro ⟨y,hy,e⟩
    rw [← range_level] at hy
    obtain ⟨z,rfl⟩ := hy
    rw [include_d] at e
    exact ⟨z,Subtype.ext (congrArg (fun v : cochains α β τ ⊥ X ⦋n+1⦌ => v.val) e)⟩
  · rintro ⟨y,hy⟩
    refine ⟨includeLevel α β τ X K _ y,?_,by rw [include_d,hy]⟩
    rw [← range_level]; exact ⟨y,rfl⟩


theorem realize_hecke (op : IsOpen (K : Set B)) (n : ℕ)
    (x : cochains α β τ K X ⦋n+1⦌) (hx : differential α β τ X K (n+1) x = 0)
    (t : B) [Fintype (Sheets K t)] {I : Type} [Fintype I] (rep : I → K)
    (full : Function.Bijective (fun i => (QuotientGroup.mk (rep i) : Sheets K t)))
    (c : R) (y : cochains α β τ K X ⦋n⦌)
    (eq : differential α β τ X K n y = onCochains K t α β τ X _ x - c • x) :
    let z := realize α β τ X K op n x hx
    ∑ i, towerAction α β τ X n ((rep i).val * t) z = c • z := by
  intro z
  unfold z realize towerAction
  refine eigen_sum _ _ _ _ _ _ _ _ _ (fun i => (rep i).val * t) c
    (includeLevel α β τ X K _ y) (smooth_include α β τ X K op _ y) ?_
  rw [include_d,eq,map_sub,map_smul]
  congr 1
  apply Subtype.ext
  funext s b
  rw [Submodule.coe_sum,Finset.sum_apply,Finset.sum_apply]
  change sumAt K t (x.val s) (x.property.2 s) b = ∑ i, x.val s (b*((rep i).val*t))
  rw [sumAt_representatives K t rep full]
  simp only [mul_assoc]

theorem realize_fixed (op : IsOpen (K : Set B)) (n : ℕ)
    (x : cochains α β τ K X ⦋n+1⦌) (hx : differential α β τ X K (n+1) x = 0) :
    realize α β τ X K op n x hx ∈ fixed (towerAction α β τ X n) K := by
  intro k hk
  have eq : shift α β τ X ⦋n+1⦌ k (includeLevel α β τ X K _ x) =
      includeLevel α β τ X K _ x := by
    exact Subtype.ext (funext fun s => funext fun b => x.property.2 s b k hk)
  apply Subtype.ext
  exact congrArg (boundaries (shift α β τ X ⦋n⦌) (differential α β τ X ⊥ n)).mkQ eq

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
