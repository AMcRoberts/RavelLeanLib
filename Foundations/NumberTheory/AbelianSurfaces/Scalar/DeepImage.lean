/- Ravel Project, various models
Recover residual directions inside the rational algebra of *any*
finite-index restriction, even the kernel of all first-level readings. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DeepPowers
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti TraceComparison
noncomputable section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

theorem power_congr (X : Four (ZMod p)) (sq : (X-1)^2 = 0) (m : ℕ) :
    X^m = 1 + (m : ZMod p) • (X-1) := by
  have e : (X-1)*X = X-1 := by
    rw [pow_two,mul_sub,mul_one,sub_eq_zero] at sq
    exact sq
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,ih,add_mul,one_mul,smul_mul_assoc,e,Nat.cast_succ,add_smul,one_smul]
    abel

theorem power_in_subgroup (H : Subgroup G) [H.FiniteIndex] (g : G) :
    ∃ d m : ℕ, (m : ZMod p) = 1 ∧ (g^m)^(p^d) ∈ H := by
  obtain ⟨n,hn,_,mem⟩ := H.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite g
  obtain ⟨d,m,nd,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p (Fact.out : p.Prime).ne_one
  have nz : (m : ZMod p) ≠ 0 := fun e => nd ((ZMod.natCast_eq_zero_iff _ _).mp e)
  let k := ((m : ZMod p)⁻¹).val
  refine ⟨d,m*k,?_,?_⟩
  · rw [Nat.cast_mul,show (k : ZMod p) = (m : ZMod p)⁻¹ from ZMod.natCast_zmod_val _,mul_inv_cancel₀ nz]
  · rw [← pow_mul,mul_comm,← mul_assoc, pow_mul g (p^d*m)]
    exact H.pow_mem mem k

variable (ρ : G →* Four ℤ_[p]) (H : Subgroup G)
def restrictedQ : H →* Four ℚ_[p] :=
  (algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp (ρ.comp H.subtype)

def deepAlgebra := Algebra.adjoin ℚ_[p] (Set.range (restrictedQ ρ H))

def saturated : Subring (Four ℤ_[p]) :=
  (deepAlgebra ρ H).toSubring.comap (algebraMap ℤ_[p] ℚ_[p]).mapMatrix

def readable : Subring (Four (ZMod p)) :=
  (saturated ρ H).map (residueMap p).mapMatrix

theorem read_unipotent [H.FiniteIndex] (hp : 5 ≤ p) {X : Four (ZMod p)}
    (sq : (X-1)^2 = 0) (hit : X ∈ Set.range (reduceFour ρ)) :
    X ∈ readable ρ H := by
  obtain ⟨g,hg⟩ := hit
  obtain ⟨d,m,hm,mem⟩ := power_in_subgroup (p := p) H g
  have rx : (ρ (g^m)).map (residueMap p) = X := by
    change reduceFour ρ (g^m) = _
    rw [map_pow,hg,power_congr X sq,hm,one_smul,add_sub_cancel]
  obtain ⟨Y,e,r⟩ := deep_power hp (ρ (g^m)) (by rw [rx,sq]) d
  rw [rx] at r
  have v : Y ∈ saturated ρ H := by
    let φ := algebraMap ℤ_[p] ℚ_[p]
    have a : φ.mapMatrix (ρ ((g^m)^(p^d))) ∈ deepAlgebra ρ H :=
      Algebra.subset_adjoin (Set.mem_range_self (f := restrictedQ ρ H) ⟨_,mem⟩)
    rw [map_pow ρ,e,map_add,map_one] at a
    have b := (deepAlgebra ρ H).sub_mem a (deepAlgebra ρ H).one_mem
    rw [add_sub_cancel_left] at b
    have mm : φ.mapMatrix (((p : ℤ_[p])^d) • Y) = ((p : ℚ_[p])^d) • φ.mapMatrix Y := by
      ext i j
      change φ ((p : ℤ_[p])^d * Y i j) = (p : ℚ_[p])^d * φ (Y i j)
      rw [map_mul,map_pow,map_natCast]
    rw [mm] at b
    have nz : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    change φ.mapMatrix Y ∈ (deepAlgebra ρ H).toSubmodule
    simpa only [inv_smul_smul₀ (pow_ne_zero d nz)] using
      (deepAlgebra ρ H).toSubmodule.smul_mem (((p : ℚ_[p])^d)⁻¹) b
  exact ⟨Y+1,(saturated ρ H).add_mem v (saturated ρ H).one_mem,by
    rw [map_add,map_one,show (residueMap p).mapMatrix Y = X-1 from r,sub_add_cancel]⟩

theorem gram_of_readable
    (hs : Spin.exchange (ZMod p) ∈ readable ρ H) (hj : Matrix.J (Fin 2) (ZMod p) ∈ readable ρ H)
    (ht : Spin.shear (ZMod p) ∈ readable ρ H) :
    ∃ a : Fin 16 → H, (gram (restrictedQ ρ H ∘ a)).det ≠ 0 := by
  obtain ⟨a,h⟩ := Spin.three_gram (readable ρ H).subtype.toMonoidHom
    ⟨_,hs⟩ ⟨_,hj⟩ ⟨_,ht⟩ rfl rfl rfl
  have rep (i) : ∃ Y ∈ saturated ρ H, (residueMap p).mapMatrix Y = (a i).val := (a i).property
  choose Y hy ry using rep
  have nz : (residueMap p) (integralGram Y).det ≠ 0 := by
    rw [← gram_base]
    change (gram (fun i => (residueMap p).mapMatrix (Y i))).det ≠ 0
    simp only [ry]
    exact h
  let V := fun i => (Y i).map (algebraMap ℤ_[p] ℚ_[p])
  have rat : (gram V).det ≠ 0 := by
    unfold V
    rw [gram_base]
    intro z
    have eq := FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p] (z.trans (map_zero _).symm)
    exact nz (by rw [eq,map_zero])
  have top : Submodule.span ℚ_[p] (Set.range (restrictedQ ρ H)) = ⊤ := by
    have e : (deepAlgebra ρ H).toSubmodule =
        Submodule.span ℚ_[p] (Set.range (restrictedQ ρ H)) := by
      unfold deepAlgebra
      rw [Algebra.adjoin_eq_span]
      let S : Submonoid (Four ℚ_[p]) := { carrier := Set.range (restrictedQ ρ H), one_mem' := ⟨1,map_one _⟩, mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a*b,map_mul _ a b⟩ }
      rw [show Submonoid.closure (Set.range (restrictedQ ρ H)) = S from Submonoid.closure_eq S]
      rfl
    rw [← e]
    apply top_unique
    intro M _
    obtain ⟨c,rfl⟩ := (full V (by simp [Index]) rat).2 M
    change (∑ i, c i • V i) ∈ (deepAlgebra ρ H).toSubmodule
    apply Submodule.sum_mem; intro i _
    exact (deepAlgebra ρ H).toSubmodule.smul_mem (c i)
      (show V i ∈ deepAlgebra ρ H from hy i)
  have sel := select_words _ top
  rw [show Fintype.card Index * Fintype.card Index = 16 by simp [Index]] at sel
  exact sel
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
