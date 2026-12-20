/- Ravel Project, various models
Construct the open neighborhood in the two-root chart by elimination. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.RealCoordinates
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Matrix Betti NumberField Set Filter Topology
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : InfinitePlace F} (hv : v.IsReal)

abbrev Triple := ℝ × ℝ × ℝ
def posData (g : Global F) : Triple :=
  let M := coord hv g
  (M e₂ f₁ / M f₁ f₁,M f₂ f₁ / M f₁ f₁,M e₁ f₁ / M f₁ f₁)

def negData (g : Global F) : Triple :=
  let M := coord hv g
  (-(M f₂ e₁ / M e₁ e₁),M e₂ e₁ / M e₁ e₁,-(M f₁ e₁ / M e₁ e₁))

def U (a : Triple) := localRoot hv a.1 a.2.1 a.2.2
def V (a : Triple) := reverseRoot hv a.1 a.2.1 a.2.2
def firstStep (g : Global F) := (U hv (posData hv g))⁻¹ * g
def secondStep (g : Global F) := (V hv (negData hv g))⁻¹ * g

theorem first_clean (g : Global F) (h : coord hv g f₁ f₁ ≠ 0) :
    clean (coord hv (firstStep hv g)) f₁ (coord hv g f₁ f₁) := by
  rw [firstStep,U,coord_mul,local_inv,coord_root]
  exact first_elim _ h

theorem second_clean (g : Global F) (h : coord hv g e₁ e₁ ≠ 0) :
    clean (coord hv (secondStep hv g)) e₁ (coord hv g e₁ e₁) := by
  simp only [secondStep,V,coord_mul,opposite_inv,coord_opposite,negData,neg_neg]
  exact second_elim _ h

theorem second_keeps (g : Global F) (q : ℝ) (h : clean (coord hv g) f₁ q) :
    clean (coord hv (secondStep hv g)) f₁ q := by
  rw [secondStep,V,coord_mul,opposite_inv,coord_opposite]
  exact keeps_first _ _ h _ _ _

theorem local_factorization (S : Set (Global F)) (g : Global F)
    (p : coord hv g f₁ f₁ ≠ 0)
    (q : coord hv (firstStep hv g) e₁ e₁ ≠ 0)
    (a : let d := posData hv g; box d.1 d.2.1 d.2.2)
    (b : let d := negData hv (firstStep hv g); box d.1 d.2.1 d.2.2)
    (c : secondStep hv (firstStep hv g) ∈ S) :
    g ∈ rootChart hv S := by
  let l := firstStep hv g
  let k := secondStep hv l
  have comm := central_of_lines hv k _ _ (second_clean hv l q)
    (second_keeps hv l _ (first_clean hv g p)) q p
  have km : k ∈ centralPatch hv S := ⟨c,comm⟩
  have lm : l ∈ oppositePatch hv S :=
    ⟨_,_,_,b,k,km,(mul_inv_cancel_left (V hv (negData hv l)) l).symm⟩
  exact ⟨_,_,_,a,l,lm,(mul_inv_cancel_left (U hv (posData hv g)) g).symm⟩

theorem initial_steps :
    posData hv 1 = 0 ∧ negData hv 1 = 0 ∧ firstStep hv 1 = 1 ∧ secondStep hv 1 = 1 := by
  have a : posData hv 1 = 0 := by simp [posData,coord_one,e₁,e₂,f₁,f₂]
  have b : negData hv 1 = 0 := by simp [negData,coord_one,e₁,e₂,f₁,f₂]
  refine ⟨a,b,?_,?_⟩
  · rw [firstStep,a]; change (localRoot hv 0 0 0)⁻¹ * 1 = 1; simp [local_zero]
  · rw [secondStep,b]; change (reverseRoot hv 0 0 0)⁻¹ * 1 = 1; simp [reverseRoot,local_zero]

theorem chart_interior (S : Set (Global F)) (hs : S ∈ 𝓝 1) :
    rootChart hv S ∈ 𝓝 1 := by
  obtain ⟨p0,q0,f0,s0⟩ := initial_steps hv
  have m (i j) : ContinuousAt (fun g => coord hv g i j) 1 :=
    ((coord_cont hv).matrix_elem i j).continuousAt
  have dn (i) : coord hv 1 i i ≠ 0 := by simp [coord_one]
  have ratio (i j) : ContinuousAt (fun g => coord hv g i j / coord hv g j j) 1 :=
    (m i j).div (m j j) (dn j)
  have p : ContinuousAt (posData hv) 1 :=
    (ratio e₂ f₁).prodMk ((ratio f₂ f₁).prodMk (ratio e₁ f₁))
  have q : ContinuousAt (negData hv) 1 :=
    (ratio f₂ e₁).neg.prodMk ((ratio e₂ e₁).prodMk (ratio f₁ e₁).neg)
  have fi : ContinuousAt (firstStep hv) 1 :=
    ((root_cont hv).continuousAt.comp p).inv.mul continuousAt_id
  have se : ContinuousAt (secondStep hv) 1 :=
    ((reverse_cont hv).continuousAt.comp q).inv.mul continuousAt_id
  have small : ∀ᶠ z : Triple in 𝓝 0, box z.1 z.2.1 z.2.2 := by
    have bd : ∀ᶠ x : ℝ in 𝓝 0, |x| ≤ 1 := by
      filter_upwards [Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1)]
        with t ht using abs_le.mpr ht
    have c1 : Tendsto (fun z : Triple => z.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto 0
    have c2 : Tendsto (fun z : Triple => z.2.1) (𝓝 0) (𝓝 0) := (continuous_fst.comp continuous_snd).tendsto 0
    have c3 : Tendsto (fun z : Triple => z.2.2) (𝓝 0) (𝓝 0) := (continuous_snd.comp continuous_snd).tendsto 0
    exact (c1.eventually bd).and ((c2.eventually bd).and (c3.eventually bd))
  have start : ∀ᶠ g in 𝓝 (1 : Global F), coord hv g f₁ f₁ ≠ 0 ∧
      box (posData hv g).1 (posData hv g).2.1 (posData hv g).2.2 :=
    ((m f₁ f₁).eventually_ne (dn f₁)).and (p.eventually (by rwa [p0]))
  have nextStep : ∀ᶠ l in 𝓝 (1 : Global F), coord hv l e₁ e₁ ≠ 0 ∧
      box (negData hv l).1 (negData hv l).2.1 (negData hv l).2.2 ∧ secondStep hv l ∈ S :=
    ((m e₁ e₁).eventually_ne (dn e₁)).and ((q.eventually (by rwa [q0])).and
      (se.eventually (by rw [s0]; exact hs)))
  filter_upwards [start,fi.eventually (by rw [f0]; exact nextStep)] with g a b
  exact local_factorization hv S g a.1 b.1 a.2 b.2.1 b.2.2
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
