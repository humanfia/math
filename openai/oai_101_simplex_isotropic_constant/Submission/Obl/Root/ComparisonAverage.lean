import Mathlib

open Set MeasureTheory InnerProductSpace Filter
open scoped Topology

namespace Submission.Obl.Root.WeakMongeAmpere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def averagePotential (φ : E → ℝ) (h : E) (a ε : ℝ) (x : E) : ℝ :=
  (φ (x+h)+φ (x-h))/(2+ε)-a

def comparisonRegion (φ : E → ℝ) (h : E) (a ε : ℝ) : Set E :=
  {x | φ x < averagePotential φ h a ε x}

lemma averagePotential_continuous {φ : E → ℝ} (hc : Continuous φ) (h : E) (a ε : ℝ) :
    Continuous (averagePotential φ h a ε) := by
  unfold averagePotential
  fun_prop

lemma comparisonRegion_open {φ : E → ℝ} (hc : Continuous φ) (h : E) (a ε : ℝ) :
    IsOpen (comparisonRegion φ h a ε) :=
  isOpen_lt hc (averagePotential_continuous hc h a ε)

lemma mem_comparisonRegion_iff {φ : E → ℝ} {h x : E} {a ε : ℝ} (hε : 0 ≤ ε) :
    x ∈ comparisonRegion φ h a ε ↔
      (2+ε)*a+ε*φ x < φ (x+h)+φ (x-h)-2*φ x := by
  have hp : 0 < 2+ε := by positivity
  change φ x < (φ (x+h)+φ (x-h))/(2+ε)-a ↔ _
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hp]
  constructor <;> intro hh <;> nlinarith

lemma comparisonRegion_bounded {φ : E → ℝ} {h : E} {a ε c C : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hC : 0 < C) (ha : 0 ≤ a)
    (hlower : ∀ x, c*‖x‖^2 ≤ φ x)
    (hdelta : ∀ x, φ (x+h)+φ (x-h)-2*φ x ≤ C*(1+‖x‖)) :
    Bornology.IsBounded (comparisonRegion φ h a ε) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨1+2*C/(ε*c),?_⟩
  intro x hx
  have hh := (mem_comparisonRegion_iff hε.le).mp hx
  have hmain : (ε*c)*‖x‖^2 < C*(1+‖x‖) := by
    have hl := mul_le_mul_of_nonneg_left (hlower x) hε.le
    have hp : 0 ≤ (2+ε)*a := mul_nonneg (by positivity) ha
    nlinarith [hdelta x]
  by_contra hlarge
  have hr : 1+2*C/(ε*c) < ‖x‖ := lt_of_not_ge hlarge
  have hr1 : 1 < ‖x‖ := by
    have ht : 0 ≤ 2*C/(ε*c) := by positivity
    linarith
  have hr2 : 2*C < ‖x‖*(ε*c) :=
    (div_lt_iff₀ (mul_pos hε hc)).mp (by linarith)
  nlinarith [mul_lt_mul_of_pos_right hr2 (by positivity : 0 < ‖x‖)]

lemma averagePotential_quadratic_lower {φ : E → ℝ} {c ε : ℝ}
    (hc : 0 < c) (hε : 0 ≤ ε) (hlower : ∀ x, c*‖x‖^2 ≤ φ x)
    (h : E) (a : ℝ) (x : E) :
    (2*c/(2+ε))*‖x‖^2-a ≤ averagePotential φ h a ε x := by
  have hp := hlower (x+h)
  have hm := hlower (x-h)
  have hpara : ‖x+h‖^2+‖x-h‖^2 = 2*‖x‖^2+2*‖h‖^2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  unfold averagePotential
  apply sub_le_sub_right
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2+ε)).mpr
  nlinarith [mul_nonneg hc.le (sq_nonneg ‖h‖)]

lemma averagePotential_support {φ : E → ℝ} {h x p q : E} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hp : ∀ z, φ (x+h)+inner ℝ p (z-(x+h)) ≤ φ z)
    (hq : ∀ z, φ (x-h)+inner ℝ q (z-(x-h)) ≤ φ z)
    (a : ℝ) :
    ∀ z, averagePotential φ h a ε x +
      inner ℝ ((2+ε)⁻¹ • (p+q)) (z-x) ≤ averagePotential φ h a ε z := by
  intro z
  have h1 := hp (z+h)
  have h2 := hq (z-h)
  rw [show z+h-(x+h)=z-x by abel] at h1
  rw [show z-h-(x-h)=z-x by abel] at h2
  have hh := mul_le_mul_of_nonneg_left (add_le_add h1 h2)
    (by positivity : 0 ≤ (2+ε)⁻¹)
  simp only [averagePotential, real_inner_smul_left, inner_add_left, div_eq_mul_inv]
  nlinarith [hh]

lemma comparisonRegion_boundary {φ : E → ℝ} (hc : Continuous φ) (h : E) (a ε : ℝ) :
    ∀ x ∈ frontier (comparisonRegion φ h a ε), averagePotential φ h a ε x ≤ φ x := by
  intro x hx
  exact (frontier_lt_subset_eq hc (averagePotential_continuous hc h a ε) hx).symm.le

lemma comparisonRegion_subset_zero {φ : E → ℝ} {h : E} {a ε : ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (ha : 0 ≤ a) (hε : 0 ≤ ε) :
    comparisonRegion φ h a ε ⊆ comparisonRegion φ h a 0 := by
  intro x hx
  apply (mem_comparisonRegion_iff (by norm_num : (0:ℝ) ≤ 0)).mpr
  have hh := (mem_comparisonRegion_iff hε).mp hx
  have h1 := mul_nonneg hε ha
  have h2 := mul_nonneg hε (hφ x)
  nlinarith

lemma eventually_mem_comparisonRegion {φ : E → ℝ} {h x : E} {a : ℝ}
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hx : x ∈ comparisonRegion φ h a 0) :
    ∀ᶠ n in atTop, x ∈ comparisonRegion φ h a (ε n) := by
  have ht : Tendsto (fun n => averagePotential φ h a (ε n) x) atTop
      (𝓝 (averagePotential φ h a 0 x)) := by
    unfold averagePotential
    exact (tendsto_const_nhds.div (tendsto_const_nhds.add hε) (by norm_num)).sub_const a
  exact (tendsto_order.mp ht).1 (φ x) hx

end Submission.Obl.Root.WeakMongeAmpere
