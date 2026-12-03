-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304SimplicialLocalProducts.Basic

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Convexity

noncomputable section

/-- Evaluate a scalar height prescribed at the vertices in barycentric
coordinates. -/
def coefficientHeight {I : Type*} [Fintype I] (h : I → ℝ) (w : StdSimplex ℝ I) : ℝ :=
  ∑ i, w.weights i * h i

theorem continuous_coefficientHeight {I : Type*} [Fintype I] (h : I → ℝ) :
    Continuous (coefficientHeight h) := by
  unfold coefficientHeight
  fun_prop

theorem coefficientHeight_mono {I : Type*} [Fintype I] {h g : I → ℝ}
    (hfg : ∀ i, h i ≤ g i) (w : StdSimplex ℝ I) :
    coefficientHeight h w ≤ coefficientHeight g w := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (hfg i) (w.weights_nonneg i)

/-- Ordered affine heights agree at a barycentric point precisely when they
agree at every supported vertex. This controls identifications across layers. -/
theorem coefficientHeight_eq_iff {I : Type*} [Fintype I] {h g : I → ℝ}
    (hfg : ∀ i, h i ≤ g i) (w : StdSimplex ℝ I) :
    coefficientHeight h w = coefficientHeight g w ↔
      ∀ i ∈ w.weights.support, h i = g i := by
  constructor
  · intro heq
    have hz : ∑ i, w.weights i * (g i - h i) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr heq.symm
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) =>
        mul_nonneg (w.weights_nonneg i) (sub_nonneg.mpr (hfg i)))).mp hz
    intro i hi
    rcases mul_eq_zero.mp (hz' i (Finset.mem_univ i)) with hw | hh
    · exact (Finsupp.mem_support_iff.mp hi hw).elim
    · exact (sub_eq_zero.mp hh).symm
  · intro heq
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hwi : i ∈ w.weights.support
    · rw [heq i hwi]
    · simp [Finsupp.notMem_support_iff.mp hwi]

/-- Relabeling coefficients commutes with evaluation of a vertex height. -/
theorem coefficientHeight_map {I J : Type*} [Fintype I] [Fintype J]
    (f : I → J) (h : J → ℝ) (w : StdSimplex ℝ I) :
    coefficientHeight h (w.map f) = coefficientHeight (h ∘ f) w := by
  classical
  unfold coefficientHeight
  simp_rw [Submission.Lib.HS304SimplicialLocalProducts.map_weights,
    Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [ite_mul, eq_comm]

/-- Vertex heights outside a point's support do not affect its height. -/
theorem coefficientHeight_congr_support {I : Type*} [Fintype I]
    (h g : I → ℝ) (w : StdSimplex ℝ I)
    (heq : ∀ i ∈ w.weights.support, h i = g i) :
    coefficientHeight h w = coefficientHeight g w := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hw : i ∈ w.weights.support
  · rw [heq i hw]
  · simp [Finsupp.notMem_support_iff.mp hw]

theorem coefficientHeight_mono_on_support {I : Type*} [Fintype I]
    (h g : I → ℝ) (w : StdSimplex ℝ I)
    (hfg : ∀ i ∈ w.weights.support, h i ≤ g i) :
    coefficientHeight h w ≤ coefficientHeight g w := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  by_cases hw : i ∈ w.weights.support
  · exact mul_le_mul_of_nonneg_left (hfg i hw) (w.weights_nonneg i)
  · simp [Finsupp.notMem_support_iff.mp hw]

theorem coefficientHeight_eq_iff_on_support {I : Type*} [Fintype I]
    (h g : I → ℝ) (w : StdSimplex ℝ I)
    (hfg : ∀ i ∈ w.weights.support, h i ≤ g i) :
    coefficientHeight h w = coefficientHeight g w ↔
      ∀ i ∈ w.weights.support, h i = g i := by
  classical
  let g' : I → ℝ := fun i => if i ∈ w.weights.support then g i else h i
  have hfg' : ∀ i, h i ≤ g' i := by
    intro i
    by_cases hi : i ∈ w.weights.support
    · simpa only [g', ite_eq_left hi] using hfg i hi
    · simp only [g', ite_eq_right hi, le_refl]
  have hg : coefficientHeight g' w = coefficientHeight g w :=
    coefficientHeight_congr_support g' g w (fun i hi => by simp only [g', ite_eq_left hi])
  rw [← hg, coefficientHeight_eq_iff hfg']
  constructor <;> intro hh i hi <;> simpa only [g', ite_eq_left hi] using hh i hi

/-- A finite list of levels uses only finitely many pairs of a base label and
an integer height. The subtype of this finset is our common vertex type. -/
def heightVertices {n k : ℕ} (H : Fin (k + 1) → Fin n → ℕ) : Finset (Fin n × ℕ) :=
  Finset.univ.biUnion (fun i => Finset.univ.image (fun j => (i, H j i)))

abbrev HeightVertex {n k : ℕ} (H : Fin (k + 1) → Fin n → ℕ) :=
  {v : Fin n × ℕ // v ∈ heightVertices H}

def heightLabel {n k : ℕ} (H : Fin (k + 1) → Fin n → ℕ)
    (j : Fin (k + 1)) (i : Fin n) : HeightVertex H :=
  ⟨(i, H j i), by simp only [heightVertices, Finset.mem_biUnion, Finset.mem_univ,
    Finset.mem_image, true_and]; exact ⟨i, j, rfl⟩⟩

def layerLabel {n k : ℕ} (H : Fin (k + 1) → Fin n → ℕ)
    (j : Fin k) (z : Fin n × Bool) : HeightVertex H :=
  if z.2 then heightLabel H j.succ z.1 else heightLabel H j.castSucc z.1

def layerUnlabel {n k : ℕ} (H : Fin (k + 1) → Fin n → ℕ)
    (A : Finset (Fin n)) (j : Fin k) (v : HeightVertex H) : Fin n × Bool :=
  (v.val.1, decide (v.val.1 ∈ A ∧ v.val.2 = H j.succ v.val.1))

/-- Relabeling a layer is injective on all allowed prism vertices. Inactive
upper vertices are absent, so their coincidence with lower vertices is harmless. -/
theorem layerUnlabel_label {n k : ℕ} (H : Fin (k + 1) → Fin n → ℕ)
    (A : Finset (Fin n)) (j : Fin k)
    (hgap : ∀ i, H j.succ i = H j.castSucc i + if i ∈ A then 1 else 0)
    (z : Fin n × Bool) (hz : z.2 = true → z.1 ∈ A) :
    layerUnlabel H A j (layerLabel H j z) = z := by
  rcases z with ⟨i, b⟩
  cases b with
  | false =>
      by_cases hi : i ∈ A
      · have hh : H j.castSucc i ≠ H j.succ i := by
          have h := hgap i
          simp only [hi, ite_true] at h
          omega
        simp [layerLabel, layerUnlabel, heightLabel, hi, hh]
      · simp [layerLabel, layerUnlabel, heightLabel, hi]
  | true =>
      have hi : i ∈ A := hz rfl
      simp [layerLabel, layerUnlabel, heightLabel, hi]

end

end Submission.Lib.HS304CylindricalGeometry
