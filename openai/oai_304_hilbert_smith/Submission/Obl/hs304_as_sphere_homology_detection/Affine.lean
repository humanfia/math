module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

/-! Affine simplices in punctured real normed spaces. -/

namespace Submission.Obl.hs304_as_sphere_homology_detection

open Set Mathoverflow1973

noncomputable section

abbrev Simplex := FirstHurewicz.Simplex

abbrev vertex (n : ℕ) : Fin (n + 1) → Simplex n :=
  SingularMayerVietoris.stdVertices n

abbrev face (n : ℕ) (i : Fin (n + 2)) : C(Simplex n, Simplex (n + 1)) :=
  FirstHurewicz.simplexFace n i

@[simp] theorem face_vertex (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    face n i (vertex n j) = vertex (n + 1) (i.succAbove j) := by
  exact SimplexSet.map_vertex i.succAbove j

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine singular simplex specified by its ordered vertices. -/
def affine {n : ℕ} (v : Fin (n + 1) → E) : C(Simplex n, E) where
  toFun t := ∑ i, t i • v i
  continuous_toFun := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

theorem affine_mem_convexHull {n : ℕ} (v : Fin (n + 1) → E) (t : Simplex n) :
    affine v t ∈ convexHull ℝ (range v) := by
  change (∑ i, t i • v i) ∈ convexHull ℝ (range v)
  apply (convex_convexHull ℝ _).sum_mem
  · intro i _
    exact SimplexSet.zero_le t i
  · exact SimplexSet.sum_eq_one t
  · intro i _
    exact subset_convexHull ℝ _ (mem_range_self i)

@[simp] theorem affine_vertex {n : ℕ} (v : Fin (n + 1) → E) (i : Fin (n + 1)) :
    affine v (vertex n i) = v i := by
  change (∑ j, ((Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j) • v j) = v i
  simp [Pi.single_apply]

theorem affine_face {n : ℕ} (v : Fin (n + 2) → E) (i : Fin (n + 2)) :
    (affine v).comp (face n i) = affine (v ∘ i.succAbove) := by
  ext t
  change (∑ j : Fin (n + 2), face n i t j • v j) =
    ∑ j : Fin (n + 1), t j • v (i.succAbove j)
  rw [Fin.sum_univ_succAbove _ i]
  simp only [face, FirstHurewicz.simplexFace_apply_self, zero_smul,
    FirstHurewicz.simplexFace_apply_succAbove, zero_add]

/-- A vertex configuration is safe when its convex hull avoids the origin. -/
def Safe {ι : Type} (v : ι → E) : Prop := 0 ∉ convexHull ℝ (range v)

theorem Safe.comp {ι κ : Type} {v : ι → E} (h : Safe v) (f : κ → ι) :
    Safe (v ∘ f) := by
  exact fun hz => h ((convexHull_mono (range_comp_subset_range f v)) hz)

theorem Safe.ne_zero {ι : Type} {v : ι → E} (h : Safe v)
    {x : E} (hx : x ∈ convexHull ℝ (range v)) : x ≠ 0 := by
  rintro rfl
  exact h hx

abbrev Punctured (E : Type) [Zero E] := {x : E // x ≠ 0}

/-- The affine simplex, regarded as a simplex of the punctured space. -/
def puncturedAffine {n : ℕ} (v : Fin (n + 1) → E) (hv : Safe v) :
    C(Simplex n, Punctured E) where
  toFun t := ⟨affine v t, hv.ne_zero (affine_mem_convexHull v t)⟩
  continuous_toFun := (affine v).continuous.subtype_mk _

@[simp] theorem puncturedAffine_val {n : ℕ} (v : Fin (n + 1) → E) (hv : Safe v)
    (t : Simplex n) : (puncturedAffine v hv t : E) = affine v t := rfl

theorem puncturedAffine_face {n : ℕ} (v : Fin (n + 2) → E) (hv : Safe v)
    (i : Fin (n + 2)) :
    (puncturedAffine v hv).comp (face n i) =
      puncturedAffine (v ∘ i.succAbove) (hv.comp i.succAbove) := by
  ext t
  exact congrArg (fun f : C(Simplex n, E) => f t) (affine_face v i)

theorem safe_of_ball {ι : Type} {v : ι → E} (x : Punctured E)
    (hv : ∀ i, v i ∈ Metric.ball (x : E) ‖(x : E)‖) : Safe v := by
  intro hz
  have hsub : convexHull ℝ (range v) ⊆ Metric.ball (x : E) ‖(x : E)‖ :=
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact hv i) (convex_ball _ _)
  have hzero := hsub hz
  exact (lt_irrefl ‖(x : E)‖) (by simpa only [Metric.mem_ball, dist_zero_left] using hzero)

/-- A continuous radial retraction onto the unit sphere. -/
def radial : C(Punctured E, Metric.sphere (0 : E) 1) where
  toFun x := ⟨‖(x : E)‖⁻¹ • (x : E), by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.property)]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.norm.inv₀ fun x => norm_ne_zero_iff.mpr x.property).smul
      continuous_subtype_val

def sphereInclusion : C(Metric.sphere (0 : E) 1, Punctured E) where
  toFun := by
    intro x
    refine ⟨x, ?_⟩
    have hx : ‖(x : E)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using x.property
    exact norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  continuous_toFun := continuous_subtype_val.subtype_mk _

@[simp] theorem radial_sphereInclusion (x : Metric.sphere (0 : E) 1) :
    radial (sphereInclusion x) = x := by
  ext
  have hx : ‖(x : E)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using x.property
  simp [radial, sphereInclusion, hx]

end

end Submission.Obl.hs304_as_sphere_homology_detection
