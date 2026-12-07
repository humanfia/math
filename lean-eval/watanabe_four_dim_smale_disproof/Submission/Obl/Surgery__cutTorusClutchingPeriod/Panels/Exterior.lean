import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.SquarePairForm
import Submission.Lib.DiskGraphCalculus
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.Exterior

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, Exterior.lean. -/

/-!
# The exterior region of the tetrahedron integral

Alternating any selected set of edge factors first gives zero for the
full product whenever that smaller exterior product vanishes. This lets
the dimension argument apply when one of the six edges remains interior.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Equiv Function
open Submission.Lib.DiskGraphForms Submission.Lib.DiskGraphCalculus
open Submission.Lib.DiskAngular Submission.Lib.TetrahedronIntegral
open scoped ContDiff

noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

export Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors (edgeWedge_zero_of_subfamily)

private def edgeSource : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
private def edgeTarget : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

theorem cover_five_edges {i j : Fin 4} (hij : i ≠ j) : ∃ l : Fin 6, ∀ e : Fin 6, e ≠ l →
    edgeSource e = i ∨ edgeSource e = j ∨ edgeTarget e = i ∨ edgeTarget e = j := by
  decide +revert

private def chartPosition (V : SquareCoordinates) (y : Total) (i : Fin 4) : E :=
  V.point (parameter y) (vertex y i)

private theorem smooth_chartPosition (V : SquareCoordinates) (i : Fin 4) :
    ContDiff ℝ ∞ (fun y ↦ chartPosition V y i) := by
  apply V.smooth_point
  · unfold parameter
    fun_prop
  · unfold vertex
    fun_prop

private theorem ext_edge_eq (w : SquarePairForm) {z : Total} (i : Fin 6)
    (h : interior w.form (edgeProjection i z) =
      pull w.coordinates.chord normalizedAngular (edgeProjection i z)) :
    pull (edgeProjection i) (interior w.form) z = internalEdgeForm edgeSource edgeTarget (chartPosition w.coordinates) z i := by
  have hd := w.coordinates.smooth_chord
  have he : ContDiff ℝ ∞ (edgeProjection i) := by
    delta edgeProjection vertex parameter
    fun_prop
  have heq : w.coordinates.chord ∘ edgeProjection i =
      fun y ↦ chartPosition w.coordinates y (edgeTarget i) - chartPosition w.coordinates y (edgeSource i) := rfl
  change (interior w.form (edgeProjection i z)).compContinuousLinearMap _ = _
  rw [h]
  delta internalEdgeForm
  rw [← heq, fderiv_comp z (hd.differentiable (by simp) _) (he.differentiable (by simp) z)]
  rfl

/-- Five standard angular edges of four vertices vanish, also when a
transformed chord is zero and its angular form has value zero there. -/
theorem five_angular_edges_zero (a b : Fin 5 → Fin 4) (x : P → Fin 4 → E) (y : P)
    (hd : ∀ j, DifferentiableAt ℝ (fun t ↦ x t j) y) : edgeWedge (internalEdgeForm a b x y) = 0 := by
  by_cases hsep : ∀ i, x y (a i) ≠ x y (b i)
  · exact internalEdgeWedge_zero a b hd
      hsep (by decide)
  · push Not at hsep
    obtain ⟨i, hi⟩ := hsep
    change edgeWedgeMultilinear (internalEdgeForm a b x y) = 0
    apply edgeWedgeMultilinear.map_coord_zero i
    delta internalEdgeForm
    rw [hi, sub_self]
    ext v
    change (2 * Real.pi ^ 2)⁻¹ • (fourVolume.curryLeft (NormedSpace.normalize (0 : E))) _ = 0
    simp

/-- A graph with five prescribed angular edges has vanishing numbered
exterior product for any smooth parameter space. -/
theorem numbered_five_angular_zero (η : Fin 6 → P [⋀^Fin 3]→L[ℝ] ℝ) (l : Fin 6) (a b : Fin 6 → Fin 4)
    (V : P → Fin 4 → E) (x : P) (hV : ∀ j, DifferentiableAt ℝ (fun y ↦ V y j) x)
    (h : ∀ e ≠ l, η e = internalEdgeForm a b V x e) :
    numberedEdgeWedge (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18) η = 0 := by
  let a' := a ∘ l.succAboveEmb
  let b' := b ∘ l.succAboveEmb
  have he : η ∘ l.succAboveEmb = internalEdgeForm a' b' V x :=
    funext fun k ↦ h _ (Fin.succAbove_ne l k)
  have hw := edgeWedge_zero_of_subfamily η l.succAboveEmb (he ▸ five_angular_edges_zero a' b' V x hV)
  exact (congrArg (reindexSlots (P := P) (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)) hw).trans (map_zero _)

private theorem missing_one_edge (w : SquarePairForm) {z : Total} (l : Fin 6)
    (h : ∀ i ≠ l, interior w.form (edgeProjection i z) =
      pull w.coordinates.chord normalizedAngular (edgeProjection i z)) : density w.form z = 0 := by
  let η (i : Fin 6) := pull (edgeProjection i) (interior w.form) z
  let a := edgeSource ∘ l.succAboveEmb
  let b := edgeTarget ∘ l.succAboveEmb
  let x := chartPosition w.coordinates
  have he : η ∘ l.succAboveEmb = internalEdgeForm a b x z := funext fun i ↦
    ext_edge_eq w _ (h _ (Fin.succAbove_ne l i))
  have hsub : edgeWedge (η ∘ l.succAboveEmb) = 0 := by
    rw [he]
    exact five_angular_edges_zero a b x z (fun j ↦ (smooth_chartPosition w.coordinates j).differentiable (by simp) z)
  have hw := edgeWedge_zero_of_subfamily η l.succAboveEmb hsub
  delta density
  dsimp only [η] at hw
  rw [hw]
  rfl

/-- At least three of the four vertices of a nonzero integrand must be in
one fixed ball. With two vertices outside, at least five exterior edge
forms factor through twelve relative coordinates, and their fifteen-form
already vanishes. -/
theorem density_zero_two_outside (w : SquarePairForm) :
    ∃ R > (1 : ℝ), ∀ z ∈ configurations, ∀ i j : Fin 4, i ≠ j →
      R < ‖vertex z i‖ → R < ‖vertex z j‖ → density w.form z = 0 := by
  obtain ⟨R,hR,hfar⟩ := w.exterior
  refine ⟨R,hR,?_⟩
  intro z hz i j hij hi hj
  obtain ⟨l,hl⟩ := cover_five_edges hij
  apply missing_one_edge w l
  intro e hel
  apply hfar _ hz.1
  · apply hz.2.ne
    fin_cases e <;> decide
  · change R < max ‖vertex z (edgeSource e)‖ ‖vertex z (edgeTarget e)‖
    rcases hl e hel with h|h|h|h
    · exact lt_max_of_lt_left (h ▸ hi)
    · exact lt_max_of_lt_left (h ▸ hj)
    · exact lt_max_of_lt_right (h ▸ hi)
    · exact lt_max_of_lt_right (h ▸ hj)

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
