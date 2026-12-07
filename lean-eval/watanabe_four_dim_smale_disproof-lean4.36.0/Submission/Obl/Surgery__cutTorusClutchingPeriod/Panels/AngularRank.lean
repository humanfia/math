import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.AngularHomotopy

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, AngularRank.lean. -/

/-!
# Common relative coordinates for a time-dependent angular graph

All differences of m+1 positions factor through the m four-dimensional
positions relative to vertex zero. Adding the interpolation time costs one
dimension, even if the angular form has mixed time components.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.AngularRank

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.DiskGraphForms
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open scoped ContDiff

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {m e : ℕ}

theorem pull_angular (K : ThreeForm (ℝ × E)) {f : X → Y} {t : Y → ℝ} {v : Y → E} {x : X}
    (hf : DifferentiableAt ℝ f x) (ht : DifferentiableAt ℝ t (f x)) (hv : DifferentiableAt ℝ v (f x))
    (hn : v (f x) ≠ 0) : Prism.pull f (AngularPairBoundary.angular K t v) x =
      AngularPairBoundary.angular K (t ∘ f) (v ∘ f) x := by
  let g (y : Y) := (t y,normalize (v y))
  let h (y : Y) := (t y,normalize (-v y))
  have hg : DifferentiableAt ℝ g (f x) := ht.prodMk (((AngularPullback.smooth_normalize hn).differentiableAt (by simp)).comp _ hv)
  have hh : DifferentiableAt ℝ h (f x) := ht.prodMk (((AngularPullback.smooth_normalize (neg_ne_zero.mpr hn)).differentiableAt (by simp)).comp (f := fun y ↦ -v y) (f x) hv.neg)
  change Prism.pull f ((1/2:ℝ) • (Prism.pull g K + Prism.pull h K)) x = _
  rw [RayForms.pull_scalar,RayForms.pull_add,Pi.smul_apply,Pi.add_apply,Prism.pull_comp K hf hg,Prism.pull_comp K hf hh]
  rfl

abbrev Relative (m : ℕ) := ℝ × (Fin m → E)

def relative (t : X → ℝ) (v : X → Fin (m+1) → E) (x : X) : Relative m :=
  (t x,relativePositions (v x))

def point (j : Fin (m+1)) (r : Relative m) : E := Fin.cons (α := fun _ ↦ E) 0 r.2 j

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem point_relative (t : X → ℝ) (v : X → Fin (m+1) → E) (j : Fin (m+1)) (x : X) :
    point j (relative t v x) = v x j - v x 0 := by
  cases j using Fin.cases with
  | zero => simp [point]
  | succ j => rfl

theorem smooth_point (j : Fin (m+1)) : ContDiff ℝ ∞ (point j) := by
  cases j using Fin.cases with
  | zero => exact contDiff_const
  | succ j => exact (contDiff_apply ℝ (fun _ : Fin m ↦ E) j).comp contDiff_snd

theorem diff_relative {t : X → ℝ} {v : X → Fin (m+1) → E} {x : X} (ht : DifferentiableAt ℝ t x)
    (hv : ∀ j, DifferentiableAt ℝ (fun y ↦ v y j) x) : DifferentiableAt ℝ (relative t v) x :=
  ht.prodMk (differentiableAt_pi.mpr fun j ↦ (hv j.succ).sub (hv 0))

def edgeForms (K : ThreeForm (ℝ × E)) (t : X → ℝ) (v : X → Fin (m+1) → E) (a b : Fin e → Fin (m+1)) (x : X) :=
  fun j ↦ AngularPairBoundary.angular K t (fun y ↦ v y (b j) - v y (a j)) x

theorem relative_edge (K : ThreeForm (ℝ × E)) {t : X → ℝ} {v : X → Fin (m+1) → E} {x : X}
    (ht : DifferentiableAt ℝ t x) (hv : ∀ i, DifferentiableAt ℝ (fun y ↦ v y i) x) {i j : Fin (m+1)}
    (hd : v x i ≠ v x j) :
    Prism.pull (relative t v) (AngularPairBoundary.angular K Prod.fst (point j - point i)) x =
      AngularPairBoundary.angular K t (fun y ↦ v y j - v y i) x := by
  have he : (point j - point i) ∘ relative t v = (fun y ↦ v y j - v y i) := by
    funext y
    rw [Function.comp_apply,Pi.sub_apply,point_relative,point_relative]
    abel
  have hn := sub_ne_zero.mpr hd.symm
  have hn' : (point j - point i) (relative t v x) ≠ 0 := by
    change ((point j - point i) ∘ relative t v) x ≠ 0
    rwa [he]
  rw [pull_angular K (v := point j - point i) (diff_relative ht hv) differentiableAt_fst
    (((smooth_point j).sub (smooth_point i)).differentiable (by simp) _) hn',he]
  rfl

/-- The ordered product vanishes when the degree exceeds one time
coordinate plus the number of independent relative spatial coordinates. -/
theorem wedge_zero (K : ThreeForm (ℝ × E)) {t : X → ℝ} {v : X → Fin (m+1) → E}
    (a b : Fin e → Fin (m+1)) {x : X} (ht : DifferentiableAt ℝ t x)
    (hv : ∀ j, DifferentiableAt ℝ (fun y ↦ v y j) x) (hsep : ∀ j, v x (a j) ≠ v x (b j))
    (hd : 1 + m*4 < e*3) : edgeWedge (edgeForms K t v a b x) = 0 := by
  let L := fderiv ℝ (relative t v) x
  let forms (j : Fin e) := AngularPairBoundary.angular K Prod.fst (point (b j)-point (a j)) (relative t v x)
  have he : edgeForms K t v a b x = fun j ↦ (forms j).compContinuousLinearMap L := by
    funext j
    exact (relative_edge K ht hv (hsep j)).symm
  rw [he,edgeWedge_pullback]
  ext vs
  apply (edgeWedge forms).toAlternatingMap.map_linearDependent
  intro h
  have hf := h.fintype_card_le_finrank
  have hcard : Module.finrank ℝ (Relative m) < Fintype.card (Fin e × Fin 3) := by
    simpa [Relative,Module.finrank_prod,Module.finrank_pi_fintype,E,FixedDisk.V,Nat.mul_comm] using hd
  exact hcard.not_ge hf

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.AngularRank
