-- Adapted from LOT o069/x0162, 9ead201, Submission/Obl/Surgery__normalizeFramedTorusPeriod/Slices.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Flux
import Submission.Obl.Surgery__localizedTetrahedronTori.SquareIntegrability
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.Integrability

namespace Submission.Obl.Surgery__localizedTetrahedronTori.Normalization

open Submission.Lib TetrahedronIntegral ClutchingCylinder
open Surgery__cutTorusClutchingPeriod.Panels
open Configuration__tetrahedronIntegralProduct.Comparison
open Configuration__existsClutchingPropagator (pull_eq_of_value)
open Set MeasureTheory
open scoped ContDiff

noncomputable section

abbrev Cube := ℝ × Base
def cube : Set Cube := Icc 0 1 ×ˢ square

def liftBase {X : Type*} (h : Base → Cube) (w : Base × X) : ℝ × Base × X :=
  ((h w.1).1,(h w.1).2,w.2)

theorem smooth_liftBase {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {h : Base → Cube}
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (liftBase (X := X) h) :=
  (hh.fst.comp contDiff_fst).prodMk ((hh.snd.comp contDiff_fst).prodMk contDiff_snd)

def sliced (A : ThreeForm Polars) (h : Base → Cube) := pull (liftBase h) A

theorem interior_sliced (A : ThreeForm Polars) {h : Base → Cube} (hh : ContDiff ℝ ∞ h)
    {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    interior (sliced A h) z = pull (liftBase h) (pairForm A) z :=
  CylinderExchange.pull_commute A rfl (LocalPropagator.smooth_polarCoords hd)
    (smooth_liftBase hh).contDiffAt (smooth_liftBase hh).contDiffAt (CylinderExchange.smooth_coords hd)

theorem pull_interior_sliced {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (A : ThreeForm Polars)
    {h : Base → Cube} (hh : ContDiff ℝ ∞ h) {f : X → PairChart} {z : X}
    (hf : DifferentiableAt ℝ f z) (hd : (f z).2.1 ≠ (f z).2.2) :
    pull f (interior (sliced A h)) z = pull (liftBase h ∘ f) (pairForm A) z :=
  (pull_eq_of_value f (interior_sliced A hh hd)).trans (pull_comp_at _ hf ((smooth_liftBase hh).differentiable (by simp) _))

def swapPair (w : PairChart) := (w.1,w.2.swap)
theorem smooth_swapPair : ContDiff ℝ ∞ swapPair := by unfold swapPair Prod.swap; fun_prop

theorem Cylinder.squareForm {A} (H : Cylinder A) {h : Base → Cube} (hh : ContDiff ℝ ∞ h)
    (hm : MapsTo h square cube) : Nonempty {B : SquarePairForm // B.form = sliced A h} := by
  let V : SquareCoordinates := ⟨H.position.position ∘ liftBase h,H.position.smooth.comp (smooth_liftBase hh),
    fun q hq y hy ↦ H.position.outside _ _ (hm hq).2 _ hy⟩
  refine ⟨⟨⟨V,sliced A h,?_,?_,?_⟩,rfl⟩⟩
  · intro z hq hr hu
    exact AngularPullback.contDiffAt_pull (smooth_liftBase hh).contDiffAt (H.smooth _ (hm hq).1 _ (hm hq).2 hr hu)
  · intro z hq hd
    change pull swapPair _ z = _
    rw [pull_interior_sliced A hh (f := swapPair) (smooth_swapPair.differentiable (by simp) _) hd.symm,
      interior_sliced A hh hd]
    change pull (CylinderExchange.exchangePair ∘ liftBase h) _ z = _
    rw [← pull_comp_at _ ((smooth_liftBase hh).differentiable (by simp) _)
      (CylinderExchange.smooth_exchangePair.differentiable (by simp) _)]
    exact pull_eq_of_value _ (H.symmetric _ (hm hq).1 (hm hq).2 hd)
  · obtain ⟨R,hR,he⟩ := H.exterior
    refine ⟨R,hR,?_⟩
    intro z hq hd hfar
    have hv := he (liftBase h z) (hm hq).1 (hm hq).2 hd hfar
    rw [angular_constantAngular differentiableAt_fst (H.position.smooth_chord.differentiable (by simp) _)] at hv
    rw [interior_sliced A hh hd,pull_eq_of_value _ hv,pull_comp_at _ ((smooth_liftBase hh).differentiable (by simp) _)
      (H.position.smooth_chord.differentiable (by simp) _)]
    rfl

theorem Cylinder.integrable_sliced {A} (H : Cylinder A) {h : Base → Cube} (hh : ContDiff ℝ ∞ h)
    (hm : MapsTo h square cube) : IntegrableOn (density (sliced A h)) configurations := by
  obtain ⟨B,hB⟩ := H.squareForm hh hm
  exact SquareIntegrability.of_form B (sliced A h) hB

namespace Face

def base (i : Fin 3) (b : ℝ) (q : Base) : Cube :=
  if i = 0 then (b,q) else if i = 1 then (q.1,b,q.2) else (q.1,q.2,b)

theorem smooth_base (i : Fin 3) (b : ℝ) : ContDiff ℝ ∞ (base i b) := by
  unfold base
  split_ifs <;> fun_prop

theorem maps_base (i : Fin 3) {b : ℝ} (hb : b ∈ Icc 0 1) : MapsTo (base i b) square cube := by
  intro q hq
  fin_cases i
  · exact ⟨hb,hq⟩
  · exact ⟨hq.1,hb,hq.2⟩
  · exact ⟨hq.1,hq.2,hb⟩

end Face
end
end Submission.Obl.Surgery__localizedTetrahedronTori.Normalization
