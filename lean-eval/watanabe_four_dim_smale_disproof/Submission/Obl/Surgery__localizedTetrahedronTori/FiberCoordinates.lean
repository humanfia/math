import Submission.Obl.Configuration__existsClutchingPropagator
import Submission.Obl.Surgery__localizedTetrahedronTori.Monodromy

/-! The smooth extension of a fiber change of coordinates to finite
collisions. Its derivative on the angular sphere is part of the change of
coordinates, including in parameter directions. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori

open Submission.Lib TetrahedronIntegral NormedSpace Set Filter
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff Manifold Topology

noncomputable section

/-- A change of coordinates smooth in the base and fixed on a common collar. -/
structure FiberCoordinates where
  map : Base → E ≃ₘ[ℝ] E
  smooth : ContDiff ℝ ∞ (fun z : Base × E ↦ map z.1 z.2)
  smooth_inv : ContDiff ℝ ∞ (fun z : Base × E ↦ (map z.1).symm z.2)
  collar : ∃ r < (1 : ℝ), ∀ q (x : E), r < ‖x‖ → map q x = x

namespace FiberCoordinates

def ofIsotopy {b : E ≃ₘ[ℝ] E} (H : MonodromyIsotopy b) : FiberCoordinates where
  map q := H.lift q.2
  smooth := H.smooth_lift.comp (f := fun z : Base × E ↦ (z.1.2,z.2)) (by fun_prop)
  smooth_inv := H.smooth_lift_inv.comp (f := fun z : Base × E ↦ (z.1.2,z.2)) (by fun_prop)
  collar := by
    obtain ⟨r, hr, h⟩ := H.lift_collar
    exact ⟨r, hr, fun q ↦ h q.2⟩

variable (g : FiberCoordinates)

def symm : FiberCoordinates where
  map q := (g.map q).symm
  smooth := g.smooth_inv
  smooth_inv := g.smooth
  collar := by
    obtain ⟨r,hr,h⟩ := g.collar
    refine ⟨r,hr,fun q x hx ↦ ?_⟩
    apply (g.map q).injective
    change g.map q ((g.map q).symm x) = g.map q x
    rw [Diffeomorph.apply_symm_apply, h q x hx]

def trans (h : FiberCoordinates) : FiberCoordinates where
  map q := (g.map q).trans (h.map q)
  smooth := h.smooth.comp (contDiff_fst.prodMk g.smooth)
  smooth_inv := g.smooth_inv.comp (contDiff_fst.prodMk h.smooth_inv)
  collar := by
    obtain ⟨r,hr,hg⟩ := g.collar
    obtain ⟨s,hs,hh⟩ := h.collar
    refine ⟨max r s, max_lt hr hs, fun q x hx ↦ ?_⟩
    change h.map q (g.map q x) = x
    rw [hg q x (lt_of_le_of_lt (le_max_left _ _) hx),
      hh q x (lt_of_le_of_lt (le_max_right _ _) hx)]

private def asDisk (q : Base) : FixedDisk.Space 4 := by
  let f : ContDiffMapSupportedIn E E ⊤ (FixedDisk.ball 4) :=
    ⟨fun x ↦ g.map q x - x, (g.map q).contDiff.sub contDiff_id, by
      intro x hx
      obtain ⟨r,hr,h⟩ := g.collar
      have Hx : 1 < ‖x‖ := by simpa [FixedDisk.ball, Metric.mem_closedBall] using hx
      simp [h q x (hr.trans Hx)]⟩
  exact ⟨f, g.map q, fun x ↦ by change _ = x + (g.map q x - x); abel⟩

private theorem eval_asDisk (q : Base) : FixedDisk.eval (g.asDisk q) = g.map q := by
  funext x
  change x + (g.map q x - x) = _
  abel

def derivative (q : Base) (x : E) : E →L[ℝ] E := fderiv ℝ (g.map q) x

theorem smooth_derivative : ContDiff ℝ ∞ (fun z : Base × E ↦ g.derivative z.1 z.2) := by
  have hg : ContDiff ℝ ∞ (Function.uncurry fun (w : Base × E) y ↦ g.map w.1 y) :=
    g.smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact hg.fderiv contDiff_snd (by simp)

theorem derivative_invertible (q : Base) (x : E) : (g.derivative q x).IsInvertible := by
  rw [derivative, ← g.eval_asDisk q]
  exact Configuration__existsClutchingPropagator.derivative_invertible _ _

def pair (z : PairChart) : PairChart := (z.1, g.map z.1 z.2.1, g.map z.1 z.2.2)

theorem smooth_pair : ContDiff ℝ ∞ g.pair :=
  contDiff_fst.prodMk ((g.smooth.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
    (g.smooth.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))

def vector (z : PolarChart) : E := chordDerivative (g.map z.1)
  (z.2.1 + (z.2.2.1/2) • z.2.2.2) (z.2.2.1/2) z.2.2.2

theorem smooth_vector : ContDiff ℝ ∞ g.vector := by
  apply contDiff_chordDerivative (f := fun z : PolarChart ↦ g.map z.1)
  · exact g.smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  all_goals fun_prop

theorem vector_ne_zero {z : PolarChart} (hu : z.2.2.2 ≠ 0) : g.vector z ≠ 0 := by
  rw [vector, ← g.eval_asDisk z.1]
  exact secant_ne_zero _ _ _ _ hu

theorem vector_collision (q : Base) (x u : E) :
    g.vector (q,x,0,u) = g.derivative q x u := by
  simp [vector, chordDerivative, derivative]

theorem smul_vector (z : PolarChart) :
    z.2.2.1 • g.vector z = g.map z.1 (z.2.1 + z.2.2.1 • z.2.2.2) - g.map z.1 z.2.1 := by
  obtain ⟨q,x,r,u⟩ := z
  have h := smul_secant (g.asDisk q) (x + (r/2) • u) (r/2) u
  rw [secant, g.eval_asDisk] at h
  have h₁ : x + (r/2) • u + (r/2) • u = x + r • u := by
    rw [add_assoc, ← add_smul]; ring_nf
  have h₂ : x + (r/2) • u - (r/2) • u = x := by abel
  simpa only [vector, show 2*(r/2) = r by ring, h₁, h₂] using h

/-- The length and direction of the image secant, in first-endpoint polar coordinates. -/
def polar (z : PolarChart) : PolarChart :=
  (z.1, g.map z.1 z.2.1, z.2.2.1 * ‖g.vector z‖, normalize (g.vector z))

theorem smoothAt_polar {z : PolarChart} (hu : z.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ g.polar z := by
  have hn := g.vector_ne_zero hu
  exact contDiffAt_fst.prodMk
    ((g.smooth.contDiffAt.comp z (contDiffAt_fst.prodMk (contDiffAt_fst.comp _ contDiffAt_snd))).prodMk
      ((contDiffAt_fst.comp _ (contDiffAt_snd.comp _ contDiffAt_snd) |>.mul
          (g.smooth_vector.contDiffAt.norm ℝ hn)).prodMk
        ((smooth_normalize hn).comp z g.smooth_vector.contDiffAt)))

theorem polar_pairPolar (z : PairChart) : g.polar (pairPolar z) = pairPolar (g.pair z) := by
  obtain ⟨q,x,y⟩ := z
  let d : E := y-x
  have h := g.smul_vector (pairPolar (q,x,y))
  change ‖d‖ • g.vector (pairPolar (q,x,y)) = g.map q (x + ‖d‖ • normalize d) - g.map q x at h
  rw [norm_smul_normalize, show x + d = y by dsimp [d]; abel] at h
  change (q,g.map q x,‖d‖ * ‖g.vector (pairPolar (q,x,y))‖, normalize (g.vector (pairPolar (q,x,y)))) =
    (q,g.map q x,‖g.map q y - g.map q x‖, normalize (g.map q y - g.map q x))
  by_cases hd : d = 0
  · have hy : y = x := sub_eq_zero.mp hd
    subst y
    simp [d, pairPolar, vector_collision]
  · rw [← h, norm_smul, Real.norm_of_nonneg (norm_nonneg _), normalize_smul_of_pos (norm_pos_iff.mpr hd)]

theorem interior_pull_polar (η : ThreeForm PolarChart) {z : PairChart} (hz : z.2.1 ≠ z.2.2) :
    interior (pull g.polar η) z = pull g.pair (interior η) z := by
  have hdir : (pairPolar z).2.2.2 ≠ 0 := by
    simpa [pairPolar] using sub_ne_zero.mpr hz.symm
  have hsep : (g.pair z).2.1 ≠ (g.pair z).2.2 := fun h ↦ hz ((g.map z.1).injective h)
  change pull pairPolar (pull g.polar η) z = pull g.pair (pull pairPolar η) z
  rw [pull_compose η ((smoothAt_pairPolar hz).differentiableAt (by simp))
      ((g.smoothAt_polar hdir).differentiableAt (by simp)),
    pull_compose η (g.smooth_pair.differentiable (by simp) _)
      ((smoothAt_pairPolar hsep).differentiableAt (by simp))]
  rw [show g.polar ∘ pairPolar = pairPolar ∘ g.pair from funext g.polar_pairPolar]

end FiberCoordinates

end

end Submission.Obl.Surgery__localizedTetrahedronTori
