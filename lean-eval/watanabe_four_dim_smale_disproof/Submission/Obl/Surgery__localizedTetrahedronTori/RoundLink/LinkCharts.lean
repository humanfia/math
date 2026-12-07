-- Adapted from LOT o012/x0027, fe75cf2, Submission/Obl/Surgery__nonzeroClutchedTetrahedronIntegral/LinkCharts.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink.IntrinsicLink
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Local angle coordinates on the linked circle and two-sphere

Choosing the reference ray at the point in question makes both phase
coordinates smooth near any point other than a sphere pole.
-/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

private def circlePhase (p : LinkPair) : ℂ := ⟨p.1 0,p.1 1⟩

def parallelPhase (p : LinkPair) : ℂ := ⟨p.2 1,p.2 2⟩

private theorem circlePhase_smooth : ContDiff ℝ ∞ circlePhase :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((((EuclideanSpace.proj (0 : Fin 2)).contDiff.comp contDiff_fst).prodMk
      ((EuclideanSpace.proj (1 : Fin 2)).contDiff.comp contDiff_fst)))

theorem parallelPhase_smooth : ContDiff ℝ ∞ parallelPhase :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (((EuclideanSpace.proj (1 : Fin 3)).contDiff.comp contDiff_snd).prodMk
      ((EuclideanSpace.proj (2 : Fin 3)).contDiff.comp contDiff_snd))

private def angleAt (c z : ℂ) : ℝ := (z/c).arg + c.arg

-- The argument lemma is adapted from the same commit, MeridianArea.lean.
private theorem arg_smooth {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ Complex.arg z := by
  rw [show Complex.arg = (fun w : ℂ ↦ (Complex.log w).im) from funext fun w ↦ (Complex.log_im w).symm]
  exact Complex.imCLM.contDiff.contDiffAt.comp z ((Complex.contDiffAt_log hz).restrict_scalars ℝ)

private theorem angleAt_smooth {c : ℂ} (hc : c ≠ 0) : ContDiffAt ℝ ∞ (angleAt c) c := by
  have h : c / c ∈ Complex.slitPlane := by simp [hc,Complex.one_mem_slitPlane]
  exact ((arg_smooth h).comp (f := fun z : ℂ ↦ z/c) c (contDiffAt_id.div_const c)).add contDiffAt_const

private theorem angleAt_values {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0) :
    cos (angleAt c z) = z.re / ‖z‖ ∧ sin (angleAt c z) = z.im / ‖z‖ := by
  have h : (angleAt c z : Real.Angle) = (z.arg : Real.Angle) := by
    rw [angleAt,Real.Angle.coe_add,Complex.arg_div_coe_angle hz hc,sub_add_cancel]
  exact ⟨(congrArg Real.Angle.cos h).trans (Complex.cos_arg hz),
    (congrArg Real.Angle.sin h).trans (Complex.sin_arg z)⟩

private theorem circlePhase_norm {p : LinkPair} (hp : p ∈ linkDomain) : ‖circlePhase p‖ = 1 := by
  have h := Complex.sq_norm (circlePhase p)
  rw [Complex.normSq_apply] at h
  change ‖circlePhase p‖ ^ 2 = p.1 0 * p.1 0 + p.1 1 * p.1 1 at h
  nlinarith [(unit_equations hp).1,norm_nonneg (circlePhase p)]

private theorem circlePhase_ne {p : LinkPair} (hp : p ∈ linkDomain) : circlePhase p ≠ 0 := by
  intro h
  simpa [h] using circlePhase_norm hp

private theorem parallelPhase_sq {p : LinkPair} (hp : p ∈ linkDomain) :
    ‖parallelPhase p‖^2 = (1-p.2 0)*(2-(1-p.2 0)) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  change p.2 1 * p.2 1 + p.2 2 * p.2 2 = _
  linarith only [(unit_equations hp).2]

/-- The regular height interval is exactly the condition that the sphere
point does not lie at a pole. -/
theorem height_regular {p : LinkPair} (hp : p ∈ linkDomain) (hr : parallelPhase p ≠ 0) :
    1-p.2 0 ∈ Ioo (0:ℝ) 2 := by
  have h := parallelPhase_sq hp
  have hpos := sq_pos_of_pos (norm_pos_iff.mpr hr)
  constructor <;> nlinarith [sq_nonneg (1-p.2 0),sq_nonneg (1+p.2 0)]

def linkAnglesAt (p q : LinkPair) : LinkCoordinates :=
  ![angleAt (circlePhase p) (circlePhase q), 1-q.2 0, angleAt (parallelPhase p) (parallelPhase q)]

theorem linkAnglesAt_smooth {p : LinkPair} (hp : p ∈ linkDomain) (hr : parallelPhase p ≠ 0) :
    ContDiffAt ℝ ∞ (linkAnglesAt p) p := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact (angleAt_smooth (circlePhase_ne hp)).comp p circlePhase_smooth.contDiffAt
  · change ContDiffAt ℝ ∞ (fun q : LinkPair ↦ 1 - q.2 0) p
    fun_prop
  · exact (angleAt_smooth hr).comp p parallelPhase_smooth.contDiffAt

theorem linkAnglesAt_param {p q : LinkPair} (hp : p ∈ linkDomain) (hq : q ∈ linkDomain)
    (hp' : parallelPhase p ≠ 0) (hq' : parallelPhase q ≠ 0) :
    linkParameters (linkAnglesAt p q) = q := by
  obtain ⟨hc,hs⟩ := angleAt_values (circlePhase_ne hp) (circlePhase_ne hq)
  rw [circlePhase_norm hq,div_one] at hc hs
  obtain ⟨hc',hs'⟩ := angleAt_values hp' hq'
  have hρ : latitudeRadius (1-q.2 0) = ‖parallelPhase q‖ := by
    rw [latitudeRadius,← parallelPhase_sq hq,Real.sqrt_sq (norm_nonneg _)]
  have hn := norm_ne_zero_iff.mpr hq'
  apply Prod.ext
  · ext i
    fin_cases i
    · exact hc
    · exact hs
  · ext i
    fin_cases i
    · change 1-(1-q.2 0) = q.2 0
      ring
    · change latitudeRadius (1-q.2 0)*cos (angleAt (parallelPhase p) (parallelPhase q)) = q.2 1
      rw [hρ,hc']
      change ‖parallelPhase q‖ * (q.2 1 / ‖parallelPhase q‖) = q.2 1
      field_simp
    · change latitudeRadius (1-q.2 0)*sin (angleAt (parallelPhase p) (parallelPhase q)) = q.2 2
      rw [hρ,hs']
      change ‖parallelPhase q‖ * (q.2 2 / ‖parallelPhase q‖) = q.2 2
      field_simp

end

end Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink
