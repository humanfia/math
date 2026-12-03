/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/ObservedPencilCertificates.lean.
   Actual witness/polynomial certificate export; earlier provenance retained. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.OriginalQuadraticRows
import Submission.Lib.K4PotentialStripAtlas.NearbyPencilPlanes

namespace Submission.Lib.K4PotentialStripAtlas.ObservedPencilCertificates
open Submission.Lib.K4PotentialPlaneMenus

open MvPolynomial Set
open Submission.Lib.K4ChartLifting

noncomputable section

/-- Actual original rows in a nearby velocity pencil produce a genuine
formatted whole-trajectory plane certificate for the target row. Every
fit is derived from the frozen own-intercept inequality; the only height
entering its perturbation is the nonquadratic remainder's coefficient norm. -/
theorem midpoint_certificate_of_actual_pencil (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Frame), 0 < F.q → IsUnit F.D.det →
      ∀ (R : Quad) (P Q G : MvPolynomial (Fin 3) ℝ),
      R.totalDegree ≤ 2 → P.totalDegree ≤ q →
      NormalizedPotentialTests.normPotential F P = Q + G → Q.totalDegree ≤ 2 → G.totalDegree ≤ q →
      ∀ (target : Line) (τ : ℝ) (e : Fin 2 → ℝ)
      (line : Fin (q + 1) → Line) (time v intercept : Fin (q + 1) → ℝ) (K B L δ E : ℝ),
      τ ∈ Icc (0 : ℝ) 1 → (∀ i, time i ∈ Icc (0 : ℝ) 1) →
      1 ≤ K → 0 ≤ B → 0 ≤ L → 0 ≤ δ → 2 * δ ≤ 1 → 0 ≤ E → coeffL1 G ≤ L →
      (∀ i, |v i| ≤ K) → (∀ i j, i ≠ j → K⁻¹ ≤ |v i - v j|) →
      (∀ i j, |TrajectoryPlaneTemplates.nativeBase F (line i) (time i) j| ≤ B ∧
        |TrajectoryPlaneTemplates.nativeDirection F (line i) j| ≤ B) →
      (∀ i j, |TrajectoryPlaneTemplates.nativeBase F target τ j -
          TrajectoryPlaneTemplates.nativeBase F (line i) (time i) j| ≤ δ ∧
        |TrajectoryPlaneTemplates.nativeDirection F target j +
            v i * (![0, e 0, e 1] : Fin 3 → ℝ) j -
          TrajectoryPlaneTemplates.nativeDirection F (line i) j| ≤ δ) →
      (∀ i, ∀ t ∈ Icc F.t₀ (F.t₀ + F.q),
        |eval (point (line i) t) R -
          eval (fun j : Fin 3 => point (line i) t j.castSucc) P - intercept i| ≤ E) →
      target ∈ TrajectoryPlaneTemplates.midpointPlaneGood F
        (NormalizedPotentialTests.normPotential F P) q e
        (C * K ^ (3 * q) * (E + 2 * L * (1 + 2 * B) ^ q * δ)) := by
  obtain ⟨Cr, hCr, hrow⟩ := OriginalQuadraticRows.normalized_quadratic_fit q hq
  obtain ⟨Cp, hCp, hplane⟩ := NearbyPencilPlanes.plane_tail_of_nearby_quadratic_rows q hq
  obtain ⟨Ct, hCt, hmid⟩ := TrajectoryPlaneTemplates.midpointPlaneGood_of_current_tail q hq
  refine ⟨Ct * Cp * (Cr + 1), by positivity, ?_⟩
  intro F hFq hFD R P Q G hR hP hdecomp hQ hG target τ e line time v intercept K B L δ E
    hτ htime hK hB hL hδ hδ1 hE hGL hv hsep hsize hclose hfit
  classical
  choose fit hfitdeg hfitrow using fun i =>
    hrow F hFq hFD R P hR hP (line i) (intercept i) E hE (hfit i) (time i) (htime i)
  let base (i : Fin (q + 1)) := TrajectoryPlaneTemplates.nativeBase F (line i) (time i)
  let dir (i : Fin (q + 1)) := TrajectoryPlaneTemplates.nativeDirection F (line i)
  let fitG (i : Fin (q + 1)) := fit i - lineRestrR Q (base i) (dir i)
  have hfitGdeg (i : Fin (q + 1)) : (fitG i).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (hfitdeg i) ((natDegree_lineRestrR_le _ _ _).trans hQ))
  have hfitGrow (i : Fin (q + 1)) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      |eval (fun j => base i j + t * dir i j) G - (fitG i).eval t| ≤ Cr * E := by
    have he := congrArg (eval (fun j => base i j + t * dir i j)) hdecomp
    simp only [map_add] at he
    have hh := hfitrow i t ht
    have hid : eval (fun j => base i j + t * dir i j) G - (fitG i).eval t =
        eval (fun j => base i j + t * dir i j) (NormalizedPotentialTests.normPotential F P) -
          (fit i).eval t := by
      simp only [fitG, Polynomial.eval_sub, eval_lineRestrR]
      rw [he]
      ring
    rw [hid]
    exact hh
  have htail := hplane (NormalizedPotentialTests.normPotential F P) Q G hdecomp hQ hG
    (TrajectoryPlaneTemplates.nativeBase F target τ) (TrajectoryPlaneTemplates.nativeDirection F target)
    ![0, e 0, e 1] base dir v fitG K B L δ (Cr * E) hK hB hL hδ hδ1 (by positivity) hGL
    hfitGdeg hv hsep hsize hclose hfitGrow
  have htail' (m : Fin 2 →₀ ℕ) (hm : 3 ≤ m.degree) :
      |(affinePlaneRestriction (NormalizedPotentialTests.normPotential F P)
        (TrajectoryPlaneTemplates.nativeBase F target τ) (TrajectoryPlaneTemplates.nativeDirection F target)
        ![0, e 0, e 1]).coeff m| ≤
      Cp * (Cr + 1) * K ^ (3 * q) * (E + 2 * L * (1 + 2 * B) ^ q * δ) := by
    apply (htail m hm).trans
    have hh : Cr * E + 2 * L * (1 + 2 * B) ^ q * δ ≤
        (Cr + 1) * (E + 2 * L * (1 + 2 * B) ^ q * δ) := by nlinarith [mul_nonneg hCr.le (by positivity : 0 ≤ 2 * L * (1 + 2 * B) ^ q * δ)]
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ Cp * K ^ (3 * q))).trans_eq (by ring)
  have hh := hmid F (NormalizedPotentialTests.normPotential F P)
    ((NormalizedPotentialTests.normPotential_degree F P).trans hP) e
    (Cp * (Cr + 1) * K ^ (3 * q) * (E + 2 * L * (1 + 2 * B) ^ q * δ)) (by positivity)
    target τ hτ htail'
  convert hh using 1 <;> ring

end

end Submission.Lib.K4PotentialStripAtlas.ObservedPencilCertificates
