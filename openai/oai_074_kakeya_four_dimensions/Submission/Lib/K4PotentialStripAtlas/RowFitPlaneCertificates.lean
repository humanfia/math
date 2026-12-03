/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/RowFitPlaneCertificates.lean.
   Actual witness/polynomial certificate export; earlier provenance retained. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.OriginalQuadraticRows
import Submission.Lib.K4PotentialStripAtlas.NearbyPencilPlanes

namespace Submission.Lib.K4PotentialStripAtlas.RowFitPlaneCertificates
open Submission.Lib.K4PotentialPlaneMenus

open MvPolynomial Set
open Submission.Lib.K4ChartLifting

noncomputable section

/-- Arbitrary actual signed quadratic row fits produce a formatted
whole-trajectory plane certificate. The quadratic fits may differ on
every witness, including those from time-weighted constant fits. -/
theorem midpoint_certificate_of_native_row_fits (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Frame),
      ∀ (P Q G : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ q →
      P = Q + G → Q.totalDegree ≤ 2 → G.totalDegree ≤ q →
      ∀ (target : Line) (τ : ℝ) (e : Fin 2 → ℝ)
      (line : Fin (q + 1) → Line) (time v : Fin (q + 1) → ℝ) (K B L δ E : ℝ),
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
      (∀ i, ∃ fit : Polynomial ℝ, fit.natDegree ≤ 2 ∧
        ∀ t ∈ Icc (-1 : ℝ) 1,
          |eval (fun j => TrajectoryPlaneTemplates.nativeBase F (line i) (time i) j +
            t * TrajectoryPlaneTemplates.nativeDirection F (line i) j) P - fit.eval t| ≤ E) →
      target ∈ TrajectoryPlaneTemplates.midpointPlaneGood F
        P q e
        (C * K ^ (3 * q) * (E + 2 * L * (1 + 2 * B) ^ q * δ)) := by
  obtain ⟨Cp, hCp, hplane⟩ := NearbyPencilPlanes.plane_tail_of_nearby_quadratic_rows q hq
  obtain ⟨Ct, hCt, hmid⟩ := TrajectoryPlaneTemplates.midpointPlaneGood_of_current_tail q hq
  refine ⟨Ct * Cp, by positivity, ?_⟩
  intro F P Q G hP hdecomp hQ hG target τ e line time v K B L δ E
    hτ htime hK hB hL hδ hδ1 hE hGL hv hsep hsize hclose hfit
  classical
  choose fit hfitdeg hfitrow using hfit
  let base (i : Fin (q + 1)) := TrajectoryPlaneTemplates.nativeBase F (line i) (time i)
  let dir (i : Fin (q + 1)) := TrajectoryPlaneTemplates.nativeDirection F (line i)
  let fitG (i : Fin (q + 1)) := fit i - lineRestrR Q (base i) (dir i)
  have hfitGdeg (i : Fin (q + 1)) : (fitG i).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (hfitdeg i) ((natDegree_lineRestrR_le _ _ _).trans hQ))
  have hfitGrow (i : Fin (q + 1)) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      |eval (fun j => base i j + t * dir i j) G - (fitG i).eval t| ≤ E := by
    have he := congrArg (eval (fun j => base i j + t * dir i j)) hdecomp
    simp only [map_add] at he
    have hh := hfitrow i t ht
    have hid : eval (fun j => base i j + t * dir i j) G - (fitG i).eval t =
        eval (fun j => base i j + t * dir i j) P -
          (fit i).eval t := by
      simp only [fitG, Polynomial.eval_sub, eval_lineRestrR]
      rw [he]
      ring
    rw [hid]
    exact hh
  have htail := hplane P Q G hdecomp hQ hG
    (TrajectoryPlaneTemplates.nativeBase F target τ) (TrajectoryPlaneTemplates.nativeDirection F target)
    ![0, e 0, e 1] base dir v fitG K B L δ (E) hK hB hL hδ hδ1 (by positivity) hGL
    hfitGdeg hv hsep hsize hclose hfitGrow
  have hh := hmid F P
    hP e
    (Cp * K ^ (3 * q) * (E + 2 * L * (1 + 2 * B) ^ q * δ)) (by positivity)
    target τ hτ htail
  simpa only [mul_assoc] using hh

end

end Submission.Lib.K4PotentialStripAtlas.RowFitPlaneCertificates
