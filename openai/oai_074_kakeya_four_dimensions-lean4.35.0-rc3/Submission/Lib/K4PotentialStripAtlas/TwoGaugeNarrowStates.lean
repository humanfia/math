/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/TwoGaugeNarrowStates.lean.
   Original-law source/state export; earlier provenance retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.NarrowStateCertificates
import Submission.Lib.K4PotentialStripAtlas.CoordinateGauges

namespace Submission.Lib.K4PotentialStripAtlas.NarrowStateCertificates
open Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory MvPolynomial CoordinateGauges
open Submission.Lib.K4ChartLifting Submission.Lib.K4VelocityStrips

noncomputable section

def gaugeFrame (F : Frame) (i : Fin 2) : Frame := if i = 0 then F else swapFrame F

theorem gaugeFrame_q (F : Frame) (i : Fin 2) : (gaugeFrame F i).q = F.q := by
  unfold gaugeFrame
  split_ifs <;> rfl

theorem gaugeFrame_t0 (F : Frame) (i : Fin 2) : (gaugeFrame F i).t₀ = F.t₀ := by
  unfold gaugeFrame
  split_ifs <;> rfl

theorem gaugeFrame_det_unit (F : Frame) (hF : IsUnit F.D.det) (i : Fin 2) :
    IsUnit (gaugeFrame F i).D.det := by
  unfold gaugeFrame
  split_ifs
  · exact hF
  · rw [swapFrame_det]
    exact hF.neg

/-- Every actual original narrow strip, with either orientation, is covered
by the same fixed two-gauge finite template family. All witnesses are chosen
from the original state by its actual ball cap. -/
theorem two_gauge_finite_palette_covers_state (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) (A : Set Ω) (F : Frame), 0 < F.q → IsUnit F.D.det →
      ∀ (R : Quad) (P : MvPolynomial (Fin 3) ℝ)
        (Q G : Fin 2 → MvPolynomial (Fin 3) ℝ), R.totalDegree ≤ 2 → P.totalDegree ≤ q →
      (∀ i, NormalizedPotentialTests.normPotential (gaugeFrame F i) P = Q i + G i) →
      (∀ i, (Q i).totalDegree ≤ 2 ∧ (G i).totalDegree ≤ q) →
      ∀ (line : Ω → Line) (time intercept : Ω → ℝ) (n : ℕ), 0 < n →
      ∀ (K Kround B δbase δstrip r E : ℝ) (L : Fin 2 → ℝ) (cap : ENNReal),
      1 ≤ K → 1 ≤ Kround → 1 ≤ B → 2 * B ≤ K →
      (∀ i, 0 ≤ L i ∧ coeffL1 (G i) ≤ L i) →
      0 ≤ δbase → 0 ≤ δstrip → 2 * (δbase + 4 * δstrip + 2 * B * (n : ℝ)⁻¹) ≤ 1 →
      0 ≤ E → K⁻¹ ≤ r →
      (∀ p ∈ A, time p ∈ Icc (0 : ℝ) 1) →
      (∀ i p, p ∈ A → |((gaugeFrame F i).normTraj (line p)).2 3| ≤ B ∧
        |((gaugeFrame F i).normTraj (line p)).2 4| ≤ B) →
      (∀ i p, p ∈ A → ∀ j, |TrajectoryPlaneTemplates.nativeBase (gaugeFrame F i) (line p) (time p) j| ≤ B) →
      (∀ i p, p ∈ A → ∀ p', p' ∈ A → ∀ j,
        |TrajectoryPlaneTemplates.nativeBase (gaugeFrame F i) (line p) (time p) j -
          TrajectoryPlaneTemplates.nativeBase (gaugeFrame F i) (line p') (time p') j| ≤ δbase) →
      (∀ i c, μ (A ∩ {p | dist (CoarsePlaneAssignments.nativeVelocity (gaugeFrame F i) (line p)) c ≤
        2 * δstrip + 2 * r}) ≤ cap) →
      ((q + 1 : ℕ) : ENNReal) * cap < μ A →
      (∀ p ∈ A, ∀ t ∈ Icc F.t₀ (F.t₀ + F.q),
        |eval (point (line p) t) R - eval (fun j : Fin 3 => point (line p) t j.castSucc) P - intercept p| ≤ E) →
      ∀ (normal : Plane) (offset : ℝ), ‖normal‖ = 1 →
      (∀ p ∈ A, CoarsePlaneAssignments.nativeVelocity F (line p) ∈ affineStrip normal offset δstrip) →
      ∃ i : Fin 2, ∀ p ∈ A, ∃ c ∈ FiniteSlopePalette.codeRange Kround B,
        line p ∈ CoarsePlaneAssignments.assignment (gaugeFrame F i)
          (NormalizedPotentialTests.normPotential (gaugeFrame F i) P) q (FiniteSlopePalette.slope n)
          (C * K ^ (3 * q) * (E + 2 * L i * (1 + 2 * B) ^ q *
            (δbase + 4 * δstrip + 2 * B * (n : ℝ)⁻¹))) Kround c := by
  obtain ⟨C, hC, hc⟩ := finite_palette_covers_narrow_state q hq
  refine ⟨C, hC, ?_⟩
  intro Ω inst μ A F hFq hFD R P Q G hR hP hdecomp hdegree line time intercept n hn
    K Kround B δbase δstrip r E L cap hK hKr hB hBK hL hδbase hδstrip hsmall hE hr
    htime hvelocity hbase hnear hball hmass hfit normal offset hnormal hstrip
  obtain ⟨flip, a, b, ha, hgraph⟩ := exists_graph_strip_gauge normal hnormal offset δstrip hδstrip
  let i : Fin 2 := if flip then 1 else 0
  have hV (p : Ω) : CoarsePlaneAssignments.nativeVelocity (gaugeFrame F i) (line p) =
      if flip then swapPlane (CoarsePlaneAssignments.nativeVelocity F (line p))
        else CoarsePlaneAssignments.nativeVelocity F (line p) := by
    cases flip <;> simp [i, gaugeFrame, swapFrame_nativeVelocity]
  have hg (p : Ω) (hp : p ∈ A) :
      |((gaugeFrame F i).normTraj (line p)).2 4 -
        a * ((gaugeFrame F i).normTraj (line p)).2 3 - b| ≤ 2 * δstrip := by
    have hh := hgraph (CoarsePlaneAssignments.nativeVelocity F (line p)) (hstrip p hp)
    rw [← hV p] at hh
    exact hh
  refine ⟨i, ?_⟩
  have hq' : 0 < (gaugeFrame F i).q := by rwa [gaugeFrame_q]
  have hfit' : ∀ p ∈ A, ∀ t ∈ Icc (gaugeFrame F i).t₀
      ((gaugeFrame F i).t₀ + (gaugeFrame F i).q),
      |eval (point (line p) t) R - eval (fun j : Fin 3 => point (line p) t j.castSucc) P - intercept p| ≤ E := by
    simpa only [gaugeFrame_t0, gaugeFrame_q] using hfit
  have hh := hc μ A (gaugeFrame F i) hq' (gaugeFrame_det_unit F hFD i)
    R P (Q i) (G i) hR hP (hdecomp i) (hdegree i).1 (hdegree i).2
    line time intercept n hn K Kround B (L i) δbase (2 * δstrip) r a b E cap
    hK hKr hB hBK (hL i).1 (hL i).2 hδbase (by positivity) (by nlinarith) hE hr ha
    htime (hvelocity i) (hbase i) (hnear i) hg (hball i) hmass hfit'
  have he : δbase + 2 * (2 * δstrip) + 2 * B * (n : ℝ)⁻¹ =
      δbase + 4 * δstrip + 2 * B * (n : ℝ)⁻¹ := by ring
  simpa only [he] using hh

end

end Submission.Lib.K4PotentialStripAtlas.NarrowStateCertificates
