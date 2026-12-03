/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/NarrowStateCertificates.lean.
   Actual witness/polynomial certificate export; earlier provenance retained. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.GraphPencilWitnesses
import Submission.Lib.K4PotentialStripAtlas.FiniteSlopePalette

namespace Submission.Lib.K4PotentialStripAtlas.NarrowStateCertificates
open Submission.Lib.K4PotentialPlaneMenus

open MvPolynomial Set MeasureTheory
open Submission.Lib.K4ChartLifting

noncomputable section

/-- An actual narrow state of the original law is covered by a genuine
whole-trajectory plane template. The angular cap chooses actual witnesses;
no posterior normalization, prescribed witnesses, or coefficient envelope
is substituted for the original source. -/
theorem midpoint_certificate_of_narrow_state (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) (A : Set Ω) (F : Frame), 0 < F.q → IsUnit F.D.det →
      ∀ (R : Quad) (P Q G : MvPolynomial (Fin 3) ℝ), R.totalDegree ≤ 2 → P.totalDegree ≤ q →
      NormalizedPotentialTests.normPotential F P = Q + G → Q.totalDegree ≤ 2 → G.totalDegree ≤ q →
      ∀ (line : Ω → Line) (time intercept : Ω → ℝ) (K B L δbase δstrip r a af b ζ E : ℝ)
      (cap : ENNReal),
      1 ≤ K → 1 ≤ B → 2 * B ≤ K → 0 ≤ L → coeffL1 G ≤ L →
      0 ≤ δbase → 0 ≤ δstrip → 0 ≤ ζ → 2 * (δbase + 2 * δstrip + 2 * B * ζ) ≤ 1 →
      0 ≤ E → K⁻¹ ≤ r → |a| ≤ 1 → |af - a| ≤ ζ →
      (∀ p ∈ A, time p ∈ Icc (0 : ℝ) 1) →
      (∀ p ∈ A, |(F.normTraj (line p)).2 3| ≤ B ∧ |(F.normTraj (line p)).2 4| ≤ B) →
      (∀ p ∈ A, ∀ j, |TrajectoryPlaneTemplates.nativeBase F (line p) (time p) j| ≤ B) →
      (∀ p ∈ A, ∀ p' ∈ A, ∀ j,
        |TrajectoryPlaneTemplates.nativeBase F (line p) (time p) j -
          TrajectoryPlaneTemplates.nativeBase F (line p') (time p') j| ≤ δbase) →
      (∀ p ∈ A, |(F.normTraj (line p)).2 4 - a * (F.normTraj (line p)).2 3 - b| ≤ δstrip) →
      (∀ c : Plane, μ (A ∩ {p | dist (CoarsePlaneAssignments.nativeVelocity F (line p)) c ≤ δstrip + 2 * r}) ≤ cap) →
      ((q + 1 : ℕ) : ENNReal) * cap < μ A →
      (∀ p ∈ A, ∀ t ∈ Icc F.t₀ (F.t₀ + F.q),
        |eval (point (line p) t) R - eval (fun j : Fin 3 => point (line p) t j.castSucc) P - intercept p| ≤ E) →
      ∀ p0 ∈ A, line p0 ∈ TrajectoryPlaneTemplates.midpointPlaneGood F
        (NormalizedPotentialTests.normPotential F P) q ![1, af]
        (C * K ^ (3 * q) *
          (E + 2 * L * (1 + 2 * B) ^ q * (δbase + 2 * δstrip + 2 * B * ζ))) := by
  obtain ⟨C, hC, hcert⟩ := ObservedPencilCertificates.midpoint_certificate_of_actual_pencil q hq
  refine ⟨C, hC, ?_⟩
  intro Ω inst μ A F hFq hFD R P Q G hR hP hdecomp hQ hG line time intercept K B L
    δbase δstrip r a af b ζ E cap hK hB hBK hL hGL hδbase hδstrip hζ hsmall hE hr ha haf
    htime hvelocity hbase hnear hstrip hball hmass hfit p0 hp0
  classical
  let V (p : Ω) := CoarsePlaneAssignments.nativeVelocity F (line p)
  have hstrip' (p : Ω) (hp : p ∈ A) : |V p 1 - a * V p 0 - b| ≤ δstrip := hstrip p hp
  obtain ⟨p, hpA, hpsep⟩ := GraphPencilWitnesses.graph_pencil_witnesses_of_ball_cap μ A V
    a b δstrip r cap ha hstrip' hball (q + 1) hmass
  let v (i : Fin (q + 1)) := V (p i) 0 - V p0 0
  let δ := δbase + 2 * δstrip + 2 * B * ζ
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hv (i : Fin (q + 1)) : |v i| ≤ K :=
    ((abs_sub _ _).trans ((add_le_add (hvelocity (p i) (hpA i)).1 (hvelocity p0 hp0).1).trans_eq
      (by ring))).trans hBK
  have hsep (i j : Fin (q + 1)) (hij : i ≠ j) : K⁻¹ ≤ |v i - v j| := by
    have he : v i - v j = V (p i) 0 - V (p j) 0 := by dsimp only [v]; ring
    rw [he]
    exact hr.trans (hpsep i j hij).le
  have hsize (i : Fin (q + 1)) (j : Fin 3) :
      |TrajectoryPlaneTemplates.nativeBase F (line (p i)) (time (p i)) j| ≤ B ∧
      |TrajectoryPlaneTemplates.nativeDirection F (line (p i)) j| ≤ B := by
    refine ⟨hbase (p i) (hpA i) j, ?_⟩
    fin_cases j
    · simpa [TrajectoryPlaneTemplates.nativeDirection, PolynomialOwnRows.lineDirection] using hB
    · exact (hvelocity (p i) (hpA i)).1
    · exact (hvelocity (p i) (hpA i)).2
  have hclose (i : Fin (q + 1)) (j : Fin 3) :
      |TrajectoryPlaneTemplates.nativeBase F (line p0) (time p0) j -
        TrajectoryPlaneTemplates.nativeBase F (line (p i)) (time (p i)) j| ≤ δ ∧
      |TrajectoryPlaneTemplates.nativeDirection F (line p0) j +
        v i * (![0, (![1, af] : Fin 2 → ℝ) 0, (![1, af] : Fin 2 → ℝ) 1] : Fin 3 → ℝ) j -
        TrajectoryPlaneTemplates.nativeDirection F (line (p i)) j| ≤ δ := by
    refine ⟨(hnear p0 hp0 (p i) (hpA i) j).trans (by
      have hh : 0 ≤ 2 * δstrip + 2 * B * ζ := by positivity
      dsimp only [δ]
      linarith), ?_⟩
    fin_cases j
    · change |(1 : ℝ) + v i * 0 - 1| ≤ δ
      simpa using hδ
    · change |(F.normTraj (line p0)).2 3 + v i * 1 - (F.normTraj (line (p i))).2 3| ≤ δ
      simpa [v, V, CoarsePlaneAssignments.nativeVelocity] using hδ
    · have hh := GraphPencilWitnesses.graph_pencil_direction_error haf
        (hvelocity (p i) (hpA i)).1 (hvelocity p0 hp0).1 (hstrip' (p i) (hpA i)) (hstrip' p0 hp0)
      have hh' : |TrajectoryPlaneTemplates.nativeDirection F (line p0) 2 +
          v i * (![0, (![1, af] : Fin 2 → ℝ) 0, (![1, af] : Fin 2 → ℝ) 1] : Fin 3 → ℝ) 2 -
          TrajectoryPlaneTemplates.nativeDirection F (line (p i)) 2| ≤ 2 * δstrip + 2 * B * ζ := hh
      exact hh'.trans (by dsimp only [δ]; linarith)
  exact hcert F hFq hFD R P Q G hR hP hdecomp hQ hG (line p0) (time p0) ![1, af]
    (fun i => line (p i)) (fun i => time (p i)) v (fun i => intercept (p i)) K B L δ E
    (htime p0 hp0) (fun i => htime (p i) (hpA i)) hK hB0 hL hδ hsmall hE hGL hv hsep hsize hclose
    (fun i => hfit (p i) (hpA i))

/-- A FIXED finite polynomial template family covers every actual row of
an original narrow state. The direction palette is chosen before the state;
no source- or state-dependent plane coefficients occur in the chart format. -/
theorem finite_palette_covers_narrow_state (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) (A : Set Ω) (F : Frame), 0 < F.q → IsUnit F.D.det →
      ∀ (R : Quad) (P Q G : MvPolynomial (Fin 3) ℝ), R.totalDegree ≤ 2 → P.totalDegree ≤ q →
      NormalizedPotentialTests.normPotential F P = Q + G → Q.totalDegree ≤ 2 → G.totalDegree ≤ q →
      ∀ (line : Ω → Line) (time intercept : Ω → ℝ) (n : ℕ), 0 < n →
      ∀ (K Kround B L δbase δstrip r a b E : ℝ) (cap : ENNReal),
      1 ≤ K → 1 ≤ Kround → 1 ≤ B → 2 * B ≤ K → 0 ≤ L → coeffL1 G ≤ L →
      0 ≤ δbase → 0 ≤ δstrip → 2 * (δbase + 2 * δstrip + 2 * B * (n : ℝ)⁻¹) ≤ 1 →
      0 ≤ E → K⁻¹ ≤ r → |a| ≤ 1 →
      (∀ p ∈ A, time p ∈ Icc (0 : ℝ) 1) →
      (∀ p ∈ A, |(F.normTraj (line p)).2 3| ≤ B ∧ |(F.normTraj (line p)).2 4| ≤ B) →
      (∀ p ∈ A, ∀ j, |TrajectoryPlaneTemplates.nativeBase F (line p) (time p) j| ≤ B) →
      (∀ p ∈ A, ∀ p' ∈ A, ∀ j,
        |TrajectoryPlaneTemplates.nativeBase F (line p) (time p) j -
          TrajectoryPlaneTemplates.nativeBase F (line p') (time p') j| ≤ δbase) →
      (∀ p ∈ A, |(F.normTraj (line p)).2 4 - a * (F.normTraj (line p)).2 3 - b| ≤ δstrip) →
      (∀ c : Plane, μ (A ∩ {p | dist (CoarsePlaneAssignments.nativeVelocity F (line p)) c ≤ δstrip + 2 * r}) ≤ cap) →
      ((q + 1 : ℕ) : ENNReal) * cap < μ A →
      (∀ p ∈ A, ∀ t ∈ Icc F.t₀ (F.t₀ + F.q),
        |eval (point (line p) t) R - eval (fun j : Fin 3 => point (line p) t j.castSucc) P - intercept p| ≤ E) →
      ∀ p ∈ A, ∃ c ∈ FiniteSlopePalette.codeRange Kround B,
        line p ∈ CoarsePlaneAssignments.assignment F (NormalizedPotentialTests.normPotential F P) q
          (FiniteSlopePalette.slope n)
          (C * K ^ (3 * q) * (E + 2 * L * (1 + 2 * B) ^ q *
            (δbase + 2 * δstrip + 2 * B * (n : ℝ)⁻¹))) Kround c := by
  obtain ⟨C, hC, hcert⟩ := midpoint_certificate_of_narrow_state q hq
  refine ⟨C, hC, ?_⟩
  intro Ω inst μ A F hFq hFD R P Q G hR hP hdecomp hQ hG line time intercept n hn
    K Kround B L δbase δstrip r a b E cap hK hKround hB hBK hL hGL hδbase hδstrip hsmall hE hr ha
    htime hvelocity hbase hnear hstrip hball hmass hfit p hp
  obtain ⟨i, hi⟩ := FiniteSlopePalette.exists_close_slope hn a ha
  have hg := hcert μ A F hFq hFD R P Q G hR hP hdecomp hQ hG line time intercept
    K B L δbase δstrip r a (FiniteSlopePalette.slope n i) b (n : ℝ)⁻¹ E cap
    hK hB hBK hL hGL hδbase hδstrip (by positivity) hsmall hE hr ha hi
    htime hvelocity hbase hnear hstrip hball hmass hfit p hp
  let s := FiniteSlopePalette.slope n i
  let b0 := (F.normTraj (line p)).2 4 - s * (F.normTraj (line p)).2 3
  have hs : |s| ≤ 1 := FiniteSlopePalette.slope_abs_le_one hn i
  have hb0 : |b0| ≤ 2 * B := by
    have hprod : |s * (F.normTraj (line p)).2 3| ≤ B := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul hs (hvelocity p hp).1 (abs_nonneg _) zero_le_one
    exact (abs_sub _ _).trans ((add_le_add (hvelocity p hp).2 hprod).trans_eq (by ring))
  refine ⟨(⌊Kround * s⌋, ⌊Kround * b0⌋),
    FiniteSlopePalette.rounded_code_mem Kround B s b0 hKround (zero_le_one.trans hB) hs hb0, i, rfl, hg, ?_⟩
  rw [CoarsePlaneAssignments.eval_interceptPolynomial]

end

end Submission.Lib.K4PotentialStripAtlas.NarrowStateCertificates
