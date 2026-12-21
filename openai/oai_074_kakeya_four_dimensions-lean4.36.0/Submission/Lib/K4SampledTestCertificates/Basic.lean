/- Adapted from: here:o267
   Session x1028, commit 8a8078b5, analytic definitions/packaging.
   Those files retain earlier provenance from here:o143, session x0487
   with x0491, commit36234c36 (the corresponding Analytic modules). -/
import Mathlib

namespace Submission.Lib.K4SampledTestCertificates

noncomputable section

open MeasureTheory MvPolynomial

abbrev Line := ℕ × (Fin 6 → ℝ)
abbrev Event := Line × ℝ
abbrev Base := EuclideanSpace ℝ (Fin 3)
abbrev Poly := MvPolynomial (Fin 4) ℝ

def graphPoint (l : Line) (t : ℝ) : Fin 4 → ℝ :=
  ![t, l.2 0 + t * l.2 3, l.2 1 + t * l.2 4, l.2 2 + t * l.2 5]

/-- The problem's dyadic thickness, including its prescribed floor. -/
def dyadicThickness (N r : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(⌊r * Real.log N / Real.log 2⌋ : ℤ))

def coordinateMap (c : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (B : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![c 0 + ∑ j : Fin 3, M 0 j * x j.castSucc,
    c 1 + ∑ j : Fin 3, M 1 j * x j.castSucc,
    c 2 + ∑ j : Fin 3, M 2 j * x j.castSucc,
    B * x 3]

def pointOfCoordinates (x : Fin 4 → ℝ) : Base × ℝ :=
  (WithLp.toLp 2 (fun i : Fin 3 => x i.castSucc), x 3)

lemma coordinates_pointOfCoordinates (x : Fin 4 → ℝ) :
    ![(pointOfCoordinates x).1 0, (pointOfCoordinates x).1 1,
      (pointOfCoordinates x).1 2, (pointOfCoordinates x).2] = x := by
  funext i
  fin_cases i <;> rfl

def restorationRemezFactor (eta : ℝ) : ℝ := (24/eta)^2

def HasRealExtension (D : ℕ) (f : Base → ℝ) : Prop :=
  ∃ (F : EuclideanSpace ℂ (Fin 3) → ℂ) (P : MvPolynomial (Fin 4) ℂ),
    P ≠ 0 ∧ P.totalDegree ≤ D ∧
    ContDiffOn ℂ ⊤ F (Metric.ball 0 4) ∧
    (∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 3)) 4,
      eval (Fin.snoc (fun i : Fin 3 => z i) (F z)) P = 0) ∧
    ∀ x ∈ Metric.ball (0 : Base) 4,
      F (WithLp.toLp 2 (fun i : Fin 3 => (x i : ℂ))) = (f x : ℂ)

def RawBranchData (Cloc J D : ℕ) (A Z a b h s : ℝ) (S : Poly) (f : Base → ℝ) (p : Fin 7 → Base) (E : Set Base) : Prop :=
  (2 ≤ A) ∧
    (A ^ (J + 1) ≤ Z) ∧
    (0 < b) ∧
    (b ≤ a) ∧
    (a ≤ 1) ∧
    (0 < h) ∧
    (h * (A ^ (J + 1)) ^ Cloc ≤ b / a) ∧
    (0 ≤ s) ∧
    (b⁻¹ ≤ Z) ∧
    (S.totalDegree ≤ 2) ∧
    (∀ e, |S.coeff e| ≤ Z) ∧
    (∀ u : Base, ∀ w : ℝ,
    |eval ![u 0, u 1, u 2, w] (pderiv 3 (pderiv 3 S))| ≤ A / a) ∧
    (ContDiffOn ℝ 6 f (Metric.ball 0 3)) ∧
    (|f 0| ≤ Z) ∧
    (‖fderiv ℝ f 0‖ ≤ Z) ∧
    (‖iteratedFDeriv ℝ 2 f 0‖ ≤ Z) ∧
    (∀ (c : ℝ) (L : Base →L[ℝ] ℝ),
    ∃ u ∈ Metric.closedBall (0 : Base) 1, s ≤ |f u - c - L u|) ∧
    (∀ ε : ℝ, s < ε →
    ∃ (c : ℝ) (L : Base →L[ℝ] ℝ),
      ∀ u ∈ Metric.closedBall (0 : Base) 1, |f u - c - L u| ≤ ε) ∧
    (∀ i, p i 0 = 1 ∧ ‖p i‖ ≤ A) ∧
    (∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
    A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![p i, p j, p k] r) t)|) ∧
    (MeasurableSet E) ∧
    (E ⊆ Metric.closedBall (0 : Base) 1) ∧
    (ENNReal.ofReal A⁻¹ ≤ volume E) ∧
    (HasRealExtension D f) ∧
    (∀ i : Fin 7,
    HasRealExtension D (fun v => iteratedFDeriv ℝ 2 f v (fun _ => p i))) ∧
    (HasRealExtension D
    (fun v => eval ![v 0, v 1, v 2, f v] S / a)) ∧
    (∀ i : Fin 7, HasRealExtension D
    (fun v => iteratedFDeriv ℝ 3
      (fun z => eval ![z 0, z 1, z 2, f z] S / a) v (fun _ => p i))) ∧
    (∀ i : Fin 7, ∀ u ∈ E,
    |iteratedFDeriv ℝ 2 f u (fun _ => p i)| ≤ A * (b + s * h)) ∧
    (∀ u ∈ E, |eval ![u 0, u 1, u 2, f u] S / a| ≤ A) ∧
    (∀ i : Fin 7, ∀ u ∈ E,
    |iteratedFDeriv ℝ 3
      (fun z => eval ![z 0, z 1, z 2, f z] S / a) u (fun _ => p i)| ≤ A * b / a)

/-- The old derivative floor remains part of every witness. -/
def rawRegion (A b : ℝ) (S : Poly) (f : Base → ℝ) : Set (Base × ℝ) :=
  {z | z.1 ∈ Metric.closedBall 0 1 ∧ |z.2 - f z.1| ≤ A * b ∧
    A⁻¹ ≤ |eval ![z.1 0, z.1 1, z.1 2, z.2] (pderiv 3 S)| ∧
    |eval ![z.1 0, z.1 1, z.1 2, z.2] (pderiv 3 S)| ≤ A}

def RawSampledCandidate (Cloc J D : ℕ) (Nk L : ℝ) (W : ℕ)
    (ν : Fin W → Measure Line) (B : Fin W → ℝ)
    (Mc : ℕ) (d₁ ρ gain ε : ℝ) (r : ℕ → ℝ) (T : ℕ → ℕ)
    (C : ℕ) (lev : Fin C → ℕ) (γ : Fin C → Fin W) (j : Fin C → ℕ)
    (A : Fin C → Set Line) (H : Fin W → Set Event) : Prop :=
  ∃ (b : Fin C) (actualGain : ℝ) (Mz MH : ℕ) (A0 Z a0 b0 h0 s0 : ℝ) (S0 : Poly) (f0 : Base → ℝ) (p0 : Fin 7 → Base) (E0 : Set Base)
    (c : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (η : ℝ) (A' : Set Line) (S : Line → Set ℝ) (counted : Set Event),
    RawBranchData Cloc J D A0 Z a0 b0 h0 s0 S0 f0 p0 E0 ∧
    gain ≤ actualGain ∧ actualGain ≤ 1 / 8 ∧
    r (lev b) + 2 * actualGain * L ≤ L ∧
    0 < B (γ b) ∧ 0 < η ∧ η ≤ 1 ∧
    Mz * Cloc + 2 * MH + 11 ≤ Mc ∧
    Z ≤ Nk ^ Mz ∧ (∀ i, |c i| ≤ Nk ^ MH) ∧
    (∀ i k, |M i k| ≤ Nk ^ MH) ∧ |B (γ b)| ≤ Nk ^ MH ∧
    b0 = dyadicThickness Nk (r (lev b) + actualGain * L) ∧
    restorationRemezFactor η * (A0 ^ (J + 1)) ^ Cloc ≤ Nk ^ (ρ * gain * L + ε) ∧
    MeasurableSet A' ∧ A' ⊆ A b ∧
    (∀ l ∈ A', S l ⊆ Set.Icc (0 : ℝ) 1 ∧ ENNReal.ofReal η ≤ volume (S l)) ∧
    (∀ l ∈ A', ∀ t ∈ S l,
      pointOfCoordinates (coordinateMap c M (B (γ b))
        (graphPoint l ((j b : ℝ) / (2 : ℝ) ^ T (lev b) +
          ((2 : ℝ) ^ T (lev b))⁻¹ * t))) ∈ (rawRegion A0 b0 S0 f0)) ∧
    (counted ⊆ {p | p ∈ H (γ b) ∧ p.1 ∈ A' ∧
      p.2 ∈ Set.Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b))
        (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b)) ∧
      pointOfCoordinates (coordinateMap c M (B (γ b)) (graphPoint p.1 p.2)) ∈ (rawRegion A0 b0 S0 f0)}) ∧
    ENNReal.ofReal (Nk ^ (-((d₁ * actualGain + ρ * gain) * L) - ε) /
        (2 : ℝ) ^ T (lev b)) * ν (γ b) (A b) ≤ ((ν (γ b)).prod volume) counted

end

end Submission.Lib.K4SampledTestCertificates
