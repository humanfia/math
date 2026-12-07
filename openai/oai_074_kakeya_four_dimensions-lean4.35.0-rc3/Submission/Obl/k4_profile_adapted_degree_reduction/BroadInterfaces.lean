import Submission.Obl.k4_profile_adapted_degree_reduction.EngineMainCoeff
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeBox
import Submission.Obl.k4_profile_adapted_degree_reduction.HiddenNative

/-!
# The broad engine on one atlas chart: shared definitions

For an atlas label `a` (chart frame `Fr := d.frameOf T j a`, old precision `δ := δ Nk (r d.i)`,
world hidden scale `B`), the engine runs in the unit box `Icc 0 1` of the native coordinates
rescaled by `boxMap K` (`K` bounds the transverse native coordinates).

* `broadQ`: the native hidden-normalized chart test (x1055's `HiddenNative.test`).
* `broadB`, `broadQ₀`: its hidden-linear and hidden-free coefficients, moved to the box.
* `broadP cf`: the normalized potential plus the fine center `cf`, moved to the box.

`BoxDiscovery` is exactly the discovery part of the hypotheses of `engine_main_coeff`,
on `Ω := Fin 3 → ℝ` with the finite measure `volume.restrict (Icc 0 1)`.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

namespace ConicEngine

open MvPolynomial Set MeasureTheory
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus

noncomputable section

/-- The native hidden-normalized chart test. -/
def broadQ (Fr : Frame) (δ B : ℝ) (R : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 4) ℝ :=
  HiddenNative.test Fr δ B R

/-- The hidden-curvature coefficient (unchanged by the base box map). -/
def broadA (Fr : Frame) (δ B : ℝ) (R : MvPolynomial (Fin 4) ℝ) : ℝ :=
  HiddenNative.quadA (broadQ Fr δ B R)

/-- The hidden-linear coefficient in box coordinates. -/
def broadB (Fr : Frame) (δ B K : ℝ) (R : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 3) ℝ :=
  toBox K (HiddenNative.quadB (broadQ Fr δ B R))

/-- The hidden-free part of the test in box coordinates. -/
def broadQ₀ (Fr : Frame) (δ B K : ℝ) (R : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 3) ℝ :=
  toBox K (HiddenNative.quadC (broadQ Fr δ B R))

/-- The normalized potential plus the fine center, in box coordinates. -/
def broadP (Fr : Frame) (δ K cf : ℝ) (P₂ : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  toBox K (δ⁻¹ • NormalizedPotentialTests.normPotential Fr P₂ + C (cf / δ))

/-- **The discovery input of the engine**, on the box with the finite volume measure.
`S` is a fattened carrier of occupied fine native cells; every point carries `2q+2` fine
witness directions with rows, potential cubic jets and dominant-layer values at fit
precision `η`, a regular hidden height `ξ`, and the normalized volume cap `A`. -/
def BoxDiscovery (q : ℕ) (a : ℝ) (b Q₀ P Pk : MvPolynomial (Fin 3) ℝ) (A η Kc : ℝ) : Prop :=
  ∃ (S : Set (Fin 3 → ℝ)) (ξ : (Fin 3 → ℝ) → ℝ)
    (wit : (Fin 3 → ℝ) → Fin (2 * q + 2) → EuclideanSpace ℝ (Fin 3)),
    S ⊆ Icc (0 : Fin 3 → ℝ) 1 ∧
    (volume.restrict (Icc (0 : Fin 3 → ℝ) 1)) S ≠ 0 ∧
    (∀ E, MeasurableSet E → (volume.restrict (Icc (0 : Fin 3 → ℝ) 1)) (S ∩ id ⁻¹' E) ≤
      ENNReal.ofReal A * (volume.restrict (Icc (0 : Fin 3 → ℝ) 1)) S * volume E) ∧
    (∀ z ∈ S, ∀ i, A⁻¹ ≤ z i ∧ z i + A⁻¹ ≤ 1) ∧
    (∀ z ∈ S, (∀ j, wit z j 0 = 1 ∧ ‖wit z j‖ ≤ A) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![wit z i, wit z j, wit z k] r) t)|) ∧
      (∀ j, |eval z (clearedRow a b (Q₀ - P) (fun k => wit z j k))| ≤ η) ∧
      (∀ j, |eval z (cubicJet (fun k => wit z j k) P)| ≤ η) ∧
      (∀ j, |eval (fun k => wit z j k) Pk| ≤ η) ∧
      |a * ξ z ^ 2 + eval z b * ξ z + eval z (Q₀ - P)| ≤ η ∧
      A⁻¹ ≤ |2 * a * ξ z + eval z b|) ∧
    (∀ z ∈ S, |ξ z| ≤ Kc)

/-- **The global box bounds of the engine** (they follow from the carrier by Remez). -/
def BoxBounds (q : ℕ) (a : ℝ) (b Q₀ P Pk : MvPolynomial (Fin 3) ℝ) (A Kc : ℝ) : Prop :=
  b.totalDegree ≤ 1 ∧ Q₀.totalDegree ≤ 2 ∧ P.totalDegree ≤ q ∧ Pk.totalDegree ≤ q ∧
  |a| ≤ A ∧
  (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z P| ≤ A) ∧
  (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (disc a b (Q₀ - P))| ≤ A) ∧
  (∀ m, |Pk.coeff m| ≤ A) ∧
  (∃ ω : Fin 3 → ℝ, ω 0 = 1 ∧ |ω 1| ≤ 1 ∧ |ω 2| ≤ 1 ∧ 1 ≤ |eval ω Pk|) ∧
  (∀ m, |b.coeff m| ≤ Kc) ∧ (∀ m, |Q₀.coeff m| ≤ Kc) ∧ (∀ m, |P.coeff m| ≤ Kc)

end

end ConicEngine

end Submission.Obl.k4_profile_adapted_degree_reduction
