import Submission.Obl.k4_profile_adapted_degree_reduction.NativeAtlas
import Submission.Lib.K4PotentialPlaneMenus.GlobalJetControl
import Submission.Lib.K4PotentialPlaneMenus.DominantPolynomialLayer
import Submission.Lib.K4ScalarCoreTools.Simulation.CoefficientBounds

/-!
# The fixed direction curve of a large-tail potential chart

On every potential-atlas chart the normalized potential restricted to each of
its lines is a quadratic up to the original fit error (x1055,
`native_quadratic_rows`). So every line coefficient of order at least three is
small (`native_row_higher_coeff`).

When the chart's higher part is nonzero, one globally chosen homogeneous layer
`P_k` (`3 ≤ k`) dominates the upper tail (accepted
`exists_dominant_polynomial_layer`). The tail's contribution to the `k`-th line
coefficient is uniformly small (`jet_approximation`). Hence every line
direction `(1, ω_l)` of the chart lies near the zero set of the single fixed
form `P_k` (`AtlasData.Valid.fixed_curve`). This is the per-chart fixed curve
used by the planar/conic dichotomy of degree reduction.
-/

set_option linter.unusedVariables false

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus

noncomputable section

/-- The `k`-th line coefficient differs from the fixed homogeneous layer only by
the mass of the strictly higher layers. -/
theorem homogeneous_layer_line_bound (P : MvPolynomial (Fin 3) ℝ) {q k : ℕ}
    (hP : P.totalDegree ≤ q) (hk : k ≤ q) (x v : Fin 3 → ℝ) {Bb Rr E : ℝ}
    (hBb : 0 ≤ Bb) (hRr : 1 ≤ Rr) (hx : ∀ i, |x i| ≤ Bb) (hv : ∀ i, |v i| ≤ Rr)
    (hrow : |(lineRestrR P x v).coeff k| ≤ E) :
    |eval v (homogeneousComponent k P)| ≤
      E + coeffL1 (GlobalJetControl.tail P k) * (1 + Bb) ^ q * Rr ^ q := by
  have happrox := GlobalJetControl.jet_approximation P hP hk x v hBb hRr hx hv
  rw [AllOrderJets.eval_jet] at happrox
  have htri := abs_sub_abs_le_abs_sub (eval v (homogeneousComponent k P))
    ((lineRestrR P x v).coeff k)
  rw [abs_sub_comm] at happrox
  linarith

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Along every atlas line, all line coefficients of order at least three of
the normalized potential are bounded by the original fit error. -/
theorem AtlasData.Valid.native_row_higher_coeff (degree : ℕ) (hdegree : 2 ≤ degree) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀
      (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df degree α e C lev γ j R A F H),
      ∀ b : Fin d.C₂, ∀ l ∈ d.A₂ b, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ n : ℕ, 3 ≤ n →
      |(lineRestrR (NormalizedPotentialTests.normPotential (d.frameOf T j b) (d.P₂ b))
          (TrajectoryPlaneTemplates.nativeBase (d.frameOf T j b) l τ)
          (TrajectoryPlaneTemplates.nativeDirection (d.frameOf T j b) l)).coeff n| ≤
        C1 * (Nk ^ α * δ Nk (r d.i + e * (Real.log ((2 : ℝ)^T d.i) / Real.log Nk))) := by
  obtain ⟨C0, hC0, hrows⟩ := AtlasData.Valid.native_quadratic_rows (d := d) (Nk := Nk)
    (L := L) (ω := ω) (ν := ν) (E := E) (B := B) (m := m) (s := s) (r := r) (T := T)
    (nw := nw) (gain := gain) (κ := κ) (Mf := Mf) (Df := Df) (α := α) (e := e)
    (lev := lev) (γ := γ) (j := j) (R := R) (A := A) (F := F) (H := H) degree hdegree
  obtain ⟨Cu, hCu, hcoef⟩ :=
    Submission.Lib.K4ScalarCoreTools.Simulation.Switching.exists_univariate_coefficient_constant
      degree
  refine ⟨Cu * C0, mul_pos hCu hC0, ?_⟩
  intro hd b l hl τ hτ n hn
  obtain ⟨fit, hfitdeg, hfit⟩ := hrows hd b l hl τ hτ
  set Pn := NormalizedPotentialTests.normPotential (d.frameOf T j b) (d.P₂ b)
  set a := TrajectoryPlaneTemplates.nativeBase (d.frameOf T j b) l τ
  set u := TrajectoryPlaneTemplates.nativeDirection (d.frameOf T j b) l
  set err := Nk ^ α * δ Nk (r d.i + e * (Real.log ((2 : ℝ)^T d.i) / Real.log Nk))
  have hPdeg : Pn.totalDegree ≤ degree :=
    (NormalizedPotentialTests.normPotential_degree _ _).trans
      (hd.2.2.2.2.2.2.2.2.1 b).2.2.2.2.2.2.1
  have hpdeg : (lineRestrR Pn a u - fit).natDegree ≤ degree :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((natDegree_lineRestrR_le Pn a u).trans hPdeg) (hfitdeg.trans hdegree))
  have herr0 : 0 ≤ C0 * err := by
    have h := hfit 0 ⟨by norm_num, by norm_num⟩
    exact (abs_nonneg _).trans h
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, |(lineRestrR Pn a u - fit).eval t| ≤ C0 * err := by
    intro t ht
    rw [Polynomial.eval_sub, eval_lineRestrR]
    exact hfit t ⟨by linarith [ht.1], ht.2⟩
  have hc := hcoef (lineRestrR Pn a u - fit) hpdeg (C0 * err) herr0 hbound n
  have hfitn : fit.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hfitdeg (by omega))
  rw [Polynomial.coeff_sub, hfitn, sub_zero] at hc
  calc _ ≤ Cu * (C0 * err) := hc
    _ = Cu * C0 * err := by ring

/-- **The fixed curve.** On a chart with nonzero higher part, one homogeneous
layer `P_k` (`3 ≤ k ≤ q`) carries the higher mass up to `(q+1)^3 Tp^q`. Every
line direction of the chart nearly annihilates it: the error is the original fit
error plus the layer mass divided by the precision `Tp` (times the box powers). -/
theorem AtlasData.Valid.fixed_curve (degree : ℕ) (hdegree : 2 ≤ degree) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀
      (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df degree α e C lev γ j R A F H),
      ∀ b : Fin d.C₂, ∀ (Tp Bb Rr : ℝ), 1 ≤ Tp → 0 ≤ Bb → 1 ≤ Rr →
      0 < coeffL1 (PlaneTailTransport.higherPart
        (NormalizedPotentialTests.normPotential (d.frameOf T j b) (d.P₂ b))) →
      (∀ l ∈ d.A₂ b, ∀ i, |TrajectoryPlaneTemplates.nativeBase (d.frameOf T j b) l 0 i| ≤ Bb) →
      (∀ l ∈ d.A₂ b, ∀ i, |TrajectoryPlaneTemplates.nativeDirection (d.frameOf T j b) l i| ≤ Rr) →
      ∃ k : ℕ, 3 ≤ k ∧ k ≤ degree ∧
        0 < coeffL1 (homogeneousComponent k
          (NormalizedPotentialTests.normPotential (d.frameOf T j b) (d.P₂ b))) ∧
        coeffL1 (PlaneTailTransport.higherPart
          (NormalizedPotentialTests.normPotential (d.frameOf T j b) (d.P₂ b))) ≤
          ((degree : ℝ) + 1) ^ 3 * Tp ^ degree *
          coeffL1 (homogeneousComponent k
            (NormalizedPotentialTests.normPotential (d.frameOf T j b) (d.P₂ b))) ∧
        ∀ l ∈ d.A₂ b,
          |eval (TrajectoryPlaneTemplates.nativeDirection (d.frameOf T j b) l)
              (homogeneousComponent k
                (NormalizedPotentialTests.normPotential (d.frameOf T j b) (d.P₂ b)))| ≤
            C1 * (Nk ^ α * δ Nk (r d.i + e * (Real.log ((2 : ℝ)^T d.i) / Real.log Nk))) +
            ((degree : ℝ) + 1) ^ 3 * (coeffL1 (homogeneousComponent k
              (NormalizedPotentialTests.normPotential (d.frameOf T j b) (d.P₂ b))) / Tp) *
              (1 + Bb) ^ degree * Rr ^ degree := by
  obtain ⟨C1, hC1, hrowc⟩ := AtlasData.Valid.native_row_higher_coeff (d := d) (Nk := Nk)
    (L := L) (ω := ω) (ν := ν) (E := E) (B := B) (m := m) (s := s) (r := r) (T := T)
    (nw := nw) (gain := gain) (κ := κ) (Mf := Mf) (Df := Df) (α := α) (e := e)
    (lev := lev) (γ := γ) (j := j) (R := R) (A := A) (F := F) (H := H) degree hdegree
  refine ⟨C1, hC1, ?_⟩
  intro hd b Tp Bb Rr hTp hBb hRr hmass hbase hdir
  set Pn := NormalizedPotentialTests.normPotential (d.frameOf T j b) (d.P₂ b)
  have hPdeg : Pn.totalDegree ≤ degree :=
    (NormalizedPotentialTests.normPotential_degree _ _).trans
      (hd.2.2.2.2.2.2.2.2.1 b).2.2.2.2.2.2.1
  have hL : 0 < coeffL1 (PlaneTailTransport.higherPart Pn) := hmass
  obtain ⟨k, hk3, hkq, hkpos, hmassk, htail⟩ :=
    GlobalJetControl.exists_dominant_polynomial_layer Pn hPdeg hTp hL
  refine ⟨k, hk3, hkq, hkpos, hmassk, ?_⟩
  intro l hl
  have hrow := hrowc hd b l hl 0 ⟨le_rfl, zero_le_one⟩ k hk3
  have hlayer := homogeneous_layer_line_bound Pn hPdeg hkq
    (TrajectoryPlaneTemplates.nativeBase (d.frameOf T j b) l 0)
    (TrajectoryPlaneTemplates.nativeDirection (d.frameOf T j b) l) hBb hRr
    (hbase l hl) (hdir l hl) hrow
  apply hlayer.trans
  apply add_le_add le_rfl
  have hpow : 0 ≤ (1 + Bb) ^ degree * Rr ^ degree := by positivity
  calc coeffL1 (GlobalJetControl.tail Pn k) * (1 + Bb) ^ degree * Rr ^ degree
      = coeffL1 (GlobalJetControl.tail Pn k) * ((1 + Bb) ^ degree * Rr ^ degree) := by ring
    _ ≤ (((degree : ℝ) + 1) ^ 3 * (coeffL1 (homogeneousComponent k Pn) / Tp)) *
          ((1 + Bb) ^ degree * Rr ^ degree) :=
        mul_le_mul_of_nonneg_right htail hpow
    _ = _ := by ring

end
end Submission.Obl.k4_profile_adapted_degree_reduction
