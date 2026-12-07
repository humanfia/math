/-
Adapted from: here:o071

The finite column geometry used by pair information. Global coordinate bounds
and time separation are not needed for the intersection estimate.
-/

import Submission.Lib.BR3RateModel

namespace Submission.Obl.br3_pair_intersection_information

open Finset
open Submission.Lib.BR3RateModel

structure PairCapData (γ ρ a : ℝ) where
  n : ℕ
  m : ℕ
  p : Fin n → Fin m → ℝ
  μ : Fin n → ℝ
  ν : Fin m → ℝ
  V : Fin n → ℂ
  A₀ : Fin n → ℂ
  c : Fin m → ℝ
  r : Fin m → ℂ
  z : Fin m → ℂ
  w : Fin m → ℂ
  h : ℝ
  nonneg : ∀ i j, 0 ≤ p i j
  prob : (∑ i, ∑ j, p i j) = 1
  row : ∀ i, μ i = ∑ j, p i j
  col : ∀ j, ν j = ∑ i, p i j
  time : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1
  compat : ∀ i j, 0 < p i j →
    |((V i - z j) * r j).re| ≤ 1 ∧ |((V i - z j) * r j).im| ≤ ρ ^ a ∧
    |((A₀ i + c j • V i - w j) * r j).re| ≤ ρ ∧
    |((A₀ i + c j • V i - w j) * r j).im| ≤ ρ ^ (a + 1)
  cap : CapMassBound ρ γ (1 + a) μ V A₀ h

def fromFiniteCapData {γ ρ a : ℝ} (F : FiniteCapData γ ρ a) : PairCapData γ ρ a :=
  ⟨F.n, F.m, F.p, F.μ, F.ν, F.V, F.A₀, F.c, F.r, F.z, F.w, F.h,
    F.nonneg, F.prob, F.row, F.col, F.time, F.compat, F.cap⟩

end Submission.Obl.br3_pair_intersection_information
