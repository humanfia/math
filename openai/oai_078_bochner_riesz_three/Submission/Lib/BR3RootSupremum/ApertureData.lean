/-
Adapted from: here:o063
Finite root suprema, conditional compositions, and limiting saturation.
Written in this workspace. No saturated predecessor or coherent path is asserted.
-/

import Submission.Lib.BR3CapRoot

namespace Submission.Lib.BR3RootSupremum

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RateModel (CapMassBound logTransport)

/-- A finite observation at an arbitrary duration and horizon, with shapes
allowed to vary from column to column. A root upper level is supplied separately. -/
structure ApertureData (ρ t L : ℝ) where
  n : ℕ
  m : ℕ
  p : Fin n → Fin m → ℝ
  μ : Fin n → ℝ
  ν : Fin m → ℝ
  V : Fin n → ℂ
  A₀ : Fin n → ℂ
  b : Fin m → ℝ
  a : Fin m → ℝ
  c : Fin m → ℝ
  r : Fin m → ℂ
  z : Fin m → ℂ
  w : Fin m → ℂ
  nonneg : ∀ i j, 0 ≤ p i j
  prob : (∑ i, ∑ j, p i j) = 1
  row : ∀ i, μ i = ∑ j, p i j
  col : ∀ j, ν j = ∑ i, p i j
  norm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2
  shape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧ c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1
  sep : ∀ j k, c j ≠ c k → ρ ^ t ≤ |c j - c k|
  compat : ∀ i j, 0 < p i j →
    InRectangle (V i) (z j) (r j) (ρ ^ b j) (ρ ^ a j) ∧
    InRectangle (A₀ i + c j • V i) (w j) (r j) (ρ ^ (b j + t)) (ρ ^ (a j + t))

/-- The transport score for the actual marginals of an arbitrary finite table. -/
noncomputable def apertureTableScore {n m : ℕ} (γ ρ : ℝ) (b a c : Fin m → ℝ)
    (p : Fin n → Fin m → ℝ) : ℝ :=
  (∑ j, (∑ i, p i j) * apertureWeight γ (b j) (a j)) -
    logTransport p (fun i => ∑ j, p i j) (fun j => ∑ i, p i j) c / Real.log (1 / ρ)

noncomputable def ApertureData.score {ρ t L : ℝ} (F : ApertureData ρ t L) (γ : ℝ) : ℝ :=
  apertureTableScore γ ρ F.b F.a F.c F.p

/-- The uniform cap estimate, with independent cap weight and duration rate. -/
def UniformApertureEstimate (γ β K τ : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
    ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ F : ApertureData ρ t L,
    ∀ h : ℝ, CapMassBound ρ γ L F.μ F.V F.A₀ h → F.score γ ≤ h + β * t + κ

/-- Changing only the table and its actual marginals preserves an aperture
provided that no new positive edge is created. -/
def ApertureData.reweight {ρ t L : ℝ} (F : ApertureData ρ t L)
    (q : Fin F.n → Fin F.m → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hprob : (∑ i, ∑ j, q i j) = 1)
    (hsupport : ∀ i j, 0 < q i j → 0 < F.p i j) : ApertureData ρ t L where
  n := F.n
  m := F.m
  p := q
  μ := fun i => ∑ j, q i j
  ν := fun j => ∑ i, q i j
  V := F.V
  A₀ := F.A₀
  b := F.b
  a := F.a
  c := F.c
  r := F.r
  z := F.z
  w := F.w
  nonneg := hq
  prob := hprob
  row := fun _ => rfl
  col := fun _ => rfl
  norm := F.norm
  shape := F.shape
  sep := F.sep
  compat := fun i j hij => F.compat i j (hsupport i j hij)

end Submission.Lib.BR3RootSupremum
