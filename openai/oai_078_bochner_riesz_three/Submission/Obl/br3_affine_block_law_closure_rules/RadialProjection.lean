import Submission.Obl.br3_affine_block_law_closure_rules.ReferenceProjection
import Submission.Obl.br3_affine_block_law_closure_rules.ChordProjection

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

/-- The geometry of a local radial graph. Its direction cells may be
represented by arbitrary centers, including a reciprocal chart. -/
structure RadialGeometry {P V : Type*} (δ : ℝ) (π : P → V → ℝ)
    (x y : P → ℝ) (slope : V → ℝ) where
  h : ℝ
  sep : ℝ
  h_pos : 0 < h
  sep_pos : 0 < sep
  h_small : 2 * h ≤ sep
  error_small : 4 * h / sep ≤ δ
  displacement : V → ℝ
  displacement_lower : ∀ k, sep ≤ |displacement k|
  displacement_upper : ∀ k, |displacement k| ≤ 1
  direction : P → V → ℝ
  chord : ∀ a k, 0 < π a k →
    direction a k * (displacement k - h * x a) = slope k * displacement k - h * y a
  C : ℕ
  M : ℕ
  centers : ∀ k, ∃ T : Finset ℝ, T.card ≤ M ∧
    ∀ a, 0 < π a k → ∃ c ∈ T, |direction a k - c| ≤ C * (h * δ)

namespace RadialGeometry

variable {P V : Type*} {δ : ℝ} {π : P → V → ℝ} {x y : P → ℝ} {slope : V → ℝ}
    (G : RadialGeometry δ π x y slope)

theorem projection_cover (hδ : 0 < δ) (hxy : ∀ a, |x a| ≤ 1 ∧ |y a| ≤ 1)
    (hslope : ∀ k, |slope k| ≤ 1) (k : V) :
    ∃ U : Finset ℝ, U.card ≤ (2 * G.C + 4) * G.M ∧
      ∀ a, 0 < π a k → ∃ c ∈ U, |y a - slope k * x a - c| ≤ δ := by
  classical
  obtain ⟨T, hT, hcent⟩ := G.centers k
  let center := fun c => (slope k - c) * G.displacement k / G.h
  let S : Set ℝ := {z | ∃ a, 0 < π a k ∧ z = y a - slope k * x a}
  obtain ⟨U, hU, hcover⟩ := cover_of_finite_centers hδ (G.C + 1) T center S (by
    rintro z ⟨a, ha, rfl⟩
    obtain ⟨c, hc, hac⟩ := hcent a ha
    refine ⟨c, hc, ?_⟩
    have hac' : |G.direction a k - c| ≤ G.h * ((G.C : ℝ) * δ) := by
      nlinarith only [hac]
    have hlin := chord_direction_linearization G.h_pos G.sep_pos
      (mul_nonneg (Nat.cast_nonneg G.C) hδ.le) G.h_small
      (G.displacement_lower k) (G.displacement_upper k) (hslope k)
      (hxy a).1 (hxy a).2 (G.chord a k ha) hac'
    exact hlin.trans (by push_cast; nlinarith [G.error_small]))
  have hU' : U.card ≤ (2 * G.C + 4) * T.card := by nlinarith [hU]
  refine ⟨U, hU'.trans (Nat.mul_le_mul_left _ hT), fun a ha => ?_⟩
  exact hcover _ ⟨a, ha, rfl⟩

end RadialGeometry

/-- Actual radial geometry completes a projection configuration while
retaining its named comparison populations. -/
noncomputable def ReferenceData.ofRadial {δ κ d u e : ℝ} (D : ReferenceData δ κ d u)
    (G : RadialGeometry δ D.π D.x D.y D.a) (hδ : 0 < δ)
    (hM : (((2 * G.C + 4) * G.M : ℕ) : ℝ) ≤ δ ^ (-e - κ)) :
    ReferenceTest δ κ d u e where
  toReferenceData := D
  M := (2 * G.C + 4) * G.M
  M_le := hM
  cover := G.projection_cover hδ D.xy_le D.a_le

end Submission.Obl.br3_affine_block_law_closure_rules
