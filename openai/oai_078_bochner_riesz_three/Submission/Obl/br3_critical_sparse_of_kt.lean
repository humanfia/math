import Mathlib
import ChallengeDeps
import Submission.Obl.br3_critical_sparse_of_kt.TwoConstants
import Submission.Obl.br3_critical_sparse_of_kt.Scalar
import Submission.Obl.br3_critical_sparse_of_kt.PointCounts
import Submission.Obl.br3_critical_sparse_of_kt.ContentCover
import Submission.Obl.br3_critical_sparse_of_kt.CoverIncidence
set_option linter.unusedVariables false

/-!
# `Submission.br3_critical_sparse_of_kt`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_critical_sparse_of_kt`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_critical_sparse_of_kt/`
belong to this obligation.
-/

-- Final scalar assembly adapted from o098 session x0392, b4949ba;
-- the content-cover construction is proved in this branch.
open Submission.Obl.br3_critical_sparse_of_kt
open Submission.Lib.BR3HighLow

theorem Submission.br3_critical_sparse_of_kt : (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ ρ C d e : ℝ, 0 < ρ → ρ ≤ 1 → 1 ≤ C → 0 ≤ d → 0 ≤ e → d + e = 3 → ∀ P L : Finset (EuclideanSpace ℝ (Fin 2)), (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ l ∈ L, |l 0| ≤ 1 ∧ |l 1| ≤ 1) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ C * (r / ρ) ^ d) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → ((L.filter (fun l => dist l z ≤ r)).card : ℝ) ≤ C * (r / ρ) ^ e) → (∑ x ∈ P, ((L.filter (fun l => |x 1 - l 0 * x 0 - l 1| ≤ ρ)).card : ℝ)) ≤ B * C * ρ ^ (-ε) * Real.sqrt ((P.card : ℝ) * L.card / ρ)) → ∀ s α : ℝ, 0 < s → s < 1 → 0 < α → ∃ η ρ₀ c : ℝ, 0 < η ∧ 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → (P.card : ℝ) ≤ ρ ^ (-(2 - s) - η) → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ (2 - s) * P.card) → ∀ (m : ℕ) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), 0 < m → (m : ℝ) ≤ ρ ^ (-s - η) → (∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * (T x).card) ∧ (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) → c * ρ ^ (-1 + α) * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  intro hKT s α hs hs1 hα
  let ζ : ℝ := α / 20
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  obtain ⟨A, D, hA, hD, hcover⟩ :=
    finite_critical_content_cover ζ hζ
  obtain ⟨B, hB, htwo⟩ := critical_katzTao_incidence_two ζ hζ
  have hA0 : 0 < A := by linarith
  let c : ℝ := 1 / (B ^ 2 * A ^ 2)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨ζ, min D 1, c, hζ, lt_min hD zero_lt_one, hc, ?_⟩
  intro ρ hρ hρ0 P hPne hPcap hPbox hPsep hPcounts m T hm hmcap hT
  have hρD : ρ < D := hρ0.trans_le (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := (hρ0.trans_le (min_le_right _ _)).le
  have hUbox : ∀ l ∈ P.biUnion T, |l 0| ≤ 1 ∧ |l 1| ≤ 1 := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    exact (hT x hx).2.1 l hl
  obtain ⟨J, r, L, hJne, hJbound, hlevels, hcoverage⟩ :=
    hcover ρ hρ hρD (1 + s) (by linarith) (by linarith) (P.biUnion T) hUbox
  obtain ⟨j, hj, hrawlower⟩ := cover_incidence_extraction J ρ s (ρ ^ (-ζ))
    hρ hs.le (Real.rpow_pos_of_pos hρ _) P T m hPne hm
    (fun x hx => (hPbox x hx).1) (fun x hx => (hT x hx).1)
    (fun x hx => (hT x hx).2.2.2.1) (fun x hx => (hT x hx).2.2.2.2)
    r L (fun j hj => ⟨(hlevels j hj).1, (hlevels j hj).2.1⟩)
    (fun x hx l hl => hcoverage l (Finset.mem_biUnion.mpr ⟨x, hx, hl⟩))
  have hpowinv : ρ ^ ζ * ρ ^ (-ζ) = 1 := by
    rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]
  have hlower : ρ ^ ζ * (P.card : ℝ) ≤
      (J.card : ℝ) * (r j) ^ s * incidenceCount (r j) P (L j) := by
    calc
      _ ≤ ρ ^ ζ * ((J.card : ℝ) * ρ ^ (-ζ) * (r j) ^ s *
          incidenceCount (r j) P (L j)) :=
        mul_le_mul_of_nonneg_left hrawlower (Real.rpow_nonneg hρ.le _)
      _ = (J.card : ℝ) * (ρ ^ ζ * ρ ^ (-ζ)) * (r j) ^ s *
          incidenceCount (r j) P (L j) := by ring
      _ = _ := by rw [hpowinv]; ring
  obtain ⟨hr4, hr1, hLbox, hcost, hLcounts⟩ := hlevels j hj
  have hρr : ρ ≤ r j := by linarith
  have hr : 0 < r j := hρ.trans_le hρr
  have hd : 0 ≤ 2 - s := by linarith
  have hpoint : Submission.Lib.BR3Incidence.Nonconcentrated ρ (2 - s) (ρ ^ (-ζ)) P :=
    hPcounts
  have hCP : 1 ≤ ρ ^ (-ζ) * (P.card : ℝ) * (r j) ^ (2 - s) :=
    normalized_point_constant_one hρ hρ1 hρr hd hpoint hPne
  have habsolute : KatzTao (r j) (2 - s)
      (ρ ^ (-ζ) * (P.card : ℝ) * (r j) ^ (2 - s)) P :=
    normalized_point_counts hρ hρ1 hρr hd hζ.le hpoint
  have hupper := htwo (r j) (ρ ^ (-ζ) * (P.card : ℝ) * (r j) ^ (2 - s))
    A (2 - s) (1 + s) hr hr1 hCP hA hd (by linarith) (by ring)
    P (L j) hPbox hLbox habsolute hLcounts
  have hp : 0 < (P.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hPne)
  have hU := cover_scalar_bound (s := s) (η := ζ) (κ := ζ) (ε := ζ)
    (I := incidenceCount (r j) P (L j))
    hρ hρr hA0 hB hp (Nat.cast_nonneg (P.biUnion T).card)
    (Nat.cast_nonneg (L j).card) (Nat.cast_nonneg J.card)
    hζ.le hJbound hcost hlower hupper
  calc
    c * ρ ^ (-1 + α) * (m : ℝ) ≤ c * ρ ^ (-1 + α) * ρ ^ (-s - ζ) := by
      gcongr
    _ = c * (ρ ^ (-1 + α) * ρ ^ (-s - ζ)) := by ring
    _ = c * ρ ^ ((-1 + α) + (-s - ζ)) := by rw [← Real.rpow_add hρ]
    _ ≤ c * ρ ^ (-(1 + s) + 3 * ζ + 2 * ζ + 2 * ζ) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1
      dsimp [ζ]
      linarith
    _ ≤ ((P.biUnion T).card : ℝ) := hU
