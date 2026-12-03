import Submission.Obl.br3_critical_sparse_of_kt.TwoConstants

namespace Submission.Obl.br3_critical_sparse_of_kt

open Submission.Lib.BR3HighLow

/-- The critical dimensional cancellation for a normalized point population
and an absolute complementary line population. -/
theorem normalized_point_incidence_square (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ r H CL s : ℝ,
      0 < ρ → ρ ≤ r → r ≤ 1 → 1 ≤ H → 1 ≤ CL → 0 ≤ s → s ≤ 1 →
      ∀ P L : Finset Plane, P.Nonempty →
      (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
      (∀ l ∈ L, |l 0| ≤ 1 ∧ |l 1| ≤ 1) →
      Submission.Lib.BR3Incidence.Nonconcentrated ρ (2 - s) H P →
      KatzTao r (1 + s) CL L →
      (r ^ s * incidenceCount r P L) ^ 2 ≤
        B ^ 2 * H * CL * (P.card : ℝ) ^ 2 * r ^ (-2 * ε) *
          ((L.card : ℝ) * r ^ (1 + s)) := by
  classical
  obtain ⟨B, hB, hbound⟩ := critical_katzTao_incidence_two ε hε
  refine ⟨B, hB, ?_⟩
  intro ρ r H CL s hρ hρr hr1 hH hCL hs hs1 P L hPnon hPbox hLbox hP hL
  have hr : 0 < r := hρ.trans_le hρr
  have hd : 0 ≤ 2 - s := by linarith
  let CP := H * r ^ (2 - s) * P.card
  have hPr : Submission.Lib.BR3Incidence.Nonconcentrated r (2 - s) H P := by
    intro z u hru hu
    exact hP z u (hρr.trans hru) hu
  have hCP : 1 ≤ CP := hPr.one_le hr.le hr1 hPnon
  have hPkt : KatzTao r (2 - s) CP P := by
    intro z u hru
    have hu : 0 < u := hr.trans_le hru
    calc
      _ ≤ H * u ^ (2 - s) * P.card := hP.count_le hH hd z u (hρr.trans hru)
      _ = CP * (u / r) ^ (2 - s) := by
        dsimp [CP]
        rw [Real.div_rpow hu.le hr.le]
        field_simp
  have hi := hbound r CP CL (2 - s) (1 + s) hr hr1 hCP hCL hd (by linarith)
    (by ring) P L hPbox hLbox hPkt hL
  have hisq := (sq_le_sq₀ (incidenceCount_nonneg r P L) (by positivity)).mpr hi
  have hpos : 0 ≤ CP * CL := by positivity
  have hpower : (r ^ s) ^ (2 : ℕ) * r ^ (2 - s) = r * r ^ (1 + s) := by
    calc
      _ = r ^ (s * (2 : ℕ) + (2 - s)) := by
        rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_add hr]
      _ = r ^ (1 + (1 + s)) := by congr 1; push_cast; ring
      _ = _ := by rw [Real.rpow_add hr, Real.rpow_one]
  have heps : (r ^ (-ε)) ^ (2 : ℕ) = r ^ (-2 * ε) := by
    rw [← Real.rpow_mul_natCast hr.le]
    congr 1
    push_cast
    ring
  calc
    _ = (r ^ s) ^ (2 : ℕ) * (incidenceCount r P L) ^ 2 := by ring
    _ ≤ (r ^ s) ^ (2 : ℕ) *
        (B * Real.sqrt (CP * CL) * r ^ (-ε) *
          Real.sqrt ((P.card : ℝ) * L.card / r)) ^ 2 :=
      mul_le_mul_of_nonneg_left hisq (sq_nonneg _)
    _ = B ^ 2 * H * CL * (P.card : ℝ) ^ 2 * r ^ (-2 * ε) *
        (L.card : ℝ) * ((r ^ s) ^ (2 : ℕ) * r ^ (2 - s)) / r := by
      simp only [mul_pow, Real.sq_sqrt hpos,
        Real.sq_sqrt (by positivity : 0 ≤ (P.card : ℝ) * L.card / r), heps]
      dsimp [CP]
      ring
    _ = _ := by rw [hpower]; field_simp

end Submission.Obl.br3_critical_sparse_of_kt
