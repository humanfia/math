import Submission.Obl.br3_kt_critical_incidence.KatzTao
import Submission.Obl.br3_critical_sparse_of_kt.MetricColoring
import Submission.Obl.br3_critical_sparse_of_kt.Iteration

-- Local real-population extension adapted from this LOT tree, o077, x0285,
-- cb7a46e, Submission/Obl/br3_rw_critical_endpoint/LightIteration.lean.
-- Common metric coloring and colored high-low are imported from accepted o097.
namespace Submission.Obl.br3_critical_sparse_of_kt

open scoped BigOperators
open Submission.Lib.BR3HighLow

export Submission.Obl.br3_kt_critical_incidence (high_low_of_two_colorings)

/-- A local real population bound gives a separation coloring with at most
its natural floor many colors. -/
theorem separation_coloring_of_real_bound {R D : ℝ} (hR : 0 ≤ R) (hD : 1 ≤ D)
    (S : Finset Plane)
    (hlocal : ∀ x ∈ S, ((S.filter (fun y => dist y x ≤ R)).card : ℝ) ≤ D) :
    ∃ f : Plane → Fin ⌊D⌋₊, ∀ x ∈ S, ∀ y ∈ S,
      x ≠ y → f x = f y → R < dist x y := by
  apply metric_coloring_of_local_card S hR (Nat.floor_pos.mpr hD)
  intro x hx
  exact (Nat.le_floor_iff (by linarith : 0 ≤ D)).mpr (hlocal x hx)

/-- The high-low error depends on the geometric mean of arbitrary point and
line local populations; its low coefficient has no population loss. -/
theorem high_low_of_local_card {A R K DP DL : ℝ} (h : HighLow A)
    (hA : 0 ≤ A) (hR : 0 < R) (hK : 2 ≤ K) (hKR : K * R ≤ 1)
    (hDP : 1 ≤ DP) (hDL : 1 ≤ DL) (P L : Finset Plane)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hLbox : ∀ l ∈ L, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hP : ∀ x ∈ P, ((P.filter (fun y => dist y x ≤ R)).card : ℝ) ≤ DP)
    (hL : ∀ l ∈ L, ((L.filter (fun l' => dist l' l ≤ R)).card : ℝ) ≤ DL) :
    incidenceCount R P L ≤
      A * K ^ 2 * Real.sqrt ((DP * DL) * (P.card : ℝ) * L.card / R) +
        A / K * incidenceCount (K * R) P L := by
  classical
  obtain ⟨f, hf⟩ := separation_coloring_of_real_bound hR.le hDP P hP
  obtain ⟨g, hg⟩ := separation_coloring_of_real_bound hR.le hDL L hL
  have hh := high_low_of_two_colorings h hA hR hK hKR P L f g
    (by
      intro S hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      · exact hPbox
      · exact hLbox)
    (fun x hx y hy hne hfg => (hf x hx y hy hne hfg).le)
    (fun x hx y hy hne hfg => (hg x hx y hy hne hfg).le)
  apply hh.trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA (sq_nonneg K))
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ hR.le
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul (Nat.floor_le (by linarith : 0 ≤ DP))
    (Nat.floor_le (by linarith : 0 ≤ DL)) (Nat.cast_nonneg _) (by linarith)

lemma incidenceCount_le_product (R : ℝ) (P L : Finset Plane) :
    incidenceCount R P L ≤ (P.card : ℝ) * L.card := by
  classical
  unfold incidenceCount
  calc
    _ ≤ ∑ _x ∈ P, (L.card : ℝ) := Finset.sum_le_sum fun _ _ =>
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    _ = _ := by simp

/-- The light part only needs local count bounds and a linear high-error
envelope on the finite geometric list of widths used by the iteration. -/
theorem light_incidence_iteration {A δ K ε a M : ℝ}
    (h : HighLow A) (hA : 0 ≤ A) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : 2 ≤ K) (hε : 0 ≤ ε) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (P L : Finset Plane) (DP DL : ℝ → ℝ)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hLbox : ∀ l ∈ L, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hpop : ∀ j : ℕ, K * (K ^ j * δ) ≤ 1 →
      1 ≤ DP (K ^ j * δ) ∧ 1 ≤ DL (K ^ j * δ))
    (hP : ∀ j : ℕ, K * (K ^ j * δ) ≤ 1 → ∀ x ∈ P,
      ((P.filter (fun y => dist y x ≤ K ^ j * δ)).card : ℝ) ≤ DP (K ^ j * δ))
    (hL : ∀ j : ℕ, K * (K ^ j * δ) ≤ 1 → ∀ l ∈ L,
      ((L.filter (fun l' => dist l' l ≤ K ^ j * δ)).card : ℝ) ≤ DL (K ^ j * δ))
    (henvelope : ∀ j : ℕ, K * (K ^ j * δ) ≤ 1 →
      A * K ^ 2 * Real.sqrt ((DP (K ^ j * δ) * DL (K ^ j * δ)) *
        (P.card : ℝ) * L.card / (K ^ j * δ)) ≤ a * (K ^ j * δ))
    (hhigh : 2 * a ≤ M) (hterminal : K * ((P.card : ℝ) * L.card) ≤ M)
    (hcontract : A / K * K ^ (1 - ε) ≤ 1 / 2) :
    incidenceCount δ P L ≤ M * δ ^ (1 - ε) := by
  classical
  apply high_low_iteration_on_powers hδ hδ1 hA (by linarith : 1 < K)
    hε ha (by positivity : 0 ≤ (P.card : ℝ) * L.card) hM hhigh hterminal hcontract
  · intro j hKR
    have hR : 0 < K ^ j * δ := mul_pos (pow_pos (by linarith : 0 < K) _) hδ
    have hh := high_low_of_local_card h hA hR hK hKR (hpop j hKR).1 (hpop j hKR).2
      P L hPbox hLbox (hP j hKR) (hL j hKR)
    exact hh.trans (add_le_add (henvelope j hKR) le_rfl)
  · exact fun R => incidenceCount_le_product R P L



end Submission.Obl.br3_critical_sparse_of_kt
