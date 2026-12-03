-- Adapted from this LOT tree, o209/x0826, commit 74a56657b5b1306f291befe5ae606dfb3b5df86c.
-- Source: PointEntropy.lean, ported into this obligation's Supercritical/PointEntropy.lean.
-- The original atom identity is generalized here to uncapped RegularSource.
import Submission.Obl.br3_ren_wang.Supercritical.PointEntropy
import Submission.Lib.BR3PacketFinite.RelativeEntropy

namespace Submission.Obl.br3_ren_wang.Supercritical

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open Submission.Obl.br3_rw_regularize (blockGrid)

/-- Original point prefix atom masses are reciprocal occupied counts. -/
theorem RegularSource.point_prefix_atom {ρ η s d : ℝ} {N n : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    [Nonempty (IΩ P T)] (h : RegularSource ρ η s d N n P m T)
    {k : ℕ} (hk : k ≤ n) (ω : IΩ P T) :
    fiberMass (fun _ => unif P m) (cLab N k P T) (cLab N k P T ω) =
      1 / (((P.image (blockGrid N k)).card : ℝ)) := by
  have hT : ∀ x ∈ P, (T x).card = m := fun x hx => (h.cfg.2.2.2.2.2 x hx).1
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr h.cfg.2.2.2.2.1
  have hω := mem_incPairs.mp ω.2
  have he := Submission.Obl.br3_rw_multiscale_of_expansion.card_eq_cells_mul_population
    P (blockGrid N k) ω.1.1 hω.1 (fun x hx => h.point_regular k hk x hx ω.1.1 hω.1)
  change P.card = (P.image (blockGrid N k)).card *
    (P.filter (fun y => blockGrid N k y = blockGrid N k ω.1.1)).card at he
  have hr : (0 : ℝ) < (P.filter (fun y => blockGrid N k y = blockGrid N k ω.1.1)).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨ω.1.1, mem_filter.mpr ⟨hω.1, rfl⟩⟩)
  rw [point_cell_fiber_mass hT]
  unfold unif
  rw [he, Nat.cast_mul]
  field_simp


/-- Exact original prefix populations bound their entropy after any
dominated change of law, with at most one logarithmic density loss.
The retained point marginal and rows may be arbitrary. -/
theorem RegularSource.retained_point_prefix_entropy {ρ η s d K : ℝ} {N n a : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    [Nonempty (IΩ P T)] (h : RegularSource ρ η s d N n P m T)
    (ha : a ≤ n) (q : IΩ P T → ℝ) (hq : ∀ ω, 0 ≤ q ω)
    (hq1 : ∑ ω, q ω = 1) (hK : 0 < K)
    (hdom : ∀ ω, q ω ≤ K * unif P m) :
    Real.log (((P.image (blockGrid N a)).card : ℝ)) - Real.log K ≤
        entropy (tableMeasure q) (cLab N a P T) ∧
      entropy (tableMeasure q) (cLab N a P T) ≤
        Real.log (((P.image (blockGrid N a)).card : ℝ)) := by
  have hp : ∀ _ω : IΩ P T, 0 ≤ unif P m :=
    fun _ => (unif_pos h.cfg.1 h.cfg.2.2.2.2.1).le
  have hKL := (relativeEntropy_data_processing (fun _ : IΩ P T => unif P m) q hp hq
    (fun _ _ => unif_pos h.cfg.1 h.cfg.2.2.2.2.1) (cLab N a P T)).trans
    (relativeEntropy_le_log_of_domination (fun _ : IΩ P T => unif P m) q hp hq hq1 hK hdom)
  have hid : relativeEntropy
      (fiberMass (fun _ : IΩ P T => unif P m) (cLab N a P T))
      (fiberMass q (cLab N a P T)) =
      Real.log (((P.image (blockGrid N a)).card : ℝ)) -
        entropy (tableMeasure q) (cLab N a P T) := by
    unfold relativeEntropy
    rw [fiber_sum_mul]
    simp_rw [h.point_prefix_atom ha, one_div, Real.log_inv, sub_neg_eq_add, mul_add]
    rw [sum_add_distrib, ← sum_mul, hq1, one_mul, entropy_table_expectation q hq hq1]
    ring
  rw [hid] at hKL
  refine ⟨by linarith only [hKL], ?_⟩
  exact entropy_lab_le (tableMeasure q) (fun ω : IΩ P T => blockGrid N a ω.1.1) |>.trans
    (by
      apply Real.log_le_log
      · exact_mod_cast (Finset.univ_nonempty.image _).card_pos
      · apply Nat.cast_le.mpr
        apply card_le_card
        intro v hv
        obtain ⟨ω, _, rfl⟩ := mem_image.mp hv
        exact mem_image_of_mem _ (mem_incPairs.mp ω.2).1)

end Submission.Obl.br3_ren_wang.Supercritical
