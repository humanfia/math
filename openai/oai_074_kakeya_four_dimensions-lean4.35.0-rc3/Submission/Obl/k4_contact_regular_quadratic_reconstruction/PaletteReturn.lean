import Submission.Obl.k4_contact_regular_quadratic_reconstruction.Model
import Submission.Lib.K4QuadSheetMatching.Matching

namespace Submission.Obl.k4_contact_regular_quadratic_reconstruction

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4ContactNormalization
open Submission.Obl.k4_critical_switching_state_preparation.Data

noncomputable section

/-- Full-time affine fits form a closed set of trajectory coefficients. -/
theorem isClosed_affine_full_block (L : Fin 4 → ℝ) (J : Set ℝ) (E : ℝ) :
    IsClosed {b : Fin 6 → ℝ | ∀ t ∈ J,
      |eval (point b t) (affineBase L) - point b t 3| ≤ E} := by
  have hpoint (t : ℝ) : Continuous (fun b : Fin 6 → ℝ => point b t) := by
    unfold point
    fun_prop
  have hfit (t : ℝ) : IsClosed {b : Fin 6 → ℝ |
      |eval (point b t) (affineBase L) - point b t 3| ≤ E} :=
    isClosed_le (((MvPolynomial.continuous_eval _).comp (hpoint t)).sub
      ((continuous_apply 3).comp (hpoint t))).abs continuous_const
  have heq : {b : Fin 6 → ℝ | ∀ t ∈ J,
      |eval (point b t) (affineBase L) - point b t 3| ≤ E} =
      ⋂ t ∈ J, {b : Fin 6 → ℝ |
        |eval (point b t) (affineBase L) - point b t 3| ≤ E} := by
    ext b
    simp only [mem_setOf_eq, mem_iInter]
  rw [heq]
  exact isClosed_biInter (fun t _ => hfit t)

namespace Model

variable {α : Type} [MeasurableSpace α] {cfg : Model α}

/-- A finite palette on a retained original source supplies an affine
candidate. The only mass cost is the cardinality of the palette. -/
theorem affine_candidate_of_finite_palette
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {k : ℕ} {s v ε : ℝ} {i : Fin (cfg.n k s)}
    (hb : Measurable (cfg.b k)) (hB : MeasurableSet (cfg.B k s i))
    (L : ι → Fin 4 → ℝ) (W : Set (α × ℝ))
    (hsub : W ⊆ cfg.B k s i ×ˢ I (cfg.T k s) (cfg.j k s i))
    (hcover : ∀ p ∈ W, ∃ u : ι, ∀ t ∈ I (cfg.T k s) (cfg.j k s i),
      |eval (cfg.x k p.1 t) (affineBase (L u)) - cfg.x k p.1 t 3| ≤
        cfg.N k ^ ε * cfg.N k ^ (-s - v))
    (hmass : (ENNReal.ofReal (cfg.N k ^ (-cfg.d * v - ε) /
        (2 : ℝ) ^ cfg.T k s) * cfg.ν k (cfg.A k s i)) * Fintype.card ι ≤ cfg.ρ k W) :
    cfg.AffineCandidate k s v ε i := by
  classical
  let J := I (cfg.T k s) (cfg.j k s i)
  let E := cfg.N k ^ ε * cfg.N k ^ (-s - v)
  let D : ι → Set (α × ℝ) := fun u => (cfg.B k s i ×ˢ J) ∩
    {p | ∀ t ∈ J, |eval (cfg.x k p.1 t) (affineBase (L u)) - cfg.x k p.1 t 3| ≤ E}
  have hD (u : ι) : MeasurableSet (D u) := by
    have hfit : MeasurableSet {p : α × ℝ | ∀ t ∈ J,
        |eval (cfg.x k p.1 t) (affineBase (L u)) - cfg.x k p.1 t 3| ≤ E} := by
      exact (hb.comp measurable_fst) (isClosed_affine_full_block (L u) J E).measurableSet
    exact (hB.prod measurableSet_Icc).inter hfit
  have hW : W ⊆ ⋃ u, D u := by
    intro p hp
    obtain ⟨u, hu⟩ := hcover p hp
    exact mem_iUnion.mpr ⟨u, hsub hp, hu⟩
  let m : ENNReal := ENNReal.ofReal (cfg.N k ^ (-cfg.d * v - ε) /
    (2 : ℝ) ^ cfg.T k s) * cfg.ν k (cfg.A k s i)
  have hsum : m * Fintype.card ι ≤ ∑ u, cfg.ρ k (D u) :=
    hmass.trans ((measure_mono hW).trans (measure_iUnion_fintype_le _ _))
  obtain ⟨u, _, hu⟩ := Submission.Lib.K4QuadSheetMatching.exists_sum_ge_div
    Finset.univ Finset.univ_nonempty (fun u => cfg.ρ k (D u)) (m * Fintype.card ι) hsum
  have hn0 : (Fintype.card ι : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hm : m ≤ cfg.ρ k (D u) := by
    simpa only [Finset.card_univ, ENNReal.mul_div_cancel_right hn0 (ENNReal.natCast_ne_top _)] using hu
  refine ⟨(cfg.ρ k).restrict (D u), L u, Measure.restrict_le_self, ?_, ?_⟩
  · simpa only [Measure.restrict_apply_univ] using hm
  · filter_upwards [ae_restrict_mem (hD u)] with p hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩

end Model

end

end Submission.Obl.k4_contact_regular_quadratic_reconstruction
