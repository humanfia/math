-- Adapted from o004 x0003, 7507224.
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.StrandHomotopy

open LeanEval.KnotTheory Set Function
open scoped Topology unitInterval

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open Lib.PolygonRounding

private noncomputable def compress (s : unitInterval) (z : ℂ) := (1 + (s:ℝ) * ‖z‖)⁻¹ • z

private theorem den_pos (s : unitInterval) (z : ℂ) : 0 < 1 + (s:ℝ)*‖z‖ :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg s.2.1 (norm_nonneg _))

private theorem continuous_compress : Continuous (fun p : unitInterval × ℂ => compress p.1 p.2) :=
  ((continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul continuous_snd.norm)).inv₀
    (fun p => (den_pos p.1 p.2).ne')).smul continuous_snd

private theorem norm_compress (s : unitInterval) (z : ℂ) :
    ‖compress s z‖ = ‖z‖ / (1 + (s:ℝ)*‖z‖) := by
  rw [compress,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (den_pos s z)),div_eq_inv_mul]

private theorem compress_injective (s : unitInterval) : Injective (compress s) := by
  intro z w h
  have hn := congrArg norm h
  rw [norm_compress,norm_compress,div_eq_div_iff (den_pos s z).ne' (den_pos s w).ne'] at hn
  have hz : ‖z‖ = ‖w‖ := by linarith
  dsimp only [compress] at h
  rw [hz] at h
  exact (smul_right_injective _ (inv_ne_zero (den_pos s w).ne')) h

/-- Closed strand homotopies can pass through the entire plane. Compact
support of the ambient isotopy is obtained by radially compressing the
homotopy and interpolating at its two ends. -/
theorem ambient_of_unbounded_strand_homotopy {ι : Type*} [Fintype ι]
    (H : unitInterval → ℝ → ι → ℂ) (hc : ∀ i, Continuous (fun p : unitInterval × ℝ => H p.1 p.2 i))
    (e : Equiv.Perm ι) (hs : ∀ s t i, H s (t+1) i = H s t (e i))
    (hi : ∀ s t, Injective (H s t)) (h0 : ∀ t i, ‖H 0 t i‖ ≤ 1)
    (h1 : ∀ t i, ‖H 1 t i‖ ≤ 1) :
    ∃ Φ : TopAmbientIsotopy, ∀ t i, Φ.H 1 (tubePoint (phase t) (H 0 t i)) =
      tubePoint (phase t) (H 1 t i) := by
  have endpoint (s : unitInterval) (hd : ∀ t i, ‖H s t i‖ ≤ 1) :
      ∃ Φ : TopAmbientIsotopy, ∀ t i, Φ.H 1 (tubePoint (phase t) (H s t i)) =
        tubePoint (phase t) (compress 1 (H s t i)) := by
    let F (v : unitInterval) (t : ℝ) (i : ι) := compress v (H s t i)
    have cF (i : ι) : Continuous (fun p : unitInterval × ℝ => F p.1 p.2 i) := by
      have c : Continuous (fun p : unitInterval × ℝ => H s p.2 i) :=
        (hc i).comp (continuous_const.prodMk continuous_snd)
      exact continuous_compress.comp (f := fun p : unitInterval × ℝ => (p.1,H s p.2 i)) (continuous_fst.prodMk c)
    have inj (v : unitInterval) (t : ℝ) : Injective (F v t) :=
      (compress_injective v).comp (hi s t)
    have bound (v : unitInterval) (t : ℝ) (i : ι) : ‖F v t i‖ ≤ 1 := by
      dsimp only [F]
      rw [norm_compress,div_le_one (den_pos _ _)]
      exact (hd t i).trans (le_add_of_nonneg_right (mul_nonneg v.2.1 (norm_nonneg _)))
    obtain ⟨Φ,hΦ⟩ := ambient_of_closed_strand_homotopy F cF e
      (fun v t i => congrArg (compress v) (hs s t i)) inj bound
    exact ⟨Φ,fun t i => by simpa [F,compress] using hΦ t i⟩
  let F (s : unitInterval) (t : ℝ) (i : ι) := compress 1 (H s t i)
  have cF (i : ι) : Continuous (fun p : unitInterval × ℝ => F p.1 p.2 i) :=
    continuous_compress.comp (f := fun p : unitInterval × ℝ => ((1:unitInterval),H p.1 p.2 i)) (continuous_const.prodMk (hc i))
  have inj (s : unitInterval) (t : ℝ) : Injective (F s t) := (compress_injective 1).comp (hi s t)
  have bound (s : unitInterval) (t : ℝ) (i : ι) : ‖F s t i‖ ≤ 1 := by
    dsimp only [F]
    rw [norm_compress,div_le_one (den_pos _ _)]
    simp
  obtain ⟨M,m⟩ := ambient_of_closed_strand_homotopy F cF e
    (fun s t i => congrArg (compress 1) (hs s t i)) inj bound
  obtain ⟨A,a⟩ := endpoint 0 h0
  obtain ⟨B,b⟩ := endpoint 1 h1
  refine ⟨composeIsotopies (composeIsotopies A M) (inverseIsotopy B),fun t i => ?_⟩
  change B.Hinv 1 (M.H 1 (A.H 1 _)) = _
  rw [a,m]
  change B.Hinv 1 (tubePoint (phase t) (compress 1 (H 1 t i))) = _
  rw [← b,B.inv_left]

end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
