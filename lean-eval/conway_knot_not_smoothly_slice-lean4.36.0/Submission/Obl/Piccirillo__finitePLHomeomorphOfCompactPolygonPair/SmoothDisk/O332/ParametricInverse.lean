import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.NormalCrossingChart

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_block_equiv, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ParametricInverse.lean:14-33, lib 73afa41051ce.
lemma exists_block_equiv (L : (A × E) →L[ℝ] E) (hL : ∀ v : E, L (0, v) = v) :
    ∃ B : (A × E) ≃L[ℝ] (A × E), ∀ v, B v = (v.1, L v) := by
  let T := (ContinuousLinearMap.fst ℝ A E).prod L
  have hi : Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : v.1 = 0 := congrArg Prod.fst hv
    have h2 : L v = 0 := congrArg Prod.snd hv
    have hv' : v = (0, v.2) := Prod.ext h1 rfl
    rw [hv', hL] at h2
    exact Prod.ext h1 h2
  have hs : Surjective T := by
    rintro ⟨a, v⟩
    refine ⟨(a, v - L (a, 0)), Prod.ext rfl ?_⟩
    change L (a, v - L (a, 0)) = v
    rw [show (a, v - L (a, 0)) = (a, (0 : E)) + (0, v - L (a, 0)) by ext <;> simp,
      map_add, hL]
    abel
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), fun _ => rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_parametric_inverse_chart, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ParametricInverse.lean:35-66, lib 73afa41051ce.
/-- The augmented map `(a,x) ↦ (a,F(a,x))` has a smooth inverse near an
identity slice. Its forward formula is retained globally. -/
theorem exists_parametric_inverse_chart {F : A × E → E} {W : Set (A × E)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ F W) {a : A} {x : E}
    (hp : (a, x) ∈ W) (hbase : (fun v => F (a, v)) =ᶠ[𝓝 x] id) :
    ∃ e : OpenPartialHomeomorph (A × E) (A × E),
      (a, x) ∈ e.source ∧ e.source ⊆ W ∧ (∀ p, e p = (p.1, F p)) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      e (a, x) = (a, x) ∧ ∀ p ∈ e.target, (e.symm p).1 = p.1 := by
  let L := fderiv ℝ F (a, x)
  have hFd : HasFDerivAt F L (a, x) :=
    ((hF.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hin : HasFDerivAt (fun v : E => (a, v)) (ContinuousLinearMap.inr ℝ A E) x := by
    convert (hasFDerivAt_const a x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x) using 1 <;> rfl
  have heq : L.comp (ContinuousLinearMap.inr ℝ A E) = ContinuousLinearMap.id ℝ E :=
    (hFd.comp x hin).unique ((hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq hbase)
  have hL (v : E) : L (0, v) = v := congrArg (fun T : E →L[ℝ] E => T v) heq
  obtain ⟨B, hB⟩ := exists_block_equiv L hL
  have hBc : (B : (A × E) →L[ℝ] (A × E)) = (ContinuousLinearMap.fst ℝ A E).prod L :=
    ContinuousLinearMap.ext hB
  have hGd : HasFDerivAt (fun p : A × E => (p.1, F p)) (B : (A × E) →L[ℝ] (A × E)) (a, x) := by
    rw [hBc]
    exact hasFDerivAt_fst.prodMk hFd
  obtain ⟨e, hpe, heW, he, hes, hei⟩ := exists_smooth_chart_of_contDiffOn hW
    (contDiff_fst.contDiffOn.prodMk hF) hp hGd
  refine ⟨e, hpe, heW, he, hes, hei, ?_, ?_⟩
  · rw [he]
    exact Prod.ext rfl hbase.self_of_nhds
  · intro p hpt
    have hh := congrArg Prod.fst (e.right_inv hpt)
    rw [he] at hh
    exact hh

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
