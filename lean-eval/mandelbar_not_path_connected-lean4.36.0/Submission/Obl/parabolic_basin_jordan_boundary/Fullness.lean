import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.Components

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_basin_jordan_boundary

lemma isPreconnected_outer_norm {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected {w : ℂ | R < ‖w‖} := by
  let f : ℝ × Circle → ℂ := fun x => x.1 • (x.2 : ℂ)
  have hf : Continuous f := continuous_fst.smul
    ((continuous_subtype_val : Continuous (fun u : Circle => (u : ℂ))).comp continuous_snd)
  have he : f '' (Ioi R ×ˢ (univ : Set Circle)) = {w : ℂ | R < ‖w‖} := by
    ext w
    constructor
    · rintro ⟨⟨r, u⟩, ⟨hr, _⟩, rfl⟩
      change R < r at hr
      simpa only [mem_ofPred_eq, f, norm_smul, Real.norm_eq_abs, Circle.norm_coe,
        mul_one, abs_of_pos (lt_of_le_of_lt hR hr)] using hr
    · intro hw
      have hw0 : 0 < ‖w‖ := hR.trans_lt hw
      let u : Circle := ⟨(‖w‖⁻¹ : ℝ) • w, by
        change (‖w‖⁻¹ : ℝ) • w ∈ sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm]
        simp [hw0.ne']⟩
      refine ⟨(‖w‖, u), ⟨hw, mem_univ _⟩, ?_⟩
      change ‖w‖ • ((‖w‖⁻¹ : ℝ) • w) = w
      rw [smul_smul, mul_inv_cancel₀ hw0.ne', one_smul]
  rw [← he]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image f hf.continuousOn

lemma not_isBounded_component_compl_filledJulia {c w : ℂ} (hw : w ∉ filledJulia c) :
    ¬ Bornology.IsBounded (connectedComponentIn (filledJulia c)ᶜ w) := by
  intro hb
  let C := connectedComponentIn (filledJulia c)ᶜ w
  have hwC : w ∈ C := mem_connectedComponentIn hw
  have hfr : frontier C ⊆ filledJulia c := by
    intro v hv
    have h := frontier_connectedComponentIn_subset_frontier
      (isClosed_filledJulia c).isOpen_compl w hv
    rw [frontier_compl] at h
    exact (isClosed_filledJulia c).frontier_subset h
  apply hw
  rw [filledJulia_eq_iInter_even]
  refine mem_iInter.mpr fun n => ?_
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hb
    (Polynomial.differentiable (evenPolynomial c n)).diffContOnCl
    (fun v hv => by
      rw [eval_evenPolynomial]
      exact norm_le_of_mem_filledJulia (iterate_mem_filledJulia (hfr hv) _))
    (subset_closure hwC)

lemma isConnected_compl_filledJulia (c : ℂ) : IsConnected (filledJulia c)ᶜ := by
  let R : ℝ := ‖c‖ + 2
  let E : Set ℂ := {w | R < ‖w‖}
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hE : IsPreconnected E := isPreconnected_outer_norm hR
  have hEK : E ⊆ (filledJulia c)ᶜ := by
    intro w hw hK
    exact (not_lt_of_ge (norm_le_of_mem_filledJulia hK)) hw
  let b : ℂ := (R + 1 : ℝ)
  have hbE : b ∈ E := by
    change R < ‖((R + 1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hEb : E ⊆ connectedComponentIn (filledJulia c)ᶜ b :=
    hE.subset_connectedComponentIn hbE hEK
  have hEq : connectedComponentIn (filledJulia c)ᶜ b = (filledJulia c)ᶜ := by
    apply Subset.antisymm (connectedComponentIn_subset _ _)
    intro w hw
    have hUnbounded := not_isBounded_component_compl_filledJulia hw
    have houtside : ∃ v ∈ connectedComponentIn (filledJulia c)ᶜ w, R < ‖v‖ := by
      by_contra hn
      apply hUnbounded
      apply isBounded_iff_forall_norm_le.mpr
      refine ⟨R, fun v hv => ?_⟩
      exact le_of_not_gt (fun h => hn ⟨v, hv, h⟩)
    obtain ⟨v, hvW, hvE⟩ := houtside
    have hvB := hEb hvE
    rw [connectedComponentIn_eq hvB, ← connectedComponentIn_eq hvW]
    exact mem_connectedComponentIn hw
  rw [← hEq]
  exact isConnected_connectedComponentIn_iff.mpr (hEK hbE)

end Submission.Obl.parabolic_basin_jordan_boundary
