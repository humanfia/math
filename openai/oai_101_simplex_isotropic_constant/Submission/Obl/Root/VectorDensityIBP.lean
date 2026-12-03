import Submission.Obl.Root.LipschitzDensityIBP

/-! The divergence identity for a Lipschitz vector field and a smooth log density. -/

open Set MeasureTheory Filter
open scoped Topology BigOperators

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.LipschitzDensityIBP

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "e" => fun i : Fin m => (PiLp.single 2 i (1 : ℝ) : E)

set_option synthInstance.maxHeartbeats 200000 in
/-- The trace of a weak derivative integrates to the score pairing. -/
theorem vector_potential_ibp {H : E → E} {V : E → ℝ} {K : NNReal}
    (hH : LipschitzWith K H) (hV : ContDiff ℝ 1 V)
    (hρi : Integrable (fun x => Real.exp (-V x)) volume)
    (hHρ : ∀ i, Integrable (fun x => H x i * Real.exp (-V x)) volume)
    (hscore : ∀ i, Integrable
      (fun x => Real.exp (-V x) * H x i * fderiv ℝ V x (e i)) volume) :
    (∫ x, Real.exp (-V x) * ∑ i, fderiv ℝ H x (e i) i) =
      ∫ x, Real.exp (-V x) * fderiv ℝ V x (H x) := by
  let L (i : Fin m) : E →L[ℝ] ℝ := EuclideanSpace.proj i
  have hLip (i : Fin m) : LipschitzWith (‖L i‖₊ * K)
      (fun x => H x i) := (L i).lipschitz.comp hH
  have hd (i : Fin m) : ∀ᵐ x ∂volume,
      fderiv ℝ (fun x => H x i) x (e i) = fderiv ℝ H x (e i) i := by
    filter_upwards [hH.ae_differentiableAt (μ := volume)] with x hx
    erw [((L i).hasFDerivAt.comp x hx.hasFDerivAt).fderiv]
    rfl
  have hi (i : Fin m) : Integrable
      (fun x => Real.exp (-V x) * fderiv ℝ H x (e i) i) volume :=
    (integrable_density_fderiv (hLip i) hρi (e i)).congr
      (by filter_upwards [hd i] with x hx; rw [hx])
  have he (i : Fin m) :
      (∫ x, Real.exp (-V x) * fderiv ℝ H x (e i) i) =
        ∫ x, Real.exp (-V x) * H x i * fderiv ℝ V x (e i) := by
    rw [← potential_ibp (hLip i) hV hρi (hHρ i) (e i) (hscore i)]
    exact integral_congr_ae (by filter_upwards [hd i] with x hx; rw [hx])
  have hex (z : E) : z = ∑ i, z i • e i := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = ∑ i, ∫ x, Real.exp (-V x) * fderiv ℝ H x (e i) i := by
      simp_rw [Finset.mul_sum]
      exact integral_finsetSum _ (fun i _ => hi i)
    _ = ∑ i, ∫ x, Real.exp (-V x) * H x i * fderiv ℝ V x (e i) := by
      simp_rw [he]
    _ = ∫ x, ∑ i, Real.exp (-V x) * H x i * fderiv ℝ V x (e i) :=
      (integral_finsetSum _ (fun i _ => hscore i)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only
        conv_rhs => rw [hex (H x)]
        simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]

end Submission.Obl.Root.LipschitzDensityIBP
