import Submission.Obl.k4_profile_adapted_degree_reduction.NarrowStateCertificates

namespace Submission.Obl.k4_profile_adapted_degree_reduction

/-- Finer ORIGINAL base states improve the narrow row certificate without
changing the velocity-strip conditioning or the finite slope palette. -/
theorem AtlasData.narrowError_mono_baseMesh {W C : ℕ} (d : AtlasData W C)
    (q : ℕ) (hq : 2 ≤ q) {N : ℝ} (hN : 0 ≤ N) (α e : ℝ)
    (r : ℕ → ℝ) (T : ℕ → ℕ) (j : Fin C → ℕ)
    {Krow base₁ base₂ strip : ℝ} (hKrow : 0 ≤ Krow) (hbase : base₁ ≤ base₂)
    (n : ℕ) (b : Fin d.C₂) :
    d.narrowError q hq N α e r T j Krow base₁ strip n b ≤
      d.narrowError q hq N α e r T j Krow base₂ strip n b := by
  have hCert := (narrowCertificateConstant_pos q hq).le
  have hM : 0 ≤ d.higherMass T j b := Submission.Lib.K4ChartLifting.coeffL1_nonneg _
  dsimp only [AtlasData.narrowError]
  gcongr

end Submission.Obl.k4_profile_adapted_degree_reduction
