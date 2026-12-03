import Submission.Obl.br3_selected_profile_affine_block_laws.ProfileConstruction

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open MeasureTheory Filter Set
open AnalyticCertificate
open Submission.Lib.BR3CharacteristicTools
open scoped Topology

namespace MixedSelectedMeshProfile

variable {γ β m : ℝ} (A : MixedSelectedMeshProfile γ β m)

/-- At almost every point of the physical strip the selected time
profile has its ordinary derivative, which lies in `(0,1]`. -/
theorem ae_time_regular :
    ∀ᵐ q ∂volume.restrict strip,
      HasDerivAt A.limits.time (deriv A.limits.time q.2) q.2 ∧
      0 < deriv A.limits.time q.2 ∧ deriv A.limits.time q.2 ≤ 1 := by
  have hderiv : ∀ᵐ u ∂(volume : Measure ℝ),
      HasDerivAt A.limits.time (deriv A.limits.time u) u :=
    A.limits.time_lipschitz.ae_differentiableAt.mono fun _ h => h.hasDerivAt
  have hpull := (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hderiv
  have hb : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ioo (0 : ℝ) 1 →
      0 < deriv A.limits.time u ∧ deriv A.limits.time u ≤ 1 := by
    exact ((ae_restrict_iff' measurableSet_Ioo).mp A.derivative).mono fun _ h hu => (h hu).2.2
  have hpullb := (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hb
  have hmem : ∀ᵐ q ∂volume.restrict strip, q ∈ strip :=
    ae_restrict_mem (measurableSet_Ioo.preimage measurable_snd)
  filter_upwards [ae_restrict_of_ae hpull, ae_restrict_of_ae hpullb, hmem] with q hd hb hq
  exact ⟨hd, hb hq⟩

end MixedSelectedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
