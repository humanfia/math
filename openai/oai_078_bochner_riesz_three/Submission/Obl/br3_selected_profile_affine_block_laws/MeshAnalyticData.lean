/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshAnalyticData.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshAnalyticData.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalPlaneData
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshPhysicalContact
import Submission.Obl.br3_obstacle_plane_certificate_exclusion

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open MeasureTheory Filter Set
open scoped Topology FiniteApertureMesh
open Submission.Lib.BR3RateModel
open AnalyticCertificate PhysicalProfile

namespace MeshPhysicalProfileLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  {R : DyadicShapeTimeLimits S} (P : MeshPhysicalProfileLimits R)

noncomputable def ambient (hm : 0 < m) : AmbientPresentation m P.profile F.τ :=
  physicalAmbientPresentation hm P.profile_bounds P.profile_lipschitz F.τ

/-- Every field of the analytic certificate's profile data, except the
finite-projection rate rules, is derived from the actual critical mesh. -/
noncomputable def analyticData (Q : ScalarShapePath R.shape)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    (hchart : ∀ n i j, 0 < (F.seq.data n).p i j →
      |((F.seq.data n).r j).im| ≤ |((F.seq.data n).r j).re|)
    {K : NNReal} (b : ℝ → ℝ) (hb : LipschitzWith K b)
    (heq : EqOn Q.b b (Ioc 0 1))
    (hmatch : ∀ u ∈ Ioc (0 : ℝ) 1, Q.a u - Q.b u = m * u)
    (hrange : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ b u ∧ b u + (1 + m) * u ≤ 1 + m)
    (hderiv : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      0 ≤ -deriv b u ∧ -deriv b u ≤ 1 + m ∧ 0 < deriv R.time u ∧ deriv R.time u ≤ 1)
    (hrates : ∀ᵐ q ∂volume.restrict strip, 0 < q.1 → q.1 + (1 + m) * q.2 < 1 + m →
      ∀ (a : Fin (P.ambient hm).σ.n → ℝ) (D : ℝ),
        IsBlowup (P.ambient hm).σ (P.ambient hm).f ((P.ambient hm).σ.plane q) a D →
          ClosureIneqs m (deriv R.time q.2) ((P.ambient hm).σ.certRate a)) :
    PlaneData γ β m (P.ambient hm).σ := by
  have hphys (u : ℝ) : physicalAperturePoint (b u) (b u + m * u) u =
      matchedAperturePoint m (b u) u := by
    ext j
    fin_cases j <;> norm_num [physicalAperturePoint, physicalApertureDepths,
      matchedAperturePoint, matchedApertureDepths, Fin.snoc] <;> ring
  have hc := P.contact Q hγ hγ1 hβ hm Hbase hchart b hb heq hmatch hrange
  have hcphys : ∀ u ∈ Ioo (0 : ℝ) 1,
      P.profile (physicalAperturePoint (b u) (b u + m * u) u) + F.τ =
        2 * b u + (1 - γ) * m * u + 2 * R.time u - β * u := by
    simpa only [hphys] using hc
  have hgain := P.prefix_gain_at_contact hγ hγ1 hm Hbase b hrange hcphys
  apply (P.ambient hm).toPlaneData hm (K + 1) b R.time
    (hb.weaken (le_add_of_nonneg_right zero_le))
    (R.time_lipschitz.weaken (le_add_of_nonneg_left zero_le)) hrange hderiv
  · intro q hq hx htop
    exact P.obstacle hγ hγ1 Hbase hx hq (by nlinarith only [htop])
  · exact hc
  · intro u hu t ht htm
    simpa only [incrementX, hphys] using hgain u hu t ht htm
  · exact hrates

/-- Once finite projection supplies the affine rate rules on this
actual profile, the accepted obstacle theorem gives the contradiction. -/
theorem contradiction_of_rate_closure (Q : ScalarShapePath R.shape)
    (hplane : PlaneTheorem)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hγβ : γ < β) (hm : 0 < m)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    (hchart : ∀ n i j, 0 < (F.seq.data n).p i j →
      |((F.seq.data n).r j).im| ≤ |((F.seq.data n).r j).re|)
    {K : NNReal} (b : ℝ → ℝ) (hb : LipschitzWith K b)
    (heq : EqOn Q.b b (Ioc 0 1))
    (hmatch : ∀ u ∈ Ioc (0 : ℝ) 1, Q.a u - Q.b u = m * u)
    (hrange : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ b u ∧ b u + (1 + m) * u ≤ 1 + m)
    (hderiv : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      0 ≤ -deriv b u ∧ -deriv b u ≤ 1 + m ∧ 0 < deriv R.time u ∧ deriv R.time u ≤ 1)
    (hrates : ∀ᵐ q ∂volume.restrict strip, 0 < q.1 → q.1 + (1 + m) * q.2 < 1 + m →
      ∀ (a : Fin (P.ambient hm).σ.n → ℝ) (D : ℝ),
        IsBlowup (P.ambient hm).σ (P.ambient hm).f ((P.ambient hm).σ.plane q) a D →
          ClosureIneqs m (deriv R.time q.2) ((P.ambient hm).σ.certRate a)) : False := by
  let pd := P.analyticData Q hγ hγ1 (hγ.le.trans hγβ.le) hm Hbase hchart
    b hb heq hmatch hrange hderiv hrates
  obtain ⟨K', a, D, Φ, b', S', hc⟩ := certificate_of_planeData hm hplane (P.ambient hm).σ pd
  exact Submission.br3_obstacle_plane_certificate_exclusion γ β m hγ hγ1 hγβ hm
    (1 + m) (certClock m) strip rfl rfl rfl K' a D Φ b' S' hc

end MeshPhysicalProfileLimits

end Submission.Obl.br3_selected_profile_affine_block_laws
