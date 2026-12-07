/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/RegularLocalBound.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, audited commit298af90d.
-- Existing source attributions are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RelativeWindow
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Localization
import Submission.Lib.BR3PrefixMass

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

open Submission.Lib.BR3Incidence (Plane Nonconcentrated residual)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- Apply an actual local incidence estimate after the point-cell zoom,
retaining the original common fibre size. Common prefix populations are
extracted from the original fibres; separation of their zoomed images is
provided by the accepted canonical model. -/
theorem local_bound_of_regular_fibres {δ R r η s d CP CT L : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hR1 : R ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hscale : R * r = δ) (q : Plane) (hq : |q 0| ≤ 1)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hCP : 1 ≤ CP) (hCT : 1 ≤ CT)
    (hpointLoss : (3600 * CP) * (6 * r) ^ d ≤ (3 * R / 4) ^ (-η))
    (hlineLoss : 3136 * CT * (12 : ℝ) ^ s ≤ (3 * R / 4) ^ (-η))
    (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ)
    (hP : P.Nonempty) (hm : 0 < m)
    (hPbox : ∀ x ∈ P, |x 0 - q 0| ≤ r ∧ |x 1 - q 1| ≤ r)
    (hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y)
    (hPnc : Nonconcentrated δ d CP P)
    (hTslope : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1)
    (hTinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ δ)
    (hTnc : ∀ x ∈ P, Nonconcentrated δ s CT (T x))
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hreg : ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R z =
        Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l)).card =
      ((T y).filter (fun z => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R z =
        Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l')).card)
    (hEstimate : ScaleEstimate (3 * R / 4) η s d (fun k => L * k)) (hL : 0 ≤ L) :
    (L / 3136) * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  obtain ⟨n, μ, hn, hμ, hproduct, hdegree, huniform⟩ :=
    Submission.Lib.BR3PrefixMass.common_population P T
      (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R) m hP hm hcard hreg
  obtain ⟨Q, n', μ', V, _, _, _, hn', hμ', hpop, hcfg, hlift⟩ :=
    canonical_local_configuration hδ hR hR1 hr hr1 hscale q hq hs hd hCP hCT
      hpointLoss hlineLoss P T n μ hP hn hμ hPbox hPsep hPnc
      hTslope hTinc hTnc hdegree huniform
  have hh := local_union_bound_of_configuration hEstimate hL
    P (Q.image (localPoint r q)) T V n μ n' μ' hn' hμ' hcfg hpop hlift
  simpa only [mul_assoc, ← Nat.cast_mul, hproduct] using hh

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
