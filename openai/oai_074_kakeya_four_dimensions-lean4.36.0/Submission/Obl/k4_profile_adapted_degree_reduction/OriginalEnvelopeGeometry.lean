import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalMarkGeometry
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalEnvelopePreparation

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalEnvelopeGeometry

open MeasureTheory Set Metric
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCorePreparation
open Submission.Obl.k4_profile_adapted_degree_reduction.IncoherentAssembly

noncomputable section
set_option autoImplicit false

set_option maxRecDepth 4096 in
def geometry {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p}
    {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ} {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df q α e H)
    {loss τ lam : ℝ} (hloss : 0 < loss) (hlam : 0 ≤ lam)
    (hH : 1936 ≤ d.N k ^ lam) (hκH : p.κ ≤ d.N k ^ lam)
    (hlossH : d.N k ^ loss ≤ d.N k ^ lam) (hτH : d.N k ^ τ ≤ d.N k ^ lam)
    {Good : Fin (d.W k) → Set Incidence} (hGood : ∀ w, MeasurableSet (Good w))
    (hpure : ∀ w z, z ∈ Good w →
      ∀ u ∈ Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss,
        d.g k w u (observation (d.B k w) (delta (d.N k) u) z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f u+τ)))
    {D J : ℕ} {hr : 0 < ((d.N k ^ lam)^100)⁻¹}
    {ht : 0 < preclassRefineMesh (d.N k ^ lam) J}
    (cuts : CoreCuts hp a α Good loss τ ((d.N k ^ lam)^100)⁻¹ (preclassRefineMesh (d.N k ^ lam) J)
      hr ht (ENNReal.ofReal ((d.N k ^ lam)^5)⁻¹) (ENNReal.ofReal ((d.N k ^ lam)^310)⁻¹)
      (ENNReal.ofReal ((d.N k ^ lam)^preclassMarkedPower J)⁻¹)
      ((d.N k ^ lam)^preclassMarkedPower J) J)
    (hjet : JetBound D J) (hD : 578 ≤ D)
    (v : Fin a.n) (iFine : ℕ) (hideep : a.level < iFine)
    (hdepth : (2 : ℝ)^p.T a.level*d.N k ^ (a.gain*d.L+|p.nw a.level|+4*α) ≤ (2 : ℝ)^p.T iFine)
    (hrFineL : p.r iFine ≤ d.L)
    (hgap : 2*p.κ^2*(packetCoreNear p.κ*delta (d.N k) (p.r iFine)) ≤ delta (d.N k) (p.r a.level))
    (hB : ∀ w, 0 < d.B k w) (hω : 0 < d.ω k (p.world (a.original v)))
    (Uquery : ℝ) (hUquery : 0 ≤ Uquery) (hUqueryH : Uquery ≤ 4*(d.N k ^ lam)^2)
    (offset : ℤ → ℝ) (ρgain : ℝ) (hbase : 12*lam ≤ ρgain) :
    MarkGeometry p (fun b => (hp.chart b).1) (zero_lt_one.trans_le hp.one_le_slack)
      (p.world (a.original v)) iFine loss τ ρgain
        (((d.N k ^ lam)^preclassMarkedPower J)⁻¹) := by
  have hN : 0 < d.N k := by linarith only [hd.1 k]
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hH729 : 729 ≤ d.N k ^ lam := by linarith only [hH]
  have hH1 : 1 ≤ d.N k ^ lam := by linarith only [hH]
  have ht1 := (preclass_mesh_bounds hH729 J).2.1
  have hr1 : ((d.N k ^ lam)^100)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hH1)
  have hrt : ((d.N k ^ lam)^100)⁻¹*preclassRefineMesh (d.N k ^ lam) J ≤ 1 :=
    (mul_le_of_le_one_left ht.le hr1).trans (by linarith only [ht1])
  have hwindow := OriginalEnvelopePreparation.window_constant_envelope hκ.le hH hκH hUquery hUqueryH
  have hpow : (d.N k ^ lam)^12=d.N k ^ (12*lam) := by
    rw [← Real.rpow_mul_natCast hN.le]
    congr 1
    ring
  rw [hpow] at hwindow
  exact OriginalMarkGeometry.geometry hd hp ha hloss hr ht ht1 hrt hGood hpure cuts (by positivity)
    (preclass_mesh_bounds hH729 J).2.2.1
    (preclass_parent_norming_floor hN hp.one_le_slack hH729 hκH hlossH hτH)
    hjet hD (OriginalEnvelopePreparation.norming_mesh hκ hH729 hκH J) v iFine hideep hdepth
    hrFineL hgap hB hω Uquery hUquery offset (12*lam) ρgain (by positivity) hbase hwindow

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalEnvelopeGeometry
