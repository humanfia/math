import Submission.Obl.k4_profile_adapted_quadratic_completion.GoodSourceOccupancy
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.SourceSlices

/-! Positive hidden-bin support of the actual prepared original-pair law.
All density bands and absolute continuity are supplied by that law's existing
preparation; no support or typicality oracle is requested. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section

section Prepared

variable {d : ProblemData} {Sdim eta : ℝ} (hd : d.Valid Sdim eta) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {kappa delta0 sigma : ℝ}
    {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k)
      d.f kappa m s delta0 Mp Dp sigma)
    {a : AtlasData p} {gain : ℝ} {Mf Df degree : ℕ} {alpha e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k)
      m s gain Mf Df degree alpha e H)
    {tau : ℝ} {R U : Finset ℝ}

include hd in
theorem PreparedDensitySource.packetLaw_pure_band
    (q : PreparedDensitySource d k p a H m alpha Sdim tau R U)
    (v : Fin a.n) (b : Fin p.C) {r : ℝ}
    (hr : 0 ≤ r) (hrL : r ≤ d.L) (hrR : r ∈ insert d.L R) :
    ∀ᵐ z ∂q.packetLaw v b,
      ENNReal.ofReal (d.N k ^ (-d.f r - tau)) ≤
        d.g k (p.world (a.original v)) r
          (observation (d.B k (p.world (a.original v))) (delta (d.N k) r) z) ∧
      d.g k (p.world (a.original v)) r
          (observation (d.B k (p.world (a.original v))) (delta (d.N k) r) z) ≤
        ENNReal.ofReal (d.N k ^ (-d.f r + tau)) := by
  have hg := (hd.2.2.2.2.2.2.2.2.2.1 k (p.world (a.original v)) r hr hrL).1
  have hobs : Measurable (observation (d.B k (p.world (a.original v)))
      (delta (d.N k) r)) :=
    Submission.Lib.K4ChartLifting.measurable_obs _ _
  have hs : ∀ᵐ z ∂sourceSlice q.law v,
      ENNReal.ofReal (d.N k ^ (-d.f r - tau)) ≤
        d.g k (p.world (a.original v)) r
          (observation (d.B k (p.world (a.original v))) (delta (d.N k) r) z) ∧
      d.g k (p.world (a.original v)) r
          (observation (d.B k (p.world (a.original v))) (delta (d.N k) r) z) ≤
        ENNReal.ofReal (d.N k ^ (-d.f r + tau)) := by
    apply sourceSlice_ae q.law v
    · exact (measurableSet_le measurable_const (hg.comp hobs)).inter
        (measurableSet_le (hg.comp hobs) measurable_const)
    · filter_upwards [q.pure] with z hz htag
      simpa only [htag] using hz r hrR
  exact ae_restrict_of_ae hs

include hd hp in
theorem PreparedDensitySource.packetLaw_finite
    (q : PreparedDensitySource d k p a H m alpha Sdim tau R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := alpha)) :
    IsFiniteMeasure (q.packetLaw b.2 b.1) := by
  obtain ⟨M, D, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  letI : IsProbabilityMeasure (d.ν k (p.world b.1)) := ((hdata k).2.2.2.1 _).1
  constructor
  apply lt_of_le_of_lt (q.packetLaw_mass_le_reference hp b)
  rw [originalReference_eq]
  exact lt_top_iff_ne_top.mpr
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (measure_ne_top _ _))

include hd hp ha in
/-- Every actual prepared original pair has a fine observation density
whose positive bins obey the original profile's occupancy bound. This uses
the SAME pair law which carries the full original reference floor. -/
theorem PreparedDensitySource.packetLaw_native_occupancy
    (q : PreparedDensitySource d k p a H m alpha Sdim tau R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := alpha))
    {coarse fine : ℝ} (hc : 0 ≤ coarse) (hcf : coarse ≤ fine)
    (hf : fine ≤ d.L) (hcR : coarse ∈ insert d.L R) (hfR : fine ∈ insert d.L R)
    (mBin : ℕ)
    (hm : Submission.Lib.K4ChartLifting.binRatio (d.N k) coarse fine = 2 ^ mBin) :
    ∃ j : Observation → ENNReal, Measurable j ∧
      (q.packetLaw b.2 b.1).map
        (observation (d.B k (p.world b.1)) (delta (d.N k) fine)) =
          (volume.prod Measure.count).withDensity j ∧
      ∀ᵐ x ∂(volume : Measure Base), ∀ n : ℤ, ∀ I : Finset (Fin (2 ^ mBin)),
        (∀ i ∈ I, j (x, Submission.Lib.K4ExactProblemOps.fineIdx mBin n i) ≠ 0) →
        (I.card : ℝ) ≤ d.N k ^ (d.f fine - d.f coarse + 2 * tau) := by
  classical
  have hw : p.world (a.original b.2) = p.world b.1 :=
    (Finset.mem_filter.mp b.2.2).2.2.1
  have hdom := (Measure.restrict_le_self :
      q.packetLaw b.2 b.1 ≤ sourceSlice q.law b.2).trans
    (ha.sourceSlice_domination q.law q.dominated b.2)
  rw [hw] at hdom
  have hac := Measure.absolutelyContinuous_of_le_smul hdom
  letI := q.packetLaw_finite hd hp b
  have hcoarse := hd.2.2.2.2.2.2.2.2.2.1 k (p.world b.1) coarse hc (hcf.trans hf)
  have hfine := hd.2.2.2.2.2.2.2.2.2.1 k (p.world b.1) fine (hc.trans hcf) hf
  have hgood : ∀ᵐ z ∂q.packetLaw b.2 b.1,
      ENNReal.ofReal (d.N k ^ (-d.f fine - tau)) ≤
        d.g k (p.world b.1) fine
          (observation (d.B k (p.world b.1)) (delta (d.N k) fine) z) ∧
      d.g k (p.world b.1) coarse
          (observation (d.B k (p.world b.1)) (delta (d.N k) coarse) z) ≤
        ENNReal.ofReal (d.N k ^ (-d.f coarse + tau)) := by
    filter_upwards [q.packetLaw_pure_band hd b.2 b.1 (hc.trans hcf) hf hfR,
      q.packetLaw_pure_band hd b.2 b.1 hc (hcf.trans hf) hcR] with z hz hz'
    simpa only [hw] using And.intro hz.1 hz'.2
  exact exists_good_source_native_density_with_occupancy
    (d.incidenceMeasure k (p.world b.1)) (q.packetLaw b.2 b.1) hac
    (by linarith only [hd.1 k]) hcf (d.B k (p.world b.1)) mBin hm
    (d.g k (p.world b.1) fine) (d.g k (p.world b.1) coarse)
    hfine.1 hcoarse.1 hfine.2 hcoarse.2 hgood

include hd hp ha in
/-- The repaired tolerance bounds every populated window of the SAME
prepared original pair. The occupancy deficit is charged explicitly. -/
theorem PreparedDensitySource.packetLaw_native_window_bound
    (q : PreparedDensitySource d k p a H m alpha Sdim tau R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := alpha))
    {coarse fine : ℝ} (hc : 0 ≤ coarse) (hcf : coarse ≤ fine)
    (hf : fine ≤ d.L) (hcR : coarse ∈ insert d.L R) (hfR : fine ∈ insert d.L R)
    (mBin : ℕ)
    (hm : Submission.Lib.K4ChartLifting.binRatio (d.N k) coarse fine = 2 ^ mBin)
    {d1 rho theta : ℝ} (hd1 : d1 < 1) (hgain : 0 ≤ gain)
    (htheta : theta ≤ (1 - d1) * rho / 1000) (hdelta : delta0 ≤ theta * gain)
    (hprofile : ∀ r, 0 ≤ r → r ≤ d.L → |d.f r - d.f 0 - d1 * r| ≤ delta0 * d.L) :
    ∃ j : Observation → ENNReal, Measurable j ∧
      (q.packetLaw b.2 b.1).map
        (observation (d.B k (p.world b.1)) (delta (d.N k) fine)) =
          (volume.prod Measure.count).withDensity j ∧
      ∀ᵐ x ∂(volume : Measure Base), ∀ n : ℤ, ∀ I : Finset (Fin (2 ^ mBin)),
        (∀ i ∈ I, j (x, Submission.Lib.K4ExactProblemOps.fineIdx mBin n i) ≠ 0) →
        ∀ loss : ℝ, d.N k ^ (fine - coarse - loss) ≤ (I.card : ℝ) →
          fine - coarse ≤ rho * gain * d.L / 500 + (2 * tau + loss) / (1 - d1) := by
  obtain ⟨j, hj, hlaw, hocc⟩ := q.packetLaw_native_occupancy hd hp ha b hc hcf hf hcR hfR mBin hm
  refine ⟨j, hj, hlaw, ?_⟩
  filter_upwards [hocc] with x hx
  intro n I hI loss hcount
  exact populated_window_length_bound (by linarith only [hd.1 k]) hd1 hgain
    hd.2.2.2.1.le htheta hdelta hprofile hc (hcf.trans hf) (hc.trans hcf) hf
    hcount (hx n I hI)

end Prepared

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
