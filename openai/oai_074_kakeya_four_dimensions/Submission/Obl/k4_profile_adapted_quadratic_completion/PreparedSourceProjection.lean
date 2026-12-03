import Submission.Obl.k4_profile_adapted_quadratic_completion.NormalProjection
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreparedPacketBaseCap
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeClock
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.SourceJointSupport
import Submission.Lib.K4PhysicalCordoba

/-! The original prepared pair supplies the planar volume domination
needed for physical strip overlap estimates. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def physicalNormalObservation (n : Plane) (z : Incidence) : ℝ × ℝ :=
  NormalProjection.project n (basePoint z)

theorem measurable_physicalNormalObservation (n : Plane) :
    Measurable (physicalNormalObservation n) :=
  (NormalProjection.measurable_project n).comp
    Submission.Obl.k4_clean_cover_graph_atlas.measurable_obsBase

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

include hd hp ha in
theorem PreparedDensitySource.packetLaw_visible_bound
    (q : PreparedDensitySource d k p a H m alpha Sdim tau R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := alpha)) :
    ∀ᵐ z ∂q.packetLaw b.2 b.1,
      ‖NormalProjection.visiblePoint (basePoint z)‖ ≤ d.K k := by
  obtain ⟨M, D, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  rcases (hdata k).2.2.2.1 (p.world b.1) with
    ⟨hnu, hB, hBu, hBi, hP, hPc, hformat, hE, hEI, hEb, hEf, hprior, hfloor⟩
  letI := hnu
  have hlines := (Measure.quasiMeasurePreserving_fst
    (μ := d.ν k (p.world b.1)) (ν := (volume : Measure ℝ))).ae hprior
  have hsource := (Measure.absolutelyContinuous_of_le_smul
    (q.packetLaw_world_domination ha b)).ae_le hlines
  filter_upwards [hsource, ae_restrict_mem (hp.counted_measurable b.1)] with z hz hzb
  have ht := (hp.counted_support b.1 z hzb).2.2.1
  have hunit := Support.block_unit (hp.label_bin b.1) ht
  have hnorm := (hz z.2 hunit).1
  change ‖planarPoint z.1 z.2‖ + ‖planarVelocity z.1‖ ≤ d.K k at hnorm
  change ‖planarPoint z.1 z.2‖ ≤ d.K k
  linarith only [hnorm, norm_nonneg (planarVelocity z.1)]

include hd hp ha in
/-- The same prepared packet law, with its full-reference floor intact,
has a planar Lebesgue ceiling in every fixed unit-normal projection. -/
theorem PreparedDensitySource.packetLaw_physical_projection_cap
    (q : PreparedDensitySource d k p a H m alpha Sdim tau R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := alpha))
    {r0 : ℝ} (hr0 : 0 ≤ r0) (hr0L : r0 ≤ d.L)
    (hrb : r0 ≤ p.r (p.lev b.1)) (hrR : r0 ∈ insert d.L R)
    (n : Plane) (hn : ‖n‖ = 1) :
    (q.packetLaw b.2 b.1).map (physicalNormalObservation n) ≤
      ((ENNReal.ofReal (d.ω k (p.world b.1)) * ENNReal.ofReal (d.N k ^ (-d.f r0 + tau)) *
        ENNReal.ofReal (16 * (1 + p.κ ^ 2))) * ENNReal.ofReal (2 * d.K k)) •
          ((volume : Measure ℝ).prod volume) := by
  have hcap := q.packetLaw_base_cap hd hp ha b hr0 hr0L hrb hrR
  have hs : ∀ᵐ z ∂(q.packetLaw b.2 b.1).map basePoint,
      ‖NormalProjection.visiblePoint z‖ ≤ d.K k := by
    apply (ae_map_iff
      Submission.Obl.k4_clean_cover_graph_atlas.measurable_obsBase.aemeasurable ?_).mpr
      (q.packetLaw_visible_bound hd hp ha b)
    exact measurableSet_le
      Submission.Lib.K4NativeNormalProjection.measurable_spatial.norm measurable_const
  have hh := NormalProjection.normal_projection_cap
    ((q.packetLaw b.2 b.1).map basePoint) _ (d.K k) hcap hs n hn
  rw [Measure.map_map (NormalProjection.measurable_project n)
    Submission.Obl.k4_clean_cover_graph_atlas.measurable_obsBase] at hh
  exact hh

include hd hp ha in
/-- Physical strip energy is charged to the literal prepared original
pair law. Its planar domination is derived internally from the original
density preparation and the original trajectory bounds. -/
theorem PreparedDensitySource.packetLaw_physical_cordoba
    (q : PreparedDensitySource d k p a H m alpha Sdim tau R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := alpha))
    {r0 : ℝ} (hr0 : 0 ≤ r0) (hr0L : r0 ≤ d.L)
    (hrb : r0 ≤ p.r (p.lev b.1)) (hrR : r0 ∈ insert d.L R)
    (n : Plane) (hn : ‖n‖ = 1) {nArm : ℕ} {width : ℝ} (hwidth : 0 < width)
    (offset slope : Fin nArm → ℝ)
    (hsep : ∀ i j, i ≠ j → width ≤ |slope i - slope j|)
    (shade : Fin nArm → Set (ℝ × ℝ)) (hshade : ∀ i, MeasurableSet (shade i))
    (hsub : ∀ i, shade i ⊆ Submission.Lib.K4PhysicalCordoba.physicalStrip
      (offset i) (slope i) width) (weight : Fin nArm → ENNReal) :
    (∫⁻ x, (∑ i, (shade i).indicator (fun _ => weight i) x) ^ 2
      ∂(q.packetLaw b.2 b.1).map (physicalNormalObservation n)) ≤
      (((ENNReal.ofReal (d.ω k (p.world b.1)) * ENNReal.ofReal (d.N k ^ (-d.f r0 + tau)) *
        ENNReal.ofReal (16 * (1 + p.κ ^ 2))) * ENNReal.ofReal (2 * d.K k)) *
        ENNReal.ofReal (64 * width * (1 + Real.log nArm))) * ∑ i, (weight i) ^ 2 := by
  exact Submission.Lib.K4PhysicalCordoba.unordered_cordoba_of_dominated hwidth
    offset slope hsep shade hshade hsub weight _ _
    (q.packetLaw_physical_projection_cap hd hp ha b hr0 hr0L hrb hrR n hn)

include hd hp ha in
/-- The actual original pair, without changing its law, pays the
weighted loss of deleting points where too many physical arms overlap. -/
theorem PreparedDensitySource.packetLaw_physical_overlap_pruning
    (q : PreparedDensitySource d k p a H m alpha Sdim tau R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := alpha))
    {r0 : ℝ} (hr0 : 0 ≤ r0) (hr0L : r0 ≤ d.L)
    (hrb : r0 ≤ p.r (p.lev b.1)) (hrR : r0 ∈ insert d.L R)
    (n : Plane) (hn : ‖n‖ = 1) {nArm : ℕ} {width : ℝ} (hwidth : 0 < width)
    (offset slope : Fin nArm → ℝ)
    (hsep : ∀ i j, i ≠ j → width ≤ |slope i - slope j|)
    (shade : Fin nArm → Set (ℝ × ℝ)) (hshade : ∀ i, MeasurableSet (shade i))
    (hsub : ∀ i, shade i ⊆ Submission.Lib.K4PhysicalCordoba.physicalStrip
      (offset i) (slope i) width) (weight : Fin nArm → ENNReal) (threshold : ENNReal) :
    threshold * (∑ i, weight i *
      ((q.packetLaw b.2 b.1).map (physicalNormalObservation n))
        (shade i ∩ {x | threshold ≤ ∑ j, (shade j).indicator (fun _ => weight j) x})) ≤
      (((ENNReal.ofReal (d.ω k (p.world b.1)) * ENNReal.ofReal (d.N k ^ (-d.f r0 + tau)) *
        ENNReal.ofReal (16 * (1 + p.κ ^ 2))) * ENNReal.ofReal (2 * d.K k)) *
        ENNReal.ofReal (64 * width * (1 + Real.log nArm))) * ∑ i, (weight i) ^ 2 := by
  exact Submission.Lib.K4PhysicalCordoba.unordered_physical_overlap_pruning hwidth
    offset slope hsep shade hshade hsub weight _ _ threshold
    (q.packetLaw_physical_projection_cap hd hp ha b hr0 hr0L hrb hrR n hn)

end Prepared

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
