import Submission.Obl.k4_profile_adapted_quadratic_completion.PreparedSourceProjection
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeBaseGeometry

/-! Normal projection in the actual original packet clock and frame.
Its Lebesgue ceiling has the SAME full original reference as its source
floor. No packet-size powers or selected-source normalization are lost. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def nativeNormalObservation {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (n : Plane) (z : Incidence) : ℝ × ℝ :=
  NormalProjection.project n (originalBaseEncoding p b hQ (basePoint z))

theorem measurable_nativeNormalObservation {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (n : Plane) :
    Measurable (nativeNormalObservation p b hQ n) :=
  (NormalProjection.measurable_project n).comp
    ((originalBaseEncoding p b hQ).measurable.comp
      Submission.Obl.k4_clean_cover_graph_atlas.measurable_obsBase)

def packetNormalFactor (N loss tau kappa : ℝ) : ENNReal :=
  packetBaseFactor N loss tau kappa * ENNReal.ofReal (2 * kappa)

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

include hp in
theorem original_counted_native_visible_bound (b : Fin p.C) (z : Incidence)
    (hz : z ∈ p.counted b) :
    ‖NormalProjection.visiblePoint
      (originalBaseEncoding p b (hp.chart b).1 (basePoint z))‖ ≤ p.κ := by
  have hs := hp.counted_support b z hz
  have hwhole := ((hp.chart b).2.2.2.2.2.2.2.2.2.1 z.1 hs.2.1).2.2 z.2 hs.2.2.1
  rw [originalBaseEncoding_apply]
  convert hwhole.1 using 1
  congr 1
  ext i
  fin_cases i <;> rfl

include hd hp ha in
/-- The original packet's actual normalized base ceiling projects to a
planar ceiling with its full original reference still a scalar factor. -/
theorem PreparedDensitySource.packetLaw_native_projection_cap_at
    (q : PreparedDensitySource d k p a H m alpha Sdim tau R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := alpha))
    (hrL : p.r (p.lev b.1) ≤ d.L) {r0 loss : ℝ}
    (hr0 : 0 ≤ r0) (hrb : r0 ≤ p.r (p.lev b.1))
    (hgap : p.r (p.lev b.1) - r0 ≤ loss) (hrR : r0 ∈ insert d.L R)
    (n : Plane) (hn : ‖n‖ = 1) :
    (q.packetLaw b.2 b.1).map (nativeNormalObservation p b.1 (hp.chart b.1).1 n) ≤
      (packetNormalFactor (d.N k) loss tau p.κ *
        originalReference p (d.ω k) (d.ν k) b.1) • ((volume : Measure ℝ).prod volume) := by
  let Z := originalBaseEncoding p b.1 (hp.chart b.1).1 ∘ basePoint
  have hZ : Measurable Z :=
    (originalBaseEncoding p b.1 (hp.chart b.1).1).measurable.comp
      Submission.Obl.k4_clean_cover_graph_atlas.measurable_obsBase
  have hcap := q.normalized_packet_cap_at hd hp ha b hrL hr0 hrb hgap hrR
  have hbounded : ∀ᵐ z ∂(q.packetLaw b.2 b.1).map Z,
      ‖NormalProjection.visiblePoint z‖ ≤ p.κ := by
    apply (ae_map_iff hZ.aemeasurable ?_).mpr
    · filter_upwards [ae_restrict_mem (hp.counted_measurable b.1)] with z hz
      exact original_counted_native_visible_bound hp b.1 z hz
    · exact measurableSet_le
        Submission.Lib.K4NativeNormalProjection.measurable_spatial.norm measurable_const
  have hh := NormalProjection.normal_projection_cap
    ((q.packetLaw b.2 b.1).map Z) _ p.κ hcap hbounded n hn
  rw [Measure.map_map (NormalProjection.measurable_project n) hZ] at hh
  have hscalar :
      (packetBaseFactor (d.N k) loss tau p.κ * originalReference p (d.ω k) (d.ν k) b.1) *
          ENNReal.ofReal (2 * p.κ) =
        packetNormalFactor (d.N k) loss tau p.κ *
          originalReference p (d.ω k) (d.ν k) b.1 := by
    unfold packetNormalFactor
    ac_rfl
  rw [hscalar] at hh
  exact hh

include hd hp ha in
/-- A fixed finer density grid supplies the comparison depth internally
for every original pair. The projection keeps that pair's original floor. -/
theorem PreparedDensitySource.packetLaw_native_projection_cap {loss : ℝ} (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m alpha Sdim tau
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := alpha))
    (hrL : p.r (p.lev b.1) ≤ d.L) (n : Plane) (hn : ‖n‖ = 1) :
    (q.packetLaw b.2 b.1).map (nativeNormalObservation p b.1 (hp.chart b.1).1 n) ≤
      (packetNormalFactor (d.N k) loss tau p.κ *
        originalReference p (d.ω k) (d.ν k) b.1) • ((volume : Measure ℝ).prod volume) := by
  obtain ⟨r0, hrR, hrb, hgap⟩ :=
    Submission.Obl.k4_uncapped_native_capping.UWE.exists_coarseDepthGrid hloss
      (hp.level_bounds _ (hp.label_level b.1)).2.1.le hrL
  have hr0 := (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid_bounds
    hd.2.2.2.1.le hloss hrR).1
  exact q.packetLaw_native_projection_cap_at hd hp ha b hrL hr0 hrb hgap.le
    (Finset.mem_insert_of_mem hrR) n hn

include hd hp ha in
/-- Native physical-overlap deletion is paid directly against the same
full reference as the actual prepared pair floor. -/
theorem PreparedDensitySource.packetLaw_native_overlap_pruning {loss : ℝ} (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m alpha Sdim tau
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := alpha))
    (hrL : p.r (p.lev b.1) ≤ d.L) (n : Plane) (hn : ‖n‖ = 1)
    {nArm : ℕ} {width : ℝ} (hwidth : 0 < width)
    (offset slope : Fin nArm → ℝ)
    (hsep : ∀ i j, i ≠ j → width ≤ |slope i - slope j|)
    (shade : Fin nArm → Set (ℝ × ℝ)) (hshade : ∀ i, MeasurableSet (shade i))
    (hsub : ∀ i, shade i ⊆ Submission.Lib.K4PhysicalCordoba.physicalStrip
      (offset i) (slope i) width) (weight : Fin nArm → ENNReal) (threshold : ENNReal) :
    let P := (q.packetLaw b.2 b.1).map (nativeNormalObservation p b.1 (hp.chart b.1).1 n)
    threshold * (∑ i, weight i * P
        (shade i ∩ {x | threshold ≤ ∑ j, (shade j).indicator (fun _ => weight j) x})) ≤
      ((packetNormalFactor (d.N k) loss tau p.κ *
          originalReference p (d.ω k) (d.ν k) b.1) *
        ENNReal.ofReal (64 * width * (1 + Real.log nArm))) * ∑ i, (weight i) ^ 2 := by
  exact Submission.Lib.K4PhysicalCordoba.unordered_physical_overlap_pruning hwidth
    offset slope hsep shade hshade hsub weight _ _ threshold
    (q.packetLaw_native_projection_cap hd hp ha hloss b hrL n hn)

end Prepared

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
