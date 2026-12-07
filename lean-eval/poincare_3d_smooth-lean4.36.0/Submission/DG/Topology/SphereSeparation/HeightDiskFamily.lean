-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/QuadraticRadialCurveManifold.lean, DifferentialGeometry/Topology/PlanarJordan/QuadraticCaps.lean, DifferentialGeometry/Topology/Morse/RegularLevel/QuadraticFamily.lean, DifferentialGeometry/Topology/SphereSeparation/HeightExtremum.lean, DifferentialGeometry/Topology/SphereSeparation/HeightCap.lean, DifferentialGeometry/Topology/SphereSeparation/HeightCapTransport.lean, DifferentialGeometry/Topology/SphereSeparation/HeightCapVelocity.lean, DifferentialGeometry/Topology/SphereSeparation/HeightCapIsotopy.lean, DifferentialGeometry/Topology/SphereSeparation/HeightDiskFamily.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.ODE.QuadraticRadialCurve
import Submission.DG.Analysis.ODE.IntegralCurveNaturality
import Submission.DG.Analysis.ODE.Flow.CompactSupport
import Submission.DG.Topology.VectorField.PartialDiffeomorphLinearization
import Submission.DG.Topology.LevelSet.QuadraticGraph
import Submission.DG.Topology.PlanarJordan.InnermostDisk
import Submission.DG.Topology.FiberwiseHomeomorph
import Submission.DG.Topology.Morse.RegularLevel.Family
import Submission.DG.Topology.Morse.RegularLevel.QuadraticField
import Submission.DG.Topology.SphereSeparation.HeightNormalForm
import Submission.DG.Topology.Morse.ExtremumIndex
import Submission.DG.Topology.Morse.QuadraticSublevel
import Submission.DG.Topology.SphereSeparation.HeightStraightening
import Submission.DG.Topology.Diffeomorph.Translation
import Submission.DG.Topology.Diffeomorph.QuadraticFiberFlow
import Submission.DG.Topology.SphereSeparation.HeightLevel
import Submission.DG.Topology.Embedding.RelativeAmbientIsotopy
import Submission.DG.Topology.Embedding.Factor
import Submission.DG.Topology.Embedding.LinearEquiv
import Submission.DG.Topology.Diffeomorph.IsotopyInterpolation
import Submission.DG.Topology.Diffeomorph.Fiberwise

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/QuadraticRadialCurveManifold.lean ======
section


open Set Manifold Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.ODE

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ F H}

theorem isMIntegralCurveOn_comp_quadraticRadialCurve
    (χ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (V : (x : M) → TangentSpace I x)
    (b : ℝ) {x : E} (hx : x ≠ 0) {s : Set ℝ}
    (hdomain : ∀ t ∈ s, 0 < 1 + 2 * b * t / ‖x‖ ^ 2 ∧ quadraticRadialCurve b x t ∈ χ.source)
    (hcoords : ∀ t ∈ s,
      mfderiv I 𝓘(ℝ, E) χ.symm (χ (quadraticRadialCurve b x t))
          (V (χ (quadraticRadialCurve b x t))) =
        (b / ‖quadraticRadialCurve b x t‖ ^ 2) • quadraticRadialCurve b x t) :
    IsMIntegralCurveOn (χ ∘ quadraticRadialCurve b x) V s := by
  have hcurve : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) (quadraticRadialCurve b x)
      (fun y => (b / ‖y‖ ^ 2) • y) s :=
    isMIntegralCurveOn_iff_isIntegralCurveOn.mpr
      (fun t ht => (hasDerivAt_quadraticRadialCurve b hx (hdomain t ht).1).hasDerivWithinAt)
  apply hcurve.map (fun t ht => χ.mdifferentiableAt (by simp) (hdomain t ht).2)
  intro t ht
  let y := quadraticRadialCurve b x t
  have hy : y ∈ χ.source := (hdomain t ht).2
  have hback : mfderiv 𝓘(ℝ, E) I χ y
      (mfderiv I 𝓘(ℝ, E) χ.symm (χ y) (V (χ y))) = V (χ y) := by
    rw [← DifferentialGeometry.VectorField.inverse_mfderiv_partialDiffeomorph χ (by simp) hy]
    exact (DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph χ
      (by simp) hy).self_apply_inverse _
  exact (congrArg (mfderiv 𝓘(ℝ, E) I χ y) (hcoords t ht)).symm.trans hback

theorem curveAt_eqOn_comp_quadraticRadialCurve [I.Boundaryless] [IsManifold I 1 M] [T2Space M]
    (χ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (V : (x : M) → TangentSpace I x)
    (hV : ContMDiff I I.tangent 1 (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ V)
    (b : ℝ) {x : E} (hx : x ≠ 0) {u v : ℝ} (hzero : 0 ∈ Ioo u v)
    (hdomain : ∀ t ∈ Ioo u v, 0 < 1 + 2 * b * t / ‖x‖ ^ 2 ∧ quadraticRadialCurve b x t ∈ χ.source)
    (hcoords : ∀ t ∈ Ioo u v,
      mfderiv I 𝓘(ℝ, E) χ.symm (χ (quadraticRadialCurve b x t))
          (V (χ (quadraticRadialCurve b x t))) =
        (b / ‖quadraticRadialCurve b x t‖ ^ 2) • quadraticRadialCurve b x t) :
    EqOn (curveAt V hcomplete (χ x)) (χ ∘ quadraticRadialCurve b x) (Ioo u v) := by
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hzero hV
    ((curveAt_integralCurve V hcomplete (χ x)).isMIntegralCurveOn _)
    (isMIntegralCurveOn_comp_quadraticRadialCurve χ V b hx hdomain hcoords)
    (by simp [curveAt_zero])

theorem exists_pos_curveAt_eq_quadraticRadialCurve_on_compact
    [I.Boundaryless] [IsManifold I 1 M] [T2Space M]
    (χ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (V : (x : M) → TangentSpace I x)
    (hV : ContMDiff I I.tangent 1 (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ V)
    (b : ℝ) {C : Set E} (hC : IsCompact C) (hCχ : C ⊆ χ.source \ {0})
    (hcoords : ∀ᶠ z in 𝓝ˢ (χ '' C),
      mfderiv I 𝓘(ℝ, E) χ.symm z (V z) = (b / ‖χ.symm z‖ ^ 2) • χ.symm z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ C, ∀ t ∈ Ioo (-ε) ε,
      curveAt V hcomplete (χ x) t = χ (quadraticRadialCurve b x t) := by
  obtain ⟨U, hU, hCU, hUcoords⟩ := eventually_nhdsSet_iff_exists.mp hcoords
  let good : Set (E × ℝ) := {p | 0 < 1 + 2 * b * p.2 / ‖p.1‖ ^ 2 ∧
    quadraticRadialCurve b p.1 p.2 ∈ χ.source ∧ χ (quadraticRadialCurve b p.1 p.2) ∈ U}
  have hgood : good ∈ (𝓝ˢ C) ×ˢ 𝓝 (0 : ℝ) := by
    apply hC.mem_nhdsSet_prod_of_forall
    intro x hx
    rw [← nhds_prod_eq]
    have hx0 : x ≠ 0 := (hCχ hx).2
    have hr : ContinuousAt (fun p : E × ℝ => 1 + 2 * b * p.2 / ‖p.1‖ ^ 2) (x, 0) :=
      continuousAt_const.add ((continuousAt_const.mul continuousAt_snd).div
        (continuousAt_fst.norm.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0)))
    have hcurve := continuousAt_quadraticRadialCurve b (p := (x, 0)) hx0
    have hχ : ContinuousAt (fun p : E × ℝ => χ (quadraticRadialCurve b p.1 p.2)) (x, 0) :=
      (χ.toOpenPartialHomeomorph.continuousAt
        (show quadraticRadialCurve b x 0 ∈ χ.source by simpa using (hCχ hx).1)).comp
          (x := (x, 0)) (f := fun p : E × ℝ => quadraticRadialCurve b p.1 p.2) hcurve
    have hrpos : ∀ᶠ p : E × ℝ in 𝓝 (x, 0), 0 < 1 + 2 * b * p.2 / ‖p.1‖ ^ 2 :=
      hr.eventually (Ioi_mem_nhds (by simp))
    have hsource : ∀ᶠ p : E × ℝ in 𝓝 (x, 0), quadraticRadialCurve b p.1 p.2 ∈ χ.source :=
      hcurve.preimage_mem_nhds (χ.open_source.mem_nhds (by simpa using (hCχ hx).1))
    have htarget : ∀ᶠ p : E × ℝ in 𝓝 (x, 0), χ (quadraticRadialCurve b p.1 p.2) ∈ U :=
      hχ.preimage_mem_nhds (hU.mem_nhds (by simpa using hCU (mem_image_of_mem χ hx)))
    exact hrpos.and (hsource.and htarget)
  obtain ⟨S, hS, T, hT, hST⟩ := Filter.mem_prod_iff.mp hgood
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.mp hT
  have hg {x : E} (hx : x ∈ C) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) : (x, t) ∈ good := by
    apply hST
    refine ⟨subset_of_mem_nhdsSet hS hx, hεT ?_⟩
    rw [Real.ball_eq_Ioo]
    simpa only [zero_sub, zero_add] using ht
  refine ⟨ε, hε, ?_⟩
  intro x hx t ht
  apply curveAt_eqOn_comp_quadraticRadialCurve χ V hV hcomplete b ((hCχ hx).2)
    (show 0 ∈ Ioo (-ε) ε from ⟨neg_neg_of_pos hε, hε⟩)
    (fun s hs => ⟨(hg hx hs).1, (hg hx hs).2.1⟩) ?_ ht
  intro s hs
  have h := hUcoords _ (hg hx hs).2.2
  have hinv := χ.left_inv (hg hx hs).2.1
  exact h.trans (congrArg (fun y : E => (b / ‖y‖ ^ 2) • y) hinv)

end DifferentialGeometry.Analysis.ODE
end
-- ====== end DifferentialGeometry/Analysis/ODE/QuadraticRadialCurveManifold.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/QuadraticCaps.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.PlanarJordan


theorem image_closedBall_eq_of_image_quadratic_level_eq
    {M : Type*} (f : M → Schoenflies.Plane × ℝ)
    (A₀ A₁ : (Schoenflies.Plane × ℝ) ≃ₜ (Schoenflies.Plane × ℝ))
    (hA₀ : ∀ z, (A₀ z).2 = z.2) (hA₁ : ∀ z, (A₁ z).2 = z.2)
    (D : Schoenflies.Plane ≃ₜ Schoenflies.Plane)
    {c₀ c₁ α₀ α₁ r₀ r₁ : ℝ} (hα₀ : α₀ ≠ 0) (hα₁ : α₁ ≠ 0)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) {K₀ K₁ : Set M}
    (hK₀ : {x | (f x).2 = c₀ + α₀ / 2 * r₀ ^ 2} ⊆ K₀)
    (hK₁ : {x | (f x).2 = c₁ + α₁ / 2 * r₁ ^ 2} ⊆ K₁)
    (hcap₀ : f '' K₀ = (fun y => A₀ (y, c₀ + α₀ / 2 * ‖y‖ ^ 2)) '' closedBall 0 r₀)
    (hcap₁ : f '' K₁ = (fun y => A₁ (y, c₁ + α₁ / 2 * ‖y‖ ^ 2)) '' closedBall 0 r₁)
    (hD : D '' ((fun x => (f x).1) '' {x | (f x).2 = c₀ + α₀ / 2 * r₀ ^ 2}) =
      (fun x => (f x).1) '' {x | (f x).2 = c₁ + α₁ / 2 * r₁ ^ 2}) :
    D '' ((fun y => (A₀ (y, c₀ + α₀ / 2 * r₀ ^ 2)).1) '' closedBall 0 r₀) =
      (fun y => (A₁ (y, c₁ + α₁ / 2 * r₁ ^ 2)).1) '' closedBall 0 r₁ := by
  rw [Function.image_level_eq_image_sphere_of_image_quadratic_graph_eq f A₀
      hA₀ hα₀ hr₀.le hK₀ hcap₀,
    Function.image_level_eq_image_sphere_of_image_quadratic_graph_eq f A₁
      hA₁ hα₁ hr₁.le hK₁ hcap₁] at hD
  rw [image_image] at hD ⊢
  exact image_closedBall_eq_of_image_sphere_eq
    ((A₀.restrictFiber hA₀ (c₀ + α₀ / 2 * r₀ ^ 2)).trans D)
    (A₁.restrictFiber hA₁ (c₁ + α₁ / 2 * r₁ ^ 2)) 0 0 hr₀ hr₁ hD

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/QuadraticCaps.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/RegularLevel/QuadraticFamily.lean ======
section


open Set Filter Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Topology.Morse

theorem exists_diffeomorph_family_level_transport_radial_on_disjoint_charts
    {E F H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ F H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {ι : Type*} [Finite ι]
    (χ : ι → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c α : ι → ℝ} (hα : ∀ i, α i ≠ 0)
    (hnormal : ∀ i, ∀ y ∈ (χ i).source, f (χ i y) = c i + α i / 2 * ‖y‖ ^ 2)
    {a b : ℝ} (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hregular : ∀ x ∈ f ⁻¹' Icc a b, ¬ IsCriticalPointAt I f x)
    {C : ι → Set E} (hC : ∀ i, IsCompact (C i))
    (hCχ : ∀ i, C i ⊆ (χ i).source \ {0})
    (hdisjoint : Pairwise (fun i j => Disjoint
      (χ i '' ((χ i).source \ {0})) (χ j '' ((χ j).source \ {0})))) :
    ∃ Φ : ℝ → M ≃ₘ⟮I, I⟯ M, ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
      Φ a = Diffeomorph.refl I M ∞ ∧
      (∀ t ∈ Icc a b, (Φ t '' (f ⁻¹' {a}) = f ⁻¹' {t}) ∧
        (Φ t '' sublevel f a = sublevel f t)) ∧
      ∀ i, ∀ x ∈ C i, ∀ s t : ℝ, s - t ∈ Ioo (-ε i) (ε i) →
        Φ t ((Φ s).symm (χ i x)) = χ i (quadraticRadialCurve (-(α i)⁻¹) x (s - t)) := by
  have hχC (i : ι) : IsCompact (χ i '' C i) :=
    (hC i).image_of_continuousOn ((χ i).contMDiffOn.continuousOn.mono
      (fun _ hx => (hCχ i hx).1))
  obtain ⟨V, hV, hsupp, hdf, hrate, hcoords⟩ :=
    exists_unitSpeedVectorField_radial_nhds_on_disjoint_charts χ hf hα hnormal
      hcompact hregular (isCompact_iUnion hχC) (fun i => image_mono (hCχ i)) hdisjoint
  let hc := exists_globalIntegralCurve_of_compactSupport V hV hsupp
  have hcoords' (i : ι) : ∀ᶠ z in 𝓝ˢ (χ i '' C i),
      mfderiv I 𝓘(ℝ, E) (χ i).symm z (V z) =
        (-(α i)⁻¹ / ‖(χ i).symm z‖ ^ 2) • (χ i).symm z := by
    filter_upwards [hcoords i] with z hz
    exact hz.2.trans (by congr 1; simp [mul_inv_rev, div_eq_mul_inv, mul_comm])
  choose ε hε hradial using fun i => exists_pos_curveAt_eq_quadraticRadialCurve_on_compact
    (χ i) V (hV.of_le (by norm_num)) hc (-(α i)⁻¹) (hC i) (hCχ i) (hcoords' i)
  let Φ : ℝ → M ≃ₘ⟮I, I⟯ M := fun t => curveAtDiffeomorph V hV hc (a - t)
  have hflow := contMDiff_curveAt V hV hc
  refine ⟨Φ, ε, hε, ?_, ?_, ?_, ?_, ?_⟩
  · exact hflow.comp ((contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd)
  · exact hflow.comp ((contMDiff_const.sub contMDiff_fst).neg.prodMk contMDiff_snd)
  · change curveAtDiffeomorph V hV hc (a - a) = _
    rw [sub_self, curveAtDiffeomorph_zero]
  · intro t ht
    have hdf' : ∀ x ∈ f ⁻¹' Icc a t,
        (NormedSpace.fromTangentSpace (f x)) (mfderiv I 𝓘(ℝ, ℝ) f x (V x)) = -1 :=
      fun x hx => hdf x ⟨hx.1, hx.2.trans ht.2⟩
    exact ⟨curveAtDiffeomorph_image_level hf ht.1 V hV hsupp hdf' hrate,
      sublevel_transport_of_stripUnitSpeedVectorField f hf ht.1 V
        (hV.of_le (by norm_num)) hdf' hrate hc⟩
  · intro i x hx s t hst
    have hcomp : Φ t ((Φ s).symm (χ i x)) = curveAt V hc (χ i x) (s - t) := by
      change curveAtDiffeomorph V hV hc (a - t)
        ((curveAtDiffeomorph V hV hc (a - s)).symm (χ i x)) = _
      rw [curveAtDiffeomorph_symm]
      have hadd := congrArg (fun D : M ≃ₘ⟮I, I⟯ M => D (χ i x))
        (curveAtDiffeomorph_add V hV hc (-(a - s)) (a - t))
      rw [show -(a - s) + (a - t) = s - t by ring] at hadd
      exact hadd.symm
    exact hcomp.trans (hradial i x hx (s - t) hst)

theorem exists_diffeomorph_family_level_transport_radial
    {E F H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ F H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (χ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c α : ℝ} (hα : α ≠ 0)
    (hnormal : ∀ y ∈ χ.source, f (χ y) = c + α / 2 * ‖y‖ ^ 2)
    {a b : ℝ} (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hregular : ∀ x ∈ f ⁻¹' Icc a b, ¬ IsCriticalPointAt I f x)
    {C : Set E} (hC : IsCompact C) (hCχ : C ⊆ χ.source \ {0}) :
    ∃ Φ : ℝ → M ≃ₘ⟮I, I⟯ M, ∃ ε : ℝ, 0 < ε ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
      Φ a = Diffeomorph.refl I M ∞ ∧
      (∀ t ∈ Icc a b, (Φ t '' (f ⁻¹' {a}) = f ⁻¹' {t}) ∧
        (Φ t '' sublevel f a = sublevel f t)) ∧
      ∀ x ∈ C, ∀ t ∈ Ioo (a - ε) (a + ε),
        Φ t (χ x) = χ (quadraticRadialCurve (-α⁻¹) x (a - t)) := by
  have hdisjoint : Pairwise (fun _ _ : Unit =>
      Disjoint (χ '' (χ.source \ {0})) (χ '' (χ.source \ {0}))) := by
    intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  obtain ⟨Φ, ε, hε, hΦ, hΦinv, hΦa, htrans, hradial⟩ :=
    exists_diffeomorph_family_level_transport_radial_on_disjoint_charts
      (fun _ : Unit => χ) hf (fun _ => hα) (fun _ => hnormal) hcompact hregular
      (C := fun _ => C) (fun _ => hC) (fun _ => hCχ) hdisjoint
  refine ⟨Φ, ε Unit.unit, hε Unit.unit, hΦ, hΦinv, hΦa, htrans, ?_⟩
  intro x hx t ht
  have h := hradial Unit.unit x hx a t ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [hΦa, Diffeomorph.symm_refl, Diffeomorph.coe_refl, id_eq] using h


end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/RegularLevel/QuadraticFamily.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/HeightExtremum.lean ======
section


open Set Manifold Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace DifferentialGeometry.Topology.SphereSeparation

theorem exists_global_height_preserving_extremum_normal_form {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanThree) ∞ e)
    {p : SphereTwo}
    (hnd : IsNondegenerateCriticalPointAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun x => e x 2) p)
    (hindex : sigNeg (chartHessianAt
      (fun y => e ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p).symm y) 2)
      (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p p)) ∈ ({0, 2} : Set ℕ)) :
    ∃ α : ℝ, (α = 1 ∨ α = -1) ∧ ∃ R : ℝ, 0 < R ∧
      ∃ χ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) SphereTwo ∞,
        ∃ Φ : EuclideanThree ≃ₘ[ℝ] EuclideanThree,
          χ.source = ball 0 R ∧ χ 0 = p ∧ (∀ z, Φ z 2 = z 2) ∧
          ∀ y ∈ χ.source,
            e (χ y) 2 = e p 2 + α / 2 * ‖y‖ ^ 2 ∧
            Φ ((EuclideanSpace.equivProdLast 2).symm (y, e p 2 + α / 2 * ‖y‖ ^ 2)) = e (χ y) := by
  have hmodel : ∃ k : ℕ, ∃ hk : k ≤ 2, ∃ α : ℝ, (α = 1 ∨ α = -1) ∧
      sigNeg (chartHessianAt
        (fun y => e ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p).symm y) 2)
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p p)) = k ∧
      ∀ y : EuclideanSpace ℝ (Fin 2),
        morseNormalForm hk (e p 2) (EuclideanSpace.equiv (Fin 2) ℝ y) =
          e p 2 + α / 2 * ‖y‖ ^ 2 := by
    rcases hindex with hzero | htwo
    · refine ⟨0, Nat.zero_le 2, 1, Or.inl rfl, hzero, ?_⟩
      intro y
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [morseNormalForm, posIdx, negIdx, Fin.sum_univ_two]
    · refine ⟨2, le_rfl, -1, Or.inr rfl, htwo, ?_⟩
      intro y
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [morseNormalForm, posIdx, negIdx, Fin.sum_univ_two]
      ring
  obtain ⟨k, hk, α, hα, hindex', hquad⟩ := hmodel
  obtain ⟨R, hR, χ, Φ, hRs, hχ0, hheight, hnormal⟩ :=
    exists_global_height_preserving_normal_form he k hk hnd hindex'
  let χ' := DifferentialGeometry.Topology.PartialDiffeomorph.restrict χ (ball 0 R) isOpen_ball
  have hsource : χ'.source = ball 0 R := inter_eq_right.mpr (ball_subset_closedBall.trans hRs)
  refine ⟨α, hα, R, hR, χ', Φ, hsource, hχ0, hheight, ?_⟩
  intro y hy
  have hn : Φ ((EuclideanSpace.equivProdLast 2).symm (y, e p 2 + α / 2 * ‖y‖ ^ 2)) = e (χ' y) := by
    change Φ ((EuclideanSpace.equivProdLast 2).symm (y, e p 2 + α / 2 * ‖y‖ ^ 2)) = e (χ y)
    simpa only [hquad] using hnormal y (ball_subset_closedBall (hsource ▸ hy))
  refine ⟨?_, hn⟩
  rw [← hn, hheight]
  exact EuclideanSpace.equivProdLast_symm_last (n := 2) _

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/HeightExtremum.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/HeightCap.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Topology.SphereSeparation

theorem exists_global_height_preserving_minimum_cap {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanThree) ∞ e)
    {p : SphereTwo}
    (hnd : IsNondegenerateCriticalPointAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun x => e x 2) p)
    (hmin : ∀ x, x ≠ p → e p 2 < e x 2) :
    ∃ R : ℝ, 0 < R ∧
      ∃ χ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) SphereTwo ∞,
        ∃ Φ : EuclideanThree ≃ₘ[ℝ] EuclideanThree,
          closedBall 0 R ⊆ χ.source ∧ χ 0 = p ∧ (∀ z, Φ z 2 = z 2) ∧
          (∀ y ∈ χ.source,
            e (χ y) 2 = e p 2 + 1 / 2 * ‖y‖ ^ 2 ∧
            Φ ((EuclideanSpace.equivProdLast 2).symm (y, e p 2 + 1 / 2 * ‖y‖ ^ 2)) = e (χ y)) ∧
          ∀ r : ℝ, 0 ≤ r → r ≤ R →
            χ '' closedBall 0 r = {x | e x 2 ≤ e p 2 + 1 / 2 * r ^ 2} ∧
            χ '' sphere 0 r = {x | e x 2 = e p 2 + 1 / 2 * r ^ 2} := by
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ (fun x => e x 2) :=
    (EuclideanSpace.proj 2).contMDiff.comp he.contMDiff
  have hle (x : SphereTwo) : e p 2 ≤ e x 2 := by
    by_cases hx : x = p
    · exact hx ▸ le_rfl
    · exact (hmin x hx).le
  have hindex := minimum_morse_index_eq_zero hf hnd (Filter.Eventually.of_forall hle)
  obtain ⟨α, hα, r₀, hr₀, χ, Φ, hsource, hχ0, hheight, hnormal⟩ :=
    exists_global_height_preserving_extremum_normal_form he hnd (Or.inl hindex)
  have hαone : α = 1 := by
    rcases hα with h | h
    · exact h
    · let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (r₀ / 2)
      have hyn : ‖y‖ = r₀ / 2 := by
        simp [y, EuclideanSpace.single, PiLp.norm_single, abs_of_pos hr₀]
      have hys : y ∈ χ.source := by
        rw [hsource, mem_ball, dist_zero_right, hyn]
        exact half_lt_self hr₀
      have hn := (hnormal y hys).1
      rw [h, hyn] at hn
      have hm := hle (χ y)
      nlinarith [sq_pos_of_pos (half_pos hr₀)]
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ χ.source := hsource ▸ mem_ball_self hr₀
  have hχ0' : χ.toOpenPartialHomeomorph 0 = p := hχ0
  obtain ⟨R, hR, hRs, hlevels⟩ :=
    χ.toOpenPartialHomeomorph.exists_closedBall_image_sublevel_of_unique_minimum
    hzero hf.continuous (by norm_num : (0 : ℝ) < 1)
    (fun y hy => by
      change e (χ y) 2 = e (χ 0) 2 + 1 / 2 * ‖y‖ ^ 2
      simpa only [hχ0, hαone] using (hnormal y hy).1)
    (by simpa only [hχ0'] using hmin)
  refine ⟨R, hR, χ, Φ, hRs, hχ0, hheight, ?_, ?_⟩
  · simpa only [hαone] using hnormal
  · intro r hr hrR
    have h := hlevels r hr hrR
    simp only [hχ0'] at h
    exact h

theorem exists_global_height_preserving_maximum_cap {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanThree) ∞ e)
    {p : SphereTwo}
    (hnd : IsNondegenerateCriticalPointAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun x => e x 2) p)
    (hmax : ∀ x, x ≠ p → e x 2 < e p 2) :
    ∃ R : ℝ, 0 < R ∧
      ∃ χ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) SphereTwo ∞,
        ∃ Φ : EuclideanThree ≃ₘ[ℝ] EuclideanThree,
          closedBall 0 R ⊆ χ.source ∧ χ 0 = p ∧ (∀ z, Φ z 2 = z 2) ∧
          (∀ y ∈ χ.source,
            e (χ y) 2 = e p 2 + (-1) / 2 * ‖y‖ ^ 2 ∧
            Φ ((EuclideanSpace.equivProdLast 2).symm (y, e p 2 + (-1) / 2 * ‖y‖ ^ 2)) = e (χ y)) ∧
          ∀ r : ℝ, 0 ≤ r → r ≤ R →
            χ '' closedBall 0 r = {x | e p 2 + (-1) / 2 * r ^ 2 ≤ e x 2} ∧
            χ '' sphere 0 r = {x | e x 2 = e p 2 + (-1) / 2 * r ^ 2} := by
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ (fun x => e x 2) :=
    (EuclideanSpace.proj 2).contMDiff.comp he.contMDiff
  have hle (x : SphereTwo) : e x 2 ≤ e p 2 := by
    by_cases hx : x = p
    · exact hx ▸ le_rfl
    · exact (hmax x hx).le
  have hindex : sigNeg (chartHessianAt
      (fun y => e ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p).symm y) 2)
      (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p p)) = 2 := by
    simpa using maximum_morse_index_eq_finrank hf hnd (Filter.Eventually.of_forall hle)
  obtain ⟨α, hα, r₀, hr₀, χ, Φ, hsource, hχ0, hheight, hnormal⟩ :=
    exists_global_height_preserving_extremum_normal_form he hnd (Or.inr hindex)
  have hαneg : α = -1 := by
    rcases hα with h | h
    · let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (r₀ / 2)
      have hyn : ‖y‖ = r₀ / 2 := by
        simp [y, EuclideanSpace.single, PiLp.norm_single, abs_of_pos hr₀]
      have hys : y ∈ χ.source := by
        rw [hsource, mem_ball, dist_zero_right, hyn]
        exact half_lt_self hr₀
      have hn := (hnormal y hys).1
      rw [h, hyn] at hn
      have hm := hle (χ y)
      nlinarith [sq_pos_of_pos (half_pos hr₀)]
    · exact h
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ χ.source := hsource ▸ mem_ball_self hr₀
  have hχ0' : χ.toOpenPartialHomeomorph 0 = p := hχ0
  obtain ⟨R, hR, hRs, hlevels⟩ :=
    χ.toOpenPartialHomeomorph.exists_closedBall_image_superlevel_of_unique_maximum
    hzero hf.continuous (by norm_num : (-1 : ℝ) < 0)
    (fun y hy => by
      change e (χ y) 2 = e (χ 0) 2 + (-1) / 2 * ‖y‖ ^ 2
      simpa only [hχ0, hαneg] using (hnormal y hy).1)
    (by simpa only [hχ0'] using hmax)
  refine ⟨R, hR, χ, Φ, hRs, hχ0, hheight, ?_, ?_⟩
  · simpa only [hαneg] using hnormal
  · intro r hr hrR
    have h := hlevels r hr hrR
    simp only [hχ0'] at h
    exact h

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/HeightCap.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/HeightCapTransport.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Topology.SphereSeparation

theorem exists_height_transport_radial_at_extrema {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) {p q : SphereTwo}
    (hp : IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) p)
    (hq : IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) q)
    (hmin : ∀ x, x ≠ p → e p 2 < e x 2)
    (hmax : ∀ x, x ≠ q → e x 2 < e q 2) (hpq : p ≠ q)
    (hcrit : ∀ x, IsCriticalPointAt (𝓡 2) (fun y => e y 2) x → x = p ∨ x = q) :
    ∃ r : ℝ, 0 < r ∧ e p 2 + r ^ 2 / 2 < e q 2 - r ^ 2 / 2 ∧
      ∃ χ₀ χ₁ : PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) SphereTwo ∞,
        ∃ A₀ A₁ : EuclideanThree ≃ₘ[ℝ] EuclideanThree,
          χ₀.source = ball 0 (2 * r) ∧ χ₁.source = ball 0 (2 * r) ∧
          χ₀ 0 = p ∧ χ₁ 0 = q ∧
          (∀ z, A₀ z 2 = z 2) ∧ (∀ z, A₁ z 2 = z 2) ∧
          (∀ y ∈ χ₀.source,
            e (χ₀ y) 2 = e p 2 + 1 / 2 * ‖y‖ ^ 2 ∧
            A₀ ((EuclideanSpace.equivProdLast 2).symm (y, e p 2 + 1 / 2 * ‖y‖ ^ 2)) = e (χ₀ y)) ∧
          (∀ y ∈ χ₁.source,
            e (χ₁ y) 2 = e q 2 + (-1) / 2 * ‖y‖ ^ 2 ∧
            A₁ ((EuclideanSpace.equivProdLast 2).symm (y, e q 2 + (-1) / 2 * ‖y‖ ^ 2)) = e (χ₁ y)) ∧
          χ₀ '' closedBall 0 r = {x | e x 2 ≤ e p 2 + r ^ 2 / 2} ∧
          χ₁ '' closedBall 0 r = {x | e q 2 - r ^ 2 / 2 ≤ e x 2} ∧
          χ₀ '' sphere 0 r = {x | e x 2 = e p 2 + r ^ 2 / 2} ∧
          χ₁ '' sphere 0 r = {x | e x 2 = e q 2 - r ^ 2 / 2} ∧
          ∃ Φ : ℝ → SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo, ∃ ε : ℝ, 0 < ε ∧
            ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun z : ℝ × SphereTwo => Φ z.1 z.2) ∧
            ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun z : ℝ × SphereTwo => (Φ z.1).symm z.2) ∧
            Φ (e p 2 + r ^ 2 / 2) = Diffeomorph.refl (𝓡 2) SphereTwo ∞ ∧
            (∀ t ∈ Icc (e p 2 + r ^ 2 / 2) (e q 2 - r ^ 2 / 2),
              Φ t '' {x | e x 2 = e p 2 + r ^ 2 / 2} = {x | e x 2 = t}) ∧
            (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) r, ∀ s t : ℝ,
              s - t ∈ Ioo (-ε) ε →
              Φ t ((Φ s).symm (χ₀ x)) = χ₀ (quadraticRadialCurve (-1) x (s - t))) ∧
            (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) r, ∀ s t : ℝ,
              s - t ∈ Ioo (-ε) ε →
              Φ t ((Φ s).symm (χ₁ x)) = χ₁ (quadraticRadialCurve 1 x (s - t))) := by
  have hgap : 0 < e q 2 - e p 2 := sub_pos.mpr (hmin q hpq.symm)
  obtain ⟨R₀, hR₀, κ₀, A₀, hR₀s, hκ₀0, hA₀, hn₀, hl₀⟩ :=
    exists_global_height_preserving_minimum_cap he hp hmin
  obtain ⟨R₁, hR₁, κ₁, A₁, hR₁s, hκ₁0, hA₁, hn₁, hl₁⟩ :=
    exists_global_height_preserving_maximum_cap he hq hmax
  let r := min (R₀ / 4) (min (R₁ / 4) (Real.sqrt (e q 2 - e p 2) / 4))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hr₀ : 2 * r < R₀ := by
    have h : r ≤ R₀ / 4 := min_le_left _ _
    linarith
  have hr₁ : 2 * r < R₁ := by
    have h : r ≤ R₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hrsqrt : r ≤ Real.sqrt (e q 2 - e p 2) / 4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hrgap : 4 * r ^ 2 < e q 2 - e p 2 := by
    have hs := Real.sq_sqrt hgap.le
    have hspos := Real.sqrt_pos.mpr hgap
    nlinarith [sq_nonneg (Real.sqrt (e q 2 - e p 2) - 4 * r)]
  have hab : e p 2 + r ^ 2 / 2 < e q 2 - r ^ 2 / 2 := by nlinarith [sq_nonneg r]
  let χ₀ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict κ₀
    (ball 0 (2 * r)) isOpen_ball
  let χ₁ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict κ₁
    (ball 0 (2 * r)) isOpen_ball
  have hs₀ : χ₀.source = ball 0 (2 * r) :=
    inter_eq_right.mpr
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall hr₀.le)).trans hR₀s)
  have hs₁ : χ₁.source = ball 0 (2 * r) :=
    inter_eq_right.mpr
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall hr₁.le)).trans hR₁s)
  have hnormal₀ (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ χ₀.source) :
      e (χ₀ y) 2 = e p 2 + 1 / 2 * ‖y‖ ^ 2 ∧
      A₀ ((EuclideanSpace.equivProdLast 2).symm (y, e p 2 + 1 / 2 * ‖y‖ ^ 2)) = e (χ₀ y) :=
    hn₀ y hy.1
  have hnormal₁ (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ χ₁.source) :
      e (χ₁ y) 2 = e q 2 + (-1) / 2 * ‖y‖ ^ 2 ∧
      A₁ ((EuclideanSpace.equivProdLast 2).symm (y, e q 2 + (-1) / 2 * ‖y‖ ^ 2)) = e (χ₁ y) :=
    hn₁ y hy.1
  have hdis : Disjoint (χ₀ '' (χ₀.source \ {0})) (χ₁ '' (χ₁.source \ {0})) := by
    rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩
    have hybound : ‖y‖ < 2 * r := by simpa only [hs₀, mem_ball, dist_zero_right] using hy.1
    have hzbound : ‖z‖ < 2 * r := by simpa only [hs₁, mem_ball, dist_zero_right] using hz.1
    have hyform := (hnormal₀ y hy.1).1
    have hzform := (hnormal₁ z hz.1).1
    rw [heq] at hzform
    have hy2 := (sq_lt_sq₀ (norm_nonneg y) (by positivity : 0 ≤ 2 * r)).mpr hybound
    have hz2 := (sq_lt_sq₀ (norm_nonneg z) (by positivity : 0 ≤ 2 * r)).mpr hzbound
    nlinarith
  let χ : Bool → PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) SphereTwo ∞ :=
    fun i => if i then χ₁ else χ₀
  let c : Bool → ℝ := fun i => if i then e q 2 else e p 2
  let α : Bool → ℝ := fun i => if i then -1 else 1
  have hα (i : Bool) : α i ≠ 0 := by cases i <;> norm_num [α]
  have hnormal (i : Bool) (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ (χ i).source) :
      e (χ i y) 2 = c i + α i / 2 * ‖y‖ ^ 2 := by
    cases i
    · exact (hnormal₀ y hy).1
    · exact (hnormal₁ y hy).1
  have hCχ (i : Bool) : sphere (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ (χ i).source \ {0} := by
    intro x hx
    have hxn : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hx
    have hball : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * r) := by
      rw [mem_ball, dist_zero_right, hxn]
      linarith
    refine ⟨?_, ?_⟩
    · cases i
      · exact hs₀.symm ▸ hball
      · exact hs₁.symm ▸ hball
    · intro hx0
      have hzero : x = 0 := hx0
      rw [hzero, norm_zero] at hxn
      linarith
  have hpair : Pairwise (fun i j => Disjoint
      (χ i '' ((χ i).source \ {0})) (χ j '' ((χ j).source \ {0}))) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hdis
    · exact hdis.symm
    · exact (hij rfl).elim
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => e x 2) :=
    (EuclideanSpace.proj 2).contMDiff.comp he.contMDiff
  have hregular (x : SphereTwo)
      (hx : e x 2 ∈ Icc (e p 2 + r ^ 2 / 2) (e q 2 - r ^ 2 / 2)) :
      ¬ IsCriticalPointAt (𝓡 2) (fun y => e y 2) x := by
    intro hxcrit
    rcases hcrit x hxcrit with rfl | rfl <;> nlinarith [sq_pos_of_pos hr, hx.1, hx.2]
  obtain ⟨Φ, ε, hε, hΦ, hΦinv, hΦa, hlevels, hradial⟩ :=
    exists_diffeomorph_family_level_transport_radial_on_disjoint_charts χ hf hα hnormal
      (isClosed_Icc.preimage hf.continuous).isCompact hregular
      (C := fun _ => sphere 0 r) (fun _ => isCompact_sphere 0 r) hCχ hpair
  refine ⟨r, hr, hab, χ₀, χ₁, A₀, A₁, hs₀, hs₁, hκ₀0, hκ₁0, hA₀, hA₁,
    hnormal₀, hnormal₁, ?_, ?_, ?_, ?_, Φ, min (ε false) (ε true), lt_min (hε false) (hε true),
    hΦ, hΦinv, hΦa, fun t ht => (hlevels t ht).1, ?_, ?_⟩
  · change κ₀ '' closedBall 0 r = _
    simpa only [show (1 : ℝ) / 2 * r ^ 2 = r ^ 2 / 2 by ring] using
      (hl₀ r hr.le (by linarith)).1
  · change κ₁ '' closedBall 0 r = _
    simpa only [show e q 2 + (-1) / 2 * r ^ 2 = e q 2 - r ^ 2 / 2 by ring] using
      (hl₁ r hr.le (by linarith)).1
  · change κ₀ '' sphere 0 r = _
    simpa only [show (1 : ℝ) / 2 * r ^ 2 = r ^ 2 / 2 by ring] using
      (hl₀ r hr.le (by linarith)).2
  · change κ₁ '' sphere 0 r = _
    simpa only [show e q 2 + (-1) / 2 * r ^ 2 = e q 2 - r ^ 2 / 2 by ring] using
      (hl₁ r hr.le (by linarith)).2
  · intro x hx s t hst
    have hst' : s - t ∈ Ioo (-ε false) (ε false) :=
      ⟨(neg_le_neg (min_le_left _ _)).trans_lt hst.1, hst.2.trans_le (min_le_left _ _)⟩
    simpa only [χ, α, Bool.false_eq_true, ↓reduceIte, inv_one] using hradial false x hx s t hst'
  · intro x hx s t hst
    have hst' : s - t ∈ Ioo (-ε true) (ε true) :=
      ⟨(neg_le_neg (min_le_right _ _)).trans_lt hst.1, hst.2.trans_le (min_le_right _ _)⟩
    simpa only [χ, α, ↓reduceIte, inv_neg, inv_one, neg_neg] using hradial true x hx s t hst'

theorem exists_isotopy_height_transport_of_regular_slab
    {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) {a b s t : ℝ}
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hr : ∀ x, e x 2 ∈ Icc a b →
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => e y 2) x ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) :
    ∃ H : ℝ → (EuclideanThree ≃ₘ[ℝ] EuclideanThree),
      ContDiff ℝ ∞ (fun z : ℝ × EuclideanThree => H z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × EuclideanThree => (H z.1).symm z.2) ∧
      H 0 = Diffeomorph.refl (𝓡 3) EuclideanThree ∞ ∧
      (∀ u, H u '' range e = range e) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
        H u ((EuclideanSpace.equivProdLast 2).symm (x, s)) 2 = s + u * (t - s)) ∧
      ∃ J : Set EuclideanThree, IsCompact J ∧ J ⊆ {z | z 2 ∈ Ioo a b} ∧ ∀ u : ℝ,
        EqOn (H u) id Jᶜ ∧ EqOn (H u).symm id Jᶜ := by
  obtain ⟨D, hDh, hDs, hlevels, _⟩ :=
    exists_height_preserving_regular_slab_diffeomorph_at he ⟨hs.1.le, hs.2.le⟩ hr
      isOpen_univ (subset_univ _)
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
  let Φ := L.symm.toDiffeomorph.trans D
  have hΦh (z : EuclideanSpace ℝ (Fin 2) × ℝ) : Φ z 2 = z.2 :=
    (hDh _).trans (EuclideanSpace.equivProdLast_symm_last 2 _)
  have hΦs (x : EuclideanSpace ℝ (Fin 2)) : Φ (x, s) = L.symm (x, s) :=
    hDs _ (EuclideanSpace.equivProdLast_symm_last 2 _)
  let S := Φ ⁻¹' range e
  let C := (fun x => L.symm (x, s)) ⁻¹' range e
  have hprod : S ∩ (univ ×ˢ Ioo a b) = C ×ˢ Ioo a b := by
    have hiff (z : EuclideanSpace ℝ (Fin 2) × ℝ) (hz : z.2 ∈ Ioo a b) :
        z ∈ S ↔ z.1 ∈ C := by
      exact Set.ext_iff.mp (preimage_height_section_eq D.injective hDh
        (hlevels z.2 ⟨hz.1.le, hz.2.le⟩)) z.1
    ext z
    constructor
    · rintro ⟨hzS, _, hz⟩
      exact ⟨(hiff z hz).mp hzS, hz⟩
    · rintro ⟨hzC, hz⟩
      exact ⟨(hiff z hz).mpr hzC, mem_univ _, hz⟩
  obtain ⟨G, hG, hGi, hG0, hmove, _, hGS, J, hJ, hJU, hfix⟩ :=
    Diffeomorph.exists_isotopy_vertical_translation_preserving_set hK hprod
      (isOpen_univ.prod isOpen_Ioo) (subset_refl _) s t (by
        rintro z ⟨_, hz⟩
        refine ⟨mem_univ _, ?_⟩
        exact (ordConnected_Ioo.uIcc_subset hs ht) hz)
  let H := fun u => Φ.symm.trans ((G u).trans Φ)
  have hΦS : Φ '' S = range e := by
    exact Φ.surjective.image_preimage (range e)
  refine ⟨H, ?_, ?_, ?_, ?_, ?_, Φ '' J, hJ.image Φ.contMDiff.continuous, ?_, ?_⟩
  · exact Φ.contMDiff.contDiff.comp
      (hG.comp (contDiff_fst.prodMk (Φ.symm.contMDiff.contDiff.comp contDiff_snd)))
  · exact Φ.contMDiff.contDiff.comp
      (hGi.comp (contDiff_fst.prodMk (Φ.symm.contMDiff.contDiff.comp contDiff_snd)))
  · apply Diffeomorph.ext
    intro z
    change Φ (G 0 (Φ.symm z)) = z
    rw [hG0]
    exact Φ.apply_symm_apply z
  · intro u
    have hmap : H u ∘ Φ = Φ ∘ G u := by
      funext z
      change Φ (G u (Φ.symm (Φ z))) = Φ (G u z)
      rw [Φ.symm_apply_apply]
    rw [← hΦS, ← image_comp, hmap, image_comp, hGS]
  · intro u hu x hx
    have hinv : Φ.symm (L.symm (x, s)) = (x, s) := by
      rw [← hΦs, Φ.symm_apply_apply]
    change Φ (G u (Φ.symm (L.symm (x, s)))) 2 = s + u * (t - s)
    rw [hinv, hmove u hu x hx, hΦh]
  · rintro _ ⟨z, hz, rfl⟩
    change Φ z 2 ∈ Ioo a b
    rw [hΦh]
    exact (hJU hz).2
  · intro u
    constructor
    · intro z hz
      have hinv : Φ.symm z ∉ J := fun h => hz ⟨Φ.symm z, h, Φ.apply_symm_apply z⟩
      change Φ (G u (Φ.symm z)) = z
      rw [(hfix u).1 hinv]
      exact Φ.apply_symm_apply z
    · intro z hz
      have hinv : Φ.symm z ∉ J := fun h => hz ⟨Φ.symm z, h, Φ.apply_symm_apply z⟩
      change Φ ((G u).symm (Φ.symm z)) = z
      rw [(hfix u).2 hinv]
      exact Φ.apply_symm_apply z

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/HeightCapTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/HeightCapVelocity.lean ======
section


open Set Metric Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Topology.SphereSeparation

private theorem quadraticLevelScaling_mem_ball_of_close
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c α r : ℝ} (hα : α = 1 ∨ α = -1) (hr : 0 < r)
    {x : E} (hx : ‖x‖ = r) {t : ℝ}
    (ht : t ∈ Ioo (c + α / 2 * r ^ 2 - r ^ 2 / 4)
      (c + α / 2 * r ^ 2 + r ^ 2 / 4)) :
    0 < (t - c) / (c + α / 2 * r ^ 2 - c) ∧
      quadraticLevelScaling (c + α / 2 * r ^ 2) c x t ∈ ball 0 (2 * r) := by
  have huc : c + α / 2 * r ^ 2 ≠ c := by
    rcases hα with rfl | rfl <;> nlinarith [sq_pos_of_pos hr]
  have hpos : 0 < (t - c) / (c + α / 2 * r ^ 2 - c) := by
    rcases hα with rfl | rfl
    · exact div_pos (by nlinarith [ht.1, sq_pos_of_pos hr]) (by nlinarith [sq_pos_of_pos hr])
    · exact div_pos_of_neg_of_neg (by nlinarith [ht.2, sq_pos_of_pos hr])
        (by nlinarith [sq_pos_of_pos hr])
  refine ⟨hpos, ?_⟩
  have hn := quadraticLevelScaling_height huc
    (show c + α / 2 * ‖x‖ ^ 2 = c + α / 2 * r ^ 2 by rw [hx]) hpos.le
  rw [mem_ball, dist_zero_right]
  apply (sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * r)).mp
  rcases hα with rfl | rfl <;> nlinarith [ht.1, ht.2, sq_pos_of_pos hr]

private theorem hasDerivAt_of_radial_level_transport
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : E → M) (e : M → E × ℝ) (Φ : ℝ → Equiv M M)
    (A : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (hA : ∀ z, (A z).2 = z.2)
    {c α a r ε : ℝ} (hα : α = 1 ∨ α = -1) (hr : 0 < r)
    (hnormal : ∀ y ∈ ball (0 : E) (2 * r), e (χ y) = A (y, c + α / 2 * ‖y‖ ^ 2))
    (hlevel : χ '' sphere 0 r = {z | (e z).2 = c + α / 2 * r ^ 2})
    (hΦu : Φ (c + α / 2 * r ^ 2) '' {z | (e z).2 = a} =
      {z | (e z).2 = c + α / 2 * r ^ 2})
    (hradial : ∀ x ∈ sphere (0 : E) r, ∀ s t : ℝ, s - t ∈ Ioo (-ε) ε →
      Φ t ((Φ s).symm (χ x)) = χ (quadraticRadialCurve (-α⁻¹) x (s - t)))
    {t : ℝ}
    (ht : t ∈ Ioo (c + α / 2 * r ^ 2 - min ε (r ^ 2 / 4))
      (c + α / 2 * r ^ 2 + min ε (r ^ 2 / 4)))
    {z : M} (hz : (e z).2 = a) :
    HasDerivAt (fun s => (e (Φ s z)).1)
      (A.quadraticFiberVectorField c (t, (e (Φ t z)).1)) t := by
  let u := c + α / 2 * r ^ 2
  have huc : u ≠ c := by rcases hα with rfl | rfl <;> dsimp [u] <;> nlinarith [sq_pos_of_pos hr]
  obtain ⟨x, hx, hχx⟩ := hlevel.symm.subset (hΦu.subset ⟨z, hz, rfl⟩)
  have hxn : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hx
  have hxt : c + α / 2 * ‖x‖ ^ 2 = u := by rw [hxn]
  have htime : t ∈ Ioo (u - r ^ 2 / 4) (u + r ^ 2 / 4) := by
    dsimp [u]
    constructor <;> linarith [ht.1, ht.2, min_le_right ε (r ^ 2 / 4)]
  obtain ⟨hpos, hsource⟩ := quadraticLevelScaling_mem_ball_of_close hα hr hxn htime
  apply Diffeomorph.hasDerivAt_fst_comp_of_quadratic_transport χ isOpen_ball e A hA huc hnormal hxt
    isOpen_Ioo (S := Ioo (u - ε) (u + ε)) ?_ ?_ hpos hsource
  · intro s hs
    have hs' : u - s ∈ Ioo (-ε) ε := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have heq : (Φ u).symm (χ x) = z := by rw [hχx]; exact (Φ u).symm_apply_apply z
    simpa only [heq] using hradial x hx u s hs'
  · dsimp [u]
    constructor <;> linarith [ht.1, ht.2, min_le_left ε (r ^ 2 / 4)]

theorem exists_height_transport_with_quadratic_cap_velocity
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {p q : SphereTwo}
    (hp : IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) p)
    (hq : IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) q)
    (hmin : ∀ x, x ≠ p → e p 2 < e x 2)
    (hmax : ∀ x, x ≠ q → e x 2 < e q 2) (hpq : p ≠ q)
    (hcrit : ∀ x, IsCriticalPointAt (𝓡 2) (fun y => e y 2) x → x = p ∨ x = q) :
    ∃ r : ℝ, 0 < r ∧ e p 2 + r ^ 2 / 2 < e q 2 - r ^ 2 / 2 ∧
      ∃ A₀ A₁ : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ),
        (∀ z, (A₀ z).2 = z.2) ∧ (∀ z, (A₁ z).2 = z.2) ∧
        (EuclideanSpace.equivProdLast 2 ∘ e) '' {x | e x 2 ≤ e p 2 + r ^ 2 / 2} =
          (fun y => A₀ (y, e p 2 + 1 / 2 * ‖y‖ ^ 2)) '' closedBall 0 r ∧
        (EuclideanSpace.equivProdLast 2 ∘ e) '' {x | e q 2 - r ^ 2 / 2 ≤ e x 2} =
          (fun y => A₁ (y, e q 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 r ∧
        ∃ Φ : ℝ → SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo,
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun z : ℝ × SphereTwo => Φ z.1 z.2) ∧
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun z : ℝ × SphereTwo => (Φ z.1).symm z.2) ∧
          Φ (e p 2 + r ^ 2 / 2) = Diffeomorph.refl (𝓡 2) SphereTwo ∞ ∧
          (∀ t ∈ Icc (e p 2 + r ^ 2 / 2) (e q 2 - r ^ 2 / 2),
            Φ t '' {x | e x 2 = e p 2 + r ^ 2 / 2} = {x | e x 2 = t}) ∧
          ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ^ 2 / 4 ∧
            4 * δ < (e q 2 - r ^ 2 / 2) - (e p 2 + r ^ 2 / 2) ∧
            (∀ t ∈ Ioo (e p 2 + r ^ 2 / 2 - δ) (e p 2 + r ^ 2 / 2 + δ),
              ∀ z, e z 2 = e p 2 + r ^ 2 / 2 →
                HasDerivAt (fun s => (EuclideanSpace.equivProdLast 2 (e (Φ s z))).1)
                  (A₀.quadraticFiberVectorField (e p 2)
                    (t, (EuclideanSpace.equivProdLast 2 (e (Φ t z))).1)) t) ∧
            (∀ t ∈ Ioo (e q 2 - r ^ 2 / 2 - δ) (e q 2 - r ^ 2 / 2 + δ),
              ∀ z, e z 2 = e p 2 + r ^ 2 / 2 →
                HasDerivAt (fun s => (EuclideanSpace.equivProdLast 2 (e (Φ s z))).1)
                  (A₁.quadraticFiberVectorField (e q 2)
                    (t, (EuclideanSpace.equivProdLast 2 (e (Φ t z))).1)) t) := by
  obtain ⟨r, hr, hab, χ₀, χ₁, B₀, B₁, hs₀, hs₁, _, _, hB₀, hB₁, hn₀, hn₁,
      hcap₀, hcap₁, hl₀, hl₁, Φ, ε, hε, hΦ, hΦinv, hΦa, hΦlevels, hradial₀, hradial₁⟩ :=
    exists_height_transport_radial_at_extrema he hp hq hmin hmax hpq hcrit
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
  have hLe (z : SphereTwo) : ((L ∘ e) z).2 = e z 2 := rfl
  let A₀ := L.symm.toDiffeomorph.trans (B₀.trans L.toDiffeomorph)
  let A₁ := L.symm.toDiffeomorph.trans (B₁.trans L.toDiffeomorph)
  have hA₀ (z : EuclideanSpace ℝ (Fin 2) × ℝ) : (A₀ z).2 = z.2 :=
    (hB₀ (L.symm z)).trans (EuclideanSpace.equivProdLast_symm_last 2 z)
  have hA₁ (z : EuclideanSpace ℝ (Fin 2) × ℝ) : (A₁ z).2 = z.2 :=
    (hB₁ (L.symm z)).trans (EuclideanSpace.equivProdLast_symm_last 2 z)
  have hn₀' (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ ball 0 (2 * r)) :
      L (e (χ₀ y)) = A₀ (y, e p 2 + 1 / 2 * ‖y‖ ^ 2) :=
    congrArg L (hn₀ y (hs₀.symm ▸ hy)).2.symm
  have hn₁' (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ ball 0 (2 * r)) :
      L (e (χ₁ y)) = A₁ (y, e q 2 + (-1) / 2 * ‖y‖ ^ 2) :=
    congrArg L (hn₁ y (hs₁.symm ▸ hy)).2.symm
  let a := e p 2 + r ^ 2 / 2
  let b := e q 2 - r ^ 2 / 2
  let δ := min (min ε (r ^ 2 / 4)) ((b - a) / 8)
  have hδ : 0 < δ := lt_min (lt_min hε (by positivity)) (by dsimp [a, b]; linarith)
  have hδε : δ ≤ min ε (r ^ 2 / 4) := min_le_left _ _
  have hδr : δ ≤ r ^ 2 / 4 := hδε.trans (min_le_right _ _)
  have hδab : 4 * δ < b - a := by
    have h := min_le_right (min ε (r ^ 2 / 4)) ((b - a) / 8)
    change δ ≤ (b - a) / 8 at h
    dsimp [a, b] at *
    linarith
  refine ⟨r, hr, hab, A₀, A₁, hA₀, hA₁, ?_, ?_, Φ, hΦ, hΦinv, hΦa, hΦlevels,
    δ, hδ, hδr, hδab, ?_, ?_⟩
  · rw [← hcap₀, image_image]
    apply image_congr
    intro y hy
    exact hn₀' y (closedBall_subset_ball (by linarith : r < 2 * r) hy)
  · rw [← hcap₁, image_image]
    apply image_congr
    intro y hy
    exact hn₁' y (closedBall_subset_ball (by linarith : r < 2 * r) hy)
  · intro t ht z hz
    have hu : e p 2 + 1 / 2 * r ^ 2 = a := by dsimp [a]; ring
    apply hasDerivAt_of_radial_level_transport χ₀ (L ∘ e) (fun s => (Φ s).toEquiv)
      A₀ hA₀ (ε := ε) (a := a) (Or.inl rfl) hr hn₀'
      (by simpa only [hLe, hu] using hl₀) ?_ ?_ ?_ hz
    · simpa only [Diffeomorph.coe_toEquiv, hLe, hu] using hΦlevels a ⟨le_rfl, hab.le⟩
    · simp only [Diffeomorph.coe_toEquiv, inv_one]
      convert! hradial₀ using 1
    · rw [hu]
      constructor <;> linarith [ht.1, ht.2]
  · intro t ht z hz
    have hu : e q 2 + (-1) / 2 * r ^ 2 = b := by dsimp [b]; ring
    apply hasDerivAt_of_radial_level_transport χ₁ (L ∘ e) (fun s => (Φ s).toEquiv)
      A₁ hA₁ (ε := ε) (a := a) (Or.inr rfl) hr hn₁'
      (by simpa only [hLe, hu] using hl₁) ?_ ?_ ?_ hz
    · simpa only [Diffeomorph.coe_toEquiv, hLe, hu] using hΦlevels b ⟨hab.le, le_rfl⟩
    · simp only [Diffeomorph.coe_toEquiv, inv_neg, inv_one, neg_neg]
      convert! hradial₁ using 1
    · rw [hu]
      constructor <;> linarith [ht.1, ht.2]

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/HeightCapVelocity.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/HeightCapIsotopy.lean ======
section


open Set Metric Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Topology.SphereSeparation

private theorem exists_ambient_isotopy_eqOn_quadratic_cap_models
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ℝ × M → V} {a b c₀ c₁ δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hδab : 4 * δ < b - a) (hc₀ : c₀ < a - δ) (hc₁ : b + δ < c₁)
    (he : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ e (Icc a b ×ˢ univ))
    (hemb : ∀ t ∈ Icc a b, IsSmoothEmbedding I 𝓘(ℝ, V) ∞ (fun x => e (t, x)))
    (A₀ A₁ : (V × ℝ) ≃ₘ[ℝ] (V × ℝ))
    (hA₀ : ∀ z, (A₀ z).2 = z.2) (hA₁ : ∀ z, (A₁ z).2 = z.2)
    (hv₀ : ∀ t ∈ Ioo (a - δ) (a + δ), ∀ x,
      HasDerivWithinAt (fun s => e (s, x))
        (A₀.quadraticFiberVectorField c₀ (t, e (t, x))) (Icc a b) t)
    (hv₁ : ∀ t ∈ Ioo (b - δ) (b + δ), ∀ x,
      HasDerivWithinAt (fun s => e (s, x))
        (A₁.quadraticFiberVectorField c₁ (t, e (t, x))) (Icc a b) t)
    {K : Set V} (hK : IsCompact K) :
    ∃ Φ : ℝ → (V ≃ₘ[ℝ] V),
      ContDiff ℝ ∞ (fun z : ℝ × V => Φ z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × V => (Φ z.1).symm z.2) ∧
      Φ a = Diffeomorph.refl 𝓘(ℝ, V) V ∞ ∧
      (∀ t ∈ Icc a b, ∀ x, Φ t (e (a, x)) = e (t, x)) ∧
      (∀ t ∈ Icc (a - δ / 2) (a + δ / 2), ∀ x ∈ K,
        Φ t ((Φ a).symm (A₀ (x, a)).1) = (A₀ (quadraticLevelScaling a c₀ x t, t)).1) ∧
      (∀ t ∈ Icc (b - δ / 2) (b + δ / 2), ∀ x ∈ K,
        Φ t ((Φ b).symm (A₁ (x, b)).1) = (A₁ (quadraticLevelScaling b c₁ x t, t)).1) ∧
      ∃ S : Set V, IsCompact S ∧ ∀ t : ℝ, EqOn (Φ t) id Sᶜ ∧ EqOn (Φ t).symm id Sᶜ := by
  let U₀ : Set (ℝ × V) := Ioo (a - δ) (a + δ) ×ˢ univ
  let U₁ : Set (ℝ × V) := Ioo (b - δ) (b + δ) ×ˢ univ
  let U := U₀ ∪ U₁
  let m := (a + b) / 2
  let W : ℝ × V → V := fun z => if z.1 < m then
    A₀.quadraticFiberVectorField c₀ z else A₁.quadraticFiberVectorField c₁ z
  have hmid₀ {t : ℝ} (ht : t ∈ Ioo (a - δ) (a + δ)) : t < m := by
    dsimp [m]
    linarith [ht.2]
  have hmid₁ {t : ℝ} (ht : t ∈ Ioo (b - δ) (b + δ)) : m < t := by
    dsimp [m]
    linarith [ht.1]
  have hU : IsOpen U := (isOpen_Ioo.prod isOpen_univ).union (isOpen_Ioo.prod isOpen_univ)
  have hW : ContDiffOn ℝ ∞ W U := by
    intro z hz
    rcases hz with hz | hz
    · have hzc : z.1 ≠ c₀ := by linarith [hz.1.1]
      have hmodel := (A₀.contDiffOn_quadraticFiberVectorField c₀ z hzc).contDiffAt
        ((isOpen_ne_fun continuous_fst continuous_const).mem_nhds hzc)
      apply (hmodel.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds (hmid₀ hz.1)] with y hy
      exact ite_eq_left hy
    · have hzc : z.1 ≠ c₁ := by linarith [hz.1.2]
      have hmodel := (A₁.contDiffOn_quadraticFiberVectorField c₁ z hzc).contDiffAt
        ((isOpen_ne_fun continuous_fst continuous_const).mem_nhds hzc)
      apply (hmodel.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (hmid₁ hz.1)] with y hy
      exact ite_eq_right (not_lt.mpr hy.le)
  let γ₀ : V → ℝ → V := fun x t => (A₀ (quadraticLevelScaling a c₀ x t, t)).1
  let γ₁ : V → ℝ → V := fun x t => (A₁ (quadraticLevelScaling b c₁ x t, t)).1
  let C₀ : Set (ℝ × V) := (fun z : ℝ × V => (z.1, γ₀ z.2 z.1)) ''
    (Icc (a - δ / 2) (a + δ / 2) ×ˢ K)
  let C₁ : Set (ℝ × V) := (fun z : ℝ × V => (z.1, γ₁ z.2 z.1)) ''
    (Icc (b - δ / 2) (b + δ / 2) ×ˢ K)
  have hC₀ : IsCompact C₀ := (isCompact_Icc.prod hK).image
    (continuous_fst.prodMk (A₀.continuous_fst_comp_quadraticLevelScaling a c₀))
  have hC₁ : IsCompact C₁ := (isCompact_Icc.prod hK).image
    (continuous_fst.prodMk (A₁.continuous_fst_comp_quadraticLevelScaling b c₁))
  have htime₀ {t : ℝ} (ht : t ∈ Icc (a - δ / 2) (a + δ / 2)) :
      t ∈ Ioo (a - δ) (a + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htime₁ {t : ℝ} (ht : t ∈ Icc (b - δ / 2) (b + δ / 2)) :
      t ∈ Ioo (b - δ) (b + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hCsub : C₀ ∪ C₁ ⊆ U ∩ (univ ×ˢ univ) := by
    rintro z (hz | hz)
    · obtain ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩ := hz
      exact ⟨Or.inl ⟨htime₀ ht, mem_univ _⟩, mem_univ _, mem_univ _⟩
    · obtain ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩ := hz
      exact ⟨Or.inr ⟨htime₁ ht, mem_univ _⟩, mem_univ _, mem_univ _⟩
  have hWe (t : ℝ) (_ : t ∈ Icc a b) (x : M) (hx : (t, e (t, x)) ∈ U) :
      HasDerivWithinAt (fun s => e (s, x)) (W (t, e (t, x))) (Icc a b) t := by
    rcases hx with hx | hx
    · simpa only [W, ite_eq_left (hmid₀ hx.1)] using hv₀ t hx.1 x
    · simpa only [W, ite_eq_right (not_lt.mpr (hmid₁ hx.1).le)] using hv₁ t hx.1 x
  let γ : K ⊕ K → ℝ → V := Sum.elim (fun x => γ₀ x.val) (fun x => γ₁ x.val)
  let l : K ⊕ K → ℝ := Sum.elim (fun _ => a - δ / 2) (fun _ => b - δ / 2)
  let u : K ⊕ K → ℝ := Sum.elim (fun _ => a + δ / 2) (fun _ => b + δ / 2)
  have hγ (x : K ⊕ K) : ContinuousOn (γ x) (Icc (l x) (u x)) := by
    cases x with
    | inl x => exact ((A₀.continuous_fst_comp_quadraticLevelScaling a c₀).comp
        (continuous_id.prodMk continuous_const)).continuousOn
    | inr x => exact ((A₁.continuous_fst_comp_quadraticLevelScaling b c₁).comp
        (continuous_id.prodMk continuous_const)).continuousOn
  have hγ' (x : K ⊕ K) (t : ℝ) (ht : t ∈ Ico (l x) (u x)) :
      HasDerivWithinAt (γ x) (W (t, γ x t)) (Ici t) t := by
    cases x with
    | inl x =>
      have ht' := htime₀ ⟨ht.1, ht.2.le⟩
      have hpos : 0 < (t - c₀) / (a - c₀) := div_pos (by linarith [ht'.1]) (by linarith)
      simp only [W, ite_eq_left (hmid₀ ht')]
      convert! (A₀.hasDerivAt_fst_comp_quadraticLevelScaling
        hA₀ a c₀ x.val hpos).hasDerivWithinAt (s := Ici t) using 1
    | inr x =>
      have ht' := htime₁ ⟨ht.1, ht.2.le⟩
      have hpos : 0 < (t - c₁) / (b - c₁) :=
        div_pos_of_neg_of_neg (by linarith [ht'.2]) (by linarith)
      simp only [W, ite_eq_right (not_lt.mpr (hmid₁ ht').le)]
      convert! (A₁.hasDerivAt_fst_comp_quadraticLevelScaling
        hA₁ b c₁ x.val hpos).hasDerivWithinAt (s := Ici t) using 1
  have hγC (x : K ⊕ K) (t : ℝ) (ht : t ∈ Icc (l x) (u x)) : (t, γ x t) ∈ C₀ ∪ C₁ := by
    cases x with
    | inl x => exact Or.inl ⟨(t, x.val), ⟨ht, x.property⟩, rfl⟩
    | inr x => exact Or.inr ⟨(t, x.val), ⟨ht, x.property⟩, rfl⟩
  obtain ⟨Φ, hΦ, hΦinv, hΦa, hΦe, hΦγ, S, hS, _, hfix⟩ :=
    exists_contDiff_compact_ambient_isotopy_Icc_eqOn_integralCurve hab he hemb
      isOpen_univ (subset_univ _) hU (hC₀.union hC₁) hCsub hW hWe hγ hγ' hγC
  have htrack (x : K ⊕ K) (v : ℝ) (hv : v ∈ Icc (l x) (u x))
      (t : ℝ) (ht : t ∈ Icc (l x) (u x)) :
      Φ t ((Φ v).symm (γ x v)) = γ x t := by
    have hbase : (Φ v).symm (γ x v) = (Φ (l x)).symm (γ x (l x)) := by
      rw [← hΦγ x v hv, (Φ v).symm_apply_apply]
    rw [hbase]
    exact hΦγ x t ht
  refine ⟨Φ, hΦ, hΦinv, hΦa, fun t ht x => (hΦe t ht x).1, ?_, ?_, S, hS, hfix⟩
  · intro t ht x hx
    have h := htrack (Sum.inl ⟨x, hx⟩) a ⟨by dsimp [l]; linarith, by dsimp [u]; linarith⟩ t ht
    have hac : a ≠ c₀ := by linarith
    simpa only [γ, Sum.elim_inl, γ₀, quadraticLevelScaling_self hac] using h
  · intro t ht x hx
    have h := htrack (Sum.inr ⟨x, hx⟩) b ⟨by dsimp [l]; linarith, by dsimp [u]; linarith⟩ t ht
    have hbc : b ≠ c₁ := by linarith
    simpa only [γ, Sum.elim_inr, γ₁, quadraticLevelScaling_self hbc] using h

theorem exists_height_level_isotopy_eqOn_extremum_neighborhoods
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {p q : SphereTwo}
    (hp : IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) p)
    (hq : IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) q)
    (hmin : ∀ x, x ≠ p → e p 2 < e x 2)
    (hmax : ∀ x, x ≠ q → e x 2 < e q 2) (hpq : p ≠ q)
    (hcrit : ∀ x, IsCriticalPointAt (𝓡 2) (fun y => e y 2) x → x = p ∨ x = q) :
    ∃ r : ℝ, 0 < r ∧ e p 2 + r ^ 2 / 2 < e q 2 - r ^ 2 / 2 ∧
      ∃ A₀ A₁ : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ),
        (∀ z, (A₀ z).2 = z.2) ∧ (∀ z, (A₁ z).2 = z.2) ∧
        (EuclideanSpace.equivProdLast 2 ∘ e) '' {x | e x 2 ≤ e p 2 + r ^ 2 / 2} =
          (fun y => A₀ (y, e p 2 + 1 / 2 * ‖y‖ ^ 2)) '' closedBall 0 r ∧
        (EuclideanSpace.equivProdLast 2 ∘ e) '' {x | e q 2 - r ^ 2 / 2 ≤ e x 2} =
          (fun y => A₁ (y, e q 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 r ∧
        ∃ Φ : ℝ → (EuclideanSpace ℝ (Fin 2)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2)),
          ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => Φ z.1 z.2) ∧
          ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (Φ z.1).symm z.2) ∧
          Φ (e p 2 + r ^ 2 / 2) = Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞ ∧
          (∀ t ∈ Icc (e p 2 + r ^ 2 / 2) (e q 2 - r ^ 2 / 2),
            Φ t '' ((fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) ''
              {x | e x 2 = e p 2 + r ^ 2 / 2}) =
              (fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) '' {x | e x 2 = t}) ∧
          (∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsCompact S ∧ ∀ t : ℝ,
            EqOn (Φ t) id Sᶜ ∧ EqOn (Φ t).symm id Sᶜ) ∧
          ∃ η : ℝ, 0 < η ∧ η ≤ r ^ 2 / 8 ∧
            8 * η < (e q 2 - r ^ 2 / 2) - (e p 2 + r ^ 2 / 2) ∧
            ∃ R : ℝ, r < R ∧
            (∀ t ∈ Icc (e p 2 + r ^ 2 / 2 - η) (e p 2 + r ^ 2 / 2 + η),
              ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
                Φ t (A₀ (x, e p 2 + r ^ 2 / 2)).1 =
                  (A₀ (quadraticLevelScaling (e p 2 + r ^ 2 / 2) (e p 2) x t, t)).1) ∧
            (∀ t ∈ Icc (e q 2 - r ^ 2 / 2 - η) (e q 2 - r ^ 2 / 2 + η),
              ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
                Φ t ((Φ (e q 2 - r ^ 2 / 2)).symm (A₁ (x, e q 2 - r ^ 2 / 2)).1) =
                  (A₁ (quadraticLevelScaling (e q 2 - r ^ 2 / 2) (e q 2) x t, t)).1) := by
  obtain ⟨r, hr, hab, A₀, A₁, hA₀, hA₁, hcap₀, hcap₁,
      F, hF, _, hFa, hFlevels, δ, hδ, hδr, hδab, hv₀, hv₁⟩ :=
    exists_height_transport_with_quadratic_cap_velocity he hp hq hmin hmax hpq hcrit
  let a := e p 2 + r ^ 2 / 2
  let b := e q 2 - r ^ 2 / 2
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => e x 2) :=
    (EuclideanSpace.proj 2).contMDiff.comp he.contMDiff
  have hra (x : SphereTwo) (hx : e x 2 = a) :
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => e y 2) x ≠ 0 := by
    intro hxcrit
    rcases hcrit x hxcrit with rfl | rfl <;> dsimp [a] at hx <;>
      nlinarith [sq_pos_of_pos hr]
  obtain ⟨C, S, hinc, _, _, _⟩ := exists_height_level_manifold he a hra
  let _ := C
  let _ := S
  let T := {x : SphereTwo // e x 2 = a}
  let : CompactSpace T := isCompact_iff_compactSpace.mp
    (isClosed_eq hf.continuous continuous_const).isCompact
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
  let G : ℝ × T → EuclideanSpace ℝ (Fin 2) × ℝ := fun z => L (e (F z.1 z.2.val))
  let J : ℝ × T → EuclideanSpace ℝ (Fin 2) := fun z => (G z).1
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, MorseModel 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ G :=
    L.contDiff.contMDiff.comp (he.contMDiff.comp (hF.comp (contMDiff_fst.prodMk
      (hinc.contMDiff.comp contMDiff_snd))))
  have hJ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, MorseModel 1)) (𝓡 2) ∞ J :=
    contDiff_fst.contMDiff.comp hG
  have hGemb (t : ℝ) : IsSmoothEmbedding 𝓘(ℝ, MorseModel 1)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ (fun x => G (t, x)) := by
    have hD :=
      DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
      (F t).isLocalDiffeomorph (F t).injective
    exact (he.comp (hD.comp hinc (by simp)) (by simp)).continuousLinearEquiv_comp L
  have hheight (t : ℝ) (ht : t ∈ Icc a b) (x : T) : (G (t, x)).2 = t :=
    (hFlevels t ht).subset ⟨x.val, x.property, rfl⟩
  have hJemb (t : ℝ) (ht : t ∈ Icc a b) :
      IsSmoothEmbedding 𝓘(ℝ, MorseModel 1) (𝓡 2) ∞ (fun x => J (t, x)) :=
    (hGemb t).fst_of_snd_eq_const (by simp) (hheight t ht)
  obtain ⟨Φ, hΦ, hΦinv, hΦa, hΦJ, hΦ₀, hΦ₁, hsupport⟩ :=
    exists_ambient_isotopy_eqOn_quadratic_cap_models hab hδ hδab
      (by dsimp [a]; nlinarith [sq_pos_of_pos hr])
      (by dsimp [b]; nlinarith [sq_pos_of_pos hr])
      hJ.contMDiffOn hJemb A₀ A₁ hA₀ hA₁
      (fun t ht x => (hv₀ t ht x.val x.property).hasDerivWithinAt)
      (fun t ht x => (hv₁ t ht x.val x.property).hasDerivWithinAt)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * r))
  have hrange (t : ℝ) (ht : t ∈ Icc a b) :
      range (fun x : T => J (t, x)) =
        (fun x => (L (e x)).1) '' {x | e x 2 = t} := by
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨F t x.val, (hFlevels t ht).subset ⟨x.val, x.property, rfl⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := (hFlevels t ht).symm.subset hx
      exact ⟨⟨y, hy⟩, congrArg (fun z => (L (e z)).1) hyx⟩
  refine ⟨r, hr, hab, A₀, A₁, hA₀, hA₁, hcap₀, hcap₁,
    Φ, hΦ, hΦinv, hΦa, ?_, hsupport, δ / 2, half_pos hδ, by linarith,
    by linarith, 2 * r, by linarith, ?_, hΦ₁⟩
  · intro t ht
    change Φ t '' ((fun x => (L (e x)).1) '' {x | e x 2 = a}) = _
    rw [← hrange a ⟨le_rfl, hab.le⟩, ← range_comp]
    exact (congrArg range (funext (hΦJ t ht))).trans (hrange t ht)
  · intro t ht x hx
    simpa only [hΦa, Diffeomorph.symm_refl, Diffeomorph.coe_refl, id_eq] using hΦ₀ t ht x hx

theorem exists_height_level_isotopy_eqOn_extremum_disks
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {p q : SphereTwo}
    (hp : IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) p)
    (hq : IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) q)
    (hmin : ∀ x, x ≠ p → e p 2 < e x 2)
    (hmax : ∀ x, x ≠ q → e x 2 < e q 2) (hpq : p ≠ q)
    (hcrit : ∀ x, IsCriticalPointAt (𝓡 2) (fun y => e y 2) x → x = p ∨ x = q) :
    ∃ r : ℝ, 0 < r ∧ e p 2 + r ^ 2 / 2 < e q 2 - r ^ 2 / 2 ∧
      ∃ A₀ A₁ : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ),
        (∀ z, (A₀ z).2 = z.2) ∧ (∀ z, (A₁ z).2 = z.2) ∧
        (EuclideanSpace.equivProdLast 2 ∘ e) '' {x | e x 2 ≤ e p 2 + r ^ 2 / 2} =
          (fun y => A₀ (y, e p 2 + 1 / 2 * ‖y‖ ^ 2)) '' closedBall 0 r ∧
        (EuclideanSpace.equivProdLast 2 ∘ e) '' {x | e q 2 - r ^ 2 / 2 ≤ e x 2} =
          (fun y => A₁ (y, e q 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 r ∧
        ∃ Φ : ℝ → (EuclideanSpace ℝ (Fin 2)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2)),
          ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => Φ z.1 z.2) ∧
          ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (Φ z.1).symm z.2) ∧
          Φ (e p 2 + r ^ 2 / 2) = Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞ ∧
          (∀ t ∈ Icc (e p 2 + r ^ 2 / 2) (e q 2 - r ^ 2 / 2),
            Φ t '' ((fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) ''
              {x | e x 2 = e p 2 + r ^ 2 / 2}) =
              (fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) '' {x | e x 2 = t}) ∧
          (∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsCompact S ∧ ∀ t : ℝ,
            EqOn (Φ t) id Sᶜ ∧ EqOn (Φ t).symm id Sᶜ) ∧
          ∃ η : ℝ, 0 < η ∧ η ≤ r ^ 2 / 8 ∧
            8 * η < (e q 2 - r ^ 2 / 2) - (e p 2 + r ^ 2 / 2) ∧
            (∀ t ∈ Icc (e p 2 + r ^ 2 / 2 - η) (e p 2 + r ^ 2 / 2 + η),
              ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
                Φ t (A₀ (x, e p 2 + r ^ 2 / 2)).1 =
                  (A₀ (quadraticLevelScaling (e p 2 + r ^ 2 / 2) (e p 2) x t, t)).1) ∧
            (∀ t ∈ Icc (e q 2 - r ^ 2 / 2 - η) (e q 2 - r ^ 2 / 2 + η),
              ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
                Φ t ((Φ (e q 2 - r ^ 2 / 2)).symm (A₁ (x, e q 2 - r ^ 2 / 2)).1) =
                  (A₁ (quadraticLevelScaling (e q 2 - r ^ 2 / 2) (e q 2) x t, t)).1) := by
  obtain ⟨r, hr, hab, A₀, A₁, hA₀, hA₁, hcap₀, hcap₁,
    Φ, hΦ, hΦinv, hΦa, hlevels, hsupport, η, hη, hηr, hηab, R, hrR, h₀, h₁⟩ :=
      exists_height_level_isotopy_eqOn_extremum_neighborhoods he hp hq hmin hmax hpq hcrit
  exact ⟨r, hr, hab, A₀, A₁, hA₀, hA₁, hcap₀, hcap₁,
    Φ, hΦ, hΦinv, hΦa, hlevels, hsupport, η, hη, hηr, hηab,
    fun t ht x hx => h₀ t ht x (closedBall_subset_closedBall hrR.le hx),
    fun t ht x hx => h₁ t ht x (closedBall_subset_closedBall hrR.le hx)⟩

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/HeightCapIsotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/HeightDiskFamily.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Topology.SphereSeparation

private theorem exists_restrictFiber
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (hA : ∀ z, (A z).2 = z.2) (a : ℝ) :
    ∃ L : E ≃ₘ[ℝ] E, (∀ x, L x = (A (x, a)).1) ∧
      (∀ x, L.symm x = (A.symm (x, a)).1) := by
  let A' : (E × ℝ) ≃ₘ⟮(𝓘(ℝ, E)).prod 𝓘(ℝ, ℝ), (𝓘(ℝ, E)).prod 𝓘(ℝ, ℝ)⟯ (E × ℝ) :=
    { toEquiv := A.toEquiv
      contMDiff_toFun := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact A.contMDiff
      contMDiff_invFun := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact A.symm.contMDiff }
  exact ⟨A'.restrictFiber hA a, fun _ => rfl, fun _ => rfl⟩

private theorem exists_quadratic_cap_transition
    {M : Type*} (f : M → EuclideanSpace ℝ (Fin 2) × ℝ)
    (A₀ A₁ : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ))
    (hA₀ : ∀ z, (A₀ z).2 = z.2) (hA₁ : ∀ z, (A₁ z).2 = z.2)
    (D : (EuclideanSpace ℝ (Fin 2)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2)))
    {c₀ c₁ r : ℝ} (hr : 0 < r) {K₀ K₁ : Set M}
    (hK₀ : {x | (f x).2 = c₀ + (1 : ℝ) / 2 * r ^ 2} ⊆ K₀)
    (hK₁ : {x | (f x).2 = c₁ + (-1 : ℝ) / 2 * r ^ 2} ⊆ K₁)
    (hcap₀ : f '' K₀ = (fun y => A₀ (y, c₀ + 1 / 2 * ‖y‖ ^ 2)) '' closedBall 0 r)
    (hcap₁ : f '' K₁ = (fun y => A₁ (y, c₁ + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 r)
    (hD : D '' ((fun x => (f x).1) '' {x | (f x).2 = c₀ + r ^ 2 / 2}) =
      (fun x => (f x).1) '' {x | (f x).2 = c₁ - r ^ 2 / 2}) :
    ∃ L U : (EuclideanSpace ℝ (Fin 2)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2)),
      (∀ x, L x = (A₀ (x, c₀ + r ^ 2 / 2)).1) ∧
      (∀ x, U x = (A₁ (x, c₁ - r ^ 2 / 2)).1) ∧
      D '' (L '' closedBall 0 r) = U '' closedBall 0 r ∧
      (fun x => (f x).1) '' {x | (f x).2 = c₀ + r ^ 2 / 2} = L '' sphere 0 r := by
  have heqa : c₀ + (1 : ℝ) / 2 * r ^ 2 = c₀ + r ^ 2 / 2 := by ring
  have heqb : c₁ + (-1 : ℝ) / 2 * r ^ 2 = c₁ - r ^ 2 / 2 := by ring
  obtain ⟨L, hL, _⟩ := exists_restrictFiber A₀ hA₀ (c₀ + r ^ 2 / 2)
  obtain ⟨U, hU, _⟩ := exists_restrictFiber A₁ hA₁ (c₁ - r ^ 2 / 2)
  have hLfun : (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun x => (A₀ (x, c₀ + r ^ 2 / 2)).1 := funext hL
  have hUfun : (U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun x => (A₁ (x, c₁ - r ^ 2 / 2)).1 := funext hU
  refine ⟨L, U, hL, hU, ?_, ?_⟩
  · have hball := PlanarJordan.image_closedBall_eq_of_image_quadratic_level_eq
      f A₀.toHomeomorph A₁.toHomeomorph hA₀ hA₁ D.toHomeomorph
        one_ne_zero (by norm_num : (-1 : ℝ) ≠ 0) hr hr hK₀ hK₁ hcap₀ hcap₁
        (by simpa only [heqa, heqb, Diffeomorph.coe_toHomeomorph] using hD)
    rw [hLfun, hUfun]
    simpa only [heqa, heqb, Diffeomorph.coe_toHomeomorph] using hball
  · have h := Function.image_level_eq_image_sphere_of_image_quadratic_graph_eq
      f A₀ hA₀ one_ne_zero hr.le hK₀ hcap₀
    rw [hLfun]
    simpa only [heqa] using h

theorem exists_height_disk_family_eqOn_extremum_neighborhoods
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {p q : SphereTwo}
    (hp : IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) p)
    (hq : IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) q)
    (hmin : ∀ x, x ≠ p → e p 2 < e x 2)
    (hmax : ∀ x, x ≠ q → e x 2 < e q 2) (hpq : p ≠ q)
    (hcrit : ∀ x, IsCriticalPointAt (𝓡 2) (fun y => e y 2) x → x = p ∨ x = q) :
    ∃ r : ℝ, 0 < r ∧ e p 2 + r ^ 2 / 2 < e q 2 - r ^ 2 / 2 ∧
      ∃ A₀ A₁ : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ),
        (∀ z, (A₀ z).2 = z.2) ∧ (∀ z, (A₁ z).2 = z.2) ∧
        (EuclideanSpace.equivProdLast 2 ∘ e) '' {x | e x 2 ≤ e p 2 + r ^ 2 / 2} =
          (fun y => A₀ (y, e p 2 + 1 / 2 * ‖y‖ ^ 2)) '' closedBall 0 r ∧
        (EuclideanSpace.equivProdLast 2 ∘ e) '' {x | e q 2 - r ^ 2 / 2 ≤ e x 2} =
          (fun y => A₁ (y, e q 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 r ∧
        ∃ C : (EuclideanSpace ℝ (Fin 2)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2)),
          C '' closedBall 0 r = closedBall 0 r ∧
          ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
          (∀ x ∈ sphere 0 r, ∀ s ∈ Icc (1 - δ) (1 + δ),
            C (s • x) = s • C x ∧ C.symm (s • x) = s • C.symm x) ∧
          ∃ G : ℝ → (EuclideanSpace ℝ (Fin 2)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2)),
            ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => G z.1 z.2) ∧
            ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (G z.1).symm z.2) ∧
            (∀ t ∈ Icc (e p 2 + r ^ 2 / 2) (e q 2 - r ^ 2 / 2),
              G t '' sphere 0 r = (fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) ''
                {x | e x 2 = t}) ∧
            ∃ η : ℝ, 0 < η ∧ η ≤ r ^ 2 / 8 ∧
              8 * η < (e q 2 - r ^ 2 / 2) - (e p 2 + r ^ 2 / 2) ∧
              ∃ V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen V ∧ closedBall 0 r ⊆ V ∧
                (∀ t ∈ Icc (e p 2 + r ^ 2 / 2 - η) (e p 2 + r ^ 2 / 2 + η), ∀ x ∈ V,
                  G t x = (A₀ (quadraticLevelScaling (e p 2 + r ^ 2 / 2) (e p 2) x t, t)).1) ∧
                (∀ t ∈ Icc (e q 2 - r ^ 2 / 2 - η) (e q 2 - r ^ 2 / 2 + η), ∀ x ∈ V,
                  G t x =
                    (A₁ (quadraticLevelScaling (e q 2 - r ^ 2 / 2) (e q 2) (C x) t, t)).1) := by
  obtain ⟨r, hr, hab, A₀, A₁, hA₀, hA₁, hcap₀, hcap₁,
    Φ, hΦ, hΦinv, hΦa, hlevels, _, η, hη, hηr, hηab, R, hrR, h₀, h₁⟩ :=
      exists_height_level_isotopy_eqOn_extremum_neighborhoods he hp hq hmin hmax hpq hcrit
  let a := e p 2 + r ^ 2 / 2
  let b := e q 2 - r ^ 2 / 2
  let f := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2 ∘ e
  have hfst (x : SphereTwo) : (f x).1 = (EuclideanSpace.equivProdLast 2 (e x)).1 := rfl
  have hsnd (x : SphereTwo) : (f x).2 = e x 2 := rfl
  have heqa : e p 2 + (1 : ℝ) / 2 * r ^ 2 = a := by dsimp [a]; ring
  have heqb : e q 2 + (-1 : ℝ) / 2 * r ^ 2 = b := by dsimp [b]; ring
  have hK₀ : {x | (f x).2 = e p 2 + (1 : ℝ) / 2 * r ^ 2} ⊆ {x | e x 2 ≤ a} := by
    intro x hx
    rw [mem_ofPred_eq, hsnd, heqa] at hx
    exact hx.le
  have hK₁ : {x | (f x).2 = e q 2 + (-1 : ℝ) / 2 * r ^ 2} ⊆ {x | b ≤ e x 2} := by
    intro x hx
    rw [mem_ofPred_eq, hsnd, heqb] at hx
    exact hx.ge
  obtain ⟨L, U, hL, hU, hball', hlevela'⟩ :=
    exists_quadratic_cap_transition f A₀ A₁ hA₀ hA₁ (Φ b) hr hK₀ hK₁ hcap₀ hcap₁
      (by simpa only [hfst, hsnd] using hlevels b ⟨hab.le, le_rfl⟩)
  have hlevela : (fun x => (f x).1) '' {x | e x 2 = a} = L '' sphere 0 r := by
    simpa only [hsnd] using hlevela'
  obtain ⟨C, hC, δ, hδ, hδhalf, hrad, G, hG, hGi, hGa, hGb, hGS, _⟩ :=
    Diffeomorph.exists_contDiff_family_eqOn_sphere_radial_collar Φ L U hΦ hΦinv
      (a := a + 2 * η) (b := b - 2 * η) (c := b)
      (by dsimp [a, b]; linarith) hr hball'
  have hradial : ∀ x ∈ sphere 0 r, ∀ s ∈ Icc (1 - δ) (1 + δ),
      C (s • x) = s • C x ∧ C.symm (s • x) = s • C.symm x := by
    intro x hx s hs
    have heq := hrad x hx 1 ⟨by linarith, by linarith⟩
    simp only [one_smul] at heq
    exact ⟨(hrad x hx s hs).1.trans (congrArg (s • ·) heq.1.symm),
      (hrad x hx s hs).2.trans (congrArg (s • ·) heq.2.symm)⟩
  let V : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 R ∩ C ⁻¹' ball 0 R
  have hV : IsOpen V := isOpen_ball.inter (isOpen_ball.preimage C.continuous)
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ ball 0 R :=
    closedBall_subset_ball hrR
  have hmap : MapsTo C (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) (closedBall 0 r) :=
    fun x hx => hC.subset (mem_image_of_mem C hx)
  have hCV : MapsTo C (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) (ball 0 R) :=
    fun x hx => hsub (hmap hx)
  have hVsub : closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ V := subset_inter hsub hCV
  refine ⟨r, hr, hab, A₀, A₁, hA₀, hA₁, hcap₀, hcap₁,
    C, hC, δ, hδ, hδhalf, hradial, G, hG, hGi, ?_,
    η, hη, hηr, hηab, V, hV, hVsub, ?_, ?_⟩
  · intro t ht
    calc
      G t '' sphere 0 r = (fun x => Φ t (L x)) '' sphere 0 r := (hGS t).image_eq
      _ = Φ t '' (L '' sphere 0 r) := (image_image ..).symm
      _ = (fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) '' {x | e x 2 = t} := by
        rw [← hlevela]
        exact hlevels t ht
  · intro t ht x hx
    rw [hGa t (by dsimp [a]; linarith [ht.2]) x, hL]
    exact h₀ t ht x (ball_subset_closedBall hx.1)
  · intro t ht x hx
    rw [hGb t (by dsimp [b]; linarith [ht.1]) x, hU]
    exact h₁ t ht (C x) (ball_subset_closedBall hx.2)

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/HeightDiskFamily.lean ======
