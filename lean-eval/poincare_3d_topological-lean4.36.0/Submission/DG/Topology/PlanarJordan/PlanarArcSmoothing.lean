-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PlanarJordan/PlanarLocalAffine.lean, DifferentialGeometry/Topology/PlanarJordan/StripExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/SmoothedRampPath.lean, DifferentialGeometry/Topology/PlanarJordan/PlanarSmoothCore.lean, DifferentialGeometry/Topology/PlanarJordan/PlanarTubeSmoothing.lean, DifferentialGeometry/Topology/PlanarJordan/PolarStrip.lean, DifferentialGeometry/Topology/PlanarJordan/PlanarArcSmoothing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Calculus.Inverse.LocalDiffeomorphStraightening
import Submission.DG.Topology.Manifold.InverseFunctionTheorem.Basic
import Submission.DG.Topology.InvarianceOfDomainManifold
import Submission.DG.External.Schoenflies.Plane
import Submission.DG.Topology.PlanarJordan.CrosscutExtension
import Submission.DG.Topology.PlanarJordan.CompactRegion
import Submission.DG.Topology.Homeomorph.ClosedPasting
import Submission.DG.External.Schoenflies.BoundaryContinuity2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Order.Compact
import Submission.DG.Analysis.Calculus.SmoothMax
import Submission.DG.External.Schoenflies.JordanClosed
import Submission.DG.External.Schoenflies.SimpleArc
import Submission.DG.Topology.LocalDegree.InjectiveDeterminantSign
import Submission.DG.Topology.Homeomorph.PlanarExtension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Convex.GaugeRescale
import Submission.DG.Topology.Homeomorph.Alexander

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/PlanarLocalAffine.lean ======
section


open Set Metric Filter Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies (Plane)

theorem exists_openPartialHomeomorph_of_continuousOn_injOn {U : Set Plane} (hU : IsOpen U)
    {f : Plane → Plane} (hf : ContinuousOn f U) (hinj : InjOn f U) :
    ∃ κ : OpenPartialHomeomorph Plane Plane, κ.source = U ∧ EqOn κ f U := by
  classical
  let e₀ := hinj.toPartialEquiv f U
  have hopen : IsOpenMap (U.domRestrict f) := by
    intro W hW
    have hW' : IsOpen (Subtype.val '' W) := hU.isOpenMap_subtype_val W hW
    have hWU : Subtype.val '' W ⊆ U := by
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    have himage : U.domRestrict f '' W = f '' (Subtype.val '' W) := by
      rw [← image_comp]
      rfl
    rw [himage]
    exact DifferentialGeometry.Topology.invariance_of_domain_isOpen_image hW' (hf.mono hWU)
      (hinj.mono hWU)
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict e₀ hf hopen hU, rfl, fun _ _ => rfl⟩

theorem det_eq_planeDet (A : Plane →L[ℝ] Plane) :
    LinearMap.det (A : Plane →ₗ[ℝ] Plane) =
      Schoenflies.Plane.det (A (EuclideanSpace.single 0 1)) (A (EuclideanSpace.single 1 1)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, Schoenflies.Plane.det]
  ring

theorem exists_diffeomorph_affine_near {e : Plane → Plane} {V : Set Plane} (hV : IsOpen V)
    (he : ContDiffOn ℝ ∞ e V) (hinv : ∀ x ∈ V, (fderiv ℝ e x).IsInvertible) {p : Plane}
    (hp : p ∈ V) {N : Set Plane} (hN : IsOpen N) (hpN : e p ∈ N) :
    ∃ J : Diffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) Plane Plane ∞, ∃ K : Set Plane,
      IsCompact K ∧ K ⊆ N ∧ (∀ y, y ∉ K → J y = y ∧ J.symm y = y) ∧
      ∃ r > 0, ∀ x ∈ ball p r, J.symm (e x) = e p + fderiv ℝ e p (x - p) := by
  let f : Plane → Plane := fun x => e (x + p)
  let U : Set Plane := (fun x => x + p) ⁻¹' V
  have hU : IsOpen U := hV.preimage (continuous_id.add continuous_const)
  have h0U : (0 : Plane) ∈ U := by
    change 0 + p ∈ V
    rwa [zero_add]
  have hfd : ∀ y ∈ U, HasFDerivAt f (fderiv ℝ e (y + p)) y := by
    intro y hy
    have hd : DifferentiableAt ℝ e (y + p) :=
      ((he.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp))
    have h2 := hd.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const p)
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2
  have hfs : ContDiffOn ℝ ∞ f U :=
    he.comp (contDiff_id.add contDiff_const).contDiffOn (fun y hy => hy)
  have hfm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ f U := contMDiffOn_iff_contDiffOn.mpr hfs
  have hinvf : ∀ y ∈ U, (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) y f)
      (extChartAt 𝓘(ℝ, Plane) y y)).IsInvertible := by
    intro y hy
    rw [writtenInExtChartAt_model_space, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      id_eq, (hfd y hy).fderiv]
    exact hinv (y + p) hy
  obtain ⟨Φ, h0Φ, hΦU, hΦf⟩ :=
    DifferentialGeometry.Coordinates.exists_partialDiffeomorph_of_contMDiffOn_infty hU h0U hfm
      hinvf
  have hΦ0 : Φ 0 = e p := by
    rw [← hΦf h0Φ]
    change e (0 + p) = e p
    rw [zero_add]
  obtain ⟨A, hA, J, hJ, K, hK, hKN, hJfix⟩ :=
    DifferentialGeometry.Analysis.exists_compact_diffeomorph_straightening_partialDiffeomorph Φ
      h0Φ hN (by rw [hΦ0]; exact hpN)
  have hΦeq : (Φ : Plane → Plane) =ᶠ[𝓝 0] f :=
    Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds h0Φ) fun x hx => (hΦf hx).symm
  have hA' : (A : Plane →L[ℝ] Plane) = fderiv ℝ e p := by
    rw [hA, hΦeq.fderiv_eq, (hfd 0 h0U).fderiv, zero_add]
  have hev : ∀ᶠ x in 𝓝 (0 : Plane), J (A x + e p) = e (x + p) := by
    filter_upwards [hJ, hΦeq] with x hx hx'
    rw [← hΦ0, hx, hx']
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨J, K, hK, hKN, hJfix, r, hr, fun x hx => ?_⟩
  have hx' : x - p ∈ ball (0 : Plane) r := by
    rw [mem_ball, dist_zero_right, ← dist_eq_norm]
    exact mem_ball.mp hx
  have h := hball (x - p) hx'
  rw [sub_add_cancel] at h
  rw [← h, Diffeomorph.symm_apply_apply, ← hA', add_comm]
  rfl

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/PlanarLocalAffine.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/StripExtension.lean ======
section


open Set Metric Schoenflies

namespace DifferentialGeometry.Topology.PlanarJordan

def planeRect (a b c d : ℝ) : Set Plane := {x | a ≤ x 0 ∧ x 0 ≤ b ∧ c ≤ x 1 ∧ x 1 ≤ d}

def planeOpenRect (a b c d : ℝ) : Set Plane := {x | a < x 0 ∧ x 0 < b ∧ c < x 1 ∧ x 1 < d}

noncomputable def planeScale (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) : Plane ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => Plane.mk (s * x 0) (t * x 1)
      invFun := fun y => Plane.mk (y 0 / s) (y 1 / t)
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp <;> ring
      left_inv := fun x => by
        ext i
        fin_cases i <;> simp [hs, ht]
      right_inv := fun y => by
        ext i
        fin_cases i <;> simp [hs, ht, mul_div_cancel₀] }

theorem planeScale_apply {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (x : Plane) :
    planeScale s t hs ht x = Plane.mk (s * x 0) (t * x 1) := rfl

theorem planeScale_symm_apply {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (y : Plane) :
    (planeScale s t hs ht).symm y = Plane.mk (y 0 / s) (y 1 / t) := rfl

noncomputable def planeRectMap {a b c d : ℝ} (hab : a < b) (hcd : c < d) : Plane ≃ₜ Plane :=
  (planeScale ((b - a) / 2) ((d - c) / 2) (by linarith) (by linarith)).toHomeomorph.trans
    (Homeomorph.addLeft (Plane.mk ((a + b) / 2) ((c + d) / 2)))

theorem planeRectMap_symm_apply_zero {a b c d : ℝ} (hab : a < b) (hcd : c < d) (y : Plane) :
    (planeRectMap hab hcd).symm y 0 = (y 0 - (a + b) / 2) / ((b - a) / 2) := by
  change ((-(Plane.mk ((a + b) / 2) ((c + d) / 2)) + y) 0) / ((b - a) / 2) = _
  simp
  ring

theorem planeRectMap_symm_apply_one {a b c d : ℝ} (hab : a < b) (hcd : c < d) (y : Plane) :
    (planeRectMap hab hcd).symm y 1 = (y 1 - (c + d) / 2) / ((d - c) / 2) := by
  change ((-(Plane.mk ((a + b) / 2) ((c + d) / 2)) + y) 1) / ((d - c) / 2) = _
  simp
  ring

theorem planeRectMap_image_closedSquare {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    planeRectMap hab hcd '' Plane.closedSquare 0 1 = planeRect a b c d := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext y
  simp only [mem_preimage, Plane.closedSquare_eq_inter, mem_inter_iff, mem_ofPred_eq,
    planeRectMap_symm_apply_zero, planeRectMap_symm_apply_one, planeRect,
    PiLp.zero_apply, zero_sub, zero_add]
  have h1 : 0 < (b - a) / 2 := by linarith
  have h2 : 0 < (d - c) / 2 := by linarith
  rw [le_div_iff₀ h1, div_le_iff₀ h1, le_div_iff₀ h2, div_le_iff₀ h2]
  constructor
  · rintro ⟨⟨p1, p2⟩, p3, p4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨p1, p2, p3, p4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem planeRectMap_image_openSquare {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    planeRectMap hab hcd '' Plane.openSquare 0 1 = planeOpenRect a b c d := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext y
  simp only [mem_preimage, Plane.openSquare_eq_inter, mem_inter_iff, mem_ofPred_eq,
    planeRectMap_symm_apply_zero, planeRectMap_symm_apply_one, planeOpenRect,
    PiLp.zero_apply, zero_sub, zero_add]
  have h1 : 0 < (b - a) / 2 := by linarith
  have h2 : 0 < (d - c) / 2 := by linarith
  rw [lt_div_iff₀ h1, div_lt_iff₀ h1, lt_div_iff₀ h2, div_lt_iff₀ h2]
  constructor
  · rintro ⟨⟨p1, p2⟩, p3, p4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨p1, p2, p3, p4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem isCompact_planeRect {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    IsCompact (planeRect a b c d) := by
  rw [← planeRectMap_image_closedSquare hab hcd]
  exact (isCompact_closedSquare 0 1).image (planeRectMap hab hcd).continuous

theorem isJordanCurve_frontier_planeRect {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    IsJordanCurve (frontier (planeRect a b c d)) := by
  rw [← planeRectMap_image_closedSquare hab hcd, ← Homeomorph.image_frontier]
  exact isJordanCurve_image _ (isJordanCurve_frontier_closedSquare 0 one_pos)

theorem interior_planeRect {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    interior (planeRect a b c d) = planeOpenRect a b c d := by
  rw [← planeRectMap_image_closedSquare hab hcd, ← Homeomorph.image_interior,
    interior_closedSquare_zero_one, planeRectMap_image_openSquare]

theorem inside_frontier_planeRect {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    inside (frontier (planeRect a b c d)) = planeOpenRect a b c d := by
  have hne : (interior (planeRect a b c d)).Nonempty := by
    rw [interior_planeRect hab hcd]
    refine ⟨Plane.mk ((a + b) / 2) ((c + d) / 2), ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  rw [← interior_eq_inside_frontier_of_isCompact (isCompact_planeRect hab hcd)
    (isJordanCurve_frontier_planeRect hab hcd) hne, interior_planeRect hab hcd]

theorem isClosed_planeRect (a b c d : ℝ) : IsClosed (planeRect a b c d) := by
  have h0 := Plane.continuous_coord 0
  have h1 := Plane.continuous_coord 1
  exact (isClosed_le continuous_const h0).inter ((isClosed_le h0 continuous_const).inter
    ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))

theorem mem_frontier_planeRect {a b c d : ℝ} (hab : a < b) (hcd : c < d) {x : Plane} :
    x ∈ frontier (planeRect a b c d) ↔
      x ∈ planeRect a b c d ∧ (x 0 = a ∨ x 0 = b ∨ x 1 = c ∨ x 1 = d) := by
  rw [(isClosed_planeRect a b c d).frontier_eq, interior_planeRect hab hcd]
  simp only [mem_sdiff, planeRect, planeOpenRect, mem_ofPred_eq, not_and_or, not_lt]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h⟩
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    rcases h with h | h | h | h
    · exact Or.inl (le_antisymm h h1)
    · exact Or.inr (Or.inl (le_antisymm h2 h))
    · exact Or.inr (Or.inr (Or.inl (le_antisymm h h3)))
    · exact Or.inr (Or.inr (Or.inr (le_antisymm h4 h)))
  · rintro ⟨⟨h1, h2, h3, h4⟩, h⟩
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    rcases h with h | h | h | h
    · exact Or.inl h.le
    · exact Or.inr (Or.inl h.ge)
    · exact Or.inr (Or.inr (Or.inl h.le))
    · exact Or.inr (Or.inr (Or.inr h.ge))

theorem mem_segment_horizontal {a b y : ℝ} (hab : a ≤ b) {x : Plane} :
    x ∈ segment ℝ (Plane.mk a y) (Plane.mk b y) ↔ a ≤ x 0 ∧ x 0 ≤ b ∧ x 1 = y := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    obtain rfl : s = 1 - t := by linarith
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    refine ⟨by nlinarith [mul_nonneg ht (sub_nonneg.mpr hab)],
      by nlinarith [mul_nonneg hs (sub_nonneg.mpr hab)], by ring⟩
  · rintro ⟨h1, h2, h3⟩
    rcases eq_or_lt_of_le hab with heq | hlt
    · refine ⟨1, 0, zero_le_one, le_rfl, by ring, ?_⟩
      ext i
      fin_cases i
      · simp
        linarith
      · simp [h3]
    · set t := (x 0 - a) / (b - a) with htdef
      have hba : 0 < b - a := sub_pos.mpr hlt
      refine ⟨1 - t, t, ?_, div_nonneg (by linarith) hba.le, by ring, ?_⟩
      · rw [sub_nonneg, htdef, div_le_one hba]
        linarith
      · ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero]
          rw [htdef]
          field_simp
          ring
        · simp [h3]
          ring

theorem mem_openSegment_horizontal {a b y : ℝ} (hab : a < b) {x : Plane} :
    x ∈ openSegment ℝ (Plane.mk a y) (Plane.mk b y) ↔ a < x 0 ∧ x 0 < b ∧ x 1 = y := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    obtain rfl : s = 1 - t := by linarith
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    refine ⟨by nlinarith [mul_pos ht (sub_pos.mpr hab)],
      by nlinarith [mul_pos hs (sub_pos.mpr hab)], by ring⟩
  · rintro ⟨h1, h2, h3⟩
    set t := (x 0 - a) / (b - a) with htdef
    have hba : 0 < b - a := sub_pos.mpr hab
    refine ⟨1 - t, t, ?_, div_pos (by linarith) hba, by ring, ?_⟩
    · rw [sub_pos, htdef, div_lt_one hba]
      linarith
    · ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero]
        rw [htdef]
        field_simp
        ring
      · simp [h3]
        ring

theorem mem_segment_vertical {a y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) {x : Plane}
    (hx : x ∈ segment ℝ (Plane.mk a y₁) (Plane.mk a y₂)) :
    x 0 = a ∧ y₁ ≤ x 1 ∧ x 1 ≤ y₂ := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  obtain rfl : s = 1 - t := by linarith
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨by ring, by nlinarith [mul_nonneg ht (sub_nonneg.mpr hy)],
    by nlinarith [mul_nonneg hs (sub_nonneg.mpr hy)]⟩

theorem image_planeRect_eq_closure_inside (h : Plane ≃ₜ Plane) {a b c d : ℝ} (hab : a < b)
    (hcd : c < d) :
    h '' planeRect a b c d = closure (inside (h '' frontier (planeRect a b c d))) := by
  have hne : (interior (planeRect a b c d)).Nonempty := by
    rw [interior_planeRect hab hcd]
    refine ⟨Plane.mk ((a + b) / 2) ((c + d) / 2), ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  rw [← image_inside, ← Homeomorph.image_closure, closure_inside_frontier_eq_of_isCompact
    (isCompact_planeRect hab hcd) (isJordanCurve_frontier_planeRect hab hcd) hne]

theorem exists_homeomorph_eqOn_strip {α β δ W η : ℝ} (hη : 0 < η) (hαβ : α + 4 * η < β)
    (hδ : 0 < δ) (hδW : δ < W) (F : Plane ≃ₜ Plane)
    (hFid : ∀ x ∈ planeRect α β (-δ) δ, (x 0 ≤ α + η ∨ β - η ≤ x 0) → F x = x)
    (hFQ : ∀ x ∈ planeRect α β (-δ) δ, α < x 0 → x 0 < β →
      F x ∈ planeOpenRect α β (-W) W)
    (hFcol : ∀ x ∈ planeRect α β (-δ) δ, α + η < x 0 → x 0 < β - η → α + η / 2 < F x 0) :
    ∃ H : Plane ≃ₜ Plane, EqOn H F (planeRect α β (-δ) δ) ∧
      EqOn H id (planeOpenRect α β (-W) W)ᶜ := by
  classical
  have hab : α < β := by linarith
  have hW : -W < W := by linarith
  have hδ' : -δ < δ := by linarith
  have hWδ : -W < δ := by linarith
  have hQJ := isJordanCurve_frontier_planeRect hab hW
  have hLJ := isJordanCurve_frontier_planeRect hab hWδ
  have hQin := inside_frontier_planeRect hab hW
  have hLin := inside_frontier_planeRect hab hWδ
  set pL : Plane := Plane.mk α δ with hpL
  set pR : Plane := Plane.mk β δ with hpR
  set qL : Plane := Plane.mk α (-δ) with hqL
  set qR : Plane := Plane.mk β (-δ) with hqR
  have hTmem : ∀ x, x ∈ segment ℝ pL pR ↔ α ≤ x 0 ∧ x 0 ≤ β ∧ x 1 = δ :=
    fun _ => mem_segment_horizontal hab.le
  have hBmem : ∀ x, x ∈ segment ℝ qL qR ↔ α ≤ x 0 ∧ x 0 ≤ β ∧ x 1 = -δ :=
    fun _ => mem_segment_horizontal hab.le
  have hTK : ∀ x ∈ segment ℝ pL pR, x ∈ planeRect α β (-δ) δ := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := (hTmem x).mp hx
    exact ⟨h1, h2, by linarith, h3.le⟩
  have hBK : ∀ x ∈ segment ℝ qL qR, x ∈ planeRect α β (-δ) δ := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := (hBmem x).mp hx
    exact ⟨h1, h2, h3.ge, by linarith⟩
  have hpL0 : pL 0 = α := by simp [hpL]
  have hpR0 : pR 0 = β := by simp [hpR]
  have hqL0 : qL 0 = α := by simp [hqL]
  have hqR0 : qR 0 = β := by simp [hqR]
  have hFpL : F pL = pL :=
    hFid pL (hTK pL (left_mem_segment ℝ pL pR)) (Or.inl (by rw [hpL0]; linarith))
  have hFpR : F pR = pR :=
    hFid pR (hTK pR (right_mem_segment ℝ pL pR)) (Or.inr (by rw [hpR0]; linarith))
  have hFqL : F qL = qL :=
    hFid qL (hBK qL (left_mem_segment ℝ qL qR)) (Or.inl (by rw [hqL0]; linarith))
  have hFqR : F qR = qR :=
    hFid qR (hBK qR (right_mem_segment ℝ qL qR)) (Or.inr (by rw [hqR0]; linarith))
  have hpq : pL ≠ pR := fun h => by
    have := congrArg (fun x : Plane => x 0) h
    simp only [hpL0, hpR0] at this
    linarith
  have hqq : qL ≠ qR := fun h => by
    have := congrArg (fun x : Plane => x 0) h
    simp only [hqL0, hqR0] at this
    linarith
  have hT : IsArcBetween (segment ℝ pL pR) pL pR := isArcBetween_segment hpq
  have hB : IsArcBetween (segment ℝ qL qR) qL qR := isArcBetween_segment hqq
  have hFT : IsArcBetween (F '' segment ℝ pL pR) pL pR := by
    have := isArcBetween_image F hT
    rwa [hFpL, hFpR] at this
  have hfrQ : ∀ x : Plane, x ∈ frontier (planeRect α β (-W) W) ↔ x ∈ planeRect α β (-W) W ∧
      (x 0 = α ∨ x 0 = β ∨ x 1 = -W ∨ x 1 = W) := fun _ => mem_frontier_planeRect hab hW
  have hfrL : ∀ x : Plane, x ∈ frontier (planeRect α β (-W) δ) ↔ x ∈ planeRect α β (-W) δ ∧
      (x 0 = α ∨ x 0 = β ∨ x 1 = -W ∨ x 1 = δ) := fun _ => mem_frontier_planeRect hab hWδ
  have hpL1 : pL 1 = δ := by simp [hpL]
  have hpR1 : pR 1 = δ := by simp [hpR]
  have hqL1 : qL 1 = -δ := by simp [hqL]
  have hqR1 : qR 1 = -δ := by simp [hqR]
  have hpLQ : pL ∈ frontier (planeRect α β (-W) W) := by
    rw [hfrQ]
    refine ⟨⟨by rw [hpL0], by rw [hpL0]; linarith, by rw [hpL1]; linarith,
      by rw [hpL1]; linarith⟩, Or.inl hpL0⟩
  have hpRQ : pR ∈ frontier (planeRect α β (-W) W) := by
    rw [hfrQ]
    refine ⟨⟨by rw [hpR0]; linarith, by rw [hpR0], by rw [hpR1]; linarith,
      by rw [hpR1]; linarith⟩, Or.inr (Or.inl hpR0)⟩
  have hqLL : qL ∈ frontier (planeRect α β (-W) δ) := by
    rw [hfrL]
    refine ⟨⟨by rw [hqL0], by rw [hqL0]; linarith, by rw [hqL1]; linarith,
      by rw [hqL1]; linarith⟩, Or.inl hqL0⟩
  have hqRL : qR ∈ frontier (planeRect α β (-W) δ) := by
    rw [hfrL]
    refine ⟨⟨by rw [hqR0]; linarith, by rw [hqR0], by rw [hqR1]; linarith,
      by rw [hqR1]; linarith⟩, Or.inr (Or.inl hqR0)⟩
  have hext : ∀ x y : Plane, x 0 = y 0 → x 1 = y 1 → x = y := by
    intro x y h0 h1
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hTend : ∀ x ∈ segment ℝ pL pR, x ≠ pL → x ≠ pR → α < x 0 ∧ x 0 < β := by
    intro x hx h1 h2
    obtain ⟨a1, a2, a3⟩ := (hTmem x).mp hx
    refine ⟨lt_of_le_of_ne a1 fun h => h1 (hext _ _ (by rw [hpL0, h]) (by rw [hpL1, a3])),
      lt_of_le_of_ne a2 fun h => h2 (hext _ _ (by rw [hpR0, h]) (by rw [hpR1, a3]))⟩
  have hBend : ∀ x ∈ segment ℝ qL qR, x ≠ qL → x ≠ qR → α < x 0 ∧ x 0 < β := by
    intro x hx h1 h2
    obtain ⟨a1, a2, a3⟩ := (hBmem x).mp hx
    refine ⟨lt_of_le_of_ne a1 fun h => h1 (hext _ _ (by rw [hqL0, h]) (by rw [hqL1, a3])),
      lt_of_le_of_ne a2 fun h => h2 (hext _ _ (by rw [hqR0, h]) (by rw [hqR1, a3]))⟩
  have hTC : segment ℝ pL pR \ {pL, pR} ⊆ inside (frontier (planeRect α β (-W) W)) := by
    rintro x ⟨hx, hne⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    obtain ⟨h1, h2⟩ := hTend x hx hne.1 hne.2
    have h3 := ((hTmem x).mp hx).2.2
    rw [hQin]
    exact ⟨h1, h2, by linarith, by linarith⟩
  have hFTC : F '' segment ℝ pL pR \ {pL, pR} ⊆ inside (frontier (planeRect α β (-W) W)) := by
    rintro _ ⟨⟨x, hx, rfl⟩, hne⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    have hx1 : x ≠ pL := fun h => hne.1 (by rw [h, hFpL])
    have hx2 : x ≠ pR := fun h => hne.2 (by rw [h, hFpR])
    obtain ⟨h1, h2⟩ := hTend x hx hx1 hx2
    rw [hQin]
    exact hFQ x (hTK x hx) h1 h2
  let f₁ : ArcHomeo (segment ℝ pL pR) (F '' segment ℝ pL pR) pL pR pL pR :=
    { toFun := F
      invFun := F.symm
      continuousOn_toFun := F.continuous.continuousOn
      continuousOn_invFun := F.symm.continuous.continuousOn
      leftInvOn := fun x _ => F.symm_apply_apply x
      rightInvOn := fun y _ => F.apply_symm_apply y
      image_eq := rfl
      map_left := hFpL
      map_right := hFpR }
  obtain ⟨E₁, hE₁T, hE₁fix, -⟩ := exists_homeomorph_extending_crosscut hQJ hT hFT hpLQ hpRQ
    hTC hFTC f₁
  rw [hQin] at hE₁fix
  have hE₁T' : ∀ x ∈ segment ℝ pL pR, E₁ x = F x := fun x hx => hE₁T hx
  have hE₁fr : ∀ x ∈ frontier (planeRect α β (-W) δ), x ∉ segment ℝ pL pR → E₁ x = x ∧
      (x 0 = α ∨ x 0 = β ∨ x 1 = -W) := by
    intro x hx hxT
    obtain ⟨⟨h1, h2, h3, h4⟩, h⟩ := (hfrL x).mp hx
    have hside : x 0 = α ∨ x 0 = β ∨ x 1 = -W := by
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact (hxT ((hTmem x).mpr ⟨h1, h2, h⟩)).elim
    refine ⟨hE₁fix fun hx' => ?_, hside⟩
    obtain ⟨g1, g2, g3, g4⟩ := hx'
    rcases hside with h | h | h
    · linarith
    · linarith
    · linarith
  have hE₁Q : ∀ x ∈ planeRect α β (-W) W, E₁ x ∈ planeRect α β (-W) W := by
    intro x hx
    by_contra hn
    have hy : E₁ (E₁ x) = E₁ x :=
      hE₁fix fun h => hn ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
    have heq := E₁.injective hy
    rw [heq] at hn
    exact hn hx
  set J := E₁ '' frontier (planeRect α β (-W) δ) with hJdef
  have hJJ : IsJordanCurve J := isJordanCurve_image E₁ hLJ
  have hsep := jordan_curve_theorem hJJ
  have hinJ : inside J = E₁ '' planeOpenRect α β (-W) δ := by
    rw [hJdef, ← image_inside, hLin]
  have hinQ : ∀ x ∈ inside J, x ∈ planeRect α β (-W) W := by
    intro x hx
    rw [hinJ] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact hE₁Q w ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, by linarith [hw.2.2.2]⟩
  have hconn : ∀ S : Set Plane, IsPreconnected S → S ⊆ Jᶜ → (S ∩ inside J).Nonempty →
      S ⊆ inside J := by
    intro S hS hSJ hne
    refine hS.subset_left_of_subset_union hsep.isOpen_inside hsep.isOpen_outside
      disjoint_inside_outside ?_ hne
    rw [inside_union_outside]
    exact hSJ
  have hcoord : ∀ (x y : Plane) (i : Fin 2), |x i - y i| ≤ dist x y := by
    intro x y i
    have := PiLp.dist_apply_le x y i
    rwa [Real.dist_eq] at this
  set z : Plane := Plane.mk (α + η / 4) (-W) with hz
  have hz0 : z 0 = α + η / 4 := by simp [hz]
  have hz1 : z 1 = -W := by simp [hz]
  have hTcl : IsClosed (F '' segment ℝ pL pR) :=
    ((Schoenflies.isCompact_segment pL pR).image F.continuous).isClosed
  have hzT : z ∉ F '' segment ℝ pL pR := by
    rintro ⟨w, hw, hwz⟩
    by_cases h1 : w = pL
    · rw [h1, hFpL] at hwz
      have := congrArg (fun x : Plane => x 1) hwz
      simp only [hpL1, hz1] at this
      linarith
    by_cases h2 : w = pR
    · rw [h2, hFpR] at hwz
      have := congrArg (fun x : Plane => x 1) hwz
      simp only [hpR1, hz1] at this
      linarith
    obtain ⟨a1, a2⟩ := hTend w hw h1 h2
    have := (hFQ w (hTK w hw) a1 a2).2.2.1
    rw [hwz, hz1] at this
    exact lt_irrefl _ this
  obtain ⟨r₀, hr₀, hr₀sub⟩ := Metric.isOpen_iff.mp hTcl.isOpen_compl z hzT
  set r := min r₀ (min (η / 8) (W - δ)) with hrdef
  have hr : 0 < r := lt_min hr₀ (lt_min (by linarith) (by linarith))
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrη : r ≤ η / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hrW : r ≤ W - δ := (min_le_right _ _).trans (min_le_right _ _)
  have hball0 : ∀ x ∈ ball z r, α < x 0 ∧ x 0 < α + η / 2 := by
    intro x hx
    have h := (hcoord x z 0).trans_lt (mem_ball.mp hx)
    rw [hz0, abs_lt] at h
    constructor <;> linarith [h.1, h.2]
  have hJball : ∀ x ∈ ball z r, x ∈ J → x 1 = -W := by
    rintro x hxb ⟨w, hw, rfl⟩
    by_cases hwT : w ∈ segment ℝ pL pR
    · exact (hr₀sub (ball_subset_ball hrr₀ hxb) ⟨w, hwT, (hE₁T' w hwT).symm⟩).elim
    · obtain ⟨hfix, hside⟩ := hE₁fr w hw hwT
      rw [hfix] at hxb ⊢
      obtain ⟨b1, b2⟩ := hball0 w hxb
      rcases hside with h | h | h
      · linarith
      · linarith
      · exact h
  have hlow : ∀ x ∈ ball z r, x 1 < -W → x ∉ inside J := fun x _ hx hin => by
    have := (hinQ x hin).2.2.1
    linarith
  have hline : ∀ x ∈ ball z r, x 1 = -W → x ∈ J := by
    intro x hxb hx1
    obtain ⟨b1, b2⟩ := hball0 x hxb
    have hxL : x ∈ frontier (planeRect α β (-W) δ) :=
      (hfrL x).mpr ⟨⟨b1.le, by linarith, hx1.ge, by linarith⟩, Or.inr (Or.inr (Or.inl hx1))⟩
    have hxT : x ∉ segment ℝ pL pR := fun h => by
      have := ((hTmem x).mp h).2.2
      linarith
    exact ⟨x, hxL, (hE₁fr x hxL hxT).1⟩
  have hzJ : z ∈ J := hline z (mem_ball_self hr) hz1
  obtain ⟨y, hyb, hyin⟩ : (ball z r ∩ inside J).Nonempty := by
    have hzfr : z ∈ frontier (inside J) := by rw [hsep.frontier_inside]; exact hzJ
    exact mem_closure_iff.mp (frontier_subset_closure hzfr) (ball z r) isOpen_ball
      (mem_ball_self hr)
  have hy1 : -W < y 1 := by
    rcases lt_trichotomy (y 1) (-W) with h | h | h
    · exact (hlow y hyb h hyin).elim
    · exact (hyin.1 (hline y hyb h)).elim
    · exact h
  have hUin : ball z r ∩ {x : Plane | -W < x 1} ⊆ inside J := by
    refine hconn _ ((convex_ball z r).inter (Plane.convex_coord_gt 1 (-W))).isPreconnected
      ?_ ⟨y, ⟨hyb, hy1⟩, hyin⟩
    intro x hx hxJ
    have h1 := hJball x hx.1 hxJ
    have h2 : -W < x 1 := hx.2
    linarith
  set q₃ : Plane := Plane.mk (α + η / 4) (-W + r / 2) with hq₃
  have hq₃0 : q₃ 0 = α + η / 4 := by simp [hq₃]
  have hq₃1 : q₃ 1 = -W + r / 2 := by simp [hq₃]
  have hq₃in : q₃ ∈ inside J := by
    refine hUin ⟨?_, ?_⟩
    · rw [mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
        hq₃0, hz0, hq₃1, hz1, sub_self, abs_zero]
      rw [show -W + r / 2 - -W = r / 2 by ring, abs_of_pos (by linarith),
        show (0 : ℝ) ^ 2 + (r / 2) ^ 2 = (r / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      linarith
    · change -W < q₃ 1
      rw [hq₃1]
      linarith
  set q' : Plane := Plane.mk (α + η / 4) (-δ) with hq'
  have hq'0 : q' 0 = α + η / 4 := by simp [hq']
  have hq'1 : q' 1 = -δ := by simp [hq']
  have hr2 : -W + r / 2 ≤ -δ := by linarith
  have hSin : segment ℝ q₃ q' ⊆ inside J := by
    refine hconn _ (convex_segment q₃ q').isPreconnected ?_
      ⟨q₃, left_mem_segment ℝ q₃ q', hq₃in⟩
    intro x hx hxJ
    have hx' : x ∈ segment ℝ (Plane.mk (α + η / 4) (-W + r / 2))
        (Plane.mk (α + η / 4) (-δ)) := hx
    obtain ⟨x0, x1a, x1b⟩ := mem_segment_vertical hr2 hx'
    obtain ⟨w, hw, hwx⟩ := hxJ
    by_cases hwT : w ∈ segment ℝ pL pR
    · rw [hE₁T' w hwT] at hwx
      obtain ⟨a1, a2, a3⟩ := (hTmem w).mp hwT
      by_cases hmid : α + η < w 0 ∧ w 0 < β - η
      · have := hFcol w (hTK w hwT) hmid.1 hmid.2
        rw [hwx, x0] at this
        linarith
      · have hFw : F w = w := hFid w (hTK w hwT) (by
          by_contra hc
          push Not at hc
          exact hmid ⟨hc.1, hc.2⟩)
        rw [hFw] at hwx
        rw [← hwx] at x1b
        linarith
    · obtain ⟨hfix, hside⟩ := hE₁fr w hw hwT
      rw [hfix] at hwx
      rw [← hwx] at x0 x1a
      rcases hside with h | h | h
      · linarith
      · linarith
      · linarith
  have hq'in : q' ∈ inside J := hSin (right_mem_segment ℝ q₃ q')
  have hq'B : q' ∈ openSegment ℝ qL qR :=
    (mem_openSegment_horizontal hab).mpr ⟨by rw [hq'0]; linarith, by rw [hq'0]; linarith, hq'1⟩
  have hFq' : F q' = q' := hFid q' ⟨by rw [hq'0]; linarith, by rw [hq'0]; linarith,
    by rw [hq'1], by rw [hq'1]; linarith⟩ (Or.inl (by rw [hq'0]; linarith))
  have hB'J : F '' openSegment ℝ qL qR ⊆ inside J := by
    refine hconn _ ((convex_openSegment qL qR).isPreconnected.image F F.continuous.continuousOn)
      ?_ ⟨q', ⟨q', hq'B, hFq'⟩, hq'in⟩
    rintro _ ⟨x, hx, rfl⟩ ⟨w, hw, hwe⟩
    obtain ⟨a1, a2, a3⟩ := (mem_openSegment_horizontal hab).mp hx
    by_cases hwT : w ∈ segment ℝ pL pR
    · rw [hE₁T' w hwT] at hwe
      have hwx := F.injective hwe
      rw [hwx] at hwT
      have := ((hTmem x).mp hwT).2.2
      linarith
    · obtain ⟨hfix, hside⟩ := hE₁fr w hw hwT
      rw [hfix] at hwe
      have hin := hFQ x (hBK x (openSegment_subset_segment ℝ qL qR hx)) a1 a2
      rw [← hwe] at hin
      rcases hside with h | h | h
      · linarith [hin.1]
      · linarith [hin.2.1]
      · linarith [hin.2.2.1]
  let G : Plane ≃ₜ Plane := F.trans E₁.symm
  have hGapp : ∀ x, G x = E₁.symm (F x) := fun _ => rfl
  have hE₁qL : E₁ qL = qL := hE₁fix fun h => by linarith [h.1, hqL0]
  have hE₁qR : E₁ qR = qR := hE₁fix fun h => by linarith [h.2.1, hqR0]
  have hGqL : G qL = qL := by rw [hGapp, hFqL, E₁.symm_apply_eq, hE₁qL]
  have hGqR : G qR = qR := by rw [hGapp, hFqR, E₁.symm_apply_eq, hE₁qR]
  have hGB : IsArcBetween (G '' segment ℝ qL qR) qL qR := by
    have := isArcBetween_image G hB
    rwa [hGqL, hGqR] at this
  have hBC : segment ℝ qL qR \ {qL, qR} ⊆ inside (frontier (planeRect α β (-W) δ)) := by
    rintro x ⟨hx, hne⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    obtain ⟨h1, h2⟩ := hBend x hx hne.1 hne.2
    have h3 := ((hBmem x).mp hx).2.2
    rw [hLin]
    exact ⟨h1, h2, by linarith, by linarith⟩
  have hGBC : G '' segment ℝ qL qR \ {qL, qR} ⊆ inside (frontier (planeRect α β (-W) δ)) := by
    rintro _ ⟨⟨x, hx, rfl⟩, hne⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    have hx1 : x ≠ qL := fun h => hne.1 (by rw [h, hGqL])
    have hx2 : x ≠ qR := fun h => hne.2 (by rw [h, hGqR])
    obtain ⟨h1, h2⟩ := hBend x hx hx1 hx2
    have hxo : x ∈ openSegment ℝ qL qR :=
      (mem_openSegment_horizontal hab).mpr ⟨h1, h2, ((hBmem x).mp hx).2.2⟩
    have hFxin : F x ∈ inside J := hB'J ⟨x, hxo, rfl⟩
    rw [hinJ] at hFxin
    obtain ⟨w, hw, hwe⟩ := hFxin
    rw [hLin, hGapp, ← hwe, E₁.symm_apply_apply]
    exact hw
  let f₂ : ArcHomeo (segment ℝ qL qR) (G '' segment ℝ qL qR) qL qR qL qR :=
    { toFun := G
      invFun := G.symm
      continuousOn_toFun := G.continuous.continuousOn
      continuousOn_invFun := G.symm.continuous.continuousOn
      leftInvOn := fun x _ => G.symm_apply_apply x
      rightInvOn := fun y _ => G.apply_symm_apply y
      image_eq := rfl
      map_left := hGqL
      map_right := hGqR }
  obtain ⟨D₀, hD₀B, hD₀fix, -⟩ := exists_homeomorph_extending_crosscut hLJ hB hGB hqLL hqRL
    hBC hGBC f₂
  rw [hLin] at hD₀fix
  have hfront : EqOn G D₀ (frontier (planeRect α β (-δ) δ)) := by
    intro x hx
    obtain ⟨⟨h1, h2, h3, h4⟩, h⟩ := (mem_frontier_planeRect hab hδ').mp hx
    rcases h with h | h | h | h
    · have hFx := hFid x ⟨h1, h2, h3, h4⟩ (Or.inl (by rw [h]; linarith))
      have hEx : E₁ x = x := hE₁fix fun hh => by linarith [hh.1]
      have hDx : D₀ x = x := hD₀fix fun hh => by linarith [hh.1]
      rw [hGapp, hFx, hDx, E₁.symm_apply_eq, hEx]
    · have hFx := hFid x ⟨h1, h2, h3, h4⟩ (Or.inr (by rw [h]; linarith))
      have hEx : E₁ x = x := hE₁fix fun hh => by linarith [hh.2.1]
      have hDx : D₀ x = x := hD₀fix fun hh => by linarith [hh.2.1]
      rw [hGapp, hFx, hDx, E₁.symm_apply_eq, hEx]
    · exact (hD₀B ((hBmem x).mpr ⟨h1, h2, h⟩)).symm
    · have hxT := (hTmem x).mpr ⟨h1, h2, h⟩
      have hDx : D₀ x = x := hD₀fix fun hh => by linarith [hh.2.2.2]
      rw [hGapp, hDx, E₁.symm_apply_eq, hE₁T' x hxT]
  have himage : G '' planeRect α β (-δ) δ = D₀ '' planeRect α β (-δ) δ := by
    rw [image_planeRect_eq_closure_inside G hab hδ', image_planeRect_eq_closure_inside D₀ hab hδ',
      hfront.image_eq]
  obtain ⟨D, hDG, hDD₀⟩ :=
    Homeomorph.exists_pasting_of_image_eq G D₀ (isClosed_planeRect α β (-δ) δ) himage hfront
  refine ⟨D.trans E₁, fun x hx => ?_, fun x hx => ?_⟩
  · change E₁ (D x) = F x
    rw [hDG hx, hGapp, E₁.apply_symm_apply]
  · change E₁ (D x) = x
    have hxK : x ∉ interior (planeRect α β (-δ) δ) := by
      rw [interior_planeRect hab hδ']
      intro hh
      exact hx ⟨hh.1, hh.2.1, by linarith [hh.2.2.1], by linarith [hh.2.2.2]⟩
    have hxL : x ∉ planeOpenRect α β (-W) δ := fun hh =>
      hx ⟨hh.1, hh.2.1, hh.2.2.1, by linarith [hh.2.2.2]⟩
    rw [hDD₀ hxK, hD₀fix hxL]
    exact hE₁fix hx

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/StripExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SmoothedRampPath.lean ======
section


open Set Metric Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def smoothRamp (ε r : ℝ) : ℝ := (r + Real.smoothAbs ε r) / 2

theorem contDiff_smoothRamp (ε : ℝ) : ContDiff ℝ ∞ (smoothRamp ε) :=
  (contDiff_id.add (Real.smoothAbs.contDiff ε)).div_const 2

theorem hasDerivAt_smoothRamp (ε r : ℝ) :
    HasDerivAt (smoothRamp ε) (1 - Real.smoothTransition ((ε - r) / (2 * ε))) r := by
  have h := ((hasDerivAt_id' r).add (Real.smoothAbs.hasDerivAt ε r)).div_const 2
  have heq : (1 + (1 - 2 * Real.smoothTransition ((ε - r) / (2 * ε)))) / 2 =
      1 - Real.smoothTransition ((ε - r) / (2 * ε)) := by ring
  rw [heq] at h
  exact h

theorem smoothRamp_of_le {ε r : ℝ} (hε : 0 < ε) (hr : r ≤ -ε) : smoothRamp ε r = 0 := by
  rw [smoothRamp, Real.smoothAbs.eq_neg_of_le hε hr]
  ring

theorem smoothRamp_of_ge {ε r : ℝ} (hε : 0 < ε) (hr : ε ≤ r) : smoothRamp ε r = r := by
  rw [smoothRamp, Real.smoothAbs.eq_self_of_le hε hr]
  ring

theorem abs_smoothRamp_sub_max_le {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    |smoothRamp ε r - max r 0| ≤ ε := by
  have h := Real.smoothAbs.sub_abs_mem_Icc hε r
  have hmax : max r 0 = (r + |r|) / 2 := by
    rcases le_total 0 r with h0 | h0
    · rw [max_eq_left h0, abs_of_nonneg h0]
      ring
    · rw [max_eq_right h0, abs_of_nonpos h0]
      ring
  rw [smoothRamp, hmax, abs_le]
  constructor <;> linarith [h.1, h.2]

theorem smoothRamp_sub_le {ε s t : ℝ} (hst : s ≤ t) :
    0 ≤ smoothRamp ε t - smoothRamp ε s ∧ smoothRamp ε t - smoothRamp ε s ≤ t - s := by
  have hd : ∀ r, HasDerivAt (smoothRamp ε) (1 - Real.smoothTransition ((ε - r) / (2 * ε))) r :=
    hasDerivAt_smoothRamp ε
  have hmono : Monotone (smoothRamp ε) := by
    apply monotone_of_hasDerivAt_nonneg hd
    intro r
    simp only [Pi.zero_apply]
    linarith [Real.smoothTransition.le_one ((ε - r) / (2 * ε))]
  have hlip : Monotone (fun r => r - smoothRamp ε r) := by
    apply monotone_of_hasDerivAt_nonneg (fun r => (hasDerivAt_id r).sub (hd r))
    intro r
    simp only [Pi.zero_apply]
    linarith [Real.smoothTransition.nonneg ((ε - r) / (2 * ε))]
  exact ⟨sub_nonneg.mpr (hmono hst), by linarith [hlip hst]⟩

noncomputable def rampPath (φ : ℝ → ℝ) (P : E) (T : ℕ → ℝ) (w₀ : E) (d : ℕ → E) (m : ℕ)
    (t : ℝ) : E :=
  P + (t - T 0) • w₀ + ∑ k ∈ Finset.range (m + 1), φ (t - T k) • d k

theorem rampPath_sub (φ : ℝ → ℝ) (P : E) (T : ℕ → ℝ) (w₀ : E) (d : ℕ → E) (m : ℕ) (s t : ℝ) :
    rampPath φ P T w₀ d m t - rampPath φ P T w₀ d m s =
      (t - s) • w₀ + ∑ k ∈ Finset.range (m + 1), (φ (t - T k) - φ (s - T k)) • d k := by
  simp only [rampPath, sub_smul, Finset.sum_sub_distrib]
  abel

theorem contDiff_rampPath_smoothRamp (ε : ℝ) (P : E) (T : ℕ → ℝ) (w₀ : E) (d : ℕ → E)
    (m : ℕ) : ContDiff ℝ ∞ (rampPath (smoothRamp ε) P T w₀ d m) := by
  unfold rampPath
  refine (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)).add ?_
  exact ContDiff.sum fun k _ =>
    ((contDiff_smoothRamp ε).comp (contDiff_id.sub contDiff_const)).smul contDiff_const

theorem hasDerivAt_rampPath_smoothRamp (ε : ℝ) (P : E) (T : ℕ → ℝ) (w₀ : E) (d : ℕ → E)
    (m : ℕ) (t : ℝ) :
    HasDerivAt (rampPath (smoothRamp ε) P T w₀ d m)
      (w₀ + ∑ k ∈ Finset.range (m + 1),
        (1 - Real.smoothTransition ((ε - (t - T k)) / (2 * ε))) • d k) t := by
  unfold rampPath
  have h1 : HasDerivAt (fun t : ℝ => P + (t - T 0) • w₀) w₀ t := by
    have := ((hasDerivAt_id t).sub_const (T 0)).smul_const w₀
    simpa using this.const_add P
  have h2 : HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (m + 1), smoothRamp ε (t - T k) • d k)
      (∑ k ∈ Finset.range (m + 1),
        (1 - Real.smoothTransition ((ε - (t - T k)) / (2 * ε))) • d k) t := by
    apply HasDerivAt.fun_sum
    intro k _
    have hk := (hasDerivAt_smoothRamp ε (t - T k)).comp t ((hasDerivAt_id t).sub_const (T k))
    simpa using hk.smul_const (d k)
  exact h1.add h2

theorem norm_rampPath_smoothRamp_sub_le {ε : ℝ} (hε : 0 < ε) (P : E) (T : ℕ → ℝ) (w₀ : E)
    (d : ℕ → E) (m : ℕ) (t : ℝ) :
    ‖rampPath (smoothRamp ε) P T w₀ d m t - rampPath (fun r => max r 0) P T w₀ d m t‖ ≤
      ε * ∑ k ∈ Finset.range (m + 1), ‖d k‖ := by
  have heq : rampPath (smoothRamp ε) P T w₀ d m t - rampPath (fun r => max r 0) P T w₀ d m t =
      ∑ k ∈ Finset.range (m + 1), (smoothRamp ε (t - T k) - max (t - T k) 0) • d k := by
    simp only [rampPath, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [heq, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_smoothRamp_sub_max_le hε _) (norm_nonneg _)

theorem rampPath_eq_of_forall {φ ψ : ℝ → ℝ} (P : E) (T : ℕ → ℝ) (w₀ : E) (d : ℕ → E) (m : ℕ)
    {t : ℝ} (h : ∀ k ≤ m, φ (t - T k) = ψ (t - T k)) :
    rampPath φ P T w₀ d m t = rampPath ψ P T w₀ d m t := by
  unfold rampPath
  congr 1
  exact Finset.sum_congr rfl fun k hk => by
    rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

theorem rampPath_smoothRamp_eq {ε : ℝ} (hε : 0 < ε) (P : E) (T : ℕ → ℝ) (w₀ : E) (d : ℕ → E)
    (m : ℕ) {t : ℝ} (h : ∀ k ≤ m, ε ≤ |t - T k|) :
    rampPath (smoothRamp ε) P T w₀ d m t = rampPath (fun r => max r 0) P T w₀ d m t := by
  apply rampPath_eq_of_forall
  intro k hk
  rcases le_abs'.mp (h k hk) with hle | hge
  · rw [smoothRamp_of_le hε hle, max_eq_right (by linarith)]
  · rw [smoothRamp_of_ge hε hge, max_eq_left (by linarith)]

theorem velocity_combination_ne_zero {w₀ : E} {d : ℕ → E} {m : ℕ}
    (hcomb : ∀ K ≤ m, ∀ μ ∈ Icc (0 : ℝ) 1,
      w₀ + ∑ k ∈ Finset.range K, d k + μ • d K ≠ 0)
    (lam : ℕ → ℝ) (hlam : ∀ k ≤ m, lam k ∈ Icc (0 : ℝ) 1) (K : ℕ)
    (hlow : ∀ k < K, k ≤ m → lam k = 1) (hhigh : ∀ k, K < k → k ≤ m → lam k = 0) :
    w₀ + ∑ k ∈ Finset.range (m + 1), lam k • d k ≠ 0 := by
  rcases le_or_gt K m with hKm | hKm
  · have hsplit : ∑ k ∈ Finset.range (m + 1), lam k • d k =
        ∑ k ∈ Finset.range K, d k + lam K • d K := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : K ≤ m + 1),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : K < m + 1)]
      have h1 : ∑ k ∈ Finset.range K, lam k • d k = ∑ k ∈ Finset.range K, d k :=
        Finset.sum_congr rfl fun k hk => by
          rw [hlow k (Finset.mem_range.mp hk) (by have := Finset.mem_range.mp hk; omega),
            one_smul]
      have h2 : ∑ k ∈ Finset.Ico (K + 1) (m + 1), lam k • d k = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have := Finset.mem_Ico.mp hk
          rw [hhigh k (by omega) (by omega), zero_smul]
      rw [h1, h2, add_zero]
    rw [hsplit, ← add_assoc]
    exact hcomb K hKm (lam K) (hlam K hKm)
  · have hall : ∑ k ∈ Finset.range (m + 1), lam k • d k = ∑ k ∈ Finset.range (m + 1), d k :=
      Finset.sum_congr rfl fun k hk => by
        rw [hlow k (by have := Finset.mem_range.mp hk; omega)
          (by have := Finset.mem_range.mp hk; omega), one_smul]
    rw [hall, Finset.sum_range_succ, ← add_assoc]
    have := hcomb m le_rfl 1 ⟨zero_le_one, le_rfl⟩
    rwa [one_smul] at this

theorem exists_breakIndex {T : ℕ → ℝ} {g : ℝ} (hg : 0 < g) (hgap : ∀ j, g ≤ T (j + 1) - T j)
    (c : ℝ) : ∃ K : ℕ, (∀ k < K, T k ≤ c) ∧ c < T K := by
  classical
  have hlin : ∀ k, T 0 + k * g ≤ T k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hgap k
      push_cast
      linarith
  have hex : ∃ k, c < T k := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((c - T 0) / g)
    refine ⟨k, ?_⟩
    have := hlin k
    have hk' : c - T 0 < k * g := by rwa [div_lt_iff₀ hg] at hk
    linarith
  refine ⟨Nat.find hex, fun k hk => ?_, Nat.find_spec hex⟩
  exact not_lt.mp (Nat.find_min hex hk)

theorem rampPath_smoothRamp_ne_of_lt {ε g : ℝ} (hε : 0 < ε) {P : E} {T : ℕ → ℝ} {w₀ : E}
    {d : ℕ → E} {m : ℕ} (hg : 0 < g) (hgap : ∀ j, g ≤ T (j + 1) - T j)
    (hcomb : ∀ K ≤ m, ∀ μ ∈ Icc (0 : ℝ) 1,
      w₀ + ∑ k ∈ Finset.range K, d k + μ • d K ≠ 0)
    {s t : ℝ} (hst : s < t) (hshort : t - s + 2 * ε < g) :
    rampPath (smoothRamp ε) P T w₀ d m s ≠ rampPath (smoothRamp ε) P T w₀ d m t := by
  intro heq
  have hts : 0 < t - s := sub_pos.mpr hst
  let lam : ℕ → ℝ := fun k => (smoothRamp ε (t - T k) - smoothRamp ε (s - T k)) / (t - s)
  have hlam : ∀ k, lam k ∈ Icc (0 : ℝ) 1 := by
    intro k
    obtain ⟨h0, h1⟩ := smoothRamp_sub_le (ε := ε) (by linarith : s - T k ≤ t - T k)
    refine ⟨div_nonneg h0 hts.le, (div_le_one hts).mpr (by linarith)⟩
  have hstrict : StrictMono T := strictMono_nat_of_lt_succ fun j => by
    have := hgap j
    linarith
  obtain ⟨K, hKlow, hKc⟩ := exists_breakIndex hg hgap (s - ε)
  have hlow : ∀ k < K, k ≤ m → lam k = 1 := by
    intro k hk _
    have hTk := hKlow k hk
    change (smoothRamp ε (t - T k) - smoothRamp ε (s - T k)) / (t - s) = 1
    rw [smoothRamp_of_ge hε (by linarith), smoothRamp_of_ge hε (by linarith)]
    field_simp
    ring
  have hhigh : ∀ k, K < k → k ≤ m → lam k = 0 := by
    intro k hk _
    have hTk : T K + g ≤ T k := by
      have h1 := hgap K
      have h2 : T (K + 1) ≤ T k := hstrict.monotone (by omega)
      linarith
    change (smoothRamp ε (t - T k) - smoothRamp ε (s - T k)) / (t - s) = 0
    rw [smoothRamp_of_le hε (by linarith), smoothRamp_of_le hε (by linarith)]
    simp
  have hne := velocity_combination_ne_zero hcomb lam (fun k _ => hlam k) K hlow hhigh
  apply hne
  have hdiff := rampPath_sub (smoothRamp ε) P T w₀ d m s t
  rw [heq, sub_self] at hdiff
  have hsum : ∑ k ∈ Finset.range (m + 1), (smoothRamp ε (t - T k) - smoothRamp ε (s - T k)) • d k
      = (t - s) • ∑ k ∈ Finset.range (m + 1), lam k • d k := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul]
    congr 1
    change _ = (t - s) * ((smoothRamp ε (t - T k) - smoothRamp ε (s - T k)) / (t - s))
    field_simp
  rw [hsum, ← smul_add] at hdiff
  exact (smul_eq_zero.mp hdiff.symm).resolve_left hts.ne'

theorem deriv_rampPath_smoothRamp_ne_zero {ε g : ℝ} (hε : 0 < ε) {T : ℕ → ℝ} {w₀ : E}
    {d : ℕ → E} {m : ℕ} (hg : 0 < g) (hgap : ∀ j, g ≤ T (j + 1) - T j) (h2ε : 2 * ε < g)
    (hcomb : ∀ K ≤ m, ∀ μ ∈ Icc (0 : ℝ) 1,
      w₀ + ∑ k ∈ Finset.range K, d k + μ • d K ≠ 0) (t : ℝ) :
    w₀ + ∑ k ∈ Finset.range (m + 1),
      (1 - Real.smoothTransition ((ε - (t - T k)) / (2 * ε))) • d k ≠ 0 := by
  have hstrict : StrictMono T := strictMono_nat_of_lt_succ fun j => by
    have := hgap j
    linarith
  obtain ⟨K, hKlow, hKc⟩ := exists_breakIndex hg hgap (t - ε)
  refine velocity_combination_ne_zero hcomb _ (fun k _ =>
    ⟨by linarith [Real.smoothTransition.le_one ((ε - (t - T k)) / (2 * ε))],
      by linarith [Real.smoothTransition.nonneg ((ε - (t - T k)) / (2 * ε))]⟩) K ?_ ?_
  · intro k hk _
    have hTk := hKlow k hk
    have : (ε - (t - T k)) / (2 * ε) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [Real.smoothTransition.zero_of_nonpos this, sub_zero]
  · intro k hk _
    have hTk : T K + g ≤ T k := by
      have h1 := hgap K
      have h2 : T (K + 1) ≤ T k := hstrict.monotone (by omega)
      linarith
    have : 1 ≤ (ε - (t - T k)) / (2 * ε) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    rw [Real.smoothTransition.one_of_one_le this, sub_self]

omit [NormedSpace ℝ E] in
theorem exists_pos_le_norm_sub_of_injOn {p : ℝ → E} {a b η : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hinj : InjOn p (Icc a b)) (hη : 0 < η) :
    ∃ κ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s + η ≤ t → κ ≤ ‖p t - p s‖ := by
  let K : Set (ℝ × ℝ) := (Icc a b ×ˢ Icc a b) ∩ {q | q.1 + η ≤ q.2}
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_fst.add continuous_const) continuous_snd)
  have hcont : ContinuousOn (fun q : ℝ × ℝ => ‖p q.2 - p q.1‖) K := by
    refine ((hp.comp continuousOn_snd ?_).sub (hp.comp continuousOn_fst ?_)).norm
    · exact fun q hq => hq.1.2
    · exact fun q hq => hq.1.1
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, fun s hs t ht hst => ?_⟩
    have : (s, t) ∈ K := ⟨⟨hs, ht⟩, hst⟩
    rw [hKe] at this
    exact this.elim
  obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hKne hcont
  refine ⟨‖p q.2 - p q.1‖, ?_, fun s hs t ht hst =>
    isMinOn_iff.mp hmin (s, t) ⟨⟨hs, ht⟩, hst⟩⟩
  refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h => ?_)
  have := hinj hq.1.2 hq.1.1 h
  have h2 := hq.2
  simp only [mem_ofPred_eq] at h2
  rw [this] at h2
  linarith

omit [NormedSpace ℝ E] in
theorem injOn_of_near_injOn {p γ : ℝ → E} {a b η κ : ℝ}
    (hκ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s + η ≤ t → κ ≤ ‖p t - p s‖)
    (hclose : ∀ t ∈ Icc a b, ‖γ t - p t‖ < κ / 2)
    (hloc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → t < s + η → γ s ≠ γ t) :
    InjOn γ (Icc a b) := by
  have hkey : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → γ s ≠ γ t := by
    intro s hs t ht hst heq
    rcases lt_or_ge t (s + η) with hshort | hlong
    · exact hloc s hs t ht hst hshort heq
    · have h1 := hκ s hs t ht hlong
      have h2 := hclose s hs
      have h3 := hclose t ht
      have htri : ‖p t - p s‖ ≤ ‖γ t - p t‖ + ‖γ s - p s‖ := by
        have : p t - p s = -(γ t - p t) + (γ s - p s) + (γ t - γ s) := by abel
        rw [this, heq, sub_self, add_zero]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      linarith
  intro s hs t ht heq
  rcases lt_trichotomy s t with hlt | hst | hgt
  · exact (hkey s hs t ht hlt heq).elim
  · exact hst
  · exact (hkey t ht s hs hgt heq.symm).elim

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SmoothedRampPath.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/PlanarSmoothCore.lean ======
section


open Set Metric Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies (Plane)
open DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem rampPath_max_eq_partial {T : ℕ → ℝ} (hT : Monotone T) (P w₀ : E) (d : ℕ → E)
    {M k : ℕ} (hkM : k ≤ M) {t : ℝ} (hkt : T k ≤ t) (htk : k < M → t ≤ T (k + 1)) :
    rampPath (fun r => max r 0) P T w₀ d M t =
      P + (t - T 0) • w₀ + ∑ j ∈ Finset.range (k + 1), (t - T j) • d j := by
  unfold rampPath
  congr 1
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ M + 1)]
  have h1 : ∑ j ∈ Finset.range (k + 1), max (t - T j) 0 • d j =
      ∑ j ∈ Finset.range (k + 1), (t - T j) • d j :=
    Finset.sum_congr rfl fun j hj => by
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [max_eq_left (by linarith [hT hj'])]
  have h2 : ∑ j ∈ Finset.Ico (k + 1) (M + 1), max (t - T j) 0 • d j = 0 :=
    Finset.sum_eq_zero fun j hj => by
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      have hTj : T (k + 1) ≤ T j := hT hj1
      rw [max_eq_right (by linarith [htk (by omega)]), zero_smul]
  rw [h1, h2, add_zero]

theorem rampPath_partial_telescope (P : E) (T : ℕ → ℝ) (W : ℕ → E) (t : ℝ) (k : ℕ) :
    P + (t - T 0) • W 0 + ∑ j ∈ Finset.range (k + 1), (t - T j) • (W (j + 1) - W j) =
      (P + ∑ j ∈ Finset.range k, (T (j + 1) - T j) • W (j + 1)) + (t - T k) • W (k + 1) := by
  induction k with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty, add_zero, smul_sub]
    abel
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ]
    simp only [smul_sub, sub_smul]
    abel

omit [NormedSpace ℝ E] in
theorem sum_range_telescope (W : ℕ → E) (K : ℕ) :
    W 0 + ∑ k ∈ Finset.range K, (W (k + 1) - W k) = W K := by
  rw [Finset.sum_range_sub]
  abel

theorem combination_ne_zero_of_det_ne_zero {x y : Plane} (hxy : Schoenflies.Plane.det x y ≠ 0)
    (μ : ℝ) : (1 - μ) • x + μ • y ≠ 0 := by
  intro h
  have h1 : Schoenflies.Plane.det x ((1 - μ) • x + μ • y) = 0 := by
    rw [h]
    simp [Schoenflies.Plane.det]
  rw [Schoenflies.Plane.det_add_right, Schoenflies.Plane.det_smul_right,
    Schoenflies.Plane.det_smul_right, Schoenflies.Plane.det_self, mul_zero, zero_add] at h1
  have hμ : μ = 0 := (mul_eq_zero.mp h1).resolve_right hxy
  rw [hμ, sub_zero, one_smul, zero_smul, add_zero] at h
  rw [h] at hxy
  simp [Schoenflies.Plane.det] at hxy

theorem isOpen_planeOpenRect (a b c d : ℝ) : IsOpen (planeOpenRect a b c d) :=
  (Schoenflies.Plane.isOpen_coord_gt 0 a).inter ((Schoenflies.Plane.isOpen_coord_lt 0 b).inter
    ((Schoenflies.Plane.isOpen_coord_gt 1 c).inter (Schoenflies.Plane.isOpen_coord_lt 1 d)))

theorem convex_planeOpenRect (a b c d : ℝ) : Convex ℝ (planeOpenRect a b c d) :=
  (Schoenflies.Plane.convex_coord_gt 0 a).inter ((Schoenflies.Plane.convex_coord_lt 0 b).inter
    ((Schoenflies.Plane.convex_coord_gt 1 c).inter (Schoenflies.Plane.convex_coord_lt 1 d)))

theorem mem_planeRect_core {α β W t : ℝ} (hW : 0 < W) (ht : t ∈ Icc α β) :
    Plane.mk t 0 ∈ planeRect α β (-W) W := by
  have h0 : (Plane.mk t 0) 0 = t := by simp
  have h1 : (Plane.mk t 0) 1 = 0 := by simp
  exact ⟨by rw [h0]; exact ht.1, by rw [h0]; exact ht.2, by rw [h1]; linarith,
    by rw [h1]; linarith⟩

theorem exists_core_polyArc {e : Plane → Plane} {α β W τa τb ρ : ℝ}
    (hW : 0 < W) (hρ : 0 < ρ) (hαa : α ≤ τa - 2 * ρ) (hab : τa + 2 * ρ < τb - 2 * ρ)
    (hbβ : τb + 2 * ρ ≤ β)
    (hcont : ContinuousOn e (planeRect α β (-W) W)) (hinj : InjOn e (planeRect α β (-W) W))
    {va vb : Plane}
    (hea : ∀ t, |t - τa| < 2 * ρ → e (Plane.mk t 0) = e (Plane.mk τa 0) + (t - τa) • va)
    (heb : ∀ t, |t - τb| < 2 * ρ → e (Plane.mk t 0) = e (Plane.mk τb 0) + (t - τb) • vb) :
    ∃ (m : ℕ) (B : Schoenflies.PolyArc m),
      B.vertex 0 = e (Plane.mk τa 0) ∧ B.vertex (m + 1) = e (Plane.mk τb 0) ∧
      (∃ c : ℝ, 0 < c ∧ B.vertex 1 - B.vertex 0 = c • va) ∧
      (∃ c : ℝ, 0 < c ∧ B.vertex (m + 1) - B.vertex m = c • vb) ∧
      B.carrier ⊆ e '' planeOpenRect (τa - ρ) (τb + ρ) (-W) W ∧
      ∀ t ∈ Icc α β, (t < τa ∨ τb < t) → e (Plane.mk t 0) ∉ B.carrier := by
  classical
  set R := planeRect α β (-W) W with hR
  have hcore : ∀ t ∈ Icc α β, Plane.mk t 0 ∈ R := fun t ht => mem_planeRect_core hW ht
  have hopenR : ∀ a b : ℝ, α ≤ a → b ≤ β → planeOpenRect a b (-W) W ⊆ R := by
    intro a b ha hb x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2.1.le, hx.2.2.2.le⟩
  set Pa := e (Plane.mk τa 0) with hPa
  set Pb := e (Plane.mk τb 0) with hPb
  have hτa : τa ∈ Icc α β := ⟨by linarith, by linarith⟩
  have hτb : τb ∈ Icc α β := ⟨by linarith, by linarith⟩
  set Ω := e '' planeOpenRect (τa + ρ / 2) (τb - ρ / 2) (-W) W with hΩ
  have hΩsub : planeOpenRect (τa + ρ / 2) (τb - ρ / 2) (-W) W ⊆ R :=
    hopenR _ _ (by linarith) (by linarith)
  have hΩopen : IsOpen Ω := DifferentialGeometry.Topology.invariance_of_domain_isOpen_image
    (isOpen_planeOpenRect _ _ _ _) (hcont.mono hΩsub) (hinj.mono hΩsub)
  have hΩconn : IsPreconnected Ω :=
    (convex_planeOpenRect _ _ _ _).isPreconnected.image e (hcont.mono hΩsub)
  have hmid : ∀ t, τa + ρ / 2 < t → t < τb - ρ / 2 →
      Plane.mk t 0 ∈ planeOpenRect (τa + ρ / 2) (τb - ρ / 2) (-W) W := by
    intro t ht1 ht2
    have h0 : (Plane.mk t 0) 0 = t := by simp
    have h1 : (Plane.mk t 0) 1 = 0 := by simp
    exact ⟨by rw [h0]; exact ht1, by rw [h0]; exact ht2, by rw [h1]; linarith,
      by rw [h1]; linarith⟩
  set a₁ := e (Plane.mk (τa + ρ) 0) with ha₁
  set b₁ := e (Plane.mk (τb - ρ) 0) with hb₁
  have ha₁Ω : a₁ ∈ Ω := ⟨_, hmid _ (by linarith) (by linarith), rfl⟩
  have hb₁Ω : b₁ ∈ Ω := ⟨_, hmid _ (by linarith) (by linarith), rfl⟩
  have hmk_inj : ∀ s t : ℝ, s ∈ Icc α β → t ∈ Icc α β →
      e (Plane.mk s 0) = e (Plane.mk t 0) → s = t := by
    intro s t hs ht h
    have := hinj (hcore s hs) (hcore t ht) h
    have h0 := congrArg (fun x : Plane => x 0) this
    simpa using h0
  have ha₁b₁ : a₁ ≠ b₁ := fun h => by
    have := hmk_inj _ _ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h
    linarith
  obtain ⟨vs, hvs, -, -, hvsΩ, hvsarc⟩ :=
    Schoenflies.exists_simple_poly_of_isPreconnected hΩopen hΩconn ha₁Ω hb₁Ω ha₁b₁
  have ha₁' : a₁ = Pa + ρ • va := by
    rw [ha₁, hea (τa + ρ) (by rw [add_sub_cancel_left, abs_of_pos hρ]; linarith)]
    congr 2
    ring
  have hb₁' : b₁ = Pb + (-ρ) • vb := by
    rw [hb₁, heb (τb - ρ) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hρ]; linarith)]
    congr 2
    ring
  have hsegA : ∀ w ∈ segment ℝ Pa a₁, ∃ t ∈ Icc τa (τa + ρ), w = e (Plane.mk t 0) := by
    intro w hw
    rw [segment_eq_image_lineMap] at hw
    obtain ⟨l, hl, rfl⟩ := hw
    have habs : |τa + l * ρ - τa| < 2 * ρ := by
      rw [add_sub_cancel_left, abs_of_nonneg (by nlinarith [hl.1])]
      nlinarith [hl.2]
    refine ⟨τa + l * ρ, ⟨by nlinarith [hl.1], by nlinarith [hl.2]⟩, ?_⟩
    rw [hea _ habs, AffineMap.lineMap_apply_module', ha₁']
    simp only [add_sub_cancel_left, smul_smul]
    abel
  have hsegB : ∀ w ∈ segment ℝ b₁ Pb, ∃ t ∈ Icc (τb - ρ) τb, w = e (Plane.mk t 0) := by
    intro w hw
    rw [segment_symm, segment_eq_image_lineMap] at hw
    obtain ⟨l, hl, rfl⟩ := hw
    have habs : |τb - l * ρ - τb| < 2 * ρ := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by nlinarith [hl.1])]
      nlinarith [hl.2]
    refine ⟨τb - l * ρ, ⟨by nlinarith [hl.2], by nlinarith [hl.1]⟩, ?_⟩
    rw [heb _ habs, AffineMap.lineMap_apply_module', hb₁']
    simp only [add_sub_cancel_left, smul_smul]
    rw [show τb - l * ρ - τb = l * -ρ by ring]
    abel
  set Z := segment ℝ Pa a₁ ∪ Schoenflies.poly vs ∪ segment ℝ b₁ Pb with hZ
  have hZlist : (⋃ A ∈ [segment ℝ Pa a₁, Schoenflies.poly vs, segment ℝ b₁ Pb], A) = Z := by
    ext x
    simp [hZ, or_assoc]
  have hpolyL : ∀ A ∈ [segment ℝ Pa a₁, Schoenflies.poly vs, segment ℝ b₁ Pb],
      Schoenflies.IsPolygonal A := by
    intro A hA
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
    rcases hA with rfl | rfl | rfl
    · exact Schoenflies.isPolygonal_segment _ _
    · exact ⟨vs, rfl⟩
    · exact Schoenflies.isPolygonal_segment _ _
  have hZconn : IsPreconnected Z := by
    have h1 : IsPreconnected (segment ℝ Pa a₁ ∪ Schoenflies.poly vs) :=
      (convex_segment Pa a₁).isPreconnected.union a₁ (right_mem_segment ℝ Pa a₁)
        hvsarc.left_mem hvsarc.isArc.isConnected.isPreconnected
    exact h1.union b₁ (Or.inr hvsarc.right_mem) (left_mem_segment ℝ b₁ Pb)
      (convex_segment b₁ Pb).isPreconnected
  have hPaPb : Pa ≠ Pb := fun h => by
    have := hmk_inj _ _ hτa hτb h
    linarith
  obtain ⟨ws, -, -, -, hwsZ, hwsarc⟩ := Schoenflies.exists_simple_poly_of_union hpolyL
    (by rw [hZlist]; exact hZconn) hPaPb (by rw [hZlist]; exact Or.inl (Or.inl
      (left_mem_segment ℝ Pa a₁))) (by rw [hZlist]; exact Or.inr (right_mem_segment ℝ b₁ Pb))
  rw [hZlist] at hwsZ
  obtain ⟨n, A₀, hA₀c, hA₀0, hA₀n⟩ := Schoenflies.exists_preArc_of_isArcBetween hwsarc ⟨ws, rfl⟩
  obtain ⟨m, B, hBc, hB0, hBm⟩ := Schoenflies.PreArc.exists_polyArc n A₀
  have hBZ : B.carrier ⊆ Z := by
    rw [hBc, hA₀c]
    exact hwsZ
  have hB0' : B.vertex 0 = Pa := hB0.trans hA₀0
  have hBm' : B.vertex (m + 1) = Pb := hBm.trans hA₀n
  have hPaΩ : Pa ∉ Ω := by
    rintro ⟨x, hx, hxe⟩
    have := hinj (hΩsub hx) (hcore τa hτa) hxe
    have h0 := hx.1
    rw [this] at h0
    simp at h0
    linarith
  have hPbΩ : Pb ∉ Ω := by
    rintro ⟨x, hx, hxe⟩
    have := hinj (hΩsub hx) (hcore τb hτb) hxe
    have h0 := hx.2.1
    rw [this] at h0
    simp at h0
    linarith
  have hPa_B : Pa ∉ Schoenflies.poly vs ∪ segment ℝ b₁ Pb := by
    rintro (h | h)
    · exact hPaΩ (hvsΩ h)
    · obtain ⟨t, ht, hte⟩ := hsegB Pa h
      have := hmk_inj _ _ hτa ⟨by linarith [ht.1], by linarith [ht.2]⟩ hte
      linarith [ht.1]
  have hPb_A : Pb ∉ segment ℝ Pa a₁ ∪ Schoenflies.poly vs := by
    rintro (h | h)
    · obtain ⟨t, ht, hte⟩ := hsegA Pb h
      have := hmk_inj _ _ hτb ⟨by linarith [ht.1], by linarith [ht.2]⟩ hte
      linarith [ht.2]
    · exact hPbΩ (hvsΩ h)
  have hclA : IsClosed (Schoenflies.poly vs ∪ segment ℝ b₁ Pb) :=
    ((Schoenflies.isCompact_poly vs).union (Schoenflies.isCompact_segment b₁ Pb)).isClosed
  have hclB : IsClosed (segment ℝ Pa a₁ ∪ Schoenflies.poly vs) :=
    ((Schoenflies.isCompact_segment Pa a₁).union (Schoenflies.isCompact_poly vs)).isClosed
  obtain ⟨da, hda, hdaA⟩ := Metric.isOpen_iff.mp hclA.isOpen_compl Pa hPa_B
  obtain ⟨db, hdb, hdbB⟩ := Metric.isOpen_iff.mp hclB.isOpen_compl Pb hPb_A
  have hedge : ∀ (i : ℕ) (s : ℝ), i ≤ m → s ∈ Icc (0 : ℝ) 1 →
      B.vertex i + s • (B.vertex (i + 1) - B.vertex i) ∈ B.carrier := by
    intro i s hi hs
    refine Schoenflies.PolyArc.mem_carrier_iff.mpr ⟨i, hi, ?_⟩
    rw [Schoenflies.PolyArc.edge, segment_eq_image_lineMap]
    exact ⟨s, hs, by rw [AffineMap.lineMap_apply_module', add_comm]⟩
  have hfirst : ∃ c : ℝ, 0 < c ∧ B.vertex 1 - B.vertex 0 = c • va := by
    set u := B.vertex 1 - B.vertex 0 with hu
    have hu0 : u ≠ 0 := sub_ne_zero.mpr (Schoenflies.PolyArc.vertex_ne (A := B) (i := 0)).symm
    set s := min (1 / 2) (da / (2 * (‖u‖ + 1))) with hs
    have hs0 : 0 < s := lt_min (by norm_num) (div_pos hda (by positivity))
    have hs1 : s ≤ 1 / 2 := min_le_left _ _
    have hs2 : s ≤ da / (2 * (‖u‖ + 1)) := min_le_right _ _
    have hw : Pa + s • u ∈ B.carrier := by
      have h := hedge 0 s (Nat.zero_le _) ⟨hs0.le, by linarith⟩
      rw [zero_add] at h
      rw [← hB0']
      exact h
    have hwZ := hBZ hw
    have hdist : dist (Pa + s • u) Pa < da := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le]
      calc s * ‖u‖ ≤ da / (2 * (‖u‖ + 1)) * ‖u‖ :=
            mul_le_mul_of_nonneg_right hs2 (norm_nonneg u)
        _ < da := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg u]
    have hwA : Pa + s • u ∈ segment ℝ Pa a₁ := by
      rcases hwZ with (h | h) | h
      · exact h
      · exact absurd (Or.inl h) (hdaA (mem_ball.mpr hdist))
      · exact absurd (Or.inr h) (hdaA (mem_ball.mpr hdist))
    rw [segment_eq_image_lineMap] at hwA
    obtain ⟨l, hl, hle⟩ := hwA
    rw [AffineMap.lineMap_apply_module', ha₁', add_sub_cancel_left, smul_smul] at hle
    have hsu : s • u = (l * ρ) • va := by
      rw [add_comm] at hle
      exact (add_left_cancel hle).symm
    have hl0 : l ≠ 0 := by
      rintro rfl
      rw [zero_mul, zero_smul] at hsu
      exact hu0 ((smul_eq_zero.mp hsu).resolve_left hs0.ne')
    refine ⟨l * ρ / s, div_pos (mul_pos (lt_of_le_of_ne hl.1 (Ne.symm hl0)) hρ) hs0, ?_⟩
    have : u = s⁻¹ • ((l * ρ) • va) := by
      rw [← hsu, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
    rw [this, smul_smul]
    congr 1
    ring
  have hlast : ∃ c : ℝ, 0 < c ∧ B.vertex (m + 1) - B.vertex m = c • vb := by
    set u := B.vertex (m + 1) - B.vertex m with hu
    have hu0 : u ≠ 0 := sub_ne_zero.mpr (Schoenflies.PolyArc.vertex_ne (A := B) (i := m)).symm
    set s := min (1 / 2) (db / (2 * (‖u‖ + 1))) with hs
    have hs0 : 0 < s := lt_min (by norm_num) (div_pos hdb (by positivity))
    have hs1 : s ≤ 1 / 2 := min_le_left _ _
    have hs2 : s ≤ db / (2 * (‖u‖ + 1)) := min_le_right _ _
    have hw := hedge m (1 - s) le_rfl ⟨by linarith, by linarith⟩
    have hweq : B.vertex m + (1 - s) • (B.vertex (m + 1) - B.vertex m) = Pb - s • u := by
      rw [hu, ← hBm']
      simp only [sub_smul, one_smul]
      abel
    rw [hweq] at hw
    have hwZ := hBZ hw
    have hdist : dist (Pb - s • u) Pb < db := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs0.le]
      calc s * ‖u‖ ≤ db / (2 * (‖u‖ + 1)) * ‖u‖ :=
            mul_le_mul_of_nonneg_right hs2 (norm_nonneg u)
        _ < db := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg u]
    have hwB : Pb - s • u ∈ segment ℝ b₁ Pb := by
      rcases hwZ with (h | h) | h
      · exact absurd (Or.inl h) (hdbB (mem_ball.mpr hdist))
      · exact absurd (Or.inr h) (hdbB (mem_ball.mpr hdist))
      · exact h
    rw [segment_symm, segment_eq_image_lineMap] at hwB
    obtain ⟨l, hl, hle⟩ := hwB
    rw [AffineMap.lineMap_apply_module', hb₁', add_sub_cancel_left, smul_smul] at hle
    have hsu : s • u = (l * ρ) • vb := by
      have h1 : (l * -ρ) • vb = -(s • u) := by
        rw [sub_eq_add_neg, add_comm] at hle
        exact add_left_cancel hle
      rw [← neg_neg (s • u), ← h1, ← neg_smul]
      congr 1
      ring
    have hl0 : l ≠ 0 := by
      rintro rfl
      rw [zero_mul, zero_smul] at hsu
      exact hu0 ((smul_eq_zero.mp hsu).resolve_left hs0.ne')
    refine ⟨l * ρ / s, div_pos (mul_pos (lt_of_le_of_ne hl.1 (Ne.symm hl0)) hρ) hs0, ?_⟩
    have : u = s⁻¹ • ((l * ρ) • vb) := by
      rw [← hsu, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
    rw [this, smul_smul]
    congr 1
    ring
  refine ⟨m, B, hB0', hBm', hfirst, hlast, ?_, ?_⟩
  · intro w hw
    rcases hBZ hw with (h | h) | h
    · obtain ⟨t, ht, rfl⟩ := hsegA w h
      exact ⟨_, ⟨by simp; linarith [ht.1], by simp; linarith [ht.2], by simp; linarith,
        by simp; linarith⟩, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := hvsΩ h
      exact ⟨x, ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2.1, hx.2.2.2⟩, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := hsegB w h
      exact ⟨_, ⟨by simp; linarith [ht.1], by simp; linarith [ht.2], by simp; linarith,
        by simp; linarith⟩, rfl⟩
  · intro t ht hout hmem
    rcases hBZ hmem with (h | h) | h
    · obtain ⟨t', ht', hte⟩ := hsegA _ h
      have := hmk_inj _ _ ht ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ hte
      rcases hout with h1 | h1 <;> linarith [ht'.1, ht'.2]
    · obtain ⟨x, hx, hxe⟩ := hvsΩ h
      have := hinj (hΩsub hx) (hcore t ht) hxe
      rw [this] at hx
      have h1 := hx.1
      have h2 := hx.2.1
      simp at h1 h2
      rcases hout with h3 | h3 <;> linarith
    · obtain ⟨t', ht', hte⟩ := hsegB _ h
      have := hmk_inj _ _ ht ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ hte
      rcases hout with h1 | h1 <;> linarith [ht'.1, ht'.2]

theorem exists_index_of_mem_Icc {τa h t : ℝ} (hh : 0 < h) {m : ℕ}
    (ht : t ∈ Icc τa (τa + (m + 1) * h)) :
    ∃ k ≤ m, τa + k * h ≤ t ∧ t ≤ τa + (k + 1) * h := by
  set q := ⌊(t - τa) / h⌋₊ with hq
  have hq0 : 0 ≤ (t - τa) / h := div_nonneg (by linarith [ht.1]) hh.le
  have hqle : (q : ℝ) ≤ (t - τa) / h := Nat.floor_le hq0
  have hqlt : (t - τa) / h < q + 1 := Nat.lt_floor_add_one _
  have hdiv : (t - τa) / h ≤ m + 1 := by
    rw [div_le_iff₀ hh]
    linarith [ht.2]
  by_cases hqm : q ≤ m
  · refine ⟨q, hqm, ?_, ?_⟩
    · have := (le_div_iff₀ hh).mp hqle
      linarith
    · have := (div_lt_iff₀ hh).mp hqlt
      linarith
  · push Not at hqm
    have hqm' : (m : ℝ) + 1 ≤ q := by exact_mod_cast hqm
    refine ⟨m, le_rfl, ?_, by linarith [ht.2]⟩
    have : (m : ℝ) + 1 ≤ (t - τa) / h := hqm'.trans hqle
    have := (le_div_iff₀ hh).mp this
    nlinarith

theorem injOn_mapsTo_polyArc_path {m : ℕ} (B : Schoenflies.PolyArc m) {τa h : ℝ} (hh : 0 < h)
    {p : ℝ → Plane} (hp : ∀ k ≤ m, ∀ t, τa + k * h ≤ t → t ≤ τa + (k + 1) * h →
      p t = B.vertex k + ((t - (τa + k * h)) / h) • (B.vertex (k + 1) - B.vertex k)) :
    InjOn p (Icc τa (τa + (m + 1) * h)) ∧ MapsTo p (Icc τa (τa + (m + 1) * h)) B.carrier := by
  have hedge : ∀ k ≤ m, ∀ t, τa + k * h ≤ t → t ≤ τa + (k + 1) * h →
      p t ∈ segment ℝ (B.vertex k) (B.vertex (k + 1)) := by
    intro k hk t h1 h2
    rw [hp k hk t h1 h2, segment_eq_image_lineMap]
    refine ⟨(t - (τa + k * h)) / h, ⟨div_nonneg (by linarith) hh.le, ?_⟩, ?_⟩
    · rw [div_le_one hh]
      linarith
    · rw [AffineMap.lineMap_apply_module', add_comm]
  refine ⟨?_, fun t ht => ?_⟩
  · have hkey : ∀ s ∈ Icc τa (τa + (m + 1) * h), ∀ t ∈ Icc τa (τa + (m + 1) * h), s < t →
        p s ≠ p t := by
      intro s hs t ht hst heq
      obtain ⟨i, hi, hs1, hs2⟩ := exists_index_of_mem_Icc hh hs
      obtain ⟨j, hj, ht1, ht2⟩ := exists_index_of_mem_Icc hh ht
      have hvinj := B.vertex_inj
      rcases lt_trichotomy i j with hij | rfl | hij
      · have hx1 := hedge i hi s hs1 hs2
        have hx2 := hedge j hj t ht1 ht2
        rw [heq] at hx1
        have hm1 := B.edges_meet i hi j hj hij.ne ⟨hx1, hx2⟩
        have hm2 := B.edges_meet j hj i hi hij.ne' ⟨hx2, hx1⟩
        simp only [mem_insert_iff, mem_singleton_iff] at hm1 hm2
        have hji : j = i + 1 ∧ p t = B.vertex j := by
          rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
          · exact absurd (hvinj (h1.symm.trans h2)) (by omega)
          · exact absurd (hvinj (h1.symm.trans h2)) (by omega)
          · exact ⟨(hvinj (h1.symm.trans h2)).symm, h2⟩
          · exact absurd (hvinj (h1.symm.trans h2)) (by omega)
        obtain ⟨hj1, hpt⟩ := hji
        have hvne : B.vertex (j + 1) - B.vertex j ≠ 0 :=
          sub_ne_zero.mpr (Schoenflies.PolyArc.vertex_ne (A := B) (i := j)).symm
        have hvne' : B.vertex (i + 1) - B.vertex i ≠ 0 :=
          sub_ne_zero.mpr (Schoenflies.PolyArc.vertex_ne (A := B) (i := i)).symm
        rw [hp j hj t ht1 ht2] at hpt
        have hlt : (t - (τa + j * h)) / h = 0 := by
          have : ((t - (τa + j * h)) / h) • (B.vertex (j + 1) - B.vertex j) = 0 := by
            have := congrArg (fun x => x - B.vertex j) hpt
            simpa using this
          exact (smul_eq_zero.mp this).resolve_right hvne
        have hps : p s = B.vertex (i + 1) := by
          rw [heq, hp j hj t ht1 ht2, hlt, zero_smul, add_zero, hj1]
        rw [hp i hi s hs1 hs2] at hps
        have hls : (s - (τa + i * h)) / h = 1 := by
          have h3 : ((s - (τa + i * h)) / h - 1) • (B.vertex (i + 1) - B.vertex i) = 0 := by
            rw [sub_smul, one_smul]
            have := congrArg (fun x => x - B.vertex i) hps
            simp only [add_sub_cancel_left] at this
            rw [this, sub_self]
          have := (smul_eq_zero.mp h3).resolve_right hvne'
          linarith
        have ht0 : t = τa + j * h := by
          have := (div_eq_zero_iff.mp hlt).resolve_right hh.ne'
          linarith
        have hs0 : s = τa + (i + 1) * h := by
          rw [div_eq_one_iff_eq hh.ne'] at hls
          linarith
        rw [hj1] at ht0
        push_cast at ht0
        linarith
      · have h1 := hp i hi s hs1 hs2
        have h2 := hp i hi t ht1 ht2
        rw [heq, h2] at h1
        have hvne : B.vertex (i + 1) - B.vertex i ≠ 0 :=
          sub_ne_zero.mpr (Schoenflies.PolyArc.vertex_ne (A := B) (i := i)).symm
        have h3 : ((t - (τa + i * h)) / h - (s - (τa + i * h)) / h) •
            (B.vertex (i + 1) - B.vertex i) = 0 := by
          rw [sub_smul]
          have := congrArg (fun x => x - B.vertex i) h1
          simp only [add_sub_cancel_left] at this
          rw [this, sub_self]
        have h4 := (smul_eq_zero.mp h3).resolve_right hvne
        rw [← sub_div, div_eq_zero_iff] at h4
        rcases h4 with h4 | h4
        · linarith
        · exact hh.ne' h4
      · have hsi : (j : ℝ) + 1 ≤ i := by exact_mod_cast hij
        nlinarith
    intro s hs t ht heq
    rcases lt_trichotomy s t with h | h | h
    · exact absurd heq (hkey s hs t ht h)
    · exact h
    · exact absurd heq.symm (hkey t ht s hs h)
  · obtain ⟨k, hk, h1, h2⟩ := exists_index_of_mem_Icc hh ht
    exact Schoenflies.PolyArc.mem_carrier_iff.mpr ⟨k, hk, hedge k hk t h1 h2⟩

theorem planeDet_neg_left (x y : Plane) :
    Schoenflies.Plane.det (-x) y = -Schoenflies.Plane.det x y := by
  simp only [Schoenflies.Plane.det, PiLp.neg_apply]
  ring

theorem continuousOn_core_switch {f g : ℝ → Plane} {α β a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc α β))
    (hfa : f a = g a) (hfb : f b = g b) :
    ContinuousOn (fun t => if t ∈ Icc a b then f t else g t) (Icc α β) := by
  apply ContinuousOn.if
  · intro t ⟨_, ht⟩
    have hfr : frontier {t : ℝ | t ∈ Icc a b} ⊆ {a, b} := by
      change frontier (Icc a b) ⊆ {a, b}
      exact (frontier_Icc hab).subset
    rcases hfr ht with rfl | rfl
    · exact hfa
    · exact hfb
  · exact hf.mono fun t ht => by
      have := ht.2
      change t ∈ closure (Icc a b) at this
      rwa [closure_Icc] at this
  · exact hg.mono fun t ht => ht.1

theorem exists_smooth_core_curve {e : Plane → Plane} {α β W τa τb ρ : ℝ}
    (hW : 0 < W) (hρ : 0 < ρ) (hαa : α ≤ τa - 2 * ρ) (hab : τa + 2 * ρ < τb - 2 * ρ)
    (hbβ : τb + 2 * ρ ≤ β)
    (hcont : ContinuousOn e (planeRect α β (-W) W)) (hinj : InjOn e (planeRect α β (-W) W))
    {va vb : Plane} (hva : va ≠ 0) (hvb : vb ≠ 0)
    (hea : ∀ t, |t - τa| < 2 * ρ → e (Plane.mk t 0) = e (Plane.mk τa 0) + (t - τa) • va)
    (heb : ∀ t, |t - τb| < 2 * ρ → e (Plane.mk t 0) = e (Plane.mk τb 0) + (t - τb) • vb) :
    ∃ γ : ℝ → Plane, ContDiff ℝ ∞ γ ∧ (∀ t, deriv γ t ≠ 0) ∧
      (∀ t ≤ τa - ρ / 2, γ t = e (Plane.mk τa 0) + (t - τa) • va) ∧
      (∀ t, τb + ρ / 2 ≤ t → γ t = e (Plane.mk τb 0) + (t - τb) • vb) ∧
      InjOn (fun t => if t ∈ Icc (τa - ρ) (τb + ρ) then γ t else e (Plane.mk t 0))
        (Icc α β) ∧
      ∀ t ∈ Icc (τa - ρ) (τb + ρ), γ t ∈ e '' planeOpenRect (τa - 2 * ρ) (τb + 2 * ρ) (-W) W := by
  classical
  obtain ⟨m, B, hB0, hBm, ⟨c₁, hc₁, hv1⟩, ⟨c₂, hc₂, hvm⟩, hBO, hBex⟩ :=
    exists_core_polyArc hW hρ hαa hab hbβ hcont hinj hea heb
  set Pa := e (Plane.mk τa 0) with hPa
  set Pb := e (Plane.mk τb 0) with hPb
  set h : ℝ := (τb - τa) / (m + 1) with hhdef
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hh : 0 < h := div_pos (by linarith) hm1
  have hmh : τa + ((m : ℝ) + 1) * h = τb := by
    rw [hhdef]
    field_simp
    ring
  set T : ℕ → ℝ := fun k => τa + k * h with hT
  have hTstep : ∀ j, T (j + 1) - T j = h := fun j => by
    simp only [hT]
    push_cast
    ring
  have hTgap : ∀ j, h ≤ T (j + 1) - T j := fun j => (hTstep j).ge
  have hTmono : Monotone T := fun i j hij => by
    simp only [hT]
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    nlinarith
  have hT0 : T 0 = τa := by simp [hT]
  have hTm : T (m + 1) = τb := by
    simp only [hT]
    push_cast
    exact hmh
  let Vel : ℕ → Plane := fun k => match k with
    | 0 => va
    | k + 1 => if k ≤ m then h⁻¹ • (B.vertex (k + 1) - B.vertex k) else vb
  let d : ℕ → Plane := fun k => Vel (k + 1) - Vel k
  have hW0 : Vel 0 = va := rfl
  have hWs : ∀ k ≤ m, Vel (k + 1) = h⁻¹ • (B.vertex (k + 1) - B.vertex k) := fun k hk => by
    simp [Vel, hk]
  have hWlast : Vel (m + 1 + 1) = vb := by simp [Vel]
  have hhW : ∀ k ≤ m, h • Vel (k + 1) = B.vertex (k + 1) - B.vertex k := fun k hk => by
    rw [hWs k hk, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
  have hV : ∀ k ≤ m + 1,
      Pa + ∑ j ∈ Finset.range k, (T (j + 1) - T j) • Vel (j + 1) = B.vertex k := by
    intro k
    induction k with
    | zero => intro _; simp [hB0]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ← add_assoc, ih (by omega), hTstep k, hhW k (by omega)]
      abel
  set p := rampPath (fun r => max r 0) Pa T va d (m + 1) with hp
  have hpk : ∀ k ≤ m, ∀ t, T k ≤ t → t ≤ T (k + 1) →
      p t = B.vertex k + ((t - T k) / h) • (B.vertex (k + 1) - B.vertex k) := by
    intro k hk t h1 h2
    rw [hp, rampPath_max_eq_partial hTmono Pa va d (by omega : k ≤ m + 1) h1 (fun _ => h2)]
    refine (rampPath_partial_telescope Pa T Vel t k).trans ?_
    rw [hV k (by omega), hWs k hk, smul_smul, div_eq_mul_inv]
  have hpleft : ∀ t ≤ T 0, p t = Pa + (t - τa) • va := by
    intro t ht
    rw [hp]
    unfold rampPath
    rw [hT0, Finset.sum_eq_zero fun j _ => by
      change max (t - T j) 0 • d j = 0
      rw [max_eq_right (by linarith [hTmono (Nat.zero_le j)]), zero_smul], add_zero]
  have hpright : ∀ t, T (m + 1) ≤ t → p t = Pb + (t - τb) • vb := by
    intro t ht
    rw [hp, rampPath_max_eq_partial hTmono Pa va d (le_refl (m + 1)) ht (fun h' => absurd h'
      (lt_irrefl _))]
    refine (rampPath_partial_telescope Pa T Vel t (m + 1)).trans ?_
    rw [hV (m + 1) le_rfl, hWlast, hTm, hBm]
  have hcomb : ∀ K ≤ m + 1, ∀ μ ∈ Icc (0 : ℝ) 1,
      va + ∑ k ∈ Finset.range K, d k + μ • d K ≠ 0 := by
    intro K hK μ hμ
    have htel : va + ∑ k ∈ Finset.range K, d k = Vel K := sum_range_telescope Vel K
    rw [htel]
    have hsplit : Vel K + μ • d K = (1 - μ) • Vel K + μ • Vel (K + 1) := by
      change Vel K + μ • (Vel (K + 1) - Vel K) = _
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [hsplit]
    rcases Nat.eq_zero_or_pos K with rfl | hK0
    · rw [hW0, hWs 0 (Nat.zero_le _), zero_add, hv1, smul_smul, smul_smul, ← add_smul]
      refine smul_ne_zero ?_ hva
      have : 0 ≤ μ * h⁻¹ * c₁ := mul_nonneg (mul_nonneg hμ.1 (inv_nonneg.mpr hh.le)) hc₁.le
      have h2 : 0 < 1 - μ + μ * h⁻¹ * c₁ := by
        rcases eq_or_lt_of_le hμ.2 with h1 | h1
        · rw [h1]
          simp only [sub_self, one_mul, zero_add]
          exact mul_pos (inv_pos.mpr hh) hc₁
        · linarith
      exact h2.ne'
    · rcases lt_or_eq_of_le hK with hKm | rfl
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK0.ne'
        rw [hWs k (by omega), hWs (k + 1) (by omega)]
        apply combination_ne_zero_of_det_ne_zero
        rw [Schoenflies.Plane.det_smul_left, Schoenflies.Plane.det_smul_right]
        have hc := B.corner k (by omega)
        have hneg : B.vertex (k + 1) - B.vertex k = -(B.vertex k - B.vertex (k + 1)) :=
          (neg_sub _ _).symm
        rw [hneg, planeDet_neg_left]
        refine mul_ne_zero (inv_ne_zero hh.ne') (mul_ne_zero (inv_ne_zero hh.ne') ?_)
        exact neg_ne_zero.mpr hc
      · rw [hWs m le_rfl, hWlast, hvm, smul_smul, smul_smul, ← add_smul]
        refine smul_ne_zero ?_ hvb
        have : 0 ≤ (1 - μ) * h⁻¹ * c₂ :=
          mul_nonneg (mul_nonneg (by linarith [hμ.2]) (inv_nonneg.mpr hh.le)) hc₂.le
        have h2 : 0 < (1 - μ) * h⁻¹ * c₂ + μ := by
          rcases eq_or_lt_of_le hμ.1 with h1 | h1
          · rw [← h1]
            simp only [sub_zero, one_mul, add_zero]
            exact mul_pos (inv_pos.mpr hh) hc₂
          · linarith
        exact h2.ne'
  have hray_a : ∀ t, |t - τa| < 2 * ρ → t ≤ τa → p t = e (Plane.mk t 0) := by
    intro t ht1 ht2
    rw [hpleft t (by rw [hT0]; exact ht2), hea t ht1]
  have hray_b : ∀ t, |t - τb| < 2 * ρ → τb ≤ t → p t = e (Plane.mk t 0) := by
    intro t ht1 ht2
    rw [hpright t (by rw [hTm]; exact ht2), heb t ht1]
  have hpcont : Continuous p := by
    rw [hp]
    unfold rampPath
    refine (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)).add
      (continuous_finsetSum _ fun k _ =>
        ((continuous_id.sub continuous_const).max continuous_const).smul continuous_const)
  have hcore : ∀ t ∈ Icc α β, Plane.mk t 0 ∈ planeRect α β (-W) W :=
    fun t ht => mem_planeRect_core hW ht
  have hecont : ContinuousOn (fun t => e (Plane.mk t 0)) (Icc α β) := by
    refine hcont.comp ?_ hcore
    have : Continuous (fun t : ℝ => Plane.mk t 0) := by
      have h1 : (fun t : ℝ => Plane.mk t 0) = fun t => t • EuclideanSpace.single 0 1 := by
        funext t
        ext i
        fin_cases i <;> simp
      rw [h1]
      exact continuous_id.smul continuous_const
    exact this.continuousOn
  have hmk_inj : ∀ s t : ℝ, s ∈ Icc α β → t ∈ Icc α β →
      e (Plane.mk s 0) = e (Plane.mk t 0) → s = t := by
    intro s t hs ht h'
    have := hinj (hcore s hs) (hcore t ht) h'
    have h0 := congrArg (fun x : Plane => x 0) this
    simpa using h0
  have hmh' : τa + ((m : ℝ) + 1) * h = τb := hmh
  obtain ⟨hpinj, hpmaps⟩ := injOn_mapsTo_polyArc_path B hh (p := p) (τa := τa) (fun k hk t h1 h2 =>
    by
      have := hpk k hk t (by simpa [hT] using h1) (by simpa [hT] using h2)
      simpa [hT] using this)
  rw [hmh'] at hpinj hpmaps
  set pf : ℝ → Plane := fun t => if t ∈ Icc (τa - ρ) (τb + ρ) then p t else e (Plane.mk t 0)
    with hpfdef
  have hpf_out : ∀ t ∈ Icc α β, (t ≤ τa ∨ τb ≤ t) → pf t = e (Plane.mk t 0) := by
    intro t ht hout
    simp only [hpfdef]
    split_ifs with hin
    · rcases hout with h1 | h1
      · refine hray_a t ?_ h1
        rw [abs_lt]
        constructor <;> linarith [hin.1]
      · refine hray_b t ?_ h1
        rw [abs_lt]
        constructor <;> linarith [hin.2]
    · rfl
  have hpf_in : ∀ t ∈ Icc τa τb, pf t = p t := by
    intro t ht
    simp only [hpfdef]
    rw [ite_eq_left ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  have hpfcont : ContinuousOn pf (Icc α β) :=
    continuousOn_core_switch (by linarith) hpcont.continuousOn hecont
      (hray_a _ (by rw [abs_lt]; constructor <;> linarith) (by linarith))
      (hray_b _ (by rw [abs_lt]; constructor <;> linarith) (by linarith))
  have hpfinj : InjOn pf (Icc α β) := by
    intro s hs t ht hst
    by_cases hsm : s ∈ Icc τa τb <;> by_cases htm : t ∈ Icc τa τb
    · rw [hpf_in s hsm, hpf_in t htm] at hst
      exact hpinj hsm htm hst
    · have htout : t < τa ∨ τb < t := by
        by_contra hc
        push Not at hc
        exact htm ⟨hc.1, hc.2⟩
      rw [hpf_in s hsm, hpf_out t ht (htout.imp le_of_lt le_of_lt)] at hst
      exact absurd (hst ▸ hpmaps hsm) (hBex t ht htout)
    · have hsout : s < τa ∨ τb < s := by
        by_contra hc
        push Not at hc
        exact hsm ⟨hc.1, hc.2⟩
      rw [hpf_in t htm, hpf_out s hs (hsout.imp le_of_lt le_of_lt)] at hst
      exact absurd (hst.symm ▸ hpmaps htm) (hBex s hs hsout)
    · have hsout : s ≤ τa ∨ τb ≤ s := by
        by_contra hc
        push Not at hc
        exact hsm ⟨hc.1.le, hc.2.le⟩
      have htout : t ≤ τa ∨ τb ≤ t := by
        by_contra hc
        push Not at hc
        exact htm ⟨hc.1.le, hc.2.le⟩
      rw [hpf_out s hs hsout, hpf_out t ht htout] at hst
      exact hmk_inj s t hs ht hst
  set η₀ : ℝ := min (ρ / 4) (h / 2) with hη₀
  have hη₀pos : 0 < η₀ := lt_min (by linarith) (by linarith)
  obtain ⟨κ, hκ, hκsep⟩ := exists_pos_le_norm_sub_of_injOn hpfcont hpfinj hη₀pos
  set O := e '' planeOpenRect (τa - 2 * ρ) (τb + 2 * ρ) (-W) W with hOdef
  have hOsub : planeOpenRect (τa - 2 * ρ) (τb + 2 * ρ) (-W) W ⊆ planeRect α β (-W) W :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2.1.le, hx.2.2.2.le⟩
  have hOopen : IsOpen O := DifferentialGeometry.Topology.invariance_of_domain_isOpen_image
    (isOpen_planeOpenRect _ _ _ _) (hcont.mono hOsub) (hinj.mono hOsub)
  have hpO : p '' Icc (τa - ρ) (τb + ρ) ⊆ O := by
    rintro _ ⟨t, ht, rfl⟩
    have hmem : ∀ t, τa - 2 * ρ < t → t < τb + 2 * ρ →
        Plane.mk t 0 ∈ planeOpenRect (τa - 2 * ρ) (τb + 2 * ρ) (-W) W := by
      intro t h1 h2
      have h0 : (Plane.mk t 0) 0 = t := by simp
      have h1' : (Plane.mk t 0) 1 = 0 := by simp
      exact ⟨by rw [h0]; exact h1, by rw [h0]; exact h2, by rw [h1']; linarith,
        by rw [h1']; linarith⟩
    by_cases h1 : t ≤ τa
    · rw [hray_a t (by rw [abs_lt]; constructor <;> linarith [ht.1]) h1]
      exact ⟨_, hmem t (by linarith [ht.1]) (by linarith), rfl⟩
    by_cases h2 : τb ≤ t
    · rw [hray_b t (by rw [abs_lt]; constructor <;> linarith [ht.2]) h2]
      exact ⟨_, hmem t (by linarith) (by linarith [ht.2]), rfl⟩
    push Not at h1 h2
    obtain ⟨x, hx, hxe⟩ := hBO (hpmaps ⟨h1.le, h2.le⟩)
    exact ⟨x, ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2.1, hx.2.2.2⟩, hxe⟩
  obtain ⟨rO, hrO, hthick⟩ :=
    (isCompact_Icc.image hpcont).exists_thickening_subset_open hOopen hpO
  set Csum : ℝ := ∑ k ∈ Finset.range (m + 1 + 1), ‖d k‖ with hCsum
  have hCsum0 : 0 ≤ Csum := Finset.sum_nonneg fun k _ => norm_nonneg _
  set ε : ℝ := min (min (ρ / 4) (h / 8)) (min κ rO / (4 * (Csum + 1))) with hεdef
  have hε : 0 < ε := lt_min (lt_min (by linarith) (by linarith))
    (div_pos (lt_min hκ hrO) (by positivity))
  have hερ : ε ≤ ρ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hεh : ε ≤ h / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hεC : ε * Csum < min κ rO / 2 := by
    have h1 : ε ≤ min κ rO / (4 * (Csum + 1)) := min_le_right _ _
    have h2 : 0 < min κ rO := lt_min hκ hrO
    calc ε * Csum ≤ min κ rO / (4 * (Csum + 1)) * Csum :=
          mul_le_mul_of_nonneg_right h1 hCsum0
      _ < min κ rO / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  set γ := rampPath (smoothRamp ε) Pa T va d (m + 1) with hγdef
  have hγp : ∀ t, ‖γ t - p t‖ ≤ ε * Csum := fun t =>
    norm_rampPath_smoothRamp_sub_le hε Pa T va d (m + 1) t
  have hγleft : ∀ t ≤ τa - ρ / 2, γ t = Pa + (t - τa) • va := by
    intro t ht
    have hk : ∀ k ≤ m + 1, ε ≤ |t - T k| := fun k _ => by
      have := hTmono (Nat.zero_le k)
      rw [hT0] at this
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    rw [hγdef, rampPath_smoothRamp_eq hε Pa T va d (m + 1) hk]
    exact hpleft t (by rw [hT0]; linarith)
  have hγright : ∀ t, τb + ρ / 2 ≤ t → γ t = Pb + (t - τb) • vb := by
    intro t ht
    have hk : ∀ k ≤ m + 1, ε ≤ |t - T k| := fun k hk => by
      have := hTmono hk
      rw [hTm] at this
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [hγdef, rampPath_smoothRamp_eq hε Pa T va d (m + 1) hk]
    exact hpright t (by rw [hTm]; linarith)
  refine ⟨γ, contDiff_rampPath_smoothRamp ε Pa T va d (m + 1), fun t => ?_, hγleft, hγright,
    ?_, ?_⟩
  · rw [hγdef, (hasDerivAt_rampPath_smoothRamp ε Pa T va d (m + 1) t).deriv]
    exact deriv_rampPath_smoothRamp_ne_zero hε hh hTgap (by linarith) hcomb t
  · set Cf : ℝ → Plane := fun t => if t ∈ Icc (τa - ρ) (τb + ρ) then γ t else e (Plane.mk t 0)
    have hCf_left : ∀ t ∈ Icc α β, t ≤ τa - ρ / 2 → Cf t = e (Plane.mk t 0) := by
      intro t ht h1
      simp only [Cf]
      split_ifs with hin
      · rw [hγleft t h1, hea t (by rw [abs_lt]; constructor <;> linarith [hin.1])]
      · rfl
    have hCf_right : ∀ t ∈ Icc α β, τb + ρ / 2 ≤ t → Cf t = e (Plane.mk t 0) := by
      intro t ht h1
      simp only [Cf]
      split_ifs with hin
      · rw [hγright t h1, heb t (by rw [abs_lt]; constructor <;> linarith [hin.2])]
      · rfl
    refine injOn_of_near_injOn (p := pf) (η := η₀) (κ := κ) hκsep (fun t ht => ?_) ?_
    · simp only [Cf, hpfdef]
      split_ifs with hin
      · exact (hγp t).trans_lt (hεC.trans_le (by linarith [min_le_left κ rO]))
      · rw [sub_self, norm_zero]
        exact half_pos hκ
    · intro s hs t ht hst hshort hCeq
      by_cases hin : s ∈ Icc (τa - ρ) (τb + ρ) ∧ t ∈ Icc (τa - ρ) (τb + ρ)
      · simp only [Cf, ite_eq_left hin.1, ite_eq_left hin.2] at hCeq
        exact rampPath_smoothRamp_ne_of_lt hε hh hTgap hcomb hst
          (by linarith [min_le_right (ρ / 4) (h / 2)]) hCeq
      · have hcase : (t ≤ τa - ρ / 2) ∨ (τb + ρ / 2 ≤ s) := by
          by_contra hc
          push Not at hc
          apply hin
          have hη : η₀ ≤ ρ / 4 := min_le_left _ _
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        rcases hcase with h1 | h1
        · rw [hCf_left s hs (by linarith), hCf_left t ht h1] at hCeq
          exact (hst.ne (hmk_inj s t hs ht hCeq)).elim
        · rw [hCf_right s hs h1, hCf_right t ht (by linarith)] at hCeq
          exact (hst.ne (hmk_inj s t hs ht hCeq)).elim
  · intro t ht
    refine hthick ?_
    rw [Metric.mem_thickening_iff]
    exact ⟨p t, ⟨t, ht, rfl⟩, by
      rw [dist_eq_norm]
      exact (hγp t).trans_lt (hεC.trans_le (by linarith [min_le_right κ rO]))⟩

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/PlanarSmoothCore.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/PlanarTubeSmoothing.lean ======
section


open Set Metric Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies (Plane)

theorem planeMk_eq_smul_add (a b : ℝ) :
    Plane.mk a b = a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp

theorem planeDist_le_abs_add_abs (x y : Plane) : dist x y ≤ |x 0 - y 0| + |x 1 - y 1| := by
  have h0 := abs_nonneg (x 0 - y 0)
  have h1 := abs_nonneg (x 1 - y 1)
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_le_iff, Real.dist_eq, Real.dist_eq]
  refine ⟨by positivity, ?_⟩
  nlinarith

theorem contDiff_planePerp : ContDiff ℝ ∞ Schoenflies.Plane.perp := by
  have h : Schoenflies.Plane.perp = fun u : Plane =>
      (-(EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) u) • EuclideanSpace.single (0 : Fin 2) 1 +
        ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) u) •
          EuclideanSpace.single (1 : Fin 2) 1 := by
    funext u
    rw [Schoenflies.Plane.perp, planeMk_eq_smul_add]
    rfl
  rw [h]
  exact ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.neg.smul contDiff_const).add
    ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.smul contDiff_const)

theorem hasFDerivAt_of_eqOn_ball_affine {e : Plane → Plane} {p c : Plane}
    {A : Plane →L[ℝ] Plane} {r : ℝ} (he : ∀ x ∈ ball p r, e x = c + A (x - p)) {x : Plane}
    (hx : x ∈ ball p r) : HasFDerivAt e A x := by
  have h1 : HasFDerivAt (fun y : Plane => c + A (y - p)) A x := by
    have h2 := A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2.const_add c
  exact h1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) he)

theorem det_mul_det_pos_of_injOn_affine {e : Plane → Plane} {U : Set Plane} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hcont : ContinuousOn e U) (hinj : InjOn e U) {p q : Plane}
    (hp : p ∈ U) (hq : q ∈ U) {A B : Plane →L[ℝ] Plane}
    (hA : LinearMap.det (A : Plane →ₗ[ℝ] Plane) ≠ 0)
    (hB : LinearMap.det (B : Plane →ₗ[ℝ] Plane) ≠ 0) {r : ℝ} (hr : 0 < r)
    (hea : ∀ x ∈ ball p r, e x = e p + A (x - p))
    (heb : ∀ x ∈ ball q r, e x = e q + B (x - q)) :
    0 < LinearMap.det (A : Plane →ₗ[ℝ] Plane) * LinearMap.det (B : Plane →ₗ[ℝ] Plane) := by
  have hpA := hasFDerivAt_of_eqOn_ball_affine hea (mem_ball_self hr)
  have hqB := hasFDerivAt_of_eqOn_ball_affine heb (mem_ball_self hr)
  have hs := DifferentialGeometry.LocalDegree.sign_det_fderiv_eq_of_injOn (d := 1) hU hUc hcont
    hinj hp hq hpA.differentiableAt hqB.differentiableAt (by rw [hpA.fderiv]; exact hA)
    (by rw [hqB.fderiv]; exact hB)
  rw [hpA.fderiv, hqB.fderiv] at hs
  rcases lt_or_gt_of_ne hA with h | h
  · have hB' : LinearMap.det (B : Plane →ₗ[ℝ] Plane) < 0 := by
      rw [← sign_eq_neg_one_iff, ← hs, sign_eq_neg_one_iff]
      exact h
    exact mul_pos_of_neg_of_neg h hB'
  · have hB' : 0 < LinearMap.det (B : Plane →ₗ[ℝ] Plane) := by
      rw [← sign_eq_one_iff, ← hs, sign_eq_one_iff]
      exact h
    exact mul_pos h hB'

theorem pos_convexCombination_of_pos {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 ≤ μ)
    (h1 : μ ≤ 1) : 0 < μ * a + (1 - μ) * b := by
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]
    simpa using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg (by linarith) hb.le)

theorem exists_transverse_field {γ : ℝ → Plane} (hγ : ContDiff ℝ ∞ γ) {τa τb ρ : ℝ}
    (hρ : 0 < ρ) (hab : τa < τb) {va vb na nb : Plane}
    (hγa : ∀ t < τa - ρ / 2, deriv γ t = va) (hγb : ∀ t, τb + ρ / 2 < t → deriv γ t = vb)
    (hd : ∀ t, deriv γ t ≠ 0)
    (hs : 0 < Schoenflies.Plane.det va na * Schoenflies.Plane.det vb nb) :
    ∃ ν : ℝ → Plane, ContDiff ℝ ∞ ν ∧ (∀ t ≤ τa - ρ, ν t = na) ∧
      (∀ t, τb + ρ ≤ t → ν t = nb) ∧ ∀ t, Schoenflies.Plane.det (deriv γ t) (ν t) ≠ 0 := by
  set s := Schoenflies.Plane.det va na with hsdef
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hs
    exact lt_irrefl 0 hs
  have hss : 0 < s * s := mul_self_pos.mpr hs0
  let lam : ℝ → ℝ := fun t => Real.smoothTransition ((τa - 3 * ρ / 4 - t) / (ρ / 4))
  let mu : ℝ → ℝ := fun t => Real.smoothTransition ((t - (τb + 3 * ρ / 4)) / (ρ / 4))
  have hlam1 : ∀ t ≤ τa - ρ, lam t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hlam0 : ∀ t, τa - 3 * ρ / 4 ≤ t → lam t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))
  have hmu1 : ∀ t, τb + ρ ≤ t → mu t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hmu0 : ∀ t ≤ τb + 3 * ρ / 4, mu t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))
  have hderiv : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ).2
  let ν : ℝ → Plane := fun t => lam t • na + mu t • nb +
    (1 - lam t - mu t) • (s • Schoenflies.Plane.perp (deriv γ t))
  have hlams : ContDiff ℝ ∞ lam := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _)
  have hmus : ContDiff ℝ ∞ mu := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have hνs : ContDiff ℝ ∞ ν := by
    have hp : ContDiff ℝ ∞ (fun t => s • Schoenflies.Plane.perp (deriv γ t)) :=
      (contDiff_planePerp.comp hderiv).const_smul s
    have h1 : ContDiff ℝ ∞ (fun t => lam t • na) := hlams.smul contDiff_const
    have h2 : ContDiff ℝ ∞ (fun t => mu t • nb) := hmus.smul contDiff_const
    have h3 : ContDiff ℝ ∞ (fun t => 1 - lam t - mu t) := (contDiff_const.sub hlams).sub hmus
    exact (h1.add h2).add (h3.smul hp)
  refine ⟨ν, hνs, fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
  · change lam t • na + mu t • nb + (1 - lam t - mu t) • _ = na
    rw [hlam1 t ht, hmu0 t (by linarith)]
    simp
  · change lam t • na + mu t • nb + (1 - lam t - mu t) • _ = nb
    rw [hlam0 t (by linarith), hmu1 t ht]
    simp
  have hdet : Schoenflies.Plane.det (deriv γ t) (ν t) =
      lam t * Schoenflies.Plane.det (deriv γ t) na +
        mu t * Schoenflies.Plane.det (deriv γ t) nb +
          (1 - lam t - mu t) * (s * ‖deriv γ t‖ ^ 2) := by
    change Schoenflies.Plane.det (deriv γ t) (lam t • na + mu t • nb +
      (1 - lam t - mu t) • (s • Schoenflies.Plane.perp (deriv γ t))) = _
    rw [Schoenflies.Plane.det_add_right, Schoenflies.Plane.det_add_right,
      Schoenflies.Plane.det_smul_right, Schoenflies.Plane.det_smul_right,
      Schoenflies.Plane.det_smul_right, Schoenflies.Plane.det_smul_right,
      Schoenflies.Plane.det_perp_self]
  have hlam01 : 0 ≤ lam t ∧ lam t ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hmu01 : 0 ≤ mu t ∧ mu t ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hn : 0 < ‖deriv γ t‖ ^ 2 := by
    have := norm_pos_iff.mpr (hd t)
    positivity
  rw [hdet]
  intro h0
  rcases lt_or_ge t (τa - ρ / 2) with h1 | h1
  · rw [hγa t h1, hmu0 t (by linarith), ← hsdef] at h0
    rw [hγa t h1] at hn
    have hc := pos_convexCombination_of_pos hss (mul_pos hss hn) hlam01.1 hlam01.2
    have h3 : s * (lam t * s + 0 * Schoenflies.Plane.det va nb +
        (1 - lam t - 0) * (s * ‖va‖ ^ 2)) =
          lam t * (s * s) + (1 - lam t) * (s * s * ‖va‖ ^ 2) := by ring
    rw [h0, mul_zero] at h3
    linarith
  rcases lt_or_ge (τb + ρ / 2) t with h2 | h2
  · rw [hγb t h2, hlam0 t (by linarith)] at h0
    rw [hγb t h2] at hn
    have hc := pos_convexCombination_of_pos hs (mul_pos hss hn) hmu01.1 hmu01.2
    have h3 : s * (0 * Schoenflies.Plane.det vb na + mu t * Schoenflies.Plane.det vb nb +
        (1 - 0 - mu t) * (s * ‖vb‖ ^ 2)) =
          mu t * (s * Schoenflies.Plane.det vb nb) + (1 - mu t) * (s * s * ‖vb‖ ^ 2) := by ring
    rw [h0, mul_zero] at h3
    linarith
  · rw [hlam0 t (by linarith), hmu0 t (by linarith)] at h0
    have : s * ‖deriv γ t‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with h3 | h3
    · exact hs0 h3
    · exact hn.ne' h3

def planeTube (γ ν : ℝ → Plane) (x : Plane) : Plane := γ (x 0) + x 1 • ν (x 0)

theorem planeTube_mk (γ ν : ℝ → Plane) (t : ℝ) : planeTube γ ν (Plane.mk t 0) = γ t := by
  simp [planeTube]

theorem contDiff_planeTube {γ ν : ℝ → Plane} (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) :
    ContDiff ℝ ∞ (planeTube γ ν) := by
  change ContDiff ℝ ∞ (fun x : Plane => γ ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) x) +
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) x •
      ν ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) x))
  have h0 : ContDiff ℝ ∞ fun x : Plane => (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) x :=
    ContinuousLinearMap.contDiff _
  have h1 : ContDiff ℝ ∞ fun x : Plane => (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) x :=
    ContinuousLinearMap.contDiff _
  have hγ' : ContDiff ℝ ∞ fun x : Plane =>
      γ ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) x) := hγ.comp h0
  have hν' : ContDiff ℝ ∞ fun x : Plane =>
      ν ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) x) := hν.comp h0
  exact hγ'.add (h1.smul hν')

theorem det_fderiv_planeTube {γ ν : ℝ → Plane} (hγ : Differentiable ℝ γ)
    (hν : Differentiable ℝ ν) (x : Plane) :
    LinearMap.det (fderiv ℝ (planeTube γ ν) x : Plane →ₗ[ℝ] Plane) =
      Schoenflies.Plane.det (deriv γ (x 0) + x 1 • deriv ν (x 0)) (ν (x 0)) := by
  let π₀ : Plane →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : Plane →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h1 := (hasDerivAt_iff_hasFDerivAt.mp (hγ (π₀ x)).hasDerivAt).comp x π₀.hasFDerivAt
  have h2 := (hasDerivAt_iff_hasFDerivAt.mp (hν (π₀ x)).hasDerivAt).comp x π₀.hasFDerivAt
  have h3 := h1.add (π₁.hasFDerivAt.smul h2)
  have h4 : HasFDerivAt (planeTube γ ν)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (deriv γ (π₀ x))).comp π₀ +
        (π₁ x • ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv ν (π₀ x))).comp π₀ +
          π₁.smulRight (ν (π₀ x)))) x := h3
  rw [h4.fderiv, det_eq_planeDet]
  congr 1
  · simp [π₀, π₁]
  · simp [π₀, π₁]

theorem exists_homeomorph_smooth_tube {e : Plane → Plane} {τa τb ρ W : ℝ} (hρ : 0 < ρ)
    (hW : 0 < W) (hab : τa + 2 * ρ < τb - 2 * ρ)
    (hcont : ContinuousOn e (planeRect (τa - 3 * ρ) (τb + 3 * ρ) (-W) W))
    (hinj : InjOn e (planeRect (τa - 3 * ρ) (τb + 3 * ρ) (-W) W))
    {A B : Plane →L[ℝ] Plane} (hA : LinearMap.det (A : Plane →ₗ[ℝ] Plane) ≠ 0)
    (hB : LinearMap.det (B : Plane →ₗ[ℝ] Plane) ≠ 0)
    (hea : ∀ x ∈ ball (Plane.mk τa 0) (4 * ρ),
      e x = e (Plane.mk τa 0) + A (x - Plane.mk τa 0))
    (heb : ∀ x ∈ ball (Plane.mk τb 0) (4 * ρ),
      e x = e (Plane.mk τb 0) + B (x - Plane.mk τb 0)) :
    ∃ h : Plane ≃ₜ Plane, EqOn h id (planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-W) W)ᶜ ∧
      ∃ δ > 0, (∀ x : Plane, |x 1| < δ → (x 0 ≤ τa - ρ ∨ τb + ρ ≤ x 0) → h x = x) ∧
        ContDiffOn ℝ ∞ (e ∘ h) (planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-δ) δ) ∧
        ∀ x ∈ planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-δ) δ,
          LinearMap.det (fderiv ℝ (e ∘ h) x : Plane →ₗ[ℝ] Plane) ≠ 0 := by
  classical
  set pa : Plane := Plane.mk τa 0 with hpa
  set pb : Plane := Plane.mk τb 0 with hpb
  set e₀ : Plane := EuclideanSpace.single 0 1 with he₀
  set e₁ : Plane := EuclideanSpace.single 1 1 with he₁
  set Ro := planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-W) W with hRo
  have hRoR : Ro ⊆ planeRect (τa - 3 * ρ) (τb + 3 * ρ) (-W) W :=
    fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩
  have hRoopen : IsOpen Ro := isOpen_planeOpenRect _ _ _ _
  have hpaRo : pa ∈ Ro := show τa - 3 * ρ < τa ∧ τa < τb + 3 * ρ ∧ -W < (0 : ℝ) ∧ (0 : ℝ) < W
    from ⟨by linarith, by linarith, by linarith, hW⟩
  have hpbRo : pb ∈ Ro := show τa - 3 * ρ < τb ∧ τb < τb + 3 * ρ ∧ -W < (0 : ℝ) ∧ (0 : ℝ) < W
    from ⟨by linarith, by linarith, by linarith, hW⟩
  have hAB := det_mul_det_pos_of_injOn_affine hRoopen
    (convex_planeOpenRect _ _ _ _).isPreconnected (hcont.mono hRoR) (hinj.mono hRoR) hpaRo hpbRo
    hA hB (by linarith : (0 : ℝ) < 4 * ρ) hea heb
  have hdecomp : ∀ (x : Plane) (τ : ℝ), x - Plane.mk τ 0 = (x 0 - τ) • e₀ + x 1 • e₁ := by
    intro x τ
    ext i
    fin_cases i <;> simp [he₀, he₁]
  have hball : ∀ (x : Plane) (τ : ℝ), |x 0 - τ| + |x 1| < 4 * ρ →
      x ∈ ball (Plane.mk τ 0) (4 * ρ) := by
    intro x τ hx
    rw [mem_ball]
    refine lt_of_le_of_lt (planeDist_le_abs_add_abs _ _) ?_
    simpa using hx
  have he₀ne : e₀ ≠ 0 := by
    intro h0
    have := congrArg (fun v : Plane => v 0) h0
    simp [he₀] at this
  have hva : A e₀ ≠ 0 := fun h0 =>
    he₀ne ((A.toContinuousLinearEquivOfDetNeZero hA).map_eq_zero_iff.mp h0)
  have hvb : B e₀ ≠ 0 := fun h0 =>
    he₀ne ((B.toContinuousLinearEquivOfDetNeZero hB).map_eq_zero_iff.mp h0)
  have hlinA : ∀ x : Plane, x ∈ ball pa (4 * ρ) →
      e x = e pa + ((x 0 - τa) • A e₀ + x 1 • A e₁) := by
    intro x hx
    rw [hea x hx, hdecomp x τa, map_add, map_smul, map_smul]
  have hlinB : ∀ x : Plane, x ∈ ball pb (4 * ρ) →
      e x = e pb + ((x 0 - τb) • B e₀ + x 1 • B e₁) := by
    intro x hx
    rw [heb x hx, hdecomp x τb, map_add, map_smul, map_smul]
  have hcoreA : ∀ t, |t - τa| < 4 * ρ → e (Plane.mk t 0) = e pa + (t - τa) • A e₀ := by
    intro t ht
    rw [hlinA _ (hball _ _ (by simpa using ht))]
    simp
  have hcoreB : ∀ t, |t - τb| < 4 * ρ → e (Plane.mk t 0) = e pb + (t - τb) • B e₀ := by
    intro t ht
    rw [hlinB _ (hball _ _ (by simpa using ht))]
    simp
  obtain ⟨γ, hγs, hγd, hγl, hγr, hγsw, hγO⟩ := exists_smooth_core_curve
    (α := τa - 3 * ρ) (β := τb + 3 * ρ) hW hρ (by linarith) hab (by linarith) hcont hinj hva hvb
    (fun t ht => hcoreA t (by linarith)) (fun t ht => hcoreB t (by linarith))
  have hγe : ∀ t ∈ Icc (τa - 3 * ρ) (τb + 3 * ρ), (t ≤ τa - ρ / 2 ∨ τb + ρ / 2 ≤ t) →
      γ t = e (Plane.mk t 0) := by
    intro t ht h
    rcases h with h | h
    · rw [hγl t h, hcoreA t (by rw [abs_lt]; constructor <;> linarith [ht.1])]
    · rw [hγr t h, hcoreB t (by rw [abs_lt]; constructor <;> linarith [ht.2])]
  have hγinj : InjOn γ (Icc (τa - 3 * ρ) (τb + 3 * ρ)) := by
    have hsw : ∀ t ∈ Icc (τa - 3 * ρ) (τb + 3 * ρ),
        (if t ∈ Icc (τa - ρ) (τb + ρ) then γ t else e (Plane.mk t 0)) = γ t := by
      intro t ht
      split_ifs with h
      · rfl
      · refine (hγe t ht ?_).symm
        simp only [mem_Icc, not_and_or, not_le] at h
        rcases h with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
    intro s hs t ht hst
    refine hγsw hs ht ?_
    change (if s ∈ Icc (τa - ρ) (τb + ρ) then γ s else e (Plane.mk s 0)) =
      (if t ∈ Icc (τa - ρ) (τb + ρ) then γ t else e (Plane.mk t 0))
    rw [hsw s hs, hsw t ht, hst]
  have hγda : ∀ t < τa - ρ / 2, deriv γ t = A e₀ := by
    intro t ht
    have hev : γ =ᶠ[𝓝 t] fun s => e pa + (s - τa) • A e₀ :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds ht) fun s hs => hγl s (le_of_lt hs)
    rw [hev.deriv_eq]
    have := (((hasDerivAt_id' t).sub_const τa).smul_const (A e₀)).const_add (e pa)
    rw [this.deriv, one_smul]
  have hγdb : ∀ t, τb + ρ / 2 < t → deriv γ t = B e₀ := by
    intro t ht
    have hev : γ =ᶠ[𝓝 t] fun s => e pb + (s - τb) • B e₀ :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs => hγr s (le_of_lt hs)
    rw [hev.deriv_eq]
    have := (((hasDerivAt_id' t).sub_const τb).smul_const (B e₀)).const_add (e pb)
    rw [this.deriv, one_smul]
  obtain ⟨ν, hνs, hνa, hνb, hνt⟩ := exists_transverse_field hγs hρ (by linarith) hγda hγdb hγd
    (na := A e₁) (nb := B e₁) (by rw [← det_eq_planeDet, ← det_eq_planeDet]; exact hAB)
  set σ := planeTube γ ν with hσdef
  have hσs : ContDiff ℝ ∞ σ := contDiff_planeTube hγs hνs
  have hγdiff : Differentiable ℝ γ := hγs.differentiable (by simp)
  have hνdiff : Differentiable ℝ ν := hνs.differentiable (by simp)
  have hσdet := det_fderiv_planeTube hγdiff hνdiff
  have hσea : ∀ x : Plane, x 0 ≤ τa - ρ → x ∈ ball pa (4 * ρ) → σ x = e x := by
    intro x hx0 hx
    rw [hlinA x hx]
    change γ (x 0) + x 1 • ν (x 0) = _
    rw [hγl _ (by linarith), hνa _ hx0, add_assoc]
  have hσeb : ∀ x : Plane, τb + ρ ≤ x 0 → x ∈ ball pb (4 * ρ) → σ x = e x := by
    intro x hx0 hx
    rw [hlinB x hx]
    change γ (x 0) + x 1 • ν (x 0) = _
    rw [hγr _ (by linarith), hνb _ hx0, add_assoc]
  obtain ⟨κe, hκes, hκee⟩ :=
    exists_openPartialHomeomorph_of_continuousOn_injOn hRoopen (hcont.mono hRoR) (hinj.mono hRoR)
  set P := planeOpenRect (τa - 2 * ρ) (τb + 2 * ρ) (-W) W with hP
  have hPRo : P ⊆ Ro := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2.1, hx.2.2.2⟩
  have hOeq : e '' P = κe '' P := (hκee.mono hPRo).image_eq.symm
  have hOopen : IsOpen (e '' P) := by
    rw [hOeq]
    exact κe.isOpen_image_of_subset_source (isOpen_planeOpenRect _ _ _ _) (hκes ▸ hPRo)
  have hOt : e '' P ⊆ κe.target := by
    rw [hOeq]
    rintro _ ⟨y, hy, rfl⟩
    exact κe.map_source (hκes ▸ hPRo hy)
  set α₂ : ℝ := τa - 5 * ρ / 2 with hα₂
  set β₂ : ℝ := τb + 5 * ρ / 2 with hβ₂
  set s : Set Plane := (fun t : ℝ => Plane.mk t 0) '' Icc α₂ β₂ with hsdef
  have hmkc : Continuous (fun t : ℝ => Plane.mk t 0) := by
    have h1 : (fun t : ℝ => Plane.mk t 0) = fun t => t • e₀ := by
      funext t
      ext i
      fin_cases i <;> simp [he₀]
    rw [h1]
    exact continuous_id.smul continuous_const
  have hsc : IsCompact s := isCompact_Icc.image hmkc
  have hσmk : ∀ t, σ (Plane.mk t 0) = γ t := planeTube_mk γ ν
  have hsinj : InjOn σ s := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    rw [hσmk, hσmk] at huv
    have := hγinj ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by linarith [hv.1], by linarith [hv.2]⟩
      huv
    rw [this]
  have hdetcore : ∀ t, LinearMap.det (fderiv ℝ σ (Plane.mk t 0) : Plane →ₗ[ℝ] Plane) ≠ 0 := by
    intro t
    rw [hσdet]
    simpa using hνt t
  have hloc : ∀ x ∈ s, ∃ u ∈ 𝓝 x, InjOn σ u := by
    rintro _ ⟨t, -, rfl⟩
    have hstrict : HasStrictFDerivAt σ
        (((fderiv ℝ σ (Plane.mk t 0)).toContinuousLinearEquivOfDetNeZero (hdetcore t) :
          Plane ≃L[ℝ] Plane) : Plane →L[ℝ] Plane) (Plane.mk t 0) := by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact hσs.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
    refine ⟨(hstrict.toOpenPartialHomeomorph σ).source,
      (hstrict.toOpenPartialHomeomorph σ).open_source.mem_nhds
        hstrict.mem_toOpenPartialHomeomorph_source, ?_⟩
    have := (hstrict.toOpenPartialHomeomorph σ).injOn
    rwa [hstrict.toOpenPartialHomeomorph_coe] at this
  obtain ⟨U₁, hU₁, hsU₁, hU₁inj⟩ := hsinj.exists_isOpen_superset hsc
    (fun x _ => hσs.continuous.continuousAt) hloc
  set U₂ : Set Plane := {x | Schoenflies.Plane.det (deriv γ (x 0) + x 1 • deriv ν (x 0))
    (ν (x 0)) ≠ 0} with hU₂
  have hU₂open : IsOpen U₂ := by
    have hc0 := Schoenflies.Plane.continuous_coord 0
    have hc1 := Schoenflies.Plane.continuous_coord 1
    have hdγ : Continuous (deriv γ) := (contDiff_infty_iff_deriv.mp hγs).2.continuous
    have hdν : Continuous (deriv ν) := (contDiff_infty_iff_deriv.mp hνs).2.continuous
    have hv1 : Continuous fun x : Plane => deriv γ (x 0) + x 1 • deriv ν (x 0) :=
      (hdγ.comp hc0).add (hc1.smul (hdν.comp hc0))
    have hv2 : Continuous fun x : Plane => ν (x 0) := hνs.continuous.comp hc0
    have hf : Continuous fun x : Plane =>
        Schoenflies.Plane.det (deriv γ (x 0) + x 1 • deriv ν (x 0)) (ν (x 0)) := by
      unfold Schoenflies.Plane.det
      exact ((hc0.comp hv1).mul (hc1.comp hv2)).sub ((hc1.comp hv1).mul (hc0.comp hv2))
    exact isOpen_ne_fun hf continuous_const
  have hsU₂ : s ⊆ U₂ := by
    rintro _ ⟨t, -, rfl⟩
    change Schoenflies.Plane.det _ _ ≠ 0
    simpa using hνt t
  set U₃ : Set Plane := σ ⁻¹' κe.target with hU₃
  have hU₃open : IsOpen U₃ := hσs.continuous.isOpen_preimage _ κe.open_target
  set U₄ : Set Plane := {x | x 0 < τa - ρ} ∪ {x | τb + ρ < x 0} ∪ σ ⁻¹' (e '' P) with hU₄
  have hU₄open : IsOpen U₄ :=
    ((isOpen_lt (Schoenflies.Plane.continuous_coord 0) continuous_const).union
      (isOpen_lt continuous_const (Schoenflies.Plane.continuous_coord 0))).union
      (hσs.continuous.isOpen_preimage _ hOopen)
  have hmkRo : ∀ t, τa - 3 * ρ < t → t < τb + 3 * ρ → Plane.mk t 0 ∈ Ro := fun t h1 h2 =>
    show τa - 3 * ρ < t ∧ t < τb + 3 * ρ ∧ -W < (0 : ℝ) ∧ (0 : ℝ) < W
    from ⟨h1, h2, by linarith, hW⟩
  have hsU₃₄ : s ⊆ U₃ ∩ U₄ := by
    rintro _ ⟨t, ht, rfl⟩
    rcases lt_or_ge t (τa - ρ) with h1 | h1
    · have hmem := hmkRo t (by linarith [ht.1]) (by linarith)
      have hσe : σ (Plane.mk t 0) = κe (Plane.mk t 0) := by
        rw [hσea _ (show t ≤ τa - ρ from h1.le) (hball _ _ (show |t - τa| + |(0 : ℝ)| < 4 * ρ by
          rw [abs_zero, add_zero, abs_lt]; constructor <;> linarith [ht.1])), hκee hmem]
      refine ⟨?_, Or.inl (Or.inl (show t < τa - ρ from h1))⟩
      change σ (Plane.mk t 0) ∈ κe.target
      rw [hσe]
      exact κe.map_source (hκes ▸ hmem)
    rcases lt_or_ge (τb + ρ) t with h2 | h2
    · have hmem := hmkRo t (by linarith) (by linarith [ht.2])
      have hσe : σ (Plane.mk t 0) = κe (Plane.mk t 0) := by
        rw [hσeb _ (show τb + ρ ≤ t from h2.le) (hball _ _ (show |t - τb| + |(0 : ℝ)| < 4 * ρ by
          rw [abs_zero, add_zero, abs_lt]; constructor <;> linarith [ht.2])), hκee hmem]
      refine ⟨?_, Or.inl (Or.inr (show τb + ρ < t from h2))⟩
      change σ (Plane.mk t 0) ∈ κe.target
      rw [hσe]
      exact κe.map_source (hκes ▸ hmem)
    · have hγP : σ (Plane.mk t 0) ∈ e '' P := by
        rw [hσmk]
        exact hγO t ⟨h1, h2⟩
      exact ⟨hOt hγP, Or.inr hγP⟩
  set V : Set Plane := U₁ ∩ U₂ ∩ (U₃ ∩ U₄) with hV
  have hVopen : IsOpen V := (hU₁.inter hU₂open).inter (hU₃open.inter hU₄open)
  have hsV : s ⊆ V := fun x hx => ⟨⟨hsU₁ hx, hsU₂ hx⟩, hsU₃₄ hx⟩
  obtain ⟨δ₀, hδ₀, hthick⟩ := hsc.exists_thickening_subset_open hVopen hsV
  set δ : ℝ := min (δ₀ / 2) (min (ρ / 2) (W / 2)) with hδdef
  have hδpos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδδ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδρ : δ ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδW : δ ≤ W / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set T := planeRect α₂ β₂ (-δ) δ with hT
  have hTV : T ⊆ V := by
    intro x hx
    refine hthick (Metric.mem_thickening_iff.mpr ⟨Plane.mk (x 0) 0, ⟨x 0, ⟨hx.1, hx.2.1⟩, rfl⟩,
      lt_of_le_of_lt (planeDist_le_abs_add_abs _ _) ?_⟩)
    change |x 0 - x 0| + |x 1 - 0| < δ₀
    rw [sub_self, abs_zero, zero_add, sub_zero]
    have : |x 1| ≤ δ := abs_le.mpr ⟨hx.2.2.1, hx.2.2.2⟩
    linarith
  have hTRo : T ⊆ Ro := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
  let g : Plane → Plane := fun x => κe.symm (σ x)
  have hgc : ContinuousOn g V :=
    κe.continuousOn_symm.comp hσs.continuous.continuousOn fun x hx => hx.2.1
  have hginj : InjOn g V := by
    intro x hx y hy hxy
    have h1 : σ x = σ y := κe.symm.injOn hx.2.1 hy.2.1 hxy
    exact hU₁inj hx.1.1 hy.1.1 h1
  obtain ⟨κg, hκgs, hκgg⟩ := exists_openPartialHomeomorph_of_continuousOn_injOn hVopen hgc hginj
  have hαβ₂ : α₂ < β₂ := by linarith
  have hTc : IsCompact T := isCompact_planeRect hαβ₂ (by linarith)
  have hTint : (interior T).Nonempty := by
    rw [hT, interior_planeRect hαβ₂ (by linarith)]
    exact ⟨Plane.mk ((α₂ + β₂) / 2) 0, show α₂ < (α₂ + β₂) / 2 ∧ (α₂ + β₂) / 2 < β₂ ∧
      -δ < (0 : ℝ) ∧ (0 : ℝ) < δ from ⟨by linarith, by linarith, by linarith, hδpos⟩⟩
  obtain ⟨F, hFκ⟩ := OpenPartialHomeomorph.exists_homeomorph_eqOn_of_isJordanCurve_frontier κg hTc
    (isJordanCurve_frontier_planeRect hαβ₂ (by linarith)) hTint (hκgs ▸ hTV)
  have hFg : ∀ x ∈ T, F x = κe.symm (σ x) := fun x hx => (hFκ hx).trans (hκgg (hTV hx))
  have hFid : ∀ x ∈ T, (x 0 ≤ τa - ρ ∨ τb + ρ ≤ x 0) → F x = x := by
    intro x hx h
    have hxRo := hTRo hx
    have hx1 : |x 1| ≤ δ := abs_le.mpr ⟨hx.2.2.1, hx.2.2.2⟩
    rw [hFg x hx]
    rcases h with h | h
    · have hxb : x ∈ ball pa (4 * ρ) := hball _ _ (by
        rw [abs_of_nonpos (by linarith)]
        linarith [hx.1])
      rw [hσea x h hxb, ← hκee hxRo]
      exact κe.left_inv (hκes ▸ hxRo)
    · have hxb : x ∈ ball pb (4 * ρ) := hball _ _ (by
        rw [abs_of_nonneg (by linarith)]
        linarith [hx.2.1])
      rw [hσeb x h hxb, ← hκee hxRo]
      exact κe.left_inv (hκes ▸ hxRo)
  have hFmid : ∀ x ∈ T, τa - ρ ≤ x 0 → x 0 ≤ τb + ρ → F x ∈ P := by
    intro x hx h1 h2
    rw [hFg x hx]
    rcases (hTV hx).2.2 with (h3 | h3) | h3
    · exact absurd h3 (not_lt.mpr h1)
    · exact absurd h3 (not_lt.mpr h2)
    · obtain ⟨y, hy, hye⟩ := h3
      rw [← hye, ← hκee (hPRo hy), κe.left_inv (hκes ▸ hPRo hy)]
      exact hy
  obtain ⟨H, hHF, hHid⟩ := exists_homeomorph_eqOn_strip (α := α₂) (β := β₂) (δ := δ) (W := W)
    (η := ρ / 2) (by linarith) (by linarith) hδpos (by linarith) F
    (fun x hx h => hFid x hx (by
      rcases h with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)))
    (fun x hx h1 h2 => by
      rcases lt_or_ge (x 0) (τa - ρ) with h3 | h3
      · rw [hFid x hx (Or.inl h3.le)]
        exact ⟨h1, h2, by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
      rcases lt_or_ge (τb + ρ) (x 0) with h4 | h4
      · rw [hFid x hx (Or.inr h4.le)]
        exact ⟨h1, h2, by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
      have := hFmid x hx h3 h4
      exact ⟨by linarith [this.1], by linarith [this.2.1], this.2.2.1, this.2.2.2⟩)
    (fun x hx h1 h2 => by
      rcases lt_or_ge (x 0) (τa - ρ) with h3 | h3
      · rw [hFid x hx (Or.inl h3.le)]
        linarith
      rcases lt_or_ge (τb + ρ) (x 0) with h4 | h4
      · rw [hFid x hx (Or.inr h4.le)]
        linarith
      have := hFmid x hx h3 h4
      linarith [this.1])
  have hends : ∀ x : Plane, |x 1| < δ → (x 0 ≤ τa - ρ ∨ τb + ρ ≤ x 0) → H x = x := by
    intro x hx1 h
    by_cases hx : x ∈ planeOpenRect α₂ β₂ (-W) W
    · have hxT : x ∈ T := ⟨hx.1.le, hx.2.1.le, by linarith [(abs_lt.mp hx1).1],
        by linarith [(abs_lt.mp hx1).2]⟩
      rw [hHF hxT]
      exact hFid x hxT h
    · exact hHid hx
  refine ⟨H, fun x hx => hHid fun hx' => hx ⟨by linarith [hx'.1], by linarith [hx'.2.1],
    hx'.2.2.1, hx'.2.2.2⟩, δ, hδpos, hends, ?_⟩
  have key : ∀ x ∈ planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-δ) δ, ∃ φ : Plane → Plane,
      (e ∘ H) =ᶠ[𝓝 x] φ ∧ ContDiffAt ℝ ∞ φ x ∧
        LinearMap.det (fderiv ℝ φ x : Plane →ₗ[ℝ] Plane) ≠ 0 := by
    intro x hx
    rcases lt_or_ge (x 0) (τa - ρ) with h1 | h1
    · refine ⟨fun y => e pa + A (y - pa), ?_,
        (contDiff_const.add (A.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffAt, ?_⟩
      · have hN : IsOpen (planeOpenRect (τa - 3 * ρ) (τa - ρ) (-δ) δ) :=
          isOpen_planeOpenRect _ _ _ _
        refine Filter.eventuallyEq_of_mem (hN.mem_nhds ⟨hx.1, h1, hx.2.2.1, hx.2.2.2⟩) ?_
        intro y hy
        have hy1 : |y 1| < δ := abs_lt.mpr ⟨hy.2.2.1, hy.2.2.2⟩
        change e (H y) = _
        rw [hends y hy1 (Or.inl hy.2.1.le)]
        refine hea y (hball _ _ ?_)
        rw [abs_of_nonpos (by linarith [hy.2.1])]
        linarith [hy.1]
      · have hd : HasFDerivAt (fun y : Plane => e pa + A (y - pa)) A x := by
          have h3 := A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const pa)
          rw [ContinuousLinearMap.comp_id] at h3
          exact h3.const_add _
        rw [hd.fderiv]
        exact hA
    rcases lt_or_ge (τb + ρ) (x 0) with h2 | h2
    · refine ⟨fun y => e pb + B (y - pb), ?_,
        (contDiff_const.add (B.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffAt, ?_⟩
      · have hN : IsOpen (planeOpenRect (τb + ρ) (τb + 3 * ρ) (-δ) δ) :=
          isOpen_planeOpenRect _ _ _ _
        refine Filter.eventuallyEq_of_mem (hN.mem_nhds ⟨h2, hx.2.1, hx.2.2.1, hx.2.2.2⟩) ?_
        intro y hy
        have hy1 : |y 1| < δ := abs_lt.mpr ⟨hy.2.2.1, hy.2.2.2⟩
        change e (H y) = _
        rw [hends y hy1 (Or.inr hy.1.le)]
        refine heb y (hball _ _ ?_)
        rw [abs_of_nonneg (by linarith [hy.1])]
        linarith [hy.2.1]
      · have hd : HasFDerivAt (fun y : Plane => e pb + B (y - pb)) B x := by
          have h3 := B.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const pb)
          rw [ContinuousLinearMap.comp_id] at h3
          exact h3.const_add _
        rw [hd.fderiv]
        exact hB
    · have hN : IsOpen (planeOpenRect α₂ β₂ (-δ) δ) := isOpen_planeOpenRect _ _ _ _
      have hxN : x ∈ planeOpenRect α₂ β₂ (-δ) δ :=
        ⟨by linarith, by linarith, hx.2.2.1, hx.2.2.2⟩
      have hNT : planeOpenRect α₂ β₂ (-δ) δ ⊆ T :=
        fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.1.le, hy.2.2.2.le⟩
      refine ⟨σ, Filter.eventuallyEq_of_mem (hN.mem_nhds hxN) fun y hy => ?_,
        hσs.contDiffAt, ?_⟩
      · change e (H y) = σ y
        have hyT := hNT hy
        have hyt : σ y ∈ κe.target := (hTV hyT).2.1
        rw [hHF hyT, hFg y hyT, ← hκee (hκes ▸ κe.map_target hyt), κe.right_inv hyt]
      · rw [hσdet]
        exact (hTV (hNT hxN)).1.2
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨φ, h1, h2, -⟩ := key x hx
    exact (h2.congr_of_eventuallyEq h1).contDiffWithinAt
  · obtain ⟨φ, h1, -, h3⟩ := key x hx
    rw [h1.fderiv_eq]
    exact h3

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/PlanarTubeSmoothing.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/PolarStrip.lean ======
section


open Set Metric Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies (Plane)

noncomputable def polarStripMap (x : Plane) : Plane :=
  (3 / 2 + x 1) • Plane.mk (Real.cos (x 0)) (Real.sin (x 0))

theorem polarStripMap_apply_zero (x : Plane) :
    polarStripMap x 0 = (3 / 2 + x 1) * Real.cos (x 0) := by
  simp [polarStripMap]

theorem polarStripMap_apply_one (x : Plane) :
    polarStripMap x 1 = (3 / 2 + x 1) * Real.sin (x 0) := by
  simp [polarStripMap]

theorem norm_planeMk_cos_sin (t : ℝ) : ‖Plane.mk (Real.cos t) (Real.sin t)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]

theorem norm_polarStripMap (x : Plane) : ‖polarStripMap x‖ = |3 / 2 + x 1| := by
  rw [polarStripMap, norm_smul, norm_planeMk_cos_sin, mul_one, Real.norm_eq_abs]

theorem contDiff_polarStripMap : ContDiff ℝ ∞ polarStripMap := by
  have h0 : ContDiff ℝ ∞ fun x : Plane => (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) x :=
    ContinuousLinearMap.contDiff _
  have h1 : ContDiff ℝ ∞ fun x : Plane => (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) x :=
    ContinuousLinearMap.contDiff _
  have hmk : ∀ x : Plane, Plane.mk (Real.cos (x 0)) (Real.sin (x 0)) =
      Real.cos (x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.sin (x 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    fun x => planeMk_eq_smul_add _ _
  have hc : ContDiff ℝ ∞ fun x : Plane =>
      Real.cos ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) x) :=
    Real.contDiff_cos.comp h0
  have hs : ContDiff ℝ ∞ fun x : Plane =>
      Real.sin ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) x) :=
    Real.contDiff_sin.comp h0
  have hu : ContDiff ℝ ∞ fun x : Plane =>
      Real.cos ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) x) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.sin ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) x) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    (hc.smul contDiff_const).add (hs.smul contDiff_const)
  have hr : ContDiff ℝ ∞ fun x : Plane =>
      3 / 2 + (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) x :=
    contDiff_const.add h1
  have heq : polarStripMap = fun x : Plane =>
      (3 / 2 + (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) x) •
        (Real.cos ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) x) •
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          Real.sin ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) x) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    funext x
    rw [polarStripMap, hmk]
    rfl
  rw [heq]
  exact hr.smul hu

theorem det_fderiv_polarStripMap (x : Plane) :
    LinearMap.det (fderiv ℝ polarStripMap x : Plane →ₗ[ℝ] Plane) = -(3 / 2 + x 1) := by
  let π₀ : Plane →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : Plane →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let e₀ : Plane := EuclideanSpace.single 0 1
  let e₁ : Plane := EuclideanSpace.single 1 1
  have hc := ((Real.hasDerivAt_cos (π₀ x)).hasFDerivAt.comp x π₀.hasFDerivAt).smul_const e₀
  have hs := ((Real.hasDerivAt_sin (π₀ x)).hasFDerivAt.comp x π₀.hasFDerivAt).smul_const e₁
  have hr := (π₁.hasFDerivAt (x := x)).const_add (3 / 2 : ℝ)
  have h := hr.smul (hc.add hs)
  have hfun : polarStripMap = fun y : Plane =>
      (3 / 2 + π₁ y) • (Real.cos (π₀ y) • e₀ + Real.sin (π₀ y) • e₁) := by
    funext y
    rw [polarStripMap, planeMk_eq_smul_add]
    rfl
  have h2 := h.congr_of_eventuallyEq (f₁ := polarStripMap)
    (Filter.Eventually.of_forall fun y => congrFun hfun y)
  rw [h2.fderiv, det_eq_planeDet]
  simp [π₀, π₁, e₀, e₁, Schoenflies.Plane.det]
  have h3 := Real.sin_sq_add_cos_sq (x 0)
  linear_combination (-(3 / 2 + x 1)) * h3

theorem polarStripMap_injective_of_abs_sub_lt {x y : Plane} (hx : |x 1| < 3 / 2)
    (hy : |y 1| < 3 / 2) (hxy : |x 0 - y 0| < 2 * Real.pi) (h : polarStripMap x = polarStripMap y) :
    x = y := by
  have hx' : 0 < 3 / 2 + x 1 := by linarith [neg_abs_le (x 1)]
  have hy' : 0 < 3 / 2 + y 1 := by linarith [neg_abs_le (y 1)]
  have hn := congrArg norm h
  rw [norm_polarStripMap, norm_polarStripMap, abs_of_pos hx', abs_of_pos hy'] at hn
  have h1 : x 1 = y 1 := by linarith
  have hc : Real.cos (x 0) = Real.cos (y 0) := by
    have := congrArg (fun v : Plane => v 0) h
    simp only [polarStripMap_apply_zero, h1] at this
    exact mul_left_cancel₀ hy'.ne' this
  have hs : Real.sin (x 0) = Real.sin (y 0) := by
    have := congrArg (fun v : Plane => v 1) h
    simp only [polarStripMap_apply_one, h1] at this
    exact mul_left_cancel₀ hy'.ne' this
  have hc' := Real.cos_sub_cos (x 0) (y 0)
  have hs' := Real.sin_sub_sin (x 0) (y 0)
  rw [hc, sub_self] at hc'
  rw [hs, sub_self] at hs'
  have hd : Real.sin ((x 0 - y 0) / 2) = 0 := by
    by_contra hne
    have ha : Real.sin ((x 0 + y 0) / 2) = 0 := by
      have := hc'.symm
      rcases mul_eq_zero.mp this with h3 | h3
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · norm_num at h4
        · exact h4
      · exact absurd h3 hne
    have hb : Real.cos ((x 0 + y 0) / 2) = 0 := by
      have := hs'.symm
      rcases mul_eq_zero.mp this with h3 | h3
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · norm_num at h4
        · exact absurd h4 hne
      · exact h3
    have := Real.sin_sq_add_cos_sq ((x 0 + y 0) / 2)
    rw [ha, hb] at this
    norm_num at this
  have hlt := abs_lt.mp hxy
  have h0 : (x 0 - y 0) / 2 = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp hd
  ext i
  fin_cases i
  · change x 0 = y 0
    linarith
  · exact h1

theorem exists_polarStripMap_eq {w : Plane} (hw : 0 < ‖w‖) :
    ∃ t ∈ Ico (0 : ℝ) (2 * Real.pi),
      polarStripMap (Plane.mk t (‖w‖ - 3 / 2)) = w := by
  set u0 := w 0 / ‖w‖ with hu0
  set u1 := w 1 / ‖w‖ with hu1
  have hsq : u0 ^ 2 + u1 ^ 2 = 1 := by
    have hn := EuclideanSpace.norm_eq w
    rw [Fin.sum_univ_two] at hn
    have h2 : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
      rw [hn, Real.sq_sqrt (by positivity), Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    rw [hu0, hu1, div_pow, div_pow, ← add_div, ← h2, div_self (by positivity)]
  have hu0le : -1 ≤ u0 ∧ u0 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg u1, sq_nonneg (u0 + 1), sq_nonneg (u0 - 1)]
  have hpi := Real.pi_pos
  have key : ∃ t ∈ Ico (0 : ℝ) (2 * Real.pi), Real.cos t = u0 ∧ Real.sin t = u1 := by
    rcases le_or_gt 0 u1 with h | h
    · refine ⟨Real.arccos u0, ⟨Real.arccos_nonneg _, by linarith [Real.arccos_le_pi u0]⟩,
        Real.cos_arccos hu0le.1 hu0le.2, ?_⟩
      rw [Real.sin_arccos]
      have : 1 - u0 ^ 2 = u1 ^ 2 := by linarith
      rw [this, Real.sqrt_sq h]
    · refine ⟨2 * Real.pi - Real.arccos u0, ⟨by linarith [Real.arccos_le_pi u0], ?_⟩, ?_, ?_⟩
      · have hpos : 0 < Real.arccos u0 := by
          rw [Real.arccos_pos]
          by_contra hge
          have h1 : u0 = 1 := le_antisymm hu0le.2 (not_lt.mp hge)
          rw [h1] at hsq
          nlinarith
        linarith
      · rw [Real.cos_two_pi_sub, Real.cos_arccos hu0le.1 hu0le.2]
      · rw [Real.sin_two_pi_sub, Real.sin_arccos]
        have : 1 - u0 ^ 2 = (-u1) ^ 2 := by linarith
        rw [this, Real.sqrt_sq (by linarith)]
        ring
  obtain ⟨t, ht, hc, hs⟩ := key
  refine ⟨t, ht, ?_⟩
  ext i
  fin_cases i
  · change polarStripMap (Plane.mk t (‖w‖ - 3 / 2)) 0 = w 0
    rw [polarStripMap_apply_zero]
    change (3 / 2 + (‖w‖ - 3 / 2)) * Real.cos t = w 0
    rw [hc, hu0]
    field_simp
    ring
  · change polarStripMap (Plane.mk t (‖w‖ - 3 / 2)) 1 = w 1
    rw [polarStripMap_apply_one]
    change (3 / 2 + (‖w‖ - 3 / 2)) * Real.sin t = w 1
    rw [hs, hu1]
    field_simp
    ring

theorem polarStripMap_two_pi_zero :
    polarStripMap (Plane.mk (2 * Real.pi) 0) = polarStripMap (Plane.mk 0 0) := by
  simp [polarStripMap]

theorem exists_openPartialHomeomorph_contDiffOn_symm {f : Plane → Plane} {V : Set Plane}
    (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V)
    (hdet : ∀ z ∈ V, LinearMap.det (fderiv ℝ f z : Plane →ₗ[ℝ] Plane) ≠ 0) {x : Plane}
    (hx : x ∈ V) :
    ∃ Λ : OpenPartialHomeomorph Plane Plane, x ∈ Λ.source ∧ Λ.source ⊆ V ∧ EqOn Λ f Λ.source ∧
      ContDiffOn ℝ ∞ Λ.symm Λ.target := by
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hV.mem_nhds hx)
  have hstrict : HasStrictFDerivAt f
      (((fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero (hdet x hx) : Plane ≃L[ℝ] Plane) :
        Plane →L[ℝ] Plane) x := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hfx.hasStrictFDerivAt_fderiv (by simp)
  let T := hstrict.toOpenPartialHomeomorph f
  let Λ := T.restr V
  have hΛs : Λ.source = T.source ∩ V := by
    rw [OpenPartialHomeomorph.restr_source, hV.interior_eq]
  have hΛf : EqOn Λ f Λ.source := fun z _ => by
    change T z = f z
    rw [hstrict.toOpenPartialHomeomorph_coe]
  refine ⟨Λ, by rw [hΛs]; exact ⟨hstrict.mem_toOpenPartialHomeomorph_source, hx⟩,
    by rw [hΛs]; exact inter_subset_right, hΛf, fun a ha => ?_⟩
  have hsa : Λ.symm a ∈ Λ.source := Λ.map_target ha
  have hsaV : Λ.symm a ∈ V := by
    rw [hΛs] at hsa
    exact hsa.2
  have hev : (Λ : Plane → Plane) =ᶠ[𝓝 (Λ.symm a)] f :=
    Filter.eventuallyEq_of_mem (Λ.open_source.mem_nhds hsa) hΛf
  have hcd : ContDiffAt ℝ ∞ f (Λ.symm a) := hf.contDiffAt (hV.mem_nhds hsaV)
  have hd : HasFDerivAt (Λ : Plane → Plane)
      (((fderiv ℝ f (Λ.symm a)).toContinuousLinearEquivOfDetNeZero (hdet _ hsaV) :
        Plane ≃L[ℝ] Plane) : Plane →L[ℝ] Plane) (Λ.symm a) := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact ((hcd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev
  exact (Λ.contDiffAt_symm ha hd (hcd.congr_of_eventuallyEq hev)).contDiffWithinAt

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/PolarStrip.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/PlanarArcSmoothing.lean ======
section


open Set Metric Filter
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies (Plane)

theorem det_fderiv_comp_ne_zero {f g : Plane → Plane} {x : Plane} (hg : DifferentiableAt ℝ g x)
    (hf : DifferentiableAt ℝ f (g x))
    (h1 : LinearMap.det (fderiv ℝ g x : Plane →ₗ[ℝ] Plane) ≠ 0)
    (h2 : LinearMap.det (fderiv ℝ f (g x) : Plane →ₗ[ℝ] Plane) ≠ 0) :
    LinearMap.det (fderiv ℝ (f ∘ g) x : Plane →ₗ[ℝ] Plane) ≠ 0 := by
  rw [fderiv_comp x hf hg]
  change LinearMap.det ((fderiv ℝ f (g x) : Plane →ₗ[ℝ] Plane).comp
    (fderiv ℝ g x : Plane →ₗ[ℝ] Plane)) ≠ 0
  rw [LinearMap.det_comp]
  exact mul_ne_zero h2 h1

theorem det_fderiv_diffeomorph_ne_zero
    (J : Diffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) Plane Plane ∞) (x : Plane) :
    LinearMap.det (fderiv ℝ J x : Plane →ₗ[ℝ] Plane) ≠ 0 := by
  have hJ : ContDiff ℝ ∞ J := contMDiff_iff_contDiff.mp J.contMDiff
  have hJs : ContDiff ℝ ∞ J.symm := contMDiff_iff_contDiff.mp J.symm.contMDiff
  have hc : (J.symm : Plane → Plane) ∘ J = id := funext fun y => J.symm_apply_apply y
  have h := fderiv_comp x (hJs.differentiable (by simp) (J x)) (hJ.differentiable (by simp) x)
  rw [hc, fderiv_id] at h
  have hd : LinearMap.det (((fderiv ℝ J.symm (J x)).comp (fderiv ℝ J x) : Plane →L[ℝ] Plane) :
      Plane →ₗ[ℝ] Plane) = 1 := by
    rw [← h, ContinuousLinearMap.coe_id, LinearMap.det_id]
  change LinearMap.det ((fderiv ℝ J.symm (J x) : Plane →ₗ[ℝ] Plane).comp
    (fderiv ℝ J x : Plane →ₗ[ℝ] Plane)) = 1 at hd
  rw [LinearMap.det_comp] at hd
  intro h0
  rw [h0, mul_zero] at hd
  exact zero_ne_one hd

theorem planeAbsSub_le_dist (x y : Plane) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h := Finset.single_le_sum (f := fun j => dist (x j) (y j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.dist_eq, sq_abs] at h
  exact h

theorem exists_isotopy_eqOn_compl_planeOpenRect {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (h : Plane ≃ₜ Plane) (hh : EqOn h id (planeOpenRect a b c d)ᶜ) :
    ∃ D : ℝ → Plane ≃ₜ Plane, Continuous (fun q : ℝ × Plane => D q.1 q.2) ∧
      Continuous (fun q : ℝ × Plane => (D q.1).symm q.2) ∧ D 0 = Homeomorph.refl Plane ∧
      D 1 = h ∧ ∀ t, EqOn (D t) id (planeOpenRect a b c d)ᶜ ∧
        EqOn (D t).symm id (planeOpenRect a b c d)ᶜ := by
  set s := planeOpenRect a b c d with hs
  have hso : IsOpen s := isOpen_planeOpenRect a b c d
  have hne : (interior s).Nonempty := by
    rw [hso.interior_eq]
    exact ⟨Plane.mk ((a + b) / 2) ((c + d) / 2),
      show a < (a + b) / 2 ∧ (a + b) / 2 < b ∧ c < (c + d) / 2 ∧ (c + d) / 2 < d from
        ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  have hbd : Bornology.IsBounded s := (isCompact_planeRect hab hcd).isBounded.subset
    fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩
  obtain ⟨Γ, hΓi, -, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall (convex_planeOpenRect a b c d)
      hne hbd
  rw [hso.interior_eq] at hΓi
  have hout : ∀ y, y ∉ ball (0 : Plane) 1 → Γ.symm y ∉ s := by
    intro y hy hs'
    apply hy
    rw [← hΓi]
    exact ⟨Γ.symm y, hs', Γ.apply_symm_apply y⟩
  have hin : ∀ x, x ∉ s → Γ x ∉ ball (0 : Plane) 1 := by
    intro x hx hb
    rw [← hΓi] at hb
    obtain ⟨z, hz, hzx⟩ := hb
    rw [Γ.injective hzx] at hz
    exact hx hz
  let f : Plane ≃ₜ Plane := Γ.symm.trans (h.trans Γ)
  have hf : EqOn f id (ball (0 : Plane) 1)ᶜ := by
    intro y hy
    change Γ (h (Γ.symm y)) = y
    rw [hh (hout y hy), id, Γ.apply_symm_apply]
  obtain ⟨H, hHc, hHi, hH0, hH1, hHfix, -, -⟩ := Homeomorph.alexander_trick f zero_le_one hf
  refine ⟨fun t => Γ.trans ((H t).trans Γ.symm), ?_, ?_, ?_, ?_,
    fun t => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · exact Γ.symm.continuous.comp
      (hHc.comp (continuous_fst.prodMk (Γ.continuous.comp continuous_snd)))
  · exact Γ.symm.continuous.comp
      (hHi.comp (continuous_fst.prodMk (Γ.continuous.comp continuous_snd)))
  · refine Homeomorph.ext fun x => ?_
    change Γ.symm (H 0 (Γ x)) = x
    rw [hH0]
    exact Γ.symm_apply_apply x
  · refine Homeomorph.ext fun x => ?_
    change Γ.symm (H 1 (Γ x)) = h x
    rw [hH1]
    change Γ.symm (Γ (h (Γ.symm (Γ x)))) = h x
    rw [Γ.symm_apply_apply, Γ.symm_apply_apply]
  · change Γ.symm (H t (Γ x)) = x
    rw [(hHfix t).1 (hin x hx), id, Γ.symm_apply_apply]
  · change Γ.symm ((H t).symm (Γ x)) = x
    rw [(hHfix t).2 (hin x hx), id, Γ.symm_apply_apply]

theorem exists_homeomorph_smooth_arc {e : Plane → Plane} {τa τb ρ₀ W : ℝ} (hρ₀ : 0 < ρ₀)
    (hW : 0 < W) (hab : τa + 2 * ρ₀ < τb - 2 * ρ₀)
    (hcont : ContinuousOn e (planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W))
    (hinj : InjOn e (planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W))
    {Va Vb : Set Plane} (hVa : IsOpen Va) (hVb : IsOpen Vb) (hpa : Plane.mk τa 0 ∈ Va)
    (hpb : Plane.mk τb 0 ∈ Vb) (hsa : ContDiffOn ℝ ∞ e Va) (hsb : ContDiffOn ℝ ∞ e Vb)
    (hda : ∀ x ∈ Va, LinearMap.det (fderiv ℝ e x : Plane →ₗ[ℝ] Plane) ≠ 0)
    (hdb : ∀ x ∈ Vb, LinearMap.det (fderiv ℝ e x : Plane →ₗ[ℝ] Plane) ≠ 0) :
    ∃ ρ > 0, ρ ≤ ρ₀ ∧ ∃ h : Plane ≃ₜ Plane,
      EqOn h id (planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-W) W)ᶜ ∧
      ∃ δ > 0, δ < W ∧ (∀ x : Plane, |x 1| < δ → (x 0 ≤ τa - ρ ∨ τb + ρ ≤ x 0) → h x = x) ∧
        ContDiffOn ℝ ∞ (e ∘ h) (planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-δ) δ) ∧
        ∀ x ∈ planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-δ) δ,
          LinearMap.det (fderiv ℝ (e ∘ h) x : Plane →ₗ[ℝ] Plane) ≠ 0 := by
  classical
  set pa : Plane := Plane.mk τa 0 with hpadef
  set pb : Plane := Plane.mk τb 0 with hpbdef
  set R₀ := planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W with hR₀
  have hinvOf : ∀ (L : Plane →L[ℝ] Plane), LinearMap.det (L : Plane →ₗ[ℝ] Plane) ≠ 0 →
      L.IsInvertible := fun L hL =>
    ⟨L.toContinuousLinearEquivOfDetNeZero hL, by simp⟩
  obtain ⟨Ja, -, -, -, -, ra, hra, hJa⟩ := exists_diffeomorph_affine_near hVa hsa
    (fun x hx => hinvOf _ (hda x hx)) hpa isOpen_univ (mem_univ _)
  set r₁ : ℝ := min ra (min ρ₀ W) / 2 with hr₁
  have hr₁pos : 0 < r₁ := by positivity
  have hr₁a : r₁ < ra := by
    have : min ra (min ρ₀ W) ≤ ra := min_le_left _ _
    linarith
  have hr₁ρ : r₁ ≤ ρ₀ / 2 := by
    have : min ra (min ρ₀ W) ≤ ρ₀ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hr₁W : r₁ ≤ W / 2 := by
    have : min ra (min ρ₀ W) ≤ W := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hballR : ∀ x ∈ closedBall pa r₁, x ∈ R₀ := by
    intro x hx
    have h0 := (planeAbsSub_le_dist x pa 0).trans (mem_closedBall.mp hx)
    have h1 := (planeAbsSub_le_dist x pa 1).trans (mem_closedBall.mp hx)
    rw [abs_le] at h0 h1
    simp only [hpadef, Schoenflies.Plane.mk_zero, Schoenflies.Plane.mk_one] at h0 h1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hpbR : pb ∈ R₀ :=
    show τa - 3 * ρ₀ ≤ τb ∧ τb ≤ τb + 3 * ρ₀ ∧ -W ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ W from
      ⟨by linarith, by linarith, by linarith, hW.le⟩
  have hJas : ContDiff ℝ ∞ (Ja.symm : Plane → Plane) := contMDiff_iff_contDiff.mp Ja.symm.contMDiff
  have hJa' : ContDiff ℝ ∞ (Ja : Plane → Plane) := contMDiff_iff_contDiff.mp Ja.contMDiff
  set e₁ : Plane → Plane := fun x => Ja.symm (e x) with he₁
  have he₁c : ContinuousOn e₁ R₀ := Ja.symm.continuous.comp_continuousOn hcont
  have he₁i : InjOn e₁ R₀ := fun x hx y hy hxy => hinj hx hy (Ja.symm.injective hxy)
  set N : Set Plane := (e₁ '' closedBall pa r₁)ᶜ with hNdef
  have hNopen : IsOpen N :=
    ((isCompact_closedBall pa r₁).image_of_continuousOn
      (he₁c.mono hballR)).isClosed.isOpen_compl
  have hpbN : e₁ pb ∈ N := by
    rintro ⟨z, hz, hze⟩
    have := he₁i (hballR z hz) hpbR hze
    have hd : dist pb pa ≤ r₁ := by rw [← this]; exact mem_closedBall.mp hz
    have h0 := (planeAbsSub_le_dist pb pa 0).trans hd
    simp only [hpadef, hpbdef, Schoenflies.Plane.mk_zero] at h0
    rw [abs_of_pos (by linarith)] at h0
    linarith
  have hsb₁ : ContDiffOn ℝ ∞ e₁ Vb := hJas.comp_contDiffOn hsb
  have hdb₁ : ∀ x ∈ Vb, LinearMap.det (fderiv ℝ e₁ x : Plane →ₗ[ℝ] Plane) ≠ 0 := by
    intro x hx
    exact det_fderiv_comp_ne_zero (f := Ja.symm) (g := e)
      ((hsb.contDiffAt (hVb.mem_nhds hx)).differentiableAt (by simp))
      (hJas.differentiable (by simp) _) (hdb x hx) (det_fderiv_diffeomorph_ne_zero Ja.symm _)
  obtain ⟨Jb, Kb, -, hKbN, hJbfix, rb, hrb, hJb⟩ := exists_diffeomorph_affine_near hVb hsb₁
    (fun x hx => hinvOf _ (hdb₁ x hx)) hpb hNopen hpbN
  have hJbs : ContDiff ℝ ∞ (Jb.symm : Plane → Plane) := contMDiff_iff_contDiff.mp Jb.symm.contMDiff
  have hJb' : ContDiff ℝ ∞ (Jb : Plane → Plane) := contMDiff_iff_contDiff.mp Jb.contMDiff
  set e' : Plane → Plane := fun x => Jb.symm (e₁ x) with he'
  set ρ : ℝ := min ρ₀ (min (r₁ / 4) (rb / 4)) with hρdef
  have hρpos : 0 < ρ := lt_min hρ₀ (lt_min (by linarith) (by linarith))
  have hρρ₀ : ρ ≤ ρ₀ := min_le_left _ _
  have hρr₁ : ρ ≤ r₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρrb : ρ ≤ rb / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set A : Plane →L[ℝ] Plane := fderiv ℝ e pa with hAdef
  set B : Plane →L[ℝ] Plane := fderiv ℝ e₁ pb with hBdef
  have he₁a : ∀ x ∈ ball pa ra, e₁ x = e pa + A (x - pa) := fun x hx => hJa x hx
  have hea' : ∀ x ∈ ball pa (4 * ρ), e' x = e' pa + A (x - pa) := by
    have hfixa : ∀ x ∈ ball pa (4 * ρ), e' x = e₁ x := by
      intro x hx
      have hxc : x ∈ closedBall pa r₁ :=
        ball_subset_closedBall (ball_subset_ball (by linarith) hx)
      have hnot : e₁ x ∉ Kb := fun hk => hKbN hk ⟨x, hxc, rfl⟩
      exact (hJbfix _ hnot).2
    intro x hx
    have hpa4 : pa ∈ ball pa (4 * ρ) := mem_ball_self (by linarith)
    rw [hfixa x hx, hfixa pa hpa4, he₁a x (ball_subset_ball (by linarith) hx),
      he₁a pa (mem_ball_self hra), sub_self, map_zero, add_zero]
  have heb' : ∀ x ∈ ball pb (4 * ρ), e' x = e' pb + B (x - pb) := by
    intro x hx
    have hx' : x ∈ ball pb rb := ball_subset_ball (by linarith) hx
    change Jb.symm (e₁ x) = Jb.symm (e₁ pb) + B (x - pb)
    rw [hJb x hx', hJb pb (mem_ball_self hrb), sub_self, map_zero, add_zero]
  have hA : LinearMap.det (A : Plane →ₗ[ℝ] Plane) ≠ 0 := hda pa hpa
  have hB : LinearMap.det (B : Plane →ₗ[ℝ] Plane) ≠ 0 := hdb₁ pb hpb
  have hRρ : planeRect (τa - 3 * ρ) (τb + 3 * ρ) (-W) W ⊆ R₀ := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2.1, hx.2.2.2⟩
  have he'c : ContinuousOn e' (planeRect (τa - 3 * ρ) (τb + 3 * ρ) (-W) W) :=
    Jb.symm.continuous.comp_continuousOn (he₁c.mono hRρ)
  have he'i : InjOn e' (planeRect (τa - 3 * ρ) (τb + 3 * ρ) (-W) W) := fun x hx y hy hxy =>
    he₁i (hRρ hx) (hRρ hy) (Jb.symm.injective hxy)
  obtain ⟨h, hhid, δ, hδ, hends, hsm, hdet⟩ := exists_homeomorph_smooth_tube hρpos hW
    (by linarith [hρρ₀]) he'c he'i hA hB hea' heb'
  set δ' : ℝ := min δ (W / 2) with hδ'def
  have hδ'pos : 0 < δ' := lt_min hδ (by linarith)
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hδ'W : δ' < W := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hTsub : planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-δ') δ' ⊆
      planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-δ) δ := fun x hx =>
    ⟨hx.1, hx.2.1, by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
  have hcomp : e ∘ h = (fun y => Ja (Jb y)) ∘ (e' ∘ h) := by
    funext x
    change e (h x) = Ja (Jb (Jb.symm (Ja.symm (e (h x)))))
    rw [Jb.apply_symm_apply, Ja.apply_symm_apply]
  have hJJ : ContDiff ℝ ∞ (fun y => Ja (Jb y)) := hJa'.comp hJb'
  refine ⟨ρ, hρpos, hρρ₀, h, hhid, δ', hδ'pos, hδ'W,
    fun x hx h' => hends x (lt_of_lt_of_le hx hδ'δ) h', ?_, fun x hx => ?_⟩
  · rw [hcomp]
    exact hJJ.comp_contDiffOn (hsm.mono hTsub)
  · have hxT := hTsub hx
    have hopen : IsOpen (planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-δ) δ) :=
      isOpen_planeOpenRect _ _ _ _
    have hdiff : DifferentiableAt ℝ (e' ∘ h) x :=
      (hsm.contDiffAt (hopen.mem_nhds hxT)).differentiableAt (by simp)
    rw [hcomp]
    refine det_fderiv_comp_ne_zero hdiff (hJJ.differentiable (by simp) _) (hdet x hxT) ?_
    have hJJ' : (fun y => Ja (Jb y)) = (Ja : Plane → Plane) ∘ Jb := rfl
    rw [hJJ']
    exact det_fderiv_comp_ne_zero (hJb'.differentiable (by simp) _)
      (hJa'.differentiable (by simp) _) (det_fderiv_diffeomorph_ne_zero Jb _)
      (det_fderiv_diffeomorph_ne_zero Ja _)

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/PlanarArcSmoothing.lean ======
