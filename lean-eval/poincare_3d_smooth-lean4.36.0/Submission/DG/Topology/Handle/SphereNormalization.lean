-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/BallNormalization.lean, DifferentialGeometry/Topology/Handle/SphereNormalization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Submission.DG.Topology.Manifold.ManifoldIsotopyExtension
import Submission.DG.Topology.Handle.SphereEmbedding
import Submission.DG.Topology.Manifold.ChartSupportedExtension

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/BallNormalization.lean ======
section


open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Manifold

open Set Metric

theorem exists_isotopy_eqOn_closedBall_of_partialDiffeomorph {n : ℕ}
    (φ : PartialDiffeomorph (𝓡 n) (𝓡 n)
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ∞)
    {r : ℝ} (hr : 0 < r) (hs : closedBall 0 r ⊆ φ.source)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    (hV₀ : closedBall 0 r ⊆ V) (hV₁ : φ '' closedBall 0 r ⊆ V)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • φ 0 ∈ V) :
    ∃ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (J : ℝ → Diffeomorph (𝓡 n) (𝓡 n)
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ∞),
      ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) => J q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) => (J q.1).symm q.2) ∧
      J 0 = Diffeomorph.refl (𝓡 n) (EuclideanSpace ℝ (Fin n)) ∞ ∧
      (∀ x ∈ closedBall 0 r, J 1 (Q x) = φ x) ∧
      ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ K ⊆ V ∧
        ∀ t y, y ∉ K → J t y = y ∧ (J t).symm y = y := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have h0s : (0 : E) ∈ φ.source := hs (mem_closedBall_self hr.le)
  have hloc := PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ φ h0s
  let A : E ≃L[ℝ] E :=
    hloc.mfderivToContinuousLinearEquiv (by simp)
  have hA : (A : E →L[ℝ] E) = fderiv ℝ φ 0 := by
    change mfderiv (𝓡 n) (𝓡 n) φ 0 = fderiv ℝ φ 0
    exact mfderiv_eq_fderiv
  have hdet : (fderiv ℝ φ 0).det ≠ 0 := by
    rw [← hA]
    exact A.toLinearEquiv.isUnit_det'.ne_zero
  have hQ : ∃ Q : E ≃ₗᵢ[ℝ] E,
      0 < LinearMap.det Q.toLinearMap * (fderiv ℝ φ 0).det := by
    by_cases hpos : 0 < (fderiv ℝ φ 0).det
    · exact ⟨LinearIsometryEquiv.refl ℝ E, by simpa using hpos⟩
    · have hneg : (fderiv ℝ φ 0).det < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hdet
      have hn : n ≠ 0 := by
        intro hn
        subst n
        have hz : Module.finrank ℝ E = 0 := by simp [E]
        have hone := LinearMap.det_eq_one_of_finrank_eq_zero
          (f := (fderiv ℝ φ 0).toLinearMap) hz
        change (fderiv ℝ φ 0).det = 1 at hone
        linarith
      obtain ⟨v, hv⟩ : ∃ v : E, v ≠ 0 := by
        let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        exact ⟨(EuclideanSpace.basisFun (Fin n) ℝ) i,
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ne_zero i⟩
      refine ⟨(ℝ ∙ v)ᗮ.reflection, ?_⟩
      rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
        finrank_span_singleton hv]
      simpa using neg_pos.mpr hneg
  obtain ⟨Q, hQ⟩ := hQ
  let ψ := Q.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph
  have hψ : (ψ : E → E) = Q := rfl
  have hψball : ψ '' closedBall 0 r = closedBall 0 r := by
    rw [hψ]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_closedBall_zero_iff, Q.norm_map] using hy
    · intro hx
      refine ⟨Q.symm x, ?_, Q.apply_symm_apply x⟩
      simpa only [mem_closedBall_zero_iff, Q.symm.norm_map] using hx
  have hderiv : fderiv ℝ ψ 0 = Q.toContinuousLinearEquiv.toContinuousLinearMap := by
    exact Q.toContinuousLinearEquiv.toContinuousLinearMap.fderiv
  obtain ⟨J, hJ, hJi, hJ0, hJ1, K, hK, hKV, hfix⟩ :=
    exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset_of_radius ψ φ hr
      (subset_univ _) hs hV (by rw [hψball]; exact hV₀) hV₁
      (by simpa only [hψ, map_zero, smul_zero, zero_add] using hseg)
      (by rw [hderiv]; exact hQ)
  exact ⟨Q, J, hJ, hJi, hJ0, hJ1, K, hK, hKV, hfix⟩

theorem exists_isotopy_image_closedBall_of_partialDiffeomorph {n : ℕ}
    (φ : PartialDiffeomorph (𝓡 n) (𝓡 n)
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ∞)
    {r : ℝ} (hr : 0 < r) (hs : closedBall 0 r ⊆ φ.source)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    (hV₀ : closedBall 0 r ⊆ V) (hV₁ : φ '' closedBall 0 r ⊆ V)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • φ 0 ∈ V) :
    ∃ J : ℝ → Diffeomorph (𝓡 n) (𝓡 n)
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ∞,
      ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) => J q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) => (J q.1).symm q.2) ∧
      J 0 = Diffeomorph.refl (𝓡 n) (EuclideanSpace ℝ (Fin n)) ∞ ∧
      J 1 '' closedBall 0 r = φ '' closedBall 0 r ∧
      ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ K ⊆ V ∧
        ∀ t y, y ∉ K → J t y = y ∧ (J t).symm y = y := by
  obtain ⟨Q, J, hJ, hJi, hJ0, hJ1, K, hK, hKV, hfix⟩ :=
    exists_isotopy_eqOn_closedBall_of_partialDiffeomorph φ hr hs hV hV₀ hV₁ hseg
  have hQball : Q '' closedBall 0 r = closedBall 0 r := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_closedBall_zero_iff, Q.norm_map] using hy
    · intro hx
      refine ⟨Q.symm x, ?_, Q.apply_symm_apply x⟩
      simpa only [mem_closedBall_zero_iff, Q.symm.norm_map] using hx
  refine ⟨J, hJ, hJi, hJ0, ?_, K, hK, hKV, hfix⟩
  calc
    J 1 '' closedBall 0 r = J 1 '' (Q '' closedBall 0 r) := by rw [hQball]
    _ = φ '' closedBall 0 r := by rw [Set.image_image]; exact Set.image_congr hJ1

end DifferentialGeometry.Topology.Manifold
end
-- ====== end DifferentialGeometry/Topology/Manifold/BallNormalization.lean ======

-- ====== begin DifferentialGeometry/Topology/Handle/SphereNormalization.lean ======
section


open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Handle

open Set Metric

attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

private local instance (k : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨by simp⟩

theorem exists_isotopy_eqOn_closedCell_sphere (m : ℕ)
    {r : ℝ} (hr : 0 < r)
    {u : ClosedCell (m + 1) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1}
    (hu : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u) :
    ∃ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1)
      (Q : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
      (H : ℝ → Diffeomorph (𝓡 (m + 1)) (𝓡 (m + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1) ∞),
      ContMDiff (𝓘(ℝ).prod (𝓡 (m + 1))) (𝓡 (m + 1)) ∞
        (fun q : ℝ × Metric.sphere
          (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1 => H q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 (m + 1))) (𝓡 (m + 1)) ∞
        (fun q : ℝ × Metric.sphere
          (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1 => (H q.1).symm q.2) ∧
      H 0 = Diffeomorph.refl (𝓡 (m + 1)) _ ∞ ∧
      (∀ x : ClosedCell (m + 1),
        H 1 ((stereographic' (m + 1) p).symm (r • Q x.val)) = u x) ∧
      ∃ K, IsCompact K ∧ p ∉ K ∧
        ∀ t x, x ∉ K → H t x = x ∧ (H t).symm x = x := by
  obtain ⟨p, Φ, hsource, htarget, hΦu⟩ :=
    exists_partialDiffeomorph_extension_closedCell_sphere m hu
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1
  let c := stereographic' (m + 1) p
  have hchart : chartAt E (-p) = c := by
    change stereographic' (m + 1) (-(-p)) = c
    rw [neg_neg]
  have hc : ContMDiffOn (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ c c.source := by
    rw [← hchart]
    exact contMDiffOn_chart
  have hci : ContMDiffOn (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ c.symm c.target := by
    rw [← hchart]
    exact contMDiffOn_chart_symm
  let e : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) S E ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := hc
      contMDiffOn_invFun := hci }
  have hΦsource (x : E) : x ∈ Φ.source := by rw [hsource]; trivial
  have hΦc (x : E) : Φ x ∈ c.source := by
    have hx := Φ.map_source (hΦsource x)
    simpa only [htarget, stereographic'_source, c] using hx
  let T : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr.ne'))
  have hT (x : E) : T x = r⁻¹ • x := rfl
  let φ := T.toDiffeomorph.toPartialDiffeomorph.trans (Φ.trans e)
  have hφsource : closedBall 0 r ⊆ φ.source := by
    intro x _
    exact ⟨mem_univ _, hΦsource (T x), hΦc (T x)⟩
  obtain ⟨Q, J, hJ, hJi, hJ0, hJ1, K, hK, _, hfix⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_isotopy_eqOn_closedBall_of_partialDiffeomorph
      φ hr hφsource isOpen_univ (subset_univ _) (subset_univ _)
      (fun _ _ => mem_univ _)
  obtain ⟨H, hH, hHi, hHformula, hHK, hHKsource, hHfix⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_extension_of_chart_family
      c (stereographic'_target p) hc hci J hJ hJi hK hfix
  have hHeq (t : ℝ) (x : E) : H t (c.symm x) = c.symm (J t x) := by
    rw [(hHformula t (c.symm x)).1]
    unfold DifferentialGeometry.Topology.Manifold.extendChartById
    rw [ite_eq_left (c.map_target (by simp [c])), c.right_inv (by simp [c])]
  refine ⟨p, Q, H, hH, hHi, ?_, ?_, c.symm '' K, hHK, ?_, hHfix⟩
  · apply Diffeomorph.ext
    intro x
    rw [(hHformula 0 x).1]
    unfold DifferentialGeometry.Topology.Manifold.extendChartById
    by_cases hx : x ∈ c.source
    · rw [ite_eq_left hx, hJ0]
      exact c.left_inv hx
    · rw [ite_eq_right hx]
      rfl
  · intro x
    rw [hHeq]
    have hx : r • x.val ∈ closedBall (0 : E) r := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_left x.property hr.le).trans (by simp)
    have heq := hJ1 (r • x.val) hx
    rw [map_smul] at heq
    rw [heq]
    change c.symm (c (Φ (T (r • x.val)))) = u x
    rw [c.left_inv (hΦc _), hT, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, hΦu]
  · intro hp
    have h := hHKsource hp
    simp [c] at h

theorem exists_isotopy_image_closedCell_sphere (m : ℕ)
    {r : ℝ} (hr : 0 < r)
    {u : ClosedCell (m + 1) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1}
    (hu : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u) :
    ∃ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1)
      (H : ℝ → Diffeomorph (𝓡 (m + 1)) (𝓡 (m + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1) ∞),
      ContMDiff (𝓘(ℝ).prod (𝓡 (m + 1))) (𝓡 (m + 1)) ∞
        (fun q : ℝ × Metric.sphere
          (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1 => H q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 (m + 1))) (𝓡 (m + 1)) ∞
        (fun q : ℝ × Metric.sphere
          (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1 => (H q.1).symm q.2) ∧
      H 0 = Diffeomorph.refl (𝓡 (m + 1)) _ ∞ ∧
      H 1 '' ((stereographic' (m + 1) p).symm '' closedBall 0 r) = range u ∧
      ∃ K, IsCompact K ∧ p ∉ K ∧
        ∀ t x, x ∉ K → H t x = x ∧ (H t).symm x = x := by
  obtain ⟨p, Q, H, hH, hHi, hH0, hH1, K, hK, hpK, hfix⟩ :=
    exists_isotopy_eqOn_closedCell_sphere m hr hu
  refine ⟨p, H, hH, hHi, hH0, ?_, K, hK, hpK, hfix⟩
  ext y
  constructor
  · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
    have hnorm : ‖r⁻¹ • Q.symm w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), Q.symm.norm_map]
      rw [inv_mul_le_iff₀ hr]
      simpa only [mul_one] using mem_closedBall_zero_iff.mp hw
    let x : ClosedCell (m + 1) := ⟨r⁻¹ • Q.symm w, hnorm⟩
    refine ⟨x, ?_⟩
    have hx : r • Q x.val = w := by
      simp [x, map_smul, smul_smul, hr.ne']
    rw [← hH1 x, hx]
  · rintro ⟨x, rfl⟩
    refine ⟨(stereographic' (m + 1) p).symm (r • Q x.val), ?_, hH1 x⟩
    refine ⟨r • Q x.val, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr, Q.norm_map]
    exact (mul_le_mul_of_nonneg_left x.property hr.le).trans (by simp)

end DifferentialGeometry.Topology.Handle
end
-- ====== end DifferentialGeometry/Topology/Handle/SphereNormalization.lean ======
