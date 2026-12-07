-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/StereographicHemisphere.lean, DifferentialGeometry/Topology/Handle/AttachingDisk.lean, DifferentialGeometry/Topology/Handle/BallPairExtension.lean, DifferentialGeometry/Topology/Handle/BallPairComparison.lean, DifferentialGeometry/Topology/Handle/RoundedHalfBall.lean, DifferentialGeometry/Topology/Handle/RoundedHalfBallDisk.lean, DifferentialGeometry/Topology/Handle/RoundedHalfBallComparison.lean, DifferentialGeometry/Topology/Handle/HalfBallAmbientRounding.lean, DifferentialGeometry/Topology/Handle/HalfBallComparison.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Embedding.Sphere
import Submission.DG.Topology.Embedding.SphericalCap
import Submission.DG.Topology.Handle.SphereNormalization
import Submission.DG.Topology.Diffeomorph.SphereIsotopy
import Submission.DG.Analysis.InnerProductSpace.EuclideanSplit
import Submission.DG.Topology.Manifold.SphereRadialChart
import Submission.DG.Topology.Handle.SphereEmbedding
import Submission.DG.Topology.Diffeomorph.SphereGerm
import Submission.DG.Topology.Manifold.PartialDiffeomorph
import Submission.DG.Topology.Manifold.SphereLocalDiffeomorph
import Submission.DG.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Submission.DG.Topology.Manifold.SectorRoundingComparison
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.Calculus
import Submission.DG.Analysis.Calculus.SmoothMax
import Submission.DG.Topology.Diffeomorph.Convex
import Submission.DG.Topology.Handle.HalfBallRounding
import Submission.DG.Topology.Handle.Embedding
import Submission.DG.Topology.Attachment.Basic
import Submission.DG.Topology.Manifold.ImmersionCriterion
import Submission.DG.Topology.Manifold.SmoothEmbeddingCompositionBoundarySource
import Submission.DG.Topology.Embedding.FiniteDimension
import Submission.DG.Topology.Embedding.LocalDiffeomorph
import Submission.DG.Topology.Manifold.AmbientCornerRounding
import Submission.DG.Topology.Manifold.AmbientCornerRoundingComparison

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/StereographicHemisphere.lean ======
section


open scoped Pointwise
open EuclideanGeometry (sphericalCap sphericalCapHeight sphericalCap_neg_one_image_closedBall)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sphereChartEquiv_sphericalCap_neg_one {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)]
    (v : Metric.sphere (0 : E) 1) (x : EuclideanSpace ℝ (Fin n)) :
    sphereChartEquiv v (sphericalCap (-1) x) = ((stereographic' n v).symm ((2 : ℝ) • x) : E) := by
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere v)).repr
  have hn : ‖(U.symm ((2 : ℝ) • x) : E)‖ = 2 * ‖x‖ := by
    simp [Submodule.norm_coe, norm_smul]
  rw [sphereChartEquiv_apply, stereographic'_symm_apply]
  change (U.symm (sphericalCap (-1) x).1 : E) + (sphericalCap (-1) x).2 • (v : E) =
    (‖(U.symm ((2 : ℝ) • x) : E)‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (U.symm ((2 : ℝ) • x) : E) +
      (‖(U.symm ((2 : ℝ) • x) : E)‖ ^ 2 + 4)⁻¹ •
        (‖(U.symm ((2 : ℝ) • x) : E)‖ ^ 2 - 4) • v.val
  rw [hn]
  simp only [sphericalCap, sphericalCapHeight, map_smul,
    Submodule.coe_smul_of_tower, smul_smul]
  match_scalars
  all_goals
    field_simp
    ring

theorem sphereChartEquiv_image_hemisphere {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (v : Metric.sphere (0 : E) 1) :
    sphereChartEquiv v ''
      {p : EuclideanSpace ℝ (Fin n) × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 ∧ p.2 ≤ 0} =
      Subtype.val '' ((stereographic' n v).symm '' Metric.closedBall 0 2) := by
  have hscale : (fun x : EuclideanSpace ℝ (Fin n) => (2 : ℝ) • x) '' Metric.closedBall 0 1 =
      Metric.closedBall 0 2 := by
    change (2 : ℝ) • Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 = _
    rw [_root_.smul_closedBall _ _ zero_le_one]
    norm_num
  rw [← sphericalCap_neg_one_image_closedBall, Set.image_image]
  calc
    _ = (fun x => ((stereographic' n v).symm ((2 : ℝ) • x) : E)) '' Metric.closedBall 0 1 :=
      Set.image_congr (fun x _ => sphereChartEquiv_sphericalCap_neg_one v x)
    _ = Subtype.val '' ((stereographic' n v).symm ''
        ((fun x => (2 : ℝ) • x) '' Metric.closedBall 0 1)) := by
      rw [Set.image_image, Set.image_image]
    _ = _ := by rw [hscale]
end
-- ====== end DifferentialGeometry/Topology/Manifold/StereographicHemisphere.lean ======

-- ====== begin DifferentialGeometry/Topology/Handle/AttachingDisk.lean ======
section


open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Handle

open Set Metric

attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

private local instance (k : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨by simp⟩

theorem exists_isotopy_image_closedCell_sphere_product_collar (m : ℕ)
    {r : ℝ} (hr : 0 < r)
    {u : ClosedCell (m + 1) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1}
    (hu : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u) :
    ∃ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1)
      (F : ℝ → (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
        (EuclideanSpace ℝ (Fin ((m + 1) + 1)))),
      ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin ((m + 1) + 1)) => F q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin ((m + 1) + 1)) =>
        (F q.1).symm q.2) ∧
      F 0 = Diffeomorph.refl (𝓡 ((m + 1) + 1)) _ ∞ ∧
      (∀ t x, ‖F t x‖ = ‖x‖ ∧ ‖(F t).symm x‖ = ‖x‖) ∧
      (∀ t x, ‖x‖ ≤ 1 / 4 ∨ 2 ≤ ‖x‖ → F t x = x ∧ (F t).symm x = x) ∧
      ∀ s ∈ Icc (1 / 2 : ℝ) (3 / 2),
        F 1 '' ((fun θ : Metric.sphere
          (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1 => s • θ.val) ''
            ((stereographic' (m + 1) p).symm '' closedBall 0 r)) =
          range (fun x => s • (u x).val) := by
  obtain ⟨p, H, hH, hHi, hH0, hHimage, _⟩ :=
    exists_isotopy_image_closedCell_sphere m hr hu
  obtain ⟨F, hF, hFi, hF0, hnorm, hfix, hcollar, _⟩ :=
    Diffeomorph.exists_isotopy_extension_sphere_product_collar H hH hHi hH0
  refine ⟨p, F, hF, hFi, hF0, hnorm, hfix, ?_⟩
  intro s hs
  let a := fun θ : Metric.sphere
    (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1 => s • θ.val
  calc
    F 1 '' (a '' ((stereographic' (m + 1) p).symm '' closedBall 0 r)) =
        a '' (H 1 '' ((stereographic' (m + 1) p).symm '' closedBall 0 r)) := by
      simp only [image_image]
      exact image_congr (fun x _ =>
        (hcollar 1 ((stereographic' (m + 1) p).symm x) s hs).1)
    _ = a '' range u := by rw [hHimage]
    _ = range (fun x => s • (u x).val) := by rw [← range_comp]; rfl

theorem exists_partialDiffeomorph_closedCell_sphere_collar (m : ℕ)
    {u : ClosedCell (m + 1) →
      sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1}
    (hu : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u) :
    ∃ Φ : PartialDiffeomorph (𝓡 ((m + 1) + 1)) (𝓡 ((m + 1) + 1))
        (EuclideanSpace ℝ (Fin ((m + 1) + 1)))
        (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ∞,
      Φ.source = {q | -1 < (EuclideanSpace.equivProdLast (m + 1) q).2} ∧
      ∀ (x : ClosedCell (m + 1)) (s : ℝ),
        Φ ((EuclideanSpace.equivProdLast (m + 1)).symm (x.val, s)) =
          (1 + s) • (u x).val := by
  let E := EuclideanSpace ℝ (Fin ((m + 1) + 1))
  let F := EuclideanSpace ℝ (Fin (m + 1))
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)
  obtain ⟨_, ψ, hψs, _, hψ⟩ := exists_partialDiffeomorph_extension_closedCell_sphere m hu
  obtain ⟨c, hcs, hc, _, _⟩ := Manifold.exists_smooth_radial_chart
    ψ.symm.toOpenPartialHomeomorph hψs ψ.contMDiffOn_invFun ψ.contMDiffOn_toFun
  let Q : Diffeomorph (𝓡 ((m + 1) + 1)) 𝓘(ℝ, ℝ × F) E (ℝ × F) ∞ :=
    { toEquiv :=
        { toFun := fun q => (1 + (L q).2, (L q).1)
          invFun := fun q => L.symm (q.2, q.1 - 1)
          left_inv := by intro q; simp
          right_inv := by intro q; simp
        }
      contMDiff_toFun :=
        ((contDiff_const.add L.contDiff.snd).prodMk L.contDiff.fst).contMDiff
      contMDiff_invFun :=
        (L.symm.contDiff.comp (contDiff_snd.prodMk (contDiff_fst.sub contDiff_const))).contMDiff }
  refine ⟨Q.toPartialDiffeomorph.trans c, ?_, ?_⟩
  · ext q
    rw [PartialDiffeomorph.trans_source, hcs]
    change q ∈ univ ∩ Q ⁻¹' (Ioi 0 ×ˢ univ) ↔ -1 < (L q).2
    simp only [mem_inter_iff, mem_univ, mem_preimage, mem_prod, mem_Ioi, and_true,
      true_and]
    change 0 < 1 + (L q).2 ↔ -1 < (L q).2
    constructor <;> intro h <;> linarith
  · intro x s
    rw [PartialDiffeomorph.trans_apply, hc]
    change (1 + (L (L.symm (x.val, s))).2) •
      (ψ (L (L.symm (x.val, s))).1).val = _
    simp only [ContinuousLinearEquiv.apply_symm_apply, hψ]

theorem exists_partialDiffeomorph_closedCell_boundary_collar (m : ℕ)
    {b : ClosedCell ((m + 1) + 1) → EuclideanSpace ℝ (Fin ((m + 1) + 1))}
    (hb : Manifold.IsSmoothEmbedding (𝓡∂ ((m + 1) + 1)) (𝓡 ((m + 1) + 1)) ∞ b)
    {u : ClosedCell (m + 1) →
      sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1}
    (hu : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u) :
    ∃ (D : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
        EuclideanSpace ℝ (Fin ((m + 1) + 1)))
      (Φ : PartialDiffeomorph (𝓡 ((m + 1) + 1)) (𝓡 ((m + 1) + 1))
        (EuclideanSpace ℝ (Fin ((m + 1) + 1)))
        (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ∞),
      (∀ z : ClosedCell ((m + 1) + 1), D z.val = b z) ∧
      Φ.source = {q | -1 < (EuclideanSpace.equivProdLast (m + 1) q).2} ∧
      ∀ (x : ClosedCell (m + 1)) (s : ℝ),
        Φ ((EuclideanSpace.equivProdLast (m + 1)).symm (x.val, s)) =
          D ((1 + s) • (u x).val) := by
  obtain ⟨D, hD⟩ := exists_diffeomorph_extension_closedCell (m + 1) hb
  obtain ⟨ψ, hψs, hψ⟩ := exists_partialDiffeomorph_closedCell_sphere_collar m hu
  refine ⟨D, ψ.trans D.toPartialDiffeomorph, hD, ?_, ?_⟩
  · rw [PartialDiffeomorph.trans_source]
    change ψ.source ∩ ψ ⁻¹' univ = _
    simpa only [preimage_univ, inter_univ] using hψs
  · intro x s
    change D (ψ ((EuclideanSpace.equivProdLast (m + 1)).symm (x.val, s))) = _
    rw [hψ]

private theorem exists_diffeomorph_sphericalCap_product_collar (m : ℕ)
    {u : ClosedCell (m + 1) →
      sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1}
    (hu : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u) :
    ∃ D : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
        EuclideanSpace ℝ (Fin ((m + 1) + 1)),
      (∀ z, ‖D z‖ = ‖z‖) ∧
      ∀ (x : ClosedCell (m + 1)) (s : ℝ), s ∈ Icc (1 / 2 : ℝ) (3 / 2) →
        D (s • (EuclideanSpace.equivProdLast (m + 1)).symm
          (EuclideanGeometry.sphericalCap (-1) x.val)) = s • (u x).val := by
  let E := EuclideanSpace ℝ (Fin ((m + 1) + 1))
  let F := EuclideanSpace ℝ (Fin (m + 1))
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)
  obtain ⟨p, Q, H, hH, hHi, hH0, hH1, _⟩ :=
    exists_isotopy_eqOn_closedCell_sphere m (r := 2) (by norm_num) hu
  obtain ⟨N, _, _, _, hnorm, _, hcollar, _⟩ :=
    Diffeomorph.exists_isotopy_extension_sphere_product_collar H hH hHi hH0
  let R := Q.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let B : E ≃L[ℝ] E := (L.trans R).trans (sphereChartEquiv p)
  have hBnorm (z : E) : ‖B z‖ = ‖z‖ := by
    have h₀ := sphereChartEquiv_norm_sq p (R (L z))
    have h₁ := EuclideanSpace.norm_sq_equivProdLast (𝕜 := ℝ) (m + 1) z
    change ‖B z‖ ^ 2 = ‖Q (L z).1‖ ^ 2 + (L z).2 ^ 2 at h₀
    change ‖z‖ ^ 2 = ‖(L z).1‖ ^ 2 + ‖(L z).2‖ ^ 2 at h₁
    rw [Q.norm_map] at h₀
    rw [Real.norm_eq_abs, sq_abs] at h₁
    nlinarith [norm_nonneg (B z), norm_nonneg z]
  have hBcap (x : F) :
      B (L.symm (EuclideanGeometry.sphericalCap (-1) x)) =
        ((stereographic' (m + 1) p).symm ((2 : ℝ) • Q x)).val := by
    change sphereChartEquiv p (R (L (L.symm (EuclideanGeometry.sphericalCap (-1) x)))) = _
    rw [L.apply_symm_apply]
    have hR : R (EuclideanGeometry.sphericalCap (-1) x) =
        EuclideanGeometry.sphericalCap (-1) (Q x) := by
      ext <;> simp [R, EuclideanGeometry.sphericalCap, EuclideanGeometry.sphericalCapHeight,
        Q.norm_map, map_smul]
    rw [hR, sphereChartEquiv_sphericalCap_neg_one]
  refine ⟨B.toDiffeomorph.trans (N 1), fun z => (hnorm 1 (B z)).1.trans (hBnorm z), ?_⟩
  intro x s hs
  change N 1 (B (s • L.symm (EuclideanGeometry.sphericalCap (-1) x.val))) = _
  rw [B.map_smul, hBcap, (hcollar 1 _ s hs).1]
  exact congrArg (fun θ : sphere (0 : E) 1 => s • θ.val) (hH1 x)

theorem exists_diffeomorph_closedCell_sphere_product_collar (m : ℕ)
    {u v : ClosedCell (m + 1) →
      sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1}
    (hu : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u)
    (hv : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ v) :
    ∃ D : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
        EuclideanSpace ℝ (Fin ((m + 1) + 1)),
      (∀ z, ‖D z‖ = ‖z‖ ∧ ‖D.symm z‖ = ‖z‖) ∧
      ∀ (x : ClosedCell (m + 1)) (s : ℝ), s ∈ Icc (1 / 2 : ℝ) (3 / 2) →
        D (s • (u x).val) = s • (v x).val := by
  obtain ⟨A, hAnorm, hA⟩ := exists_diffeomorph_sphericalCap_product_collar m hu
  obtain ⟨B, hBnorm, hB⟩ := exists_diffeomorph_sphericalCap_product_collar m hv
  refine ⟨A.symm.trans B, ?_, ?_⟩
  · intro z
    constructor
    · change ‖B (A.symm z)‖ = ‖z‖
      rw [hBnorm, ← hAnorm (A.symm z), A.apply_symm_apply]
    · change ‖A (B.symm z)‖ = ‖z‖
      rw [hAnorm, ← hBnorm (B.symm z), B.apply_symm_apply]
  · intro x s hs
    change B (A.symm (s • (u x).val)) = s • (v x).val
    rw [← hA x s hs, A.symm_apply_apply, hB x s hs]

theorem exists_diffeomorph_closedCell_boundary_product_collar (m : ℕ)
    {b₀ b₁ : ClosedCell ((m + 1) + 1) → EuclideanSpace ℝ (Fin ((m + 1) + 1))}
    (hb₀ : Manifold.IsSmoothEmbedding (𝓡∂ ((m + 1) + 1)) (𝓡 ((m + 1) + 1)) ∞ b₀)
    (hb₁ : Manifold.IsSmoothEmbedding (𝓡∂ ((m + 1) + 1)) (𝓡 ((m + 1) + 1)) ∞ b₁)
    {u₀ u₁ : ClosedCell (m + 1) →
      sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1}
    (hu₀ : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u₀)
    (hu₁ : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u₁) :
    ∃ A₀ A₁ D : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
        EuclideanSpace ℝ (Fin ((m + 1) + 1)),
      (∀ x : ClosedCell ((m + 1) + 1), A₀ x.val = b₀ x) ∧
      (∀ x : ClosedCell ((m + 1) + 1), A₁ x.val = b₁ x) ∧
      D '' range b₀ = range b₁ ∧
      ∀ (x : ClosedCell (m + 1)) (s : ℝ), s ∈ Icc (1 / 2 : ℝ) (3 / 2) →
        D (A₀ (s • (u₀ x).val)) = A₁ (s • (u₁ x).val) := by
  let E := EuclideanSpace ℝ (Fin ((m + 1) + 1))
  obtain ⟨A₀, hA₀⟩ := exists_diffeomorph_extension_closedCell (m + 1) hb₀
  obtain ⟨A₁, hA₁⟩ := exists_diffeomorph_extension_closedCell (m + 1) hb₁
  obtain ⟨C, hCnorm, hC⟩ := exists_diffeomorph_closedCell_sphere_product_collar m hu₀ hu₁
  let D := (A₀.symm.trans C).trans A₁
  have hD (z : E) : D (A₀ z) = A₁ (C z) := by
    change A₁ (C (A₀.symm (A₀ z))) = _
    rw [A₀.symm_apply_apply]
  refine ⟨A₀, A₁, D, hA₀, hA₁, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
      let w : ClosedCell ((m + 1) + 1) := ⟨C x.val, (hCnorm x.val).1 ▸ x.property⟩
      refine ⟨w, ?_⟩
      rw [← hA₀ x, hD, ← hA₁ w]
    · rintro ⟨x, rfl⟩
      let w : ClosedCell ((m + 1) + 1) :=
        ⟨C.symm x.val, (hCnorm x.val).2 ▸ x.property⟩
      refine ⟨b₀ w, mem_range_self w, ?_⟩
      rw [← hA₀ w, hD, ← hA₁ x]
      exact congrArg A₁ (C.apply_symm_apply x.val)
  · intro x s hs
    rw [hD, hC x s hs]

end DifferentialGeometry.Topology.Handle
end
-- ====== end DifferentialGeometry/Topology/Handle/AttachingDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/Handle/BallPairExtension.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace PartialDiffeomorph

variable (m : ℕ)

private local instance :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + 1))) = (m + 1) + 1) := ⟨by simp⟩

private theorem exists_diffeomorph_eqOn_of_boundary_disk_charts
    (F : PartialDiffeomorph (𝓡 ((m + 1) + 1)) (𝓡 ((m + 1) + 1))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1)))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ∞)
    (φ₀ φ₁ : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1))
      (EuclideanSpace ℝ (Fin (m + 1)))
      (sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1) ∞)
    {R : ℝ} (hR : 0 < R) (hφ₀ : closedBall 0 R ⊆ φ₀.source)
    (hφ₁ : closedBall 0 R ⊆ φ₁.source)
    (hF : ∀ x ∈ closedBall 0 R, (φ₀ x).val ∈ F.source)
    (heq : ∀ x ∈ closedBall 0 R, F (φ₀ x).val = (φ₁ x).val)
    (hside : MapsTo F (closedBall 0 1 ∩ F.source) (closedBall 0 1))
    {K : Set (EuclideanSpace ℝ (Fin ((m + 1) + 1)))} (hK : IsCompact K)
    (hKφ : K ⊆ Subtype.val '' (φ₀ '' ball 0 R)) :
    ∃ Q : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
        (EuclideanSpace ℝ (Fin ((m + 1) + 1))),
      Q '' closedBall 0 1 = closedBall 0 1 ∧
      ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ F.source ∧ EqOn Q F V := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let A := EuclideanSpace ℝ (Fin ((m + 1) + 1))
  let S := sphere (0 : A) 1
  obtain ⟨C, hCnorm, hC⟩ :=
    DifferentialGeometry.Topology.Handle.exists_diffeomorph_closedCell_sphere_product_collar m
      (DifferentialGeometry.Topology.Handle.isSmoothEmbedding_scaled_closedCell_sphere_chart m φ₀ hR hφ₀)
      (DifferentialGeometry.Topology.Handle.isSmoothEmbedding_scaled_closedCell_sphere_chart m φ₁ hR hφ₁)
  have hCeq (x : E) (hx : x ∈ closedBall 0 R) : C (φ₀ x).val = F (φ₀ x).val := by
    let y : DifferentialGeometry.Topology.ClosedCell (m + 1) :=
      ⟨R⁻¹ • x, by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
        rw [inv_mul_le_iff₀ hR, mul_one]
        exact mem_closedBall_zero_iff.mp hx⟩
    have hy : R • y.val = x := by
      change R • (R⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    have h := hC y 1 (by constructor <;> norm_num)
    simpa only [one_smul, hy, heq x hx] using h
  have hpatch : IsOpen (φ₀ '' ball (0 : E) R) :=
    φ₀.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans hφ₀)
  obtain ⟨W, hW, hWS⟩ := _root_.Topology.IsInducing.subtypeVal.isOpen_iff.mp hpatch
  let G := DifferentialGeometry.Topology.PartialDiffeomorph.restrict
    (F.trans C.symm.toPartialDiffeomorph) W hW
  have hGs : G.source = F.source ∩ W := by
    ext z
    change ((z ∈ F.source ∧ F z ∈ (univ : Set A)) ∧ z ∈ W) ↔ _
    simp only [mem_univ, and_true, mem_inter_iff]
  have hG (z : A) : G z = C.symm (F z) := rfl
  have hfixed : EqOn G id (sphere (0 : A) 1 ∩ G.source) := by
    intro z hz
    change G z = z
    have hzW : z ∈ W := (hGs ▸ hz.2).2
    have hzpatch : (⟨z, hz.1⟩ : S) ∈ φ₀ '' ball 0 R := by
      rw [← hWS]
      exact hzW
    obtain ⟨x, hx, hxeq⟩ := hzpatch
    have he : (φ₀ x).val = z := congrArg Subtype.val hxeq
    rw [hG, ← he, ← hCeq x (ball_subset_closedBall hx), C.symm_apply_apply]
  have hKG : K ⊆ sphere (0 : A) 1 ∩ G.source := by
    intro z hz
    obtain ⟨p, ⟨x, hx, hxp⟩, hpz⟩ := hKφ hz
    have he : (φ₀ x).val = z := (congrArg Subtype.val hxp).trans hpz
    refine ⟨hpz ▸ p.property, ?_⟩
    rw [hGs]
    refine ⟨he ▸ hF x (ball_subset_closedBall hx), ?_⟩
    have hpW : p ∈ Subtype.val ⁻¹' W := by
      rw [hWS]
      exact ⟨x, hx, hxp⟩
    exact hpz ▸ hpW
  have hGside : MapsTo G (closedBall 0 1 ∩ G.source) (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff, hG, (hCnorm (F z)).2]
    exact mem_closedBall_zero_iff.mp (hside ⟨hz.1, (hGs ▸ hz.2).1⟩)
  obtain ⟨V, hV, hKV, hVG, Φ, _, _, _, hΦ, _, hΦball, _⟩ :=
    G.exists_contDiff_compact_isotopy_eqOn_neighborhood_of_eqOn_sphere
      (by norm_num : (0 : ℝ) < 1) hfixed hK hKG hGside isOpen_univ (subset_univ K)
  let Q := (Φ 1).trans C
  refine ⟨Q, ?_, V, hV, hKV, fun x hx => (hGs ▸ hVG hx).1, ?_⟩
  · change (C ∘ Φ 1) '' closedBall 0 1 = closedBall 0 1
    rw [image_comp]
    rw [hΦball 1 ⟨zero_le_one, le_rfl⟩]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff, (hCnorm x).1]
      exact mem_closedBall_zero_iff.mp hx
    · intro hz
      refine ⟨C.symm z, ?_, C.apply_symm_apply z⟩
      rw [mem_closedBall_zero_iff, (hCnorm z).2]
      exact mem_closedBall_zero_iff.mp hz
  · intro x hx
    change C (Φ 1 x) = F x
    rw [hΦ hx, hG, C.apply_symm_apply]

private theorem exists_partialDiffeomorph_sphere_chart_comp
    (F : PartialDiffeomorph (𝓡 ((m + 1) + 1)) (𝓡 ((m + 1) + 1))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1)))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ∞)
    (φ : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1))
      (EuclideanSpace ℝ (Fin (m + 1)))
      (sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1) ∞)
    (hboundary : MapsTo F (sphere 0 1 ∩ F.source) (sphere 0 1))
    (hne : (φ.source ∩ (fun x => (φ x).val) ⁻¹' F.source).Nonempty) :
    ∃ ψ : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1))
      (EuclideanSpace ℝ (Fin (m + 1)))
      (sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1) ∞,
      ψ.source = φ.source ∩ (fun x => (φ x).val) ⁻¹' F.source ∧
      ∀ x ∈ ψ.source, (ψ x).val = F (φ x).val := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let A := EuclideanSpace ℝ (Fin ((m + 1) + 1))
  let c : E → A := fun x => (φ x).val
  let U : Set E := φ.source ∩ c ⁻¹' F.source
  have hcoe := (isSmoothEmbedding_coe_sphere (E := A) (n := m + 1))
  have hc : ContDiffOn ℝ ∞ c φ.source :=
    (hcoe.contMDiff.comp_contMDiffOn φ.contMDiffOn).contDiffOn
  have hU : IsOpen U := hc.continuousOn.isOpen_inter_preimage φ.open_source F.open_source
  let f : E → A := F ∘ c
  have hf : ContDiffOn ℝ ∞ f U :=
    F.contMDiffOn.contDiffOn.comp (hc.mono inter_subset_left) (fun _ hx => hx.2)
  have hnorm (x : E) (hx : x ∈ U) : ‖f x‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (hboundary ⟨(φ x).property, hx.2⟩)
  have hcder (x : E) (hx : x ∈ U) : Function.Injective (fderiv ℝ c x) := by
    have hi : Function.Injective (mfderiv (𝓡 (m + 1)) (𝓡 ((m + 1) + 1)) c x) := by
      change Function.Injective (mfderiv (𝓡 (m + 1)) (𝓡 ((m + 1) + 1)) (Subtype.val ∘ φ) x)
      rw [mfderiv_comp x (hcoe.contMDiff.mdifferentiableAt (by simp))
        ((φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp))]
      exact ((hcoe.isImmersion.isImmersionAt (φ x)).mfderiv_injective (by simp)).comp
        ((φ.isLocalDiffeomorphAt _ _ _ hx.1).mfderivToContinuousLinearEquiv (by simp)).injective
    simp only [mfderiv_eq_fderiv, TangentSpace] at hi
    convert! hi using 1
  have hd (x : E) (hx : x ∈ U) : Function.Injective (fderiv ℝ f x) := by
    rw [show f = F ∘ c from rfl, fderiv_comp x
      ((F.contMDiffOn.contDiffOn.contDiffAt (F.open_source.mem_nhds hx.2)).differentiableAt (by simp))
      ((hc.contDiffAt (φ.open_source.mem_nhds hx.1)).differentiableAt (by simp))]
    exact (DifferentialGeometry.Analysis.bijective_fderiv_of_partialDiffeomorph F hx.2).injective.comp
      (hcder x hx)
  let g := DifferentialGeometry.Topology.Manifold.sphereDirection (φ 0) ∘ f
  have hg := DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphOn_sphereDirection_comp_of_norm_eq_one
    (n := m + 1) (φ 0) hU hf hnorm hd (by simp [E])
  have heq (x : E) (hx : x ∈ U) : (g x : A) = f x := by
    change (DifferentialGeometry.Topology.Manifold.sphereDirection (φ 0) (f x) : A) = f x
    rw [DifferentialGeometry.Topology.Manifold.coe_sphereDirection (φ 0)
      (norm_ne_zero_iff.mp ((hnorm x hx).trans_ne one_ne_zero)), hnorm x hx, inv_one, one_smul]
  have hinj : InjOn g U := by
    intro x hx y hy hxy
    apply φ.injOn hx.1 hy.1
    apply Subtype.ext
    apply F.injOn hx.2 hy.2
    exact (heq x hx).symm.trans ((congrArg Subtype.val hxy).trans (heq y hy))
  obtain ⟨ψ, hψs, _, hψ⟩ :=
    DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn hg hU hne hinj
  refine ⟨ψ, hψs, ?_⟩
  intro x hx
  change (ψ.toFun x).val = _
  rw [hψ]
  exact heq x (hψs ▸ hx)

theorem exists_diffeomorph_eqOn_of_boundary_disk_chart
    (F : PartialDiffeomorph (𝓡 ((m + 1) + 1)) (𝓡 ((m + 1) + 1))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1)))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ∞)
    (φ : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1))
      (EuclideanSpace ℝ (Fin (m + 1)))
      (sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1) ∞)
    {R : ℝ} (hR : 0 < R) (hφ : closedBall 0 R ⊆ φ.source)
    (hF : ∀ x ∈ closedBall 0 R, (φ x).val ∈ F.source)
    (hboundary : MapsTo F (sphere 0 1 ∩ F.source) (sphere 0 1))
    (hside : MapsTo F (closedBall 0 1 ∩ F.source) (closedBall 0 1))
    {K : Set (EuclideanSpace ℝ (Fin ((m + 1) + 1)))} (hK : IsCompact K)
    (hKφ : K ⊆ Subtype.val '' (φ '' ball 0 R)) :
    ∃ Q : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
        (EuclideanSpace ℝ (Fin ((m + 1) + 1))),
      Q '' closedBall 0 1 = closedBall 0 1 ∧
      ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ F.source ∧ EqOn Q F V := by
  have hzero : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ closedBall 0 R :=
    mem_closedBall_self hR.le
  obtain ⟨ψ, hψs, hψ⟩ := exists_partialDiffeomorph_sphere_chart_comp m F φ hboundary
    ⟨0, hφ hzero, hF 0 hzero⟩
  have hψR : closedBall 0 R ⊆ ψ.source := by
    rw [hψs]
    exact fun x hx => ⟨hφ hx, hF x hx⟩
  exact exists_diffeomorph_eqOn_of_boundary_disk_charts m F φ ψ hR hφ hψR hF
    (fun x hx => (hψ x (hψR hx)).symm) hside hK hKφ

end PartialDiffeomorph
end
-- ====== end DifferentialGeometry/Topology/Handle/BallPairExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/Handle/BallPairComparison.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace PartialDiffeomorph

variable (m : ℕ)

private local instance :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + 1))) = (m + 1) + 1) := ⟨by simp⟩

theorem exists_diffeomorph_eqOn_of_diffeomorphic_balls
    (c : PartialDiffeomorph (𝓡 ((m + 1) + 1)) (𝓡 ((m + 1) + 1))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1)))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ∞)
    (D₀ D₁ : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))))
    {A B : Set (EuclideanSpace ℝ (Fin ((m + 1) + 1)))}
    (hD₀ : D₀ '' closedBall 0 1 = A) (hD₁ : D₁ '' closedBall 0 1 = B)
    (hc : c.toOpenPartialHomeomorph.IsImage A B)
    (φ : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1))
      (EuclideanSpace ℝ (Fin (m + 1)))
      (sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1) ∞)
    {R : ℝ} (hR : 0 < R) (hφ : closedBall 0 R ⊆ φ.source)
    (hsource : ∀ x ∈ closedBall 0 R, D₀ (φ x).val ∈ c.source)
    {K : Set (EuclideanSpace ℝ (Fin ((m + 1) + 1)))} (hK : IsCompact K)
    (hKφ : K ⊆ D₀ '' (Subtype.val '' (φ '' ball 0 R))) :
    ∃ Q : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
        (EuclideanSpace ℝ (Fin ((m + 1) + 1))),
      Q '' A = B ∧ ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ c.source ∧ EqOn Q c V := by
  let E := EuclideanSpace ℝ (Fin ((m + 1) + 1))
  let F := (D₀.toPartialDiffeomorph.trans c).trans D₁.symm.toPartialDiffeomorph
  have hFs : F.source = D₀ ⁻¹' c.source := by
    ext x
    change ((x ∈ (univ : Set E) ∧ D₀ x ∈ c.source) ∧ c (D₀ x) ∈ (univ : Set E)) ↔ _
    simp
  have hF (x : E) : F x = D₁.symm (c (D₀ x)) := rfl
  have h₀ (x : E) : D₀ x ∈ A ↔ x ∈ closedBall 0 1 := by
    rw [← hD₀]
    exact D₀.injective.mem_set_image
  have h₁ (x : E) : D₁.symm x ∈ closedBall 0 1 ↔ x ∈ B := by
    rw [← hD₁]
    exact (Set.mem_image_iff_of_inverse D₁.symm_apply_apply D₁.apply_symm_apply).symm
  have hFi : F.toOpenPartialHomeomorph.IsImage (closedBall 0 1) (closedBall 0 1) := by
    intro x hx
    change F x ∈ closedBall 0 1 ↔ x ∈ closedBall 0 1
    rw [hF, h₁]
    have hx' : D₀ x ∈ c.source := by
      have hs : x ∈ F.source := hx
      rwa [hFs] at hs
    exact (hc hx').trans (h₀ x)
  have hFb : MapsTo F (closedBall 0 1 ∩ F.source) (closedBall 0 1) :=
    fun x hx => (hFi hx.2).mpr hx.1
  have hFsphere : MapsTo F (sphere 0 1 ∩ F.source) (sphere 0 1) := by
    intro x hx
    have h := hFi.frontier hx.2
    rw [frontier_closedBall _ one_ne_zero] at h
    exact h.mpr hx.1
  have hFφ (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ closedBall 0 R) :
      (φ x).val ∈ F.source := by
    rw [hFs]
    exact hsource x hx
  have hK' : IsCompact (D₀.symm '' K) := hK.image D₀.symm.continuous
  have hKφ' : D₀.symm '' K ⊆ Subtype.val '' (φ '' ball 0 R) := by
    rintro z ⟨y, hy, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hKφ hy
    simpa only [D₀.symm_apply_apply] using hw
  obtain ⟨q, hq, U, hU, hKU, hUF, heq⟩ :=
    F.exists_diffeomorph_eqOn_of_boundary_disk_chart m φ hR hφ hFφ hFsphere hFb hK' hKφ'
  let Q := (D₀.symm.trans q).trans D₁
  let V := D₀ '' U
  refine ⟨Q, ?_, V, D₀.toHomeomorph.isOpenMap U hU, ?_, ?_, ?_⟩
  · rw [← hD₀, ← hD₁]
    change (D₁ ∘ q ∘ D₀.symm) '' (D₀ '' closedBall 0 1) = D₁ '' closedBall 0 1
    rw [image_comp, image_comp, image_image D₀.symm D₀]
    simp only [D₀.symm_apply_apply, image_id']
    rw [hq]
  · intro x hx
    exact ⟨D₀.symm x, hKU (mem_image_of_mem D₀.symm hx), D₀.apply_symm_apply x⟩
  · rintro x ⟨y, hy, rfl⟩
    have h := hUF hy
    rwa [hFs] at h
  · rintro x ⟨y, hy, rfl⟩
    change D₁ (q (D₀.symm (D₀ y))) = c (D₀ y)
    rw [D₀.symm_apply_apply, heq hy, hF, D₁.apply_symm_apply]


theorem exists_diffeomorph_eqOn_neighborhood_of_boundary_disk
    (c : PartialDiffeomorph (𝓡 ((m + 1) + 1)) (𝓡 ((m + 1) + 1))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1)))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ∞)
    (D₀ D₁ : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))))
    {A B : Set (EuclideanSpace ℝ (Fin ((m + 1) + 1)))}
    (hD₀ : D₀ '' closedBall 0 1 = A) (hD₁ : D₁ '' closedBall 0 1 = B)
    (hc : c.toOpenPartialHomeomorph.IsImage A B)
    (φ : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1))
      (EuclideanSpace ℝ (Fin (m + 1)))
      (sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1) ∞)
    (hφ : closedBall 0 1 ⊆ φ.source)
    (hsource : ∀ x ∈ closedBall 0 1, D₀ (φ x).val ∈ c.source) :
    ∃ Q : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
        (EuclideanSpace ℝ (Fin ((m + 1) + 1))),
      Q '' A = B ∧ ∃ V, IsOpen V ∧
        D₀ '' (Subtype.val '' (φ '' closedBall 0 1)) ⊆ V ∧ V ⊆ c.source ∧ EqOn Q c V := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let f : E → EuclideanSpace ℝ (Fin ((m + 1) + 1)) := fun x => D₀ (φ x).val
  have hf : ContinuousOn f φ.source := D₀.continuous.comp_continuousOn
    (continuous_subtype_val.comp_continuousOn φ.toOpenPartialHomeomorph.continuousOn)
  let U := φ.source ∩ f ⁻¹' c.source
  have hU : IsOpen U := hf.isOpen_inter_preimage φ.open_source c.open_source
  have hballU : closedBall 0 1 ⊆ U := fun x hx => ⟨hφ hx, hsource x hx⟩
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : E) 1).exists_thickening_subset_open hU hballU
  rw [thickening_closedBall hδ zero_le_one] at hδU
  let R : ℝ := 1 + δ / 2
  have hR : 1 < R := by dsimp [R]; linarith
  have hRU : closedBall (0 : E) R ⊆ U :=
    (closedBall_subset_ball (by dsimp [R]; linarith : R < δ + 1)).trans hδU
  let K := D₀ '' (Subtype.val '' (φ '' closedBall 0 1))
  have hK : IsCompact K := by
    exact (((isCompact_closedBall (0 : E) 1).image_of_continuousOn
      (φ.toOpenPartialHomeomorph.continuousOn.mono hφ)).image continuous_subtype_val).image D₀.continuous
  have hKφ : K ⊆ D₀ '' (Subtype.val '' (φ '' ball 0 R)) :=
    image_mono (image_mono (image_mono (closedBall_subset_ball hR)))
  exact c.exists_diffeomorph_eqOn_of_diffeomorphic_balls m D₀ D₁ hD₀ hD₁ hc φ
    (zero_lt_one.trans hR) (fun x hx => (hRU hx).1) (fun x hx => (hRU hx).2) hK hKφ


theorem exists_diffeomorph_eqOn_neighborhood_of_rounded_corner_disk
    {P : Type*} [TopologicalSpace P]
    (c : PartialDiffeomorph (𝓡 ((m + 1) + 1)) (𝓡 ((m + 1) + 1))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1)))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ∞)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin ((m + 1) + 1))) (P × (ℝ × ℝ)))
    {A B : Set (EuclideanSpace ℝ (Fin ((m + 1) + 1)))}
    (hc : c.toOpenPartialHomeomorph.IsImage A B) (ε : ℝ)
    (D₀ D₁ : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))))
    (hD₀ : D₀ '' closedBall 0 1 = e.smoothAbsQuadrantSet A ε)
    (hD₁ : D₁ '' closedBall 0 1 =
      (c.symm.toOpenPartialHomeomorph.trans e).smoothAbsQuadrantSet B ε)
    (φ : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1))
      (EuclideanSpace ℝ (Fin (m + 1)))
      (sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1) ∞)
    (hφ : closedBall 0 1 ⊆ φ.source)
    (hsource : ∀ x ∈ closedBall 0 1, D₀ (φ x).val ∈ c.source) :
    ∃ Q : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
        (EuclideanSpace ℝ (Fin ((m + 1) + 1))),
      Q '' e.smoothAbsQuadrantSet A ε =
        (c.symm.toOpenPartialHomeomorph.trans e).smoothAbsQuadrantSet B ε ∧
      ∃ V, IsOpen V ∧ D₀ '' (Subtype.val '' (φ '' closedBall 0 1)) ⊆ V ∧
        V ⊆ c.source ∧ EqOn Q c V := by
  exact c.exists_diffeomorph_eqOn_neighborhood_of_boundary_disk m D₀ D₁ hD₀ hD₁
    (hc.smoothAbsQuadrantSet e ε) φ hφ hsource

end PartialDiffeomorph
end
-- ====== end DifferentialGeometry/Topology/Handle/BallPairComparison.lean ======

-- ====== begin DifferentialGeometry/Topology/Handle/RoundedHalfBall.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Handle

noncomputable def roundedHalfBallFunction (n : ℕ) (ε η : ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  Real.smoothMax ε (‖z‖ ^ 2 - 1) (-(EuclideanSpace.equivProdLast n z).2 - η)

theorem convexOn_roundedHalfBallFunction (n : ℕ) {ε : ℝ} (hε : 0 < ε) (η : ℝ) :
    ConvexOn ℝ univ (roundedHalfBallFunction n ε η) := by
  apply Real.smoothMax.comp_convexOn hε
  · convert! ((convexOn_norm (E := EuclideanSpace ℝ (Fin (n + 1))) convex_univ).pow
      (fun _ _ => norm_nonneg _) 2).add_const (-1) using 1
  · let A := EuclideanSpace.equivProdLast (𝕜 := ℝ) n
    let L := -((LinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp A.toLinearMap)
    convert! (L.convexOn convex_univ).add_const (-η) using 1

theorem contDiff_roundedHalfBallFunction (n : ℕ) (ε η : ℝ) :
    ContDiff ℝ ∞ (roundedHalfBallFunction n ε η) :=
  ((Real.smoothMax.contDiff ε).comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).prodMk
      ((EuclideanSpace.equivProdLast (𝕜 := ℝ) n).contDiff.snd.neg.sub contDiff_const)) :)

theorem roundedHalfBallFunction_nonpos_bounds (n : ℕ) {ε η : ℝ} (hε : 0 < ε)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : roundedHalfBallFunction n ε η z ≤ 0) :
    ‖z‖ ≤ 1 ∧ -η ≤ (EuclideanSpace.equivProdLast n z).2 := by
  have hmax := (Real.smoothMax.max_le hε (‖z‖ ^ 2 - 1)
    (-(EuclideanSpace.equivProdLast n z).2 - η)).trans hz
  obtain ⟨hx, hy⟩ := max_le_iff.mp hmax
  constructor <;> nlinarith [norm_nonneg z]

theorem roundedHalfBallFunction_eq_norm_sq_sub_one (n : ℕ) {ε η : ℝ} (hε : 0 < ε)
    {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hsep : ε ≤ ‖z‖ ^ 2 - 1 + (EuclideanSpace.equivProdLast n z).2 + η) :
    roundedHalfBallFunction n ε η z = ‖z‖ ^ 2 - 1 := by
  rw [roundedHalfBallFunction, Real.smoothMax.eq_max_of_le hε]
  · exact max_eq_left (by linarith)
  · exact (by linarith : ε ≤ (‖z‖ ^ 2 - 1) -
      (-(EuclideanSpace.equivProdLast n z).2 - η)).trans (le_abs_self _)

theorem roundedHalfBallFunction_eq_neg_height_sub (n : ℕ) {ε η : ℝ} (hε : 0 < ε)
    {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hsep : ε ≤ 1 - ‖z‖ ^ 2 - (EuclideanSpace.equivProdLast n z).2 - η) :
    roundedHalfBallFunction n ε η z = -(EuclideanSpace.equivProdLast n z).2 - η := by
  rw [roundedHalfBallFunction, Real.smoothMax.eq_max_of_le hε]
  · exact max_eq_right (by linarith)
  · exact (by linarith : ε ≤ -((‖z‖ ^ 2 - 1) -
      (-(EuclideanSpace.equivProdLast n z).2 - η))).trans (neg_le_abs _)

theorem roundedHalfBallFunction_eq_zero_iff_norm_eq_one (n : ℕ) {ε η : ℝ}
    (hε : 0 < ε) {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hsep : ε ≤ ‖z‖ ^ 2 - 1 + (EuclideanSpace.equivProdLast n z).2 + η) :
    roundedHalfBallFunction n ε η z = 0 ↔ ‖z‖ = 1 := by
  rw [roundedHalfBallFunction_eq_norm_sq_sub_one n hε hsep]
  constructor <;> intro hz <;> nlinarith [norm_nonneg z]

theorem roundedHalfBallFunction_eq_zero_iff_height_eq_neg (n : ℕ) {ε η : ℝ}
    (hε : 0 < ε) {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hsep : ε ≤ 1 - ‖z‖ ^ 2 - (EuclideanSpace.equivProdLast n z).2 - η) :
    roundedHalfBallFunction n ε η z = 0 ↔ (EuclideanSpace.equivProdLast n z).2 = -η := by
  rw [roundedHalfBallFunction_eq_neg_height_sub n hε hsep]
  constructor <;> intro hz <;> linarith

theorem roundedHalfBallFunction_eq_zero_sphere (n : ℕ) {ε η : ℝ} (hε : 0 < ε)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : ‖z‖ = 1)
    (hy : ε - η ≤ (EuclideanSpace.equivProdLast n z).2) :
    roundedHalfBallFunction n ε η z = 0 := by
  apply (roundedHalfBallFunction_eq_zero_iff_norm_eq_one n hε ?_).mpr hz
  rw [hz]
  linarith

theorem roundedHalfBallFunction_eq_zero_disk (n : ℕ) {ε η : ℝ} (hε : 0 < ε)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : ‖z‖ ^ 2 ≤ 1 - ε)
    (hy : (EuclideanSpace.equivProdLast n z).2 = -η) :
    roundedHalfBallFunction n ε η z = 0 := by
  apply (roundedHalfBallFunction_eq_zero_iff_height_eq_neg n hε ?_).mpr hy
  rw [hy]
  linarith

theorem roundedHalfBallFunction_nonpos_of_mem_upperHalfBall (n : ℕ) {ε η : ℝ}
    (hε : 0 < ε) (hη : ε ≤ η) {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : ‖z‖ ≤ 1) (hy : 0 ≤ (EuclideanSpace.equivProdLast n z).2) :
    roundedHalfBallFunction n ε η z ≤ 0 := by
  have hx : ‖z‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg z]
  have hheight : -(EuclideanSpace.equivProdLast n z).2 - η ≤ -ε := by linarith
  have hbound := (Real.smoothMax.monotone_left ε
    (-(EuclideanSpace.equivProdLast n z).2 - η) hx).trans
      (Real.smoothMax.monotone_right ε 0 hheight)
  have hzero : Real.smoothMax ε 0 (-ε) = 0 := by
    have hsep : ε ≤ |(0 : ℝ) - -ε| := by simp [abs_of_pos hε]
    rw [Real.smoothMax.eq_max_of_le hε hsep]
    exact max_eq_left (by linarith)
  exact hbound.trans_eq hzero

theorem isCompact_sublevel_roundedHalfBallFunction (n : ℕ) {ε η : ℝ} (hε : 0 < ε) :
    IsCompact {z | roundedHalfBallFunction n ε η z ≤ 0} :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).of_isClosed_subset
    (isClosed_le (contDiff_roundedHalfBallFunction n ε η).continuous continuous_const)
    (fun _ hz => mem_closedBall_zero_iff.mpr (roundedHalfBallFunction_nonpos_bounds n hε hz).1)

theorem exists_diffeomorph_roundedHalfBall_at (n : ℕ) {ε η : ℝ}
    (hε : 0 < ε) (c : EuclideanSpace ℝ (Fin (n + 1)))
    (hsmall : ε < min (1 - ‖c‖ ^ 2) ((EuclideanSpace.equivProdLast n c).2 + η)) :
    ∃ D : (EuclideanSpace ℝ (Fin (n + 1))) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin (n + 1))),
      D 0 = c ∧
      D '' closedBall 0 1 = {z | roundedHalfBallFunction n ε η z ≤ 0} ∧
      D '' ball 0 1 = {z | roundedHalfBallFunction n ε η z < 0} ∧
      D '' sphere 0 1 = {z | roundedHalfBallFunction n ε η z = 0} := by
  have hneg : roundedHalfBallFunction n ε η c < 0 := by
    have hb := Real.smoothMax.le_max_add hε (‖c‖ ^ 2 - 1)
      (-(EuclideanSpace.equivProdLast n c).2 - η)
    have hmax : max (‖c‖ ^ 2 - 1) (-(EuclideanSpace.equivProdLast n c).2 - η) < -ε :=
      max_lt (by linarith [hsmall.trans_le (min_le_left _ _)])
        (by linarith [hsmall.trans_le (min_le_right _ _)])
    exact hb.trans_lt (by linarith)
  obtain ⟨D, hD0, _, hclosed, hopen, hsphere⟩ :=
    Diffeomorph.exists_diffeomorph_convex_sublevel (convexOn_roundedHalfBallFunction n hε η)
      (contDiff_roundedHalfBallFunction n ε η)
      (isCompact_sublevel_roundedHalfBallFunction n hε).isBounded hneg
  exact ⟨D, hD0, hclosed, hopen, hsphere⟩

theorem exists_diffeomorph_roundedHalfBall (n : ℕ) {ε η : ℝ}
    (hε : 0 < ε) (hsmall : ε < min 1 η) :
    ∃ D : (EuclideanSpace ℝ (Fin (n + 1))) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin (n + 1))),
      D 0 = 0 ∧
      D '' closedBall 0 1 = {z | roundedHalfBallFunction n ε η z ≤ 0} ∧
      D '' ball 0 1 = {z | roundedHalfBallFunction n ε η z < 0} ∧
      D '' sphere 0 1 = {z | roundedHalfBallFunction n ε η z = 0} := by
  exact exists_diffeomorph_roundedHalfBall_at n hε 0 (by simpa using hsmall)

theorem exists_diffeomorph_roundedHalfBall_zero (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hsmall : ε < 1 / 2) :
    ∃ D : (EuclideanSpace ℝ (Fin (n + 1))) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin (n + 1))),
      D 0 = (EuclideanSpace.equivProdLast n).symm (0, 1 / 2) ∧
      D '' closedBall 0 1 = {z | roundedHalfBallFunction n ε 0 z ≤ 0} ∧
      D '' ball 0 1 = {z | roundedHalfBallFunction n ε 0 z < 0} ∧
      D '' sphere 0 1 = {z | roundedHalfBallFunction n ε 0 z = 0} := by
  apply exists_diffeomorph_roundedHalfBall_at n hε
  rw [EuclideanSpace.norm_sq_equivProdLast_symm]
  norm_num
  exact hsmall

end DifferentialGeometry.Topology.Handle
end
-- ====== end DifferentialGeometry/Topology/Handle/RoundedHalfBall.lean ======

-- ====== begin DifferentialGeometry/Topology/Handle/RoundedHalfBallDisk.lean ======
section


open Set Metric Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Handle

private noncomputable def diskRoundingHeight {E : Type*} [NormedAddCommGroup E]
    (r ε : ℝ) (x : E) : ℝ := (Real.smoothAbs ε (r ^ 2 - ‖x‖ ^ 2) - (r ^ 2 - ‖x‖ ^ 2)) / 2

private noncomputable def diskRoundingRadiusSq {E : Type*} [NormedAddCommGroup E]
    (r ε : ℝ) (x : E) : ℝ :=
  r ^ 2 - (r ^ 2 - ‖x‖ ^ 2 + Real.smoothAbs ε (r ^ 2 - ‖x‖ ^ 2)) / 2 -
    diskRoundingHeight r ε x ^ 2

private theorem diskRoundingRadiusSq_add_height {E : Type*} [NormedAddCommGroup E]
    (r ε : ℝ) (x : E) :
    diskRoundingRadiusSq r ε x + diskRoundingHeight r ε x ^ 2 + diskRoundingHeight r ε x = ‖x‖ ^ 2 := by
  unfold diskRoundingRadiusSq diskRoundingHeight
  ring

private theorem contDiff_diskRoundingHeight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r ε : ℝ) : ContDiff ℝ ∞ (diskRoundingHeight (E := E) r ε) :=
  (((Real.smoothAbs.contDiff ε).comp (contDiff_const.sub (contDiff_norm_sq ℝ))).sub
    (contDiff_const.sub (contDiff_norm_sq ℝ))).div_const 2

private theorem contDiff_diskRoundingRadiusSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r ε : ℝ) : ContDiff ℝ ∞ (diskRoundingRadiusSq (E := E) r ε) :=
  (contDiff_const.sub (((contDiff_const.sub (contDiff_norm_sq ℝ)).add
    ((Real.smoothAbs.contDiff ε).comp (contDiff_const.sub (contDiff_norm_sq ℝ)))).div_const 2)).sub
      ((contDiff_diskRoundingHeight r ε).pow 2)

private theorem halfBallRounding_zero_snd_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r ε : ℝ) {x : E} (hx : x ≠ 0) :
    halfBallRounding r ε (x, 0) =
      ((Real.sqrt (diskRoundingRadiusSq r ε x) / ‖x‖) • x, diskRoundingHeight r ε x) := by
  simp [halfBallRounding, hx, diskRoundingRadiusSq, diskRoundingHeight]

private theorem contDiffOn_halfBallRounding_zero_snd {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r ε : ℝ) :
    ContDiffOn ℝ ∞ (fun x : E => halfBallRounding r ε (x, 0))
      {x | x ≠ 0 ∧ 0 < diskRoundingRadiusSq r ε x} := by
  have hnorm : ContDiffOn ℝ ∞ (fun x : E => ‖x‖) {x | x ≠ 0 ∧ 0 < diskRoundingRadiusSq r ε x} :=
    fun x hx => (contDiffAt_norm ℝ hx.1).contDiffWithinAt
  have h := ((((contDiff_diskRoundingRadiusSq (E := E) r ε).contDiffOn.sqrt
    (s := {x | x ≠ 0 ∧ 0 < diskRoundingRadiusSq r ε x})
    (fun x hx => hx.2.ne')).div hnorm (fun x hx => norm_ne_zero_iff.mpr hx.1)).smul
      contDiffOn_id).prodMk (contDiff_diskRoundingHeight r ε).contDiffOn
  exact h.congr (fun x hx => halfBallRounding_zero_snd_eq r ε hx.1)

private noncomputable def diskRoundingInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E × ℝ) : E := (Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2 + p.2) / ‖p.1‖) • p.1

private theorem norm_halfBallRounding_zero_snd {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (r ε : ℝ) {x : E} (hx : x ≠ 0) :
    ‖(halfBallRounding r ε (x, 0)).1‖ = Real.sqrt (diskRoundingRadiusSq r ε x) := by
  rw [halfBallRounding_zero_snd_eq r ε hx]
  simp only [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_norm,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

private theorem diskRoundingInverse_left_inv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (r ε : ℝ) {x : E}
    (hx : x ≠ 0) (hpos : 0 < diskRoundingRadiusSq r ε x) :
    diskRoundingInverse (halfBallRounding r ε (x, 0)) = x := by
  have hn := norm_halfBallRounding_zero_snd r ε hx
  have hb : (halfBallRounding r ε (x, 0)).2 = diskRoundingHeight r ε x := by
    rw [halfBallRounding_zero_snd_eq r ε hx]
  unfold diskRoundingInverse
  rw [hn, hb, Real.sq_sqrt hpos.le, diskRoundingRadiusSq_add_height, Real.sqrt_sq (norm_nonneg _)]
  rw [halfBallRounding_zero_snd_eq r ε hx]
  dsimp
  rw [smul_smul, div_mul_div_cancel₀ (Real.sqrt_pos.mpr hpos).ne',
    div_self (norm_ne_zero_iff.mpr hx), one_smul]

private theorem contDiffAt_diskRoundingInverse {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : E × ℝ} (hp : p.1 ≠ 0)
    (hpos : 0 < ‖p.1‖ ^ 2 + p.2 ^ 2 + p.2) :
    ContDiffAt ℝ ∞ (diskRoundingInverse (E := E)) p := by
  have hs : ContDiff ℝ ∞ (fun q : E × ℝ => ‖q.1‖ ^ 2 + q.2 ^ 2 + q.2) :=
    (((contDiff_norm_sq ℝ).comp contDiff_fst).add (contDiff_snd.pow 2)).add contDiff_snd
  exact ((hs.contDiffAt.sqrt hpos.ne').div
    ((contDiffAt_norm ℝ hp).comp p contDiffAt_fst) (norm_ne_zero_iff.mpr hp)).smul contDiffAt_fst

private theorem injective_fderiv_halfBallRounding_zero_snd_of_pos {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r ε : ℝ) {x : E}
    (hx : x ≠ 0) (hpos : 0 < diskRoundingRadiusSq r ε x) :
    Function.Injective (fderiv ℝ (fun y : E => halfBallRounding r ε (y, 0)) x) := by
  let f : E → E × ℝ := fun y => halfBallRounding r ε (y, 0)
  let U : Set E := {y | y ≠ 0 ∧ 0 < diskRoundingRadiusSq r ε y}
  have hU : IsOpen U := (isOpen_compl_singleton (x := (0 : E))).inter
    (isOpen_lt (continuous_const (y := (0 : ℝ))) (contDiff_diskRoundingRadiusSq r ε).continuous)
  have hfx : (f x).1 ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_halfBallRounding_zero_snd r ε hx]
    exact (Real.sqrt_pos.mpr hpos).ne'
  have hb : (f x).2 = diskRoundingHeight r ε x := by
    change (halfBallRounding r ε (x, 0)).2 = _
    rw [halfBallRounding_zero_snd_eq r ε hx]
  have hrec : ‖(f x).1‖ ^ 2 + (f x).2 ^ 2 + (f x).2 = ‖x‖ ^ 2 := by
    rw [norm_halfBallRounding_zero_snd r ε hx, hb, Real.sq_sqrt hpos.le,
      diskRoundingRadiusSq_add_height]
  have hK := (contDiffAt_diskRoundingInverse hfx
    (by rw [hrec]; exact sq_pos_of_pos (norm_pos_iff.mpr hx))).differentiableAt (by simp)
  have hf := ((contDiffOn_halfBallRounding_zero_snd r ε).contDiffAt
    (hU.mem_nhds ⟨hx, hpos⟩)).differentiableAt (by simp)
  have hc := hK.hasFDerivAt.comp x hf.hasFDerivAt
  have hid : HasFDerivAt (diskRoundingInverse ∘ f) (ContinuousLinearMap.id ℝ E) x := by
    apply (hasFDerivAt_id x).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds ⟨hx, hpos⟩] with y hy
    exact diskRoundingInverse_left_inv r ε hy.1 hy.2
  have hder := hc.unique hid
  have hinj : Function.Injective ((fderiv ℝ diskRoundingInverse (f x)).comp (fderiv ℝ f x)) := by
    rw [hder]
    exact Function.injective_id
  exact Function.Injective.of_comp hinj

private theorem diskRoundingRadiusSq_pos {E : Type*}
    [NormedAddCommGroup E] {r ε : ℝ} (hε : 0 < ε) (hsmall : ε < min 1 (r ^ 2))
    {x : E} (hx : x ≠ 0) (hxr : ‖x‖ ^ 2 ≤ r ^ 2) :
    0 < diskRoundingRadiusSq r ε x := by
  by_cases h : ε ≤ r ^ 2 - ‖x‖ ^ 2
  · simp only [diskRoundingRadiusSq, diskRoundingHeight,
      Real.smoothAbs.eq_self_of_le hε h]
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hx)]
  · let p : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
      ⟨(r ^ 2 - ‖x‖ ^ 2, 0), sub_nonneg.mpr hxr, le_rfl⟩
    have hn := Homeomorph.smoothAbsQuadrant_nonneg hε p
    have hs := Homeomorph.smoothAbsQuadrant_sum_le hε p (by dsimp [p]; linarith)
    simp only [Homeomorph.smoothAbsQuadrant_apply, p, sub_zero, add_zero] at hn hs
    have hb : 0 ≤ diskRoundingHeight r ε x := hn.2
    have hb1 : diskRoundingHeight r ε x ≤ 1 := by
      dsimp [diskRoundingHeight]
      linarith [hn.1, (lt_min_iff.mp hsmall).1]
    have hb2 : diskRoundingHeight r ε x ^ 2 ≤ diskRoundingHeight r ε x :=
      by nlinarith
    dsimp [diskRoundingRadiusSq, diskRoundingHeight]
    dsimp [diskRoundingHeight] at hb2
    linarith [(lt_min_iff.mp hsmall).2]

private theorem halfBallRounding_zero_snd_eqOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r ε : ℝ} (hε : 0 < ε) :
    EqOn (fun x : E => halfBallRounding r ε (x, 0)) (fun x => (x, 0))
      {x | ε < r ^ 2 - ‖x‖ ^ 2} := by
  intro x hx
  apply halfBallRounding_eq_self r hε
  simpa using hx.le

private theorem exists_contDiffOn_halfBallRounding_zero_snd {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r ε : ℝ}
    (hε : 0 < ε) (hsmall : ε < min 1 (r ^ 2))
    {x : E} (hxr : ‖x‖ ^ 2 ≤ r ^ 2) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ContDiffOn ℝ ∞ (fun y : E => halfBallRounding r ε (y, 0)) U ∧
      Function.Injective (fderiv ℝ (fun y : E => halfBallRounding r ε (y, 0)) x) := by
  by_cases hx : x = 0
  · let U : Set E := {y | ε < r ^ 2 - ‖y‖ ^ 2}
    have hU : IsOpen U := isOpen_lt continuous_const
      (continuous_const.sub (continuous_norm.pow 2))
    have hxU : x ∈ U := by simpa [U, hx] using (lt_min_iff.mp hsmall).2
    have heq := halfBallRounding_zero_snd_eqOn (E := E) (r := r) hε
    have hf : ContDiffOn ℝ ∞ (fun y : E => halfBallRounding r ε (y, 0)) U :=
      (contDiff_id.prodMk contDiff_const).contDiffOn.congr heq
    refine ⟨U, hU, hxU, hf, ?_⟩
    have hder : HasFDerivAt (fun y : E => halfBallRounding r ε (y, 0))
        (ContinuousLinearMap.id ℝ E |>.prod 0) x :=
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (0 : ℝ) x)).congr_of_eventuallyEq
        (by
          filter_upwards [hU.mem_nhds hxU] with y hy
          exact heq hy)
    rw [hder.fderiv]
    intro y z h
    exact congrArg Prod.fst h
  · let U : Set E := {y | y ≠ 0 ∧ 0 < diskRoundingRadiusSq r ε y}
    have hU : IsOpen U := (isOpen_compl_singleton (x := (0 : E))).inter
      (isOpen_lt (continuous_const (y := (0 : ℝ))) (contDiff_diskRoundingRadiusSq r ε).continuous)
    have hpos := diskRoundingRadiusSq_pos hε hsmall hx hxr
    exact ⟨U, hU, ⟨hx, hpos⟩, contDiffOn_halfBallRounding_zero_snd r ε,
      injective_fderiv_halfBallRounding_zero_snd_of_pos r ε hx hpos⟩

private theorem isImmersionAt_halfBallRounding_zero_snd {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r ε : ℝ} (hε : 0 < ε) (hsmall : ε < min 1 (r ^ 2))
    {x : E} (hxr : ‖x‖ ^ 2 ≤ r ^ 2) :
    _root_.Manifold.IsImmersionAt 𝓘(ℝ, E) 𝓘(ℝ, E × ℝ) ∞
      (fun y : E => halfBallRounding r ε (y, 0)) x := by
  obtain ⟨U, hU, hxU, hf, hinj⟩ := exists_contDiffOn_halfBallRounding_zero_snd hε hsmall hxr
  exact Manifold.isImmersionAt_of_injective_hasFDerivAt (by simp) hU hxU hf
    ((hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt hinj

theorem contDiffOn_halfBallRounding_disk {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r ε : ℝ}
    (hε : 0 < ε) (hsmall : ε < min 1 (r ^ 2)) :
    ContDiffOn ℝ ∞ (fun x : E => halfBallRounding r ε (x, 0)) {x | ‖x‖ ^ 2 ≤ r ^ 2} := by
  intro x hx
  obtain ⟨U, hU, hxU, hf, _⟩ := exists_contDiffOn_halfBallRounding_zero_snd hε hsmall hx
  exact (hf.contDiffAt (hU.mem_nhds hxU)).contDiffWithinAt

private theorem halfBallRounding_zero_snd_mem_level_of_pos {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r ε : ℝ}
    (hε : 0 < ε) {x : E} (hx0 : x ≠ 0) (hpos : 0 < diskRoundingRadiusSq r ε x) :
    Real.smoothMax ε (‖(halfBallRounding r ε (x, 0)).1‖ ^ 2 +
      (halfBallRounding r ε (x, 0)).2 ^ 2 - r ^ 2)
        (-(halfBallRounding r ε (x, 0)).2) = 0 := by
  rw [norm_halfBallRounding_zero_snd r ε hx0, Real.sq_sqrt hpos.le,
    halfBallRounding_zero_snd_eq r ε hx0]
  dsimp only
  unfold diskRoundingRadiusSq diskRoundingHeight Real.smoothMax
  rw [show r ^ 2 - (r ^ 2 - ‖x‖ ^ 2 + Real.smoothAbs ε (r ^ 2 - ‖x‖ ^ 2)) / 2 -
      ((Real.smoothAbs ε (r ^ 2 - ‖x‖ ^ 2) - (r ^ 2 - ‖x‖ ^ 2)) / 2) ^ 2 +
      ((Real.smoothAbs ε (r ^ 2 - ‖x‖ ^ 2) - (r ^ 2 - ‖x‖ ^ 2)) / 2) ^ 2 - r ^ 2 -
      -((Real.smoothAbs ε (r ^ 2 - ‖x‖ ^ 2) - (r ^ 2 - ‖x‖ ^ 2)) / 2) =
      -(r ^ 2 - ‖x‖ ^ 2) by ring, Real.smoothAbs.neg hε.ne']
  ring


theorem halfBallRounding_disk_mem_level {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r ε : ℝ}
    (hε : 0 < ε) (hsmall : ε < min 1 (r ^ 2)) {x : E} (hx : ‖x‖ ^ 2 ≤ r ^ 2) :
    Real.smoothMax ε (‖(halfBallRounding r ε (x, 0)).1‖ ^ 2 +
      (halfBallRounding r ε (x, 0)).2 ^ 2 - r ^ 2)
        (-(halfBallRounding r ε (x, 0)).2) = 0 := by
  by_cases hx0 : x = 0
  · subst x
    simp only [halfBallRounding_zero_fst, norm_zero, zero_pow two_ne_zero, add_zero, zero_sub,
      neg_zero]
    rw [Real.smoothMax.eq_max_of_le hε]
    · exact max_eq_right (neg_nonpos.mpr (sq_nonneg r))
    · simpa only [sub_zero, abs_neg, abs_of_nonneg (sq_nonneg r)] using
        (hsmall.trans_le (min_le_right _ _)).le
  · exact halfBallRounding_zero_snd_mem_level_of_pos hε hx0
      (diskRoundingRadiusSq_pos hε hsmall hx0 hx)

theorem halfBallRounding_disk_boundary {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r)
    (ε : ℝ) {x : E} (hx : ‖x‖ = r) :
    halfBallRounding r ε (x, 0) =
      ((Real.sqrt (r ^ 2 - Real.smoothAbs ε 0 / 2 - (Real.smoothAbs ε 0 / 2) ^ 2) / r) • x,
        Real.smoothAbs ε 0 / 2) := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne hr.ne')
  rw [halfBallRounding_zero_snd_eq r ε hx0]
  simp only [diskRoundingRadiusSq, diskRoundingHeight, hx, sub_self, zero_add, sub_zero]

theorem exists_open_halfBallRounding_disk {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r ε : ℝ}
    (hε : 0 < ε) (hsmall : ε < min 1 (r ^ 2)) :
    ∃ U : Set E, IsOpen U ∧ {x | ‖x‖ ^ 2 ≤ r ^ 2} ⊆ U ∧
      ContDiffOn ℝ ∞ (fun x : E => halfBallRounding r ε (x, 0)) U ∧
      (∀ x ∈ U, Function.Injective
        (fderiv ℝ (fun y : E => halfBallRounding r ε (y, 0)) x)) ∧
      (∀ x ∈ U, Real.smoothMax ε (‖(halfBallRounding r ε (x, 0)).1‖ ^ 2 +
        (halfBallRounding r ε (x, 0)).2 ^ 2 - r ^ 2)
          (-(halfBallRounding r ε (x, 0)).2) = 0) ∧
      InjOn (fun x : E => halfBallRounding r ε (x, 0)) U := by
  let U₀ : Set E := {x | ε < r ^ 2 - ‖x‖ ^ 2}
  let U₁ : Set E := {x | x ≠ 0 ∧ 0 < diskRoundingRadiusSq r ε x}
  have hU₀ : IsOpen U₀ := isOpen_lt continuous_const
    (continuous_const.sub (continuous_norm.pow 2))
  have hU₁ : IsOpen U₁ := (isOpen_compl_singleton (x := (0 : E))).inter
    (isOpen_lt (continuous_const (y := (0 : ℝ))) (contDiff_diskRoundingRadiusSq r ε).continuous)
  have heq := halfBallRounding_zero_snd_eqOn (E := E) (r := r) hε
  have h₀ : ContDiffOn ℝ ∞ (fun x : E => halfBallRounding r ε (x, 0)) U₀ :=
    (contDiff_id.prodMk contDiff_const).contDiffOn.congr heq
  refine ⟨U₀ ∪ U₁, hU₀.union hU₁, ?_,
    h₀.union_of_isOpen (contDiffOn_halfBallRounding_zero_snd r ε) hU₀ hU₁, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hx0 : x = 0
    · left
      simpa [U₀, hx0] using (hsmall.trans_le (min_le_right _ _))
    · exact Or.inr ⟨hx0, diskRoundingRadiusSq_pos hε hsmall hx0 hx⟩
  · intro x hx
    rcases hx with hx | hx
    · have hder : HasFDerivAt (fun y : E => halfBallRounding r ε (y, 0))
          ((ContinuousLinearMap.id ℝ E).prod 0) x :=
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (0 : ℝ) x)).congr_of_eventuallyEq
          (by filter_upwards [hU₀.mem_nhds hx] with y hy; exact heq hy)
      rw [hder.fderiv]
      intro y z h
      exact congrArg Prod.fst h
    · exact injective_fderiv_halfBallRounding_zero_snd_of_pos r ε hx.1 hx.2
  · intro x hx
    rcases hx with hx | hx
    · have hxid : halfBallRounding r ε (x, 0) = (x, 0) := heq hx
      rw [hxid]
      simp only [zero_pow two_ne_zero, add_zero, neg_zero]
      rw [Real.smoothMax.eq_max_of_le hε]
      · apply max_eq_right
        linarith [show ε < r ^ 2 - ‖x‖ ^ 2 from hx]
      · rw [sub_zero, abs_of_nonpos (by linarith [show ε < r ^ 2 - ‖x‖ ^ 2 from hx])]
        linarith [show ε < r ^ 2 - ‖x‖ ^ 2 from hx]
    · exact halfBallRounding_zero_snd_mem_level_of_pos hε hx.1 hx.2
  · have hleft : LeftInvOn (diskRoundingInverse (E := E))
        (fun x : E => halfBallRounding r ε (x, 0)) (U₀ ∪ U₁) := by
      intro x hx
      rcases hx with hx | hx
      · have hxid : halfBallRounding r ε (x, 0) = (x, 0) := heq hx
        change diskRoundingInverse (halfBallRounding r ε (x, 0)) = x
        rw [hxid]
        by_cases hx0 : x = 0
        · simp [diskRoundingInverse, hx0]
        · simp [diskRoundingInverse, Real.sqrt_sq (norm_nonneg x),
            div_self (norm_ne_zero_iff.mpr hx0)]
      · exact diskRoundingInverse_left_inv r ε hx.1 hx.2
    exact hleft.injOn

attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

theorem isSmoothEmbedding_halfBallRounding_disk (m : ℕ) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hsmall : ε < min 1 (r ^ 2)) :
    _root_.Manifold.IsSmoothEmbedding (𝓡∂ (m + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)) × ℝ) ∞
      (fun x : ClosedCell (m + 1) => halfBallRounding r ε (r • x.val, 0)) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  have hb := (closedCellInclusion_isSmoothEmbedding m).continuousLinearEquiv_comp L
  have hnorm (x : ClosedCell (m + 1)) : ‖r • x.val‖ ^ 2 ≤ r ^ 2 := by
    have hx : ‖x.val‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using x.property
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith [norm_nonneg x.val, sq_nonneg (r * ‖x.val‖ - r)]
  have hi : _root_.Manifold.IsImmersion (𝓡∂ (m + 1)) 𝓘(ℝ, E × ℝ) ∞
      (fun x : ClosedCell (m + 1) => halfBallRounding r ε (r • x.val, 0)) := by
    apply DifferentialGeometry.Topology.Manifold.isImmersion_of_isImmersionAt
    intro x
    let hf := hb.isImmersion.isImmersionAt x
    let hg := isImmersionAt_halfBallRounding_zero_snd hε hsmall (hnorm x)
    let : CompleteSpace hf.complement :=
      _root_.Manifold.completeSpace_of_continuousLinearEquiv_prod hf.equiv
    let : CompleteSpace hg.complement :=
      _root_.Manifold.completeSpace_of_continuousLinearEquiv_prod hg.equiv
    exact (hf.isImmersionAtOfComplement_complement.comp_of_smoothBoundary
      hg.isImmersionAtOfComplement_complement).isImmersionAt
  refine ⟨hi, hi.contMDiff.continuous.isClosedEmbedding ?_ |>.isEmbedding⟩
  obtain ⟨H, hH⟩ := exists_homeomorph_halfBallRounding (E := E) r hε hsmall
  intro x y hxy
  let px : {p : E × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p.2} :=
    ⟨(r • x.val, 0), by simpa using And.intro (hnorm x) (le_refl (0 : ℝ))⟩
  let py : {p : E × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p.2} :=
    ⟨(r • y.val, 0), by simpa using And.intro (hnorm y) (le_refl (0 : ℝ))⟩
  have heq : H px = H py := Subtype.ext (by simpa only [hH] using hxy)
  have hp := congrArg (fun p => p.val.1) (H.injective heq)
  apply Subtype.ext
  exact (smul_right_injective E hr.ne') hp

theorem exists_partialDiffeomorph_roundedHalfBall_disk (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hsmall : ε < 1 / 2) :
    ∃ (D : (EuclideanSpace ℝ (Fin (n + 1))) ≃ₘ[ℝ]
        (EuclideanSpace ℝ (Fin (n + 1))))
      (ψ : PartialDiffeomorph (𝓡 n) (𝓡 n)
        (EuclideanSpace ℝ (Fin n))
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∞),
      D '' closedBall 0 1 = {z | roundedHalfBallFunction n ε 0 z ≤ 0} ∧
      D '' sphere 0 1 = {z | roundedHalfBallFunction n ε 0 z = 0} ∧
      closedBall 0 1 ⊆ ψ.source ∧
      ∀ x ∈ ψ.source, D (ψ x) = (EuclideanSpace.equivProdLast n).symm
        (halfBallRounding 1 ε (x, 0)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let F := EuclideanSpace ℝ (Fin (n + 1))
  let : Fact (Module.finrank ℝ F = n + 1) := ⟨by simp [F]⟩
  obtain ⟨D, _, hDb, _, hDs⟩ := exists_diffeomorph_roundedHalfBall_zero n hε hsmall
  obtain ⟨U, hU, hball, hη, hdη, hlevel, hinj⟩ :=
    exists_open_halfBallRounding_disk (E := E) hε (r := 1) (by norm_num; linarith)
  let η : E → E × ℝ := fun x => halfBallRounding 1 ε (x, 0)
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) n
  let T : (E × ℝ) ≃ₘ[ℝ] F := L.symm.toDiffeomorph.trans D.symm
  let f : E → F := T ∘ η
  have hf : ContDiffOn ℝ ∞ f U := T.contDiff.comp_contDiffOn hη
  have hnorm (x : E) (hx : x ∈ U) : ‖f x‖ = 1 := by
    have hlev : L.symm (η x) ∈ {z | roundedHalfBallFunction n ε 0 z = 0} := by
      change Real.smoothMax ε (‖L.symm (η x)‖ ^ 2 - 1)
        (-(L (L.symm (η x))).2 - 0) = 0
      rw [L.apply_symm_apply, sub_zero, EuclideanSpace.norm_sq_equivProdLast_symm]
      simpa only [η, one_pow, Real.norm_eq_abs, sq_abs] using hlevel x hx
    rw [← hDs] at hlev
    obtain ⟨y, hy, hyeq⟩ := hlev
    change ‖D.symm (L.symm (η x))‖ = 1
    rw [← hyeq, D.symm_apply_apply]
    exact mem_sphere_zero_iff_norm.mp hy
  have hd (x : E) (hx : x ∈ U) : Function.Injective (fderiv ℝ f x) := by
    have hT : Function.Injective (fderiv ℝ T (η x)) := by
      have h : Function.Injective (mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, F) T (η x)) :=
        ((T.isLocalDiffeomorph (η x)).mfderivToContinuousLinearEquiv (by simp)).injective
      simp only [mfderiv_eq_fderiv, TangentSpace] at h
      convert! h using 1
    rw [show f = T ∘ η from rfl, fderiv_comp x
      (T.contDiff.contDiffAt.differentiableAt (by simp))
      ((hη.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
    exact hT.comp (hdη x hx)
  obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (E := F) (x := 0) (r := 1) |>.mpr zero_le_one
  let p : sphere (0 : F) 1 := ⟨v, hv⟩
  let g := Manifold.sphereDirection p ∘ f
  have hg := Manifold.isLocalDiffeomorphOn_sphereDirection_comp_of_norm_eq_one
    (n := n) p hU hf hnorm hd (by simp [E])
  have hgeq (x : E) (hx : x ∈ U) : (g x : F) = f x := by
    change (Manifold.sphereDirection p (f x) : F) = f x
    rw [Manifold.coe_sphereDirection p
      (norm_ne_zero_iff.mp ((hnorm x hx).trans_ne one_ne_zero)), hnorm x hx, inv_one, one_smul]
  have hginj : InjOn g U := by
    intro x hx y hy hxy
    apply hinj hx hy
    apply T.injective
    exact (hgeq x hx).symm.trans ((congrArg Subtype.val hxy).trans (hgeq y hy))
  have hzero : (0 : E) ∈ U := hball (by change ‖(0 : E)‖ ^ 2 ≤ (1 : ℝ) ^ 2; simp)
  obtain ⟨ψ, hψs, _, hψ⟩ :=
    DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn hg hU ⟨0, hzero⟩ hginj
  refine ⟨D, ψ, hDb, hDs, ?_, ?_⟩
  · rw [hψs]
    intro x hx
    apply hball
    have hnormx := mem_closedBall_zero_iff.mp hx
    change ‖x‖ ^ 2 ≤ (1 : ℝ) ^ 2
    nlinarith [norm_nonneg x]
  · intro x hx
    have hxU : x ∈ U := hψs ▸ hx
    change D (ψ.toFun x).val = _
    rw [hψ, hgeq x hxU]
    exact D.apply_symm_apply _

theorem exists_diffeomorph_roundedHalfBall_disk (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hsmall : ε < 1 / 2) :
    ∃ (D : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
        (EuclideanSpace ℝ (Fin ((m + 1) + 1))))
      (u : ClosedCell (m + 1) →
        sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1),
      D '' closedBall 0 1 = {z | roundedHalfBallFunction (m + 1) ε 0 z ≤ 0} ∧
      D '' sphere 0 1 = {z | roundedHalfBallFunction (m + 1) ε 0 z = 0} ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u ∧
      ∀ x, D (u x) = (EuclideanSpace.equivProdLast (m + 1)).symm
        (halfBallRounding 1 ε (x.val, 0)) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + 1))) = (m + 1) + 1) :=
    ⟨by simp⟩
  obtain ⟨D, ψ, hDb, hDs, hs, hψ⟩ := exists_partialDiffeomorph_roundedHalfBall_disk (m + 1) hε hsmall
  let u : ClosedCell (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1 :=
    fun x => ψ x.val
  have hxsource (x : ClosedCell (m + 1)) : x.val ∈ ψ.source :=
    hs (mem_closedBall_zero_iff.mpr x.property)
  have hi : _root_.Manifold.IsImmersion (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u := by
    apply (closedCellInclusion_isSmoothEmbedding m).isImmersion.isLocalDiffeomorphOn_comp
    intro y
    obtain ⟨x, hx⟩ := y.property
    exact ψ.isLocalDiffeomorphAt _ _ _ (hx ▸ hxsource x)
  refine ⟨D, u, hDb, hDs, ⟨hi, ?_⟩, fun x => hψ x.val (hxsource x)⟩
  apply (hi.contMDiff.continuous.isClosedEmbedding ?_).isEmbedding
  intro x y hxy
  exact Subtype.ext (ψ.injOn (hxsource x) (hxsource y) hxy)

end DifferentialGeometry.Topology.Handle
end
-- ====== end DifferentialGeometry/Topology/Handle/RoundedHalfBallDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/Handle/RoundedHalfBallComparison.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace PartialDiffeomorph

variable (m : ℕ)

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨by simp⟩

theorem exists_diffeomorph_roundedHalfBall_comparison
    (c : PartialDiffeomorph (𝓡 ((m + 1) + 1)) (𝓡 ((m + 1) + 1))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))) (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ∞)
    (D : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin ((m + 1) + 1))))
    (v : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    {B : Set (EuclideanSpace ℝ (Fin ((m + 1) + 1)))} {ε : ℝ}
    (hε : 0 < ε) (hsmall : ε < 1 / 2)
    (hD : D '' closedBall 0 1 = B)
    (hc : c.toOpenPartialHomeomorph.IsImage
      {z | DifferentialGeometry.Topology.Handle.roundedHalfBallFunction (m + 1) ε 0 z ≤ 0} B)
    (hK : (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)).symm ''
      (closedBall 0 1 ×ˢ {(0 : ℝ)}) ⊆ c.source)
    (hstrip : {p : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × (ℝ × ℝ) |
      0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      ((c.symm.toOpenPartialHomeomorph.trans
        (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)).toHomeomorph.toOpenPartialHomeomorph).trans
          (OpenPartialHomeomorph.halfBallCorner 1 v)).target) :
    ∃ Q : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin ((m + 1) + 1))),
      Q '' {z | DifferentialGeometry.Topology.Handle.roundedHalfBallFunction (m + 1) ε 0 z ≤ 0} = B ∧
      ∃ V, IsOpen V ∧
        (fun x : EuclideanSpace ℝ (Fin (m + 1)) => (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)).symm
          (DifferentialGeometry.Topology.Handle.halfBallRounding 1 ε (x, 0))) '' closedBall 0 1 ⊆ V ∧
        V ⊆ c.source ∧ EqOn Q c V := by
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)
  let e := OpenPartialHomeomorph.halfBallCorner 1 v
  let d := (c.symm.toOpenPartialHomeomorph.trans L.toHomeomorph.toOpenPartialHomeomorph).trans e
  have hsource (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ closedBall 0 1) :
      L.symm (DifferentialGeometry.Topology.Handle.halfBallRounding 1 ε (x, 0)) ∈ c.source := by
    have hraw : L.symm (x, 0) ∈ c.source := hK ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
    by_cases hx0 : x = 0
    · subst x
      simpa only [DifferentialGeometry.Topology.Handle.halfBallRounding_zero_fst] using hraw
    · have hxs : (x, (0 : ℝ)) ∈ e.source := hx0
      have hdt : e (x, 0) ∈ d.target := by
        refine ⟨e.map_source hxs, ?_⟩
        change (True ∧ L.symm (e.symm (e (x, 0))) ∈ c.source)
        rwa [e.left_inv hxs, true_and]
      have hq : 0 ≤ (e (x, 0)).2.1 ∧ 0 ≤ (e (x, 0)).2.2 := by
        have hn := mem_closedBall_zero_iff.mp hx
        change 0 ≤ 1 ^ 2 - ‖x‖ ^ 2 - 0 ^ 2 ∧ 0 ≤ (0 : ℝ)
        exact ⟨by nlinarith [norm_nonneg x], le_rfl⟩
      have hnew := d.smoothAbsQuadrantMap_coordinate_mem_target hε hstrip hdt hq
      have hnewsource : L.symm (e.symm ((e (x, 0)).1,
          Real.smoothAbs.quadrantMap ε (e (x, 0)).2)) ∈ c.source := hnew.2.2
      have heq := DifferentialGeometry.Topology.Handle.halfBallRounding_halfBallCorner_symm
        1 ε v (e.map_source hxs)
      change DifferentialGeometry.Topology.Handle.halfBallRounding 1 ε (e.symm (e (x, 0))) =
        e.symm ((e (x, 0)).1, Real.smoothAbs.quadrantMap ε (e (x, 0)).2) at heq
      rw [e.left_inv hxs] at heq
      rwa [← heq] at hnewsource
  obtain ⟨D₀, ψ, hD₀, _, hψs, hψ⟩ :=
    DifferentialGeometry.Topology.Handle.exists_partialDiffeomorph_roundedHalfBall_disk (m + 1) hε hsmall
  obtain ⟨Q, hQ, V, hV, hKV, hVc, hQV⟩ :=
    c.exists_diffeomorph_eqOn_neighborhood_of_boundary_disk m D₀ D hD₀ hD hc ψ hψs (by
      intro x hx
      rw [hψ x (hψs hx)]
      exact hsource x hx)
  refine ⟨Q, hQ, V, hV, ?_, hVc, hQV⟩
  rintro z ⟨x, hx, rfl⟩
  apply hKV
  refine ⟨(ψ x).val, ⟨ψ x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
  exact hψ x (hψs hx)

end PartialDiffeomorph
end
-- ====== end DifferentialGeometry/Topology/Handle/RoundedHalfBallComparison.lean ======

-- ====== begin DifferentialGeometry/Topology/Handle/HalfBallAmbientRounding.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace OpenPartialHomeomorph

theorem halfBallCorner_closedBall_subset_target
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (v : sphere (0 : E) 1) {ε : ℝ} (hε : ε + ε ^ 2 < r ^ 2) :
    (univ : Set (sphere (0 : E) 1)) ×ˢ closedBall (0 : ℝ × ℝ) ε ⊆
      (halfBallCorner r v).target := by
  intro p hp
  have hb := hp.2
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le] at hb
  change 0 < r ^ 2 - p.2.1 - p.2.2 ^ 2
  nlinarith [mul_nonneg (sub_nonneg.mpr hb.2.2) (by linarith [hb.2.1] : 0 ≤ ε + p.2.2)]

end OpenPartialHomeomorph

namespace DifferentialGeometry.Topology.Handle

theorem halfBallRounding_eq_smoothAbsCorner
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (v : sphere (0 : E) 1) {ε : ℝ} (hε : 0 < ε) {p : E × ℝ}
    (hp : ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p.2)
    (hboundary : ‖p.1‖ ^ 2 + p.2 ^ 2 = r ^ 2 ∨ p.2 = 0) (hx : p.1 ≠ 0) :
    halfBallRounding r ε p = (OpenPartialHomeomorph.halfBallCorner r v).symm
      (((OpenPartialHomeomorph.halfBallCorner r v) p).1,
        Homeomorph.smoothAbsCorner hε ((OpenPartialHomeomorph.halfBallCorner r v) p).2) := by
  let e := OpenPartialHomeomorph.halfBallCorner r v
  have hps : p ∈ e.source := hx
  let q : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} := ⟨(e p).2, by
    change 0 ≤ r ^ 2 - ‖p.1‖ ^ 2 - p.2 ^ 2 ∧ 0 ≤ p.2
    exact ⟨by linarith [hp.1], hp.2⟩⟩
  have hq : q.val.1 = 0 ∨ q.val.2 = 0 := by
    rcases hboundary with h | h
    · left
      change r ^ 2 - ‖p.1‖ ^ 2 - p.2 ^ 2 = 0
      linarith
    · exact Or.inr h
  have heq := Homeomorph.smoothAbsCorner_eq_smoothAbsQuadrant hε q hq
  have h := halfBallRounding_halfBallCorner_symm r ε v (e.map_source hps)
  change halfBallRounding r ε (e.symm (e p)) =
    e.symm ((e p).1, (Homeomorph.smoothAbsQuadrant hε q).val) at h
  rw [e.left_inv hps, ← heq] at h
  exact h

theorem exists_homeomorph_halfBall_corner_rounding
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (r : ℝ) (v : sphere (0 : E) 1) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hsmall : ε + ε ^ 2 < r ^ 2) :
    ∃ H : (E × ℝ) ≃ₜ (E × ℝ),
      H '' {p : E × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p.2} =
        {p | Real.smoothMax ε (‖p.1‖ ^ 2 + p.2 ^ 2 - r ^ 2) (-p.2) ≤ 0} ∧
      (∀ x : E, ‖x‖ ^ 2 ≤ r ^ 2 → H (x, 0) = halfBallRounding r ε (x, 0)) ∧
      ∀ p : E × ℝ, ¬(‖p.1‖ ^ 2 = r ^ 2 ∧ p.2 = 0) →
        IsLocalDiffeomorphAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) ∞ H p ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) ∞ H.symm (H p) := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by
    rw [(Fact.out : Module.finrank ℝ E = n + 1)]
    omega)
  let e := PartialDiffeomorph.halfBallCorner (n := n) r v
  have ht : (univ : Set (sphere (0 : E) 1)) ×ˢ closedBall (0 : ℝ × ℝ) ε ⊆ e.target :=
    OpenPartialHomeomorph.halfBallCorner_closedBall_subset_target r v hsmall
  obtain ⟨H, hH, _, _, hKs, hfix, _, hquad, _, hloc⟩ := e.exists_homeomorph_smoothAbs_corner hε ht
  have hεr : ε < min 1 (r ^ 2) := lt_min hε1 (by nlinarith [sq_nonneg ε])
  refine ⟨H, ?_, ?_, ?_⟩
  · rw [hquad _ (fun p hp => OpenPartialHomeomorph.halfBallCorner_symm_mem_halfBall r v hp)]
    exact OpenPartialHomeomorph.smoothAbsQuadrantSet_halfBallCorner r v hε hεr
  · intro x hx
    by_cases hx0 : x = 0
    · subst x
      rw [halfBallRounding_zero_fst]
      apply hfix
      intro h
      exact hKs h rfl
    · rw [hH (x, 0) hx0]
      exact (halfBallRounding_eq_smoothAbsCorner r v hε
        (p := (x, 0)) (by simpa using And.intro hx (le_refl (0 : ℝ))) (Or.inr rfl) hx0).symm
  · intro p hp
    apply hloc p
    rintro ⟨⟨θ, z⟩, ⟨_, hz⟩, rfl⟩
    have hz' : z = 0 := hz
    subst z
    apply hp
    change ‖Real.sqrt (r ^ 2 - 0 - 0 ^ 2) • θ.val‖ ^ 2 = r ^ 2 ∧ (0 : ℝ) = 0
    simp only [zero_pow two_ne_zero, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), norm_eq_of_mem_sphere, mul_one,
      Real.sq_sqrt (sq_nonneg r), and_self]

end DifferentialGeometry.Topology.Handle
end
-- ====== end DifferentialGeometry/Topology/Handle/HalfBallAmbientRounding.lean ======

-- ====== begin DifferentialGeometry/Topology/Handle/HalfBallComparison.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace PartialDiffeomorph

variable (m : ℕ)

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨by simp⟩

theorem exists_diffeomorph_halfBall_comparison
    (c : PartialDiffeomorph (𝓡 ((m + 1) + 1)) (𝓡 ((m + 1) + 1))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))) (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ∞)
    (D : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))))
    (v : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    {A : Set (EuclideanSpace ℝ (Fin ((m + 1) + 1)))} {ε : ℝ}
    (hε : 0 < ε) (hsmall : ε < 1 / 2)
    (hc : c.toOpenPartialHomeomorph.IsImage
      {z | ‖z‖ ^ 2 ≤ 1 ∧ 0 ≤ (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1) z).2} A)
    (hK : (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)).symm ''
      (closedBall 0 1 ×ˢ {(0 : ℝ)}) ⊆ c.source)
    (hstrip : (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) ×ˢ
      closedBall (0 : ℝ × ℝ) ε ⊆
      ((c.symm.toOpenPartialHomeomorph.trans
        (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)).toHomeomorph.toOpenPartialHomeomorph).trans
          (OpenPartialHomeomorph.halfBallCorner 1 v)).target)
    (hD : D '' closedBall 0 1 =
      ((c.symm.toOpenPartialHomeomorph.trans
        (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)).toHomeomorph.toOpenPartialHomeomorph).trans
          (OpenPartialHomeomorph.halfBallCorner 1 v)).smoothAbsQuadrantSet A ε) :
    ∃ F : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
        (EuclideanSpace ℝ (Fin ((m + 1) + 1))),
      F '' {z | ‖z‖ ^ 2 ≤ 1 ∧ 0 ≤ (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1) z).2} = A ∧
      ∃ U, IsOpen U ∧
        (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)).symm ''
          (closedBall 0 1 ×ˢ {(0 : ℝ)}) ⊆ U ∧ U ⊆ c.source ∧ EqOn F c U := by
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let M := EuclideanSpace ℝ (Fin ((m + 1) + 1))
  let ep := PartialDiffeomorph.halfBallCorner (n := m) 1 v
  let e := L.toDiffeomorph.toPartialDiffeomorph.trans ep
  let f := c.symm.trans e
  let H : Set M := {z | ‖z‖ ^ 2 ≤ 1 ∧ 0 ≤ (L z).2}
  let Hp : Set (E × ℝ) := {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2}
  let K := L.symm '' (closedBall (0 : E) 1 ×ˢ {(0 : ℝ)})
  let Z := (univ : Set (sphere (0 : E) 1)) ×ˢ {(0 : ℝ × ℝ)}
  have hf : f.toOpenPartialHomeomorph =
      (c.symm.toOpenPartialHomeomorph.trans L.toHomeomorph.toOpenPartialHomeomorph).trans
        (OpenPartialHomeomorph.halfBallCorner 1 v) := by
    exact (OpenPartialHomeomorph.trans_assoc _ _ _).symm
  have hstripf : (univ : Set (sphere (0 : E) 1)) ×ˢ closedBall (0 : ℝ × ℝ) ε ⊆ f.target := by
    rw [show f.target = f.toOpenPartialHomeomorph.target from rfl, hf]
    exact hstrip
  have htri : {p : sphere (0 : E) 1 × (ℝ × ℝ) |
      0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆ f.target := by
    intro p hp
    apply hstripf
    refine ⟨mem_univ _, ?_⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp.1, abs_of_nonneg hp.2.1]
    constructor <;> linarith [hp.1, hp.2.1, hp.2.2]
  have hraw₀ : ∀ p ∈ e.target, e.symm p ∈ H ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 := by
    intro p hp
    have h := OpenPartialHomeomorph.halfBallCorner_symm_mem_halfBall 1 v hp.1
    change (‖L.symm (ep.symm p)‖ ^ 2 ≤ 1 ∧ 0 ≤ (L (L.symm (ep.symm p))).2) ↔ _
    rw [L.apply_symm_apply, EuclideanSpace.norm_sq_equivProdLast_symm]
    change (‖(ep.symm p).1‖ ^ 2 + (ep.symm p).2 ^ 2 ≤ 1 ^ 2 ∧ 0 ≤ (ep.symm p).2) ↔ _ at h
    simpa only [Real.norm_eq_abs, sq_abs, one_pow] using h
  have hraw₁ : ∀ p ∈ f.target, f.symm p ∈ A ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 := by
    intro p hp
    exact (hc hp.2).trans (hraw₀ p hp.1)
  have hL : L.symm.toHomeomorph.toOpenPartialHomeomorph.IsImage Hp H := by
    intro p hp
    change (‖L.symm p‖ ^ 2 ≤ 1 ∧ 0 ≤ (L (L.symm p)).2) ↔ _
    rw [L.apply_symm_apply, EuclideanSpace.norm_sq_equivProdLast_symm]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have hmodel : e.toOpenPartialHomeomorph.smoothAbsQuadrantSet H ε =
      {z | DifferentialGeometry.Topology.Handle.roundedHalfBallFunction (m + 1) ε 0 z ≤ 0} := by
    have hh := hL.smoothAbsQuadrantSet (OpenPartialHomeomorph.halfBallCorner 1 v) ε
    ext z
    have hz := hh (x := L z) (mem_univ _)
    change L.symm (L z) ∈ e.toOpenPartialHomeomorph.smoothAbsQuadrantSet H ε ↔
      L z ∈ (OpenPartialHomeomorph.halfBallCorner 1 v).smoothAbsQuadrantSet Hp ε at hz
    have hprod := OpenPartialHomeomorph.smoothAbsQuadrantSet_halfBallCorner 1 v hε
      (by simpa using hsmall.trans (by norm_num : (1 : ℝ) / 2 < 1))
    simp only [one_pow] at hprod
    change (OpenPartialHomeomorph.halfBallCorner 1 v).smoothAbsQuadrantSet Hp ε = _ at hprod
    rw [L.symm_apply_apply, hprod] at hz
    change z ∈ e.toOpenPartialHomeomorph.smoothAbsQuadrantSet H ε ↔ _
    rw [hz]
    change Real.smoothMax ε (‖(L z).1‖ ^ 2 + (L z).2 ^ 2 - 1) (-(L z).2) ≤ 0 ↔
      Real.smoothMax ε (‖z‖ ^ 2 - 1) (-(L z).2 - 0) ≤ 0
    rw [EuclideanSpace.norm_sq_equivProdLast (m + 1) z]
    simp only [Real.norm_eq_abs, sq_abs, sub_zero]
    rfl
  obtain ⟨R₀, R₁, h₀, _, _, hCs₀, hfix₀, _, hq₀, _, _,
    _, _, _, _, _, _, hq₁, _, _, _, _, _, _, hcompare⟩ :=
    c.exists_diffeomorph_smoothAbs_corner_comparison e hε hstripf
  have hR₀ : R₀ '' H =
      {z | DifferentialGeometry.Topology.Handle.roundedHalfBallFunction (m + 1) ε 0 z ≤ 0} :=
    (hq₀ H hraw₀).trans hmodel
  have hR₁ : R₁ '' A = f.toOpenPartialHomeomorph.smoothAbsQuadrantSet A ε := hq₁ A hraw₁
  have hcround := hc.smoothAbsQuadrantSet e.toOpenPartialHomeomorph ε
  rw [hmodel] at hcround
  change c.toOpenPartialHomeomorph.IsImage
    {z | DifferentialGeometry.Topology.Handle.roundedHalfBallFunction (m + 1) ε 0 z ≤ 0}
    (f.toOpenPartialHomeomorph.smoothAbsQuadrantSet A ε) at hcround
  rw [hf] at hcround
  obtain ⟨Q, hQ, V, hV, hKV, hVc, hQV⟩ :=
    c.exists_diffeomorph_roundedHalfBall_comparison m D v hε hsmall hD hcround hK
      (by
        have htri' := htri
        change {p : sphere (0 : E) 1 × (ℝ × ℝ) |
          0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆ f.toOpenPartialHomeomorph.target at htri'
        rw [hf] at htri'
        exact htri')
  have hmark (x : E) (hx : x ∈ closedBall 0 1) :
      R₀ (L.symm (x, 0)) = L.symm (DifferentialGeometry.Topology.Handle.halfBallRounding 1 ε (x, 0)) := by
    by_cases hx0 : x = 0
    · subst x
      rw [DifferentialGeometry.Topology.Handle.halfBallRounding_zero_fst]
      apply hfix₀
      intro hh
      have hs := hCs₀ hh
      change True ∧ (L (L.symm (0, 0))).1 ≠ 0 at hs
      exact hs.2 (congrArg Prod.fst (L.apply_symm_apply (0, 0)))
    · have hxs : L.symm (x, 0) ∈ e.source := by
        change True ∧ (L (L.symm (x, 0))).1 ≠ 0
        simpa only [L.apply_symm_apply, true_and] using hx0
      rw [h₀ _ hxs]
      change L.symm (ep.symm ((ep (L (L.symm (x, 0)))).1,
        Homeomorph.smoothAbsCorner hε (ep (L (L.symm (x, 0)))).2)) = _
      rw [L.apply_symm_apply]
      apply congrArg L.symm
      exact (DifferentialGeometry.Topology.Handle.halfBallRounding_eq_smoothAbsCorner 1 v hε
        (by have hn := mem_closedBall_zero_iff.mp hx
            change ‖x‖ ^ 2 + 0 ^ 2 ≤ 1 ^ 2 ∧ 0 ≤ (0 : ℝ)
            exact ⟨by nlinarith [norm_nonneg x], le_rfl⟩) (Or.inr rfl) hx0).symm
  have hRKV : R₀ '' K ⊆ V := by
    rintro z ⟨_, ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩, rfl⟩
    have ht0 : t = 0 := ht
    subst t
    rw [hmark x hx]
    exact hKV ⟨x, hx, rfl⟩
  have hZK : e.symm '' Z ⊆ K := by
    rintro z ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
    have hw0 : w = 0 := hw
    subst w
    refine ⟨(θ.val, 0), ⟨sphere_subset_closedBall θ.property, rfl⟩, ?_⟩
    change L.symm (θ.val, 0) = L.symm (Real.sqrt (1 ^ 2 - 0 - 0 ^ 2) • θ.val, 0)
    norm_num
  have hQAB : Q '' (R₀ '' H) = R₁ '' A := by
    rw [hR₀, hR₁, hf]
    exact hQ
  obtain ⟨F, _, hFA, hU, _, hFc⟩ := hcompare Q V hV
    ((image_mono hZK).trans hRKV) (hQV.mono inter_subset_left) H A hQAB
  exact ⟨F, hFA, c.source ∩ R₀ ⁻¹' V, hU,
    fun x hx => ⟨hK hx, hRKV ⟨x, hx, rfl⟩⟩, inter_subset_left, hFc⟩

end PartialDiffeomorph
end
-- ====== end DifferentialGeometry/Topology/Handle/HalfBallComparison.lean ======
