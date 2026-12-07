-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34PeriodicMeridianAlignment.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34DisjointMeridianPullback.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34DisjointMeridianDisk.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34RotatedMeridianSides.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34NullMeridianReturningArc.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34OutermostReturningDisk.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34InnermostLateralCap.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34EmptyReturningBigon.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34NullMeridianEmptyBigon.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianRegularPosition.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianPosition.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianNormalization.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianDiskNormalization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.LateralAnnulusLevels
import Submission.DG.Topology.PiecewiseLinear.CylindricalCircle
import Submission.DG.Topology.PiecewiseLinear.Section34PeriodicLateralExtension
import Submission.DG.Topology.PiecewiseLinear.Section34RegularCircleCylinder
import Submission.DG.Topology.PiecewiseLinear.Section34CylindricalMeridianBarrier
import Submission.DG.Topology.PiecewiseLinear.CylindricalFrontier
import Submission.DG.Topology.PiecewiseLinear.BallHomotopy
import Submission.DG.Topology.PiecewiseLinear.Section34NullMeridianReturningDisk
import Submission.DG.Topology.PiecewiseLinear.PlanarOutermostCrosscut
import Submission.DG.Topology.PiecewiseLinear.DiskCrosscut
import Submission.DG.Topology.PiecewiseLinear.Section34CappedLateralAnnulus
import Submission.DG.Topology.PiecewiseLinear.Section34CylindricalSeamCrosscuts
import Submission.DG.Topology.PiecewiseLinear.Section34CylindricalAnnuli
import Submission.DG.Topology.PiecewiseLinear.Section34ReturningArcComponent
import Submission.DG.Topology.PiecewiseLinear.LoopTheoremDiskArcSide
import Submission.DG.Topology.PiecewiseLinear.Section34RegularCylindricalCrossings
import Submission.DG.Topology.PiecewiseLinear.Section34CurveHeightSides
import Submission.DG.Topology.PiecewiseLinear.Section34MeridianSlideInvariants

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PeriodicMeridianAlignment.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPolyhedron.exists_end_fixed_prod_alignment {P : Set E} (hP : IsPolyhedron P)
    {Ψ : E × ℝ → E × ℝ} (hΨ : IsPLHomeomorphOn Ψ (P ×ˢ Icc 0 1) (P ×ˢ Icc 0 1))
    (hΨ0 : ∀ x ∈ P, Ψ (x, 0) = (x, 0)) {ν : E → E} (hν : IsPLHomeomorphOn ν P P)
    (hΨ1 : ∀ x ∈ P, Ψ (x, 1) = (ν x, 1)) :
    ∃ φ : E × ℝ → E × ℝ, IsPLHomeomorphOn φ (P ×ˢ Icc 0 1) (P ×ˢ Icc 0 1) ∧
      (∀ x ∈ P, φ (x, 0) = (x, 0)) ∧ (∀ x ∈ P, φ (x, 1) = (x, 1)) ∧
      EqOn φ Ψ (P ×ˢ Icc (0 : ℝ) (1 / 2)) := by
  let μ := Function.invFunOn ν P
  let Γ := Function.invFunOn Ψ (P ×ˢ Icc (0 : ℝ) 1)
  have hΓ : IsPLHomeomorphOn Γ (P ×ˢ Icc 0 1) (P ×ˢ Icc 0 1) := hΨ.symm
  have hμ : IsPLHomeomorphOn μ P P := hν.symm
  have hΓ0 (x : E) (hx : x ∈ P) : Γ (x, 0) = (x, 0) := by
    have h := hΨ.bijOn.invOn_invFunOn.1
      (show (x, (0 : ℝ)) ∈ P ×ˢ Icc 0 1 from ⟨hx, by norm_num⟩)
    rwa [hΨ0 x hx] at h
  have hΓ1 (x : E) (hx : x ∈ P) : Γ (x, 1) = (μ x, 1) := by
    have hxμ := hμ.bijOn.mapsTo hx
    have hνμ : ν (μ x) = x := hν.bijOn.invOn_invFunOn.2 hx
    have h := hΨ.bijOn.invOn_invFunOn.1
      (show (μ x, (1 : ℝ)) ∈ P ×ˢ Icc 0 1 from ⟨hxμ, by norm_num⟩)
    rwa [hΨ1 (μ x) hxμ, hνμ] at h
  obtain ⟨Θ, hΘ, hΘlo, hΘhi, -⟩ := hP.exists_isPLHomeomorphOn_prod_Icc_of_slab
    hΓ hΓ0 hμ hΓ1 (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) le_rfl
  refine ⟨Ψ ∘ Θ, hΘ.trans hΨ, ?_, ?_, fun z hz => congrArg Ψ (hΘlo z hz)⟩
  · intro x hx
    rw [Function.comp_apply, hΘlo (x, 0) ⟨hx, by norm_num⟩, hΨ0 x hx]
  · intro x hx
    rw [Function.comp_apply, hΘhi (x, 1) ⟨hx, by norm_num⟩,
      hΨ1 (μ x) (hμ.bijOn.mapsTo hx), hν.bijOn.invOn_invFunOn.2 hx]

theorem IsPLSphere.exists_periodic_prism_lateral_level
    {K : Set ((Fin 3 → ℝ) × ℝ)} (hK : IsPLSphere 1 K)
    (hKA : K ⊆ stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)
    (hess : ¬ ∃ (D : Set ((Fin 3 → ℝ) × ℝ)) (r : (Fin 3 → ℝ) → (Fin 3 → ℝ) × ℝ),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      D ⊆ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 ∧ r '' stdSimplexBoundary 2 = K) :
    ∃ φ : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ,
      IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ stdSimplexBoundary 2, φ (x, 0) = (x, 0)) ∧
      (∀ x ∈ stdSimplexBoundary 2, φ (x, 1) = (x, 1)) ∧
      φ '' (stdSimplexBoundary 2 ×ˢ {1 / 2}) = K := by
  have hP : IsPolyhedron (stdSimplexBoundary 2) := by
    exact (show IsPLSphere 1 (stdSimplexBoundary 2) from
      by simpa only [simplexBoundary_stdVertices_space] using isPLSphere_simplexBoundary_std 1)
      |>.isPolyhedron
  obtain ⟨Ψ, ν, hΨ, hν, hΨ0, hΨ1, hmid⟩ :=
    hK.exists_isPLHomeomorphOn_prism_lateral_level hKA hess
  obtain ⟨φ, hφ, hφ0, hφ1, hφΨ⟩ := hP.exists_end_fixed_prod_alignment hΨ hΨ0 hν hΨ1
  refine ⟨φ, hφ, hφ0, hφ1, ?_⟩
  have hsub : stdSimplexBoundary 2 ×ˢ ({1 / 2} : Set ℝ) ⊆
      stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) (1 / 2) := by
    intro z hz
    exact ⟨hz.1, by rw [show z.2 = 1 / 2 from hz.2]; norm_num⟩
  exact (hφΨ.mono hsub).image_eq.trans hmid

open Classical in
theorem IsPLSphere.exists_periodic_lateral_level
    (D : Geometry.SimplicialComplex ℝ E) [Finite D.faces] (hD : IsPLBall 2 D.space)
    {K : Set (E × ℝ)} (hK : IsPLSphere 1 K)
    (hKA : K ⊆ (boundaryComplex 2 D).space ×ˢ Ioo (0 : ℝ) 1)
    (hess : ¬ ∃ (Q : Set (E × ℝ)) (q : (Fin 3 → ℝ) → E × ℝ),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧
      Q ⊆ (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1 ∧
        q '' stdSimplexBoundary 2 = K) :
    ∃ φ : E × ℝ → E × ℝ,
      IsPLHomeomorphOn φ ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1)
        ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ (boundaryComplex 2 D).space, φ (x, 0) = (x, 0)) ∧
      (∀ x ∈ (boundaryComplex 2 D).space, φ (x, 1) = (x, 1)) ∧
      φ '' ((boundaryComplex 2 D).space ×ˢ {1 / 2}) = K := by
  obtain ⟨r, hr⟩ := hD
  have hB : IsPolyhedron (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using
      (isPLSphere_simplexBoundary_std 1).isPolyhedron
  have hrB : IsPLHomeomorphOn r (stdSimplexBoundary 2) (boundaryComplex 2 D).space := by
    rw [← hr.image_stdSimplexBoundary_eq_boundaryComplex D rfl]
    exact hr.restrict hB (fun _ hx => hx.1)
  let σ : (Fin 3 → ℝ) × ℝ → E × ℝ := Prod.map r id
  let A := stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1
  let B := (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1
  have hσ : IsPLHomeomorphOn σ A B :=
    hrB.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  let τ := Function.invFunOn σ A
  let K' := τ '' K
  have hKB : K ⊆ B := hKA.trans (prod_mono Subset.rfl Ioo_subset_Icc_self)
  have hK' : IsPLSphere 1 K' :=
    hK.of_isPLHomeomorphOn (hσ.symm.restrict hK.isPolyhedron hKB)
  have hback : σ '' K' = K := by
    ext y
    constructor
    · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
      exact (hσ.bijOn.invOn_invFunOn.2 (hKB hw)).symm ▸ hw
    · intro hy
      exact ⟨τ y, ⟨y, hy, rfl⟩, hσ.bijOn.invOn_invFunOn.2 (hKB hy)⟩
  have hK'A : K' ⊆ stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1 := by
    rintro z ⟨y, hy, rfl⟩
    have hτy := hσ.symm.bijOn.mapsTo (hKB hy)
    have heq := congrArg Prod.snd (hσ.bijOn.invOn_invFunOn.2 (hKB hy))
    change (τ y).2 = y.2 at heq
    exact ⟨hτy.1, heq.symm ▸ (hKA hy).2⟩
  have hess' : ¬ ∃ (Q : Set ((Fin 3 → ℝ) × ℝ))
      (q : (Fin 3 → ℝ) → (Fin 3 → ℝ) × ℝ),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧ Q ⊆ A ∧
        q '' stdSimplexBoundary 2 = K' := by
    rintro ⟨Q, q, hq, hQA, hqK⟩
    apply hess
    refine ⟨σ '' Q, σ ∘ q, hq.trans (hσ.restrict (IsPLBall.isPolyhedron ⟨q, hq⟩) hQA),
      (image_mono hQA).trans hσ.image_eq.subset, ?_⟩
    rw [image_comp, hqK, hback]
  obtain ⟨φ, hφ, hφ0, hφ1, hφmid⟩ := hK'.exists_periodic_prism_lateral_level hK'A hess'
  let ψ := σ ∘ φ ∘ τ
  have hψ : IsPLHomeomorphOn ψ B B := (hσ.symm.trans hφ).trans hσ
  have hinv (x : Fin 3 → ℝ) (hx : x ∈ stdSimplexBoundary 2) (t : ℝ)
      (ht : t ∈ Icc (0 : ℝ) 1) : τ (σ (x, t)) = (x, t) :=
    hσ.bijOn.invOn_invFunOn.1 (show (x, t) ∈ A from ⟨hx, ht⟩)
  refine ⟨ψ, hψ, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hrB.bijOn.surjOn hx
    change σ (φ (τ (σ (y, 0)))) = σ (y, 0)
    rw [hinv y hy 0 (by norm_num), hφ0 y hy]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hrB.bijOn.surjOn hx
    change σ (φ (τ (σ (y, 1)))) = σ (y, 1)
    rw [hinv y hy 1 (by norm_num), hφ1 y hy]
  · have hσmid : σ '' (stdSimplexBoundary 2 ×ˢ {1 / 2}) =
        (boundaryComplex 2 D).space ×ˢ {1 / 2} :=
      image_prod_singleton_of_map_level hrB (fun _ _ => rfl)
    have heq : EqOn (ψ ∘ σ) (σ ∘ φ) (stdSimplexBoundary 2 ×ˢ {1 / 2}) := by
      intro z hz
      change σ (φ (τ (σ z))) = σ (φ z)
      exact congrArg (σ ∘ φ) (hσ.bijOn.invOn_invFunOn.1
        (show z ∈ A from ⟨hz.1, by rw [show z.2 = 1 / 2 from hz.2]; norm_num⟩))
    rw [← hσmid, ← image_comp]
    exact heq.image_eq.trans (by rw [image_comp, hφmid, hback])

open Classical in
theorem IsCylindricalDiagram.exists_volume_meridian_alignment
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : Geometry.SimplicialComplex ℝ E) [Finite D.faces] (hD : IsPLBall 2 D.space)
    {f : E × ℝ → F} {S : Set F} (hf : IsCylindricalDiagram f D.space S)
    (hends : ∀ x ∈ D.space, f (x, 0) = f (x, 1))
    {K : Set (E × ℝ)} (hK : IsPLSphere 1 K)
    (hKA : K ⊆ (boundaryComplex 2 D).space ×ˢ Ioo (0 : ℝ) 1)
    (hess : ¬ ∃ (Q : Set (E × ℝ)) (q : (Fin 3 → ℝ) → E × ℝ),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧
      Q ⊆ (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1 ∧
        q '' stdSimplexBoundary 2 = K) :
    ∃ H : F → F, IsPLHomeomorphOn H S S ∧
      EqOn H id (f '' ((boundaryComplex 2 D).space ×ˢ {0})) ∧
      H '' (f '' ((boundaryComplex 2 D).space ×ˢ {1 / 2})) = f '' K := by
  let _ : Finite (boundaryComplex 2 D).faces := (boundaryComplex_faces_finite 2 D).to_subtype
  obtain ⟨φ, hφ, hφ0, hφ1, hφmid⟩ := hK.exists_periodic_lateral_level D hD hKA hess
  obtain ⟨H, hH, hHf⟩ := hf.exists_lateral_extension_of_periodic_lift D hD hends
    (isPolyhedron_space (boundaryComplex 2 D)).isPLHomeomorphOn_id hφ hφ0 hφ1
  refine ⟨H, hH, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz0 : z.2 = 0 := hz.2
    have hzpair : z = (z.1, 0) := Prod.ext rfl hz0
    rw [hzpair, hHf (z.1, 0) ⟨hz.1, by norm_num⟩, hφ0 z.1 hz.1]
    rfl
  · have heq : EqOn (H ∘ f) (f ∘ φ) ((boundaryComplex 2 D).space ×ˢ {1 / 2}) := by
      intro z hz
      exact hHf z ⟨hz.1, by rw [show z.2 = 1 / 2 from hz.2]; norm_num⟩
    rw [← image_comp, heq.image_eq, image_comp, hφmid]

open Classical in
theorem IsCylindricalDiagram.exists_aligned_meridian_disk
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : Geometry.SimplicialComplex ℝ E) [Finite D.faces] (hD : IsPLBall 2 D.space)
    {f : E × ℝ → F} {S : Set F} (hf : IsCylindricalDiagram f D.space S)
    (hends : ∀ x ∈ D.space, f (x, 0) = f (x, 1))
    {K : Set (E × ℝ)} (hK : IsPLSphere 1 K)
    (hKA : K ⊆ (boundaryComplex 2 D).space ×ˢ Ioo (0 : ℝ) 1)
    (hess : ¬ ∃ (Q : Set (E × ℝ)) (q : (Fin 3 → ℝ) → E × ℝ),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧
      Q ⊆ (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1 ∧
        q '' stdSimplexBoundary 2 = K) :
    ∃ (H : F → F) (q : (Fin 3 → ℝ) → F), IsPLHomeomorphOn H S S ∧
      EqOn H id (f '' ((boundaryComplex 2 D).space ×ˢ {0})) ∧
      IsCylindricalDiagram (H ∘ f) D.space S ∧
      (∀ x ∈ D.space, (H ∘ f) (x, 0) = (H ∘ f) (x, 1)) ∧
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) ((H ∘ f) '' (D.space ×ˢ {1 / 2})) ∧
      q '' stdSimplexBoundary 2 = f '' K ∧ ((H ∘ f) '' (D.space ×ˢ {1 / 2})) ⊆ S := by
  obtain ⟨H, hH, hfix, hmid⟩ := hf.exists_volume_meridian_alignment D hD hends hK hKA hess
  have hg := hf.postcomp_equivalence hH
  obtain ⟨a, ha⟩ := hD
  have hbd := ha.image_stdSimplexBoundary_eq_boundaryComplex D rfl
  have hslice := hg.isPLHomeomorphOn_slice (isPolyhedron_space D)
    (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
  let q : (Fin 3 → ℝ) → F := fun x => H (f (a x, 1 / 2))
  have hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      ((H ∘ f) '' (D.space ×ˢ {1 / 2})) := ha.trans hslice
  refine ⟨H, q, hH, hfix, hg, fun x hx => congrArg H (hends x hx), hq, ?_, ?_⟩
  · have hqimg : q '' stdSimplexBoundary 2 =
        H '' (f '' ((a '' stdSimplexBoundary 2) ×ˢ {1 / 2})) := by
      rw [prod_singleton, image_image, image_image, image_image]
    rw [hqimg, hbd, hmid]
  · rw [← hg.image_eq]
    exact image_mono (fun z hz => ⟨hz.1,
      by rw [show z.2 = 1 / 2 from hz.2]; norm_num⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PeriodicMeridianAlignment.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34DisjointMeridianPullback.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsCylindricalDiagram.exists_essential_lateral_pullback_of_disjoint_seam
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : Geometry.SimplicialComplex ℝ E) [Finite D.faces] (hD : IsPLBall 2 D.space)
    {f : E × ℝ → F} {S J : Set F} (hf : IsCylindricalDiagram f D.space S)
    (hJ : IsPLSphere 1 J)
    (hJside : J ⊆ f '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1))
    (hdis : Disjoint J (f '' (D.space ×ˢ ({0} : Set ℝ))))
    (hnon : ¬ (⟨inclusion hJside, continuous_inclusion hJside⟩ :
      C(J, f '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1))).Nullhomotopic) :
    ∃ K : Set (E × ℝ), IsPLSphere 1 K ∧
      K ⊆ (boundaryComplex 2 D).space ×ˢ Ioo (0 : ℝ) 1 ∧
      IsPLHomeomorphOn f K J ∧
      ¬ ∃ (Q : Set (E × ℝ)) (q : (Fin 3 → ℝ) → E × ℝ),
        IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧
        Q ⊆ (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1 ∧
        q '' stdSimplexBoundary 2 = K := by
  classical
  let B := (boundaryComplex 2 D).space
  let A := B ×ˢ Icc (0 : ℝ) 1
  have hB : IsPLSphere 1 B := isPLSphere_boundaryComplex_space_of_isPLBall D hD
  have hside : IsCylindricalDiagram f B (f '' A) :=
    hf.boundary D hD.isCombinatorialManifoldWithBoundary
  have hdis' : Disjoint J (f '' (B ×ˢ ({0} : Set ℝ))) :=
    hdis.mono_right (image_mono (prod_mono (boundaryComplex_space_subset 2 D) Subset.rfl))
  obtain ⟨a, b, ha, hab, hb, hJstrip⟩ :=
    hside.exists_strip_containing_of_disjoint_bottom hB.isPolyhedron.isCompact
      hJ.isPolyhedron.isClosed hJside hJ.nonempty hdis'
  let R := B ×ˢ Icc a b
  have hσ : IsPLHomeomorphOn f R (f '' R) :=
    hside.isPLHomeomorphOn_strip hB.isPolyhedron ha.le hb.le (Or.inl ha)
  let τ := Function.invFunOn f R
  let K := τ '' J
  have hτ : IsPLHomeomorphOn τ J K := hσ.symm.restrict hJ.isPolyhedron hJstrip
  have hK : IsPLSphere 1 K := hJ.of_isPLHomeomorphOn hτ
  have hKR : K ⊆ R := image_subset_iff.mpr (hσ.symm.bijOn.mapsTo.mono_left hJstrip)
  have hKA : K ⊆ A := fun _ hx =>
    ⟨(hKR hx).1, ha.le.trans (hKR hx).2.1, (hKR hx).2.2.trans hb.le⟩
  have hback : f '' K = J := by
    rw [show K = τ '' J from rfl, ← image_comp]
    exact (show EqOn (f ∘ τ) id J from fun _ hx =>
      hσ.bijOn.invOn_invFunOn.2 (hJstrip hx)).image_eq.trans (image_id J)
  have hfK : IsPLHomeomorphOn f K J := by
    rw [← hback]
    exact hσ.restrict hK.isPolyhedron hKR
  refine ⟨K, hK, fun _ hx =>
    ⟨(hKR hx).1, ha.trans_le (hKR hx).2.1, (hKR hx).2.2.trans_lt hb⟩, hfK, ?_⟩
  rintro ⟨Q, q, hq, hQA, hqK⟩
  have hKQ : K ⊆ Q := hqK ▸
    (image_mono (s := stdSimplexBoundary 2) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hx => hx.1)).trans hq.image_eq.subset
  have hnull := (show IsPLBall 2 Q from ⟨q, hq⟩).nullhomotopic_inclusion hKQ hQA
  let φ : C(A, f '' A) := ⟨fun x => ⟨f x, ⟨x, x.2, rfl⟩⟩,
    (hside.isPiecewiseAffineOn.continuousOn.comp_continuous continuous_subtype_val
      fun x => x.2).subtype_mk _⟩
  let ψ : C(J, K) := hfK.homeomorph.symm
  have heq : (φ.comp (⟨inclusion hKA, continuous_inclusion hKA⟩ : C(K, A))).comp ψ =
      (⟨inclusion hJside, continuous_inclusion hJside⟩ : C(J, f '' A)) := by
    ext y
    exact hfK.bijOn.invOn_invFunOn.2 y.2
  exact hnon (heq ▸ (hnull.comp_right φ).comp_left ψ)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34DisjointMeridianPullback.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34DisjointMeridianDisk.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsCylindricalDiagram.exists_aligned_disk_of_disjoint_essential_meridian
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : Geometry.SimplicialComplex ℝ E) [Finite D.faces] (hD : IsPLBall 2 D.space)
    {f : E × ℝ → F} {S J : Set F} (hf : IsCylindricalDiagram f D.space S)
    (hends : ∀ x ∈ D.space, f (x, 0) = f (x, 1)) (hJ : IsPLSphere 1 J)
    (hJside : J ⊆ f '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1))
    (hdis : Disjoint J (f '' (D.space ×ˢ ({0} : Set ℝ))))
    (hnon : ¬ (⟨inclusion hJside, continuous_inclusion hJside⟩ :
      C(J, f '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1))).Nullhomotopic) :
    ∃ (H : F → F) (q : (Fin 3 → ℝ) → F), IsPLHomeomorphOn H S S ∧
      EqOn H id (f '' ((boundaryComplex 2 D).space ×ˢ {0})) ∧
      IsCylindricalDiagram (H ∘ f) D.space S ∧
      (∀ x ∈ D.space, (H ∘ f) (x, 0) = (H ∘ f) (x, 1)) ∧
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) ((H ∘ f) '' (D.space ×ˢ {1 / 2})) ∧
      q '' stdSimplexBoundary 2 = J ∧ ((H ∘ f) '' (D.space ×ˢ {1 / 2})) ⊆ S := by
  obtain ⟨K, hK, hKA, hfK, hess⟩ :=
    hf.exists_essential_lateral_pullback_of_disjoint_seam D hD hJ hJside hdis hnon
  obtain ⟨H, q, hH, hfix, hg, hgends, hq, hqK, hQS⟩ :=
    hf.exists_aligned_meridian_disk D hD hends hK hKA hess
  exact ⟨H, q, hH, hfix, hg, hgends, hq, hqK.trans hfK.image_eq, hQS⟩

open Classical in
theorem IsCylindricalDiagram.exists_original_meridian_disk_of_disjoint_image
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : Geometry.SimplicialComplex ℝ E) [Finite D.faces] (hD : IsPLBall 2 D.space)
    {f : E × ℝ → F} {S J : Set F} (hf : IsCylindricalDiagram f D.space S)
    (hends : ∀ x ∈ D.space, f (x, 0) = f (x, 1))
    {σ : F → F} (hσ : IsPLHomeomorphOn σ S S) (hJ : IsPLSphere 1 J) (hJS : J ⊆ S)
    (hJside : σ '' J ⊆ f '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1))
    (hdis : Disjoint (σ '' J) (f '' (D.space ×ˢ ({0} : Set ℝ))))
    (hnon : ¬ (⟨inclusion hJside, continuous_inclusion hJside⟩ :
      C(σ '' J, f '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1))).Nullhomotopic) :
    ∃ (H : F → F) (q : (Fin 3 → ℝ) → F), IsPLHomeomorphOn H S S ∧
      IsCylindricalDiagram (H ∘ f) D.space S ∧
      (∀ x ∈ D.space, (H ∘ f) (x, 0) = (H ∘ f) (x, 1)) ∧
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) ((H ∘ f) '' (D.space ×ˢ {1 / 2})) ∧
      q '' stdSimplexBoundary 2 = J ∧ ((H ∘ f) '' (D.space ×ˢ {1 / 2})) ⊆ S := by
  have hσJ : IsPLSphere 1 (σ '' J) :=
    hJ.of_isPLHomeomorphOn (hσ.restrict hJ.isPolyhedron hJS)
  obtain ⟨H, q, hH, -, -, -, hq, hqJ, hQS⟩ :=
    hf.exists_aligned_disk_of_disjoint_essential_meridian D hD hends hσJ hJside hdis hnon
  let τ := Function.invFunOn σ S
  let U := τ ∘ H
  have hU : IsPLHomeomorphOn U S S := hH.trans hσ.symm
  have hg := hf.postcomp_equivalence hU
  have hq' : IsPLHomeomorphOn (τ ∘ q) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      ((U ∘ f) '' (D.space ×ˢ {1 / 2})) := by
    have ht := hq.trans (hσ.symm.restrict (IsPLBall.isPolyhedron ⟨q, hq⟩) hQS)
    rw [← image_comp] at ht
    exact ht
  refine ⟨U, τ ∘ q, hU, hg, fun x hx => congrArg U (hends x hx), hq', ?_, ?_⟩
  · rw [image_comp, hqJ, ← image_comp]
    exact (show EqOn (τ ∘ σ) id J from fun x hx =>
      hσ.bijOn.invOn_invFunOn.1 (hJS hx)).image_eq.trans (image_id J)
  · rw [← hg.image_eq]
    exact image_mono (fun z hz => ⟨hz.1,
      by rw [show z.2 = 1 / 2 from hz.2]; norm_num⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34DisjointMeridianDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34RotatedMeridianSides.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.mem_closure_sides_of_seam_rotation
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E × ℝ → F} {P : Set E} {S J : Set F}
    (hf : IsCylindricalDiagram f P S) (hg : IsCylindricalDiagram g P S)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hrot : ∀ z, g z =
      if z.2 ≤ 1 - r then f (z.1, z.2 + r) else f (z.1, z.2 + r - 1))
    {c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ 1)
    {x : E} (hx : x ∈ P)
    (hbelow : (x, r) ∈ closure (((P ×ˢ Icc c d) ∩ f ⁻¹' J) ∩ {y | y.2 < r}))
    (habove : (x, r) ∈ closure (((P ×ˢ Icc c d) ∩ f ⁻¹' J) ∩ {y | r < y.2}))
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    f (x, r) ∈ closure (J ∩ g '' (P ×ˢ Ioo a 1)) ∧
      f (x, r) ∈ closure (J \ g '' (P ×ˢ Icc a 1)) := by
  let B := ((P ×ˢ Icc c d) ∩ f ⁻¹' J) ∩ {y | y.2 < r}
  let A := ((P ×ˢ Icc c d) ∩ f ⁻¹' J) ∩ {y | r < y.2}
  have hB : B ⊆ P ×ˢ Icc (0 : ℝ) 1 :=
    fun _ hy => ⟨hy.1.1.1, hc.trans hy.1.1.2.1, hy.1.1.2.2.trans hd⟩
  have hA : A ⊆ P ×ˢ Icc (0 : ℝ) 1 :=
    fun _ hy => ⟨hy.1.1.1, hc.trans hy.1.1.2.1, hy.1.1.2.2.trans hd⟩
  have hcont := hf.isPiecewiseAffineOn.continuousOn (x, r)
    ⟨hx, hr.1.le, hr.2.le⟩
  have hsnd : Filter.Tendsto (Prod.snd : E × ℝ → ℝ) (𝓝 (x, r)) (𝓝 r) :=
    continuous_snd.continuousAt
  have hxnear : ∀ᶠ y : E × ℝ in 𝓝 (x, r), r + a - 1 < y.2 ∧ 0 < y.2 := by
    have hnear₁ : ∀ᶠ t : ℝ in 𝓝 r, r + a - 1 < t :=
      isOpen_Ioi.mem_nhds (by change r + a - 1 < r; linarith [ha.2])
    have hnear₂ : ∀ᶠ t : ℝ in 𝓝 r, 0 < t := isOpen_Ioi.mem_nhds hr.1
    exact hsnd.eventually (hnear₁.and hnear₂)
  have hynear : ∀ᶠ y : E × ℝ in 𝓝 (x, r), y.2 < r + a :=
    hsnd.eventually (isOpen_Iio.mem_nhds (by change r < r + a; linarith [ha.1]))
  constructor
  · have : (𝓝[B] (x, r)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hbelow
    apply mem_closure_of_tendsto (hcont.mono hB)
    filter_upwards [self_mem_nhdsWithin,
      hxnear.filter_mono nhdsWithin_le_nhds] with y hy hnear
    have hylo : y.2 < r := hy.2
    refine ⟨hy.1.2, (y.1, y.2 - r + 1),
      ⟨hy.1.1.1, by linarith [hnear.1], by linarith⟩, ?_⟩
    rw [hrot]
    have hcut : ¬y.2 - r + 1 ≤ 1 - r := by linarith [hnear.2]
    rw [ite_eq_right hcut]
    congr 1
    ext
    · rfl
    · dsimp
      ring
  · have : (𝓝[A] (x, r)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp habove
    apply mem_closure_of_tendsto (hcont.mono hA)
    filter_upwards [self_mem_nhdsWithin,
      hynear.filter_mono nhdsWithin_le_nhds] with y hy hnear
    have hyhi : r < y.2 := hy.2
    have htime : y.2 - r ∈ Ioo (0 : ℝ) a := ⟨by linarith, by linarith⟩
    have hytime : y.2 ≤ 1 := hy.1.1.2.2.trans hd
    have hgy : g (y.1, y.2 - r) = f y := by
      rw [hrot, ite_eq_left (by linarith : y.2 - r ≤ 1 - r), sub_add_cancel]
    refine ⟨hy.1.2, ?_⟩
    rintro ⟨z, hz, hzy⟩
    rcases hg.eq_or_endpoints (y.1, y.2 - r)
      ⟨hy.1.1.1, htime.1.le, htime.2.le.trans ha.2.le⟩ z
      ⟨hz.1, ha.1.le.trans hz.2.1, hz.2.2⟩ (hgy.trans hzy.symm) with heq | heq | heq
    · have he := congrArg Prod.snd heq
      dsimp at he
      linarith [htime.2, hz.2.1]
    · exact htime.1.ne' heq.1
    · have he : y.2 - r = 1 := heq.1
      linarith [htime.2, ha.2]

theorem IsCylindricalDiagram.seam_subset_closure_sides_of_rotation
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E × ℝ → F} {P : Set E} {S J : Set F}
    (hf : IsCylindricalDiagram f P S) (hg : IsCylindricalDiagram g P S)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hrot : ∀ z, g z =
      if z.2 ≤ 1 - r then f (z.1, z.2 + r) else f (z.1, z.2 + r - 1))
    {c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ 1)
    (hgerms : ∀ x ∈ P, f (x, r) ∈ J →
      (x, r) ∈ closure (((P ×ˢ Icc c d) ∩ f ⁻¹' J) ∩ {y | y.2 < r}) ∧
        (x, r) ∈ closure (((P ×ˢ Icc c d) ∩ f ⁻¹' J) ∩ {y | r < y.2}))
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    J ∩ g '' (P ×ˢ ({1} : Set ℝ)) ⊆ closure (J ∩ g '' (P ×ˢ Ioo a 1)) ∧
      J ∩ g '' (P ×ˢ ({1} : Set ℝ)) ⊆ closure (J \ g '' (P ×ˢ Icc a 1)) := by
  have hall (y : F) (hy : y ∈ J ∩ g '' (P ×ˢ ({1} : Set ℝ))) :
      y ∈ closure (J ∩ g '' (P ×ˢ Ioo a 1)) ∧
        y ∈ closure (J \ g '' (P ×ˢ Icc a 1)) := by
    obtain ⟨hyJ, ⟨⟨x, t⟩, ⟨hxP, ht⟩, hxy⟩⟩ := hy
    have ht' : t = 1 := ht
    subst t
    have hgr : g (x, 1) = f (x, r) := by
      rw [hrot, ite_eq_right (by change ¬(1 : ℝ) ≤ 1 - r; linarith [hr.1])]
      congr 1
      ext
      · rfl
      · dsimp
        ring
    rw [hgr] at hxy
    have hxJ : f (x, r) ∈ J := hxy.symm ▸ hyJ
    obtain ⟨hlo, hhi⟩ := hgerms x hxP hxJ
    exact hxy ▸ hf.mem_closure_sides_of_seam_rotation hg hr hrot hc hd hxP hlo hhi ha
  exact ⟨fun y hy => (hall y hy).1, fun y hy => (hall y hy).2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34RotatedMeridianSides.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34NullMeridianReturningArc.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_coordinates_of_seam_formula
    {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f g : E × ℝ → F} {P : Set E} {S : Set F} {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (e : S ≃ₜ (P × loopCircle))
    (he : ∀ (x : P) (t : Icc (0 : ℝ) 1), (e.symm (x, (t : ℝ)) : F) = f (x, t))
    (hrot : ∀ z, g z =
      if z.2 ≤ 1 - r then f (z.1, z.2 + r) else f (z.1, z.2 + r - 1)) :
    ∃ e' : S ≃ₜ (P × loopCircle),
      (∀ (x : P) (t : Icc (0 : ℝ) 1), (e'.symm (x, (t : ℝ)) : F) = g (x, t)) ∧
      ∀ y : S, e' y = ((e y).1, (e y).2 - r) := by
  let e' : S ≃ₜ (P × loopCircle) :=
    e.trans ((Homeomorph.refl P).prodCongr (Homeomorph.subRight (r : loopCircle)))
  refine ⟨e', ?_, fun _ => rfl⟩
  intro x t
  have he' : e'.symm (x, ((t : ℝ) : loopCircle)) =
      e.symm (x, ((t : ℝ) : loopCircle) + (r : loopCircle)) := rfl
  rw [he', hrot]
  by_cases hc : (t : ℝ) ≤ 1 - r
  · rw [ite_eq_left hc, ← AddCircle.coe_add]
    exact he x ⟨t + r, by linarith [t.2.1, hr.1], by linarith⟩
  · rw [ite_eq_right hc]
    have hcoe : ((t : ℝ) : loopCircle) + (r : loopCircle) =
        (((t : ℝ) + r - 1 : ℝ) : loopCircle) := by
      rw [AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_period, sub_zero]
    rw [hcoe]
    exact he x ⟨t + r - 1, by linarith, by linarith [t.2.2, hr.2]⟩

theorem IsCylindricalDiagram.exists_returning_source_arc_of_nullhomotopic_circle
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f f' : E × ℝ → F} {P : Set E} {S J : Set F} {d : (Fin 3 → ℝ) → E}
    (hf : IsCylindricalDiagram f P S) (hd : IsPLHomeomorphOn d (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) (hJ : IsPLSphere 1 J)
    (hJside : J ⊆ f '' ((d '' stdSimplexBoundary 2) ×ˢ Icc 0 1))
    (hJS : J ⊆ S)
    (hnull : (⟨inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)).Nullhomotopic)
    {a b r : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hrab : r ∈ Ioo a b)
    (hrot : ∀ z, f' z =
      if z.2 ≤ 1 - r then f (z.1, z.2 + r) else f (z.1, z.2 + r - 1))
    (hfinite : (J ∩ f '' (P ×ˢ {r})).Finite)
    (hgerms : ∀ x ∈ P, f (x, r) ∈ J →
      (x, r) ∈ closure (((P ×ˢ Icc a b) ∩ f ⁻¹' J) ∩ {y | y.2 < r}) ∧
        (x, r) ∈ closure (((P ×ˢ Icc a b) ∩ f ⁻¹' J) ∩ {y | r < y.2}))
    (hne : (J ∩ f '' (P ×ˢ {r})).Nonempty) :
    ∃ (c : ℝ) (γ : ℝ → E × ℝ), 0 < c ∧ c < 1 ∧
      IsPLHomeomorphOn γ (Icc 0 1) (γ '' Icc 0 1) ∧
      γ '' Icc 0 1 ⊆ (d '' stdSimplexBoundary 2) ×ˢ Ioc c 1 ∧
      (γ '' Icc 0 1) ∩ ((d '' stdSimplexBoundary 2) ×ˢ ({1} : Set ℝ)) = {γ 0, γ 1} ∧
      f' '' (γ '' Icc 0 1) ⊆ J ∧ IsClosed (J \ f' '' (γ '' Ioo 0 1)) := by
  classical
  have hP : IsPLBall 2 P := ⟨d, hd⟩
  have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt hrab.1, hrab.2.trans_le hb⟩
  obtain ⟨e, he⟩ := hf.exists_homeomorph_prod_circle_of_eq_ends hP.isPolyhedron.isCompact hends
  obtain ⟨f₀, hf₀, -, hcarriers, hformula⟩ := hf.exists_seam_rotation hP.isPolyhedron hends hr01
  have hf₀f' : f₀ = f' := funext fun z => (hformula z).trans (hrot z).symm
  subst f₀
  obtain ⟨e', he', he'e⟩ := exists_coordinates_of_seam_formula hr01 e he hrot
  let π : C(S, loopCircle) := ⟨fun y => (e' y).2, continuous_snd.comp e'.continuous⟩
  obtain ⟨l, hl⟩ := exists_real_circle_lift_of_nullhomotopic (hnull.comp_right π)
  let g : F → ℝ := fun y => if hy : y ∈ J then l ⟨y, hy⟩ else 0
  have hg : ContinuousOn g J := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert l.continuous using 1
    ext y
    exact dite_eq_left y.2
  have hgl (y : F) (hy : y ∈ J) :
      (g y : loopCircle) = (e' ⟨y, hJS hy⟩).2 := by
    have hgval : g y = l ⟨y, hy⟩ := dite_eq_left hy
    rw [hgval]
    exact hl ⟨y, hy⟩
  have hgl' (y : F) (hy : y ∈ J) (hyS : y ∈ S) :
      (g y : loopCircle) = (e ⟨y, hyS⟩).2 - r := by
    rw [hgl y hy, he'e]
  let T := J ∩ f '' (P ×ˢ {r})
  have hTfin : T.Finite := hfinite
  let _ : Fintype T := hTfin.fintype
  let ι := Fintype.equivFin T
  let n := Fintype.card T
  let p : Fin n → F := fun i => (ι.symm i).1
  have hp (i : Fin n) : p i ∈ T := (ι.symm i).2
  have hpinj : Function.Injective p := fun i j hij =>
    ι.symm.injective (Subtype.ext hij)
  have hponto {y : F} (hy : y ∈ T) : ∃ i, p i = y := ⟨ι ⟨y, hy⟩, by simp [p]⟩
  have hn : 0 < n := by
    obtain ⟨y, hy⟩ := hne
    let _ : Nonempty T := ⟨⟨y, hy⟩⟩
    exact Fintype.card_pos
  have hmarks : ∀ y ∈ J, (∃ m : ℤ, g y = m) ↔ ∃ i, p i = y := by
    intro y hyJ
    have hzero : (g y : loopCircle) = 0 ↔ y ∈ f '' (P ×ˢ {r}) := by
      rw [hgl' y hyJ (hJS hyJ), sub_eq_zero]
      constructor
      · intro hy
        have hy' := he (e ⟨y, hJS hyJ⟩).1 ⟨r, hr01.1.le, hr01.2.le⟩
        change (e.symm ((e ⟨y, hJS hyJ⟩).1, (r : loopCircle)) : F) =
          f ((e ⟨y, hJS hyJ⟩).1, r) at hy'
        have hpair : ((e ⟨y, hJS hyJ⟩).1, (r : loopCircle)) = e ⟨y, hJS hyJ⟩ :=
          Prod.ext rfl hy.symm
        rw [hpair, e.symm_apply_apply] at hy'
        exact ⟨(_, r), ⟨(e ⟨y, hJS hyJ⟩).1.2, rfl⟩, hy'.symm⟩
      · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, hxy⟩
        have ht' : t = r := ht
        subst t
        have hy' : e.symm (⟨x, hx⟩, (r : loopCircle)) = (⟨y, hJS hyJ⟩ : S) :=
          Subtype.ext ((he ⟨x, hx⟩ ⟨r, hr01.1.le, hr01.2.le⟩).trans hxy)
        rw [← hy', e.apply_symm_apply]
    have hint : (∃ m : ℤ, g y = m) ↔ (g y : loopCircle) = 0 := by
      symm
      simpa only [zsmul_eq_mul, mul_one, eq_comm] using
        (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := g y))
    rw [hint, hzero]
    exact ⟨fun hy => hponto ⟨hyJ, hy⟩, fun ⟨i, hi⟩ => hi ▸ (hp i).2⟩
  have hcross : ∀ i, (∃ y ∈ J, g y < g (p i)) ∧ ∃ y ∈ J, g (p i) < g y := by
    intro i
    obtain ⟨⟨x, t⟩, ⟨hxP, ht⟩, hxt⟩ := (hp i).2
    have ht' : t = r := ht
    subst t
    have hxJ : f (x, r) ∈ J := hxt.symm ▸ (hp i).1
    obtain ⟨hlo, hhi⟩ := hgerms x hxP hxJ
    simpa only [hxt] using hf.exists_lift_height_sides_of_slice_germs e he hg hgl'
      ha hb ⟨⟨⟨hxP, hrab.1.le, hrab.2.le⟩, hxJ⟩, rfl⟩ hlo hhi
  obtain ⟨i, j, m, β, hij, hβ, hβ0, hβ1, hβJ, havoid, hm0, hm1, hheight,
    hclosed, δ, hδ, hδ1, hbound⟩ :=
    hJ.exists_upper_returning_arc_of_integer_height_marks hn p (fun i => (hp i).1)
      hpinj hg hmarks hcross
  have hbase : d '' stdSimplexBoundary 2 ⊆ P :=
    (image_mono (s := stdSimplexBoundary 2)
      (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) fun _ hx => hx.1).trans hd.image_eq.subset
  have hβside : β '' Icc 0 1 ⊆ f' '' ((d '' stdSimplexBoundary 2) ×ˢ Icc 0 1) := by
    rw [hcarriers _ hbase]
    exact hβJ.trans hJside
  obtain ⟨c, γ, hc, hc1, hγ, hγside, hγtop, hγmap, hγimage⟩ :=
    hf₀.exists_upper_returning_arc_in_strip hP.isPolyhedron hbase e' he' hβ hβside
      (fun t ht _ => (hgl (β t) (hβJ ⟨t, ht, rfl⟩)).symm)
      (hβ0 ▸ hm0) (hβ1 ▸ hm1) (fun t ht => (hheight t ht).2) hδ hδ1 hbound
  have hγopen : f' '' (γ '' Ioo 0 1) = β '' Ioo 0 1 := by
    rw [image_image]
    exact image_congr fun t ht => hγmap t (Ioo_subset_Icc_self ht)
  exact ⟨c, γ, hc, hc1, hγ, hγside, hγtop, hγimage ▸ hβJ, hγopen.symm ▸ hclosed⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34NullMeridianReturningArc.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34OutermostReturningDisk.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem exists_outermost_PL_crosscut_disk_avoiding_hole
    {D C : Set E2} (hD : IsPLBall 2 D) (hC : IsConnected C)
    (hCD : C ⊆ interior D) {ι : Type*} [Finite ι] [Nonempty ι]
    {T : ι → Set E2} {p q : ι → E2} (hT : ∀ i, IsPLBall 1 (T i))
    (hcut : ∀ i, Schoenflies.IsCrosscut (frontier D) (T i) (p i) (q i))
    (hdisj : Pairwise fun i j => Disjoint (T i) (T j))
    (hCT : ∀ i, Disjoint C (T i)) :
    ∃ (i : ι) (F B : Set E2), IsPLBall 2 F ∧ IsPLBall 1 B ∧ F ⊆ D ∧
      Disjoint F C ∧ frontier F = T i ∪ B ∧ F ∩ frontier D = B ∧
      F ∩ (⋃ j, T j) = T i ∧ (∀ j, j ≠ i → Disjoint F (T j)) ∧
      ∀ Z : Set E2, IsPreconnected Z → Z ⊆ D → Disjoint Z (T i) →
        (Z ∩ C).Nonempty → Disjoint F Z := by
  obtain ⟨a, ha⟩ := hC.nonempty
  have hγ := isJordanCurve_of_isPLSphere_one hD.isPLSphere_frontier
  obtain ⟨i, B, ⟨B', hBB'⟩, _, hJ, hJD, haJ, hBD, hothers⟩ :=
    exists_outermost_crosscut hγ
      (hD.interior_eq_inside_frontier ▸ hCD ha) (fun i => (hcut i).arc)
      (fun i => (hcut i).left_mem) (fun i => (hcut i).right_mem)
      (fun i => (hcut i).sdiff_subset) hdisj
      (fun i => disjoint_left.mp (hCT i) ha)
  have hPL := isPLSphere_one_union_of_isCrosscut hD.isPLSphere_frontier (hT i)
    (hcut i) hBB'
  let F := closure (Schoenflies.inside (B ∪ T i))
  have hF : IsPLBall 2 F := isPLBall_closure_inside_of_isPLSphere_one hPL
  have hfront : frontier F = B ∪ T i :=
    frontier_closure_inside_of_isPLSphere_one hPL
  have hCF : Disjoint C (B ∪ T i) := by
    refine disjoint_union_right.mpr ⟨?_, hCT i⟩
    exact disjoint_interior_frontier.mono hCD hBB'.fst_subset
  have hCout : C ⊆ Schoenflies.outside (B ∪ T i) :=
    (subset_inside_or_subset_outside hJ hC.isPreconnected hCF).resolve_left
      (fun h => haJ (h ha))
  have hTiF : T i ⊆ F := fun x hx =>
    hF.isPolyhedron.isClosed.frontier_subset (hfront.symm.subset (Or.inr hx))
  have hFC : Disjoint F C := disjoint_left.mpr fun x hxF hxC =>
    (compl_closure_inside hJ).symm.subset (hCout hxC) hxF
  refine ⟨i, F, B, hF,
    isPLBall_of_isArc_subset_isPLSphere hD.isPLSphere_frontier hBB'.fst.isArc
      hBB'.fst_subset, ?_, hFC, hfront.trans (union_comm _ _), hBD, ?_,
      (fun j hji => (hothers j hji).symm), ?_⟩
  · exact closure_minimal
      (hJD.trans (hD.interior_eq_inside_frontier.symm.subset.trans interior_subset))
      hD.isPolyhedron.isClosed
  · apply Subset.antisymm
    · rintro x ⟨hxF, hxT⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxT
      by_cases hji : j = i
      · exact hji ▸ hxj
      · exact (disjoint_left.mp (hothers j hji) hxj hxF).elim
    · exact fun x hx => ⟨hTiF hx, mem_iUnion.mpr ⟨i, hx⟩⟩
  · intro Z hZ hZD hZT hZC
    let V := closure (Schoenflies.inside (B' ∪ T i))
    have hcover : F ∪ V = D := by
      rw [show F ∪ V = closure (Schoenflies.inside (frontier D)) from
        PlanarJordan.closure_inside_union_of_isCrosscut (hcut i) hBB',
        ← hD.interior_eq_inside_frontier]
      exact hD.closure_interior
    have hmeet : F ∩ V = T i :=
      PlanarJordan.closure_inside_inter_of_isCrosscut (hcut i) hBB'
    obtain ⟨a, haZ, haC⟩ := hZC
    have haV : a ∈ V :=
      (hcover.symm.subset (hZD haZ)).resolve_left (disjoint_right.mp hFC haC)
    refine disjoint_left.mpr fun x hxF hxZ => ?_
    obtain ⟨y, hyZ, hyFV⟩ := isPreconnected_closed_iff.mp hZ F V isClosed_closure
      isClosed_closure (hZD.trans hcover.symm.subset) ⟨x, hxZ, hxF⟩ ⟨a, haZ, haV⟩
    exact disjoint_left.mp hZT hyZ (hmeet.subset hyFV)

theorem IsPLHomeomorphOn.exists_outermost_crosscut_disk_avoiding_hole
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D C : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hC : IsConnected C) (hCD : C ⊆ D)
    (hCrim : Disjoint C (r '' stdSimplexBoundary 2))
    {ι : Type*} [Finite ι] [Nonempty ι] {T : ι → Set E} {γ : ι → ℝ → E}
    (hγ : ∀ i, IsPLHomeomorphOn (γ i) (Icc 0 1) (T i))
    (hTD : ∀ i, T i ⊆ D)
    (hends : ∀ i, T i ∩ r '' stdSimplexBoundary 2 = {γ i 0, γ i 1})
    (hdisj : Pairwise fun i j => Disjoint (T i) (T j))
    (hCT : ∀ i, Disjoint C (T i)) :
    ∃ (i : ι) (F B : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) F ∧ IsPLBall 1 B ∧
      F ⊆ D ∧ Disjoint F C ∧ q '' stdSimplexBoundary 2 = T i ∪ B ∧
      F ∩ r '' stdSimplexBoundary 2 = B ∧ F ∩ (⋃ j, T j) = T i ∧
      (∀ j, j ≠ i → Disjoint F (T j)) ∧
      ∀ Z : Set E, IsPreconnected Z → Z ⊆ D → Disjoint Z (T i) →
        (Z ∩ C).Nonempty → Disjoint F Z := by
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  have hT (i : ι) : IsPLBall 1 (T i) :=
    (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn (hγ i)
  obtain ⟨J, σ, hJ, hσ⟩ := exists_planar_coordinates_of_isPLBall_two hD
  let R := closure (Schoenflies.inside J)
  have hR : IsPLBall 2 R := isPLBall_closure_inside_of_isPLSphere_one hJ
  have hrimD : r '' stdSimplexBoundary 2 ⊆ D :=
    (image_mono (s := stdSimplexBoundary 2) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hx => hx.1)).trans hr.image_eq.subset
  have hσrim : σ '' (r '' stdSimplexBoundary 2) = frontier R := by
    rw [← image_comp]
    exact (hr.trans hσ).image_stdSimplexBoundary
  have hσT (i : ι) := hσ.restrict (hT i).isPolyhedron (hTD i)
  have hC' : IsConnected (σ '' C) :=
    hC.image σ (hσ.isPiecewiseAffineOn.continuousOn.mono hCD)
  have hCD' : σ '' C ⊆ interior R := by
    rintro _ ⟨x, hx, rfl⟩
    apply (mem_interior_iff_notMem_frontier (hσ.bijOn.mapsTo (hCD hx))).mpr
    rw [← hσrim]
    rintro ⟨y, hy, hyx⟩
    exact disjoint_left.mp hCrim hx
      (hσ.bijOn.injOn (hrimD hy) (hCD hx) hyx ▸ hy)
  have hdisj' : Pairwise fun i j => Disjoint (σ '' T i) (σ '' T j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact disjoint_left.mp (hdisj hij) hx
      (hσ.bijOn.injOn (hTD j hy) (hTD i hx) hyx ▸ hy)
  have hCT' (i : ι) : Disjoint (σ '' C) (σ '' T i) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact disjoint_left.mp (hCT i) hx
      (hσ.bijOn.injOn (hTD i hy) (hCD hx) hyx ▸ hy)
  have hcut (i : ι) := isCrosscut_image_of_disk_arc hJ hσ
    (hσrim.trans (frontier_closure_inside_of_isPLSphere_one hJ)) hrimD
    (hγ i) (hTD i) (hends i)
  have hcut' (i : ι) : Schoenflies.IsCrosscut (frontier R) (σ '' T i)
      (σ (γ i 0)) (σ (γ i 1)) := by
    rw [frontier_closure_inside_of_isPLSphere_one hJ]
    exact hcut i
  obtain ⟨i, F, B, hF, hB, hFR, hFC, hfrontF, hFB, hFT, hother, havoid⟩ :=
    exists_outermost_PL_crosscut_disk_avoiding_hole hR hC' hCD'
      (fun i => (hT i).of_isPLHomeomorphOn (hσT i)) hcut' hdisj' hCT'
  let τ := Function.invFunOn σ D
  have hτ : IsPLHomeomorphOn τ R D := hσ.symm
  have hBR : B ⊆ R := hFB ▸ (inter_subset_left.trans hFR)
  have hτF := hτ.restrict hF.isPolyhedron hFR
  have hτB := hτ.restrict hB.isPolyhedron hBR
  have hτimage (S : Set E) (hSD : S ⊆ D) : τ '' (σ '' S) = S := by
    rw [← image_comp]
    exact (show EqOn (τ ∘ σ) id S from fun _ hx =>
      hσ.bijOn.invOn_invFunOn.1 (hSD hx)).image_eq.trans (image_id S)
  have hτrim : τ '' frontier R = r '' stdSimplexBoundary 2 := by
    rw [← hσrim]
    exact hτimage _ hrimD
  obtain ⟨q, hq⟩ := hF
  refine ⟨i, τ '' F, τ '' B, τ ∘ q, hq.trans hτF, hB.of_isPLHomeomorphOn hτB,
    image_subset_iff.mpr (hτ.bijOn.mapsTo.mono_left hFR), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hxC
    exact disjoint_left.mp hFC hx
      ⟨τ x, hxC, hσ.bijOn.invOn_invFunOn.2 (hFR hx)⟩
  · rw [image_comp, hq.image_stdSimplexBoundary, hfrontF, image_union,
      hτimage (T i) (hTD i)]
  · rw [← hτrim, ← hτ.bijOn.injOn.image_inter hFR hR.isPolyhedron.isClosed.frontier_subset,
      hFB]
  · have hTR : (⋃ j, σ '' T j) ⊆ R :=
      iUnion_subset fun j => image_subset_iff.mpr (hσ.bijOn.mapsTo.mono_left (hTD j))
    have hτT : τ '' (⋃ j, σ '' T j) = ⋃ j, T j := by
      rw [image_iUnion]
      exact iUnion_congr fun j => hτimage (T j) (hTD j)
    rw [← hτT, ← hτ.bijOn.injOn.image_inter hFR hTR, hFT, hτimage (T i) (hTD i)]
  · intro j hji
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hxT
    exact disjoint_left.mp (hother j hji) hx
      ⟨τ x, hxT, hσ.bijOn.invOn_invFunOn.2 (hFR hx)⟩
  · intro Z hZ hZD hZT hZC
    have hZ' := hZ.image σ (hσ.isPiecewiseAffineOn.continuousOn.mono hZD)
    have hZR : σ '' Z ⊆ R :=
      image_subset_iff.mpr (hσ.bijOn.mapsTo.mono_left hZD)
    have hZT' : Disjoint (σ '' Z) (σ '' T i) := by
      apply disjoint_left.mpr
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      exact disjoint_left.mp hZT hx
        (hσ.bijOn.injOn (hTD i hy) (hZD hx) hyx ▸ hy)
    obtain ⟨a, haZ, haC⟩ := hZC
    have hd := havoid (σ '' Z) hZ' hZR hZT'
      ⟨σ a, ⟨a, haZ, rfl⟩, ⟨a, haC, rfl⟩⟩
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hxZ
    exact disjoint_left.mp hd hx
      ⟨τ x, hxZ, hσ.bijOn.invOn_invFunOn.2 (hFR hx)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34OutermostReturningDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34InnermostLateralCap.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_innermost_disk_of_lateral_returning_arcs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P) {a b : ℝ} (hab : a < b)
    {ι : Type*} [Finite ι] [Nonempty ι] {T : ι → Set (E × ℝ)} {γ : ι → ℝ → E × ℝ}
    (hγ : ∀ i, IsPLHomeomorphOn (γ i) (Icc 0 1) (T i))
    (hside : ∀ i, T i ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b)
    (hends : ∀ i, T i ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) =
      {γ i 0, γ i 1})
    (hbase : ∀ i, Disjoint (T i) (P ×ˢ ({a} : Set ℝ)))
    (hdisj : Pairwise fun i j => Disjoint (T i) (T j)) :
    ∃ (i : ι) (F B : Set (E × ℝ)) (q : (Fin 3 → ℝ) → E × ℝ),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) F ∧ IsPLBall 1 B ∧
      F ⊆ (r '' stdSimplexBoundary 2) ×ˢ Ioc a b ∧
      q '' stdSimplexBoundary 2 = T i ∪ B ∧
      F ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) = B ∧
      F ∩ (⋃ j, T j) = T i ∧ (∀ j, j ≠ i → Disjoint F (T j)) ∧
      ∀ Z : Set (E × ℝ), IsPreconnected Z →
        Z ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b → Disjoint Z (T i) →
        (Z ∩ (P ×ˢ ({a} : Set ℝ))).Nonempty → Disjoint F Z := by
  classical
  have hP : IsPLBall 2 P := ⟨r, hr⟩
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 2 K.space := hKP.symm ▸ hP
  have hrK : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) K.space := hKP.symm ▸ hr
  have hJ : (boundaryComplex 2 K).space = r '' stdSimplexBoundary 2 :=
    (hr.image_stdSimplexBoundary_eq_boundaryComplex K hKP).symm
  have hD := isPLBall_prism_bottom_union_side K hK hab
  rw [hKP, hJ] at hD
  obtain ⟨d, hd⟩ := hD
  have hrim : d '' stdSimplexBoundary 2 = (r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ) := by
    apply IsPLHomeomorphOn.capped_prism_boundary K hK hrK hab
    rwa [hKP]
  have hTD (i : ι) : T i ⊆ P ×ˢ ({a} : Set ℝ) ∪
      (r '' stdSimplexBoundary 2) ×ˢ Icc a b :=
    (hside i).trans subset_union_right
  have hC : IsPLBall 2 (P ×ˢ ({a} : Set ℝ)) :=
    hP.of_isPLHomeomorphOn (hP.isPolyhedron.isPLHomeomorphOn_prod_const a)
  have hCrim : Disjoint (P ×ˢ ({a} : Set ℝ)) (d '' stdSimplexBoundary 2) := by
    rw [hrim]
    exact disjoint_left.mpr fun _ hx hy => hab.ne (hx.2.symm.trans hy.2)
  obtain ⟨i, F, B, q, hq, hB, hFD, hFC, hqbd, hFB, hFT, hother, havoid⟩ :=
    hd.exists_outermost_crosscut_disk_avoiding_hole hC.isConnected subset_union_left
      hCrim hγ hTD (fun i => hrim.symm ▸ hends i) hdisj (fun i => (hbase i).symm)
  refine ⟨i, F, B, q, hq, hB, ?_, hqbd, hrim ▸ hFB, hFT, hother, ?_⟩
  · intro z hz
    have hzC := disjoint_left.mp hFC hz
    have hzside := (hFD hz).resolve_left hzC
    refine ⟨hzside.1, lt_of_le_of_ne hzside.2.1 ?_, hzside.2.2⟩
    intro heq
    exact hzC ⟨(image_mono (s := stdSimplexBoundary 2) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hx => hx.1)).trans hr.image_eq.subset hzside.1, heq.symm⟩
  · exact fun Z hZ hZS hZT hZC => havoid Z hZ
      (hZS.trans subset_union_right) hZT hZC

theorem exists_innermost_disk_of_lateral_arc_family
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P) {a b : ℝ} (hab : a < b)
    {ι : Type*} [Finite ι] {T : ι → Set (E × ℝ)} {γ : ι → ℝ → E × ℝ}
    (hγ : ∀ i, IsPLHomeomorphOn (γ i) (Icc 0 1) (T i))
    (hside : ∀ i, T i ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b)
    (hends : ∀ i, T i ∩ ((P ×ˢ ({a} : Set ℝ)) ∪
      (r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) = {γ i 0, γ i 1})
    (hdisj : Pairwise fun i j => Disjoint (T i) (T j))
    (hreturn : ∃ i, Disjoint (T i) (P ×ˢ ({a} : Set ℝ))) :
    ∃ (i : ι) (F B : Set (E × ℝ)) (q : (Fin 3 → ℝ) → E × ℝ),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) F ∧ IsPLBall 1 B ∧
      F ⊆ (r '' stdSimplexBoundary 2) ×ˢ Ioc a b ∧
      q '' stdSimplexBoundary 2 = T i ∪ B ∧
      F ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) = B ∧
      F ∩ (⋃ j, T j) = T i ∧ ∀ j, j ≠ i → Disjoint F (T j) := by
  classical
  let R := {i : ι | Disjoint (T i) (P ×ˢ ({a} : Set ℝ))}
  have hRne : Nonempty R := by
    obtain ⟨i, hi⟩ := hreturn
    exact ⟨⟨i, hi⟩⟩
  let _ := hRne
  have hRends (i : R) : T i.val ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) =
      {γ i.val 0, γ i.val 1} := by
    rw [← hends i.val, inter_union_distrib_left,
      disjoint_iff_inter_eq_empty.mp i.property, empty_union]
  obtain ⟨i, F, B, q, hq, hB, hFS, hqbd, hFB, hFT, hother, havoid⟩ :=
    exists_innermost_disk_of_lateral_returning_arcs hr hab
      (fun i : R => hγ i.val) (fun i : R => hside i.val) hRends
      (fun i : R => i.property)
      (fun j k hjk => hdisj (fun heq => hjk (Subtype.ext heq)))
  have hother' (j : ι) (hji : j ≠ i.val) : Disjoint F (T j) := by
    by_cases hj : j ∈ R
    · exact hother ⟨j, hj⟩ (fun heq => hji (congrArg Subtype.val heq))
    · have hball : IsPLBall 1 (T j) :=
        (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn (hγ j)
      exact havoid (T j) hball.isConnected.isPreconnected (hside j) (hdisj hji)
        (not_disjoint_iff_nonempty_inter.mp hj)
  refine ⟨i.val, F, B, q, hq, hB, hFS, hqbd, hFB, ?_, hother'⟩
  apply Subset.antisymm
  · rintro x ⟨hxF, hxT⟩
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hxT
    by_cases hji : j = i.val
    · exact hji ▸ hxj
    · exact (disjoint_left.mp (hother' j hji) hxF hxj).elim
  · intro x hxi
    have hxF := (hFT.symm.subset hxi).1
    exact ⟨hxF, mem_iUnion.mpr ⟨i.val, hxi⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34InnermostLateralCap.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34EmptyReturningBigon.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem IsCylindricalDiagram.seam_sides_of_subset_lateral
    {f : E × ℝ → F} {P Q : Set E} {S J : Set F}
    (hf : IsCylindricalDiagram f P S) (hQP : Q ⊆ P)
    (hJQ : J ⊆ f '' (Q ×ˢ Icc (0 : ℝ) 1)) {a : ℝ} (ha : 0 < a)
    (hseam : ∀ y ∈ J ∩ f '' (P ×ˢ ({1} : Set ℝ)),
      y ∈ closure (J ∩ f '' (P ×ˢ Ioo a 1)) ∧
      y ∈ closure (J \ f '' (P ×ˢ Icc a 1))) :
    ∀ y ∈ J ∩ f '' (Q ×ˢ ({1} : Set ℝ)),
      y ∈ closure (J ∩ f '' (Q ×ˢ Ioo a 1)) ∧
      y ∈ closure (J \ f '' (Q ×ˢ Icc a 1)) := by
  have hin : J ∩ f '' (P ×ˢ Ioo a 1) ⊆ J ∩ f '' (Q ×ˢ Ioo a 1) := by
    rintro y ⟨hyJ, x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := hJQ hyJ
    have hzx' : z = x := by
      rcases hf.eq_or_endpoints z ⟨hQP hz.1, hz.2⟩ x
        ⟨hx.1, (ha.trans hx.2.1).le, hx.2.2.le⟩ hzx with h | h | h
      · exact h
      · exact (hx.2.2.ne h.2).elim
      · exact ((ha.trans hx.2.1).ne' h.2).elim
    exact ⟨hyJ, x, ⟨hzx' ▸ hz.1, hx.2⟩, rfl⟩
  have hout : J \ f '' (P ×ˢ Icc a 1) ⊆ J \ f '' (Q ×ˢ Icc a 1) :=
    sdiff_subset_sdiff_right (image_mono (prod_mono_left hQP))
  intro y hy
  obtain ⟨hyi, hyo⟩ := hseam y
    ⟨hy.1, image_mono (prod_mono_left hQP) hy.2⟩
  exact ⟨closure_mono hin hyi, closure_mono hout hyo⟩

theorem IsCylindricalDiagram.exists_empty_source_returning_bigon
    {f : E × ℝ → F} {P : Set E} {S J : Set F} {r : (Fin 3 → ℝ) → E}
    (hf : IsCylindricalDiagram f P S)
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1))
    (hJ : IsPLSphere 1 J) (hJS : J ⊆ f '' ((r '' stdSimplexBoundary 2) ×ˢ Icc 0 1))
    (hseam : ∀ a ∈ Ioo (0 : ℝ) 1,
      ∀ y ∈ J ∩ f '' ((r '' stdSimplexBoundary 2) ×ˢ ({1} : Set ℝ)),
        y ∈ closure (J ∩ f '' ((r '' stdSimplexBoundary 2) ×ˢ Ioo a 1)) ∧
        y ∈ closure (J \ f '' ((r '' stdSimplexBoundary 2) ×ˢ Icc a 1)))
    {A₀ : Set (E × ℝ)} {γ : ℝ → E × ℝ}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) A₀) {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hγside : A₀ ⊆ (r '' stdSimplexBoundary 2) ×ˢ Ioc η 1)
    (hγJ : MapsTo f A₀ J)
    (hγends : A₀ ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({1} : Set ℝ)) = {γ 0, γ 1}) :
    ∃ (a : ℝ) (D A B : Set (E × ℝ)) (q : (Fin 3 → ℝ) → E × ℝ) (δ : ℝ → E × ℝ),
      a ∈ Ioo (0 : ℝ) η ∧ IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      IsPLHomeomorphOn δ (Icc 0 1) A ∧ IsPLBall 1 B ∧
      D ⊆ (r '' stdSimplexBoundary 2) ×ˢ Ioc a 1 ∧
      q '' stdSimplexBoundary 2 = A ∪ B ∧
      D ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({1} : Set ℝ)) = B ∧
      D ∩ f ⁻¹' J = A ∧ A ∩ B = {δ 0, δ 1} := by
  classical
  let Z := r '' stdSimplexBoundary 2
  have hZ : IsPLSphere 1 Z := hr.isPLSphere_image_stdSimplexBoundary
  have hZP : Z ⊆ P := (image_mono (s := stdSimplexBoundary 2)
    (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) fun _ hx => hx.1).trans hr.image_eq.subset
  have hside := hf.restrict_base_of_eq_ends hZ.isPolyhedron hZP hends
  obtain ⟨a, L, ha, hLfin, hL, hcard, hreg, -, -⟩ :=
    hside.exists_finite_regular_slice hZ.isPolyhedron hJ
      (a := η / 4) (b := η / 2) (by linarith [hη.1]) (by linarith [hη.1])
      (by linarith [hη.2]) (Or.inl (by linarith [hη.1]))
  let _ : Finite L.faces := hLfin.to_subtype
  have ha0 : 0 < a := by linarith [ha.1, hη.1]
  have haη : a < η := by linarith [ha.2, hη.1]
  have ha1 : a < 1 := haη.trans hη.2
  have hγ0 : γ 0 ∈ A₀ := hγ.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hγ1 : γ 1 ∈ A₀ := hγ.bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
  have hγtop (t : ℝ) (ht : t = 0 ∨ t = 1) : γ t ∈ Z ×ˢ ({1} : Set ℝ) := by
    apply (hγends.symm.subset ?_).2
    rcases ht with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hmeet : (J ∩ f '' (Z ×ˢ ({1} : Set ℝ))).Nonempty :=
    ⟨f (γ 0), hγJ hγ0, γ 0, hγtop 0 (Or.inl rfl), rfl⟩
  obtain ⟨C, hCfin, hCdis, hcover, hC⟩ :=
    hside.exists_source_crosscut_partition_of_regular_upper_strip hZ.isPolyhedron hJ hJS L
      (by linarith [hη.1]) ha.1 ha.2 (by linarith [hη.2]) hL hcard hreg
      (hseam a ⟨ha0, ha1⟩) hmeet
  let _ : Finite C := hCfin.to_subtype
  have hcharts : ∀ T ∈ C, ∃ δ : ℝ → E × ℝ,
      IsPLHomeomorphOn δ (Icc 0 1) T ∧ T ∩ (Z ×ˢ ({a, 1} : Set ℝ)) = {δ 0, δ 1} := by
    intro T hTC
    obtain ⟨q, hq, hqb⟩ := hC T hTC
    obtain ⟨δ, hδ, hδb⟩ := exists_isPLHomeomorphOn_Icc_of_stdSimplex_one hq hqb
    exact ⟨δ, hδ, hδb.symm⟩
  have hsub : ∀ T ∈ C, T ⊆ (Z ×ˢ Icc a 1) ∩ f ⁻¹' J :=
    fun T hT x hx => hcover.subset (mem_sUnion.mpr ⟨T, hT, hx⟩)
  have hA₀C : A₀ ∈ C := by
    apply exists_member_eq_of_arc_between_partition_boundary_marks hCfin hCdis hcharts hγ
    · intro x hx
      exact hcover.symm.subset
        ⟨⟨(hγside hx).1, haη.le.trans (hγside hx).2.1.le, (hγside hx).2.2⟩, hγJ hx⟩
    · exact ⟨(hγtop 0 (Or.inl rfl)).1, Or.inr (hγtop 0 (Or.inl rfl)).2⟩
    · exact ⟨(hγtop 1 (Or.inr rfl)).1, Or.inr (hγtop 1 (Or.inr rfl)).2⟩
  choose δ hδ hδb using fun T : C => hcharts T.1 T.2
  have hendsC (T : C) : T.1 ∩ ((P ×ˢ ({a} : Set ℝ)) ∪ Z ×ˢ ({1} : Set ℝ)) =
      {δ T 0, δ T 1} := by
    rw [← hδb T]
    ext x
    constructor
    · rintro ⟨hxT, hx | hx⟩
      · exact ⟨hxT, (hsub T.1 T.2 hxT).1.1, Or.inl hx.2⟩
      · exact ⟨hxT, hx.1, Or.inr hx.2⟩
    · rintro ⟨hxT, hxZ, hx | hx⟩
      · exact ⟨hxT, Or.inl ⟨hZP hxZ, hx⟩⟩
      · exact ⟨hxT, Or.inr ⟨hxZ, hx⟩⟩
  have hreturn : ∃ T : C, Disjoint T.1 (P ×ˢ ({a} : Set ℝ)) := by
    refine ⟨⟨A₀, hA₀C⟩, disjoint_left.mpr ?_⟩
    intro x hx hxbase
    have ht : x.2 = a := hxbase.2
    linarith [(hγside hx).2.1]
  obtain ⟨T, D, B, q, hq, hB, hDZ, hqbd, hDtop, hDtrace, -⟩ :=
    exists_innermost_disk_of_lateral_arc_family hr ha1 hδ
      (fun T => (hsub T.1 T.2).trans inter_subset_left) hendsC
      (fun A B hne => hCdis A.2 B.2 (fun h => hne (Subtype.ext h))) hreturn
  have htrace : D ∩ f ⁻¹' J = T.1 := by
    have heq : (⋃ T : C, T.1) = (Z ×ˢ Icc a 1) ∩ f ⁻¹' J := by
      rw [← hcover]
      ext x
      simp
    rw [heq] at hDtrace
    refine (show D ∩ f ⁻¹' J = D ∩ ((Z ×ˢ Icc a 1) ∩ f ⁻¹' J) from ?_).trans hDtrace
    ext x
    exact ⟨fun h => ⟨h.1, ⟨(hDZ h.1).1, (hDZ h.1).2.1.le, (hDZ h.1).2.2⟩, h.2⟩,
      fun h => ⟨h.1, h.2.2⟩⟩
  have hTD : T.1 ⊆ D := htrace ▸ inter_subset_left
  have hTAB : T.1 ∩ B = {δ T 0, δ T 1} := by
    rw [← hδb T, ← hDtop]
    ext x
    constructor
    · rintro ⟨hxT, -, hxZ, hx1⟩
      exact ⟨hxT, hxZ, Or.inr hx1⟩
    · rintro ⟨hxT, hxZ, hxa | hx1⟩
      · exact ((hDZ (hTD hxT)).2.1.ne' hxa).elim
      · exact ⟨hxT, hTD hxT, hxZ, hx1⟩
  exact ⟨a, D, T.1, B, q, δ T, ⟨ha0, haη⟩, hq, hδ T, hB, hDZ,
    hqbd, hDtop, htrace, hTAB⟩

theorem IsCylindricalDiagram.exists_empty_returning_bigon
    {f : E × ℝ → F} {P : Set E} {S J : Set F} {r : (Fin 3 → ℝ) → E}
    (hf : IsCylindricalDiagram f P S)
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1))
    (hJ : IsPLSphere 1 J) (hJS : J ⊆ f '' ((r '' stdSimplexBoundary 2) ×ˢ Icc 0 1))
    (hseam : ∀ a ∈ Ioo (0 : ℝ) 1,
      ∀ y ∈ J ∩ f '' ((r '' stdSimplexBoundary 2) ×ˢ ({1} : Set ℝ)),
        y ∈ closure (J ∩ f '' ((r '' stdSimplexBoundary 2) ×ˢ Ioo a 1)) ∧
        y ∈ closure (J \ f '' ((r '' stdSimplexBoundary 2) ×ˢ Icc a 1)))
    {A₀ : Set (E × ℝ)} {γ : ℝ → E × ℝ}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) A₀) {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hγside : A₀ ⊆ (r '' stdSimplexBoundary 2) ×ˢ Ioc η 1)
    (hγJ : MapsTo f A₀ J)
    (hγends : A₀ ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({1} : Set ℝ)) = {γ 0, γ 1}) :
    ∃ (D : Set F) (q : (Fin 3 → ℝ) → F) (x y : F),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      D ⊆ f '' ((r '' stdSimplexBoundary 2) ×ˢ Icc 0 1) ∧
      IsPLBall 1 (D ∩ J) ∧
      IsPLBall 1 (D ∩ f '' ((r '' stdSimplexBoundary 2) ×ˢ ({1} : Set ℝ))) ∧
      x ≠ y ∧ D ∩ (J ∩ f '' ((r '' stdSimplexBoundary 2) ×ˢ ({1} : Set ℝ))) = {x, y} ∧
      q '' stdSimplexBoundary 2 =
        (D ∩ J) ∪ (D ∩ f '' ((r '' stdSimplexBoundary 2) ×ˢ ({1} : Set ℝ))) := by
  obtain ⟨a, D, A, B, q, δ, ha, hq, hδ, hB, hDZ, hqbd, hDtop, hDJ, hAB⟩ :=
    hf.exists_empty_source_returning_bigon hr hends hJ hJS hseam hγ hη hγside hγJ hγends
  have hP : IsPLBall 2 P := ⟨r, hr⟩
  have hZP : r '' stdSimplexBoundary 2 ⊆ P :=
    (image_mono (s := stdSimplexBoundary 2)
      (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) fun _ hx => hx.1).trans hr.image_eq.subset
  have ha1 : a < 1 := ha.2.trans hη.2
  have hstrip := hf.isPLHomeomorphOn_strip hP.isPolyhedron ha.1.le le_rfl (Or.inl ha.1)
  have hDstrip : D ⊆ P ×ˢ Icc a 1 :=
    hDZ.trans (prod_mono hZP Ioc_subset_Icc_self)
  have hAD : A ⊆ D := hDJ ▸ inter_subset_left
  have hBD : B ⊆ D := hDtop ▸ inter_subset_left
  have hA : IsPLBall 1 A := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hδ
  have hD : IsPLBall 2 D := ⟨q, hq⟩
  have hmapD := hstrip.restrict hD.isPolyhedron hDstrip
  have hmapA := hstrip.restrict hA.isPolyhedron (hAD.trans hDstrip)
  have hmapB := hstrip.restrict hB.isPolyhedron (hBD.trans hDstrip)
  have htopstrip : (r '' stdSimplexBoundary 2) ×ˢ ({1} : Set ℝ) ⊆ P ×ˢ Icc a 1 :=
    fun _ h => ⟨hZP h.1, by rw [h.2]; exact ⟨ha1.le, le_rfl⟩⟩
  have htraceJ : f '' D ∩ J = f '' A := by rw [← image_inter_preimage, hDJ]
  have htraceTop : f '' D ∩ f '' ((r '' stdSimplexBoundary 2) ×ˢ ({1} : Set ℝ)) =
      f '' B := by
    rw [← hstrip.bijOn.injOn.image_inter hDstrip htopstrip, hDtop]
  have hδ0 : δ 0 ∈ A := hδ.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hδ1 : δ 1 ∈ A := hδ.bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
  have hxy : f (δ 0) ≠ f (δ 1) := by
    intro h
    have hh := hmapA.bijOn.injOn hδ0 hδ1 h
    exact zero_ne_one (hδ.bijOn.injOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hh)
  refine ⟨f '' D, f ∘ q, f (δ 0), f (δ 1), hq.trans hmapD, ?_, ?_, ?_, hxy, ?_, ?_⟩
  · exact image_mono (hDZ.trans (prod_mono_right
      (fun _ ht => ⟨ha.1.le.trans ht.1.le, ht.2⟩)))
  · rw [htraceJ]
    exact hA.of_isPLHomeomorphOn hmapA
  · rw [htraceTop]
    exact hB.of_isPLHomeomorphOn hmapB
  · have heq : f '' D ∩ (J ∩ f '' ((r '' stdSimplexBoundary 2) ×ˢ ({1} : Set ℝ))) =
        (f '' D ∩ J) ∩ (f '' D ∩ f '' ((r '' stdSimplexBoundary 2) ×ˢ ({1} : Set ℝ))) := by
      ext z
      simp only [mem_inter_iff]
      tauto
    rw [heq, htraceJ, htraceTop, ← hstrip.bijOn.injOn.image_inter
      (hAD.trans hDstrip) (hBD.trans hDstrip), hAB, image_pair]
  · rw [image_comp, hqbd, image_union, htraceJ, htraceTop]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34EmptyReturningBigon.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34NullMeridianEmptyBigon.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_empty_bigon_of_nullhomotopic_circle
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} {P : Set E} {S J : Set F} {d : (Fin 3 → ℝ) → E}
    (hf : IsCylindricalDiagram f P S) (hd : IsPLHomeomorphOn d (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) (hJ : IsPLSphere 1 J)
    (hJside : J ⊆ f '' ((d '' stdSimplexBoundary 2) ×ˢ Icc 0 1))
    (hJS : J ⊆ S)
    (hnull : (⟨inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)).Nullhomotopic)
    {a b s : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hs : s ∈ Ioo a b)
    (hfinite : (J ∩ f '' (P ×ˢ {s})).Finite)
    (hgerms : ∀ x ∈ P, f (x, s) ∈ J →
      (x, s) ∈ closure (((P ×ˢ Icc a b) ∩ f ⁻¹' J) ∩ {y | y.2 < s}) ∧
        (x, s) ∈ closure (((P ×ˢ Icc a b) ∩ f ⁻¹' J) ∩ {y | s < y.2}))
    (hne : (J ∩ f '' (P ×ˢ {s})).Nonempty) :
    ∃ (D : Set F) (q : (Fin 3 → ℝ) → F) (x y : F),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      D ⊆ f '' ((d '' stdSimplexBoundary 2) ×ˢ Icc 0 1) ∧
      IsPLBall 1 (D ∩ J) ∧
      IsPLBall 1 (D ∩ f '' ((d '' stdSimplexBoundary 2) ×ˢ ({s} : Set ℝ))) ∧
      x ≠ y ∧ D ∩ (J ∩ f '' ((d '' stdSimplexBoundary 2) ×ˢ ({s} : Set ℝ))) = {x, y} ∧
      q '' stdSimplexBoundary 2 =
        (D ∩ J) ∪ (D ∩ f '' ((d '' stdSimplexBoundary 2) ×ˢ ({s} : Set ℝ))) := by
  have hP : IsPLBall 2 P := ⟨d, hd⟩
  let Z := d '' stdSimplexBoundary 2
  have hZP : Z ⊆ P := (image_mono (s := stdSimplexBoundary 2)
    (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) fun _ hx => hx.1).trans hd.image_eq.subset
  have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩
  obtain ⟨g, hg, hge, hcarriers, hrot⟩ :=
    hf.exists_seam_rotation hP.isPolyhedron hends hs01
  have hgends : ∀ x ∈ P, g (x, 0) = g (x, 1) := fun x hx =>
    (hge x hx).1.trans (hge x hx).2.symm
  have hJg : J ⊆ g '' (Z ×ˢ Icc (0 : ℝ) 1) := by
    rw [hcarriers Z hZP]
    exact hJside
  obtain ⟨η, γ, hη0, hη1, hγ, hγside, hγends, hγJ, -⟩ :=
    hf.exists_returning_source_arc_of_nullhomotopic_circle hd hends hJ hJside hJS hnull
      ha hb hs hrot hfinite hgerms hne
  have hseam : ∀ c ∈ Ioo (0 : ℝ) 1,
      ∀ y ∈ J ∩ g '' (Z ×ˢ ({1} : Set ℝ)),
        y ∈ closure (J ∩ g '' (Z ×ˢ Ioo c 1)) ∧
        y ∈ closure (J \ g '' (Z ×ˢ Icc c 1)) := by
    intro c hc
    obtain ⟨hin, hout⟩ :=
      hf.seam_subset_closure_sides_of_rotation hg hs01 hrot ha hb hgerms hc
    exact hg.seam_sides_of_subset_lateral hZP hJg hc.1
      (fun y hy => ⟨hin hy, hout hy⟩)
  obtain ⟨D, q, x, y, hq, hDside, hDJ, hDL, hxy, htrace, hqbd⟩ :=
    hg.exists_empty_returning_bigon hd hgends hJ hJg hseam hγ ⟨hη0, hη1⟩
      hγside (image_subset_iff.mp hγJ) hγends
  have hslice : g '' (Z ×ˢ ({1} : Set ℝ)) = f '' (Z ×ˢ ({s} : Set ℝ)) := by
    ext z
    constructor
    · rintro ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
      have ht1 : t = 1 := ht
      subst t
      exact ⟨(p, s), ⟨hp, rfl⟩, (hge p (hZP hp)).2.symm⟩
    · rintro ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
      have hts : t = s := ht
      subst t
      exact ⟨(p, 1), ⟨hp, rfl⟩, (hge p (hZP hp)).2⟩
  change D ⊆ g '' (Z ×ˢ Icc (0 : ℝ) 1) at hDside
  rw [hcarriers Z hZP] at hDside
  change IsPLBall 1 (D ∩ g '' (Z ×ˢ ({1} : Set ℝ))) at hDL
  change D ∩ (J ∩ g '' (Z ×ˢ ({1} : Set ℝ))) = {x, y} at htrace
  change q '' stdSimplexBoundary 2 = (D ∩ J) ∪ (D ∩ g '' (Z ×ˢ ({1} : Set ℝ))) at hqbd
  rw [hslice] at hDL htrace hqbd
  exact ⟨D, q, x, y, hq, hDside, hDJ, hDL, hxy, htrace, hqbd⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34NullMeridianEmptyBigon.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianRegularPosition.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsCylindricalDiagram.exists_regular_meridian_position
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f D.space M.space)
    (hends : ∀ x ∈ D.space, f (x, 0) = f (x, 1))
    (hdim : Module.finrank ℝ F = 3) {J : Set F} (hJ : IsPLSphere 1 J)
    (hJB : J ⊆ (boundaryComplex 3 M).space) :
    ∃ r ∈ Ioo (1 / 4 : ℝ) (3 / 4),
      (J ∩ f '' (D.space ×ˢ {r})).Finite ∧
      (∀ x ∈ D.space, f (x, r) ∈ J →
        (x, r) ∈ closure (((D.space ×ˢ Icc (1 / 4) (3 / 4)) ∩ f ⁻¹' J) ∩
          {y | y.2 < r}) ∧
        (x, r) ∈ closure (((D.space ×ˢ Icc (1 / 4) (3 / 4)) ∩ f ⁻¹' J) ∩
          {y | r < y.2})) ∧
      ∀ y ∈ J ∩ f '' ((boundaryComplex 2 D).space ×ˢ {r}),
        ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) (boundaryComplex 3 M).space) (ε : ℝ),
          0 < ε ∧ (e (0, 0) : F) = y ∧
          Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ e.source ∧
          ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε,
            ((e p : F) ∈ J ↔ p.1 = 0) ∧
              ((e p : F) ∈ f '' ((boundaryComplex 2 D).space ×ˢ {r}) ↔ p.2 = 0) := by
  let P := (boundaryComplex 2 D).space
  have hPD : P ⊆ D.space := boundaryComplex_space_subset 2 D
  have hP : IsPLSphere 1 P := isPLSphere_boundaryComplex_space_of_isPLBall D hD
  have hside := hf.boundary D hD.isCombinatorialManifoldWithBoundary
  have hsideB : IsCylindricalDiagram f P (boundaryComplex 3 M).space :=
    hf.image_side_eq_boundaryComplex D M hD hM hdim ▸ hside
  obtain ⟨r, L, hr, hLfin, hL, hcard, hrv, hfinite, hcharts⟩ :=
    hsideB.exists_finite_slice_axis_charts hP (fun x hx => hends x (hPD hx)) hJ
      (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl (by norm_num))
  let _ : Finite L.faces := hLfin.to_subtype
  have hr01 : r ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [hr.1, hr.2]
  have hmeet : (boundaryComplex 3 M).space ∩ f '' (D.space ×ˢ {r}) =
      f '' (P ×ˢ {r}) := by
    rw [← hf.image_side_eq_boundaryComplex D M hD hM hdim]
    exact hf.image_subcylinder_inter_slice hPD hside.image_top_eq_bottom hr01
  have htrace : J ∩ f '' (D.space ×ˢ {r}) = J ∩ f '' (P ×ˢ {r}) := by
    ext y
    exact ⟨fun h => ⟨h.1, hmeet.subset ⟨hJB h.1, h.2⟩⟩,
      fun h => ⟨h.1, image_mono (prod_mono hPD Subset.rfl) h.2⟩⟩
  refine ⟨r, hr, htrace ▸ hfinite, ?_, hcharts⟩
  intro x hxD hxJ
  obtain ⟨z, hz, heq⟩ := hmeet.subset ⟨hJB hxJ, ⟨(x, r), ⟨hxD, rfl⟩, rfl⟩⟩
  have hzx : z.1 = x :=
    (hf.isPLHomeomorphOn_slice hD.isPolyhedron hr01).bijOn.injOn (hPD hz.1) hxD
      (by rw [show (z.1, r) = z from Prod.ext rfl hz.2.symm]; exact heq)
  have hxP : x ∈ P := hzx ▸ hz.1
  have hxL : (x, r) ∈ L.space ∩ {y | y.2 = r} := by
    rw [hL]
    exact ⟨⟨⟨hxP, hr.1.le, hr.2.le⟩, hxJ⟩, rfl⟩
  obtain ⟨hlo, hhi⟩ := mem_closure_height_sides_of_notMem_vertex_image L hcard
    (LinearMap.snd ℝ E ℝ) hrv hxL
  have hsub : L.space ⊆ (D.space ×ˢ Icc (1 / 4) (3 / 4)) ∩ f ⁻¹' J := by
    rw [hL]
    exact inter_subset_inter_left _ (prod_mono hPD Subset.rfl)
  exact ⟨closure_mono (inter_subset_inter_left _ hsub) hlo,
    closure_mono (inter_subset_inter_left _ hsub) hhi⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianRegularPosition.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianPosition.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
structure Section34MeridianPosition
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    (f : E × ℝ → F) (r : ℝ) (J : Set F) : Prop where
  circle : IsPLSphere 1 J
  boundary : J ⊆ (boundaryComplex 3 M).space
  volumeNull : (⟨inclusion (boundary.trans (boundaryComplex_space_subset 3 M)),
    continuous_inclusion _⟩ : C(J, M.space)).Nullhomotopic
  boundaryEssential : ¬ (⟨inclusion boundary, continuous_inclusion boundary⟩ :
    C(J, (boundaryComplex 3 M).space)).Nullhomotopic
  traceFinite : (J ∩ f '' (D.space ×ˢ {r})).Finite
  heightSides : ∀ x ∈ D.space, f (x, r) ∈ J →
    (x, r) ∈ closure (((D.space ×ˢ Icc (1 / 4) (3 / 4)) ∩ f ⁻¹' J) ∩ {y | y.2 < r}) ∧
    (x, r) ∈ closure (((D.space ×ˢ Icc (1 / 4) (3 / 4)) ∩ f ⁻¹' J) ∩ {y | r < y.2})
  axisCharts : ∀ y ∈ J ∩ f '' ((boundaryComplex 2 D).space ×ˢ {r}),
    ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) (boundaryComplex 3 M).space) (ε : ℝ),
      0 < ε ∧ (e (0, 0) : F) = y ∧ Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ e.source ∧
      ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε,
        ((e p : F) ∈ J ↔ p.1 = 0) ∧
        ((e p : F) ∈ f '' ((boundaryComplex 2 D).space ×ˢ {r}) ↔ p.2 = 0)

open Classical in
theorem IsCylindricalDiagram.exists_meridian_position
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f D.space M.space)
    (hends : ∀ x ∈ D.space, f (x, 0) = f (x, 1))
    (hdim : Module.finrank ℝ F = 3) {J : Set F} (hJ : IsPLSphere 1 J)
    (hJB : J ⊆ (boundaryComplex 3 M).space)
    (hnull : (⟨inclusion (hJB.trans (boundaryComplex_space_subset 3 M)),
      continuous_inclusion _⟩ : C(J, M.space)).Nullhomotopic)
    (hess : ¬ (⟨inclusion hJB, continuous_inclusion hJB⟩ :
      C(J, (boundaryComplex 3 M).space)).Nullhomotopic) :
    ∃ r ∈ Ioo (1 / 4 : ℝ) (3 / 4), Section34MeridianPosition D M f r J := by
  obtain ⟨r, hr, hfinite, hsides, haxes⟩ :=
    hf.exists_regular_meridian_position D M hD hM hends hdim hJ hJB
  exact ⟨r, hr, hJ, hJB, hnull, hess, hfinite, hsides, haxes⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianPosition.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianNormalization.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem Section34MeridianPosition.exists_strict_slide
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f D.space M.space)
    (hends : ∀ x ∈ D.space, f (x, 0) = f (x, 1))
    (hdim : Module.finrank ℝ F = 3) {J : Set F} {r : ℝ}
    (hpos : Section34MeridianPosition D M f r J) (hr : r ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (hne : (J ∩ f '' (D.space ×ˢ {r})).Nonempty) :
    ∃ H : F → F, IsPLHomeomorphOn H M.space M.space ∧
      Section34MeridianPosition D M f r (H '' J) ∧
      (H '' J ∩ f '' (D.space ×ˢ {r})).ncard < (J ∩ f '' (D.space ×ˢ {r})).ncard := by
  classical
  have hr01 : r ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [hr.1, hr.2]
  let P := (boundaryComplex 2 D).space
  let L := f '' (P ×ˢ {r})
  have hPD : P ⊆ D.space := boundaryComplex_space_subset 2 D
  have hP : IsPLSphere 1 P := isPLSphere_boundaryComplex_space_of_isPLBall D hD
  have hside := hf.boundary D hD.isCombinatorialManifoldWithBoundary
  have hsideEq := hf.image_side_eq_boundaryComplex D M hD hM hdim
  have hL : IsPLSphere 1 L :=
    hP.of_isPLHomeomorphOn (hside.isPLHomeomorphOn_slice hP.isPolyhedron hr01)
  have hLB : L ⊆ (boundaryComplex 3 M).space := by
    rw [← hsideEq]
    exact image_mono (fun _ hz => ⟨hz.1, hz.2.symm ▸ hr01⟩)
  obtain ⟨d, hd⟩ := hD
  have hdBd : d '' stdSimplexBoundary 2 = P := by
    rw [show P = (boundaryComplex 2 D).space from rfl,
      boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex D hd,
      simplexBoundary_stdVertices_space]
  have hJside : J ⊆ f '' ((d '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1) := by
    rw [hdBd, hsideEq]
    exact hpos.boundary
  obtain ⟨B, q, x, y, hq, hBside, hBJ, hBL, hxy, hBtrace, -⟩ :=
    hf.exists_empty_bigon_of_nullhomotopic_circle hd hends hpos.circle hJside
      (hpos.boundary.trans (boundaryComplex_space_subset 3 M)) hpos.volumeNull
      (by norm_num) (by norm_num) hr hpos.traceFinite hpos.heightSides hne
  rw [hdBd] at hBside hBL hBtrace
  have hBB : B ⊆ (boundaryComplex 3 M).space := hsideEq ▸ hBside
  let c : Fin 2 → F := ![x, y]
  have hc : Function.Injective c := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hxy hij).elim
    · exact (hxy hij.symm).elim
    · rfl
  have hcTrace : B ∩ (J ∩ L) = {c 0, c 1} := hBtrace
  have hcJL (i : Fin 2) : c i ∈ J ∩ L := by
    apply (hcTrace.symm.subset ?_).2
    fin_cases i <;> simp [c]
  choose e ε hε hcenter hsource haxes using fun i => hpos.axisCharts (c i) (hcJL i)
  obtain ⟨N, n, H, hn, -, -, hH, hfix, hHN, htrace, hNtrace, -⟩ :=
    hM.exists_boundary_raw_bigon_slide M ⟨q, hq⟩ hBB isOpen_univ (subset_univ B)
      hpos.circle hL hpos.boundary hLB hBJ hBL c hc hcTrace e ε hε hsource hcenter
      (fun i p hp => (haxes i p hp).1) (fun i p hp => (haxes i p hp).2)
  obtain ⟨hnewB, hnewJ, hnewNull, hnewEss⟩ := hM.meridian_class_of_volume_selfmap M
    hpos.circle hpos.boundary hpos.volumeNull hpos.boundaryEssential hH
  have holdTrace := hf.meridian_trace_eq_rim_trace D M ⟨d, hd⟩ hM hdim hpos.boundary hr01
  have hnewTrace := hf.meridian_trace_eq_rim_trace D M ⟨d, hd⟩ hM hdim hnewB hr01
  have hfullTrace : H '' J ∩ f '' (D.space ×ˢ {r}) =
      (J ∩ f '' (D.space ×ˢ {r})) \ {c 0, c 1} := by
    rw [holdTrace, hnewTrace]
    exact htrace
  have hNfull : N ∩ (J ∩ f '' (D.space ×ˢ {r})) = {c 0, c 1} := by
    rw [holdTrace]
    exact hNtrace
  obtain ⟨hfinite, -, hlt⟩ := remaining_meridian_trace_finite_and_strict hxy
    hpos.traceFinite hNfull hfullTrace
  have hNclosed : IsClosed N := (IsPLBall.isPolyhedron ⟨n, hn⟩).isClosed
  have hHNmap : MapsTo H N N := image_subset_iff.mp hHN.subset
  refine ⟨H, hH, ⟨hnewJ, hnewB, hnewNull, hnewEss, hfinite, ?_, ?_⟩, hlt⟩
  · exact hf.height_germs_after_supported_slide hpos.boundary hNclosed hHNmap hfix
      hr01 hNfull.subset hfullTrace (by norm_num) (by norm_num) hpos.heightSides
  · exact remaining_meridian_axis_charts_of_supported_slide hpos.boundary hNclosed
      hHNmap hfix hNtrace.subset htrace hpos.axisCharts

open Classical in
theorem Section34MeridianPosition.exists_disjoint_image
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f D.space M.space)
    (hends : ∀ x ∈ D.space, f (x, 0) = f (x, 1))
    (hdim : Module.finrank ℝ F = 3) {J : Set F} {r : ℝ}
    (hpos : Section34MeridianPosition D M f r J) (hr : r ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    ∃ H : F → F, IsPLHomeomorphOn H M.space M.space ∧
      Section34MeridianPosition D M f r (H '' J) ∧
      Disjoint (H '' J) (f '' (D.space ×ˢ {r})) := by
  classical
  suffices ∀ n : ℕ, ∀ J : Set F, Section34MeridianPosition D M f r J →
      (J ∩ f '' (D.space ×ˢ {r})).ncard = n →
      ∃ H : F → F, IsPLHomeomorphOn H M.space M.space ∧
        Section34MeridianPosition D M f r (H '' J) ∧
        Disjoint (H '' J) (f '' (D.space ×ˢ {r})) by
    exact this _ J hpos rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hK hn
    by_cases hne : (K ∩ f '' (D.space ×ˢ {r})).Nonempty
    · obtain ⟨H, hH, hnew, hlt⟩ := hK.exists_strict_slide D M hD hM hf hends hdim hr hne
      obtain ⟨U, hU, hfinal, hdis⟩ := ih _ (hn ▸ hlt) (H '' K) hnew rfl
      exact ⟨U ∘ H, hH.trans hU, by simpa only [image_comp] using hfinal,
        by simpa only [image_comp] using hdis⟩
    · refine ⟨id, (isPolyhedron_space M).isPLHomeomorphOn_id, ?_, ?_⟩
      · simpa only [image_id] using hK
      · rw [image_id]
        exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianNormalization.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianDiskNormalization.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsCylindricalDiagram.exists_cylinder_with_meridian
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f D.space M.space)
    (hends : ∀ x ∈ D.space, f (x, 0) = f (x, 1))
    (hdim : Module.finrank ℝ F = 3) {J : Set F} (hJ : IsPLSphere 1 J)
    (hJB : J ⊆ (boundaryComplex 3 M).space)
    (hnull : (⟨inclusion (hJB.trans (boundaryComplex_space_subset 3 M)),
      continuous_inclusion _⟩ : C(J, M.space)).Nullhomotopic)
    (hess : ¬ (⟨inclusion hJB, continuous_inclusion hJB⟩ :
      C(J, (boundaryComplex 3 M).space)).Nullhomotopic) :
    ∃ (g : E × ℝ → F) (q : (Fin 3 → ℝ) → F),
      IsCylindricalDiagram g D.space M.space ∧
      (∀ x ∈ D.space, g (x, 0) = g (x, 1)) ∧
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (g '' (D.space ×ˢ {1 / 2})) ∧
      q '' stdSimplexBoundary 2 = J ∧ (g '' (D.space ×ˢ {1 / 2})) ⊆ M.space := by
  obtain ⟨r, hr, hpos⟩ := hf.exists_meridian_position D M hD hM hends hdim hJ hJB hnull hess
  obtain ⟨σ, hσ, hfinal, hdis⟩ := hpos.exists_disjoint_image D M hD hM hf hends hdim hr
  have hr01 : r ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hr.1, hr.2]
  obtain ⟨f', hf', hslice, -, -⟩ := hf.exists_seam_rotation hD.isPolyhedron hends hr01
  have hends' : ∀ x ∈ D.space, f' (x, 0) = f' (x, 1) :=
    fun x hx => (hslice x hx).1.trans (hslice x hx).2.symm
  have hzero : f' '' (D.space ×ˢ ({0} : Set ℝ)) = f '' (D.space ×ˢ {r}) := by
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      subst t
      exact ⟨(x, r), ⟨hx, rfl⟩, (hslice x hx).1.symm⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have htr : t = r := ht
      subst t
      exact ⟨(x, 0), ⟨hx, rfl⟩, (hslice x hx).1⟩
  have hsideEq := hf'.image_side_eq_boundaryComplex D M hD hM hdim
  have hnewSide : σ '' J ⊆ f' '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1) := by
    rw [hsideEq]
    exact hfinal.boundary
  have hnewEss : ¬ (⟨inclusion hnewSide, continuous_inclusion hnewSide⟩ :
      C(σ '' J, f' '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1))).Nullhomotopic := by
    intro hn
    apply hfinal.boundaryEssential
    let e : C(f' '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1),
        (boundaryComplex 3 M).space) := Homeomorph.setCongr hsideEq
    convert hn.comp_right e using 1
    ext x
    rfl
  obtain ⟨H, q, -, hg, hge, hq, hqJ, hsub⟩ :=
    hf'.exists_original_meridian_disk_of_disjoint_image D hD hends' hσ hJ
      (hJB.trans (boundaryComplex_space_subset 3 M)) hnewSide (hzero.symm ▸ hdis) hnewEss
  exact ⟨H ∘ f', q, hg, hge, hq, hqJ, hsub⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianDiskNormalization.lean ======
