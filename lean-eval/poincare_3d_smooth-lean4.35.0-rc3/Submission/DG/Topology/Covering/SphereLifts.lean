-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Covering/EmbeddedLift.lean, DifferentialGeometry/Topology/Covering/SphereLifts.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Covering.ImmersionLift
import Submission.DG.Topology.Covering.FiniteFundamentalGroup
import Submission.DG.Topology.FundamentalGroup.Sphere
import Submission.DG.Topology.Manifold.ImmersionCriterion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Covering/EmbeddedLift.lean ======
section


noncomputable section
open Set Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology

theorem exists_continuousMap_factor_of_range_subset
    {W M S : Type*} [TopologicalSpace W] [TopologicalSpace M] [TopologicalSpace S]
    {ι : W → M} (hι : IsEmbedding ι) (e : C(S, M)) (hsub : range e ⊆ range ι) :
    ∃ η : C(S, W), ∀ x, ι (η x) = e x := by
  have hmem (x : S) : ∃ w, ι w = e x := hsub (mem_range_self x)
  choose η hη using hmem
  have heq : ι ∘ η = e := funext hη
  exact ⟨⟨η, hι.continuous_iff.mpr (heq ▸ e.continuous)⟩, hη⟩

theorem exists_embedded_smooth_lift_of_simplyConnected
    {E F H H' W M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace W] [ChartedSpace H W] [SimplyConnectedSpace W]
    [TopologicalSpace M] [ChartedSpace H' M]
    [TopologicalSpace N] [ChartedSpace H' N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {p : N → M} (hp : IsCoveringMap p) (hps : IsLocalDiffeomorph J J ∞ p)
    (ι : W → M) (hι : ContMDiff I J ∞ ι) (hemb : IsEmbedding ι)
    (hinj : ∀ w, Function.Injective (mfderiv I J ι w))
    (w₀ : W) (n₀ : N) (hn₀ : p n₀ = ι w₀) :
    ∃ g : C(W, N), g w₀ = n₀ ∧ (∀ w, p (g w) = ι w) ∧
      ContMDiff I J ∞ g ∧ IsEmbedding g ∧
      ∀ w, Function.Injective (mfderiv I J g w) := by
  obtain ⟨g, hg₀, hpg, hgs⟩ := exists_smooth_lift_of_simplyConnected hp hps ι hι w₀ n₀ hn₀
  have heq : p ∘ g = ι := funext hpg
  exact ⟨g, hg₀, hpg, hgs,
    IsEmbedding.of_comp g.continuous hps.contMDiff.continuous (heq ▸ hemb),
    injective_mfderiv_of_smooth_lift hps.contMDiff hinj hgs hpg⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Covering/EmbeddedLift.lean ======

-- ====== begin DifferentialGeometry/Topology/Covering/SphereLifts.lean ======
section


section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem exists_disjoint_smooth_sphere_lifts
    {p : N → M} (hp : IsCoveringMap p) (hps : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p)
    (e : SphereTwo → M) (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (z₀ : SphereTwo) :
    ∃ lifts : (p ⁻¹' {e z₀}) → SphereTwo → N,
      (∀ a, lifts a z₀ = a.val) ∧
      (∀ a, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (lifts a)) ∧
      (∀ a z, p (lifts a z) = e z) ∧
      Pairwise (fun a b => Disjoint (range (lifts a)) (range (lifts b))) ∧
      p ⁻¹' range e = ⋃ a, range (lifts a) := by
  have hex (a : p ⁻¹' {e z₀}) : ∃ f : C(SphereTwo, N), f z₀ = a.val ∧
      (∀ z, p (f z) = e z) ∧ ContMDiff (𝓡 2) (𝓡 3) ∞ f :=
    exists_smooth_lift_of_simplyConnected hp hps e he.contMDiff z₀ a.val a.property
  choose lifts hbase hproj hsmooth using hex
  have hemb (a : p ⁻¹' {e z₀}) : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (lifts a) :=
    isSmoothEmbedding_of_lift_through_localDiffeomorph hps he (lifts a).continuous (hproj a)
  refine ⟨fun a => lifts a, hbase, hemb, hproj, ?_, ?_⟩
  · intro a b hab
    rw [Set.disjoint_left]
    rintro y ⟨z, hz⟩ ⟨w, hw⟩
    have hzw : z = w := he.isEmbedding.injective
      ((hproj a z).symm.trans ((congrArg p (hz.trans hw.symm)).trans (hproj b w)))
    subst w
    have heq : (lifts a : SphereTwo → N) = lifts b := hp.eq_of_comp_eq
      (lifts a).continuous (lifts b).continuous (by funext z; exact (hproj a z).trans (hproj b z).symm)
      z (hz.trans hw.symm)
    apply hab
    apply Subtype.ext
    exact (hbase a).symm.trans ((congrFun heq z₀).trans (hbase b))
  · ext y
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨f, hfz, hpf, _hfs⟩ := exists_smooth_lift_of_simplyConnected hp hps e he.contMDiff z y hz.symm
      let a : p ⁻¹' {e z₀} := ⟨f z₀, hpf z₀⟩
      have heq : (lifts a : SphereTwo → N) = f := hp.eq_of_comp_eq
        (lifts a).continuous f.continuous (by funext w; exact (hproj a w).trans (hpf w).symm)
        z₀ (hbase a)
      exact mem_iUnion.mpr ⟨a, z, (congrFun heq z).trans hfz⟩
    · intro hy
      obtain ⟨a, z, rfl⟩ := mem_iUnion.mp hy
      exact ⟨z, (hproj a z).symm⟩

end DifferentialGeometry.Topology

end

end
end
-- ====== end DifferentialGeometry/Topology/Covering/SphereLifts.lean ======
