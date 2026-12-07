import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.CurveGermLift
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.CurveGermSeparation

open Set Filter Function Topology Metric
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- The open surface covered by a sequence of analytic pair images. -/
noncomputable def pairSurface (P : ℕ → SimpleAnalyticPair) :
    TopologicalSpace.Opens PowerCurveGerm :=
  ⟨⋃ n, (P n).lift '' (P n).domain,
    isOpen_iUnion fun n => (P n).isOpen_image_lift (P n).open_domain subset_rfl⟩

noncomputable def pairSurfaceCover (P : ℕ → SimpleAnalyticPair)
    (t : Σ n : ℕ, (P n).domain) : pairSurface P :=
  ⟨(P t.1).lift t.2, mem_iUnion.mpr ⟨t.1, ⟨t.2, t.2.property, rfl⟩⟩⟩

theorem pairSurfaceCover_surjective (P : ℕ → SimpleAnalyticPair) :
    Surjective (pairSurfaceCover P) := by
  rintro ⟨g, hg⟩
  obtain ⟨n, t, ht, he⟩ := mem_iUnion.mp hg
  exact ⟨⟨n, ⟨t, ht⟩⟩, Subtype.ext he⟩

theorem pairSurfaceCover_continuous (P : ℕ → SimpleAnalyticPair) :
    Continuous (pairSurfaceCover P) := by
  apply Continuous.subtype_mk
  apply continuous_sigma
  intro n
  exact continuousOn_iff_continuous_domRestrict.mp (P n).continuousOn_lift

theorem pairSurfaceCover_isOpenMap (P : ℕ → SimpleAnalyticPair) :
    IsOpenMap (pairSurfaceCover P) := by
  apply IsOpenMap.subtype_mk
  intro W hW
  have he : (fun t : Σ n : ℕ, (P n).domain => (P t.1).lift t.2) '' W =
      ⋃ n, (P n).lift '' (((↑) : (P n).domain → ℂ) ''
        ((fun t : (P n).domain => Sigma.mk n t) ⁻¹' W)) := by
    ext g
    constructor
    · rintro ⟨⟨n, t⟩, ht, rfl⟩
      exact mem_iUnion.mpr ⟨n, ⟨t, ⟨t, ht, rfl⟩, rfl⟩⟩
    · intro hg
      obtain ⟨n, t, ⟨w, hw, rfl⟩, he⟩ := mem_iUnion.mp hg
      exact ⟨⟨n, w⟩, hw, he⟩
  rw [he]
  apply isOpen_iUnion
  intro n
  apply (P n).isOpen_image_lift
  · exact (P n).open_domain.isOpenMap_subtype_val _ ((isOpen_sigma_iff.mp hW) n)
  · rintro t ⟨w, hw, rfl⟩
    exact w.property

scoped instance pairSurface_secondCountable (P : ℕ → SimpleAnalyticPair) :
    SecondCountableTopology (pairSurface P) :=
  (show IsOpenQuotientMap (pairSurfaceCover P) from
    ⟨pairSurfaceCover_surjective P, pairSurfaceCover_continuous P,
      pairSurfaceCover_isOpenMap P⟩).secondCountableTopology

/-- If the pieces share a point and are connected, their surface is connected. -/
theorem pairSurface_isConnected (P : ℕ → SimpleAnalyticPair)
    (hP : ∀ n, IsConnected (P n).domain)
    {g : PowerCurveGerm} (hg : ∀ n, g ∈ (P n).lift '' (P n).domain) :
    IsConnected (pairSurface P : Set PowerCurveGerm) := by
  refine ⟨⟨g, mem_iUnion.mpr ⟨0, hg 0⟩⟩, ?_⟩
  exact isPreconnected_iUnion ⟨g, mem_iInter.mpr hg⟩
    (fun n => ((P n).isConnected_image_lift (hP n)).isPreconnected)

/-- The inclusion into the ambient germ surface gives the expected surface
structures on every analytic pair union. -/
theorem pairSurface_manifold (P : ℕ → SimpleAnalyticPair) :
    IsManifold 𝓘(ℂ) ω (pairSurface P) := inferInstance

theorem pairSurface_hausdorff (P : ℕ → SimpleAnalyticPair) :
    T2Space (pairSurface P) := inferInstance

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
