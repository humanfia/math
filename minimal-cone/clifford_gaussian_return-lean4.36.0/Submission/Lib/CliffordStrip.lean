-- Adapted from: here:o023
import Submission.Lib.CliffordStrip.Density
import Submission.Lib.CliffordStrip.Inverse

/-!
# Fixed strip coordinates for the angular equations

The graph at a small signed displacement is again smooth and odd. The
parameterization covers the new closed strip exactly, including the tip.
The height defect has strictly positive derivative with respect to the
displacement everywhere on the old closed strip.
-/
open Set Filter Submission.Lib.CliffordAngular.Angular
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStrip
open Submission.Lib.CliffordAngularCenter (defect)

theorem chart {G : Function2} (hg : Regular G) {K : Set Plane} (hk : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : Function2, Signed U → (∀ z ∉ K, U z = 0) →
      (∀ z ∈ K, ‖(U z, fderiv ℝ U z)‖ < δ) →
      Good G U ∧ Signed (graph G U) ∧ BijOn (move G U) (strip G) (strip (graph G U)) ∧
      ∀ l : ℝ, (∀ y ∈ strip (graph G U), defect l (graph G U) y = 0) ↔
        ∀ z ∈ strict G, defect l (graph G U) (move G U z) = 0 := by
  obtain ⟨δ,hδ,ha⟩ := good_radius hg.smooth hk
  refine ⟨δ,hδ,fun U hu ho hc => ?_⟩
  have he := ha U hu.smooth ho hc
  have hf := he.signed hg.toSigned hu
  have hb := he.bijective hg.smooth hu.smooth
  have hd := he.domain hg.smooth hu.smooth
  have hi : BijOn (move G U) (strip G) (strip (graph G U)) := by
    refine ⟨fun z hz => (hd z).2 hz,hb.1.injOn,fun y hy => ?_⟩
    obtain ⟨z,rfl⟩ := hb.2 y
    exact ⟨z,(hd z).1 hy,rfl⟩
  refine ⟨he,hf,hi,fun l => ⟨fun h z hz => h _ (hi.mapsTo (strict_subset _ hz)),?_⟩⟩
  intro h y hy
  obtain ⟨z,hz,rfl⟩ := hi.surjOn hy
  have hc' := (Submission.Lib.CliffordAngularCenter.defect_smooth hf.smooth l).continuous.comp
    (smooth_move hg.smooth hu.smooth).continuous
  exact closure_minimal (fun x hx => h x hx) (isClosed_eq hc' (continuous_const (y := 0)))
    (hg.dense.symm ▸ hz : z ∈ closure (strict G))

end Submission.Lib.CliffordStrip
