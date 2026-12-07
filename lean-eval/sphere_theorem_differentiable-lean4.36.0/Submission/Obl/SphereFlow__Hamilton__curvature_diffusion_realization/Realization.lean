import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.FrameRealization
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.BundleTransport
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.PointwiseRealization

open Set Bundle Filter
open scoped Topology ContDiff Manifold
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [CompactSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hg : MetricTests g S) (hD : ConnectionTests g D S)
    (hflow : RicciTests g D S)
    (b : ℝ) (hb : 0 ≤ b) (hsubset : Icc 0 b ⊆ S)
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hR : RepresentsCurvature D S R)
    (h₀ : ∀ x (v w : TangentSpace I x), inner ℝ v w = (g 0).inner x v w)

/-- The transported frame is a continuous tuple in the tangent bundle. -/
theorem movingVectors_continuous (i : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p : ℝ × frameSet (I := I) (M := M) (ι := Fin (Module.finrank ℝ E)) =>
      @TotalSpace.mk' M (TangentSpace I) E p.2.val.1
        (movingVectors (E := E) g S hS hg b hb hsubset p.1 p.2 i)) (Icc 0 b ×ˢ univ) := by
  have hc : Continuous (fun p : ℝ × frameSet (I := I) (M := M)
      (ι := Fin (Module.finrank ℝ E)) =>
      (p.1, @TotalSpace.mk' M (TangentSpace I) E p.2.val.1
        (initialVectors (E := E) p.2 i))) :=
    continuous_fst.prodMk
      ((initialVectors_continuous (E := E) (I := I) (M := M) i).comp continuous_snd)
  have h := (bundleTransport_continuous g S hS hg b hb hsubset).comp hc.continuousOn
    (show MapsTo (fun p : ℝ × frameSet (I := I) (M := M) (ι := Fin (Module.finrank ℝ E)) =>
      (p.1, @TotalSpace.mk' M (TangentSpace I) E p.2.val.1 (initialVectors (E := E) p.2 i)))
      (Icc 0 b ×ˢ univ) (Icc 0 b ×ˢ univ) from fun p hp => ⟨hp.1, trivial⟩)
  exact h

include hD hR in
/-- Joint continuity of the realized curvature, including both interval endpoints. -/
theorem realizedCurvature_continuous :
    ContinuousOn (fun p : ℝ × frameSet (I := I) (M := M) (ι := Fin (Module.finrank ℝ E)) =>
      realizedCurvature g S hS hg b hb hsubset R p.1 p.2) (Icc 0 b ×ˢ univ) := by
  exact intrinsicArray_continuous g D S hS hg hD R hR (Icc 0 b) hsubset
    (fun z => z.val.1) continuous_subtype_val.fst
    (fun p => movingVectors (E := E) g S hS hg b hb hsubset p.1 p.2)
    (movingVectors_continuous g S hS hg b hb hsubset)

include hD hflow hR h₀ in
/-- A single transported-frame value has an evolution and a diffusion term that
is nonpositive for every supporting functional of the whole compact realization. -/
theorem realizedCurvature_pointwise (s : ℝ) (hs : s ∈ Icc 0 b) (hsS : S ∈ 𝓝 s)
    (z : frameSet (I := I) (M := M) (ι := Fin (Module.finrank ℝ E))) :
    ∃ A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ,
      HasDerivWithinAt (fun r => realizedCurvature g S hS hg b hb hsubset R r z)
        (A + reaction (realizedCurvature g S hS hg b hb hsubset R s z)) (Icc 0 b) s ∧
      ∀ L : (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] ℝ,
        (∀ w, L (realizedCurvature g S hS hg b hb hsubset R s w) ≤
          L (realizedCurvature g S hS hg b hb hsubset R s z)) → L A ≤ 0 := by
  choose V hEq hV using fun i => timeTransport_extension g S hS hg b hb hsubset z.val.1
    (initialVectors (E := E) z i)
  have hvalues (r : ℝ) (hr : r ∈ Icc 0 b) : (fun i => V i r) =
      movingVectors (E := E) g S hS hg b hb hsubset r z := funext fun i => hEq i hr
  have horth : ∀ i j, (g s).inner z.val.1 (V i s) (V j s) = if i = j then 1 else 0 := by
    intro i j
    have hi := congrFun (hvalues s hs) i
    have hj := congrFun (hvalues s hs) j
    rw [hi, hj]
    exact movingVectors_orthonormal g S hS hg b hb hsubset h₀ hs z i j
  have hc (r : ℝ) (hr : r ∈ Icc 0 b) :
      intrinsicArray (metricAt (g r) z.val.1) (R r z.val.1) (fun i => V i r) =
        realizedCurvature g S hS hg b hb hsubset R r z := by
    rw [hvalues r hr]
    rfl
  obtain ⟨A, hd, hA⟩ := pointwise_realization g D S hS hg hD hflow R hR s hsS z.val.1
    (fun r i => V i r) (fun i => hV i s hs) horth
  refine ⟨A, ?_, ?_⟩
  · rw [hc s hs] at hd
    exact hd.hasDerivWithinAt.congr_of_mem (fun r hr => (hc r hr).symm) hs
  · intro L hL
    apply hA L
    intro q W hW
    obtain ⟨w, hwq, hwW⟩ := movingVectors_surjective g S hS hg b hb hsubset h₀ hs q W hW
    have hw : realizedCurvature g S hS hg b hb hsubset R s w =
        intrinsicArray (metricAt (g s) q) (R s q) W := by
      dsimp only [realizedCurvature]
      rw [funext hwW, hwq]
    rw [hc s hs, ← hw]
    exact hL w

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
