import Submission.Obl.Piccirillo__traceOfKirbyReductions.LinkConvolution
import Submission.Lib.MarkedHandles

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Filter Function Metric LeanEval.KnotTheory
open Submission.Lib.MarkedHandles Submission.Lib.ProjectedCurveSmoothing
open Submission.Obl.Piccirillo__projectVertexStep
open scoped Topology unitInterval NNReal ContDiff

noncomputable section

/-- A straight interpolation of closed curves through projected embeddings
extends from its image to an ambient topological endpoint. The variation of
the clock may have corners. -/
theorem projected_blend_isotopy {f g : ℝ → R3}
    (fc : Continuous f) (gc : Continuous g) (fp : Periodic f period) (gp : Periodic g period)
    (lip : LocallyLipschitz (g-f)) (inj : ∀ t : I, InjOn (blend t f g) (Ico 0 period))
    (lower : ∀ (t : I) a, a ∈ Ico 0 period → ∃ r > 0, ∃ m > 0, ∃ L,
      ProjectionBound (blend t f g) (ball a r) L m) :
    Set.UnorientedTopAmbIsotopic (range f) (range g) := by
  obtain ⟨Φ,action⟩ := projected_link_blend_isotopy (ι := Unit)
    (f := fun _ => f) (g := fun _ => g) (fun _ => fc) (fun _ => gc) (fun _ => fp) (fun _ => gp)
    (fun _ => lip) (fun t _ => inj t) (fun t _ => lower t) (fun _ _ _ h => (h (Subsingleton.elim ..)).elim)
  exact ⟨Φ,(range_comp (Φ.H 1) f).symm.trans (congrArg range (funext (action ())))⟩

/-- The centered convolution of any regular projected clock represents the
very same topological knot for every sufficiently small kernel. -/
theorem representative_of_small_convolution {f : ℝ → R3} (hf : RegularParameter f) :
    ∃ r > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ r →
      Set.UnorientedTopAmbIsotopic (range (mollify φ f)) (range f) := by
  obtain ⟨r,hr,h⟩ := link_isotopy_to_convolution (fun _ : Unit => f) (fun _ => hf)
    (fun _ _ ne => (ne (Subsingleton.elim ..)).elim)
  refine ⟨r,hr,fun φ small => ?_⟩
  obtain ⟨Φ,act⟩ := h φ small
  have eq : (Φ.H 1) '' range f = range (mollify φ f) :=
    (range_comp (Φ.H 1) f).symm.trans (congrArg range (funext (act ())))
  refine ⟨invIsotopy Φ,?_⟩
  change Φ.Hinv 1 '' range (mollify φ f) = range f
  rw [← eq,Set.image_image]
  simp [Φ.inv_left]

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
