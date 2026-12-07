import Submission.Obl.hs304_prepare_signature_test.SmallAction
import Submission.Obl.hs304_concentrate_signature_test.Helpers

namespace Submission.Obl.hs304_prepare_signature_test

open Submission.Lib.HS304LocalInterfaces

noncomputable section

/-- Averaging after a scalar restriction produces a sphere test on the
quotient, homotopic after pullback to the original test. -/
theorem exists_averaged_test (havg : Averaging) (p d : ℕ) [Fact p.Prime]
    (X : Type) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X]
    [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X]
    (f : C(X, Sphere d)) :
    ∃ s : ℕ,
      let act : AddAction (PadicInt p) X := scaledAction ((p : PadicInt p) ^ s)
      ∃ a : C(Quotient (@AddAction.orbitRel (PadicInt p) X inferInstance act), Sphere d),
        (a.comp (@orbitMap (PadicInt p) X inferInstance inferInstance act)).Homotopic f := by
  let F : C(X, EuclideanSpace ℝ (Fin (d + 1))) :=
    ⟨fun x => (f x).val, continuous_subtype_val.comp f.continuous⟩
  obtain ⟨s, hs⟩ := exists_small_padic_scale p X _ F (1 / 2) (by norm_num)
  have hcont := continuousVAdd_scaledAction (X := X) ((p : PadicInt p) ^ s)
  let act : AddAction (PadicInt p) X := scaledAction ((p : PadicInt p) ^ s)
  letI : AddAction (PadicInt p) X := act
  letI : ContinuousVAdd (PadicInt p) X := hcont
  obtain ⟨g, hg, ⟨H⟩⟩ := havg (PadicInt p) X d f hs
  let a := Submission.Obl.hs304_concentrate_signature_test.descend g hg
  have heq : a.comp (orbitMap (PadicInt p) X) = g := by
    ext x
    rfl
  refine ⟨s, a, ?_⟩
  rw [heq]
  exact ⟨H.toHomotopy.symm⟩

end

end Submission.Obl.hs304_prepare_signature_test
