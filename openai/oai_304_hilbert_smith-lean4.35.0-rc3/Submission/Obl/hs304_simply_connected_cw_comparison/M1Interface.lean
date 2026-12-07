import Submission.Obl.hs304_simply_connected_cw_comparison.M1Cells
import Submission.Obl.hs304_simply_connected_cw_comparison.Interface

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits Metric Set Topology

namespace Submission.Obl.hs304_simply_connected_cw_comparison.M1

def skeleton (Y : TopCat.{0}) (n : ℕ) : Set (model Y) :=
  range (colimit.ι (stages Y) n)

theorem skeleton_mono (Y : TopCat.{0}) (n : ℕ) : skeleton Y n ⊆ skeleton Y (n + 1) := by
  rintro x ⟨a, rfl⟩
  exact ⟨inclusion n (stage Y n) a, ConcreteCategory.congr_hom (inclusion_colimit Y n) a⟩

theorem skeleton_isClosed (Y : TopCat.{0}) (n : ℕ) : IsClosed (skeleton Y n) :=
  (stageInclusion_isClosedEmbedding Y n).isClosed_range

theorem model_lifting (Y : TopCat.{0}) (n : ℕ) (u : C(Boundary n, model Y))
    (hu : ∀ a, u a ∈ skeleton Y n) (v : C(Disk n, Y))
    (hcompat : ∀ a : Boundary n, evaluation Y (u a) = v (boundaryInclusion n a)) :
    ∃ w : C(Disk n, model Y), (∀ a, w a ∈ skeleton Y (n + 1)) ∧
      (∀ a : Boundary n, w (boundaryInclusion n a) = u a) ∧
        ∀ a, evaluation Y (w a) = v a := by
  let e := (stageInclusion_isClosedEmbedding Y n).isEmbedding.toHomeomorph
  let u' : C(Boundary n, (stage Y n).space) :=
    (⟨e.symm, e.symm.continuous⟩ : C(range (colimit.ι (stages Y) n), (stage Y n).space)).comp
      ⟨fun a ↦ ⟨u a, hu a⟩, u.continuous.subtype_mk _⟩
  have hu' (a : Boundary n) : colimit.ι (stages Y) n (u' a) = u a :=
    congrArg Subtype.val (e.apply_symm_apply ⟨u a, hu a⟩)
  have hcomm : (stage Y n).map.hom.comp u' = v.comp (boundaryInclusion n) := by
    ext a
    exact ((ConcreteCategory.congr_hom (inclusion_evaluation Y n) (u' a)).symm.trans
      (congrArg (evaluation Y) (hu' a))).trans (hcompat a)
  obtain ⟨l, hlmap, hlbd⟩ := nextStage_lifting n (stage Y n) u' v hcomm
  refine ⟨(colimit.ι (stages Y) (n + 1)).hom.comp l, fun a ↦ ⟨l a, rfl⟩, ?_, ?_⟩
  · intro a
    change colimit.ι (stages Y) (n + 1) (l (boundaryInclusion n a)) = u a
    rw [show l (boundaryInclusion n a) = inclusion n (stage Y n) (u' a) from
      ContinuousMap.congr_fun hlbd a]
    exact (ConcreteCategory.congr_hom (inclusion_colimit Y n) (u' a)).trans (hu' a)
  · intro a
    exact (ConcreteCategory.congr_hom (inclusion_evaluation Y (n + 1)) (l a)).trans
      (ContinuousMap.congr_fun hlmap a)

theorem cellularModel_of_approx (Y : TopCat.{0})
    (happrox : ∀ (k : ℕ) (g : C(Disk k, model Y)),
      (∀ a : Boundary k, g (boundaryInclusion k a) ∈ skeleton Y k) →
        ∃ g' : C(Disk k, model Y), (∀ a, g' a ∈ skeleton Y (k + 1)) ∧
          Nonempty (g.HomotopyRel g' {a | g a ∈ skeleton Y (k + 1)})) :
    CellularModel (evaluation Y).hom (skeleton Y) where
  skel_mono := skeleton_mono Y
  lift := model_lifting Y
  approx := happrox

end Submission.Obl.hs304_simply_connected_cw_comparison.M1
