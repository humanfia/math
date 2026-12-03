import Submission.Obl.hs304_high_class_disk_attachment.PushoutSeparation
import Submission.Obl.hs304_high_class_disk_attachment.Disks

/-! The coproduct-and-pushout construction of a simultaneous disk attachment. -/

namespace Submission.Obl.hs304_high_class_disk_attachment

open CategoryTheory CategoryTheory.Limits Topology

noncomputable section

/-- Attach any small family of disks to a T1 space. -/
theorem exists_attachDisks_categorical (X : TopCat.{0}) [T1Space X] (m : ℕ) {ι : Type}
    (π : ι → {d : ℕ // m ≤ d}) (φ : ∀ e, C(TopCat.diskBoundary.{0} (π e).val, X)) :
    ∃ (Y : TopCat.{0}) (f : C(X, Y)) (Φ : ∀ e, C(TopCat.disk.{0} (π e).val, Y)),
      T1Space Y ∧ IsClosedEmbedding f ∧
      Nonempty (HomotopicalAlgebra.AttachCells.{0}
        (fun d : {d : ℕ // m ≤ d} => TopCat.diskBoundaryInclusion.{0} d.val) (TopCat.ofHom f)) ∧
      ∀ e (p : TopCat.diskBoundary.{0} (π e).val),
        Φ e (TopCat.diskBoundaryInclusion (π e).val p) = f (φ e p) := by
  let A : ι → TopCat.{0} := fun e => TopCat.diskBoundary (π e).val
  let B : ι → TopCat.{0} := fun e => TopCat.disk (π e).val
  let F : TopCat.of (Σ e, A e) ⟶ X := TopCat.ofHom
    ⟨fun p => φ p.1 p.2, continuous_sigma_iff.mpr (fun e => (φ e).continuous)⟩
  let M : TopCat.of (Σ e, A e) ⟶ TopCat.of (Σ e, B e) := TopCat.ofHom
    ⟨Sigma.map id (fun e => TopCat.diskBoundaryInclusion (π e).val),
      continuous_sigma_map.mpr (fun e => (TopCat.diskBoundaryInclusion (π e).val).hom.continuous)⟩
  have hM : IsClosedEmbedding M :=
    sigmaMap_isClosedEmbedding _ (fun e => diskBoundaryInclusion_isClosedEmbedding (π e).val)
  have hP : IsPushout F M (pushout.inl F M) (pushout.inr F M) := .of_hasPushout F M
  let : ∀ e, T2Space (B e) := fun e => disk_t2Space (π e).val
  have hY : T1Space (pushout F M : TopCat.{0}) := pushout_t1Space hP hM
  refine ⟨pushout F M, (pushout.inl F M).hom,
    (fun e => (TopCat.sigmaι B e ≫ pushout.inr F M).hom), hY,
    pushout_isClosedEmbedding hP hM, ?_, ?_⟩
  · exact ⟨{
      ι := ι
      π := π
      cofan₁ := TopCat.sigmaCofan A
      cofan₂ := TopCat.sigmaCofan B
      isColimit₁ := TopCat.sigmaCofanIsColimit A
      isColimit₂ := TopCat.sigmaCofanIsColimit B
      m := M
      hm e := by ext z; rfl
      g₁ := F
      g₂ := pushout.inr F M
      isPushout := hP
    }⟩
  · intro e p
    exact (ConcreteCategory.congr_hom hP.w ⟨e, p⟩).symm

end

end Submission.Obl.hs304_high_class_disk_attachment
