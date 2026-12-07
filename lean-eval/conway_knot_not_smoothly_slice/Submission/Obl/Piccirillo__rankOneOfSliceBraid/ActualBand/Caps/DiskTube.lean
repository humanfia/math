-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Caps/DiskTube.lean.
-- Adapted from o108/x0322, DiskTube.lean at ec54978.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Caps.DiskBoundary
import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.Normal
import Submission.Lib.TraceGluing

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps

open Function Set Filter Topology LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants
  (normalExtension normalExtension_regular normalExtension_smooth)
open scoped ContDiff

noncomputable section

/-- A single normal coordinate system around an arbitrary compact part of an
embedded parametrized sheet. The compact set can have corners. -/
theorem tube_of_compact_sheet {F : Plane → R3} (smooth : ContDiff ℝ ∞ F)
    {K : Set Plane} (ck : IsCompact K) (inj : InjOn F K)
    (regular : ∀ x ∈ K, Injective (fderiv ℝ F x)) :
    ∃ e : OpenPartialHomeomorph (Plane × ℝ) R3,
      (e : Plane × ℝ → R3) = normalExtension F ∧ K ×ˢ {0} ⊆ e.source := by
  let f := normalExtension F
  let D := K ×ˢ ({0} : Set ℝ)
  have cs : ContDiff ℝ ∞ f := normalExtension_smooth smooth
  have zero (x : Plane) : f (x,0) = F x := by simp [f,normalExtension]
  have hi : InjOn f D := by
    rintro ⟨x,t⟩ ⟨hx,rfl⟩ ⟨y,s⟩ ⟨hy,rfl⟩ eq
    exact Prod.ext (inj hx hy ((zero x).symm.trans (eq.trans (zero y)))) rfl
  let R := {p | Injective (fderiv ℝ f p)}
  have sub : D ⊆ R := by
    rintro ⟨x,u⟩ ⟨hx,rfl⟩
    exact (normalExtension_regular smooth (regular x hx)).inj
  have op : IsOpen R := ContinuousLinearMap.isOpen_injective.preimage (cs.continuous_fderiv (by decide))
  have loc : IsLocalHomeomorphOn f R := by
    intro p hp
    have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ f p).toLinearMap) (by simp [R3,Module.finrank_prod])).mp hp
    let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ f p)
      (LinearMap.ker_eq_bot.mpr hp) (LinearMap.range_eq_top.mpr surj)
    have hd : HasFDerivAt f (L : (Plane × ℝ) →L[ℝ] R3) p :=
      (cs.differentiable (by decide) p).hasFDerivAt
    exact ⟨cs.contDiffAt.toOpenPartialHomeomorph f hd (by decide),
      cs.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by decide),rfl⟩
  obtain ⟨W,oW,dW,iW⟩ := hi.exists_isOpen_superset (ck.prod isCompact_singleton)
    (fun p _ => cs.continuous.continuousAt) (by
      intro p hp
      obtain ⟨e,he,eq⟩ := loc p (sub hp)
      exact ⟨e.source,e.open_source.mem_nhds he,eq ▸ e.injOn⟩)
  let U := W ∩ R
  have oU : IsOpen U := oW.inter op
  have iU : InjOn f U := iW.mono inter_subset_left
  have hm : IsOpenMap (U.domRestrict f) := by
    apply IsOpenMap.of_nhds_le
    rintro ⟨p,hp⟩
    change 𝓝 (f p) ≤ map (f ∘ Subtype.val) (𝓝 (⟨p,hp⟩ : U))
    rw [← map_map, oU.isOpenEmbedding_subtypeVal.map_nhds_eq, loc.map_nhds_eq hp.2]
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (iU.toPartialEquiv f U)
    cs.continuous.continuousOn hm oU,rfl,fun p hp => ⟨dW hp,sub hp⟩⟩

theorem lower_normal_chart {d : ℕ} (B : Presentation d) :
    ∃ e : OpenPartialHomeomorph (Plane × ℝ) R3, (∀ p, e (p,0) = B.spatial p) ∧
      diskPart d B.band ×ˢ {0} ⊆ e.source := by
  have ck (i : Fin B.disks) : IsCompact (diskSet B i) := by
    let _ : CompactSpace ↥disk2 := isCompact_iff_compactSpace.mp Lib.SliceHandle.disk2_compact
    exact isCompact_range (B.disk i).continuous
  have cp : IsCompact (diskPart d B.band) := diskSet_cover B ▸ isCompact_iUnion ck
  have inj : InjOn B.spatial (diskPart d B.band) := by
    rw [← B.diskCover]
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ eq
    exact congrArg (fun u : Fin B.disks × ↥disk2 => B.disk u.1 u.2) (B.embeddedDisks eq)
  obtain ⟨e,eq,sub⟩ := tube_of_compact_sheet B.smooth cp inj
    (fun p hp => B.immersion p hp.1)
  exact ⟨e,fun p => by rw [eq]; simp [normalExtension],sub⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps
