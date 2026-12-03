import Submission.Obl.hs304_attached_high_disks_relative_compression.Attachment
import Submission.Obl.hs304_attached_high_disks_relative_compression.Topology

noncomputable section

namespace Submission.Obl.hs304_attached_high_disks_relative_compression

open CategoryTheory CategoryTheory.Limits Topology Set Metric

variable {X Y : TopCat.{0}} {f : C(X, Y)} {m : ℕ}
  (c : HomotopicalAlgebra.AttachCells.{0}
    (fun d : {d : ℕ // m ≤ d} => TopCat.diskBoundaryInclusion.{0} d.val) (TopCat.ofHom f))

/-- Euclidean characteristic map of a cell. -/
def rawCell (i : c.ι) : C(ClosedDisk (c.π i).val, Y) :=
  (c.cell i).hom.comp ⟨ULift.up, continuous_uliftUp⟩

/-- The attaching locus in the disjoint union of all disks. -/
theorem range_sigmaInclusion :
    Set.range (sigmaInclusion c) =
      {p : Σ i, TopCat.disk (c.π i).val | ‖p.2.down.val‖ = 1} := by
  ext ⟨i, ⟨z, hz⟩⟩
  constructor
  · rintro ⟨⟨j, ⟨w, hw⟩⟩, h⟩
    cases h
    exact mem_sphere_zero_iff_norm.mp hw
  · intro h
    exact ⟨⟨i, ⟨z, mem_sphere_zero_iff_norm.mpr h⟩⟩, rfl⟩

/-- The attaching locus is closed in the coproduct. -/
theorem isClosed_range_sigmaInclusion : IsClosed (Set.range (sigmaInclusion c)) := by
  rw [range_sigmaInclusion c]
  apply isClosed_sigma_iff.mpr
  intro i
  exact isClosed_eq (continuous_subtype_val.comp continuous_uliftDown).norm continuous_const

/-- The boundary of each characteristic disk lies in the old space. -/
theorem rawCell_boundary (i : c.ι) (z : ClosedDisk (c.π i).val)
    (hz : ‖(z : CellSpace (c.π i).val)‖ = 1) : rawCell c i z ∈ Set.range f := by
  let b : TopCat.diskBoundary (c.π i).val :=
    ⟨⟨z.val, mem_sphere_zero_iff_norm.mpr hz⟩⟩
  have hcomm : TopCat.diskBoundaryInclusion (c.π i).val ≫ c.cell i =
      c.cofan₁.inj i ≫ c.g₁ ≫ TopCat.ofHom f := by
    rw [HomotopicalAlgebra.AttachCells.cell_def, ← Category.assoc, ← c.hm,
      Category.assoc, ← c.isPushout.w]
  refine ⟨c.g₁ (c.cofan₁.inj i b), ?_⟩
  exact (ConcreteCategory.congr_hom hcomm b).symm

/-- The final closed-set criterion using ordinary Euclidean characteristic disks. -/
theorem rawCell_closed_iff (F : Set Y) :
    IsClosed F ↔ IsClosed (f ⁻¹' F) ∧ ∀ i, IsClosed (rawCell c i ⁻¹' F) := by
  refine (isClosed_iff_pushout (sigma_isPushout c) F).trans ?_
  apply and_congr_right
  intro _
  rw [isClosed_sigma_iff]
  apply forall_congr'
  intro i
  have heq : Sigma.mk i ⁻¹' (sigmaCell c ⁻¹' F) = (c.cell i) ⁻¹' F := by
    ext z
    exact iff_of_eq (congrArg (fun y => y ∈ F) (sigmaCell_mk c i z))
  rw [heq]
  exact (Homeomorph.ulift.symm : ClosedDisk (c.π i).val ≃ₜ TopCat.disk (c.π i).val).isClosed_preimage.symm

/-- The sum of all open-disk inclusions, into the coproduct of closed disks. -/
def rawInteriorSigma (p : Σ i, OpenDisk (c.π i).val) : Σ i, TopCat.disk (c.π i).val :=
  ⟨p.1, ⟨openDiskInclusion _ p.2⟩⟩

theorem rawInteriorSigma_not_mem (p : Σ i, OpenDisk (c.π i).val) :
    rawInteriorSigma c p ∉ Set.range (sigmaInclusion c) := by
  rw [range_sigmaInclusion c]
  exact (mem_ball_zero_iff.mp p.2.property).ne

theorem rawInteriorSigma_injective : Function.Injective (rawInteriorSigma c) := by
  rintro ⟨i, ⟨z, hz⟩⟩ ⟨j, ⟨w, hw⟩⟩ h
  have hij := congrArg Sigma.fst h
  change i = j at hij
  subst j
  have hzw : z = w := by
    have h' := (Sigma.mk.inj_iff.mp h).2
    exact congrArg (fun v : TopCat.disk (c.π i).val => v.down.val) (eq_of_heq h')
  subst w
  rfl

/-- All open characteristic maps together are injective. -/
theorem rawInterior_injective : Function.Injective
    (fun p : Σ i, OpenDisk (c.π i).val => rawCell c p.1 (openDiskInclusion _ p.2)) := by
  intro p q hpq
  apply rawInteriorSigma_injective c
  have hinj := (pushout_off_isOpenEmbedding (sigma_isPushout c)
    (isClosed_range_sigmaInclusion c)).injective
  have heq :
      (⟨rawInteriorSigma c p, rawInteriorSigma_not_mem c p⟩ :
        ↥(Set.range (sigmaInclusion c))ᶜ) =
      ⟨rawInteriorSigma c q, rawInteriorSigma_not_mem c q⟩ := by
    apply hinj
    change sigmaCell c (rawInteriorSigma c p) = sigmaCell c (rawInteriorSigma c q)
    exact (sigmaCell_mk c p.1 _).trans (hpq.trans (sigmaCell_mk c q.1 _).symm)
  exact congrArg Subtype.val heq

/-- Each open cell misses the old space. -/
theorem rawInterior_ne_base (i : c.ι) (z : OpenDisk (c.π i).val) (x : X) :
    rawCell c i (openDiskInclusion _ z) ≠ f x := by
  have h := pushout_off_ne_old (sigma_isPushout c) (rawInteriorSigma c ⟨i, z⟩)
    (rawInteriorSigma_not_mem c ⟨i, z⟩) x
  intro heq
  exact h ((sigmaCell_mk c i _).trans heq)

/-- The old space and the attached open disks cover the target. -/
theorem rawInterior_cover (y : Y) : (∃ x, f x = y) ∨
    ∃ (i : c.ι) (z : OpenDisk (c.π i).val), rawCell c i (openDiskInclusion _ z) = y := by
  obtain h | ⟨⟨i, ⟨z, hz⟩⟩, hy⟩ := pushout_cover (sigma_isPushout c) y
  · exact Or.inl h
  · by_cases hnorm : ‖z‖ = 1
    · have hb := rawCell_boundary c i ⟨z, hz⟩ hnorm
      have heq : rawCell c i ⟨z, hz⟩ = y := (sigmaCell_mk c i _).symm.trans hy
      rw [heq] at hb
      exact Or.inl hb
    · right
      have hlt : ‖z‖ < 1 :=
        lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz) hnorm
      exact ⟨i, ⟨z, mem_ball_zero_iff.mpr hlt⟩, (sigmaCell_mk c i _).symm.trans hy⟩

/-- Recover the elementary disk-attachment presentation from the categorical witness. -/
def diskAttachmentOfAttachCells : DiskAttachment f where
  ι := c.ι
  dim i := (c.π i).val
  cell := rawCell c
  boundary_mem := rawCell_boundary c
  closed_iff := rawCell_closed_iff c
  interior_injective := rawInterior_injective c
  interior_ne_base := rawInterior_ne_base c
  cover := rawInterior_cover c

end Submission.Obl.hs304_attached_high_disks_relative_compression
