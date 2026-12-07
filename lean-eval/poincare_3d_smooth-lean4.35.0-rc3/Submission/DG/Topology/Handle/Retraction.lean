-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Handle/Duality.lean, DifferentialGeometry/Topology/Handle/Retraction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Constructions
import Submission.DG.Topology.Handle.Defs
import Submission.DG.Topology.Homotopy.ClosedCell

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Handle/Duality.lean ======
section


namespace DifferentialGeometry.Topology.Handle

def swap (k l : ℕ) : StandardHandle k l ≃ₜ StandardHandle l k :=
  Homeomorph.prodComm (X := ClosedCell k) (Y := ClosedCell l)

@[simp]
theorem swap_apply {k l : ℕ} (p : StandardHandle k l) : swap k l p = (p.2, p.1) := by
  simp [swap, Prod.swap]

theorem swap_swap {k l : ℕ} (p : StandardHandle k l) : swap l k (swap k l p) = p := by
  simp [swap]

@[simp]
theorem swap_symm {k l : ℕ} : (swap k l).symm = swap l k := by
  simp [swap]

theorem swap_attachingRegion (k l : ℕ) : swap k l '' attachingRegion k l = beltRegion l k := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [swap, attachingRegion, beltRegion] using hq
  · intro hp
    refine ⟨Prod.swap p, ?_, ?_⟩
    · simpa [swap, attachingRegion, beltRegion] using hp
    · simp [swap]

theorem swap_beltRegion (k l : ℕ) : swap k l '' beltRegion k l = attachingRegion l k := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [swap, beltRegion, attachingRegion] using hq
  · intro hp
    refine ⟨Prod.swap p, ?_, ?_⟩
    · simpa [swap, beltRegion, attachingRegion] using hp
    · simp [swap]

theorem swap_corner (k l : ℕ) : swap k l '' corner k l = corner l k := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [swap, corner] using And.intro hq.2 hq.1
  · intro hp
    refine ⟨Prod.swap p, ?_, ?_⟩
    · simpa [swap, corner] using And.intro hp.2 hp.1
    · simp [swap]

theorem swap_coreDisk (k l : ℕ) : swap k l '' coreDisk k l = cocoreDisk l k := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [swap, coreDisk, cocoreDisk] using hq
  · intro hp
    refine ⟨Prod.swap p, ?_, ?_⟩
    · simpa [swap, coreDisk, cocoreDisk] using hp
    · simp [swap]

theorem swap_cocoreDisk (k l : ℕ) : swap k l '' cocoreDisk k l = coreDisk l k := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [swap, cocoreDisk, coreDisk] using hq
  · intro hp
    refine ⟨Prod.swap p, ?_, ?_⟩
    · simpa [swap, cocoreDisk, coreDisk] using hp
    · simp [swap]

theorem swap_attachingSphere (k l : ℕ) : swap k l '' attachingSphere k l = beltSphere l k := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [swap, attachingSphere, beltSphere] using And.intro hq.2 hq.1
  · intro hp
    refine ⟨Prod.swap p, ?_, ?_⟩
    · simpa [swap, attachingSphere, beltSphere] using And.intro hp.2 hp.1
    · simp [swap]

theorem swap_beltSphere (k l : ℕ) : swap k l '' beltSphere k l = attachingSphere l k := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [swap, beltSphere, attachingSphere] using And.intro hq.2 hq.1
  · intro hp
    refine ⟨Prod.swap p, ?_, ?_⟩
    · simpa [swap, beltSphere, attachingSphere] using And.intro hp.2 hp.1
    · simp [swap]

theorem swap_attachingInclusion {k l : ℕ} (a : AttachingRegion k l) :
    swap k l (attachingInclusion k l a) = beltInclusion l k (Prod.swap a) := by
  rcases a with ⟨a₁, a₂⟩
  simp [swap, attachingInclusion, beltInclusion]

theorem swap_beltInclusion {k l : ℕ} (a : BeltRegion k l) :
    swap k l (beltInclusion k l a) = attachingInclusion l k (Prod.swap a) := by
  rcases a with ⟨a₁, a₂⟩
  simp [swap, beltInclusion, attachingInclusion]

theorem swap_cornerInclusion {k l : ℕ} (a : Corner k l) :
    swap k l (cornerInclusion k l a) = cornerInclusion l k (Prod.swap a) := by
  rcases a with ⟨a₁, a₂⟩
  simp [swap, cornerInclusion]

theorem swap_coreDiskInclusion {k l : ℕ} (x : ClosedCell k) :
    swap k l (coreDiskInclusion k l x) = cocoreDiskInclusion l k x := by
  simp [swap, coreDiskInclusion, cocoreDiskInclusion]

theorem swap_cocoreDiskInclusion {k l : ℕ} (y : ClosedCell l) :
    swap k l (cocoreDiskInclusion k l y) = coreDiskInclusion l k y := by
  simp [swap, cocoreDiskInclusion, coreDiskInclusion]

theorem swap_attachingSphereInclusion {k l : ℕ} (x : CellBoundary k) :
    swap k l (attachingSphereInclusion k l x) = beltSphereInclusion l k x := by
  simp [swap, attachingSphereInclusion, beltSphereInclusion]

theorem swap_beltSphereInclusion {k l : ℕ} (y : CellBoundary l) :
    swap k l (beltSphereInclusion k l y) = attachingSphereInclusion l k y := by
  simp [swap, beltSphereInclusion, attachingSphereInclusion]

private theorem swap_not_mem_core_of_not_mem_cocore {k l : ℕ} {p : StandardHandle k l}
    (hp : p ∉ cocoreDisk k l) : swap k l p ∉ coreDisk l k := by
  intro h
  have hmem : p ∈ cocoreDisk k l := by
    have h' : swap k l p ∈ swap k l '' cocoreDisk k l := by
      rwa [swap_cocoreDisk k l]
    rcases h' with ⟨z, hz, hzswap⟩
    have hz' : z = p := by
      have hz'0 : swap l k (swap k l z) = swap l k (swap k l p) := congrArg (swap l k) hzswap
      simpa [swap_swap] using hz'0
    simpa [hz'] using hz
  exact hp hmem

private theorem swap_not_mem_cocore_of_not_mem_core {k l : ℕ} {p : StandardHandle k l}
    (hp : p ∉ coreDisk k l) : swap k l p ∉ cocoreDisk l k := by
  intro h
  have hmem : p ∈ coreDisk k l := by
    have h' : swap k l p ∈ swap k l '' coreDisk k l := by
      rwa [swap_coreDisk k l]
    rcases h' with ⟨z, hz, hzswap⟩
    have hz' : z = p := by
      have hz'0 : swap l k (swap k l z) = swap l k (swap k l p) := congrArg (swap l k) hzswap
      simpa [swap_swap] using hz'0
    simpa [hz'] using hz
  exact hp hmem

def swapCocoreComplement (k l : ℕ) :
    {p : StandardHandle k l // p ∉ cocoreDisk k l} ≃ₜ
      {p : StandardHandle l k // p ∉ coreDisk l k} where
  toFun := fun p => ⟨swap k l (p : StandardHandle k l), swap_not_mem_core_of_not_mem_cocore p.2⟩
  invFun := fun q => ⟨swap l k (q : StandardHandle l k),
    swap_not_mem_cocore_of_not_mem_core (k := l) (l := k) q.2⟩
  left_inv := by
    intro p
    apply Subtype.ext
    exact swap_swap (p : StandardHandle k l)
  right_inv := by
    intro q
    apply Subtype.ext
    exact swap_swap (q : StandardHandle l k)
  continuous_toFun := Continuous.subtype_mk
    (p := fun r : StandardHandle l k => r ∉ coreDisk l k)
    ((swap k l).continuous.comp continuous_subtype_val) (fun p => swap_not_mem_core_of_not_mem_cocore p.2)
  continuous_invFun := Continuous.subtype_mk
    (p := fun r : StandardHandle k l => r ∉ cocoreDisk k l)
    ((swap l k).continuous.comp continuous_subtype_val)
    (fun q => swap_not_mem_cocore_of_not_mem_core (k := l) (l := k) q.2)

def swapCoreComplement (k l : ℕ) :
    {p : StandardHandle k l // p ∉ coreDisk k l} ≃ₜ
      {p : StandardHandle l k // p ∉ cocoreDisk l k} where
  toFun := fun p => ⟨swap k l (p : StandardHandle k l), swap_not_mem_cocore_of_not_mem_core p.2⟩
  invFun := fun q => ⟨swap l k (q : StandardHandle l k),
    swap_not_mem_core_of_not_mem_cocore (k := l) (l := k) q.2⟩
  left_inv := by
    intro p
    apply Subtype.ext
    exact swap_swap (p : StandardHandle k l)
  right_inv := by
    intro q
    apply Subtype.ext
    exact swap_swap (q : StandardHandle l k)
  continuous_toFun := Continuous.subtype_mk
    (p := fun r : StandardHandle l k => r ∉ cocoreDisk l k)
    ((swap k l).continuous.comp continuous_subtype_val) (fun p => swap_not_mem_cocore_of_not_mem_core p.2)
  continuous_invFun := Continuous.subtype_mk
    (p := fun r : StandardHandle k l => r ∉ coreDisk k l)
    ((swap l k).continuous.comp continuous_subtype_val)
    (fun q => swap_not_mem_core_of_not_mem_cocore (k := l) (l := k) q.2)

def swapCoreCocoreComplement (k l : ℕ) :
    {p : StandardHandle k l // p ∉ coreDisk k l ∧ p ∉ cocoreDisk k l} ≃ₜ
      {p : StandardHandle l k // p ∉ coreDisk l k ∧ p ∉ cocoreDisk l k} where
  toFun := fun p => ⟨swap k l (p : StandardHandle k l),
    ⟨swap_not_mem_core_of_not_mem_cocore p.2.2, swap_not_mem_cocore_of_not_mem_core p.2.1⟩⟩
  invFun := fun q => ⟨swap l k (q : StandardHandle l k),
    ⟨swap_not_mem_core_of_not_mem_cocore (k := l) (l := k) q.2.2,
      swap_not_mem_cocore_of_not_mem_core (k := l) (l := k) q.2.1⟩⟩
  left_inv := by
    intro p
    apply Subtype.ext
    exact swap_swap (p : StandardHandle k l)
  right_inv := by
    intro q
    apply Subtype.ext
    exact swap_swap (q : StandardHandle l k)
  continuous_toFun := Continuous.subtype_mk
    (p := fun r : StandardHandle l k => r ∉ coreDisk l k ∧ r ∉ cocoreDisk l k)
    ((swap k l).continuous.comp continuous_subtype_val)
    (fun p => ⟨swap_not_mem_core_of_not_mem_cocore p.2.2, swap_not_mem_cocore_of_not_mem_core p.2.1⟩)
  continuous_invFun := Continuous.subtype_mk
    (p := fun r : StandardHandle k l => r ∉ coreDisk k l ∧ r ∉ cocoreDisk k l)
    ((swap l k).continuous.comp continuous_subtype_val)
    (fun q => ⟨swap_not_mem_core_of_not_mem_cocore (k := l) (l := k) q.2.2,
      swap_not_mem_cocore_of_not_mem_core (k := l) (l := k) q.2.1⟩)

@[simp]
theorem swapCocoreComplement_apply (k l : ℕ)
    (p : {p : StandardHandle k l // p ∉ cocoreDisk k l}) :
    (swapCocoreComplement k l p : StandardHandle l k) = swap k l (p : StandardHandle k l) := rfl

@[simp]
theorem swapCoreComplement_apply (k l : ℕ)
    (p : {p : StandardHandle k l // p ∉ coreDisk k l}) :
    (swapCoreComplement k l p : StandardHandle l k) = swap k l (p : StandardHandle k l) := rfl

@[simp]
theorem swapCoreCocoreComplement_apply (k l : ℕ)
    (p : {p : StandardHandle k l // p ∉ coreDisk k l ∧ p ∉ cocoreDisk k l}) :
    (swapCoreCocoreComplement k l p : StandardHandle l k) = swap k l (p : StandardHandle k l) := rfl

theorem swapCocoreComplement_symm (k l : ℕ) :
    (swapCocoreComplement k l).symm = swapCoreComplement l k := by
  apply Homeomorph.ext
  intro p
  apply Subtype.ext
  rfl

theorem swapCoreComplement_symm (k l : ℕ) :
    (swapCoreComplement k l).symm = swapCocoreComplement l k := by
  apply Homeomorph.ext
  intro p
  apply Subtype.ext
  rfl

theorem swapCoreCocoreComplement_symm (k l : ℕ) :
    (swapCoreCocoreComplement k l).symm = swapCoreCocoreComplement l k := by
  apply Homeomorph.ext
  intro p
  apply Subtype.ext
  rfl

theorem swap_attachingInclusion_attachingSphereInclusionAttachingRegion (k l : ℕ)
    (u : CellBoundary k) :
    swap k l (attachingInclusion k l (attachingSphereInclusionAttachingRegion k l u)) =
      beltInclusion l k (beltSphereInclusionBeltRegion l k u) := by
  rw [swap_attachingInclusion]
  simp [attachingSphereInclusionAttachingRegion, beltSphereInclusionBeltRegion]

theorem swap_beltInclusion_beltSphereInclusionBeltRegion (k l : ℕ) (v : CellBoundary l) :
    swap k l (beltInclusion k l (beltSphereInclusionBeltRegion k l v)) =
      attachingInclusion l k (attachingSphereInclusionAttachingRegion l k v) := by
  rw [swap_beltInclusion]
  simp [beltSphereInclusionBeltRegion, attachingSphereInclusionAttachingRegion]

end DifferentialGeometry.Topology.Handle
end
-- ====== end DifferentialGeometry/Topology/Handle/Duality.lean ======

-- ====== begin DifferentialGeometry/Topology/Handle/Retraction.lean ======
section


namespace DifferentialGeometry.Topology.Handle

open DifferentialGeometry.Topology.Homotopy
open ContinuousMap
open unitInterval

def coreRetract (k l : ℕ) : StrongDeformationRetract (coreDisk k l) :=
  StrongDeformationRetract.congr (by
    ext p
    simp [coreDisk]) (StrongDeformationRetract.prod
      (StrongDeformationRetract.refl (ClosedCell k)) (closedCellRetract l))

def cocoreRetract (k l : ℕ) : StrongDeformationRetract (cocoreDisk k l) :=
  StrongDeformationRetract.congr (by
    ext p
    simp [cocoreDisk]) (StrongDeformationRetract.prod
      (closedCellRetract k) (StrongDeformationRetract.refl (ClosedCell l)))

def attachingSphereRetract (k l : ℕ) :
    StrongDeformationRetract
      ({p : AttachingRegion k l | p.2 = closedCellCenter l} : Set (AttachingRegion k l)) :=
  StrongDeformationRetract.congr (by
    ext p
    simp) (StrongDeformationRetract.prod
      (StrongDeformationRetract.refl (CellBoundary k)) (closedCellRetract l))

def beltSphereRetract (k l : ℕ) :
    StrongDeformationRetract
      ({p : BeltRegion k l | p.1 = closedCellCenter k} : Set (BeltRegion k l)) :=
  StrongDeformationRetract.congr (by
    ext p
    simp) (StrongDeformationRetract.prod
      (closedCellRetract k) (StrongDeformationRetract.refl (CellBoundary l)))

theorem coreRetract_apply (k l : ℕ) (x : ClosedCell k) (y : ClosedCell l) :
    ((coreRetract k l).retraction (x, y) : StandardHandle k l) = (x, closedCellCenter l) := by
  simp [coreRetract]

theorem cocoreRetract_apply (k l : ℕ) (x : ClosedCell k) (y : ClosedCell l) :
    ((cocoreRetract k l).retraction (x, y) : StandardHandle k l) = (closedCellCenter k, y) := by
  simp [cocoreRetract]

theorem coreRetract_retraction_attachingRegion (k l : ℕ) {p : StandardHandle k l}
    (hp : p ∈ attachingRegion k l) :
    ((coreRetract k l).retraction p : StandardHandle k l) =
      attachingInclusion k l
        (⟨p.1, by simpa [attachingRegion] using hp⟩, closedCellCenter l) := by
  rcases p with ⟨x, y⟩
  rw [coreRetract_apply]
  rfl

theorem cocoreRetract_retraction_beltRegion (k l : ℕ) {p : StandardHandle k l}
    (hp : p ∈ beltRegion k l) :
    ((cocoreRetract k l).retraction p : StandardHandle k l) =
      beltInclusion k l
        (closedCellCenter k, ⟨p.2, by simpa [beltRegion] using hp⟩) := by
  rcases p with ⟨x, y⟩
  rw [cocoreRetract_apply]
  rfl

theorem attachingSphereRetract_apply (k l : ℕ) (u : CellBoundary k) (y : ClosedCell l) :
    ((attachingSphereRetract k l).retraction (u, y) : AttachingRegion k l) = (u, closedCellCenter l) :=
  by
  rw [attachingSphereRetract]
  rw [StrongDeformationRetract.congr_retraction_apply]
  rw [StrongDeformationRetract.prod_retraction_apply]
  rw [StrongDeformationRetract.refl_retraction_apply]
  rw [closedCellRetract_retraction_apply]

theorem beltSphereRetract_apply (k l : ℕ) (x : ClosedCell k) (v : CellBoundary l) :
    ((beltSphereRetract k l).retraction (x, v) : BeltRegion k l) = (closedCellCenter k, v) := by
  rw [beltSphereRetract]
  rw [StrongDeformationRetract.congr_retraction_apply]
  rw [StrongDeformationRetract.prod_retraction_apply]
  rw [StrongDeformationRetract.refl_retraction_apply]
  rw [closedCellRetract_retraction_apply]

theorem coreRetract_homotopy_apply (k l : ℕ) (t : I) (x : ClosedCell k) (y : ClosedCell l) :
    ((coreRetract k l).homotopy (t, (x, y)) : StandardHandle k l) = (x, radialStep l t y) := by
  rw [coreRetract]
  rw [StrongDeformationRetract.congr_homotopy_apply]
  rw [StrongDeformationRetract.prod_homotopy_apply]
  rw [StrongDeformationRetract.refl_homotopy_apply]
  rw [closedCellRetract_homotopy_apply]

theorem cocoreRetract_homotopy_apply (k l : ℕ) (t : I) (x : ClosedCell k) (y : ClosedCell l) :
    ((cocoreRetract k l).homotopy (t, (x, y)) : StandardHandle k l) = (radialStep k t x, y) := by
  rw [cocoreRetract]
  rw [StrongDeformationRetract.congr_homotopy_apply]
  rw [StrongDeformationRetract.prod_homotopy_apply]
  rw [StrongDeformationRetract.refl_homotopy_apply]
  rw [closedCellRetract_homotopy_apply]

theorem attachingSphereRetract_homotopy_apply (k l : ℕ) (t : I) (u : CellBoundary k)
    (y : ClosedCell l) :
    ((attachingSphereRetract k l).homotopy (t, (u, y)) : AttachingRegion k l) =
      (u, radialStep l t y) := by
  rw [attachingSphereRetract]
  rw [StrongDeformationRetract.congr_homotopy_apply]
  rw [StrongDeformationRetract.prod_homotopy_apply]
  rw [StrongDeformationRetract.refl_homotopy_apply]
  rw [closedCellRetract_homotopy_apply]

theorem beltSphereRetract_homotopy_apply (k l : ℕ) (t : I) (x : ClosedCell k)
    (v : CellBoundary l) :
    ((beltSphereRetract k l).homotopy (t, (x, v)) : BeltRegion k l) =
      (radialStep k t x, v) := by
  rw [beltSphereRetract]
  rw [StrongDeformationRetract.congr_homotopy_apply]
  rw [StrongDeformationRetract.prod_homotopy_apply]
  rw [StrongDeformationRetract.refl_homotopy_apply]
  rw [closedCellRetract_homotopy_apply]

theorem coreRetract_preserves_attachingRegion (k l : ℕ) (t : I) {p : StandardHandle k l}
    (hp : p ∈ attachingRegion k l) :
    (coreRetract k l).homotopy (t, p) ∈ attachingRegion k l := by
  rcases p with ⟨x, y⟩
  rw [coreRetract_homotopy_apply]
  simpa [attachingRegion] using hp

theorem cocoreRetract_preserves_beltRegion (k l : ℕ) (t : I) {p : StandardHandle k l}
    (hp : p ∈ beltRegion k l) :
    (cocoreRetract k l).homotopy (t, p) ∈ beltRegion k l := by
  rcases p with ⟨x, y⟩
  rw [cocoreRetract_homotopy_apply]
  simpa [beltRegion] using hp

theorem coreRetract_swap (k l : ℕ) (t : I) (p : StandardHandle k l) :
    swap k l ((coreRetract k l).homotopy (t, p)) =
      (cocoreRetract l k).homotopy (t, swap k l p) := by
  rcases p with ⟨x, y⟩
  simp [coreRetract_homotopy_apply, cocoreRetract_homotopy_apply]

theorem cocoreRetract_swap (k l : ℕ) (t : I) (p : StandardHandle k l) :
    swap k l ((cocoreRetract k l).homotopy (t, p)) =
      (coreRetract l k).homotopy (t, swap k l p) := by
  rcases p with ⟨x, y⟩
  simp [coreRetract_homotopy_apply, cocoreRetract_homotopy_apply]

theorem attachingSphereRetract_swap (k l : ℕ) (t : I) (p : AttachingRegion k l) :
    swap k l (attachingInclusion k l ((attachingSphereRetract k l).homotopy (t, p))) =
      beltInclusion l k ((beltSphereRetract l k).homotopy (t, Prod.swap p)) := by
  rcases p with ⟨u, y⟩
  rw [attachingSphereRetract_homotopy_apply]
  rw [beltSphereRetract_homotopy_apply]
  simp [attachingInclusion, beltInclusion]

theorem beltSphereRetract_swap (k l : ℕ) (t : I) (p : BeltRegion k l) :
    swap k l (beltInclusion k l ((beltSphereRetract k l).homotopy (t, p))) =
      attachingInclusion l k ((attachingSphereRetract l k).homotopy (t, Prod.swap p)) := by
  rcases p with ⟨x, v⟩
  rw [beltSphereRetract_homotopy_apply]
  rw [attachingSphereRetract_homotopy_apply]
  simp [attachingInclusion, beltInclusion]

end DifferentialGeometry.Topology.Handle
end
-- ====== end DifferentialGeometry/Topology/Handle/Retraction.lean ======
