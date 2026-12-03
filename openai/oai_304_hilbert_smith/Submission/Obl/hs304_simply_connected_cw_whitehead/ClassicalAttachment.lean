-- Adapted from LOT session x0445, o123 branch x0445, commit 57e7e4d; Submission/Obl/hs304_cw_integral_em_homotopy_equiv/ClassicalAttachment.lean
import Submission.Obl.hs304_simply_connected_cw_whitehead.ClassicalGluing
import Submission.Obl.hs304_simply_connected_cw_whitehead.ClassicalDisks
import Submission.Obl.hs304_simply_connected_cw_whitehead.WhiteheadCWBasic

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_simply_connected_cw_whitehead
namespace ClassicalCW

open CategoryTheory Limits
open _root_.TopCat

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable (C : Set X) [Topology.CWComplex C]

abbrev skTop (n : ℕ) : _root_.TopCat.{u} := _root_.TopCat.of (Sk C n)
def skSuccHom (n : ℕ) : skTop C n ⟶ skTop C (n + 1) := ofHom (skSucc C n)

noncomputable def attachCellHom (n : ℕ) (j : Topology.CWComplex.cell C n) :
    _root_.TopCat.diskBoundary.{u} n ⟶ skTop C n :=
  ofHom ((skAttach C n j).comp ⟨boundaryCoordinates.{u} n, (boundaryCoordinates.{u} n).continuous⟩)

noncomputable def diskCellHom (n : ℕ) (j : Topology.CWComplex.cell C n) :
    _root_.TopCat.disk.{u} n ⟶ skTop C (n + 1) :=
  ofHom ((skCharacteristic C (n + 1) n j (by omega)).comp ⟨diskCoordinates.{u} n, (diskCoordinates.{u} n).continuous⟩)

noncomputable def skBoundaryHom (n : ℕ) := Limits.Sigma.desc (attachCellHom C n)
noncomputable def skDiskHom (n : ℕ) := Limits.Sigma.desc (diskCellHom C n)

abbrev boundaryFamily (n : ℕ) := fun (_ : Topology.CWComplex.cell C n) =>
  TopCat.diskBoundaryIncl.{u} n

theorem skPushout_comm (n : ℕ) :
    skBoundaryHom C n ≫ skSuccHom C n = Limits.Sigma.map (boundaryFamily C n) ≫ skDiskHom C n := by
  apply Limits.Sigma.hom_ext
  intro j
  simp only [skBoundaryHom, skDiskHom, Limits.Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc]
  ext x
  change Topology.CWComplex.map n j (boundaryCoordinates.{u} n x) =
    Topology.CWComplex.map n j (diskCoordinates.{u} n (TopCat.diskBoundaryIncl n x))
  rw [diskCoordinates_boundary]

/-- The classical attachment cocone. -/
noncomputable def skPushoutCocone (n : ℕ) :
    PushoutCocone (skBoundaryHom C n) (Limits.Sigma.map (boundaryFamily C n)) :=
  PushoutCocone.mk (skSuccHom C n) (skDiskHom C n) (skPushout_comm C n)

noncomputable def skPushoutDesc (n : ℕ)
    (s : PushoutCocone (skBoundaryHom C n) (Limits.Sigma.map (boundaryFamily C n))) :
    skTop C (n + 1) ⟶ s.pt := by
  let g (j : Topology.CWComplex.cell C n) :
      C(Metric.closedBall (0 : Fin n → ℝ) 1, s.pt) :=
    (Limits.Sigma.ι (fun (_ : Topology.CWComplex.cell C n) => _root_.TopCat.disk.{u} n) j ≫
      s.inr).hom.comp ⟨(diskCoordinates.{u} n).symm, (diskCoordinates.{u} n).continuous_symm⟩
  have hg : ∀ j (x : Metric.sphere (0 : Fin n → ℝ) 1),
      g j ⟨x, Metric.sphere_subset_closedBall x.property⟩ = s.inl (skAttach C n j x) := by
    intro j x
    let z := (boundaryCoordinates.{u} n).symm x
    have hs := congrArg (fun h :
        (∐ fun (_ : Topology.CWComplex.cell C n) => _root_.TopCat.diskBoundary.{u} n) ⟶ s.pt =>
      (Limits.Sigma.ι (fun (_ : Topology.CWComplex.cell C n) => _root_.TopCat.diskBoundary.{u} n) j ≫ h) z)
      s.condition
    simp only [skBoundaryHom, Limits.Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc] at hs
    change s.inl (skAttach C n j (boundaryCoordinates.{u} n z)) =
      (Limits.Sigma.ι (fun (_ : Topology.CWComplex.cell C n) => _root_.TopCat.disk.{u} n) j ≫ s.inr)
        (TopCat.diskBoundaryIncl n z) at hs
    have hz : (diskCoordinates.{u} n).symm
        ⟨x, Metric.sphere_subset_closedBall x.property⟩ = TopCat.diskBoundaryIncl n z := by
      apply (diskCoordinates.{u} n).injective
      rw [(diskCoordinates.{u} n).apply_symm_apply, diskCoordinates_boundary]
      exact Subtype.ext (congrArg Subtype.val ((boundaryCoordinates.{u} n).apply_symm_apply x)).symm
    change (Limits.Sigma.ι (fun (_ : Topology.CWComplex.cell C n) => _root_.TopCat.disk.{u} n) j ≫ s.inr)
      ((diskCoordinates.{u} n).symm ⟨x, Metric.sphere_subset_closedBall x.property⟩) = _
    rw [hz]
    simpa only [z, Homeomorph.apply_symm_apply] using hs.symm
  exact ofHom (skGlue C n s.inl.hom g hg)

theorem skPushoutDesc_left (n : ℕ)
    (s : PushoutCocone (skBoundaryHom C n) (Limits.Sigma.map (boundaryFamily C n))) :
    skSuccHom C n ≫ skPushoutDesc C n s = s.inl := by
  ext x
  simp only [skSuccHom, skPushoutDesc, hom_comp, hom_ofHom, ContinuousMap.comp_apply,
    skGlue_skSucc]

theorem skPushoutDesc_right (n : ℕ)
    (s : PushoutCocone (skBoundaryHom C n) (Limits.Sigma.map (boundaryFamily C n))) :
    skDiskHom C n ≫ skPushoutDesc C n s = s.inr := by
  apply Limits.Sigma.hom_ext
  intro j
  simp only [skDiskHom, Limits.Sigma.ι_comp_desc_assoc]
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  simp only [skPushoutDesc, diskCellHom, hom_comp, hom_ofHom,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, skGlue_skCharacteristic,
    Homeomorph.symm_apply_apply]

/-- The topological pushout describing a single skeleton attachment. -/
noncomputable def skPushoutIsColimit (n : ℕ) : IsColimit (skPushoutCocone C n) := by
  apply PushoutCocone.IsColimit.mk (skPushout_comm C n) (skPushoutDesc C n)
    (skPushoutDesc_left C n) (skPushoutDesc_right C n)
  intro s f hf hg
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  obtain ⟨a, rfl⟩ := surjective_skQuotient C n x
  cases a with
  | inl y =>
    have h₁ := ConcreteCategory.congr_hom hf y
    have h₂ := ConcreteCategory.congr_hom (skPushoutDesc_left C n s) y
    exact h₁.trans h₂.symm
  | inr z =>
    obtain ⟨j, z⟩ := z
    let w := (diskCoordinates.{u} n).symm z
    have h₁ := ConcreteCategory.congr_hom
      (congrArg (fun q => Limits.Sigma.ι
        (fun (_ : Topology.CWComplex.cell C n) => _root_.TopCat.disk.{u} n) j ≫ q) hg) w
    have h₂ := ConcreteCategory.congr_hom
      (congrArg (fun q => Limits.Sigma.ι
        (fun (_ : Topology.CWComplex.cell C n) => _root_.TopCat.disk.{u} n) j ≫ q)
        (skPushoutDesc_right C n s)) w
    simp only [skDiskHom, Limits.Sigma.ι_comp_desc_assoc] at h₁ h₂
    change f (skCharacteristic C (n + 1) n j (by omega) (diskCoordinates n w)) = _ at h₁
    change skPushoutDesc C n s
      (skCharacteristic C (n + 1) n j (by omega) (diskCoordinates n w)) = _ at h₂
    simpa only [w, Homeomorph.apply_symm_apply, skQuotient, Sum.elim_inr] using h₁.trans h₂.symm

/-- The cell attachment structure required by the colimit definition of CW complexes. -/
noncomputable def abstractAttachCells (n : ℕ) :
    RelCWComplex.AttachCells n (skTop C n) (skTop C (n + 1)) where
  cells := Topology.CWComplex.cell C n
  attachMaps := attachCellHom C n
  isoPushout := (skPushoutIsColimit C n).coconePointUniqueUpToIso
    (Limits.colimit.isColimit (Limits.span (skBoundaryHom C n) (Limits.Sigma.map (boundaryFamily C n))))

end ClassicalCW
end Submission.Obl.hs304_simply_connected_cw_whitehead
