-- Adapted from: here:o166
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304TestTopology.EuclideanModel

set_option autoImplicit false

/-!
Concrete chart data and compact targets for the character construction.
These definitions assert no localization theorem or character measure.
-/

namespace Submission.Lib.HS304CharacterGeometry

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology

noncomputable section

/-- Every fixed test space is Hausdorff in its specified Euclidean model. -/
theorem testT2 (X : TestSpace) : T2Space X.top := by
  obtain ⟨n, s, _, ⟨e⟩⟩ := X.euclidean
  exact e.symm.t2Space

local instance (X : TestSpace) : T2Space X.top := testT2 X

/-- An actual open subspace, with a locally closed Euclidean model. -/
def openSpace (X : TestSpace) (U : Opens X.top) : TestSpace where
  top := TopCat.of U
  euclidean := by
    obtain ⟨n, s, hs, ⟨e⟩⟩ := X.euclidean
    let f : X.top → EuclideanSpace ℝ (Fin n) := fun x => (e x).val
    have hf : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
    have hr : Set.range f = s := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (e y).property
      · intro hx
        exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    refine ⟨n, f '' (U : Set X.top), ?_, ⟨hf.homeomorphImage (U : Set X.top)⟩⟩
    exact U.isOpen.isLocallyClosed.image hf.isInducing (hr ▸ hs)

/-- The punctured open set omits exactly the specified point. -/
def puncturedOpen (X : TestSpace) (b : X.top) : Opens X.top :=
  ⟨{b}ᶜ, isClosed_singleton.isOpen_compl⟩

/-- The punctured target retains the literal subtype topology. -/
def puncture (X : TestSpace) (b : X.top) : TestSpace :=
  openSpace X (puncturedOpen X b)

/-- The actual open inclusion of the punctured test. -/
def punctureInclusion (X : TestSpace) (b : X.top) : C((puncture X b).top, X.top) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem punctureInclusion_open (X : TestSpace) (b : X.top) :
    Topology.IsOpenEmbedding (punctureInclusion X b) :=
  (puncturedOpen X b).isOpen.isOpenEmbedding_subtypeVal

/-- The chart, its two specified actions, and its actual sphere collapse. -/
structure Chart (j p : ℕ) [Fact p.Prime] where
  W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))
  connected : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3))))
  action : AddAction (PadicInt p) W
  continuousAction : @ContinuousVAdd (PadicInt p) W action.toVAdd inferInstance inferInstance
  compactAction : AddAction (PadicInt p) (OnePoint W)
  continuousCompactAction : @ContinuousVAdd (PadicInt p) (OnePoint W)
    compactAction.toVAdd inferInstance inferInstance
  metrizable : MetrizableSpace (OnePoint W)
  square : ∀ b : PadicInt p, ∃ r : W ≃ₜ W, ∀ x : W, r (r x) = action.vadd b x
  action_some : ∀ (b : PadicInt p) (x : W),
    compactAction.vadd b (OnePoint.some x) = OnePoint.some (action.vadd b x)
  fixesInfinity : ∀ b : PadicInt p, compactAction.vadd b OnePoint.infty = OnePoint.infty
  collapse : C((TestSpace.sphere (2 * j + 3)).top, OnePoint W)
  collapse_some : ∀ x : W, collapse
    (Submission.Seed.HSPort.hs_newman.onePointSphereHomeomorph (2 * j + 2)
      (OnePoint.some (x : EuclideanSpace ℝ (Fin (2 * j + 3))))) = OnePoint.some x
  collapse_outside : ∀ x : EuclideanSpace ℝ (Fin (2 * j + 3)), x ∉ W → collapse
    (Submission.Seed.HSPort.hs_newman.onePointSphereHomeomorph (2 * j + 2)
      (OnePoint.some x)) = OnePoint.infty
  collapse_infinity : collapse
    (Submission.Seed.HSPort.hs_newman.onePointSphereHomeomorph (2 * j + 2)
      OnePoint.infty) = OnePoint.infty

namespace Chart

variable {j p : ℕ} [Fact p.Prime] (C : Chart j p)

/-- The literal orbit quotient for the chart's specified compactified action. -/
abbrev Orbit : Type :=
  @Quotient (OnePoint C.W)
    (@AddAction.orbitRel (PadicInt p) (OnePoint C.W) inferInstance C.compactAction)

/-- The orbit topology, independent of any metric choice. -/
abbrev orbitTopology : TopologicalSpace C.Orbit := inferInstance

local instance : TopologicalSpace C.Orbit := C.orbitTopology

/-- The actual continuous quotient map. -/
def orbitMap : C(OnePoint C.W, C.Orbit) := by
  letI := C.compactAction
  letI := C.continuousCompactAction
  exact Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) (OnePoint C.W)

/-- The distinguished orbit of the point at infinity. -/
def infinity : C.Orbit := C.orbitMap OnePoint.infty

/-- The compactified test obtained from a map out of the orbit quotient. -/
def testMap (X : TestSpace) (t : C(C.Orbit, X.top)) :
    C((TestSpace.sphere (2 * j + 3)).top, X.top) :=
  (t.comp C.orbitMap).comp C.collapse

/-- Exactly the finite sheet hypothesis, before choosing any character partition. -/
def HasSheets (k : ℕ) (V : Set C.Orbit) : Prop :=
  IsOpen V ∧ V.Nonempty ∧ C.infinity ∉ V ∧
    ∃ β : C.W → ZMod (p ^ k),
      IsLocallyConstant ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β) ∧
      ∀ (b : PadicInt p) (w : C.W), C.orbitMap (OnePoint.some w) ∈ V →
        β (C.action.vadd b w) = β w + PadicInt.toZModPow k b

end Chart

/-- A specified compact target among the fixed geometric test spaces. -/
structure CompactTest where
  space : TestSpace
  compact : CompactSpace space.top
  basis : HasContractibleOpenBasis space.top

/-- The target sphere, in the exact model of Geometry. -/
def sphereTest (d : ℕ) : CompactTest where
  space := TestSpace.sphere d
  compact := by change CompactSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1); infer_instance
  basis := sphere_hasContractibleOpenBasis

/-- The compact close-pair target used for integral homotopy invariance. -/
def sphereDiskSpace (d : ℕ) : TestSpace where
  top := TopCat.of (SphereDisk (EuclideanSpace ℝ (Fin (d + 1))))
  euclidean := by
    obtain ⟨n, s, hs, he⟩ :=
      sphereDisk_exists_closedEuclidean_model (EuclideanSpace ℝ (Fin (d + 1)))
    exact ⟨n, s, hs.isLocallyClosed, he⟩

/-- The close-pair target has the actual contractible neighborhood bases. -/
def diskTest (d : ℕ) : CompactTest where
  space := sphereDiskSpace d
  compact := by change CompactSpace (SphereDisk (EuclideanSpace ℝ (Fin (d + 1)))); infer_instance
  basis := sphereDisk_hasContractibleOpenBasis

end
end Submission.Lib.HS304CharacterGeometry
