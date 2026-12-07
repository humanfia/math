-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Algebra/Group/FreeProductAssociativity.lean, DifferentialGeometry/Topology/VanKampen/FiniteConnectedSum.lean, DifferentialGeometry/Topology/VanKampen/BallChartEmbeddedCellCollar.lean, DifferentialGeometry/Topology/VanKampen/ConnectedSumNeckRealization.lean, DifferentialGeometry/Topology/VanKampen/FiniteConnectedSumFreeProduct.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.GroupTheory.Coprod.Basic
import Submission.DG.Topology.VanKampen.FreeProduct
import Mathlib.Geometry.Manifold.Instances.Sphere
import Submission.DG.Topology.FundamentalGroup.Sphere
import Submission.DG.Topology.VanKampen.ConnectedSum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Submission.DG.Topology.VanKampen.SimplyConnectedUnion
import Submission.DG.Topology.Manifold.BallChart.Defs
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Opens
import Submission.DG.Topology.Manifold.PartialChartEmbedding
import Submission.DG.Topology.VanKampen.TwoSidedCollarRescale
import Submission.DG.Topology.Collar.Attachment
import Submission.DG.Topology.Manifold.Attachment.AdjunctionInjectivity
import Submission.DG.Topology.Manifold.Attachment.AdjunctionSeparation
import Submission.DG.Topology.ThreeManifold.ConnectedSum.Collar
import Submission.DG.Topology.ThreeManifold.ConnectedSum.Construction
import Submission.DG.Topology.ThreeManifold.ConnectedSum.Finite
import Submission.DG.Topology.Manifold.LocallyPathConnected

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Algebra/Group/FreeProductAssociativity.lean ======
section


set_option autoImplicit false

universe u v

namespace DifferentialGeometry.Algebra.Group


abbrev optionFreeProductFactor {ι : Type u} (G : ι → Type v) (H : Type v) :
    Option ι → Type v
  | none => H
  | some i => G i

instance optionFreeProductFactorGroup {ι : Type u}
    (G : ι → Type v) (H : Type v) [∀ i, Group (G i)] [Group H]
    (i : Option ι) : Group (optionFreeProductFactor G H i) := by
  cases i <;> simp only [optionFreeProductFactor] <;> infer_instance


def coprodIOptionToCoprod {ι : Type u}
    (G : ι → Type v) (H : Type v) [∀ i, Group (G i)] [Group H] :
    Monoid.CoprodI (optionFreeProductFactor G H) →*
      Monoid.Coprod (Monoid.CoprodI G) H :=
  Monoid.CoprodI.lift fun
    | none => Monoid.Coprod.inr
    | some i => Monoid.Coprod.inl.comp
        (Monoid.CoprodI.of (M := G) (i := i))


def coprodToCoprodIOption {ι : Type u}
    (G : ι → Type v) (H : Type v) [∀ i, Group (G i)] [Group H] :
    Monoid.Coprod (Monoid.CoprodI G) H →*
      Monoid.CoprodI (optionFreeProductFactor G H) :=
  Monoid.Coprod.lift
    (Monoid.CoprodI.lift fun i =>
      Monoid.CoprodI.of (M := optionFreeProductFactor G H) (i := some i))
    (Monoid.CoprodI.of (M := optionFreeProductFactor G H) (i := none))

theorem coprodOptionMaps_forward_inverse {ι : Type u}
    (G : ι → Type v) (H : Type v) [∀ i, Group (G i)] [Group H] :
    (coprodIOptionToCoprod G H).comp (coprodToCoprodIOption G H) =
      MonoidHom.id (Monoid.Coprod (Monoid.CoprodI G) H) := by
  apply Monoid.Coprod.hom_ext
  · apply Monoid.CoprodI.ext_hom
    intro i
    ext g
    simp [coprodIOptionToCoprod, coprodToCoprodIOption]
  · rfl

theorem coprodOptionMaps_inverse_forward {ι : Type u}
    (G : ι → Type v) (H : Type v) [∀ i, Group (G i)] [Group H] :
    (coprodToCoprodIOption G H).comp (coprodIOptionToCoprod G H) =
      MonoidHom.id (Monoid.CoprodI (optionFreeProductFactor G H)) := by
  apply Monoid.CoprodI.ext_hom
  intro i
  cases i with
  | none => rfl
  | some i =>
      ext g
      simp [coprodIOptionToCoprod, coprodToCoprodIOption]

def coprodIOptionEquivCoprod {ι : Type u}
    (G : ι → Type v) (H : Type v) [∀ i, Group (G i)] [Group H] :
    Monoid.CoprodI (optionFreeProductFactor G H) ≃*
      Monoid.Coprod (Monoid.CoprodI G) H :=
  MonoidHom.toMulEquiv
    (coprodIOptionToCoprod G H)
    (coprodToCoprodIOption G H)
    (coprodOptionMaps_inverse_forward G H)
    (coprodOptionMaps_forward_inverse G H)

theorem coprodIOptionEquivCoprod_comp_none {ι : Type u}
    (G : ι → Type v) (H : Type v) [∀ i, Group (G i)] [Group H] :
    (coprodIOptionEquivCoprod G H).toMonoidHom.comp
        (Monoid.CoprodI.of (M := optionFreeProductFactor G H) (i := none)) =
      Monoid.Coprod.inr := by
  rfl

theorem coprodIOptionEquivCoprod_comp_some {ι : Type u}
    (G : ι → Type v) (H : Type v) [∀ i, Group (G i)] [Group H]
    (i : ι) :
    (coprodIOptionEquivCoprod G H).toMonoidHom.comp
        (Monoid.CoprodI.of (M := optionFreeProductFactor G H) (i := some i)) =
      Monoid.Coprod.inl.comp (Monoid.CoprodI.of (M := G) (i := i)) := by
  rfl

end DifferentialGeometry.Algebra.Group
end
-- ====== end DifferentialGeometry/Topology/Algebra/Group/FreeProductAssociativity.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/FiniteConnectedSum.lean ======
section


set_option autoImplicit false

open Set Topology
open scoped ContinuousMap Manifold ContDiff

noncomputable section

universe u

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology
open DifferentialGeometry.Algebra.Group
open DifferentialGeometry.Topology.VanKampen

structure BasedConnectedClosedSmoothThreeManifold where

  Carrier : Type u

  topology : TopologicalSpace Carrier

  charted : @ChartedSpace (EuclideanSpace ℝ (Fin 3)) inferInstance Carrier topology

  t2 : @T2Space Carrier topology

  connected : @ConnectedSpace Carrier topology

  compact : @CompactSpace Carrier topology

  smooth : @IsManifold ℝ inferInstance (EuclideanSpace ℝ (Fin 3)) inferInstance inferInstance
    (EuclideanSpace ℝ (Fin 3)) inferInstance 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Carrier
      topology charted

  basepoint : Carrier

instance : CoeSort BasedConnectedClosedSmoothThreeManifold (Type u) :=
  ⟨BasedConnectedClosedSmoothThreeManifold.Carrier⟩

instance (M : BasedConnectedClosedSmoothThreeManifold) : TopologicalSpace M := M.topology
instance (M : BasedConnectedClosedSmoothThreeManifold) :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) M := M.charted
instance (M : BasedConnectedClosedSmoothThreeManifold) : T2Space M := M.t2
instance (M : BasedConnectedClosedSmoothThreeManifold) : ConnectedSpace M := M.connected
instance (M : BasedConnectedClosedSmoothThreeManifold) : CompactSpace M := M.compact
instance (M : BasedConnectedClosedSmoothThreeManifold) :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M := M.smooth

noncomputable def fundamentalGroupSourceFreeProductEquivCoprod
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (a : A) (b : B) :
    fundamentalGroupSourceFreeProduct a b ≃*
      Monoid.Coprod (FundamentalGroup A a) (FundamentalGroup B b) :=
  (coprodIMulEquiv
    (fundamentalGroupSourceFactor a b)
    (boolCoprodFamily (FundamentalGroup A a) (FundamentalGroup B b)) fun
      | false => (MulEquiv.ulift : ULift.{u} (FundamentalGroup A a) ≃*
          FundamentalGroup A a).symm
      | true => (MulEquiv.ulift : ULift.{u} (FundamentalGroup B b) ≃*
          FundamentalGroup B b).symm).trans
    (coprodIBoolEquivCoprod (FundamentalGroup A a) (FundamentalGroup B b))


theorem fundamentalGroupSourceFreeProductEquivCoprod_of_false
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (a : A) (b : B)
    (g : FundamentalGroup A a) :
    fundamentalGroupSourceFreeProductEquivCoprod a b
        (Monoid.CoprodI.of (M := fundamentalGroupSourceFactor a b) (i := false) g) =
      Monoid.Coprod.inl g := by
  rfl


theorem fundamentalGroupSourceFreeProductEquivCoprod_of_true
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (a : A) (b : B)
    (g : FundamentalGroup B b) :
    fundamentalGroupSourceFreeProductEquivCoprod a b
        (Monoid.CoprodI.of (M := fundamentalGroupSourceFactor a b) (i := true) g) =
      Monoid.Coprod.inr g := by
  rfl


structure ConnectedSumStep
    (A B C : BasedConnectedClosedSmoothThreeManifold) where

  leftCell : SmoothEmbeddedClosedThreeCellWithCollar A

  rightCell : SmoothEmbeddedClosedThreeCellWithCollar B

  glue : CellBoundary 3 ≃ₜ CellBoundary 3

  boundaryPoint : CellBoundary 3

  leftConnector : Path
    (connectedSumLeftGluingPoint leftCell boundaryPoint : A) A.basepoint

  rightConnector : Path
    (connectedSumRightGluingPoint rightCell glue boundaryPoint : B) B.basepoint

  realization : EmbeddedCellConnectedSum leftCell rightCell glue ≃ₜ C

  realization_basepoint : realization
    (connectedSumNeckMidpoint leftCell.boundaryMap rightCell.boundaryMap glue boundaryPoint) =
      C.basepoint


noncomputable def ConnectedSumStep.sourceBasepointEquiv
    {A B C : BasedConnectedClosedSmoothThreeManifold} (s : ConnectedSumStep A B C) :
    fundamentalGroupSourceFreeProduct A.basepoint B.basepoint ≃*
      fundamentalGroupSourceFreeProduct
        (connectedSumLeftGluingPoint s.leftCell s.boundaryPoint : A)
        (connectedSumRightGluingPoint s.rightCell s.glue s.boundaryPoint : B) :=
  coprodIMulEquiv
    (fundamentalGroupSourceFactor A.basepoint B.basepoint)
    (fundamentalGroupSourceFactor
      (connectedSumLeftGluingPoint s.leftCell s.boundaryPoint : A)
      (connectedSumRightGluingPoint s.rightCell s.glue s.boundaryPoint : B)) fun
    | false => DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint s.leftConnector
    | true => DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint s.rightConnector

noncomputable def ConnectedSumStep.realizationFundamentalGroupEquiv
    {A B C : BasedConnectedClosedSmoothThreeManifold} (s : ConnectedSumStep A B C) :
    FundamentalGroup (EmbeddedCellConnectedSum s.leftCell s.rightCell s.glue)
        (connectedSumNeckMidpoint s.leftCell.boundaryMap s.rightCell.boundaryMap
          s.glue s.boundaryPoint) ≃*
      FundamentalGroup C C.basepoint :=
  DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
    s.realization.toHomotopyEquiv
    (connectedSumNeckMidpoint s.leftCell.boundaryMap s.rightCell.boundaryMap
      s.glue s.boundaryPoint)
    C.basepoint s.realization_basepoint

noncomputable def ConnectedSumStep.forwardFundamentalGroupEquiv
    {A B C : BasedConnectedClosedSmoothThreeManifold} (s : ConnectedSumStep A B C) :
    Monoid.Coprod (FundamentalGroup A A.basepoint) (FundamentalGroup B B.basepoint) ≃*
      FundamentalGroup C C.basepoint :=
  (fundamentalGroupSourceFreeProductEquivCoprod A.basepoint B.basepoint).symm.trans <|
    (s.sourceBasepointEquiv.trans <|
      (fundamentalGroupEquivConnectedSum
        s.leftCell s.rightCell s.glue s.boundaryPoint).trans <|
          s.realizationFundamentalGroupEquiv)


noncomputable def ConnectedSumStep.fundamentalGroupEquiv
    {A B C : BasedConnectedClosedSmoothThreeManifold} (s : ConnectedSumStep A B C) :
    FundamentalGroup C C.basepoint ≃*
      Monoid.Coprod (FundamentalGroup A A.basepoint) (FundamentalGroup B B.basepoint) :=
  s.forwardFundamentalGroupEquiv.symm

noncomputable def ConnectedSumStep.leftFactorHom
    {A B C : BasedConnectedClosedSmoothThreeManifold} (s : ConnectedSumStep A B C) :
    FundamentalGroup A A.basepoint →* FundamentalGroup C C.basepoint :=
  s.realizationFundamentalGroupEquiv.toMonoidHom.comp
    (connectedSumLeftTransportedFactorHom
      s.leftCell s.rightCell s.glue s.boundaryPoint s.leftConnector)

noncomputable def ConnectedSumStep.rightFactorHom
    {A B C : BasedConnectedClosedSmoothThreeManifold} (s : ConnectedSumStep A B C) :
    FundamentalGroup B B.basepoint →* FundamentalGroup C C.basepoint :=
  s.realizationFundamentalGroupEquiv.toMonoidHom.comp
    (connectedSumRightTransportedFactorHom
      s.leftCell s.rightCell s.glue s.boundaryPoint s.rightConnector)


theorem ConnectedSumStep.forwardFundamentalGroupEquiv_comp_inl
    {A B C : BasedConnectedClosedSmoothThreeManifold} (s : ConnectedSumStep A B C) :
    s.forwardFundamentalGroupEquiv.toMonoidHom.comp Monoid.Coprod.inl =
      s.leftFactorHom := by
  ext1 g
  change
    s.realizationFundamentalGroupEquiv
      ((fundamentalGroupEquivConnectedSum
        s.leftCell s.rightCell s.glue s.boundaryPoint)
        (Monoid.CoprodI.of (i := false)
          (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint s.leftConnector g))) = _
  have h := DFunLike.congr_fun
    (fundamentalGroupEquiv_connectedSum_comp_left
      s.leftCell s.rightCell s.glue s.boundaryPoint)
    (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint s.leftConnector g)
  change
    (fundamentalGroupEquivConnectedSum
      s.leftCell s.rightCell s.glue s.boundaryPoint)
        (Monoid.CoprodI.of
          (M := fundamentalGroupSourceFactor
            (connectedSumLeftGluingPoint s.leftCell s.boundaryPoint : A)
            (connectedSumRightGluingPoint s.rightCell s.glue s.boundaryPoint : B))
          (i := false)
          (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint s.leftConnector g)) =
      connectedSumLeftFactorHom s.leftCell s.rightCell s.glue s.boundaryPoint
        (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint s.leftConnector g) at h
  rw [h]
  rfl


theorem ConnectedSumStep.forwardFundamentalGroupEquiv_comp_inr
    {A B C : BasedConnectedClosedSmoothThreeManifold} (s : ConnectedSumStep A B C) :
    s.forwardFundamentalGroupEquiv.toMonoidHom.comp Monoid.Coprod.inr =
      s.rightFactorHom := by
  ext1 g
  change
    s.realizationFundamentalGroupEquiv
      ((fundamentalGroupEquivConnectedSum
        s.leftCell s.rightCell s.glue s.boundaryPoint)
        (Monoid.CoprodI.of (i := true)
          (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint s.rightConnector g))) = _
  have h := DFunLike.congr_fun
    (fundamentalGroupEquiv_connectedSum_comp_right
      s.leftCell s.rightCell s.glue s.boundaryPoint)
    (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint s.rightConnector g)
  change
    (fundamentalGroupEquivConnectedSum
      s.leftCell s.rightCell s.glue s.boundaryPoint)
        (Monoid.CoprodI.of
          (M := fundamentalGroupSourceFactor
            (connectedSumLeftGluingPoint s.leftCell s.boundaryPoint : A)
            (connectedSumRightGluingPoint s.rightCell s.glue s.boundaryPoint : B))
          (i := true)
          (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint s.rightConnector g)) =
      connectedSumRightFactorHom s.leftCell s.rightCell s.glue s.boundaryPoint
        (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint s.rightConnector g) at h
  rw [h]
  rfl

theorem ConnectedSumStep.fundamentalGroupEquiv_comp_leftFactorHom
    {A B C : BasedConnectedClosedSmoothThreeManifold} (s : ConnectedSumStep A B C) :
    s.fundamentalGroupEquiv.toMonoidHom.comp s.leftFactorHom = Monoid.Coprod.inl := by
  ext g
  apply s.forwardFundamentalGroupEquiv.injective
  change s.forwardFundamentalGroupEquiv
      (s.forwardFundamentalGroupEquiv.symm (s.leftFactorHom g)) =
    s.forwardFundamentalGroupEquiv (Monoid.Coprod.inl g)
  rw [s.forwardFundamentalGroupEquiv.apply_symm_apply]
  exact (DFunLike.congr_fun s.forwardFundamentalGroupEquiv_comp_inl g).symm

theorem ConnectedSumStep.fundamentalGroupEquiv_comp_rightFactorHom
    {A B C : BasedConnectedClosedSmoothThreeManifold} (s : ConnectedSumStep A B C) :
    s.fundamentalGroupEquiv.toMonoidHom.comp s.rightFactorHom = Monoid.Coprod.inr := by
  ext g
  apply s.forwardFundamentalGroupEquiv.injective
  change s.forwardFundamentalGroupEquiv
      (s.forwardFundamentalGroupEquiv.symm (s.rightFactorHom g)) =
    s.forwardFundamentalGroupEquiv (Monoid.Coprod.inr g)
  rw [s.forwardFundamentalGroupEquiv.apply_symm_apply]
  exact (DFunLike.congr_fun s.forwardFundamentalGroupEquiv_comp_inr g).symm

inductive LeftAssociatedConnectedSumConstruction :
    (r : ℕ) → BasedConnectedClosedSmoothThreeManifold → Type (u + 1)
  | empty (result : BasedConnectedClosedSmoothThreeManifold)
      (sphereRealization : result ≃ₜ DifferentialGeometry.Topology.SphereThree)
      (sphereRealization_basepoint :
        sphereRealization result.basepoint = DifferentialGeometry.Topology.sphereThreeNorth) :
      LeftAssociatedConnectedSumConstruction 0 result
  | singleton (factor : BasedConnectedClosedSmoothThreeManifold) :
      LeftAssociatedConnectedSumConstruction 1 factor
  | append {r : ℕ} {previousResult : BasedConnectedClosedSmoothThreeManifold}
      (previous : LeftAssociatedConnectedSumConstruction r previousResult)
      (nonempty : 0 < r)
      (factor result : BasedConnectedClosedSmoothThreeManifold)
      (step : ConnectedSumStep previousResult factor result) :
      LeftAssociatedConnectedSumConstruction (r + 1) result

def LeftAssociatedConnectedSumConstruction.factorManifold
    {r : ℕ} {result : BasedConnectedClosedSmoothThreeManifold}
    (c : LeftAssociatedConnectedSumConstruction r result) :
    Fin r → BasedConnectedClosedSmoothThreeManifold :=
  match c with
  | .empty _ _ _ => fun i => Fin.elim0 i
  | .singleton factor => fun _ => factor
  | .append previous _ factor _ _ =>
      Fin.lastCases factor previous.factorManifold

@[simp]
theorem LeftAssociatedConnectedSumConstruction.factorManifold_singleton
    (factor : BasedConnectedClosedSmoothThreeManifold) (i : Fin 1) :
    (LeftAssociatedConnectedSumConstruction.singleton factor).factorManifold i = factor := by
  rfl

@[simp]
theorem LeftAssociatedConnectedSumConstruction.factorManifold_append_castSucc
    {r : ℕ} {previousResult : BasedConnectedClosedSmoothThreeManifold}
    (previous : LeftAssociatedConnectedSumConstruction r previousResult)
    (nonempty : 0 < r)
    (factor result : BasedConnectedClosedSmoothThreeManifold)
    (step : ConnectedSumStep previousResult factor result) (i : Fin r) :
    (LeftAssociatedConnectedSumConstruction.append previous nonempty factor result step).factorManifold
        (Fin.castSucc i) =
      previous.factorManifold i := by
  simp [LeftAssociatedConnectedSumConstruction.factorManifold]

@[simp]
theorem LeftAssociatedConnectedSumConstruction.factorManifold_append_last
    {r : ℕ} {previousResult : BasedConnectedClosedSmoothThreeManifold}
    (previous : LeftAssociatedConnectedSumConstruction r previousResult)
    (nonempty : 0 < r)
    (factor result : BasedConnectedClosedSmoothThreeManifold)
    (step : ConnectedSumStep previousResult factor result) :
    (LeftAssociatedConnectedSumConstruction.append previous nonempty factor result step).factorManifold
        (Fin.last r) = factor := by
  simp [LeftAssociatedConnectedSumConstruction.factorManifold]


abbrev LeftAssociatedConnectedSumConstruction.factorFundamentalGroup
    {r : ℕ} {result : BasedConnectedClosedSmoothThreeManifold}
    (c : LeftAssociatedConnectedSumConstruction r result) (i : Fin r) :=
  FundamentalGroup (c.factorManifold i) (c.factorManifold i).basepoint

noncomputable instance LeftAssociatedConnectedSumConstruction.factorFundamentalGroupGroup
    {r : ℕ} {result : BasedConnectedClosedSmoothThreeManifold}
    (c : LeftAssociatedConnectedSumConstruction r result) (i : Fin r) :
    Group (c.factorFundamentalGroup i) := by
  infer_instance


def basedFundamentalGroupEquivOfEq
    {A B : BasedConnectedClosedSmoothThreeManifold} (h : A = B) :
    FundamentalGroup A A.basepoint ≃* FundamentalGroup B B.basepoint := by
  subst B
  exact MulEquiv.refl _

noncomputable def appendCastSuccFactorEquiv
    {r : ℕ} {previousResult : BasedConnectedClosedSmoothThreeManifold}
    (previous : LeftAssociatedConnectedSumConstruction r previousResult)
    (nonempty : 0 < r)
    (factor result : BasedConnectedClosedSmoothThreeManifold)
    (step : ConnectedSumStep previousResult factor result) (i : Fin r) :
    (LeftAssociatedConnectedSumConstruction.append previous nonempty factor result step).factorFundamentalGroup
        (Fin.castSucc i) ≃*
      previous.factorFundamentalGroup i :=
  basedFundamentalGroupEquivOfEq
    (LeftAssociatedConnectedSumConstruction.factorManifold_append_castSucc
      previous nonempty factor result step i)

noncomputable def appendLastFactorEquiv
    {r : ℕ} {previousResult : BasedConnectedClosedSmoothThreeManifold}
    (previous : LeftAssociatedConnectedSumConstruction r previousResult)
    (nonempty : 0 < r)
    (factor result : BasedConnectedClosedSmoothThreeManifold)
    (step : ConnectedSumStep previousResult factor result) :
    (LeftAssociatedConnectedSumConstruction.append previous nonempty factor result step).factorFundamentalGroup
        (Fin.last r) ≃*
      FundamentalGroup factor factor.basepoint :=
  basedFundamentalGroupEquivOfEq
    (LeftAssociatedConnectedSumConstruction.factorManifold_append_last
      previous nonempty factor result step)


def factorToSingletonConnectedSumFreeProduct
    (factor : BasedConnectedClosedSmoothThreeManifold) :
    FundamentalGroup factor factor.basepoint →*
      Monoid.CoprodI
        (LeftAssociatedConnectedSumConstruction.singleton factor).factorFundamentalGroup :=
  Monoid.CoprodI.of (M :=
    (LeftAssociatedConnectedSumConstruction.singleton factor).factorFundamentalGroup) (i := 0)


def singletonConnectedSumFreeProductToFactor
    (factor : BasedConnectedClosedSmoothThreeManifold) :
    Monoid.CoprodI
        (LeftAssociatedConnectedSumConstruction.singleton factor).factorFundamentalGroup →*
      FundamentalGroup factor factor.basepoint :=
  Monoid.CoprodI.lift fun _ => MonoidHom.id _

theorem singletonConnectedSumFreeProduct_forward_inverse
    (factor : BasedConnectedClosedSmoothThreeManifold) :
    (singletonConnectedSumFreeProductToFactor factor).comp
        (factorToSingletonConnectedSumFreeProduct factor) =
      MonoidHom.id (FundamentalGroup factor factor.basepoint) := by
  ext g
  rfl

theorem singletonConnectedSumFreeProduct_inverse_forward
    (factor : BasedConnectedClosedSmoothThreeManifold) :
    (factorToSingletonConnectedSumFreeProduct factor).comp
        (singletonConnectedSumFreeProductToFactor factor) =
      MonoidHom.id
        (Monoid.CoprodI
          (LeftAssociatedConnectedSumConstruction.singleton factor).factorFundamentalGroup) := by
  apply Monoid.CoprodI.ext_hom
  intro i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  rfl

noncomputable def singletonConnectedSumFundamentalGroupEquiv
    (factor : BasedConnectedClosedSmoothThreeManifold) :
    FundamentalGroup factor factor.basepoint ≃*
      Monoid.CoprodI
        (LeftAssociatedConnectedSumConstruction.singleton factor).factorFundamentalGroup :=
  MonoidHom.toMulEquiv
    (factorToSingletonConnectedSumFreeProduct factor)
    (singletonConnectedSumFreeProductToFactor factor)
    (singletonConnectedSumFreeProduct_forward_inverse factor)
    (singletonConnectedSumFreeProduct_inverse_forward factor)


theorem singletonConnectedSumFundamentalGroupEquiv_apply
    (factor : BasedConnectedClosedSmoothThreeManifold)
    (g : FundamentalGroup factor factor.basepoint) :
    singletonConnectedSumFundamentalGroupEquiv factor g =
      Monoid.CoprodI.of
        (M := (LeftAssociatedConnectedSumConstruction.singleton factor).factorFundamentalGroup)
        (i := 0) g := by
  rfl


def appendFactorFreeProductToCoprod
    {r : ℕ} {previousResult : BasedConnectedClosedSmoothThreeManifold}
    (previous : LeftAssociatedConnectedSumConstruction r previousResult)
    (nonempty : 0 < r)
    (factor result : BasedConnectedClosedSmoothThreeManifold)
    (step : ConnectedSumStep previousResult factor result) :
    Monoid.CoprodI ((LeftAssociatedConnectedSumConstruction.append
      previous nonempty factor result step).factorFundamentalGroup) →*
      Monoid.Coprod (Monoid.CoprodI previous.factorFundamentalGroup)
        (FundamentalGroup factor factor.basepoint) :=
  Monoid.CoprodI.lift <| Fin.lastCases
    (Monoid.Coprod.inr.comp
      (appendLastFactorEquiv previous nonempty factor result step).toMonoidHom)
    (fun i => Monoid.Coprod.inl.comp <|
      (Monoid.CoprodI.of (M := previous.factorFundamentalGroup) (i := i)).comp
        (appendCastSuccFactorEquiv previous nonempty factor result step i).toMonoidHom)


def coprodToAppendFactorFreeProduct
    {r : ℕ} {previousResult : BasedConnectedClosedSmoothThreeManifold}
    (previous : LeftAssociatedConnectedSumConstruction r previousResult)
    (nonempty : 0 < r)
    (factor result : BasedConnectedClosedSmoothThreeManifold)
    (step : ConnectedSumStep previousResult factor result) :
    Monoid.Coprod (Monoid.CoprodI previous.factorFundamentalGroup)
        (FundamentalGroup factor factor.basepoint) →*
      Monoid.CoprodI ((LeftAssociatedConnectedSumConstruction.append
        previous nonempty factor result step).factorFundamentalGroup) :=
  Monoid.Coprod.lift
    (Monoid.CoprodI.lift fun i =>
      (Monoid.CoprodI.of
        (M := (LeftAssociatedConnectedSumConstruction.append
          previous nonempty factor result step).factorFundamentalGroup)
        (i := Fin.castSucc i)).comp
          (appendCastSuccFactorEquiv previous nonempty factor result step i).symm.toMonoidHom)
    ((Monoid.CoprodI.of
      (M := (LeftAssociatedConnectedSumConstruction.append
        previous nonempty factor result step).factorFundamentalGroup)
      (i := Fin.last r)).comp
        (appendLastFactorEquiv previous nonempty factor result step).symm.toMonoidHom)

theorem appendFactorFreeProduct_forward_inverse
    {r : ℕ} {previousResult : BasedConnectedClosedSmoothThreeManifold}
    (previous : LeftAssociatedConnectedSumConstruction r previousResult)
    (nonempty : 0 < r)
    (factor result : BasedConnectedClosedSmoothThreeManifold)
    (step : ConnectedSumStep previousResult factor result) :
    (appendFactorFreeProductToCoprod previous nonempty factor result step).comp
        (coprodToAppendFactorFreeProduct previous nonempty factor result step) =
      MonoidHom.id
        (Monoid.Coprod (Monoid.CoprodI previous.factorFundamentalGroup)
          (FundamentalGroup factor factor.basepoint)) := by
  apply Monoid.Coprod.hom_ext
  · apply Monoid.CoprodI.ext_hom
    intro i
    ext g
    simp [appendFactorFreeProductToCoprod, coprodToAppendFactorFreeProduct]
  · ext g
    simp [appendFactorFreeProductToCoprod, coprodToAppendFactorFreeProduct]

theorem appendFactorFreeProduct_inverse_forward
    {r : ℕ} {previousResult : BasedConnectedClosedSmoothThreeManifold}
    (previous : LeftAssociatedConnectedSumConstruction r previousResult)
    (nonempty : 0 < r)
    (factor result : BasedConnectedClosedSmoothThreeManifold)
    (step : ConnectedSumStep previousResult factor result) :
    (coprodToAppendFactorFreeProduct previous nonempty factor result step).comp
        (appendFactorFreeProductToCoprod previous nonempty factor result step) =
      MonoidHom.id
        (Monoid.CoprodI ((LeftAssociatedConnectedSumConstruction.append
          previous nonempty factor result step).factorFundamentalGroup)) := by
  apply Monoid.CoprodI.ext_hom
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · ext g
    simp [appendFactorFreeProductToCoprod, coprodToAppendFactorFreeProduct]
  · ext g
    simp [appendFactorFreeProductToCoprod, coprodToAppendFactorFreeProduct]

noncomputable def appendFactorFreeProductEquiv
    {r : ℕ} {previousResult : BasedConnectedClosedSmoothThreeManifold}
    (previous : LeftAssociatedConnectedSumConstruction r previousResult)
    (nonempty : 0 < r)
    (factor result : BasedConnectedClosedSmoothThreeManifold)
    (step : ConnectedSumStep previousResult factor result) :
    Monoid.CoprodI
        (LeftAssociatedConnectedSumConstruction.append
          previous nonempty factor result step).factorFundamentalGroup ≃*
      Monoid.Coprod (Monoid.CoprodI previous.factorFundamentalGroup)
        (FundamentalGroup factor factor.basepoint) :=
  MonoidHom.toMulEquiv
    (appendFactorFreeProductToCoprod previous nonempty factor result step)
    (coprodToAppendFactorFreeProduct previous nonempty factor result step)
    (appendFactorFreeProduct_inverse_forward previous nonempty factor result step)
    (appendFactorFreeProduct_forward_inverse previous nonempty factor result step)


theorem appendFactorFreeProductEquiv_comp_castSucc
    {r : ℕ} {previousResult : BasedConnectedClosedSmoothThreeManifold}
    (previous : LeftAssociatedConnectedSumConstruction r previousResult)
    (nonempty : 0 < r)
    (factor result : BasedConnectedClosedSmoothThreeManifold)
    (step : ConnectedSumStep previousResult factor result) (i : Fin r) :
    (appendFactorFreeProductEquiv previous nonempty factor result step).toMonoidHom.comp
        (Monoid.CoprodI.of
          (M := (LeftAssociatedConnectedSumConstruction.append
            previous nonempty factor result step).factorFundamentalGroup)
          (i := Fin.castSucc i)) =
      Monoid.Coprod.inl.comp
        ((Monoid.CoprodI.of (M := previous.factorFundamentalGroup) (i := i)).comp
          (appendCastSuccFactorEquiv
            previous nonempty factor result step i).toMonoidHom) := by
  ext g
  simp [appendFactorFreeProductEquiv, appendFactorFreeProductToCoprod]


theorem appendFactorFreeProductEquiv_comp_last
    {r : ℕ} {previousResult : BasedConnectedClosedSmoothThreeManifold}
    (previous : LeftAssociatedConnectedSumConstruction r previousResult)
    (nonempty : 0 < r)
    (factor result : BasedConnectedClosedSmoothThreeManifold)
    (step : ConnectedSumStep previousResult factor result) :
    (appendFactorFreeProductEquiv previous nonempty factor result step).toMonoidHom.comp
        (Monoid.CoprodI.of
          (M := (LeftAssociatedConnectedSumConstruction.append
            previous nonempty factor result step).factorFundamentalGroup)
          (i := Fin.last r)) =
      Monoid.Coprod.inr.comp
        (appendLastFactorEquiv previous nonempty factor result step).toMonoidHom := by
  ext g
  simp [appendFactorFreeProductEquiv, appendFactorFreeProductToCoprod]

theorem appendFactorFreeProductEquiv_symm_comp_inl_castSucc
    {r : ℕ} {previousResult : BasedConnectedClosedSmoothThreeManifold}
    (previous : LeftAssociatedConnectedSumConstruction r previousResult)
    (nonempty : 0 < r)
    (factor result : BasedConnectedClosedSmoothThreeManifold)
    (step : ConnectedSumStep previousResult factor result) (i : Fin r) :
    (appendFactorFreeProductEquiv previous nonempty factor result step).symm.toMonoidHom.comp
        (Monoid.Coprod.inl.comp
          ((Monoid.CoprodI.of (M := previous.factorFundamentalGroup) (i := i)).comp
            (appendCastSuccFactorEquiv
              previous nonempty factor result step i).toMonoidHom)) =
      (Monoid.CoprodI.of
        (M := (LeftAssociatedConnectedSumConstruction.append
          previous nonempty factor result step).factorFundamentalGroup)
        (i := Fin.castSucc i)) := by
  ext g
  apply (appendFactorFreeProductEquiv previous nonempty factor result step).injective
  change (appendFactorFreeProductEquiv previous nonempty factor result step)
      ((appendFactorFreeProductEquiv previous nonempty factor result step).symm
        (Monoid.Coprod.inl
          (Monoid.CoprodI.of
            ((appendCastSuccFactorEquiv previous nonempty factor result step i) g)))) =
    (appendFactorFreeProductEquiv previous nonempty factor result step)
      (Monoid.CoprodI.of g)
  rw [(appendFactorFreeProductEquiv previous nonempty factor result step).apply_symm_apply]
  exact (DFunLike.congr_fun
    (appendFactorFreeProductEquiv_comp_castSucc
      previous nonempty factor result step i) g).symm

theorem appendFactorFreeProductEquiv_symm_comp_inr_last
    {r : ℕ} {previousResult : BasedConnectedClosedSmoothThreeManifold}
    (previous : LeftAssociatedConnectedSumConstruction r previousResult)
    (nonempty : 0 < r)
    (factor result : BasedConnectedClosedSmoothThreeManifold)
    (step : ConnectedSumStep previousResult factor result) :
    (appendFactorFreeProductEquiv previous nonempty factor result step).symm.toMonoidHom.comp
        (Monoid.Coprod.inr.comp
          (appendLastFactorEquiv previous nonempty factor result step).toMonoidHom) =
      (Monoid.CoprodI.of
        (M := (LeftAssociatedConnectedSumConstruction.append
          previous nonempty factor result step).factorFundamentalGroup)
        (i := Fin.last r)) := by
  ext g
  apply (appendFactorFreeProductEquiv previous nonempty factor result step).injective
  change (appendFactorFreeProductEquiv previous nonempty factor result step)
      ((appendFactorFreeProductEquiv previous nonempty factor result step).symm
        (Monoid.Coprod.inr
          ((appendLastFactorEquiv previous nonempty factor result step) g))) =
    (appendFactorFreeProductEquiv previous nonempty factor result step)
      (Monoid.CoprodI.of g)
  rw [(appendFactorFreeProductEquiv previous nonempty factor result step).apply_symm_apply]
  exact (DFunLike.congr_fun
    (appendFactorFreeProductEquiv_comp_last
      previous nonempty factor result step) g).symm

noncomputable def emptyConnectedSumFundamentalGroupEquiv
    (result : BasedConnectedClosedSmoothThreeManifold)
    (sphereRealization : result ≃ₜ DifferentialGeometry.Topology.SphereThree)
    (sphereRealization_basepoint :
      sphereRealization result.basepoint = DifferentialGeometry.Topology.sphereThreeNorth) :
    FundamentalGroup result result.basepoint ≃*
      Monoid.CoprodI
        (LeftAssociatedConnectedSumConstruction.empty result sphereRealization
          sphereRealization_basepoint).factorFundamentalGroup := by
  let sphereEquiv : FundamentalGroup result result.basepoint ≃*
      FundamentalGroup DifferentialGeometry.Topology.SphereThree DifferentialGeometry.Topology.sphereThreeNorth :=
    DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
      sphereRealization.toHomotopyEquiv result.basepoint
        DifferentialGeometry.Topology.sphereThreeNorth sphereRealization_basepoint
  let target := Monoid.CoprodI
    (LeftAssociatedConnectedSumConstruction.empty result sphereRealization
      sphereRealization_basepoint).factorFundamentalGroup
  letI : Subsingleton target :=
    (coprodI_subsingleton_iff _).mpr fun i => Fin.elim0 i
  letI : Unique target :=
    { default := 1
      uniq := fun x => Subsingleton.elim x 1 }
  letI : Unique (FundamentalGroup DifferentialGeometry.Topology.SphereThree
      DifferentialGeometry.Topology.sphereThreeNorth) :=
    { default := 1
      uniq := fun x => Subsingleton.elim x 1 }
  exact sphereEquiv.trans MulEquiv.ofUnique

noncomputable def fundamentalGroupEquivFiniteConnectedSum :
    {r : ℕ} → {result : BasedConnectedClosedSmoothThreeManifold} →
      (c : LeftAssociatedConnectedSumConstruction r result) →
      FundamentalGroup result result.basepoint ≃*
        Monoid.CoprodI c.factorFundamentalGroup
  | _, _, .empty result sphereRealization sphereRealization_basepoint =>
      emptyConnectedSumFundamentalGroupEquiv
        result sphereRealization sphereRealization_basepoint
  | _, _, .singleton factor => singletonConnectedSumFundamentalGroupEquiv factor
  | _, _, .append previous nonempty factor result step =>
      step.fundamentalGroupEquiv.trans <|
        ((fundamentalGroupEquivFiniteConnectedSum previous).coprodCongr
          (MulEquiv.refl (FundamentalGroup factor factor.basepoint))).trans <|
            (appendFactorFreeProductEquiv previous nonempty factor result step).symm

noncomputable def LeftAssociatedConnectedSumConstruction.factorToResult :
    {r : ℕ} → {result : BasedConnectedClosedSmoothThreeManifold} →
      (c : LeftAssociatedConnectedSumConstruction r result) →
      (i : Fin r) → c.factorFundamentalGroup i →*
        FundamentalGroup result result.basepoint
  | _, _, .empty _ _ _, i => Fin.elim0 i
  | _, _, .singleton factor, i =>
      (basedFundamentalGroupEquivOfEq
        (LeftAssociatedConnectedSumConstruction.factorManifold_singleton factor i)).toMonoidHom
  | _, _, .append previous nonempty factor result step, i =>
      Fin.lastCases
        (step.rightFactorHom.comp
          (appendLastFactorEquiv previous nonempty factor result step).toMonoidHom)
        (fun j => step.leftFactorHom.comp <|
          (previous.factorToResult j).comp
            (appendCastSuccFactorEquiv
              previous nonempty factor result step j).toMonoidHom)
        i

theorem fundamentalGroupEquiv_finiteConnectedSum_comp_factorToResult :
    {r : ℕ} → {result : BasedConnectedClosedSmoothThreeManifold} →
      (c : LeftAssociatedConnectedSumConstruction r result) → (i : Fin r) →
      (fundamentalGroupEquivFiniteConnectedSum c).toMonoidHom.comp
          (c.factorToResult i) =
        (Monoid.CoprodI.of : c.factorFundamentalGroup i →*
          Monoid.CoprodI c.factorFundamentalGroup) := by
  intro r result c
  induction c with
  | empty result sphereRealization sphereRealization_basepoint =>
      intro i
      exact Fin.elim0 i
  | singleton factor =>
      intro i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      ext g
      rfl
  | @append r previousResult previous nonempty factor result step ih =>
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · ext g
        simp only [fundamentalGroupEquivFiniteConnectedSum,
          LeftAssociatedConnectedSumConstruction.factorToResult,
          Fin.lastCases_last, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        change
          (appendFactorFreeProductEquiv previous nonempty factor result step).symm
            (((fundamentalGroupEquivFiniteConnectedSum previous).coprodCongr
              (MulEquiv.refl (FundamentalGroup factor factor.basepoint)))
                (step.fundamentalGroupEquiv
                  (step.rightFactorHom
                    ((appendLastFactorEquiv
                      previous nonempty factor result step) g)))) =
            Monoid.CoprodI.of g
        have hstep := DFunLike.congr_fun step.fundamentalGroupEquiv_comp_rightFactorHom
          ((appendLastFactorEquiv previous nonempty factor result step) g)
        change step.fundamentalGroupEquiv
            (step.rightFactorHom
              ((appendLastFactorEquiv previous nonempty factor result step) g)) =
          Monoid.Coprod.inr
            ((appendLastFactorEquiv previous nonempty factor result step) g) at hstep
        rw [hstep]
        change
          (appendFactorFreeProductEquiv previous nonempty factor result step).symm
              (Monoid.Coprod.inr
                ((appendLastFactorEquiv previous nonempty factor result step) g)) =
            Monoid.CoprodI.of g
        exact DFunLike.congr_fun
          (appendFactorFreeProductEquiv_symm_comp_inr_last
            previous nonempty factor result step) g
      · ext g
        simp only [fundamentalGroupEquivFiniteConnectedSum,
          LeftAssociatedConnectedSumConstruction.factorToResult,
          Fin.lastCases_castSucc, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        change
          (appendFactorFreeProductEquiv previous nonempty factor result step).symm
            (((fundamentalGroupEquivFiniteConnectedSum previous).coprodCongr
              (MulEquiv.refl (FundamentalGroup factor factor.basepoint)))
                (step.fundamentalGroupEquiv
                  (step.leftFactorHom
                    (previous.factorToResult j
                      ((appendCastSuccFactorEquiv
                        previous nonempty factor result step j) g))))) =
            Monoid.CoprodI.of g
        have hstep := DFunLike.congr_fun step.fundamentalGroupEquiv_comp_leftFactorHom
          (previous.factorToResult j
            ((appendCastSuccFactorEquiv previous nonempty factor result step j) g))
        change step.fundamentalGroupEquiv
            (step.leftFactorHom
              (previous.factorToResult j
                ((appendCastSuccFactorEquiv previous nonempty factor result step j) g))) =
          Monoid.Coprod.inl
            (previous.factorToResult j
              ((appendCastSuccFactorEquiv
                previous nonempty factor result step j) g)) at hstep
        rw [hstep]
        change
          (appendFactorFreeProductEquiv previous nonempty factor result step).symm
            (Monoid.Coprod.inl
              ((fundamentalGroupEquivFiniteConnectedSum previous)
                (previous.factorToResult j
                  ((appendCastSuccFactorEquiv
                    previous nonempty factor result step j) g)))) =
            Monoid.CoprodI.of g
        have hih := DFunLike.congr_fun (ih j)
          ((appendCastSuccFactorEquiv previous nonempty factor result step j) g)
        change
          (fundamentalGroupEquivFiniteConnectedSum previous)
              (previous.factorToResult j
                ((appendCastSuccFactorEquiv previous nonempty factor result step j) g)) =
            Monoid.CoprodI.of
              ((appendCastSuccFactorEquiv previous nonempty factor result step j) g) at hih
        rw [hih]
        exact DFunLike.congr_fun
          (appendFactorFreeProductEquiv_symm_comp_inl_castSucc
            previous nonempty factor result step j) g

end DifferentialGeometry.Topology.ThreeManifold
end
end
-- ====== end DifferentialGeometry/Topology/VanKampen/FiniteConnectedSum.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/BallChartEmbeddedCellCollar.lean ======
section


set_option autoImplicit false

open Set Topology
open scoped Manifold ContDiff

noncomputable section

universe u

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem norm_smul_cellBoundary (b : CellBoundary 3) (r : ℝ) (hr : 0 ≤ r) :
    ‖r • (b : E3)‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr, b.2, mul_one]

private theorem mem_ball_zero_one_iff (x : E3) :
    x ∈ Metric.ball (0 : E3) 1 ↔ ‖x‖ < 1 := by
  rw [Metric.mem_ball, dist_eq_norm, sub_zero]

private def puncturedBallTwo : TopologicalSpace.Opens E3 :=
  ⟨{x : E3 | 0 < ‖x‖ ∧ ‖x‖ < 2}, by
    have h1 : IsOpen {x : E3 | 0 < ‖x‖} := isOpen_lt continuous_const continuous_norm
    have h2 : IsOpen {x : E3 | ‖x‖ < 2} := isOpen_lt continuous_norm continuous_const
    simpa [Set.ofPred_and] using h1.inter h2⟩

private theorem radialHomeomorph_mem (p : CellBoundary 3 × Set.Ioo (-1 : ℝ) 1) :
    (1 + (p.2 : ℝ)) • (p.1 : E3) ∈ puncturedBallTwo := by
  have hpos : 0 < 1 + (p.2 : ℝ) := by linarith [p.2.2.1]
  have hlt : 1 + (p.2 : ℝ) < 2 := by linarith [p.2.2.2]
  exact ⟨by rw [norm_smul_cellBoundary p.1 _ hpos.le]; exact hpos,
    by rw [norm_smul_cellBoundary p.1 _ hpos.le]; exact hlt⟩

private theorem radialHomeomorph_direction_norm (x : E3) (hx : x ∈ puncturedBallTwo) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  have hpos : 0 < ‖x‖ := hx.1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ (ne_of_gt hpos)]

private theorem radialHomeomorph_radius_mem (x : E3) (hx : x ∈ puncturedBallTwo) :
    (‖x‖ - 1) ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

private def radialHomeomorph :
    (CellBoundary 3 × Set.Ioo (-1 : ℝ) 1) ≃ₜ puncturedBallTwo where
  toFun p := ⟨(1 + (p.2 : ℝ)) • (p.1 : E3), radialHomeomorph_mem p⟩
  invFun x :=
    (⟨‖(x : E3)‖⁻¹ • (x : E3), radialHomeomorph_direction_norm x x.2⟩,
      ⟨‖(x : E3)‖ - 1, radialHomeomorph_radius_mem x x.2⟩)
  left_inv p := by
    have hpos : 0 < 1 + (p.2 : ℝ) := by linarith [p.2.2.1]
    apply Prod.ext
    · apply Subtype.ext
      change ‖(1 + (p.2 : ℝ)) • (p.1 : E3)‖⁻¹ •
        ((1 + (p.2 : ℝ)) • (p.1 : E3)) = (p.1 : E3)
      rw [norm_smul_cellBoundary p.1 _ hpos.le, smul_smul,
        inv_mul_cancel₀ (ne_of_gt hpos), one_smul]
    · apply Subtype.ext
      change ‖(1 + (p.2 : ℝ)) • (p.1 : E3)‖ - 1 = (p.2 : ℝ)
      rw [norm_smul_cellBoundary p.1 _ hpos.le]
      ring
  right_inv x := by
    have hrad : 1 + (‖(x : E3)‖ - 1) = ‖(x : E3)‖ := by ring
    apply Subtype.ext
    change (1 + (‖(x : E3)‖ - 1)) • (‖(x : E3)‖⁻¹ • (x : E3)) = (x : E3)
    rw [hrad, smul_smul, mul_inv_cancel₀ (ne_of_gt x.2.1), one_smul]
  continuous_toFun :=
    (by fun_prop : Continuous (fun p : CellBoundary 3 × Set.Ioo (-1 : ℝ) 1 =>
      (1 + (p.2 : ℝ)) • (p.1 : E3))).subtype_mk radialHomeomorph_mem
  continuous_invFun := by
    apply Continuous.prodMk
    · have hx : Continuous (fun x : puncturedBallTwo => (x : E3)) := continuous_subtype_val
      have hnorm : Continuous (fun x : puncturedBallTwo => ‖(x : E3)‖) :=
        continuous_norm.comp hx
      have hinv : Continuous (fun x : puncturedBallTwo => (‖(x : E3)‖)⁻¹) :=
        hnorm.inv₀ (fun x => ne_of_gt x.2.1)
      exact (hinv.smul hx).subtype_mk (fun x => radialHomeomorph_direction_norm x x.2)
    · exact ((continuous_norm.comp continuous_subtype_val).sub continuous_const).subtype_mk
        (fun x => radialHomeomorph_radius_mem x x.2)

private theorem puncturedBallTwo_subset_chart_source {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] (c : BallChart 3 (𝓡 3) M) :
    (puncturedBallTwo : Set E3) ⊆ c.chart.source := by
  intro x hx
  apply c.closedBall_subset_source
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  linarith [hx.2]

private noncomputable def chartPuncturedOpens {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] (c : BallChart 3 (𝓡 3) M) : TopologicalSpace.Opens M :=
  ⟨(c.chart : E3 → M) '' (puncturedBallTwo : Set E3),
    DifferentialGeometry.image_opens_isOpen c.chart (puncturedBallTwo_subset_chart_source c)⟩

private noncomputable def chartPuncturedMap {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] (c : BallChart 3 (𝓡 3) M) : puncturedBallTwo → chartPuncturedOpens c :=
  DifferentialGeometry.PartialDiffeomorph.opensMap c.chart (fun _ hx => hx)

private theorem chartPuncturedMap_isOpenEmbedding {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] (c : BallChart 3 (𝓡 3) M) :
    IsOpenEmbedding (chartPuncturedMap c) :=
  DifferentialGeometry.PartialDiffeomorph.opensMap_isOpenEmb c.chart
    (puncturedBallTwo_subset_chart_source c) (fun _ hx => hx)

private noncomputable def ballChartCollarCore {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] (c : BallChart 3 (𝓡 3) M) :
    CellBoundary 3 × Set.Ioo (-1 : ℝ) 1 → M :=
  fun p => (chartPuncturedMap c (radialHomeomorph p) : M)

private theorem ballChartCollarCore_isOpenEmbedding {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] (c : BallChart 3 (𝓡 3) M) :
    IsOpenEmbedding (ballChartCollarCore c) :=
  ((chartPuncturedOpens c).isOpen.isOpenEmbedding_subtypeVal).comp
    ((chartPuncturedMap_isOpenEmbedding c).comp radialHomeomorph.isOpenEmbedding)

private noncomputable def ballChartCollarMap {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] (c : BallChart 3 (𝓡 3) M) : CellBoundary 3 × ℝ → M :=
  fun p => c.chart
    ((1 + ((TwoSidedCollar.realHomeomorphIoo 1 one_pos) p.2 : Set.Ioo (-1 : ℝ) 1) : ℝ) •
      (p.1 : E3))

private theorem one_add_radius_pos (t : ℝ) :
    0 < 1 + ((TwoSidedCollar.realHomeomorphIoo 1 one_pos t : Set.Ioo (-1 : ℝ) 1) : ℝ) := by
  have h := Set.mem_Ioo.mp ((TwoSidedCollar.realHomeomorphIoo 1 one_pos t : Set.Ioo (-1 : ℝ) 1).2)
  linarith [h.1]

private theorem one_add_radius_lt_one_iff (t : ℝ) :
    1 + ((TwoSidedCollar.realHomeomorphIoo 1 one_pos t : Set.Ioo (-1 : ℝ) 1) : ℝ) < 1 ↔ t < 0 := by
  have h1 : (1 + ((TwoSidedCollar.realHomeomorphIoo 1 one_pos t : Set.Ioo (-1 : ℝ) 1) : ℝ) < 1) ↔
      ((TwoSidedCollar.realHomeomorphIoo 1 one_pos t : Set.Ioo (-1 : ℝ) 1) : ℝ) < 0 := by
    constructor <;> intro h <;> linarith
  rw [h1]
  exact TwoSidedCollar.realHomeomorphIoo_neg_iff 1 one_pos t

private theorem one_add_radius_zero :
    1 + ((TwoSidedCollar.realHomeomorphIoo 1 one_pos (0 : ℝ) : Set.Ioo (-1 : ℝ) 1) : ℝ) = 1 := by
  rw [TwoSidedCollar.realHomeomorphIoo_zero]
  norm_num

private theorem ballChartCollarMap_isOpenEmbedding {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] (c : BallChart 3 (𝓡 3) M) :
    IsOpenEmbedding (ballChartCollarMap c) :=
  (ballChartCollarCore_isOpenEmbedding c).comp
    (((Homeomorph.refl (CellBoundary 3)).prodCongr
      (TwoSidedCollar.realHomeomorphIoo 1 one_pos)).isOpenEmbedding)

private noncomputable def closedCellOfBallChart {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] (c : BallChart 3 (𝓡 3) M) : ClosedCell 3 → M :=
  fun d => c.chart (d : E3)

private theorem closedCellOfBallChart_mem_chart_source {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] (c : BallChart 3 (𝓡 3) M) (d : ClosedCell 3) :
    (d : E3) ∈ c.chart.source := by
  apply c.closedBall_subset_source
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  linarith [d.2]

private theorem closedCellOfBallChart_injective {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] (c : BallChart 3 (𝓡 3) M) :
    Function.Injective (closedCellOfBallChart c) := by
  intro d e h
  exact Subtype.ext (c.chart.toPartialEquiv.injOn
    (closedCellOfBallChart_mem_chart_source c d)
    (closedCellOfBallChart_mem_chart_source c e) h)

private theorem closedCellOfBallChart_continuous {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] (c : BallChart 3 (𝓡 3) M) :
    Continuous (closedCellOfBallChart c) :=
  c.chart.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val
    (closedCellOfBallChart_mem_chart_source c)

private theorem range_cellInteriorInclusion_three :
    Set.range (cellInteriorInclusion 3) = {d : ClosedCell 3 | ‖(d : E3)‖ < 1} := by
  ext d
  constructor
  · rintro ⟨a, rfl⟩
    exact a.2
  · intro hd
    exact ⟨⟨(d : E3), hd⟩, Subtype.ext rfl⟩

private theorem embeddedCellInteriorImage_closedCellOfBallChart {M : Type u}
    [TopologicalSpace M] [ChartedSpace E3 M] (c : BallChart 3 (𝓡 3) M) :
    embeddedCellInteriorImage (closedCellOfBallChart c) = c.chart '' Metric.ball (0 : E3) 1 := by
  rw [embeddedCellInteriorImage, range_cellInteriorInclusion_three]
  ext y
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨(d : E3), (mem_ball_zero_one_iff _).mpr hd, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, le_of_lt ((mem_ball_zero_one_iff x).mp hx)⟩,
      (mem_ball_zero_one_iff x).mp hx, rfl⟩

private theorem chart_mem_chart_ball_iff {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] (c : BallChart 3 (𝓡 3) M) {x : E3}
    (hx : x ∈ c.chart.source) :
    c.chart x ∈ c.chart '' Metric.ball (0 : E3) 1 ↔ x ∈ Metric.ball (0 : E3) 1 := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hxy : x = y := c.chart.toPartialEquiv.injOn hx (c.ball_subset_source hy) hyx.symm
    rwa [hxy]
  · intro hx'
    exact ⟨x, hx', rfl⟩

private theorem ballChartCollarMap_mem_complement_iff {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] (c : BallChart 3 (𝓡 3) M) (p : CellBoundary 3 × ℝ) :
    ballChartCollarMap c p ∈ embeddedCellComplement (closedCellOfBallChart c) ↔ 0 ≤ p.2 := by
  have hsrc : (1 + ((TwoSidedCollar.realHomeomorphIoo 1 one_pos) p.2 : Set.Ioo (-1 : ℝ) 1) : ℝ) •
      (p.1 : E3) ∈ c.chart.source :=
    puncturedBallTwo_subset_chart_source c
      (radialHomeomorph_mem (p.1, (TwoSidedCollar.realHomeomorphIoo 1 one_pos) p.2))
  rw [ballChartCollarMap, embeddedCellComplement, Set.mem_compl_iff,
    embeddedCellInteriorImage_closedCellOfBallChart, chart_mem_chart_ball_iff c hsrc,
    mem_ball_zero_one_iff, norm_smul_cellBoundary p.1 _ (one_add_radius_pos p.2).le,
    one_add_radius_lt_one_iff]
  exact not_lt

private theorem ballChartCollarMap_zero {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] (c : BallChart 3 (𝓡 3) M) (b : CellBoundary 3) :
    ballChartCollarMap c (b, 0) = closedCellOfBallChart c (cellBoundaryInclusion 3 b) := by
  rw [ballChartCollarMap, closedCellOfBallChart, one_add_radius_zero, one_smul]
  rfl

private theorem isImmersionOfComplement_cellInteriorInclusion :
    Manifold.IsImmersionOfComplement Unit (𝓡 3) (𝓡 3) ∞
      (Subtype.val : CellInterior 3 → E3) := by
  have : IsManifold (𝓡 3) ∞ (CellInterior 3) :=
    @Topology.IsOpenEmbedding.isManifold_singleton ℝ E3 E3 _ _ _ _
      (𝓡 3) ∞ (CellInterior 3) _ (cellInteriorNonempty 3) Subtype.val
      ((isOpen_lt continuous_norm continuous_const).isOpenEmbedding_subtypeVal)
  intro x
  let φ : OpenPartialHomeomorph (CellInterior 3) E3 := chartAt E3 x
  let ψ : OpenPartialHomeomorph E3 E3 := chartAt E3 (x : E3)
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
    (ContinuousLinearEquiv.prodUnique ℝ E3 Unit) φ ψ ?_ ?_ ?_ ?_ ?_
  · exact mem_chart_source E3 x
  · exact mem_chart_source E3 (x : E3)
  · exact IsManifold.chart_mem_maximalAtlas x
  · exact IsManifold.chart_mem_maximalAtlas (x : E3)
  · intro z hz
    simp only [φ, ψ, Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
      ContinuousLinearEquiv.prodUnique_apply]
    exact ((chartAt E3 x).extend (𝓡 3)).right_inv hz

private theorem isSmoothEmbedding_cellInteriorInclusion :
    Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (Subtype.val : CellInterior 3 → E3) :=
  ⟨isImmersionOfComplement_cellInteriorInclusion.isImmersion,
    Topology.IsEmbedding.subtypeVal⟩

private theorem isSmoothEmbedding_closedCellOfBallChart_interior {M : Type u}
    [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    (c : BallChart 3 (𝓡 3) M) :
    Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
      (embeddedCellInteriorMap (closedCellOfBallChart c)) := by
  have hsub : Set.range (Subtype.val : CellInterior 3 → E3) ⊆ c.chart.source := by
    rintro x ⟨a, rfl⟩
    exact c.ball_subset_source ((mem_ball_zero_one_iff (a : E3)).mpr a.2)
  change Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : CellInterior 3 => c.chart (x : E3))
  exact DifferentialGeometry.Topology.isSmoothEmbedding_comp_partialDiffeomorph c.chart
      isSmoothEmbedding_cellInteriorInclusion hsub

private noncomputable def ballChartTwoSidedCellCollar {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] (c : BallChart 3 (𝓡 3) M) :
    TwoSidedCellCollar (closedCellOfBallChart c) where
  toFun := ballChartCollarMap c
  isOpenEmbedding_toFun := ballChartCollarMap_isOpenEmbedding c
  zero_eq := ballChartCollarMap_zero c
  mem_complement_iff := ballChartCollarMap_mem_complement_iff c

noncomputable def smoothEmbeddedClosedThreeCellWithCollarOfBallChart {M : Type u}
    [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    (c : BallChart 3 (𝓡 3) M) : SmoothEmbeddedClosedThreeCellWithCollar M where
  toFun := closedCellOfBallChart c
  injective_toFun := closedCellOfBallChart_injective c
  continuous_toFun := closedCellOfBallChart_continuous c
  isSmoothEmbedding_interior := isSmoothEmbedding_closedCellOfBallChart_interior c
  twoSidedCollar := ballChartTwoSidedCellCollar c

theorem smoothEmbeddedClosedThreeCellWithCollarOfBallChart_complement {M : Type u}
    [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    (c : BallChart 3 (𝓡 3) M) :
    (smoothEmbeddedClosedThreeCellWithCollarOfBallChart c).complement = c.Punctured := by
  rw [SmoothEmbeddedClosedThreeCellWithCollar.complement,
    smoothEmbeddedClosedThreeCellWithCollarOfBallChart, embeddedCellComplement,
    embeddedCellInteriorImage_closedCellOfBallChart]
  rfl

theorem smoothEmbeddedClosedThreeCellWithCollarOfBallChart_boundaryMap {M : Type u}
    [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    (c : BallChart 3 (𝓡 3) M) (b : CellBoundary 3) :
    ((smoothEmbeddedClosedThreeCellWithCollarOfBallChart c).boundaryMap b : M) =
      c.boundaryMap ⟨(b : E3), by simpa [dist_eq_norm] using b.2⟩ := rfl

noncomputable def ballChartCellComplementHomeomorph {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] (c : BallChart 3 (𝓡 3) M) :
    (smoothEmbeddedClosedThreeCellWithCollarOfBallChart c).complement ≃ₜ c.Punctured := by
  have hset : (smoothEmbeddedClosedThreeCellWithCollarOfBallChart c).complement =
      {x : M | x ∉ c.chart '' Metric.ball (0 : E3) 1} := by
    rw [SmoothEmbeddedClosedThreeCellWithCollar.complement,
      smoothEmbeddedClosedThreeCellWithCollarOfBallChart, embeddedCellComplement,
      embeddedCellInteriorImage_closedCellOfBallChart]
    rfl
  exact Homeomorph.setCongr hset

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology

open ThreeManifold

theorem BallChart.simplyConnectedSpace_iff_punctured
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (c : BallChart 3 (𝓡 3) M) :
    SimplyConnectedSpace M ↔ SimplyConnectedSpace c.Punctured := by
  let B := smoothEmbeddedClosedThreeCellWithCollarOfBallChart c
  let d := ballChartCellComplementHomeomorph c
  constructor
  · intro h
    let _ : SimplyConnectedSpace M := h
    let _ : PathConnectedSpace B.complement :=
      pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
        B.toFun B.injective_toFun B.continuous_toFun B.isSmoothEmbedding_interior
        B.twoSidedCollar
    let x : B.complement := Classical.choice inferInstance
    let e := B.fundamentalGroupComplementEquiv x
    have hpi : Subsingleton (FundamentalGroup B.complement x) :=
      ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩
    let _ : SimplyConnectedSpace B.complement :=
      (VanKampen.simplyConnectedSpace_iff_fundamentalGroup_subsingleton B.complement x).mpr hpi
    exact d.symm.toHomotopyEquiv.simplyConnectedSpace
  · intro h
    let _ : SimplyConnectedSpace c.Punctured := h
    let _ : SimplyConnectedSpace B.complement := d.toHomotopyEquiv.simplyConnectedSpace
    have hopen := isOpen_embeddedCellInteriorImage_of_isSmoothEmbedding B.toFun
      B.isSmoothEmbedding_interior
    let a := cellAdjunctionHomeomorphOfEmbeddedCell B.toFun B.injective_toFun
      B.continuous_toFun hopen
    let _ : Nonempty (CellBoundary 3) := ⟨CellAttachment.cellBoundaryThreeNorth⟩
    let _ : PathConnectedSpace (ClosedCell 3) := by
      apply (isPathConnected_iff_pathConnectedSpace
        (F := {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1})).mp
      have hcell : ({x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1} : Set _) =
          Metric.closedBall 0 1 := by ext x; simp
      change IsPathConnected {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1}
      rw [hcell]
      exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).isPathConnected
        ⟨0, by simp⟩
    let _ : PathConnectedSpace (CellAdjunctionSpace 3
        (embeddedCellBoundaryMap B.toFun B.injective_toFun)) :=
      pathConnectedSpace_adjunctionSpace (cellBoundaryInclusion 3)
        (embeddedCellBoundaryMap B.toFun B.injective_toFun)
    let _ : PathConnectedSpace M := a.surjective.pathConnectedSpace a.continuous
    let x : B.complement := Classical.choice inferInstance
    let e := B.fundamentalGroupComplementEquiv x
    have hpi : Subsingleton (FundamentalGroup M (x : M)) :=
      ⟨fun q r => e.symm.injective (Subsingleton.elim _ _)⟩
    exact (VanKampen.simplyConnectedSpace_iff_fundamentalGroup_subsingleton M (x : M)).mpr hpi

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/VanKampen/BallChartEmbeddedCellCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/ConnectedSumNeckRealization.lean ======
section


set_option autoImplicit false

open Set Topology Filter
open scoped ContinuousMap unitInterval Manifold ContDiff

noncomputable section

universe u

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Collar
open DifferentialGeometry.Topology.Manifold.Attachment

theorem connectedSumNeck_homeomorph_adjunctionSpace_of_collar
    {X Y : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    (ℓ : CellBoundary 3 → X) (r : CellBoundary 3 → Y)
    (hℓ : Continuous ℓ) (hr : Continuous r)
    (hℓinj : Function.Injective ℓ) (hrinj : Function.Injective r)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (c : CellBoundary 3 × Icc (0 : ℝ) 1 → X) (hc : Topology.IsEmbedding c)
    (hzero : ∀ b : CellBoundary 3, c (b, (0 : Icc (0 : ℝ) 1)) = ℓ b)
    (hopen : IsOpen (c '' {q | (q.2 : ℝ) < 3 / 4})) :
    Nonempty (ConnectedSumNeck ℓ r glue ≃ₜ
      AdjunctionSpace ℓ (fun b => r (glue b))) := by
  classical
  let smap : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) := intervalPush (1 / 4) (by norm_num)
  have hsmap_zero : smap (0 : Icc (0 : ℝ) 1) = (⟨1 / 4, by norm_num⟩ : Icc (0 : ℝ) 1) := by
    apply Subtype.ext
    rw [intervalPush_coe]
    norm_num
  have hsmap_inj : Function.Injective smap :=
    (strictMono_intervalPush (1 / 4) (by norm_num)).injective
  have hsmap_range : Set.range smap =
      {t : Icc (0 : ℝ) 1 | (1 / 4 : ℝ) ≤ (t : ℝ)} :=
    range_intervalPush (by norm_num)
  have hsmap_fix : ∀ t : Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ (t : ℝ) → smap t = t :=
    fun t ht => intervalPush_fixed (1 / 4) (by norm_num) t (by linarith)
  let res : X → X := rescale c hc smap
  have hrescont : Continuous res := continuous_rescale c hc smap (by norm_num) hopen hsmap_fix
  have hresinj : Function.Injective res := injective_rescale c hc smap hsmap_inj
  have hresrange : Set.range res =
      (Set.range c)ᶜ ∪ c '' {q | (1 / 4 : ℝ) ≤ (q.2 : ℝ)} :=
    range_rescale c hc smap hsmap_range
  have hc_inj : Function.Injective c := hc.injective
  let φr : CellBoundary 3 → Y := fun b => r (glue b)
  have hφrcont : Continuous φr := hr.comp glue.continuous
  have hφrinj : Function.Injective φr := hrinj.comp glue.injective
  let neckAttach : CellBoundary 3 ⊕ CellBoundary 3 → X ⊕ Y :=
    connectedSumNeckAttachingMap ℓ r glue
  have hcylmem : ∀ t : Icc (0 : ℝ) 1,
      (0 : ℝ) ≤ (1 / 4) * (1 - (t : ℝ)) ∧ (1 / 4) * (1 - (t : ℝ)) ≤ 1 :=
    fun t => ⟨by nlinarith [t.property.1, t.property.2],
      by nlinarith [t.property.1, t.property.2]⟩
  let cylHalf : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
    fun t => ⟨(1 / 4) * (1 - (t : ℝ)), hcylmem t⟩
  let cyl : CellBoundary 3 × Icc (0 : ℝ) 1 → X := fun q => c (q.1, cylHalf q.2)
  have hcyl_apply : ∀ (b : CellBoundary 3) (t : Icc (0 : ℝ) 1),
      cyl (b, t) = c (b, cylHalf t) := fun b t => rfl
  have hcylHalf_val : ∀ t : Icc (0 : ℝ) 1,
      (cylHalf t : ℝ) = (1 / 4) * (1 - (t : ℝ)) := fun t => rfl
  have hcylHalf_cont : Continuous cylHalf :=
    Continuous.subtype_mk (f := fun t : Icc (0 : ℝ) 1 => (1 / 4) * (1 - (t : ℝ)))
      (by fun_prop) (fun t => hcylmem t)
  have hcylcont : Continuous cyl :=
    hc.continuous.comp (Continuous.prodMk continuous_fst (hcylHalf_cont.comp continuous_snd))
  have hcylHalf_zero : cylHalf (0 : Icc (0 : ℝ) 1) =
      (⟨1 / 4, by norm_num⟩ : Icc (0 : ℝ) 1) := by
    apply Subtype.ext
    simp [cylHalf]
  have hcylHalf_one : cylHalf (1 : Icc (0 : ℝ) 1) = (0 : Icc (0 : ℝ) 1) := by
    apply Subtype.ext
    simp [cylHalf]
  have hres_collar : ∀ (b : CellBoundary 3) (s : Icc (0 : ℝ) 1),
      res (c (b, s)) = c (b, smap s) := fun b s => rescale_apply c hc smap (b, s)
  have hres_ell : ∀ b : CellBoundary 3,
      res (ℓ b) = c (b, (⟨1 / 4, by norm_num⟩ : Icc (0 : ℝ) 1)) := by
    intro b
    rw [← hzero b, hres_collar b, hsmap_zero]
  have hmem_range : ∀ (b : CellBoundary 3) (s : Icc (0 : ℝ) 1),
      c (b, s) ∈ Set.range res ↔ (1 / 4 : ℝ) ≤ (s : ℝ) := by
    intro b s
    rw [hresrange]
    constructor
    · rintro (h | ⟨q, hq, hqc⟩)
      · exact absurd ⟨(b, s), rfl⟩ h
      · have hq' : q = (b, s) := hc_inj hqc
        rw [hq'] at hq
        exact hq
    · intro hs
      exact Or.inr ⟨(b, s), hs, rfl⟩
  let Φ₀ : ((CellBoundary 3 × Icc (0 : ℝ) 1) ⊕ (X ⊕ Y)) → AdjunctionSpace ℓ φr
    | Sum.inl q => adjunctionCell ℓ φr (cyl q)
    | Sum.inr (Sum.inl x) => adjunctionCell ℓ φr (res x)
    | Sum.inr (Sum.inr y) => adjunctionLower φr y
  have hΦ₀cont : Continuous Φ₀ := by
    rw [continuous_sum_dom]
    constructor
    · change Continuous fun q : CellBoundary 3 × Icc (0 : ℝ) 1 => adjunctionCell ℓ φr (cyl q)
      exact (continuous_adjunctionCell ℓ φr).comp hcylcont
    · rw [continuous_sum_dom]
      constructor
      · change Continuous fun x : X => adjunctionCell ℓ φr (res x)
        exact (continuous_adjunctionCell ℓ φr).comp hrescont
      · change Continuous fun y : Y => adjunctionLower φr y
        exact continuous_adjunctionLower ℓ φr
  have hcyl_zero : ∀ b : CellBoundary 3, cyl (b, (0 : Icc (0 : ℝ) 1)) = res (ℓ b) := by
    intro b
    rw [hcyl_apply, hres_ell]
    congr 1
    exact Prod.ext rfl hcylHalf_zero
  have hcyl_one : ∀ b : CellBoundary 3, cyl (b, (1 : Icc (0 : ℝ) 1)) = ℓ b := by
    intro b
    rw [hcyl_apply, ← hzero b]
    congr 1
    exact Prod.ext rfl hcylHalf_one
  have hrel : ∀ a b : (CellBoundary 3 × Icc (0 : ℝ) 1) ⊕ (X ⊕ Y),
      adjunctionRel connectedSumNeckBoundaryInclusion neckAttach a b → Φ₀ a = Φ₀ b := by
    rintro a b ⟨s, hs | hs⟩
    · rcases hs with ⟨rfl, rfl⟩
      cases s with
      | inl u =>
        change adjunctionCell ℓ φr (cyl (u, (0 : Icc (0 : ℝ) 1))) =
          adjunctionCell ℓ φr (res (ℓ u))
        rw [hcyl_zero u]
      | inr u =>
        change adjunctionCell ℓ φr (cyl (u, (1 : Icc (0 : ℝ) 1))) =
          adjunctionLower φr (φr u)
        rw [hcyl_one u]
        exact adjunction_coherence ℓ φr u
    · rcases hs with ⟨rfl, rfl⟩
      cases s with
      | inl u =>
        change adjunctionCell ℓ φr (res (ℓ u)) =
          adjunctionCell ℓ φr (cyl (u, (0 : Icc (0 : ℝ) 1)))
        rw [hcyl_zero u]
      | inr u =>
        change adjunctionLower φr (φr u) =
          adjunctionCell ℓ φr (cyl (u, (1 : Icc (0 : ℝ) 1)))
        rw [hcyl_one u]
        exact (adjunction_coherence ℓ φr u).symm
  let Φ : ConnectedSumNeck ℓ r glue → AdjunctionSpace ℓ φr := Quot.lift Φ₀ hrel
  have hΦcont : Continuous Φ := continuous_adjunction_lift _ _ hrel hΦ₀cont
  have hlinked_zero : ∀ b : CellBoundary 3,
      Quot.mk (adjunctionRel connectedSumNeckBoundaryInclusion neckAttach)
          (Sum.inl (b, (0 : Icc (0 : ℝ) 1))) =
        Quot.mk (adjunctionRel connectedSumNeckBoundaryInclusion neckAttach)
          (Sum.inr (Sum.inl (ℓ b))) := by
    intro b
    have h1 : (Sum.inl (b, (0 : Icc (0 : ℝ) 1)) :
        (CellBoundary 3 × Icc (0 : ℝ) 1) ⊕ (X ⊕ Y)) =
        Sum.inl (connectedSumNeckBoundaryInclusion (Sum.inl b)) := by
      congr 1
    rw [h1]
    exact Quot.sound ⟨Sum.inl b, Or.inl ⟨rfl, rfl⟩⟩
  have hlinked_one : ∀ b : CellBoundary 3,
      Quot.mk (adjunctionRel connectedSumNeckBoundaryInclusion neckAttach)
          (Sum.inl (b, (1 : Icc (0 : ℝ) 1))) =
        Quot.mk (adjunctionRel connectedSumNeckBoundaryInclusion neckAttach)
          (Sum.inr (Sum.inr (φr b))) := by
    intro b
    have h1 : (Sum.inl (b, (1 : Icc (0 : ℝ) 1)) :
        (CellBoundary 3 × Icc (0 : ℝ) 1) ⊕ (X ⊕ Y)) =
        Sum.inl (connectedSumNeckBoundaryInclusion (Sum.inr b)) := by
      congr 1
    rw [h1]
    exact Quot.sound ⟨Sum.inr b, Or.inl ⟨rfl, rfl⟩⟩
  have hsurj : Function.Surjective Φ := by
    intro z
    refine Quot.inductionOn z ?_
    intro p
    rcases p with x | y
    · by_cases hx : x ∈ Set.range res
      · obtain ⟨x', rfl⟩ := hx
        exact ⟨Quot.mk _ (Sum.inr (Sum.inl x')), rfl⟩
      · have hxc : x ∈ Set.range c := by
          by_contra hc'
          exact hx (by rw [hresrange]; exact Or.inl hc')
        obtain ⟨q, hq⟩ := hxc
        obtain ⟨b, s⟩ := q
        have hs : (s : ℝ) ≤ 1 / 4 := by
          by_contra hlt
          exact hx (by rw [← hq]; exact (hmem_range b s).mpr (le_of_lt (lt_of_not_ge hlt)))
        let t : Icc (0 : ℝ) 1 := ⟨1 - 4 * (s : ℝ), by
          constructor <;> nlinarith [s.property.1, s.property.2, hs]⟩
        refine ⟨Quot.mk _ (Sum.inl (b, t)), ?_⟩
        change adjunctionCell ℓ φr (cyl (b, t)) = adjunctionCell ℓ φr x
        rw [← hq]
        refine congrArg (adjunctionCell ℓ φr) ?_
        rw [hcyl_apply]
        congr 1
        exact Prod.ext rfl (Subtype.ext (by
          change (1 / 4) * (1 - (1 - 4 * (s : ℝ))) = (s : ℝ)
          ring))
    · exact ⟨Quot.mk _ (Sum.inr (Sum.inr y)), rfl⟩
  have hinj : Function.Injective Φ := by
    intro zu zv
    refine Quot.inductionOn zu ?_
    intro u
    refine Quot.inductionOn zv ?_
    intro v h
    change Φ₀ u = Φ₀ v at h
    rcases u with q | w
    · rcases v with q' | w'
      · change adjunctionCell ℓ φr (cyl q) = adjunctionCell ℓ φr (cyl q') at h
        have h1 : cyl q = cyl q' := (adjunctionCell_injective ℓ φr hφrinj) h
        have hq : q = q' := by
          rcases q with ⟨b, s⟩
          rcases q' with ⟨b', s'⟩
          have h2 : (b, cylHalf s) = (b', cylHalf s') := hc_inj h1
          have hb : b = b' := congrArg (fun z : CellBoundary 3 × Icc (0 : ℝ) 1 => z.1) h2
          have hss : s = s' := by
            apply Subtype.ext
            have hv := congrArg Subtype.val
              (congrArg (fun z : CellBoundary 3 × Icc (0 : ℝ) 1 => z.2) h2)
            rw [hcylHalf_val, hcylHalf_val] at hv
            linarith
          rw [hb, hss]
        rw [hq]
      · rcases w' with x | y
        · change adjunctionCell ℓ φr (cyl q) = adjunctionCell ℓ φr (res x) at h
          have h1 : cyl q = res x := (adjunctionCell_injective ℓ φr hφrinj) h
          rcases q with ⟨b, s⟩
          have h1' : c (b, cylHalf s) = res x := by rw [← hcyl_apply]; exact h1
          have hmem : (1 / 4 : ℝ) ≤ (cylHalf s : ℝ) :=
            (hmem_range b (cylHalf s)).mp ⟨x, h1'.symm⟩
          have hle : (cylHalf s : ℝ) ≤ 1 / 4 := by
            rw [hcylHalf_val]; nlinarith [s.property.1]
          have hval : (cylHalf s : ℝ) = 1 / 4 := le_antisymm hle hmem
          have hsv : (s : ℝ) = 0 := by rw [hcylHalf_val] at hval; linarith
          have hs0 : s = (0 : Icc (0 : ℝ) 1) := Subtype.ext (by rw [hsv]; rfl)
          have hxell : x = ℓ b := by
            have h2 : res x = res (ℓ b) := by
              rw [← h1', hres_ell]
              congr 1
              exact Prod.ext rfl (Subtype.ext hval)
            exact hresinj h2
          rw [hs0, hxell]
          exact hlinked_zero b
        · change adjunctionCell ℓ φr (cyl q) = adjunctionLower φr y at h
          obtain ⟨b₀, hb₀, hy₀⟩ :=
            (adjunctionCell_eq_lower_iff ℓ φr hℓinj (cyl q) y).mp h
          rcases q with ⟨b, s⟩
          have h1 : c (b₀, (0 : Icc (0 : ℝ) 1)) = c (b, cylHalf s) := by
            rw [← hcyl_apply, ← hb₀, hzero b₀]
          have h2 : (b₀, (0 : Icc (0 : ℝ) 1)) = (b, cylHalf s) := hc_inj h1
          have hbb : b₀ = b := congrArg Prod.fst h2
          have hs1 : (s : ℝ) = 1 := by
            have hss : cylHalf s = (0 : Icc (0 : ℝ) 1) := (congrArg Prod.snd h2).symm
            have hv := congrArg Subtype.val hss
            rw [hcylHalf_val] at hv
            have h0 : (((0 : Icc (0 : ℝ) 1)) : ℝ) = 0 := rfl
            rw [h0] at hv
            linarith
          have hs1' : s = (1 : Icc (0 : ℝ) 1) := Subtype.ext (by rw [hs1]; rfl)
          have hy : y = φr b := by rw [← hy₀, hbb]
          rw [hs1', hy]
          exact hlinked_one b
    · rcases w with x | y
      · rcases v with q' | w'
        · change adjunctionCell ℓ φr (res x) = adjunctionCell ℓ φr (cyl q') at h
          have h1 : res x = cyl q' := (adjunctionCell_injective ℓ φr hφrinj) h
          rcases q' with ⟨b, s⟩
          have h1' : res x = c (b, cylHalf s) := h1.trans (hcyl_apply b s)
          have hmem : (1 / 4 : ℝ) ≤ (cylHalf s : ℝ) :=
            (hmem_range b (cylHalf s)).mp ⟨x, h1'⟩
          have hle : (cylHalf s : ℝ) ≤ 1 / 4 := by
            rw [hcylHalf_val]; nlinarith [s.property.1]
          have hval : (cylHalf s : ℝ) = 1 / 4 := le_antisymm hle hmem
          have hsv : (s : ℝ) = 0 := by rw [hcylHalf_val] at hval; linarith
          have hs0 : s = (0 : Icc (0 : ℝ) 1) := Subtype.ext (by rw [hsv]; rfl)
          have hxell : x = ℓ b := by
            have h2 : res x = res (ℓ b) := by
              rw [h1', hres_ell]
              congr 1
              exact Prod.ext rfl (Subtype.ext hval)
            exact hresinj h2
          rw [hs0, hxell]
          exact (hlinked_zero b).symm
        · rcases w' with x' | y'
          · change adjunctionCell ℓ φr (res x) = adjunctionCell ℓ φr (res x') at h
            have h1 : res x = res x' := (adjunctionCell_injective ℓ φr hφrinj) h
            rw [hresinj h1]
          · change adjunctionCell ℓ φr (res x) = adjunctionLower φr y' at h
            obtain ⟨b, hb, -⟩ := (adjunctionCell_eq_lower_iff ℓ φr hℓinj (res x) y').mp h
            have hmem : c (b, (0 : Icc (0 : ℝ) 1)) ∈ Set.range res :=
              ⟨x, hb.symm.trans (hzero b).symm⟩
            have hbad := (hmem_range b (0 : Icc (0 : ℝ) 1)).mp hmem
            exact absurd hbad (by norm_num)
      · rcases v with q' | w'
        · change adjunctionLower φr y = adjunctionCell ℓ φr (cyl q') at h
          obtain ⟨b₀, hb₀, hy₀⟩ :=
            (adjunctionCell_eq_lower_iff ℓ φr hℓinj (cyl q') y).mp h.symm
          rcases q' with ⟨b, s⟩
          have h1 : c (b₀, (0 : Icc (0 : ℝ) 1)) = c (b, cylHalf s) := by
            rw [← hcyl_apply, ← hb₀, hzero b₀]
          have h2 : (b₀, (0 : Icc (0 : ℝ) 1)) = (b, cylHalf s) := hc_inj h1
          have hbb : b₀ = b := congrArg Prod.fst h2
          have hs1 : (s : ℝ) = 1 := by
            have hss : cylHalf s = (0 : Icc (0 : ℝ) 1) := (congrArg Prod.snd h2).symm
            have hv := congrArg Subtype.val hss
            rw [hcylHalf_val] at hv
            have h0 : (((0 : Icc (0 : ℝ) 1)) : ℝ) = 0 := rfl
            rw [h0] at hv
            linarith
          have hs1' : s = (1 : Icc (0 : ℝ) 1) := Subtype.ext (by rw [hs1]; rfl)
          have hy : y = φr b := by rw [← hy₀, hbb]
          rw [hs1', hy]
          exact (hlinked_one b).symm
        · rcases w' with x' | y'
          · change adjunctionLower φr y = adjunctionCell ℓ φr (res x') at h
            obtain ⟨b, hb, -⟩ :=
              (adjunctionCell_eq_lower_iff ℓ φr hℓinj (res x') y).mp h.symm
            have hmem : c (b, (0 : Icc (0 : ℝ) 1)) ∈ Set.range res :=
              ⟨x', hb.symm.trans (hzero b).symm⟩
            have hbad := (hmem_range b (0 : Icc (0 : ℝ) 1)).mp hmem
            exact absurd hbad (by norm_num)
          · change adjunctionLower φr y = adjunctionLower φr y' at h
            rw [(adjunctionLower_injective ℓ φr hℓinj) h]
  let _ : T2Space (AdjunctionSpace ℓ φr) :=
    adjunction_t2Space ℓ φr hℓinj hφrinj hℓ hφrcont
  exact ⟨IsHomeomorph.homeomorph Φ
    ((isHomeomorph_iff_continuous_bijective).mpr ⟨hΦcont, hinj, hsurj⟩)⟩

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology

theorem adjunctionSpace_homeomorph_of_piece_homeomorph
    {A B X A' B' X' : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    [TopologicalSpace A'] [TopologicalSpace B'] [TopologicalSpace X']
    (i : A → B) (φ : A → X) (i' : A' → B') (φ' : A' → X')
    (eA : A ≃ₜ A') (eB : B ≃ₜ B') (eX : X ≃ₜ X')
    (hB : ∀ a, eB (i a) = i' (eA a)) (hX : ∀ a, eX (φ a) = φ' (eA a)) :
    Nonempty (AdjunctionSpace i φ ≃ₜ AdjunctionSpace i' φ') := by
  have hB' : ∀ a', eB.symm (i' a') = i (eA.symm a') := by
    intro a'
    have h1 : i' a' = eB (i (eA.symm a')) := by
      have h2 := hB (eA.symm a')
      rw [eA.apply_symm_apply] at h2
      exact h2.symm
    rw [h1, eB.symm_apply_apply]
  have hX' : ∀ a', eX.symm (φ' a') = φ (eA.symm a') := by
    intro a'
    have h1 : φ' a' = eX (φ (eA.symm a')) := by
      have h2 := hX (eA.symm a')
      rw [eA.apply_symm_apply] at h2
      exact h2.symm
    rw [h1, eX.symm_apply_apply]
  let F : B ⊕ X → AdjunctionSpace i' φ' := adjunctionMk i' φ' ∘ Sum.map eB eX
  have hF : ∀ a b, adjunctionRel i φ a b → F a = F b := by
    rintro a b ⟨s, hs | hs⟩
    · rcases hs with ⟨rfl, rfl⟩
      change adjunctionCell i' φ' (eB (i s)) = adjunctionLower φ' (eX (φ s))
      rw [hB s, hX s]
      exact adjunction_coherence i' φ' (eA s)
    · rcases hs with ⟨rfl, rfl⟩
      change adjunctionLower φ' (eX (φ s)) = adjunctionCell i' φ' (eB (i s))
      rw [hB s, hX s]
      exact (adjunction_coherence i' φ' (eA s)).symm
  let F' : B' ⊕ X' → AdjunctionSpace i φ := adjunctionMk i φ ∘ Sum.map eB.symm eX.symm
  have hF' : ∀ a b, adjunctionRel i' φ' a b → F' a = F' b := by
    rintro a b ⟨s, hs | hs⟩
    · rcases hs with ⟨rfl, rfl⟩
      change adjunctionCell i φ (eB.symm (i' s)) = adjunctionLower φ (eX.symm (φ' s))
      rw [hB' s, hX' s]
      exact adjunction_coherence i φ (eA.symm s)
    · rcases hs with ⟨rfl, rfl⟩
      change adjunctionLower φ (eX.symm (φ' s)) = adjunctionCell i φ (eB.symm (i' s))
      rw [hB' s, hX' s]
      exact (adjunction_coherence i φ (eA.symm s)).symm
  let Ψ : AdjunctionSpace i φ → AdjunctionSpace i' φ' := Quot.lift F hF
  let Ψinv : AdjunctionSpace i' φ' → AdjunctionSpace i φ := Quot.lift F' hF'
  have hFcont : Continuous F :=
    (continuous_adjunctionMk i' φ').comp (eB.continuous.sumMap eX.continuous)
  have hF'cont : Continuous F' :=
    (continuous_adjunctionMk i φ).comp (eB.symm.continuous.sumMap eX.symm.continuous)
  have hΨcont : Continuous Ψ := continuous_adjunction_lift i φ hF hFcont
  have hΨinv_cont : Continuous Ψinv := continuous_adjunction_lift i' φ' hF' hF'cont
  have hleft : Function.LeftInverse Ψinv Ψ := by
    intro z
    refine Quot.inductionOn z ?_
    intro u
    rcases u with b | x
    · change Ψinv (adjunctionCell i' φ' (eB b)) = adjunctionCell i φ b
      change adjunctionCell i φ (eB.symm (eB b)) = adjunctionCell i φ b
      rw [eB.symm_apply_apply]
    · change Ψinv (adjunctionLower φ' (eX x)) = adjunctionLower φ x
      change adjunctionLower φ (eX.symm (eX x)) = adjunctionLower φ x
      rw [eX.symm_apply_apply]
  have hright : Function.RightInverse Ψinv Ψ := by
    intro w
    refine Quot.inductionOn w ?_
    intro u
    rcases u with b | x
    · change Ψ (adjunctionCell i φ (eB.symm b)) = adjunctionCell i' φ' b
      change adjunctionCell i' φ' (eB (eB.symm b)) = adjunctionCell i' φ' b
      rw [eB.apply_symm_apply]
    · change Ψ (adjunctionLower φ (eX.symm x)) = adjunctionLower φ' x
      change adjunctionLower φ' (eX (eX.symm x)) = adjunctionLower φ' x
      rw [eX.apply_symm_apply]
  have hHom : AdjunctionSpace i φ ≃ₜ AdjunctionSpace i' φ' :=
    { toFun := Ψ
      invFun := Ψinv
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hΨcont
      continuous_invFun := hΨinv_cont }
  exact ⟨hHom⟩

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Collar
open DifferentialGeometry.Topology.Manifold.Attachment

theorem exists_collar_of_smoothEmbeddedClosedThreeCellWithCollar
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (B : SmoothEmbeddedClosedThreeCellWithCollar M) :
    ∃ col : CellBoundary 3 × Icc (0 : ℝ) 1 → B.complement,
      Topology.IsEmbedding col ∧
        (∀ b : CellBoundary 3, col (b, (0 : Icc (0 : ℝ) 1)) = B.boundaryMap b) ∧
        IsOpen (col '' {q | (q.2 : ℝ) < 3 / 4}) := by
  let col : CellBoundary 3 × Icc (0 : ℝ) 1 → B.complement := fun q =>
    ⟨B.twoSidedCollar.toFun (q.1, (q.2 : ℝ)),
      (B.twoSidedCollar.mem_complement_iff (q.1, (q.2 : ℝ))).mpr q.2.property.1⟩
  have hcol_val : ∀ q : CellBoundary 3 × Icc (0 : ℝ) 1,
      (col q : M) = B.twoSidedCollar.toFun (q.1, (q.2 : ℝ)) := fun q => rfl
  have hbase : Topology.IsEmbedding (Prod.map (id : CellBoundary 3 → CellBoundary 3)
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) :=
    Topology.IsEmbedding.id.prodMap isClosed_Icc.isClosedEmbedding_subtypeVal.isEmbedding
  have hcompeq : (Subtype.val ∘ col) =
      (B.twoSidedCollar.toFun ∘ Prod.map (id : CellBoundary 3 → CellBoundary 3)
        (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) := by
    funext q
    exact hcol_val q
  have hcomp : Topology.IsEmbedding (Subtype.val ∘ col) := by
    rw [hcompeq]
    exact B.twoSidedCollar.isOpenEmbedding_toFun.isEmbedding.comp hbase
  have hcont1 : Continuous (fun q : CellBoundary 3 × Icc (0 : ℝ) 1 =>
      B.twoSidedCollar.toFun (q.1, (q.2 : ℝ))) :=
    B.twoSidedCollar.isOpenEmbedding_toFun.continuous.comp (by fun_prop)
  have hcolcont : Continuous col :=
    Continuous.subtype_mk (f := fun q : CellBoundary 3 × Icc (0 : ℝ) 1 =>
        B.twoSidedCollar.toFun (q.1, (q.2 : ℝ))) hcont1
      (fun q => (B.twoSidedCollar.mem_complement_iff (q.1, (q.2 : ℝ))).mpr q.2.property.1)
  have hisEmb : Topology.IsEmbedding col :=
    Topology.IsEmbedding.of_comp (f := col) (g := Subtype.val) hcolcont
      continuous_subtype_val hcomp
  refine ⟨col, hisEmb, ?_, ?_⟩
  · intro b
    apply Subtype.ext
    change B.twoSidedCollar.toFun (b, (0 : ℝ)) = B.toFun (cellBoundaryInclusion 3 b)
    rw [B.twoSidedCollar.zero_eq]
  · have hW : IsOpen (B.twoSidedCollar.toFun ''
        (Set.univ ×ˢ Set.Ioo (-1 : ℝ) (3 / 4))) :=
      B.twoSidedCollar.isOpenEmbedding_toFun.isOpenMap _
        (isOpen_univ.prod isOpen_Ioo)
    have hset : col '' {q : CellBoundary 3 × Icc (0 : ℝ) 1 | (q.2 : ℝ) < 3 / 4} =
        Subtype.val ⁻¹' (B.twoSidedCollar.toFun ''
          (Set.univ ×ˢ Set.Ioo (-1 : ℝ) (3 / 4))) := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(q.1, (q.2 : ℝ)), ⟨Set.mem_univ _, by
          exact ⟨by linarith [q.2.property.1], hq⟩⟩, (hcol_val q).symm⟩
      · rintro ⟨q, hq, hpq⟩
        have hq2 : q.2 ∈ Set.Ioo (-1 : ℝ) (3 / 4) := hq.2
        have hpmem : B.twoSidedCollar.toFun q ∈ embeddedCellComplement B.toFun :=
          hpq ▸ p.2
        have hq0 : (0 : ℝ) ≤ q.2 := (B.twoSidedCollar.mem_complement_iff q).mp hpmem
        refine ⟨(q.1, ⟨q.2, hq0, le_of_lt (lt_of_lt_of_le hq2.2 (by norm_num))⟩), ?_, ?_⟩
        · show (q.2 : ℝ) < 3 / 4
          exact lt_of_lt_of_le hq2.2 (by norm_num)
        · apply Subtype.ext
          rw [hcol_val, hpq]
    rw [hset]
    exact hW.preimage continuous_subtype_val

def EmbeddedCellChartIdentification {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (B : SmoothEmbeddedClosedThreeCellWithCollar M) (c : BallChart 3 (𝓡 3) M) : Prop :=
  ∃ e : B.complement ≃ₜ c.Punctured,
    ∀ b : CellBoundary 3,
      e (B.boundaryMap b) =
        c.boundaryMap (CellAttachment.cellBoundaryThreeHomeomorphSphereTwo b)

def EmbeddedCellAttachingCompatibility {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (B : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (d : BallChart 3 (𝓡 3) N)
    (a : SphereTwo ≃ₜ SphereTwo) : Prop :=
  ∃ e : B.complement ≃ₜ d.Punctured,
    ∀ b : CellBoundary 3,
      e (B.boundaryMap (glue b)) =
        d.boundaryMap (a (CellAttachment.cellBoundaryThreeHomeomorphSphereTwo b))

theorem embeddedCellChartIdentification_smoothEmbeddedClosedThreeCellWithCollarOfBallChart
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (c : BallChart 3 (𝓡 3) M) :
    EmbeddedCellChartIdentification (smoothEmbeddedClosedThreeCellWithCollarOfBallChart c) c :=
  ⟨ballChartCellComplementHomeomorph c, fun _ => Subtype.ext rfl⟩

theorem embeddedCellAttachingCompatibility_smoothEmbeddedClosedThreeCellWithCollarOfBallChart
    {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (d : BallChart 3 (𝓡 3) N)
    (a : SphereTwo ≃ₜ SphereTwo) :
    EmbeddedCellAttachingCompatibility (smoothEmbeddedClosedThreeCellWithCollarOfBallChart d)
      (CellAttachment.cellBoundaryThreeHomeomorphSphereTwo.trans
        (a.trans CellAttachment.cellBoundaryThreeHomeomorphSphereTwo.symm))
      d a := by
  obtain ⟨e, he⟩ :=
    embeddedCellChartIdentification_smoothEmbeddedClosedThreeCellWithCollarOfBallChart d
  exact ⟨e, fun b => by
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, he, Homeomorph.apply_symm_apply]⟩

theorem embeddedCellConnectedSum_homeomorph_connectedSumQuotient
    {M N : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (c : BallChart 3 (𝓡 3) M) (d : BallChart 3 (𝓡 3) N)
    (a : SphereTwo ≃ₜ SphereTwo)
    (hM : EmbeddedCellChartIdentification BM c)
    (hN : EmbeddedCellAttachingCompatibility BN glue d a) :
    Nonempty (EmbeddedCellConnectedSum BM BN glue ≃ₜ ConnectedSumQuotient c d a) := by
  obtain ⟨eM, heM⟩ := hM
  obtain ⟨eN, heN⟩ := hN
  obtain ⟨collar, hcollar, hcollar_zero, hcollar_open⟩ :=
    exists_collar_of_smoothEmbeddedClosedThreeCellWithCollar BM
  have hopenM : IsOpen (embeddedCellInteriorImage BM.toFun) :=
    isOpen_embeddedCellInteriorImage_of_isSmoothEmbedding BM.toFun
      BM.isSmoothEmbedding_interior
  have hopenN : IsOpen (embeddedCellInteriorImage BN.toFun) :=
    isOpen_embeddedCellInteriorImage_of_isSmoothEmbedding BN.toFun
      BN.isSmoothEmbedding_interior
  have hcompM : CompactSpace BM.complement :=
    isCompact_iff_compactSpace.mp hopenM.isClosed_compl.isCompact
  have hcompN : CompactSpace BN.complement :=
    isCompact_iff_compactSpace.mp hopenN.isClosed_compl.isCompact
  let _ : CompactSpace BM.complement := hcompM
  let _ : CompactSpace BN.complement := hcompN
  have hinjM : Function.Injective BM.boundaryMap := by
    intro b b' h
    exact injective_cellBoundaryInclusion 3
      (BM.injective_toFun (congrArg Subtype.val h))
  have hinjN : Function.Injective BN.boundaryMap := by
    intro b b' h
    exact injective_cellBoundaryInclusion 3
      (BN.injective_toFun (congrArg Subtype.val h))
  obtain ⟨hneck⟩ := connectedSumNeck_homeomorph_adjunctionSpace_of_collar
    BM.boundaryMap BN.boundaryMap BM.continuous_boundaryMap BN.continuous_boundaryMap
    hinjM hinjN glue collar hcollar hcollar_zero hcollar_open
  obtain ⟨hpiece⟩ := adjunctionSpace_homeomorph_of_piece_homeomorph
    (A := CellBoundary 3) (B := BM.complement) (X := BN.complement)
    (A' := SphereTwo) (B' := c.Punctured) (X' := d.Punctured)
    BM.boundaryMap (fun b => BN.boundaryMap (glue b))
    c.boundaryMap (fun z => d.boundaryMap (a z))
    CellAttachment.cellBoundaryThreeHomeomorphSphereTwo eM eN heM heN
  exact ⟨hneck.trans (hpiece.trans (Homeomorph.refl _))⟩

example : Nonempty (ConnectedSumNeck
      (fun b : CellBoundary 3 => (b, (0 : Icc (0 : ℝ) 1)))
      (fun b : CellBoundary 3 => (b, (0 : Icc (0 : ℝ) 1)))
      (Homeomorph.refl (CellBoundary 3))
    ≃ₜ AdjunctionSpace
      (fun b : CellBoundary 3 => (b, (0 : Icc (0 : ℝ) 1)))
      (fun b : CellBoundary 3 => (b, (0 : Icc (0 : ℝ) 1)))) :=
  connectedSumNeck_homeomorph_adjunctionSpace_of_collar
    (fun b : CellBoundary 3 => (b, (0 : Icc (0 : ℝ) 1)))
    (fun b : CellBoundary 3 => (b, (0 : Icc (0 : ℝ) 1)))
    (by fun_prop) (by fun_prop)
    (fun b b' h => congrArg (fun z : CellBoundary 3 × Icc (0 : ℝ) 1 => z.1) h)
    (fun b b' h => congrArg (fun z : CellBoundary 3 × Icc (0 : ℝ) 1 => z.1) h)
    (Homeomorph.refl (CellBoundary 3)) id Topology.IsEmbedding.id
    (fun b => rfl)
    (by
      rw [Set.image_id]
      exact isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd))

theorem exists_embeddedCellConnectedSum_homeomorph_connectedSum
    (M N : ConnectedClosedOrientedManifold.{u} 3)
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M.Carrier)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N.Carrier)
    (hM : EmbeddedCellChartIdentification BM (orientedBallChart M).toBallChart)
    (hN : EmbeddedCellAttachingCompatibility BN
      (CellAttachment.cellBoundaryThreeHomeomorphSphereTwo.trans
        (boundaryAttachment.1.toHomeomorph.trans
          CellAttachment.cellBoundaryThreeHomeomorphSphereTwo.symm))
      (orientedBallChart N).toBallChart boundaryAttachment.1.toHomeomorph) :
    Nonempty (EmbeddedCellConnectedSum BM BN
      (CellAttachment.cellBoundaryThreeHomeomorphSphereTwo.trans
        (boundaryAttachment.1.toHomeomorph.trans
          CellAttachment.cellBoundaryThreeHomeomorphSphereTwo.symm)) ≃ₜ
      (connectedSum M N).Carrier) :=
  embeddedCellConnectedSum_homeomorph_connectedSumQuotient BM BN _
    (orientedBallChart M).toBallChart (orientedBallChart N).toBallChart
    boundaryAttachment.1.toHomeomorph hM hN

end DifferentialGeometry.Topology.ThreeManifold
end
end
-- ====== end DifferentialGeometry/Topology/VanKampen/ConnectedSumNeckRealization.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/FiniteConnectedSumFreeProduct.lean ======
section


set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff ContinuousMap

universe u

namespace DifferentialGeometry.Algebra.Group

noncomputable def coprodIFinConsEquivCoprod {n : ℕ} (G : Fin (n + 1) → Type u)
    [∀ i, Group (G i)] :
    Monoid.CoprodI G ≃*
      Monoid.Coprod (G 0) (Monoid.CoprodI (fun i : Fin n => G i.succ)) :=
  MonoidHom.toMulEquiv
    (Monoid.CoprodI.lift fun i => Fin.cases Monoid.Coprod.inl
      (fun j => Monoid.Coprod.inr.comp
        (Monoid.CoprodI.of (M := fun i : Fin n => G i.succ) (i := j))) i)
    (Monoid.Coprod.lift (Monoid.CoprodI.of (M := G) (i := 0))
      (Monoid.CoprodI.lift fun j => Monoid.CoprodI.of (M := G) (i := j.succ)))
    (by
      apply Monoid.CoprodI.ext_hom
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · ext g
        simp [Monoid.CoprodI.lift_of]
      · ext g
        simp [Monoid.CoprodI.lift_of])
    (by
      apply Monoid.Coprod.hom_ext
      · ext g
        simp [Monoid.CoprodI.lift_of]
      · apply Monoid.CoprodI.ext_hom
        intro j
        ext g
        simp [Monoid.CoprodI.lift_of])

noncomputable def coprodIFinOneEquiv {H : Fin 1 → Type u} [∀ i, Group (H i)] :
    Monoid.CoprodI H ≃* H 0 :=
  MonoidHom.toMulEquiv
    (Monoid.CoprodI.lift fun i =>
      (MulEquiv.cast (Subsingleton.elim i (0 : Fin 1))).toMonoidHom)
    (Monoid.CoprodI.of (M := H) (i := 0))
    (by
      apply Monoid.CoprodI.ext_hom
      intro i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst hi
      ext g
      simp [Monoid.CoprodI.lift_of])
    (by
      ext g
      simp)

end DifferentialGeometry.Algebra.Group

namespace DifferentialGeometry.Topology

instance instLocallyPathConnectedSpaceCarrier (M : ConnectedClosedOrientedManifold.{u} 3) :
    LocallyPathConnectedSpace M.Carrier :=
  Manifold.locallyPathConnectedSpace_of_modelWithCorners (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))

instance instPathConnectedSpaceCarrier (M : ConnectedClosedOrientedManifold.{u} 3) :
    PathConnectedSpace M.Carrier :=
  PathConnectedSpace.of_locallyPathConnectedSpace

noncomputable def chosenPoint (M : ConnectedClosedOrientedManifold.{u} 3) : M.Carrier :=
  Classical.choice (inferInstance : Nonempty M.Carrier)

def connectedSumBasedFreeProduct (M N : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  Nonempty (FundamentalGroup (connectedSum M N).Carrier (chosenPoint (connectedSum M N)) ≃*
    Monoid.Coprod (FundamentalGroup M.Carrier (chosenPoint M))
      (FundamentalGroup N.Carrier (chosenPoint N)))

def FiniteConnectedSumStatement (L : List (ConnectedClosedOrientedManifold.{u} 3)) : Prop :=
  ∀ (x : (i : Fin L.length) → (L.get i).Carrier)
    (y : (finiteConnectedSum L).Carrier),
    Nonempty (FundamentalGroup (finiteConnectedSum L).Carrier y ≃*
      Monoid.CoprodI (fun i : Fin L.length =>
        FundamentalGroup (L.get i).Carrier (x i)))

def FiniteConnectedSumFreeProduct : Prop :=
  ∀ L : List (ConnectedClosedOrientedManifold.{u} 3), FiniteConnectedSumStatement L

theorem finiteConnectedSumStatement_nil :
    FiniteConnectedSumStatement ([] : List (ConnectedClosedOrientedManifold.{u} 3)) := by
  intro x y
  refine ⟨?_⟩
  letI : SimplyConnectedSpace
      (finiteConnectedSum ([] : List (ConnectedClosedOrientedManifold.{u} 3))).Carrier :=
    (Homeomorph.ulift (X := SphereThree)).toHomotopyEquiv.simplyConnectedSpace
  letI : PathConnectedSpace
      (finiteConnectedSum ([] : List (ConnectedClosedOrientedManifold.{u} 3))).Carrier :=
    instPathConnectedSpaceCarrier
      (finiteConnectedSum ([] : List (ConnectedClosedOrientedManifold.{u} 3)))
  letI : Subsingleton
      (FundamentalGroup
        (finiteConnectedSum ([] : List (ConnectedClosedOrientedManifold.{u} 3))).Carrier y) :=
    inferInstance
  letI : Unique
      (FundamentalGroup
        (finiteConnectedSum ([] : List (ConnectedClosedOrientedManifold.{u} 3))).Carrier y) :=
    { default := 1, uniq := fun a => Subsingleton.elim a 1 }
  letI : Subsingleton
      (Monoid.CoprodI (fun i : Fin ([] : List (ConnectedClosedOrientedManifold.{u} 3)).length =>
        FundamentalGroup (([] : List (ConnectedClosedOrientedManifold.{u} 3)).get i).Carrier (x i))) :=
    (DifferentialGeometry.Algebra.Group.coprodI_subsingleton_iff _).mpr
      (fun i => Fin.elim0 i)
  letI : Unique
      (Monoid.CoprodI (fun i : Fin ([] : List (ConnectedClosedOrientedManifold.{u} 3)).length =>
        FundamentalGroup (([] : List (ConnectedClosedOrientedManifold.{u} 3)).get i).Carrier (x i))) :=
    { default := 1, uniq := fun a => Subsingleton.elim a 1 }
  exact MulEquiv.ofUnique

theorem finiteConnectedSumStatement_singleton (M : ConnectedClosedOrientedManifold.{u} 3) :
    FiniteConnectedSumStatement [M] := by
  intro x y
  refine ⟨?_⟩
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y (x 0)).trans
    (DifferentialGeometry.Algebra.Group.coprodIFinOneEquiv
      (H := fun i : Fin 1 =>
        FundamentalGroup (((M :: []) : List (ConnectedClosedOrientedManifold.{u} 3)).get i).Carrier
          (x i))).symm

theorem finiteConnectedSumFreeProduct_of_connectedSumBased
    (h : ∀ M N : ConnectedClosedOrientedManifold.{u} 3, connectedSumBasedFreeProduct M N) :
    FiniteConnectedSumFreeProduct.{u} := by
  intro L
  induction L with
  | nil =>
      exact finiteConnectedSumStatement_nil
  | cons M R ih =>
      cases R with
      | nil =>
          exact finiteConnectedSumStatement_singleton M
      | cons N R' =>
          intro x y
          refine ⟨?_⟩
          let q : (finiteConnectedSum (N :: R')).Carrier :=
            Classical.choice (inferInstance : Nonempty (finiteConnectedSum (N :: R')).Carrier)
          let xtail : (i : Fin (N :: R').length) → ((N :: R').get i).Carrier :=
            fun i => x i.succ
          have hbase := (h M (finiteConnectedSum (N :: R'))).some
          have hM := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y
              (chosenPoint (connectedSum M (finiteConnectedSum (N :: R'))))).trans
            (hbase.trans
              ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
                  (chosenPoint M) (x 0)).coprodCongr
                (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
                  (chosenPoint (finiteConnectedSum (N :: R'))) q)))
          have htail := (ih xtail q).some
          exact hM.trans
            (((MulEquiv.refl (FundamentalGroup M.Carrier (x 0))).coprodCongr htail).trans
              (DifferentialGeometry.Algebra.Group.coprodIFinConsEquivCoprod
                (G := fun i : Fin (M :: N :: R').length =>
                  FundamentalGroup ((M :: N :: R').get i).Carrier (x i))).symm)

theorem finiteConnectedSumFreeProduct_of_connectedSum
    (h : ∀ (M N : ConnectedClosedOrientedManifold.{u} 3) (p : M.Carrier) (q : N.Carrier)
      (z : (connectedSum M N).Carrier),
      Nonempty (FundamentalGroup (connectedSum M N).Carrier z ≃*
        Monoid.Coprod (FundamentalGroup M.Carrier p) (FundamentalGroup N.Carrier q))) :
    FiniteConnectedSumFreeProduct.{u} :=
  finiteConnectedSumFreeProduct_of_connectedSumBased fun M N => h M N _ _ _

theorem finiteConnectedSum_freeProduct_of_connectedSumBased
    (h : ∀ M N : ConnectedClosedOrientedManifold.{u} 3, connectedSumBasedFreeProduct M N) :
    ∀ (L : List (ConnectedClosedOrientedManifold.{u} 3))
      (x : (i : Fin L.length) → (L.get i).Carrier)
      (y : (finiteConnectedSum L).Carrier),
      Nonempty (FundamentalGroup (finiteConnectedSum L).Carrier y ≃*
        Monoid.CoprodI (fun i : Fin L.length =>
          FundamentalGroup (L.get i).Carrier (x i))) :=
  finiteConnectedSumFreeProduct_of_connectedSumBased h

theorem connectedSumBasedFreeProduct_of_open_cover
    (h : ∀ (M N : ConnectedClosedOrientedManifold.{u} 3),
      ∃ (BM : ThreeManifold.SmoothEmbeddedClosedThreeCellWithCollar M.Carrier)
        (BN : ThreeManifold.SmoothEmbeddedClosedThreeCellWithCollar N.Carrier)
        (U V : Set (connectedSum M N).Carrier),
        IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧
          chosenPoint (connectedSum M N) ∈ U ∩ V ∧
          Nonempty (BM.complement ≃ₕ U) ∧ Nonempty (BN.complement ≃ₕ V) ∧
          SimplyConnectedSpace (↑(U ∩ V))) :
    ∀ M N : ConnectedClosedOrientedManifold.{u} 3,
      connectedSumBasedFreeProduct M N := by
  intro M N
  obtain ⟨BM, BN, U, V, hU, hV, hUV, hx, ⟨eU⟩, ⟨eV⟩, hUVsconn⟩ := h M N
  refine ⟨?_⟩
  letI : PathConnectedSpace BM.complement :=
    ThreeManifold.pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
      BM.toFun BM.injective_toFun BM.continuous_toFun BM.isSmoothEmbedding_interior
      BM.twoSidedCollar
  letI : PathConnectedSpace BN.complement :=
    ThreeManifold.pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
      BN.toFun BN.injective_toFun BN.continuous_toFun BN.isSmoothEmbedding_interior
      BN.twoSidedCollar
  let k₀ : BM.complement := Classical.choice (inferInstance : Nonempty BM.complement)
  let l₀ : BN.complement := Classical.choice (inferInstance : Nonempty BN.complement)
  have hUpath : PathConnectedSpace U := ThreeManifold.pathConnectedSpace_of_homotopyEquiv eU
  have hVpath : PathConnectedSpace V := ThreeManifold.pathConnectedSpace_of_homotopyEquiv eV
  letI := hUpath
  letI := hVpath
  letI := hUVsconn
  refine ((DifferentialGeometry.Topology.VanKampen.fundamentalGroupEquivFreeProductOfHomotopyEquivOfConnectors
      U V hU hV hUV (chosenPoint (connectedSum M N)) hx k₀ l₀ eU
      (PathConnectedSpace.joined (VanKampen.leftBasepoint U (chosenPoint (connectedSum M N)) hx.1)
        (eU k₀)).somePath eV
      (PathConnectedSpace.joined (VanKampen.rightBasepoint V (chosenPoint (connectedSum M N)) hx.2)
        (eV l₀)).somePath).symm.trans
    ((ThreeManifold.fundamentalGroupSourceFreeProductEquivCoprod k₀ l₀).trans
      ((BM.fundamentalGroupComplementEquiv k₀).coprodCongr
        (BN.fundamentalGroupComplementEquiv l₀)))).trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (k₀ : M.Carrier)
        (chosenPoint M)).coprodCongr
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (l₀ : N.Carrier)
        (chosenPoint N)))

theorem connectedSumBasedFreeProduct_of_neck_realization
    (h : ∀ (M N : ConnectedClosedOrientedManifold.{u} 3),
      ∃ (BM : ThreeManifold.SmoothEmbeddedClosedThreeCellWithCollar M.Carrier)
        (BN : ThreeManifold.SmoothEmbeddedClosedThreeCellWithCollar N.Carrier)
        (glue : CellBoundary 3 ≃ₜ CellBoundary 3),
        Nonempty (ThreeManifold.EmbeddedCellConnectedSum BM BN glue ≃ₜ
          (connectedSum M N).Carrier)) :
    ∀ M N : ConnectedClosedOrientedManifold.{u} 3,
      connectedSumBasedFreeProduct M N := by
  intro M N
  obtain ⟨BM, BN, glue, ⟨φ⟩⟩ := h M N
  let b : CellBoundary 3 := ThreeManifold.connectedSumNeckBoundaryBasepoint
  refine ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
      (φ (ThreeManifold.connectedSumNeckMidpoint BM.boundaryMap BN.boundaryMap glue b))
      (chosenPoint (connectedSum M N))).symm.trans
    (((ThreeManifold.fundamentalGroupEquivConnectedSum BM BN glue b).trans
      (DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
        φ.toHomotopyEquiv
        (ThreeManifold.connectedSumNeckMidpoint BM.boundaryMap BN.boundaryMap glue b)
        (φ (ThreeManifold.connectedSumNeckMidpoint BM.boundaryMap BN.boundaryMap glue b))
        rfl)).symm.trans
      ((ThreeManifold.fundamentalGroupSourceFreeProductEquivCoprod
          (BM.boundaryMap b : M.Carrier) (BN.boundaryMap (glue b) : N.Carrier)).trans
        ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
            (BM.boundaryMap b : M.Carrier) (chosenPoint M)).coprodCongr
          (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
            (BN.boundaryMap (glue b) : N.Carrier) (chosenPoint N)))))⟩

theorem fundamentalGroup_connectedSum_freeProduct
    (M N : ConnectedClosedOrientedManifold.{u} 3) :
    connectedSumBasedFreeProduct M N :=
  connectedSumBasedFreeProduct_of_neck_realization
    (fun M N =>
      ⟨ThreeManifold.smoothEmbeddedClosedThreeCellWithCollarOfBallChart
          (orientedBallChart M).toBallChart,
        ThreeManifold.smoothEmbeddedClosedThreeCellWithCollarOfBallChart
          (orientedBallChart N).toBallChart,
        CellAttachment.cellBoundaryThreeHomeomorphSphereTwo.trans
          (boundaryAttachment.1.toHomeomorph.trans
            CellAttachment.cellBoundaryThreeHomeomorphSphereTwo.symm),
        ThreeManifold.exists_embeddedCellConnectedSum_homeomorph_connectedSum M N _ _
          (ThreeManifold.embeddedCellChartIdentification_smoothEmbeddedClosedThreeCellWithCollarOfBallChart
            (orientedBallChart M).toBallChart)
          (ThreeManifold.embeddedCellAttachingCompatibility_smoothEmbeddedClosedThreeCellWithCollarOfBallChart
            (orientedBallChart N).toBallChart
            boundaryAttachment.1.toHomeomorph)⟩)
    M N

theorem fundamentalGroup_finiteConnectedSum_freeProduct :
    FiniteConnectedSumFreeProduct.{u} :=
  finiteConnectedSumFreeProduct_of_connectedSumBased
    fundamentalGroup_connectedSum_freeProduct

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/VanKampen/FiniteConnectedSumFreeProduct.lean ======
