-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/LoopSpace/HigherConnectivity.lean, DifferentialGeometry/Topology/LoopSpace/FamilyAdjunction.lean, DifferentialGeometry/Topology/LoopSpace/CircleCurry.lean, DifferentialGeometry/Topology/LoopSpace/CircleCurryFamilies.lean, DifferentialGeometry/Topology/LoopSpace/AdjunctionTransport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.LoopSpace.FiberNaturality
import Submission.DG.External.CanonicalTopology.Topology.LoopSpace.SimplyConnectedTarget
import Submission.DG.Topology.LoopSpace.Family
import Submission.DG.Topology.Homotopy.SphereNaturality
import Submission.DG.Topology.Homotopy.TransportComposition

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/LoopSpace/HigherConnectivity.lean ======
section









noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]


theorem piOne_subsingleton_of_simplyConnected (x : X) :
    Subsingleton (HomotopyGroup (Fin 1) X x) :=
  (HomotopyGroup.pi1EquivFundamentalGroup (x := x)).injective.subsingleton


theorem basedCircle_pathConnected (x : X) : PathConnectedSpace (basedCircleLoop x) := by
  let := piOne_subsingleton_of_simplyConnected x
  let := genLoop_pathConnected_of_subsingleton (N := Fin 1) x
  exact (genLoopCircleHomeomorph x).surjective.pathConnectedSpace
    (genLoopCircleHomeomorph x).continuous


theorem basedCircle_simplyConnected_of_piTwo (x : X)
    [Subsingleton (HomotopyGroup (Fin 2) X x)] :
    SimplyConnectedSpace (basedCircleLoop x) := by
  let := basedCircle_pathConnected x
  let : Subsingleton
      (HomotopyGroup (Fin 1) (basedCircleLoop x) (basedCircleConstant x)) :=
    (basedCirclePiOneMulEquiv x).injective.subsingleton
  exact simplyConnected_of_subsingleton_piOne (basedCircleConstant x)





theorem freeLoop_simplyConnected_of_piTwo (x : X)
    [Subsingleton (HomotopyGroup (Fin 2) X x)] : SimplyConnectedSpace (freeLoop X) := by
  let := piOne_subsingleton_of_simplyConnected x
  let : Subsingleton (HomotopyGroup (Fin 1 ⊕ Fin 1) X x) :=
    (homotopyGroupReindexMulEquiv (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) x).injective.subsingleton
  let := genLoop_simplyConnected_of_subsingleton (N := Fin 1) x
  have hs : Subsingleton (HomotopyGroup (Fin 1) (freeLoop X) (FreeLoop.constants x)) := by
    constructor
    intro a b
    induction a using Quotient.inductionOn with
    | h p =>
      induction b using Quotient.inductionOn with
      | h q =>
        apply Quotient.sound
        apply (genLoopFreeLoopHomeomorph_homotopic_iff x p q).mp
        exact (FreeLoop.homotopic_iff_joined _ _).mpr (joined_freeLoops _ _)
  exact simplyConnected_of_subsingleton_piOne (FreeLoop.constants x)



theorem contractibleLoop_simplyConnected_of_piTwo (x : X)
    [Subsingleton (HomotopyGroup (Fin 2) X x)] :
    SimplyConnectedSpace (contractibleLoop X) := by
  let := freeLoop_simplyConnected_of_piTwo x
  exact (contractibleLoopHomeomorphFreeLoop X).toHomotopyEquiv.simplyConnectedSpace

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/HigherConnectivity.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/FamilyAdjunction.lean ======
section









noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  [SimplyConnectedSpace P] [SimplyConnectedSpace Q]



def freeLoopContractiblePiTwoMulEquiv (q : Q) :
    HomotopyGroup (Fin 2) (freeLoop Q) (FreeLoop.constants q) ≃*
      HomotopyGroup (Fin 2) (contractibleLoop Q) (ContractibleLoop.constants q) :=
  homotopyGroupBasedHomeomorphMulEquiv (contractibleLoopHomeomorphFreeLoop Q).symm
    (FreeLoop.constants q) (ContractibleLoop.constants q) rfl



def piThreeContractibleLoopPiTwoMulEquiv (q : Q)
    [Subsingleton (HomotopyGroup (Fin 2) Q q)] :
    HomotopyGroup (Fin 3) Q q ≃*
      HomotopyGroup (Fin 2) (contractibleLoop Q) (ContractibleLoop.constants q) :=
  (piThreeFreeLoopPiTwoMulEquiv q).trans (freeLoopContractiblePiTwoMulEquiv q)



def piThreeLoopFamilyEquiv (q : Q) [Subsingleton (HomotopyGroup (Fin 2) Q q)] :
    HomotopyGroup (Fin 3) Q q ≃ loopFamilyClass Q := by
  let := contractibleLoop_simplyConnected_of_piTwo q
  exact (piThreeContractibleLoopPiTwoMulEquiv q).toEquiv.trans
    (homotopyGroupFreeSphereEquiv 1 (ContractibleLoop.constants q))


theorem piThreeLoopFamilyEquiv_one (q : Q) [Subsingleton (HomotopyGroup (Fin 2) Q q)] :
    piThreeLoopFamilyEquiv q 1 = LoopFamily.nullClass q := by
  change homotopyGroupToFreeSphere 1 (ContractibleLoop.constants q)
    (piThreeContractibleLoopPiTwoMulEquiv q 1) = _
  rw [map_one]
  exact homotopyGroupToFreeSphere_one 1 (ContractibleLoop.constants q)


theorem piThreeLoopFamilyEquiv_ne_null_iff (q : Q)
    [Subsingleton (HomotopyGroup (Fin 2) Q q)] (a : HomotopyGroup (Fin 3) Q q) :
    piThreeLoopFamilyEquiv q a ≠ LoopFamily.nullClass q ↔ a ≠ 1 := by
  rw [← piThreeLoopFamilyEquiv_one q]
  exact not_congr (piThreeLoopFamilyEquiv q).injective.eq_iff


theorem freeLoopContractiblePiTwoMulEquiv_natural (f : C(P, Q)) (p : P)
    (a : HomotopyGroup (Fin 2) (freeLoop P) (FreeLoop.constants p)) :
    freeLoopContractiblePiTwoMulEquiv (f p)
      (homotopyGroupBasedMap (FreeLoop.postcompose f) (FreeLoop.constants p)
        (FreeLoop.constants (f p)) rfl a) =
      homotopyGroupBasedMap (ContractibleLoop.postcompose f) (ContractibleLoop.constants p)
        (ContractibleLoop.constants (f p)) rfl (freeLoopContractiblePiTwoMulEquiv p a) := by
  induction a using Quotient.inductionOn with
  | h Γ => rfl


theorem piThreeContractibleLoopPiTwoMulEquiv_natural (f : C(P, Q)) (p : P)
    [Subsingleton (HomotopyGroup (Fin 2) P p)]
    [Subsingleton (HomotopyGroup (Fin 2) Q (f p))] (a : HomotopyGroup (Fin 3) P p) :
    piThreeContractibleLoopPiTwoMulEquiv (f p) (homotopyGroupMap f p a) =
      homotopyGroupBasedMap (ContractibleLoop.postcompose f) (ContractibleLoop.constants p)
        (ContractibleLoop.constants (f p)) rfl (piThreeContractibleLoopPiTwoMulEquiv p a) := by
  change freeLoopContractiblePiTwoMulEquiv (f p)
      (piThreeFreeLoopPiTwoMulEquiv (f p) (homotopyGroupMap f p a)) = _
  rw [piThreeFreeLoopPiTwoMulEquiv_natural, freeLoopContractiblePiTwoMulEquiv_natural]
  rfl



theorem piThreeLoopFamilyEquiv_natural (f : C(P, Q)) (p : P)
    [Subsingleton (HomotopyGroup (Fin 2) P p)]
    [Subsingleton (HomotopyGroup (Fin 2) Q (f p))] (a : HomotopyGroup (Fin 3) P p) :
    piThreeLoopFamilyEquiv (f p) (homotopyGroupMap f p a) =
      LoopFamily.postcompose f (piThreeLoopFamilyEquiv p a) := by
  change homotopyGroupToFreeSphere 1 (ContractibleLoop.constants (f p))
      (piThreeContractibleLoopPiTwoMulEquiv (f p) (homotopyGroupMap f p a)) = _
  rw [piThreeContractibleLoopPiTwoMulEquiv_natural]
  exact homotopyGroupToFreeSphere_natural 1 (ContractibleLoop.postcompose f)
    (ContractibleLoop.constants p) (ContractibleLoop.constants (f p)) rfl
      (piThreeContractibleLoopPiTwoMulEquiv p a)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/FamilyAdjunction.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/CircleCurry.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {Q : Type*} [TopologicalSpace Q]


def cubeCircleCoordinates (n : ℕ) (v : Fin (n + 1) → unitInterval) (s : unitInterval) :
    Fin (n + 2) → unitInterval :=
  Sum.elim v (fun _ : Fin 1 => s) ∘ (finSumFinEquiv : Fin (n + 1) ⊕ Fin 1 ≃ Fin (n + 2)).symm


theorem continuous_cubeCircleCoordinates (n : ℕ) :
    Continuous (fun z : (Fin (n + 1) → unitInterval) × unitInterval =>
      cubeCircleCoordinates n z.1 z.2) := by
  apply continuous_pi
  intro i
  unfold cubeCircleCoordinates
  simp only [Function.comp_apply]
  cases (finSumFinEquiv : Fin (n + 1) ⊕ Fin 1 ≃ Fin (n + 2)).symm i with
  | inl j => exact (continuous_apply j).comp continuous_fst
  | inr j => exact continuous_snd


theorem cubeCircleCoordinates_boundary (n : ℕ) (v : Fin (n + 1) → unitInterval)
    (hv : v ∈ Cube.boundary (Fin (n + 1))) (s : unitInterval) :
    cubeCircleCoordinates n v s ∈ Cube.boundary (Fin (n + 2)) := by
  obtain ⟨i, hi⟩ := hv
  refine ⟨(finSumFinEquiv : Fin (n + 1) ⊕ Fin 1 ≃ Fin (n + 2)) (Sum.inl i), ?_⟩
  simpa only [cubeCircleCoordinates, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl] using hi


def genLoopCircleUncurryHomeomorph (n : ℕ) (q : Q) :
    GenLoop (Fin (n + 1)) (basedCircleLoop q) (basedCircleConstant q) ≃ₜ
      GenLoop (Fin (n + 2)) Q q :=
  ((genLoopBasedHomeomorph (genLoopCircleHomeomorph q).symm
    (basedCircleConstant q) GenLoop.const (genLoopCircleHomeomorph_symm_constant q)).trans
      (GenLoop.genLoopGenLoopEquiv q)).trans
        (GenLoop.congr q (finSumFinEquiv : Fin (n + 1) ⊕ Fin 1 ≃ Fin (n + 2)))


def genLoopCircleCurry (n : ℕ) (q : Q) (Γ : GenLoop (Fin (n + 2)) Q q) :
    GenLoop (Fin (n + 1)) (basedCircleLoop q) (basedCircleConstant q) :=
  (genLoopCircleUncurryHomeomorph n q).symm Γ



theorem genLoopCircleCurry_coe (n : ℕ) (q : Q) (Γ : GenLoop (Fin (n + 2)) Q q)
    (v : Fin (n + 1) → unitInterval) (s : unitInterval) :
    (genLoopCircleCurry n q Γ v).val (s.val : loopCircle) = Γ (cubeCircleCoordinates n v s) := by
  exact pathToCircle_coe _ s


theorem basedCirclePiTwoMulEquiv_uncurry_mk (q : Q)
    (Γ : GenLoop (Fin 2) (basedCircleLoop q) (basedCircleConstant q)) :
    basedCirclePiTwoMulEquiv q ⟦Γ⟧ = ⟦genLoopCircleUncurryHomeomorph 1 q Γ⟧ := rfl


theorem basedCirclePiTwoMulEquiv_symm_mk (q : Q) (Γ : GenLoop (Fin 3) Q q) :
    (basedCirclePiTwoMulEquiv q).symm ⟦Γ⟧ = ⟦genLoopCircleCurry 1 q Γ⟧ := by
  apply (basedCirclePiTwoMulEquiv q).injective
  have hr := (basedCirclePiTwoMulEquiv_uncurry_mk q (genLoopCircleCurry 1 q Γ)).trans
    (congrArg (fun r : GenLoop (Fin 3) Q q => (⟦r⟧ : HomotopyGroup (Fin 3) Q q))
      ((genLoopCircleUncurryHomeomorph 1 q).apply_symm_apply Γ))
  exact ((basedCirclePiTwoMulEquiv q).apply_symm_apply
    (⟦Γ⟧ : HomotopyGroup (Fin 3) Q q)).trans hr.symm

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/CircleCurry.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/CircleCurryFamilies.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {K Q : Type*} [TopologicalSpace K] [TopologicalSpace Q]



theorem continuous_genLoopCircleCurry_family (n : ℕ) (b : K → Q)
    (Γ : ∀ k, GenLoop (Fin (n + 2)) Q (b k))
    (hΓ : Continuous (fun z : K × (Fin (n + 2) → unitInterval) => Γ z.1 z.2)) :
    Continuous (fun z : K × (Fin (n + 1) → unitInterval) =>
      (genLoopCircleCurry n (b z.1) (Γ z.1) z.2).val) := by
  apply continuous_of_continuous_uncurry
  apply (unitInterval_to_loopCircle_prod_quotient (K × (Fin (n + 1) → unitInterval))).continuous_iff.mpr
  have hc : Continuous (fun z : (K × (Fin (n + 1) → unitInterval)) × unitInterval =>
      Γ z.1.1 (cubeCircleCoordinates n z.1.2 z.2)) :=
    hΓ.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_cubeCircleCoordinates n).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  apply hc.congr
  intro z
  exact (genLoopCircleCurry_coe n (b z.1.1) (Γ z.1.1) z.1.2 z.2).symm


def circleCurryFreeGenLoop (n : ℕ) (q : Q) (Γ : GenLoop (Fin (n + 2)) Q q) :
    GenLoop (Fin (n + 1)) (freeLoop Q) (FreeLoop.constants q) :=
  genLoopBasedMap (basedCircleInclusion q) (basedCircleConstant q) (FreeLoop.constants q) rfl
    (genLoopCircleCurry n q Γ)


theorem circleCurryFreeGenLoop_coe (n : ℕ) (q : Q) (Γ : GenLoop (Fin (n + 2)) Q q)
    (v : Fin (n + 1) → unitInterval) (s : unitInterval) :
    circleCurryFreeGenLoop n q Γ v (s.val : loopCircle) = Γ (cubeCircleCoordinates n v s) :=
  genLoopCircleCurry_coe n q Γ v s



def cubePathExtensionSlice (n : ℕ) {x y : Q} (p : Path x y)
    (Γ : GenLoop (Fin (n + 1)) Q x) (t : unitInterval) : GenLoop (Fin (n + 1)) Q (p t) :=
  ⟨⟨fun v => cubePathExtension n p Γ (t, v),
    (continuous_cubePathExtension n p Γ).comp (continuous_const.prodMk continuous_id)⟩,
      cubePathExtension_boundary n p Γ t⟩



def circleCurryExtension (n : ℕ) {x y : Q} (p : Path x y)
    (Γ : GenLoop (Fin (n + 2)) Q x) :
    C(unitInterval × (Fin (n + 1) → unitInterval), freeLoop Q) :=
  ⟨fun z => (genLoopCircleCurry n (p z.1) (cubePathExtensionSlice (n + 1) p Γ z.1) z.2).val,
    continuous_genLoopCircleCurry_family n p (cubePathExtensionSlice (n + 1) p Γ)
      (continuous_cubePathExtension (n + 1) p Γ)⟩


theorem circleCurryExtension_zero (n : ℕ) {x y : Q} (p : Path x y)
    (Γ : GenLoop (Fin (n + 2)) Q x) (v : Fin (n + 1) → unitInterval) :
    circleCurryExtension n p Γ (0, v) = circleCurryFreeGenLoop n x Γ v := by
  ext θ
  obtain ⟨s, rfl⟩ := unitInterval_to_loopCircle_surjective θ
  change (genLoopCircleCurry n (p 0) (cubePathExtensionSlice (n + 1) p Γ 0) v).val
    (s.val : loopCircle) = _
  rw [genLoopCircleCurry_coe, circleCurryFreeGenLoop_coe]
  exact cubePathExtension_zero (n + 1) p Γ _


theorem circleCurryExtension_one (n : ℕ) {x y : Q} (p : Path x y)
    (Γ : GenLoop (Fin (n + 2)) Q x) (v : Fin (n + 1) → unitInterval) :
    circleCurryExtension n p Γ (1, v) =
      circleCurryFreeGenLoop n y (genLoopTransport (n + 1) p Γ) v := by
  ext θ
  obtain ⟨s, rfl⟩ := unitInterval_to_loopCircle_surjective θ
  change (genLoopCircleCurry n (p 1) (cubePathExtensionSlice (n + 1) p Γ 1) v).val
    (s.val : loopCircle) = _
  rw [genLoopCircleCurry_coe, circleCurryFreeGenLoop_coe]
  rfl



theorem circleCurryExtension_boundary (n : ℕ) {x y : Q} (p : Path x y)
    (Γ : GenLoop (Fin (n + 2)) Q x) (t : unitInterval)
    (v : Fin (n + 1) → unitInterval) (hv : v ∈ Cube.boundary (Fin (n + 1))) :
    circleCurryExtension n p Γ (t, v) = FreeLoop.constants (p t) := by
  ext θ
  obtain ⟨s, rfl⟩ := unitInterval_to_loopCircle_surjective θ
  change (genLoopCircleCurry n (p t) (cubePathExtensionSlice (n + 1) p Γ t) v).val
    (s.val : loopCircle) = p t
  rw [genLoopCircleCurry_coe]
  exact cubePathExtension_boundary (n + 1) p Γ t _ (cubeCircleCoordinates_boundary n v hv s)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/CircleCurryFamilies.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/AdjunctionTransport.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {Q : Type*} [TopologicalSpace Q] {x y : Q}



theorem circleCurryFreeGenLoop_transport_homotopic (n : ℕ) (p : Path x y)
    (Γ : GenLoop (Fin (n + 2)) Q x) :
    GenLoop.Homotopic (circleCurryFreeGenLoop n y (genLoopTransport (n + 1) p Γ))
      (genLoopTransport n (p.map FreeLoop.constants.continuous) (circleCurryFreeGenLoop n x Γ)) :=
  genLoopTransport_extension_unique n (p.map FreeLoop.constants.continuous)
    (circleCurryFreeGenLoop n x Γ) _ (circleCurryExtension n p Γ)
    (circleCurryExtension_zero n p Γ) (circleCurryExtension_one n p Γ)
    (circleCurryExtension_boundary n p Γ)


theorem piThreeFreeLoopPiTwoMulEquiv_mk (q : Q)
    [Subsingleton (HomotopyGroup (Fin 2) Q q)] (Γ : GenLoop (Fin 3) Q q) :
    piThreeFreeLoopPiTwoMulEquiv q ⟦Γ⟧ = ⟦circleCurryFreeGenLoop 1 q Γ⟧ := by
  exact congrArg (basedCircleInclusionHom q) (basedCirclePiTwoMulEquiv_symm_mk q Γ)



theorem piThreeFreeLoopPiTwoMulEquiv_transport (p : Path x y)
    [Subsingleton (HomotopyGroup (Fin 2) Q x)]
    [Subsingleton (HomotopyGroup (Fin 2) Q y)] (a : HomotopyGroup (Fin 3) Q x) :
    piThreeFreeLoopPiTwoMulEquiv y (homotopyGroupTransport 2 p a) =
      homotopyGroupTransport 1 (p.map FreeLoop.constants.continuous)
        (piThreeFreeLoopPiTwoMulEquiv x a) := by
  induction a using Quotient.inductionOn with
  | h Γ =>
    have hc : (⟦circleCurryFreeGenLoop 1 y (genLoopTransport 2 p Γ)⟧ :
        HomotopyGroup (Fin 2) (freeLoop Q) (FreeLoop.constants y)) =
        ⟦genLoopTransport 1 (p.map FreeLoop.constants.continuous) (circleCurryFreeGenLoop 1 x Γ)⟧ :=
      Quotient.sound (circleCurryFreeGenLoop_transport_homotopic 1 p Γ)
    exact (piThreeFreeLoopPiTwoMulEquiv_mk y (genLoopTransport 2 p Γ)).trans
      (hc.trans (congrArg (homotopyGroupTransport 1 (p.map FreeLoop.constants.continuous))
        (piThreeFreeLoopPiTwoMulEquiv_mk x Γ)).symm)


theorem freeLoopContractiblePiTwoMulEquiv_transport [SimplyConnectedSpace Q]
    (p : Path x y) (a : HomotopyGroup (Fin 2) (freeLoop Q) (FreeLoop.constants x)) :
    freeLoopContractiblePiTwoMulEquiv y
      (homotopyGroupTransport 1 (p.map FreeLoop.constants.continuous) a) =
      homotopyGroupTransport 1 (p.map ContractibleLoop.constants.continuous)
        (freeLoopContractiblePiTwoMulEquiv x a) := by
  induction a using Quotient.inductionOn with
  | h Γ =>
    let f : C(freeLoop Q, contractibleLoop Q) :=
      ⟨(contractibleLoopHomeomorphFreeLoop Q).symm,
        (contractibleLoopHomeomorphFreeLoop Q).symm.continuous⟩
    exact congrArg (fun r : GenLoop (Fin 2) (contractibleLoop Q) (ContractibleLoop.constants y) =>
      (⟦r⟧ : HomotopyGroup (Fin 2) (contractibleLoop Q) (ContractibleLoop.constants y)))
      (genLoopTransport_natural 1 f (p.map FreeLoop.constants.continuous) Γ).symm



theorem piThreeContractibleLoopPiTwoMulEquiv_transport [SimplyConnectedSpace Q]
    (p : Path x y) [Subsingleton (HomotopyGroup (Fin 2) Q x)]
    [Subsingleton (HomotopyGroup (Fin 2) Q y)] (a : HomotopyGroup (Fin 3) Q x) :
    piThreeContractibleLoopPiTwoMulEquiv y (homotopyGroupTransport 2 p a) =
      homotopyGroupTransport 1 (p.map ContractibleLoop.constants.continuous)
        (piThreeContractibleLoopPiTwoMulEquiv x a) := by
  change freeLoopContractiblePiTwoMulEquiv y
    (piThreeFreeLoopPiTwoMulEquiv y (homotopyGroupTransport 2 p a)) = _
  rw [piThreeFreeLoopPiTwoMulEquiv_transport, freeLoopContractiblePiTwoMulEquiv_transport]
  rfl




theorem piThreeLoopFamilyEquiv_transport [SimplyConnectedSpace Q]
    (p : Path x y) [Subsingleton (HomotopyGroup (Fin 2) Q x)]
    [Subsingleton (HomotopyGroup (Fin 2) Q y)] (a : HomotopyGroup (Fin 3) Q x) :
    piThreeLoopFamilyEquiv y (homotopyGroupTransport 2 p a) = piThreeLoopFamilyEquiv x a := by
  change homotopyGroupToFreeSphere 1 (ContractibleLoop.constants y)
    (piThreeContractibleLoopPiTwoMulEquiv y (homotopyGroupTransport 2 p a)) = _
  rw [piThreeContractibleLoopPiTwoMulEquiv_transport]
  exact homotopyGroupToFreeSphere_transport 1 (p.map ContractibleLoop.constants.continuous)
    (piThreeContractibleLoopPiTwoMulEquiv x a)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/AdjunctionTransport.lean ======
