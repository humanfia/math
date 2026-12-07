-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/LoopSpace/FreeAdjunction.lean, DifferentialGeometry/Topology/Homotopy/Connectivity.lean, DifferentialGeometry/Topology/LoopSpace/BasedAdjunctionNaturality.lean, DifferentialGeometry/Topology/Homotopy/FundamentalLoop.lean, DifferentialGeometry/Topology/LoopSpace/BasedSwap.lean, DifferentialGeometry/Topology/LoopSpace/FiberInclusion.lean, DifferentialGeometry/Topology/LoopSpace/FiberNaturality.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homotopy.LoopTopology
import Submission.DG.Topology.LoopSpace.BasedAdjunction
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Submission.DG.Topology.Homotopy.Adjunction
import Submission.DG.Topology.Homotopy.Reindex
import Submission.DG.Topology.LoopSpace.FreeHomotopyInjection
import Submission.DG.Topology.LoopSpace.FreeHomotopySurjection

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/LoopSpace/FreeAdjunction.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {N X : Type*} [TopologicalSpace X]



def genLoopFreeLoopHomeomorph (x : X) :
    GenLoop N (freeLoop X) (FreeLoop.constants x) ≃ₜ freeLoop (GenLoop N X x) where
  toFun p := ⟨fun θ => ⟨⟨fun t => p t θ,
      (continuous_eval_const θ).comp p.val.continuous⟩,
      fun t ht => congrArg (fun γ : freeLoop X => γ θ) (GenLoop.boundary p t ht)⟩,
    by
      apply Continuous.subtype_mk
      apply continuous_of_continuous_uncurry
      change Continuous (fun z : loopCircle × (N → unitInterval) => p.val z.2 z.1)
      exact continuous_eval.comp ((p.val.continuous.comp continuous_snd).prodMk continuous_fst)⟩
  invFun γ := ⟨⟨fun t => ⟨fun θ => γ θ t,
      by
        change Continuous (fun θ => (γ θ).val t)
        exact (continuous_eval_const t).comp (continuous_subtype_val.comp γ.continuous)⟩,
      continuous_of_continuous_uncurry _
        (continuous_eval.comp
          ((continuous_subtype_val.comp (γ.continuous.comp continuous_snd)).prodMk continuous_fst))⟩,
    fun t ht => by
      ext θ
      exact GenLoop.boundary (γ θ) t ht⟩
  left_inv p := by ext t θ; rfl
  right_inv γ := by ext θ t; rfl
  continuous_toFun := by
    apply continuous_of_continuous_uncurry
    apply Continuous.subtype_mk
    apply continuous_of_continuous_uncurry
    change Continuous (fun z : (GenLoop N (freeLoop X) (FreeLoop.constants x) × loopCircle) ×
      (N → unitInterval) => z.1.1.val z.2 z.1.2)
    exact continuous_eval.comp
      ((continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)).prodMk
          (continuous_snd.comp continuous_fst))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_of_continuous_uncurry
    apply continuous_of_continuous_uncurry
    change Continuous (fun z : (freeLoop (GenLoop N X x) × (N → unitInterval)) × loopCircle =>
      (z.1.1 z.2).val z.1.2)
    exact continuous_eval.comp
      ((continuous_subtype_val.comp
        (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).prodMk
          (continuous_snd.comp continuous_fst))


theorem genLoopFreeLoopHomeomorph_apply (x : X)
    (p : GenLoop N (freeLoop X) (FreeLoop.constants x)) (θ : loopCircle)
    (t : N → unitInterval) :
    genLoopFreeLoopHomeomorph x p θ t = p t θ := rfl



theorem genLoopFreeLoopHomeomorph_homotopic_iff (x : X)
    (p q : GenLoop N (freeLoop X) (FreeLoop.constants x)) :
    (genLoopFreeLoopHomeomorph x p).Homotopic (genLoopFreeLoopHomeomorph x q) ↔
      GenLoop.Homotopic p q := by
  rw [homotopic_iff_joined, genLoop_homotopic_iff_joined]
  constructor
  · intro h
    simpa only [(genLoopFreeLoopHomeomorph x).symm_apply_apply] using
      h.map (genLoopFreeLoopHomeomorph x).symm.continuous
  · exact fun h => h.map (genLoopFreeLoopHomeomorph x).continuous


def basedCircleInclusion (x : X) : C(basedCircleLoop x, freeLoop X) :=
  ⟨Subtype.val, continuous_subtype_val⟩



theorem genLoopFreeLoopHomeomorph_inclusion_zero (x : X)
    (p : GenLoop N (basedCircleLoop x) (basedCircleConstant x)) :
    genLoopFreeLoopHomeomorph x
      (genLoopBasedMap (basedCircleInclusion x) (basedCircleConstant x)
        (FreeLoop.constants x) rfl p) 0 = GenLoop.const := by
  ext t
  exact (p t).property

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/FreeAdjunction.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/Connectivity.lean ======
section








noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {N X : Type*} [TopologicalSpace X]



theorem genLoop_pathConnected_of_subsingleton (x : X)
    [Subsingleton (HomotopyGroup N X x)] : PathConnectedSpace (GenLoop N X x) where
  nonempty := ⟨GenLoop.const⟩
  joined p q := by
    have heq := @Subsingleton.elim (HomotopyGroup N X x) inferInstance ⟦p⟧ ⟦q⟧
    exact (genLoop_homotopic_iff_joined p q).mp (Quotient.exact heq)



theorem simplyConnected_of_subsingleton_piOne [PathConnectedSpace X] (x : X)
    [Subsingleton (HomotopyGroup (Fin 1) X x)] : SimplyConnectedSpace X := by
  let : Subsingleton (FundamentalGroup X x) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (x := x)).surjective.subsingleton
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun y p => ?_⟩
  let : Subsingleton (FundamentalGroup X y) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath x y)).surjective.subsingleton
  have heq := @Subsingleton.elim (FundamentalGroup X y) inferInstance
    (CategoryTheory.End.of (Path.Homotopic.Quotient.mk p))
    (CategoryTheory.End.of (Path.Homotopic.Quotient.mk (Path.refl y)))
  exact Path.Homotopic.Quotient.eq.mp (congrArg CategoryTheory.End.asHom heq)



theorem genLoop_simplyConnected_of_subsingleton (x : X)
    [Subsingleton (HomotopyGroup N X x)]
    [Subsingleton (HomotopyGroup (Fin 1 ⊕ N) X x)] :
    SimplyConnectedSpace (GenLoop N X x) := by
  let := genLoop_pathConnected_of_subsingleton (N := N) x
  let : Subsingleton (HomotopyGroup (Fin 1) (GenLoop N X x) GenLoop.const) :=
    (homotopyGroupIteratedLoopEquiv (K := Fin 1) (N := N) x).injective.subsingleton
  exact simplyConnected_of_subsingleton_piOne GenLoop.const

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/Connectivity.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/BasedAdjunctionNaturality.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {K P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]


def genLoopCircleUncurry (p : P)
    (Γ : GenLoop K (basedCircleLoop p) (basedCircleConstant p)) :
    GenLoop (K ⊕ Fin 1) P p :=
  GenLoop.genLoopGenLoopEquiv p
    (genLoopBasedMap ⟨(genLoopCircleHomeomorph p).symm,
      (genLoopCircleHomeomorph p).symm.continuous⟩
      (basedCircleConstant p) GenLoop.const (genLoopCircleHomeomorph_symm_constant p) Γ)



theorem genLoopCircleUncurry_apply (p : P)
    (Γ : GenLoop K (basedCircleLoop p) (basedCircleConstant p))
    (t : K ⊕ Fin 1 → unitInterval) :
    genLoopCircleUncurry p Γ t =
      (Γ (t ∘ Sum.inl)).val ((t (Sum.inr 0)).val : loopCircle) := rfl


theorem basedCirclePostcompose_constant (f : C(P, Q)) (p : P) :
    basedCirclePostcompose f p (basedCircleConstant p) = basedCircleConstant (f p) := rfl


theorem genLoopCircleUncurry_natural (f : C(P, Q)) (p : P)
    (Γ : GenLoop K (basedCircleLoop p) (basedCircleConstant p)) :
    genLoopCircleUncurry (f p)
      (genLoopBasedMap (basedCirclePostcompose f p) (basedCircleConstant p)
        (basedCircleConstant (f p)) (basedCirclePostcompose_constant f p) Γ) =
      genLoopPostcompose f p (genLoopCircleUncurry p Γ) := by
  ext t
  rfl



theorem basedCircleHomotopyGroupMulEquiv_mk (n : ℕ) (p : P)
    (Γ : GenLoop (Fin (n + 1)) (basedCircleLoop p) (basedCircleConstant p)) :
    basedCircleHomotopyGroupMulEquiv n p ⟦Γ⟧ = ⟦genLoopCircleUncurry p Γ⟧ := rfl



theorem basedCircleHomotopyGroupMulEquiv_natural (n : ℕ) (f : C(P, Q)) (p : P)
    (a : HomotopyGroup (Fin (n + 1)) (basedCircleLoop p) (basedCircleConstant p)) :
    basedCircleHomotopyGroupMulEquiv n (f p)
      (homotopyGroupBasedMap (basedCirclePostcompose f p) (basedCircleConstant p)
        (basedCircleConstant (f p)) (basedCirclePostcompose_constant f p) a) =
      homotopyGroupMap f p (basedCircleHomotopyGroupMulEquiv n p a) := by
  induction a using Quotient.inductionOn with
  | h Γ =>
    exact congrArg
      (fun r : GenLoop (Fin (n + 1) ⊕ Fin 1) Q (f p) =>
        (⟦r⟧ : HomotopyGroup (Fin (n + 1) ⊕ Fin 1) Q (f p)))
      (genLoopCircleUncurry_natural f p Γ)


theorem basedCirclePiTwoMulEquiv_natural (f : C(P, Q)) (p : P)
    (a : HomotopyGroup (Fin 2) (basedCircleLoop p) (basedCircleConstant p)) :
    basedCirclePiTwoMulEquiv (f p)
      (homotopyGroupBasedMap (basedCirclePostcompose f p) (basedCircleConstant p)
        (basedCircleConstant (f p)) (basedCirclePostcompose_constant f p) a) =
      homotopyGroupMap f p (basedCirclePiTwoMulEquiv p a) := by
  induction a using Quotient.inductionOn with
  | h Γ =>
    apply congrArg (fun r : GenLoop (Fin 3) Q (f p) => (⟦r⟧ : HomotopyGroup (Fin 3) Q (f p)))
    ext t
    rfl

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/BasedAdjunctionNaturality.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/FundamentalLoop.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {N X : Type*} [TopologicalSpace X] [DecidableEq N]



def genLoopFundamentalGroupMulEquiv (x : X) :
    FundamentalGroup (GenLoop N X x) GenLoop.const ≃* HomotopyGroup (Fin 1 ⊕ N) X x :=
  (HomotopyGroup.pi1MulEquivFundamentalGroup (X := GenLoop N X x) (x := GenLoop.const)).symm.trans
    (homotopyGroupIteratedLoopMulEquiv x)

omit [DecidableEq N] in
theorem genLoopFundamentalGroup_mul_comm [Nonempty N] (x : X)
    (a b : FundamentalGroup (GenLoop N X x) GenLoop.const) : a * b = b * a := by
  classical
  let : Nontrivial (Fin 1 ⊕ N) :=
    ⟨⟨Sum.inl 0, Sum.inr (Classical.arbitrary N), by intro h; cases h⟩⟩
  apply (genLoopFundamentalGroupMulEquiv x).injective
  simp only [map_mul]
  exact @mul_comm (HomotopyGroup (Fin 1 ⊕ N) X x) _ _ _

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/FundamentalLoop.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/BasedSwap.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {N X : Type*} [TopologicalSpace X]



def genLoopBasedCircleHomeomorph (x : X) :
    GenLoop N (basedCircleLoop x) (basedCircleConstant x) ≃ₜ
      basedCircleLoop (GenLoop.const : GenLoop N X x) where
  toFun p := ⟨genLoopFreeLoopHomeomorph x
    (genLoopBasedMap (basedCircleInclusion x) (basedCircleConstant x)
      (FreeLoop.constants x) rfl p), genLoopFreeLoopHomeomorph_inclusion_zero x p⟩
  invFun γ := ⟨⟨fun t => ⟨(genLoopFreeLoopHomeomorph x).symm γ.val t,
      congrArg (fun p : GenLoop N X x => p t) γ.property⟩,
      ((genLoopFreeLoopHomeomorph x).symm γ.val).val.continuous.subtype_mk _⟩,
    fun t ht => by
      apply Subtype.ext
      exact GenLoop.boundary ((genLoopFreeLoopHomeomorph x).symm γ.val) t ht⟩
  left_inv p := by ext t θ; rfl
  right_inv γ := by ext θ t; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (genLoopFreeLoopHomeomorph x).continuous.comp
    exact ((continuous_postcomp (basedCircleInclusion x)).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_of_continuous_uncurry
    apply Continuous.subtype_mk
    change Continuous (fun z : basedCircleLoop (GenLoop.const : GenLoop N X x) ×
      (N → unitInterval) => (genLoopFreeLoopHomeomorph x).symm z.1.val |>.val z.2)
    exact continuous_eval.comp
      ((continuous_subtype_val.comp
        ((genLoopFreeLoopHomeomorph x).symm.continuous.comp
          (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)


theorem genLoopBasedCircleHomeomorph_apply (x : X)
    (p : GenLoop N (basedCircleLoop x) (basedCircleConstant x))
    (θ : loopCircle) (t : N → unitInterval) :
    (genLoopBasedCircleHomeomorph x p).val θ t = (p t).val θ := rfl

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/BasedSwap.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/FiberInclusion.lean ======
section









noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {N X : Type*} [TopologicalSpace X] [DecidableEq N] [Nonempty N]


def basedCircleInclusionHom (x : X) :
    HomotopyGroup N (basedCircleLoop x) (basedCircleConstant x) →*
      HomotopyGroup N (freeLoop X) (FreeLoop.constants x) :=
  homotopyGroupBasedMapHom (basedCircleInclusion x) (basedCircleConstant x)
    (FreeLoop.constants x) rfl


theorem basedCircleInclusionHom_injective (x : X) :
    Injective (basedCircleInclusionHom (N := N) x) := by
  intro a b
  induction a using Quotient.inductionOn with
  | h p =>
    induction b using Quotient.inductionOn with
    | h q =>
      intro h
      apply Quotient.sound
      have hfree := (genLoopFreeLoopHomeomorph_homotopic_iff x _ _).mpr (Quotient.exact h)
      have hj := basedCircle_joined_of_free (genLoopFundamentalGroup_mul_comm (N := N) x)
        (genLoopBasedCircleHomeomorph x p) (genLoopBasedCircleHomeomorph x q) hfree
      apply (genLoop_homotopic_iff_joined p q).mpr
      simpa only [Homeomorph.symm_apply_apply] using
        hj.map (genLoopBasedCircleHomeomorph x).symm.continuous



theorem basedCircleInclusionHom_surjective (x : X)
    [Subsingleton (HomotopyGroup N X x)] :
    Surjective (basedCircleInclusionHom (N := N) x) := by
  let := genLoop_pathConnected_of_subsingleton (N := N) x
  intro b
  induction b using Quotient.inductionOn with
  | h p =>
    obtain ⟨δ, hδ⟩ := exists_basedCircle_free_homotopic
      (GenLoop.const : GenLoop N X x) (genLoopFreeLoopHomeomorph x p)
    let a := (genLoopBasedCircleHomeomorph x).symm δ
    refine ⟨⟦a⟧, Quotient.sound ?_⟩
    apply (genLoopFreeLoopHomeomorph_homotopic_iff x _ p).mp
    change (genLoopBasedCircleHomeomorph x a).val.Homotopic (genLoopFreeLoopHomeomorph x p)
    simpa only [a, Homeomorph.apply_symm_apply] using hδ



def basedCircleInclusionMulEquiv (x : X) [Subsingleton (HomotopyGroup N X x)] :
    HomotopyGroup N (basedCircleLoop x) (basedCircleConstant x) ≃*
      HomotopyGroup N (freeLoop X) (FreeLoop.constants x) :=
  MulEquiv.ofBijective (basedCircleInclusionHom x)
    ⟨basedCircleInclusionHom_injective x, basedCircleInclusionHom_surjective x⟩




def piThreeFreeLoopPiTwoMulEquiv (x : X)
    [Subsingleton (HomotopyGroup (Fin 2) X x)] :
    HomotopyGroup (Fin 3) X x ≃*
      HomotopyGroup (Fin 2) (freeLoop X) (FreeLoop.constants x) :=
  (basedCirclePiTwoMulEquiv x).symm.trans (basedCircleInclusionMulEquiv x)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/FiberInclusion.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/FiberNaturality.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {N P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]



theorem basedCircleInclusionHom_natural [DecidableEq N] [Nonempty N]
    (f : C(P, Q)) (p : P)
    (a : HomotopyGroup N (basedCircleLoop p) (basedCircleConstant p)) :
    basedCircleInclusionHom (f p)
      (homotopyGroupBasedMap (basedCirclePostcompose f p) (basedCircleConstant p)
        (basedCircleConstant (f p)) (basedCirclePostcompose_constant f p) a) =
      homotopyGroupBasedMap (FreeLoop.postcompose f) (FreeLoop.constants p)
        (FreeLoop.constants (f p)) rfl (basedCircleInclusionHom p a) := by
  induction a using Quotient.inductionOn with
  | h Γ => rfl



theorem piThreeFreeLoopPiTwoMulEquiv_natural (f : C(P, Q)) (p : P)
    [Subsingleton (HomotopyGroup (Fin 2) P p)]
    [Subsingleton (HomotopyGroup (Fin 2) Q (f p))]
    (a : HomotopyGroup (Fin 3) P p) :
    piThreeFreeLoopPiTwoMulEquiv (f p) (homotopyGroupMap f p a) =
      homotopyGroupBasedMap (FreeLoop.postcompose f) (FreeLoop.constants p)
        (FreeLoop.constants (f p)) rfl (piThreeFreeLoopPiTwoMulEquiv p a) := by
  have hinv : (basedCirclePiTwoMulEquiv (f p)).symm (homotopyGroupMap f p a) =
      homotopyGroupBasedMap (basedCirclePostcompose f p) (basedCircleConstant p)
        (basedCircleConstant (f p)) (basedCirclePostcompose_constant f p)
          ((basedCirclePiTwoMulEquiv p).symm a) := by
    apply (basedCirclePiTwoMulEquiv (f p)).injective
    rw [MulEquiv.apply_symm_apply, basedCirclePiTwoMulEquiv_natural, MulEquiv.apply_symm_apply]
  change basedCircleInclusionHom (f p)
      ((basedCirclePiTwoMulEquiv (f p)).symm (homotopyGroupMap f p a)) =
    homotopyGroupBasedMap (FreeLoop.postcompose f) (FreeLoop.constants p)
      (FreeLoop.constants (f p)) rfl
        (basedCircleInclusionHom p ((basedCirclePiTwoMulEquiv p).symm a))
  rw [hinv]
  exact basedCircleInclusionHom_natural f p _

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/FiberNaturality.lean ======
