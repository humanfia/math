import Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.CellularSelfHomotopy
import Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.DeckFiniteness
import Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.FiberLoops
import Submission.Obl.hs304_simply_connected_cw_comparison.M1Approximation
import Submission.Obl.hs304_simply_connected_cw_comparison.HomologyPart
import Submission.Obl.hs304_simply_connected_cw_whitehead.WeakEquivalence
import Submission.Obl.hs304_rational_homology_flat_comparison

namespace Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison

open CategoryTheory
open Submission.Lib.HS304HomotopyMaps
open Submission.Obl.hs304_simply_connected_cw_comparison
open Submission.Obl.hs304_postnikov_mapping_fiber_homotopy
open scoped unitInterval

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Cellular approximation maps compare homotopy at every basepoint. -/
theorem cellular_pi_bijective {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y]
    {f : C(W, Y)} {skel : ℕ → Set W} (hM : CellularModel f skel)
    (n : ℕ) (w : W) : Function.Bijective (inducedMapHom n w f) := by
  obtain ⟨v, hv, hj⟩ := hM.joined_zeroCell w
  exact Submission.Obl.hs304_simply_connected_cw_whitehead.inducedMap_bijective_of_path
    (n + 1) f hj.somePath.symm (hM.pi_bijective n hv)

/-- Integral homology comparison for a cellular model also gives rational comparison. -/
theorem cellular_rational_homology_bijective {W Y : Type}
    [TopologicalSpace W] [TopologicalSpace Y]
    {f : C(W, Y)} {skel : ℕ → Set W} (hM : CellularModel f skel) (q : ℕ) :
    Function.Bijective ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
      (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom f)).hom) := by
  apply (Submission.hs304_rational_homology_flat_comparison W Y f q).mp
  exact (TensorProduct.congr (LinearEquiv.refl ℤ ℚ)
    (LinearEquiv.ofBijective _ (hM.homology_bijective q))).bijective

/-- The accepted arbitrary-space CW model retains identity self-homotopies. -/
theorem model_self_homotopy (Y : TopCat.{0})
    (H : (ContinuousMap.id Y).Homotopy (ContinuousMap.id Y)) :
    ∃ K : (ContinuousMap.id (M1.model Y)).Homotopy (ContinuousMap.id (M1.model Y)),
      ∀ (t : I) (w : M1.model Y), M1.evaluation Y (K (t, w)) = H (t, M1.evaluation Y w) := by
  letI := M1.modelCWComplex Y
  letI := M1.model_t2Space Y
  apply CellularSelfHomotopy.exists_lift (M1.model_cellularModel Y)
  intro n z
  rw [M1.skeleton_eq_CW_skeletonLT Y]
  exact z.property

-- The reflection argument is adapted from this tree, o137 main module,
-- session x0522/x0496, branch x0496 at 7b60c42.
theorem path_homotopic_of_pi1_injective {A B : Type}
    [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) (a : A)
    (hf : Function.Injective (HomotopyGroup.inducedMap 1 a f))
    {p q : Path a a} (h : (p.map f.continuous).Homotopic (q.map f.continuous)) :
    p.Homotopic q := by
  have hinj : Function.Injective (FundamentalGroup.map f a) := by
    intro b c hbc
    apply HomotopyGroup.pi1EquivFundamentalGroup.symm.injective
    apply hf
    apply HomotopyGroup.pi1EquivFundamentalGroup.injective
    simpa only [pi1_equiv_naturality, Equiv.apply_symm_apply] using hbc
  exact Quotient.exact (hinj (Quotient.sound h))

/-- Evaluation-loop surjectivity passes to the accepted CW approximation. -/
theorem model_evaluation_loops (Y : TopCat.{0})
    (hy : ∀ y : Y, ∀ γ : Path y y,
      ∃ H : (ContinuousMap.id Y).Homotopy (ContinuousMap.id Y),
        (H.evalAt y).Homotopic γ)
    (w : M1.model Y) (γ : Path w w) :
    ∃ K : (ContinuousMap.id (M1.model Y)).Homotopy (ContinuousMap.id (M1.model Y)),
      (K.evalAt w).Homotopic γ := by
  let e := (M1.evaluation Y).hom
  obtain ⟨H, hH⟩ := hy (e w) (γ.map e.continuous)
  obtain ⟨K, hK⟩ := model_self_homotopy Y H
  refine ⟨K, path_homotopic_of_pi1_injective e w
    (cellular_pi_bijective (M1.model_cellularModel Y) 0 w).injective ?_⟩
  have he : (K.evalAt w).map e.continuous = H.evalAt (e w) :=
    Path.ext (funext fun t => hK t w)
  exact Eq.mpr (congrArg (fun p : Path (e w) (e w) =>
    p.Homotopic (γ.map e.continuous)) he) hH

/-- The concrete fiber fundamental group is abelian at every point. -/
theorem fiber_pi1_comm_at {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (f : C(X, Y)) (x : X)
    [PathConnectedSpace (HomotopyFiber.Fiber f (f x))] (z : HomotopyFiber.Fiber f (f x))
    (a b : HomotopyGroup.Pi 1 (HomotopyFiber.Fiber f (f x)) z) : a * b = b * a := by
  letI : CommGroup (HomotopyGroup.Pi 1 (HomotopyFiber.Fiber f (f x))
      (HomotopyFiber.basepoint f x)) := { mul_comm := fiber_pi1_comm f x }
  let e := BasepointPath.HomotopyGroup.piMulEquiv 0
    (PathConnectedSpace.somePath (HomotopyFiber.basepoint f x) z)
  letI := MonoidHom.commGroupOfSurjective e.toMonoidHom e.surjective
  exact mul_comm a b

/-- Torsion abelian fundamental groups give locally finite deck groups above the model. -/
theorem model_cover_locally_finite (Y : TopCat.{0})
    (hcomm : ∀ (y : Y) (a b : HomotopyGroup.Pi 1 Y y), a * b = b * a)
    (htors : ∀ (y : Y) (a : HomotopyGroup.Pi 1 Y y), IsOfFinOrder a)
    (W : TopCat.{0}) [SimplyConnectedSpace W]
    (p : C(W, M1.model Y)) (hp : IsCoveringMap p)
    (s : Finset (deck (p : W → M1.model Y))) :
    Finite (Subgroup.closure (s : Set (deck (p : W → M1.model Y)))) := by
  let w : W := Classical.arbitrary W
  let c := p w
  let e := (M1.evaluation Y).hom
  let P := inducedMapHom 0 c e
  have hP : Function.Bijective P := cellular_pi_bijective (M1.model_cellularModel Y) 0 c
  letI : CommGroup (HomotopyGroup.Pi 1 Y (e c)) := { mul_comm := hcomm (e c) }
  letI : CommGroup (HomotopyGroup.Pi 1 (M1.model Y) c) :=
    MonoidHom.commGroupOfInjective P hP.injective
  let Q := HomotopyGroup.pi1MulEquivFundamentalGroup (X := M1.model Y) (x := c)
  letI : CommGroup (FundamentalGroup (M1.model Y) c) :=
    MonoidHom.commGroupOfSurjective Q.toMonoidHom Q.surjective
  apply DeckFiniteness.deck_closure_finite p w hp (fun a b => mul_comm a b)
  intro a
  have ha : IsOfFinOrder (Q.symm a) :=
    hP.injective.isOfFinOrder_iff.mp (htors _ (P (Q.symm a)))
  have hQa := Q.toMonoidHom.isOfFinOrder ha
  change IsOfFinOrder (Q (Q.symm a)) at hQa
  rwa [Q.apply_symm_apply] at hQa

end

end Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison
