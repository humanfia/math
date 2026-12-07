import Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop.Punctured
import Submission.Obl.Sphere__orientationFiberConnectivity.Fiber

namespace Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop
open Set Topology Submission.Lib.PrincipalDelooping
open scoped LinearAlgebra.Projectivization
open Submission.Obl.Frames__sixthHomotopyViaSpinCover (piHomeomorph piProduct piCover)

noncomputable section

abbrev Vector := EuclideanSpace ℂ (Fin 4)
abbrev Projective := ℙ ℂ Vector
abbrev Vectors := {v : Vector // v ≠ 0}
private abbrev project : C(Vectors, Projective) := ⟨_, Projectivization.continuous_mk'⟩

local instance : ContinuousSMul ℂˣ Vectors :=
  inferInstanceAs (ContinuousSMul ℂˣ (Units.nonZeroSubMul ℂ Vector))

private def coordChart (i : Fin 4) : ActionChart ℂˣ Vectors where
  dom := {v | v.val i ≠ 0}
  isOpen_dom := isOpen_ne_fun (by fun_prop) continuous_const
  invariant g v hv := mul_ne_zero g.ne_zero hv
  coord v := if h : v.val i ≠ 0 then Units.mk0 (v.val i) h else 1
  continuousOn := by
    apply Units.isEmbedding_val₀.continuousOn_iff.mpr
    refine (show Continuous (fun v : Vectors ↦ v.val i) by fun_prop).continuousOn.congr ?_
    intro v hv
    simp [show v.val i ≠ 0 from hv]
  equivariant g v hv := by
    have h : (g • v).val i ≠ 0 := mul_ne_zero g.ne_zero hv
    apply Units.ext
    rw [dite_eq_left h, dite_eq_left (show v.val i ≠ 0 from hv)]
    rfl

private def hopf : Principal ℂˣ project := principalOfCharts project
  Projectivization.isOpenQuotientMap_mk' (Projectivization.mk'_eq_mk'_iff ℂ)
  (fun v ↦ by
    obtain ⟨i,hi⟩ : ∃ i, v.val i ≠ 0 := by
      by_contra! h
      exact v.2 (by ext i; exact h i)
    exact ⟨coordChart i, hi⟩)

private theorem dim_vectors : Module.finrank ℝ Vector = 8 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ Vector]
  simp [Vector]

theorem projective_pathConnected : PathConnectedSpace Projective := by
  have : PathConnectedSpace Vectors := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (by rw [dim_vectors]; decide)) 0)
  exact hopf.surjective.pathConnectedSpace project.continuous

theorem projective_simplyConnected : SimplyConnectedSpace Projective := by
  have : PathConnectedSpace Vectors := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (by rw [dim_vectors]; decide)) 0)
  let e : Vectors := Classical.arbitrary _
  have := subsingleton_pi_punctured 1 (by rw [dim_vectors]; decide) e
  have := Submission.Obl.Sphere__orientationFiberConnectivity.simplyConnected_of_pi_one e
  exact hopf.simplyConnected_base

private def unitPolar : ℂˣ ≃ₜ Circle × Ioi (0 : ℝ) :=
  unitsHomeomorphNeZero.trans (homeomorphUnitSphereProd ℂ)

private abbrev circleBase : Circle := (unitPolar 1).1

/-- The radial factor in the nonzero complex numbers contributes no homotopy groups. -/
private def unitsPiCircle (n : ℕ) [NeZero n] :
    π_ n ℂˣ 1 ≃* π_ n Circle circleBase := by
  let d := unitPolar
  let b := d 1
  letI : ContractibleSpace (Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, (zero_lt_one : (0:ℝ) < 1)⟩
  have := subsingleton_pi_contractible n b.2
  letI := uniqueOfSubsingleton (1 : π_ n _ b.2)
  exact (piHomeomorph (N := Fin n) d (x := 1) rfl).trans
    ((piProduct (N := Fin n) b.1 b.2).trans (MulEquiv.prodUnique))

/-- In the stable range of the Hopf bundle, only its structure group contributes. -/
private def piHopf (b : Projective) (n : ℕ) [NeZero n] (h : n + 1 ≤ 6) :
    π_ (n+1) Projective b ≃* π_ n ℂˣ 1 := by
  apply Classical.choice
  obtain ⟨e,rfl⟩ := hopf.surjective b
  let a := Principal.orbit ℂˣ e
  have := subsingleton_pi_punctured n (by rw [dim_vectors]; omega) (a 1)
  have := subsingleton_pi_punctured (n+1) (by rw [dim_vectors]; omega) (a 1)
  exact ⟨(piLoopShift n (project e)).symm.trans
    ((MulEquiv.ofBijective (piMap (hopf.projectPath e) (hopf.projectPath_base e))
      (hopf.projectPath_bijective e n)).symm.trans (piFiberEquiv a 1 n))⟩

def piTwoProjective (b : Projective) : π_ 2 Projective b ≃* Multiplicative ℤ := by
  let e := (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).symm
  exact ((piHopf b 1 (by decide)).trans (unitsPiCircle 1)).trans
    ((piHomeomorph (x := circleBase) e rfl).trans (HomotopyGroup.pi1MulEquivFundamentalGroup.trans
      (AddCircle.windingNumberIso _)))

theorem subsingleton_pi_projective (b : Projective) (i : ℕ) (hi : 3 ≤ i) (hj : i ≤ 6) :
    Subsingleton (π_ i Projective b) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hn : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let e := (piHopf b n hj).trans (unitsPiCircle n)
  let c : Circle := circleBase
  obtain ⟨u, hu⟩ := Circle.exp_surjective c
  have := subsingleton_pi_contractible n u
  have := (piCover (N := Fin n) Circle.exp Circle.isCoveringMap_exp hu).symm.injective.subsingleton
  exact e.injective.subsingleton

end
end Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop
