import Submission.Obl.hs304_finite_cw_no_edges_loops.AnnulusDeformation
import Mathlib.Topology.Homotopy.Equiv

namespace Submission.Obl.hs304_finite_cw_no_edges_loops

noncomputable section

open Set Metric
open scoped ContinuousMap

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [T2Space X]

/-- The complement of a small closed ball in an attached disk retracts onto the base. -/
theorem attachment_outer_homotopyEquiv (Φ : E → X) (A : Set X) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1)
    (hΦ : ContinuousOn Φ (closedBall 0 1)) (hA : IsClosed A)
    (hinj : InjOn Φ (ball 0 1)) (hboundary : Φ '' sphere 0 1 ⊆ A)
    (hdisj : Disjoint (Φ '' ball 0 1) A)
    (hcover : A ∪ Φ '' closedBall 0 1 = univ) :
    Nonempty (↥((Φ '' closedBall 0 r)ᶜ) ≃ₕ A) := by
  let U : Set X := (Φ '' closedBall 0 r)ᶜ
  let S : Set X := A ∪ Φ '' {x : E | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hAU : A ⊆ U := by
    rintro a ha ⟨x, hx, hxa⟩
    exact hdisj.notMem_of_mem_left
      ⟨x, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt hr1), hxa⟩ ha
  have outside_iff (x : E) (hx : ‖x‖ ≤ 1) : Φ x ∈ U ↔ r < ‖x‖ := by
    constructor
    · intro h
      apply lt_of_not_ge
      intro hxr
      exact h ⟨x, mem_closedBall_zero_iff.mpr hxr, rfl⟩
    · rintro hxr ⟨y, hy, heq⟩
      have hyb : y ∈ ball 0 1 :=
        mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hr1)
      by_cases hxeq : ‖x‖ = 1
      · have hxA : Φ x ∈ A := hboundary ⟨x, mem_sphere_zero_iff_norm.mpr hxeq, rfl⟩
        exact hdisj.notMem_of_mem_left ⟨y, hyb, heq⟩ hxA
      · have hxy : y = x := hinj hyb (mem_ball_zero_iff.mpr (lt_of_le_of_ne hx hxeq)) heq
        subst y
        exact (not_le_of_gt hxr) (mem_closedBall_zero_iff.mp hy)
  have hUS : U ⊆ S := by
    intro z hz
    have hc : z ∈ A ∪ Φ '' closedBall 0 1 := by rw [hcover]; trivial
    rcases hc with ha | ⟨x, hx, rfl⟩
    · exact Or.inl ha
    · exact Or.inr ⟨x, ⟨((outside_iff x (mem_closedBall_zero_iff.mp hx)).mp hz).le,
        mem_closedBall_zero_iff.mp hx⟩, rfl⟩
  obtain ⟨F, hzero, hone, hfix, hmap⟩ :=
    annulus_deformation Φ A r hr hΦ hA hinj hboundary hdisj
  have stays (t : unitInterval) (z : U) : F (t, ⟨z, hUS z.2⟩) ∈ U := by
    by_cases hzA : (z : X) ∈ A
    · rw [hfix t _ hzA]
      exact z.2
    · have hzS := hUS z.2
      obtain ⟨x, hx, heq⟩ := hzS.resolve_left hzA
      have hzx : (⟨z, hUS z.2⟩ : S) = ⟨Φ x, Or.inr ⟨x, hx, rfl⟩⟩ :=
        Subtype.ext heq.symm
      rw [hzx, hmap t x hx]
      have hxne : x ≠ 0 := norm_pos_iff.mp (hr.trans_le hx.1)
      apply (outside_iff _ (norm_radialPoint_le t hxne hx.2)).mpr
      have hxU : Φ x ∈ U := heq ▸ z.2
      exact ((outside_iff x hx.2).mp hxU).trans_le
        (norm_le_norm_radialPoint t hxne hx.2)
  let j : C(U, S) := ⟨Set.inclusion hUS, continuous_inclusion hUS⟩
  let R : C(U, A) :=
    ⟨fun z => ⟨F (1, j z), hone (j z)⟩,
      (F.continuous.comp (continuous_const.prodMk j.continuous)).subtype_mk _⟩
  let i : C(A, U) := ⟨Set.inclusion hAU, continuous_inclusion hAU⟩
  let H : (ContinuousMap.id U).Homotopy (i.comp R) :=
    { toFun p := ⟨F (p.1, j p.2), stays p.1 p.2⟩
      continuous_toFun := (F.continuous.comp
        (continuous_fst.prodMk (j.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left z := Subtype.ext (hzero (j z))
      map_one_left z := rfl }
  refine ⟨{ toFun := R, invFun := i, left_inv := ⟨H.symm⟩, right_inv := ?_ }⟩
  have hRi : R.comp i = ContinuousMap.id A := by
    ext a
    exact hfix 1 (j (i a)) a.2
  rw [hRi]

end

end Submission.Obl.hs304_finite_cw_no_edges_loops
