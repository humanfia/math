-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/TraceSupport.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.NormalScale
import ChallengeDeps

open Set Metric LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

/-- Normal scaling about a round ball preserves every linear subspace through
its center. Reflection across the subspace fixes the unique nearest point. -/
theorem NormalProjection.scale_mem_submodule {k : ℝ} (P : NormalProjection (closedBall (0:R3) k))
    (M : Submodule ℝ R3) {x : R3} (hx : x ∈ M) (t : ℝ) : P.scale t x ∈ M := by
  let f := M.reflection
  have fx : f x = x := M.reflection_mem_subspace_eq_self hx
  have fp : f (P.proj x) = P.proj x := by
    symm
    apply P.unique (by simpa [mem_closedBall_zero_iff] using P.mem x)
    intro z hz
    let w := f.symm z
    have hw : w ∈ closedBall (0:R3) k := by simpa [w,mem_closedBall_zero_iff] using hz
    have h := P.normal x w hw
    rw [← f.inner_map_map, map_sub, map_sub, fx, show f w = z from f.apply_symm_apply z] at h
    exact h
  have hpx : P.proj x ∈ M := (Submodule.reflection_eq_self_iff _).mp fp
  exact M.add_mem hpx (M.smul_mem t (M.sub_mem hx hpx))

/-- Squeeze a compact support into a larger ball without changing a concentric
closed ball or disturbing linear subspaces passing through its center. -/
theorem squeeze_with_subspaces {K : Set R3} (hK : IsCompact K) {k R : ℝ} (hk : 0 ≤ k)
    (hkR : k < R) : ∃ d : R3 ≃ₜ R3, EqOn d id (closedBall 0 k) ∧ MapsTo d K (ball 0 R) ∧
      ∀ M : Submodule ℝ R3, MapsTo d.symm (M : Set R3) M := by
  obtain ⟨P⟩ := NormalProjection.exists_of_complete ⟨0,mem_closedBall_self hk⟩
    isClosed_closedBall.isComplete (convex_closedBall (0:R3) k)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn P.normal_lipschitz.continuous.continuousOn
  let t := (R-k)/(max 0 B + 1)
  have den : 0 < max 0 B + 1 := by positivity
  have ht : 0 < t := div_pos (sub_pos.mpr hkR) den
  refine ⟨P.homeo t ht,fun x hx => P.scale_fixes hx _,fun x hx => mem_ball_zero_iff.mpr ?_,
    fun M x hx => P.scale_mem_submodule M hx t⁻¹⟩
  have enough : t * (max 0 B + 1) = R-k := div_mul_cancel₀ _ den.ne'
  have close := mul_lt_mul_of_pos_left ((hB x hx).trans_lt
    ((le_max_right (0:ℝ) B).trans_lt (lt_add_one _))) ht
  change ‖P.proj x + t • (x-P.proj x)‖ < R
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul,Real.norm_of_nonneg ht.le]
  linarith [mem_closedBall_zero_iff.mp (P.mem x)]

/-- If a compact ambient motion carries the interior trace into the open ball
and fixes the exterior of an inner interval on the marked line, its entire
parametrized trace has a realization supported strictly inside the ball. -/
theorem localize_exterior_trace (M : Submodule ℝ R3) (g : R3 ≃ₜ R3) {K : Set R3}
    (hk : IsCompact K) (off : EqOn g id Kᶜ) {c R : ℝ} (hc : 0 ≤ c) (lt : c < R)
    (fixed : ∀ x ∈ M, c ≤ ‖x‖ → g x = x)
    (inside : MapsTo g ((M : Set R3) ∩ closedBall 0 c) (ball 0 R)) :
    ∃ (u : R3 ≃ₜ R3) (L : Set R3), IsCompact L ∧ L ⊆ ball 0 R ∧ EqOn u id Lᶜ ∧ EqOn u g M := by
  let A := (M : Set R3) ∩ closedBall 0 c
  have cmp : IsCompact A := (isCompact_closedBall (0:R3) c).inter_left M.isClosed_of_finiteDimensional
  have ne : A.Nonempty := ⟨0,M.zero_mem,mem_closedBall_self hc⟩
  obtain ⟨z,hz,maximum⟩ := cmp.exists_isMaxOn ne g.continuous.norm.continuousOn
  let k := max c ‖g z‖
  obtain ⟨d,fix,small,sub⟩ := squeeze_with_subspaces hk (hc.trans (le_max_left ..))
    (max_lt lt (mem_ball_zero_iff.mp (inside hz)))
  have di {x : R3} (hx : ‖x‖ ≤ k) : d x = x := fix (mem_closedBall_zero_iff.mpr hx)
  let u := d.symm.trans (g.trans d)
  refine ⟨u,d '' K,hk.image d.continuous,image_subset_iff.mpr small,fun y hy => ?_,fun x hx => ?_⟩
  · have out : d.symm y ∉ K := fun hh => hy ⟨_,hh,d.apply_symm_apply y⟩
    change d (g (d.symm y)) = y
    rw [off out,id_eq,d.apply_symm_apply]
  · change d (g (d.symm x)) = g x
    by_cases smallx : ‖x‖ ≤ k
    · rw [d.symm_apply_eq.mpr (di smallx).symm]
      by_cases xc : ‖x‖ ≤ c
      · exact di ((maximum ⟨hx,mem_closedBall_zero_iff.mpr xc⟩).trans (le_max_right ..))
      · rw [fixed x hx (le_of_not_ge xc)]
        exact di smallx
    · have pre : ¬ ‖d.symm x‖ ≤ k := fun hh => smallx (by rwa [← di hh,d.apply_symm_apply] at hh)
      have ck : c ≤ k := le_max_left ..
      rw [fixed _ (sub M hx) (ck.trans (le_of_not_ge pre)),d.apply_symm_apply,
        fixed x hx (ck.trans (le_of_not_ge smallx))]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
