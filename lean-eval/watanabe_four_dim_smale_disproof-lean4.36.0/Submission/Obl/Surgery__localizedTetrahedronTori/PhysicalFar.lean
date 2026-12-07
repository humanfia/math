import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalPair
import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalCutCharts

/-! The exterior endpoint field of the full four-site raw pair action.
Outside the compact selector supports a partner has zero flags for every
site. The other endpoint can still move and its displacement depends only
on that endpoint and the clocks. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open PairChoice RawAssembly PhysicalSurgerySystem Set Filter Topology Function Metric
open Submission.Lib.TetrahedronIntegral
open scoped ContDiff Manifold

noncomputable section

private theorem static_read_off_carrier {M : TypeIPush.Model} (L : StaticDeletions.Family M)
    {x : PhysicalPageCoordinates.P} (hx : x ∉ L.carrier) : L.exterior x = x := by
  have hs : x ∉ L.slab := fun h ↦ hx ⟨⟨h.1.1,h.1.2.trans (by norm_num)⟩,h.2⟩
  have hr := L.raw_outside_slab (0,0,0) hs
  have he := (L.extMap 0 0).symm_apply_eq.mp hr
  exact he.trans (L.bounded false 0 0 hx)

theorem read_collar (S : PhysicalSurgerySystem.System) (i : Fin 4) {x : E}
    (hx : 1/2 ≤ ‖x‖) : (placed S i).read x = x := by
  let e := chart S.stationary S.moving S.disk i
  rw [read_placed]
  apply (congrArg e _).trans (e.apply_symm_apply x)
  by_cases hi : i.val ≤ 1
  · have ht : e.symm x ∉ track S.stationary S.staticFamily S.moving i := by
      intro h
      have hv := S.collar i (e.symm x) h
      change ‖e (e.symm x)‖ < 1/2 at hv
      exact hx.not_gt ((e.apply_symm_apply x) ▸ hv)
    simp only [localKernel,hi,ite_true]
    change S.staticFamily.exterior (e.symm x) = e.symm x
    exact static_read_off_carrier S.staticFamily (by simpa only [track,hi,ite_true] using ht)
  · simp only [localKernel,hi,ite_false]
    rfl

namespace Selection
variable {S : PhysicalSurgerySystem.System} (F : Selection S)

/-- One radius works for every site, switch, clock, and escaping partner. -/
theorem exists_zero_flags : ∃ R > (1:ℝ), ∀ (y : E), R < ‖y‖ →
    ∀ i, (F.flags i).val ((placed S i).read y) = 0 := by
  let K (i : Fin 4) := tsupport (F.flags i).mark ∪ tsupport (F.flags i).peg
  have hc : IsCompact (⋃ i, K i) := isCompact_iUnion fun i ↦
    (F.flags i).compact_mark.union (F.flags i).compact_peg
  obtain ⟨b,hb⟩ := (Metric.isBounded_iff_subset_ball (0:E)).mp hc.isBounded
  refine ⟨max 2 b,lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_left ..),?_⟩
  intro y hy i
  have far : 1/2 ≤ ‖y‖ := by linarith [le_max_left (2:ℝ) b]
  rw [read_collar S i far]
  have hm : y ∉ K i := fun h ↦ (not_lt_of_ge ((le_max_right ..).trans hy.le))
    (mem_ball_zero_iff.mp (hb (mem_iUnion.mpr ⟨i,h⟩)))
  change ((F.flags i).mark y,(F.flags i).peg y) = ((0 : ℝ),0)
  have ha : (F.flags i).mark y = 0 := image_eq_zero_of_notMem_tsupport
    (show y ∉ tsupport (F.flags i).mark from fun e ↦ hm (Or.inl e))
  have hb : (F.flags i).peg y = 0 := image_eq_zero_of_notMem_tsupport
    (show y ∉ tsupport (F.flags i).peg from fun e ↦ hm (Or.inr e))
  rw [ha,hb]

def rawFar (q : Fin 4 → Time) (x : E) : E :=
  x + ∑ i, ((placed S i).motion ((F.flags i).val ((placed S i).read x)) (q i) x - x)

theorem point_zero_partner (q : Fin 4 → Time) (x y : E)
    (h : ∀ i, (F.flags i).val ((placed S i).read y) = 0) :
    F.rawSystem.point q x y = F.rawFar q x := by
  apply congrArg (x + ·)
  apply Finset.sum_congr rfl
  intro i _
  change (placed S i).motion ((F.flags i).controls ((placed S i).read x) ((placed S i).read y)) (q i) x - x = _
  have hm : (F.flags i).mark ((placed S i).read y) = 0 := congrArg Prod.fst (h i)
  have hp : (F.flags i).peg ((placed S i).read y) = 0 := congrArg Prod.snd (h i)
  simp only [Flags.controls,eitherFlag,hm,hp,sub_zero,mul_one,sub_sub_cancel,Flags.val]

theorem point_collar (q : Fin 4 → Time) {x : E} (hx : 1/2 ≤ ‖x‖) (y : E) :
    F.rawSystem.point q x y = x :=
  F.rawSystem.no_room q (x := x) (fun i hi ↦ hx.not_gt (S.disk.room_bounded ((F.room_eq i) ▸ hi))) y

private theorem exists_far (r : ℝ) : ∃ x : E, r < ‖x‖ := by
  obtain ⟨x,hx⟩ := exists_norm_eq E (show 0 ≤ |r|+1 by positivity)
  exact ⟨x,by rw [hx]; linarith [le_abs_self r]⟩

theorem rawFar_collar (q : Fin 4 → Time) {x : E} (hx : 1/2 ≤ ‖x‖) :
    F.rawFar q x = x := by
  obtain ⟨R,-,hR⟩ := F.exists_zero_flags
  obtain ⟨y,hy⟩ := exists_far R
  exact (F.point_zero_partner q x y (hR y hy)).symm.trans (F.point_collar q hx y)

theorem exterior_pair : ∃ R > (1:ℝ), ∀ q (p : E × E), R < max ‖p.1‖ ‖p.2‖ →
    F.rawSystem.pair q p = Prod.map (F.rawFar q) (F.rawFar q) p := by
  obtain ⟨R,hR,h⟩ := F.exists_zero_flags
  refine ⟨R,hR,fun q p hp ↦ ?_⟩
  rcases lt_max_iff.mp hp with hx | hy
  · have hc : 1/2 ≤ ‖p.1‖ := by linarith
    exact Prod.ext ((F.point_collar q hc _).trans (F.rawFar_collar q hc).symm)
      (F.point_zero_partner q _ _ (h _ hx))
  · have hc : 1/2 ≤ ‖p.2‖ := by linarith
    exact Prod.ext (F.point_zero_partner q _ _ (h _ hy))
      ((F.point_collar q hc _).trans (F.rawFar_collar q hc).symm)

end Selection
end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
