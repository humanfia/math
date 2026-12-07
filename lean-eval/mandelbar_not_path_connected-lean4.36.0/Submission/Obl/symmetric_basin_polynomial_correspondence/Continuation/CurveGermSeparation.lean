import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.CurveGermCenters
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.PrimitiveIntersection
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

open Set Filter Function Topology Metric

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

private theorem PowerCurveModel.square_injective_disk (M : PowerCurveModel)
    (hk : M.degree = 2) (h0 : (0 : ℂ) ∈ M.source) :
    ∃ R : ℝ, 0 < R ∧ InjOn (fun t : ℂ => (t ^ 2, M.second t)) (ball 0 R) := by
  obtain ⟨R, hR, hRM⟩ := Metric.mem_nhds_iff.mp (M.open_source.mem_nhds h0)
  refine ⟨R, hR, ?_⟩
  intro s hs t ht he
  have h₁ : s ^ 2 = t ^ 2 := congrArg Prod.fst he
  have h₂ : M.second s = M.second t := congrArg Prod.snd he
  apply M.injective_pair (hRM hs) (hRM ht)
  exact Prod.ext (by simpa only [hk] using congrArg (fun u => M.base + u) h₁) h₂

/-- Distinct primitive centered image germs meet only at their center
in sufficiently small parameter disks. -/
theorem PowerCurveModel.isolated_center_intersection (M N : PowerCurveModel)
    (hM0 : (0 : ℂ) ∈ M.source) (hN0 : (0 : ℂ) ∈ N.source)
    (hval : M.eval 0 = N.eval 0) (hne : M.germData 0 ≠ N.germData 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℂ, ‖s‖ < δ → ‖t‖ < δ →
      M.eval s = N.eval t → s = 0 ∧ t = 0 := by
  have hm : M.degree ≠ 0 := by have := M.degree_one_or_two; omega
  have hn : N.degree ≠ 0 := by have := N.degree_one_or_two; omega
  have hbase : M.base = N.base := by
    have h := congrArg Prod.fst hval
    simpa only [PowerCurveModel.eval, zero_pow hm, zero_pow hn, add_zero] using h
  have hpair {s t : ℂ} (he : M.eval s = N.eval t) :
      (s ^ M.degree, M.second s) = (t ^ N.degree, N.second t) := by
    have h₁ : M.base + s ^ M.degree = N.base + t ^ N.degree := congrArg Prod.fst he
    have h₂ : M.second s = N.second t := congrArg Prod.snd he
    rw [hbase] at h₁
    exact Prod.ext (add_left_cancel h₁) h₂
  have hsame (hk : M.degree = N.degree)
      (he : ∀ᶠ t in 𝓝 (0 : ℂ), M.second t = N.second t) : False := by
    apply hne
    apply Prod.ext hval
    apply Filter.map_congr
    filter_upwards [he] with t ht
    exact Prod.ext (by simp only [PowerCurveModel.eval, hbase, hk]) ht
  have hneg (hM : M.degree = 2) (hN : N.degree = 2)
      (he : ∀ᶠ t in 𝓝 (0 : ℂ), M.second t = N.second (-t)) : False := by
    apply hne
    apply Prod.ext hval
    change Filter.map M.eval (𝓝 0) = Filter.map N.eval (𝓝 0)
    have hnegmap : Filter.map (fun t : ℂ => -t) (𝓝 0) = 𝓝 0 := by
      have h := (Homeomorph.neg ℂ).map_nhds_eq 0
      change Filter.map (fun t : ℂ => -t) (𝓝 0) = 𝓝 (-0 : ℂ) at h
      simpa only [neg_zero] using h
    calc
      _ = Filter.map (N.eval ∘ (fun t : ℂ => -t)) (𝓝 0) := by
        apply Filter.map_congr
        filter_upwards [he] with t ht
        exact Prod.ext (by simp only [PowerCurveModel.eval, comp_apply, hbase, hM, hN, neg_sq]) ht
      _ = Filter.map N.eval (Filter.map (fun t : ℂ => -t) (𝓝 0)) := Filter.map_map.symm
      _ = _ := by rw [hnegmap]
  have hMa := M.second_analytic 0 hM0
  have hNa := N.second_analytic 0 hN0
  rcases M.degree_one_or_two with hM | hM <;> rcases N.degree_one_or_two with hN | hN
  · rcases linear_pair_intersection_dichotomy hMa hNa with he | ⟨δ, hδ, hδp⟩
    · exact (hsame (hM.trans hN.symm) he).elim
    · exact ⟨δ, hδ, fun s t hs ht he => hδp s t hs ht (by
        simpa only [hM, hN, pow_one] using hpair he)⟩
  · obtain ⟨R, hR, hi⟩ := N.square_injective_disk hN hN0
    obtain ⟨δ, hδ, hδp⟩ := linear_quadratic_pair_isolated_intersection hMa hNa hR hi
    exact ⟨δ, hδ, fun s t hs ht he => hδp s t hs ht (by
      simpa only [hM, hN, pow_one] using hpair he)⟩
  · obtain ⟨R, hR, hi⟩ := M.square_injective_disk hM hM0
    obtain ⟨δ, hδ, hδp⟩ := linear_quadratic_pair_isolated_intersection hNa hMa hR hi
    refine ⟨δ, hδ, fun s t hs ht he => ?_⟩
    have h := hδp t s ht hs (by simpa only [hM, hN, pow_one] using (hpair he).symm)
    exact h.symm
  · rcases quadratic_pair_intersection_dichotomy hMa hNa with he | he | ⟨δ, hδ, hδp⟩
    · exact (hsame (hM.trans hN.symm) he).elim
    · exact (hneg hM hN he).elim
    · exact ⟨δ, hδ, fun s t hs ht he => hδp s t hs ht (by
        simpa only [hM, hN] using hpair he)⟩

/-- The topology of normalized image germs is Hausdorff. -/
scoped instance instPowerCurveGermT2Space : T2Space PowerCurveGerm := by
  constructor
  intro g h hne
  by_cases hb : g.val.1 = h.val.1
  · obtain ⟨M, hM0, hMg⟩ := g.exists_centered_model
    obtain ⟨N, hN0, hNh⟩ := h.exists_centered_model
    have hval : M.eval 0 = N.eval 0 := by
      exact (congrArg (fun u : PowerCurveGerm => u.val.1) hMg).trans
        (hb.trans (congrArg (fun u : PowerCurveGerm => u.val.1) hNh).symm)
    have hdata : M.germData 0 ≠ N.germData 0 := by
      intro he
      apply hne
      exact hMg.symm.trans ((Subtype.ext he).trans hNh)
    obtain ⟨δ, hδ, hδp⟩ := M.isolated_center_intersection N hM0 hN0 hval hdata
    let A : Set M.source := {t | (t : ℂ) ∈ ball 0 δ}
    let B : Set N.source := {t | (t : ℂ) ∈ ball 0 δ}
    have hAo : IsOpen A := isOpen_ball.preimage continuous_subtype_val
    have hBo : IsOpen B := isOpen_ball.preimage continuous_subtype_val
    refine ⟨M.germ '' A, N.germ '' B, M.isOpenMap_germ A hAo, N.isOpenMap_germ B hBo,
      ⟨⟨0, hM0⟩, mem_ball_self (x := (0 : ℂ)) hδ, hMg⟩,
      ⟨⟨0, hN0⟩, mem_ball_self (x := (0 : ℂ)) hδ, hNh⟩, ?_⟩
    rw [Set.disjoint_left]
    intro u hu hv
    obtain ⟨s, hs, hsu⟩ := hu
    obtain ⟨t, ht, htu⟩ := hv
    have he : M.eval s = N.eval t :=
      congrArg (fun v : PowerCurveGerm => v.val.1) (hsu.trans htu.symm)
    obtain ⟨hs0, ht0⟩ := hδp s t (by simpa only [A, mem_setOf_eq, mem_ball_zero_iff] using hs)
      (by simpa only [B, mem_setOf_eq, mem_ball_zero_iff] using ht) he
    apply hdata
    have he' := congrArg Subtype.val (hsu.trans htu.symm)
    change M.germData s = N.germData t at he'
    simpa only [hs0, ht0] using he'
  · obtain ⟨A, B, hAo, hBo, hgA, hhB, hAB⟩ := t2_separation hb
    let ev : PowerCurveGerm → ℂ × ℂ := fun u => u.val.1
    refine ⟨ev ⁻¹' A, ev ⁻¹' B, hAo.preimage PowerCurveGerm.continuous_eval,
      hBo.preimage PowerCurveGerm.continuous_eval, hgA, hhB, ?_⟩
    exact hAB.preimage ev

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
