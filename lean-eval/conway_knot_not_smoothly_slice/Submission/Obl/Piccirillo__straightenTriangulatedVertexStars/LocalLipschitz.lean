import Submission.Lib.AffineApproximation.Lipschitz
import Submission.Obl.Piccirillo__linearizeBidiskDifference

/-! A piecewise regular chart has Lipschitz inverse near a point even when
several of its pieces meet there. -/

open Set Function Filter Metric LeanEval.KnotTheory
open scoped Topology NNReal

namespace Submission.Obl.Piccirillo__straightenTriangulatedVertexStars

/-- A continuous selection of finitely many Lipschitz functions on a closed
convex region has their common Lipschitz bound. Near any point, every active
formula already agrees at the point itself. -/
theorem lipschitzOn_finite_selection {ι : Type*} [Finite ι] {K : Set R3}
    (hc : IsClosed K) (hconv : Convex ℝ K) {f : R3 → R3} (hf : ContinuousOn f K)
    (u : ι → R3 → R3) (hsel : ∀ x ∈ K, ∃ i, f x = u i x)
    {k : ℝ≥0} (hu : ∀ i, LipschitzOnWith k (u i) K) : LipschitzOnWith k f K := by
  obtain ⟨F,hF⟩ := Submission.Obl.Piccirillo__linearizeBidiskDifference.continuous_extension hc hf
  have lip : LipschitzOnWith k F K := by
    apply Submission.Lib.AffineApproximation.lipschitzOn_of_eventually_dist_le hconv F.continuous
    intro x hx
    have near (i : ι) : ∀ᶠ y in 𝓝 x, y ∈ K → f y = u i y → f x = u i x := by
      by_cases eq : f x = u i x
      · exact Eventually.of_forall (fun _ _ _ => eq)
      have cl := hc.isClosed_eq hf (hu i).continuousOn
      filter_upwards [cl.isOpen_compl.mem_nhds (x := x) (fun h => eq h.2)] with y hy hY he
      exact (hy ⟨hY,he⟩).elim
    filter_upwards [((eventually_all.mpr near).filter_mono nhdsWithin_le_nhds), self_mem_nhdsWithin]
      with y hy hyK
    obtain ⟨i,hi⟩ := hsel y hyK
    rw [hF hyK, hF hx, hi, hy i hyK hi]
    exact (hu i).dist_le_mul _ hyK _ hx
  exact LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [← hF hx, ← hF hy]
    exact lip.dist_le_mul _ hx _ hy

/-- In source coordinates an open chart locally selects finitely many regular
C¹ formulas. The inverses of these formulas give local selections for the
inverse chart, hence a lower Lipschitz bound for the original map. -/
theorem inverse_lipschitz_near {ι : Type*} [Finite ι] (e : OpenPartialHomeomorph R3 R3)
    {c : R3} (hc : c ∈ e.source) (u : ι → R3 → R3)
    (hu : ∀ i, u i c = e c ∧ ContDiffAt ℝ 1 (u i) c ∧ Injective (fderiv ℝ (u i) c))
    (sel : ∀ᶠ x in 𝓝 c, ∃ i, e x = u i x) :
    ∃ (r : ℝ) (C : ℝ≥0), 0 < r ∧ closedBall (e c) r ⊆ e.target ∧
      LipschitzOnWith C e.symm (closedBall (e c) r) := by
  classical
  let _ := Fintype.ofFinite ι
  have inv (i : ι) : ∃ v : R3 → R3, (∀ᶠ x in 𝓝 c, v (u i x) = x) ∧
      ∃ k : ℝ≥0, ∃ U ∈ 𝓝 (e c), LipschitzOnWith k v U := by
    obtain ⟨value,sm,inj⟩ := hu i
    let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ (u i) c)
      (LinearMap.ker_eq_bot.mpr inj)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj))
    have d : HasFDerivAt (u i) (L : R3 →L[ℝ] R3) c :=
      (sm.differentiableAt one_ne_zero).hasFDerivAt
    refine ⟨sm.localInverse d one_ne_zero, (sm.hasStrictFDerivAt d one_ne_zero).eventually_left_inverse, ?_⟩
    rw [← value]
    exact (sm.to_localInverse d one_ne_zero).exists_lipschitzOnWith
  choose v left k U nhds lip using inv
  have near : ∀ᶠ y in 𝓝 (e c), ∃ i, e.symm y = v i y := by
    have tends : Tendsto e.symm (𝓝 (e c)) (𝓝 c) := by
      simpa only [e.left_inv hc] using (e.continuousAt_symm (e.map_source hc)).tendsto
    filter_upwards [tends.eventually sel, tends.eventually (eventually_all.mpr left),
      e.eventually_right_inverse' hc] with y ⟨i,hi⟩ hl he
    exact ⟨i, (hl i).symm.trans (congrArg (v i) (hi.symm.trans he))⟩
  have allU := eventually_all.mpr nhds
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (e.open_target.mem_nhds (e.map_source hc)) (inter_mem allU near))
  let C := Finset.univ.sup k
  have sub : closedBall (e c) r ⊆ e.target := fun _ h => (hball h).1
  refine ⟨r,C,hr,sub, lipschitzOn_finite_selection isClosed_closedBall (convex_closedBall _ _)
    (e.continuousOn_symm.mono sub) v (fun _ hy => (hball hy).2.2) (fun i => ?_)⟩
  exact ((lip i).mono (fun _ hx => (hball hx).2.1 i)).weaken
    (Finset.le_sup (f := k) (Finset.mem_univ i))

end Submission.Obl.Piccirillo__straightenTriangulatedVertexStars
