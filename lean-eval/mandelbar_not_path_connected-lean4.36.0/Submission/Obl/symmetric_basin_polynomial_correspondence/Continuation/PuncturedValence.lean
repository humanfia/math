import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.ProperPolynomial

open Set Filter Topology Function

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- A uniformly finite-valent open map on the punctured plane omits one
fixed disk both near zero and near infinity. -/
theorem punctured_open_finite_valence_avoids_disk {f : ℂ → ℂ}
    (hf : ∀ W : Set ℂ, W ⊆ {0}ᶜ → IsOpen W → IsOpen (f '' W))
    {N : ℕ} (hN : ∀ (s : Finset ℂ) (y : ℂ),
      (∀ x ∈ s, x ≠ 0 ∧ f x = y) → s.card ≤ N) :
    ∃ (a : ℂ) (ε : ℝ), 0 < ε ∧
      (∀ᶠ w in 𝓝[≠] (0 : ℂ), ε ≤ ‖f w - a‖) ∧
      (∀ᶠ w in cocompact ℂ, ε ≤ ‖f w - a‖) := by
  classical
  let P : ℕ → Prop := fun n => ∃ (s : Finset ℂ) (y : ℂ),
    s.card = n ∧ ∀ x ∈ s, x ≠ 0 ∧ f x = y
  have hP0 : P 0 := ⟨∅, 0, rfl, by simp⟩
  obtain ⟨s, y, hsc, hsy⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) hP0
  have hmax : ∀ (t : Finset ℂ) (v : ℂ),
      (∀ x ∈ t, x ≠ 0 ∧ f x = v) → t.card ≤ s.card := by
    intro t v ht
    rw [hsc]
    exact Nat.le_findGreatest (hN t v ht) ⟨t, v, rfl, ht⟩
  obtain ⟨O, hO, hsep⟩ := s.finite_toSet.t2_separation
  let W : s → Set ℂ := fun x => O x ∩ Metric.ball x (‖(x : ℂ)‖ / 2)
  have hx0 (x : s) : (x : ℂ) ≠ 0 := (hsy x x.property).1
  have hxp (x : s) : 0 < ‖(x : ℂ)‖ / 2 := div_pos (norm_pos_iff.mpr (hx0 x)) (by norm_num)
  have hWx (x : s) : (x : ℂ) ∈ W x := ⟨(hO x).1, Metric.mem_ball_self (hxp x)⟩
  have hWo (x : s) : IsOpen (W x) := (hO x).2.inter Metric.isOpen_ball
  have hWsub (x : s) : W x ⊆ ({0}ᶜ : Set ℂ) := by
    intro v hv hv0
    change v = 0 at hv0
    have hh := Metric.mem_ball.mp hv.2
    rw [hv0, dist_zero_left] at hh
    linarith [norm_pos_iff.mpr (hx0 x)]
  let K : Set ℂ := ⋃ x : s, Metric.closedBall (x : ℂ) (‖(x : ℂ)‖ / 2)
  have hK : IsCompact K := isCompact_iUnion (fun x => isCompact_closedBall _ _)
  have hK0 : (0 : ℂ) ∉ K := by
    intro h
    obtain ⟨x, hx⟩ := mem_iUnion.mp h
    have hh := Metric.mem_closedBall.mp hx
    simp only [dist_zero_left] at hh
    linarith [norm_pos_iff.mpr (hx0 x)]
  have hI : (⋂ x : s, f '' W x) ∈ 𝓝 y := by
    apply Filter.iInter_mem.mpr
    intro x
    exact (hf _ (hWsub x) (hWo x)).mem_nhds ⟨x, hWx x, (hsy x x.property).2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hI
  have hbound (w : ℂ) (hw : w ∉ K) (hw0 : w ≠ 0) : ε ≤ ‖f w - y‖ := by
    by_contra hbad
    have hmem : ∀ x : s, f w ∈ f '' W x := by
      intro x
      exact mem_iInter.mp (hball (by simpa only [Metric.mem_ball, dist_eq_norm] using
        (not_le.mp hbad))) x
    choose v hv hvf using hmem
    have hvi : Injective v := by
      intro i j hij
      apply Subtype.ext
      by_contra hne
      exact Set.disjoint_left.mp (hsep i.property j.property hne) (hv i).1 (hij ▸ (hv j).1)
    let t : Finset ℂ := Finset.univ.image v
    have htc : t.card = s.card := by
      rw [Finset.card_image_of_injective _ hvi]
      simp
    have hwt : w ∉ t := by
      rintro hh
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
      exact hw (mem_iUnion.mpr ⟨i, Metric.ball_subset_closedBall (hv i).2⟩)
    have hcard := hmax (insert w t) (f w) (fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨hw0, rfl⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨hWsub i (hv i), hvf i⟩)
    rw [Finset.card_insert_of_notMem hwt, htc] at hcard
    omega
  refine ⟨y, ε, hε, ?_, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds hK0),
      self_mem_nhdsWithin] with w hw hw0
    exact hbound w hw hw0
  · filter_upwards [hK.compl_mem_cocompact,
      (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with w hw hw0
    exact hbound w hw hw0

/-- Omitting a disk on a punctured neighborhood rules out an essential
singularity: the shifted reciprocal has a removable singularity. -/
theorem meromorphicAt_of_eventually_avoids_disk {f : ℂ → ℂ} {a : ℂ} {ε : ℝ}
    (hd : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ f w)
    (hε : 0 < ε) (he : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ε ≤ ‖f w - a‖) :
    MeromorphicAt f 0 := by
  classical
  let r : ℂ → ℂ := fun w => (f w - a)⁻¹
  have hr : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ r w := by
    filter_upwards [hd, he] with w hw hh
    exact (hw.sub_const a).inv (norm_pos_iff.mp (hε.trans_le hh))
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ)) (fun w => ‖r w - r 0‖) := by
    refine ⟨ε⁻¹ + ‖r 0‖, ?_⟩
    change ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖r w - r 0‖ ≤ ε⁻¹ + ‖r 0‖
    filter_upwards [he] with w hw
    apply (norm_sub_le _ _).trans
    apply add_le_add _ le_rfl
    dsimp only [r]
    rw [norm_inv]
    exact inv_anti₀ hε hw
  have hl := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hr hb
  let g := Function.update r 0 (limUnder (𝓝[≠] (0 : ℂ)) r)
  have hgc : ContinuousAt g 0 := continuousAt_update_same.mpr hl
  have hgd : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ g w := by
    filter_upwards [hr, self_mem_nhdsWithin] with w hw hw0
    have heq : g =ᶠ[𝓝 w] r := by
      filter_upwards [eventually_ne_nhds hw0] with z hz
      simp only [g, Function.update_of_ne hz]
    exact heq.differentiableAt_iff.mpr hw
  have hga := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hgd hgc
  have hm : MeromorphicAt r 0 := hga.meromorphicAt.congr (by
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [g, Function.update_of_ne hw])
  convert! hm.inv.add (MeromorphicAt.const a 0) using 1
  ext w
  simp [r]

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
