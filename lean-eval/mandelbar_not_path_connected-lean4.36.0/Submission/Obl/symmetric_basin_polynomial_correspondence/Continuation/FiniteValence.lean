import Submission.Port.RealIrreducible
import Submission.Obl.exterior_parametrization_saturation_bound.EntireProper

open Set Filter Topology Function

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- An open map with a uniform bound on finite subsets of its fibers omits
one disk outside a bounded set. Choose a fiber of maximal cardinality and
separate its points by small open neighborhoods. -/
theorem open_map_finite_valence_avoids_disk {f : ℂ → ℂ} (hf : IsOpenMap f)
    {N : ℕ} (hN : ∀ (s : Finset ℂ) (y : ℂ), (∀ x ∈ s, f x = y) → s.card ≤ N) :
    ∃ (a : ℂ) (ε : ℝ), 0 < ε ∧ ∀ᶠ w in cocompact ℂ, ε ≤ ‖f w - a‖ := by
  classical
  let P : ℕ → Prop := fun n => ∃ (s : Finset ℂ) (y : ℂ),
    s.card = n ∧ ∀ x ∈ s, f x = y
  have hP0 : P 0 := ⟨∅, 0, rfl, by simp⟩
  obtain ⟨s, y, hsc, hsy⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) hP0
  have hmax : ∀ (t : Finset ℂ) (v : ℂ), (∀ x ∈ t, f x = v) → t.card ≤ s.card := by
    intro t v ht
    rw [hsc]
    exact Nat.le_findGreatest (hN t v ht) ⟨t, v, rfl, ht⟩
  obtain ⟨O, hO, hsep⟩ := s.finite_toSet.t2_separation
  let W : ℂ → Set ℂ := fun x => O x ∩ Metric.ball 0 (‖x‖ + 1)
  have hWx (x : ℂ) : x ∈ W x := ⟨(hO x).1, by simp⟩
  have hWo (x : ℂ) : IsOpen (W x) := (hO x).2.inter Metric.isOpen_ball
  have hI : (⋂ x : s, f '' W x) ∈ 𝓝 y := by
    apply Filter.iInter_mem.mpr
    intro x
    apply (hf _ (hWo x)).mem_nhds
    exact ⟨x, hWx x, hsy x x.property⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hI
  let R : ℝ := ∑ x : s, (‖(x : ℂ)‖ + 1)
  refine ⟨y, ε, hε, ?_⟩
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop R)] with w hw
  by_contra hbad
  have hmem : ∀ x : s, f w ∈ f '' W x := by
    intro x
    exact mem_iInter.mp (hball (by simpa only [Metric.mem_ball, dist_eq_norm] using
      (not_le.mp hbad))) x
  choose v hv hvf using hmem
  have hvn (x : s) : ‖v x‖ < R := by
    apply (mem_ball_zero_iff.mp (hv x).2).trans_le
    dsimp only [R]
    exact Finset.single_le_sum (f := fun i : s => ‖(i : ℂ)‖ + 1) (fun i _ => by positivity) (Finset.mem_univ x)
  have hvi : Injective v := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have hd := hsep i.property j.property hne
    exact Set.disjoint_left.mp hd (hv i).1 (hij ▸ (hv j).1)
  let t : Finset ℂ := Finset.univ.image v
  have htc : t.card = s.card := by
    rw [Finset.card_image_of_injective _ hvi]
    simp
  have hwt : w ∉ t := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have hlt := hvn i
    rw [hi] at hlt
    exact (not_lt_of_ge hw.le) hlt
  have hbound := hmax (insert w t) (f w) (fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rfl
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hvf i)
  rw [Finset.card_insert_of_notMem hwt, htc] at hbound
  omega

/-- Uniform finite valence forces a nonconstant entire function to be proper.
The local finite-fiber argument replaces any appeal to Picard's theorem. -/
theorem entire_finite_valence_isProper {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ w, f w ≠ f 0) {N : ℕ}
    (hN : ∀ (s : Finset ℂ) (y : ℂ), (∀ x ∈ s, f x = y) → s.card ≤ N) :
    IsProperMap f := by
  have hfo : IsOpenMap f := by
    rcases AnalyticOnNhd.is_constant_or_isOpenMap
      (fun w (_ : w ∈ (univ : Set ℂ)) => hf.analyticAt w)
      with ⟨a, ha⟩ | ho
    · obtain ⟨w, hw⟩ := hne
      exact (hw (by rw [ha w, ha 0])).elim
    · exact ho
  obtain ⟨a, ε, hε, he⟩ := open_map_finite_valence_avoids_disk hfo hN
  exact isProperMap_iff_tendsto_cocompact.mpr
    ⟨hf.continuous, Submission.Obl.exterior_parametrization_saturation_bound.entire_proper_of_eventually_avoids_disk hf hne hε he⟩

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
