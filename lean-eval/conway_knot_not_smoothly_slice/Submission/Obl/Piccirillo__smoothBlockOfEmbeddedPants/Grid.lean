import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Polar

namespace Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants

open Function Set Filter Metric
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open scoped Topology ContDiff

/-- Interpolate monotone grid data, confining the rise on each grid interval to a gap
that misses the marked points. The function is constant on the two infinite tails. -/
private theorem interpolate (n : ℕ) (v : ℕ → ℝ) (S : Finset ℝ)
    (inc : ∀ i < n, v i ≤ v (i+1)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Monotone g ∧ (∀ x ≤ 0, g x = v 0) ∧
      (∀ x ≥ (n:ℝ), g x = v n) ∧ (∀ i ≤ n, g i = v i) ∧
      ∀ x ∈ S, x ∈ Icc 0 (n:ℝ) → ∃ i ≤ n, |x-i| ≤ 1 ∧ g x = v i := by
  classical
  induction n with
  | zero =>
    exact ⟨fun _ => v 0,contDiff_const,monotone_const,fun _ _ => rfl,fun _ _ => rfl,
      fun _ hi => by simp [Nat.eq_zero_of_le_zero hi],fun x _ hx => ⟨0,le_rfl,by simpa using
        (show |x| ≤ 1 by rw [show x = 0 from le_antisymm hx.2 hx.1]; norm_num),rfl⟩⟩
  | succ n ih =>
    obtain ⟨g,hg,mg,lo,up,atGrid,atMarks⟩ := ih (fun _ hi => inc _ (Nat.lt_succ_of_lt hi))
    let E := S.erase (n:ℝ)
    have hE : (n:ℝ) ∉ E := by simp [E]
    obtain ⟨d,hd,hsep⟩ := Metric.mem_nhds_iff.mp (E.finite_toSet.isClosed.isOpen_compl.mem_nhds hE)
    let b := (n:ℝ) + min d 1
    have hb : (n:ℝ) < b := lt_add_of_pos_right _ (lt_min hd zero_lt_one)
    have hbn : b ≤ n+1 := by dsimp [b]; linarith [min_le_right d 1]
    let k := v (n+1) - v n
    have hk : 0 ≤ k := sub_nonneg.mpr (inc n (Nat.lt_succ_self n))
    let f (x : ℝ) := g x + k * step n b x
    have below {x : ℝ} (h : x ≤ n) : f x = g x := by simp [f,step_zero hb h]
    have above {x : ℝ} (h : b ≤ x) : f x = v (n+1) := by
      simp [f,up x (hb.le.trans h),k,step_one hb h]
    refine ⟨f,hg.add (contDiff_const.mul (step_smooth ..)),
      fun x y h => add_le_add (mg h) (mul_le_mul_of_nonneg_left (step_mono hb h) hk),
      fun x hx => (below (hx.trans (Nat.cast_nonneg n))).trans (lo _ hx),
      fun x hx => above (hbn.trans (by simpa using hx)),?_,?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le hi with hl | rfl
      · exact (below (by exact_mod_cast Nat.le_of_lt_succ hl)).trans (atGrid i (Nat.le_of_lt_succ hl))
      · exact above (by simpa using hbn)
    · intro x hx hI
      by_cases h : x ≤ n
      · obtain ⟨i,hi,hdist,he⟩ := atMarks x hx ⟨hI.1,h⟩
        exact ⟨i,Nat.le_succ_of_le hi,hdist,(below h).trans he⟩
      have nx := lt_of_not_ge h
      have hxE : x ∈ E := Finset.mem_erase.mpr ⟨nx.ne',hx⟩
      have dist' : d ≤ dist x n := le_of_not_gt fun hh => hsep (mem_ball.mpr hh) hxE
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr nx)] at dist'
      refine ⟨n+1,le_rfl,?_,above ?_⟩
      · rw [Nat.cast_succ,abs_le]; obtain ⟨_,hup⟩ := hI; push_cast at hup; constructor <;> linarith
      · dsimp [b]; linarith [min_le_left d 1]

/-- A smooth coordinate change sends an integer grid to the specified increasing grid.
The images of finitely many marked points lie within 1/64 of grid values. -/
theorem grid_change (n : ℕ) (v : ℕ → ℝ) (S : Finset ℝ)
    (inc : ∀ i < n, v i + 1/64 ≤ v (i+1)) :
    ∃ e : ℝ ≃o ℝ, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      (∀ i ≤ n, e i = v i) ∧ ∀ x ∈ S, x ∈ Icc 0 (n:ℝ) →
        ∃ i ≤ n, |e x - v i| ≤ 1/64 := by
  let w (i : ℕ) := v i - (i:ℝ)/64
  obtain ⟨g,hg,mg,lo,up,grid,marked⟩ := interpolate n w S (by
    intro i hi; dsimp [w]; push_cast; linarith [inc i hi])
  let f (x : ℝ) := x/64 + g x
  have smooth : ContDiff ℝ ∞ f := (contDiff_id.div_const _).add hg
  have mono : StrictMono f := fun _ _ h => add_lt_add_of_lt_of_le (div_lt_div_of_pos_right h (by norm_num)) (mg h.le)
  have surj : Surjective f := by
    apply smooth.continuous.surjective
    · rw [Filter.tendsto_atTop]
      intro b
      filter_upwards [eventually_ge_atTop (n:ℝ), eventually_ge_atTop (64*(b-w n))] with x hx hx'
      dsimp [f]; rw [up _ hx]; linarith
    · rw [Filter.tendsto_atBot]
      intro b
      filter_upwards [eventually_le_atBot (0:ℝ), eventually_le_atBot (64*(b-w 0))] with x hx hx'
      dsimp [f]; rw [lo _ hx]; linarith
  let e := StrictMono.orderIsoOfSurjective f mono surj
  have der (x : ℝ) : HasDerivAt f (1/64 + deriv g x) x := by
    exact ((hasDerivAt_id x).div_const 64).add ((hg.differentiable (by simp) x).hasDerivAt)
  have si : ContDiff ℝ ∞ e.symm :=
    e.toHomeomorph.contDiff_symm_deriv (fun x => by linarith [mg.deriv_nonneg (x := x)] :
      ∀ x, (1/64 : ℝ) + deriv g x ≠ 0) der smooth
  refine ⟨e,smooth,si,fun i hi => ?_,fun x hx hm => ?_⟩
  · change (i:ℝ)/64 + g i = v i
    rw [grid i hi]; dsimp [w]; ring
  · obtain ⟨i,hi,he,hg⟩ := marked x hx hm
    refine ⟨i,hi,?_⟩
    change |x/64 + g x - v i| ≤ 1/64
    rw [hg,show x/64 + w i - v i = (x-i)/64 by dsimp [w]; ring,abs_div]
    norm_num
    linarith

end Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants
