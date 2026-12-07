import Mathlib

namespace Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop

open Set Metric Topology
open scoped unitInterval

noncomputable section

/-- Perturb a continuous map off the origin while fixing the part far from zero. -/
private theorem avoid_zero {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : Module.finrank ℝ D < Module.finrank ℝ E) (f : C(D, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(D, {v : E // v ≠ 0}), ∀ z, 3 * ε ≤ ‖f z‖ → (g z).val = f z := by
  obtain ⟨s, hs, hsf, -⟩ := f.continuous.exists_contDiff_approx 1
    (ε := fun _ ↦ ε) continuous_const (fun _ ↦ hε)
  have hd := (hs.differentiable (by simp)).dense_compl_range_of_finrank_lt_finrank h
  obtain ⟨p, hp', hp⟩ := hd.exists_mem_open (isOpen_ball (x := (0 : E)) (ε := ε))
    ⟨0, mem_ball_self hε⟩
  have hpn : ‖p‖ < ε := mem_ball_zero_iff.mp hp
  let w (z : D) : ℝ := max 0 (min 1 (3 - ‖f z‖ / ε))
  let d (z : D) := (s z - f z) - p
  have hdn (z : D) : ‖d z‖ < 2 * ε := by
    have hh := hsf z
    rw [dist_eq_norm] at hh
    exact lt_of_le_of_lt (norm_sub_le _ _) (by linarith)
  let g (z : D) := f z + w z • d z
  have hn (z : D) : g z ≠ 0 := by
    by_cases hz : ‖f z‖ ≤ 2 * ε
    · have hw : w z = 1 := by
        have := (div_le_iff₀ hε).mpr hz
        simp [w, min_eq_left (show 1 ≤ 3 - ‖f z‖ / ε by linarith)]
      intro hh
      change f z + w z • (s z - f z - p) = 0 at hh
      rw [hw, one_smul] at hh
      exact hp' ⟨z, by linear_combination (norm := abel) hh⟩
    · have hw : ‖w z‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left ..)]
        exact max_le zero_le_one (min_le_left ..)
      intro hh
      have he : f z = -(w z • d z) := eq_neg_of_add_eq_zero_left hh
      have hle : ‖f z‖ ≤ ‖d z‖ := by
        rw [he, norm_neg, norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) hw
      linarith [hdn z]
  refine ⟨⟨fun z ↦ ⟨g z, hn z⟩, Continuous.subtype_mk ?_ _⟩, ?_⟩
  · dsimp [g, w, d]
    fun_prop (disch := positivity)
  · intro z hz
    have hdiv := (le_div_iff₀ hε).mpr hz
    have hw : w z = 0 := max_eq_left (min_le_of_right_le (by linarith))
    simp [g, hw]

/-- The punctured real vector space is connected on homotopy groups below the
dimension of its unit sphere. A perturbation of the linear contraction can be
chosen fixed on the boundary of its parameter cylinder. -/
theorem subsingleton_pi_punctured {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) (hn : n + 1 < Module.finrank ℝ E)
    (e : {v : E // v ≠ 0}) : Subsingleton (π_ n {v : E // v ≠ 0} e) := by
  suffices contract : ∀ a : GenLoop (Fin n) {v : E // v ≠ 0} e,
      GenLoop.Homotopic a GenLoop.const by
    exact ⟨by rintro ⟨a⟩ ⟨b⟩; exact Quotient.sound ((contract a).trans (contract b).symm)⟩
  intro a
  let D := ℝ × (Fin n → ℝ)
  let proj (s : ℝ) : I := projIcc 0 1 zero_le_one s
  let ι (z : I × (Fin n → I)) : D := (z.1, fun i ↦ z.2 i)
  let f : C(D, E) := ⟨fun z ↦
    (1 - (proj z.1 : ℝ)) • (a (fun i ↦ proj (z.2 i))).val + (proj z.1 : ℝ) • e.val, by
      dsimp [proj, D]; fun_prop⟩
  have hι (t : I) (u : Fin n → I) :
      f (ι (t, u)) = (1 - (t : ℝ)) • (a u).val + (t : ℝ) • e.val := by simp [f, ι, proj]
  obtain ⟨u₀, -, hu⟩ := isCompact_univ.exists_isMinOn (f := fun u ↦ ‖(a u).val‖)
    univ_nonempty ((continuous_subtype_val.comp a.val.continuous).norm.continuousOn)
  let ε := min ‖(a u₀).val‖ ‖e.val‖ / 3
  have hε : 0 < ε := div_pos (lt_min (norm_pos_iff.mpr (a _).property) (norm_pos_iff.mpr e.2))
    (by norm_num)
  have hsmall : 3 * ε = min ‖(a u₀).val‖ ‖e.val‖ := by dsimp [ε]; ring
  obtain ⟨g, hg⟩ := avoid_zero (D := D) (by simpa [D, Module.finrank_prod, Nat.add_comm] using hn)
    f hε
  have hedge (t : I) (u : Fin n → I) (hu' : a u = e) : f (ι (t,u)) = e.val := by
    rw [hι, hu', ← add_smul, sub_add_cancel, one_smul]
  refine ⟨{ toFun := fun z ↦ g (ι z)
            continuous_toFun := g.continuous.comp (by dsimp [ι, D]; fun_prop)
            map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro u
    apply Subtype.ext
    have h0 : f (ι (0,u)) = (a u).val := by simp [hι]
    exact (hg _ (h0 ▸ hsmall ▸ (min_le_left ..).trans (hu (mem_univ u)))).trans h0
  · intro u
    apply Subtype.ext
    have h1 : f (ι (1,u)) = e.val := by simp [hι]
    exact (hg _ (h1 ▸ hsmall ▸ min_le_right ..)).trans h1
  · intro t u hb
    apply Subtype.ext
    have he := hedge t u (a.property u hb)
    exact ((hg _ (he ▸ hsmall ▸ min_le_right ..)).trans he).trans (congrArg Subtype.val (a.2 u hb)).symm

end
end Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop
