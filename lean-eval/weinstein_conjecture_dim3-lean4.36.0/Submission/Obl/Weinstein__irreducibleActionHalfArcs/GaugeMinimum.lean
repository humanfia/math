import Mathlib

/-! # Minimization of a gauge distance in a compactly embedded graph domain -/

noncomputable section

namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs

open Filter Set Function
open scoped Topology

variable {X H Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Minimize a shifted squared derivative norm and a continuous nonnegative function
of the compactly embedded field. The representatives condition permits a periodic
constant gauge direction. The midpoint identity upgrades compactness in the field
to strong convergence in the graph norm. -/
theorem exists_graph_minimum (J : X →L[ℝ] H) (A : X →L[ℝ] Z) (b : Z) (V : H → ℝ)
    (hJ : IsCompactOperator J) (hgraph : ∀ x, ‖x‖^2 = ‖J x‖^2 + ‖A x‖^2)
    (hV : Continuous V) (hV0 : ∀ z, 0 ≤ V z)
    (reps : ∀ K : ℝ, ∃ R : ℝ, ∀ x, ‖A x - b‖^2 + V (J x) ≤ K →
      ∃ w, ‖w‖ ≤ R ∧ ‖A w - b‖^2 + V (J w) = ‖A x - b‖^2 + V (J x)) :
    ∃ w, ∀ x, ‖A w - b‖^2 + V (J w) ≤ ‖A x - b‖^2 + V (J x) := by
  let E := fun x => ‖A x - b‖^2 + V (J x)
  let m := sInf (range E)
  have hE0 : BddBelow (range E) := ⟨0, fun _ ⟨x, hx⟩ => hx ▸ add_nonneg (sq_nonneg _) (hV0 _)⟩
  have hmin (x : X) : m ≤ E x := csInf_le hE0 (mem_range_self x)
  obtain ⟨a, ha, hat, harm⟩ := exists_seq_tendsto_sInf (range_nonempty E) hE0
  obtain ⟨R, hR⟩ := reps (a 0)
  have hx (n : ℕ) : ∃ x, ‖x‖ ≤ R ∧ E x = a n := by
    obtain ⟨v, hv⟩ := harm n
    obtain ⟨x, hx, he⟩ := hR v (hv.trans_le (ha (Nat.zero_le n)))
    exact ⟨x, hx, he.trans hv⟩
  choose x hx hEx using hx
  obtain ⟨K, hK, hsub⟩ := hJ.image_closedBall_subset_compact R
  obtain ⟨y, _, φ, hφ, hyt⟩ := hK.tendsto_subseq
    (fun n => hsub (mem_image_of_mem J (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx n)))
  let u := x ∘ φ
  have hJu : Tendsto (fun n => J (u n)) atTop (𝓝 y) := hyt
  have hEu : Tendsto (fun n => E (u n)) atTop (𝓝 m) := by
    simpa only [u, comp_def, hEx] using hat.comp hφ.tendsto_atTop
  let L : Filter (ℕ × ℕ) := atTop
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) L atTop := by
    simpa only [L, ← prod_atTop_atTop_eq] using (tendsto_fst : Tendsto Prod.fst ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) atTop)
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) L atTop := by
    simpa only [L, ← prod_atTop_atTop_eq] using (tendsto_snd : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) atTop)
  have hJ₁ : Tendsto (fun n : ℕ × ℕ => J (u n.1)) L (𝓝 y) := hJu.comp hfst
  have hJ₂ : Tendsto (fun n : ℕ × ℕ => J (u n.2)) L (𝓝 y) := hJu.comp hsnd
  have hE₁ : Tendsto (fun n : ℕ × ℕ => E (u n.1)) L (𝓝 m) := hEu.comp hfst
  have hE₂ : Tendsto (fun n : ℕ × ℕ => E (u n.2)) L (𝓝 m) := hEu.comp hsnd
  let mid := fun n : ℕ × ℕ => (1/2 : ℝ) • (u n.1 + u n.2)
  have hmid : Tendsto (fun n => J (mid n)) L (𝓝 y) := by
    simpa [mid, ← two_smul ℝ y, smul_smul] using (hJ₁.add hJ₂).const_smul (1/2 : ℝ)
  let U := fun n : ℕ × ℕ => dist (J (u n.1)) (J (u n.2)) ^ 2 +
    2 * (E (u n.1) - V (J (u n.1)) + (E (u n.2) - V (J (u n.2)))) +
    4 * (V (J (mid n)) - m)
  have hU : Tendsto U L (𝓝 0) := by
    have hh := (((hJ₁.dist hJ₂).pow 2).add (((hE₁.sub (hV.continuousAt.tendsto.comp hJ₁)).add
      (hE₂.sub (hV.continuousAt.tendsto.comp hJ₂))).const_mul 2)).add
        (((hV.continuousAt.tendsto.comp hmid).sub_const m).const_mul 4)
    have heq : dist y y ^ 2 + 2 * (m - V y + (m - V y)) + 4 * (V y - m) = 0 := by
      simp only [dist_self, zero_pow (by decide : 2 ≠ 0), zero_add]
      ring
    simpa only [U, heq, Function.comp_apply] using hh
  have hle (n : ℕ × ℕ) : dist (u n.1) (u n.2) ^ 2 ≤ U n := by
    let v := u n.1
    let w := u n.2
    have hm : (1/2 : ℝ) • ((A v - b) + (A w - b)) = A (mid n) - b := by
      simp only [mid, map_smul, map_add, v, w]
      module
    have hp := parallelogram_law_with_norm ℝ (A v - b) (A w - b)
    have hsq := congrArg (fun z => ‖z‖^2) hm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1/2 : ℝ))] at hsq
    rw [show A v - b - (A w - b) = A v - A w by abel] at hp
    have hgr := hgraph (v-w)
    rw [map_sub, map_sub] at hgr
    simp only [U, dist_eq_norm]
    change ‖v-w‖^2 ≤ ‖J v-J w‖^2 + 2*(E v - V (J v) + (E w - V (J w))) +
      4*(V (J (mid n)) - m)
    have lower := hmin (mid n)
    dsimp only [E] at lower ⊢
    linarith only [hgr, lower, hp, show ‖(A v - b) + (A w - b)‖^2 = 4 * ‖A (mid n) - b‖^2 by
      nlinarith only [hsq]]
  have hC : CauchySeq u := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    have ht := squeeze_zero (fun n : ℕ × ℕ => sq_nonneg (dist (u n.1) (u n.2))) hle hU
    simpa only [Real.sqrt_sq (dist_nonneg (x := _) (y := _)), Real.sqrt_zero] using ht.sqrt
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hC
  have hEc : Continuous E := ((A.continuous.sub continuous_const).norm.pow 2).add (hV.comp J.continuous)
  have hew : E w = m := tendsto_nhds_unique (hEc.continuousAt.tendsto.comp hw) hEu
  exact ⟨w, fun x => hew.trans_le (hmin x)⟩

end Submission.Obl.Weinstein__irreducibleActionHalfArcs
