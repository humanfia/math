import Submission.Obl.br3_affine_block_law_closure_rules.PairMiddleCore
import Submission.Obl.br3_affine_block_law_closure_rules.FrameImages
import Submission.Obl.br3_affine_block_law_closure_rules.FiberCoarsening

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace PairDirectionData

variable {x q z s σ ρ κ ε : ℝ} {D : TiedBlockLaw x q z s σ ρ κ}
    (P : PairDirectionData D ε)

theorem pairAlpha_bound (b : D.PairIndex) : |P.pairAlpha b| ≤ 1 / 2 := by
  have hg := (abs_sub (D.g (D.pairAt b).2) (D.g (D.pairAt b).1)).trans
    (add_le_add (D.parameter_bound _).1 (D.parameter_bound _).1)
  have he := (abs_sub (D.e (D.pairAt b).2) (D.e (D.pairAt b).1)).trans
    (add_le_add (D.parameter_bound _).2 (D.parameter_bound _).2)
  cases hV : P.vertical <;> simp [pairAlpha, frameX, hV] <;> linarith

/-- The first coordinate product gives an x-dimensional longitudinal
population in every occupied normal-coordinate fiber. -/
theorem long_conditional_cap (hρ : 0 < ρ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    {b : D.PairIndex} (hb : 0 < P.pairMass b) (hk : 0 < D.ν (D.pairAt b).1)
    (m : Fin D.N → ℝ) (hm : ∀ a, 0 ≤ m a) {C : ℝ} (hC : 0 ≤ C)
    (hprod : TripleBound m (fun a => D.groupBins (D.pairAt b).1 a 0) (P.refinedMiddle b 0)
      (fun a => D.groupBins (D.pairAt b).1 a 2)
      (fiberIn (D.frameLaw (D.pairAt b).1) univ (fun a => D.groupBins (D.pairAt b).1 a 0))
      (fiberIn m univ (P.refinedMiddle b 0))
      (fiberIn (D.frameLaw (D.pairAt b).1) univ (fun a => D.groupBins (D.pairAt b).1 a 2)) C)
    (n : ℤ) (t R : ℝ) (hR : ρ ≤ R) :
    fiberIn (fun a => if |P.longCoord b a - t| ≤ R then m a else 0)
      univ (fun a => ⌊P.normalCoord b a / ρ⌋) n ≤
        (4 * C * ρ ^ (-κ) * ρ ^ (-(ε * x)) * R ^ x) *
          fiberIn m univ (fun a => ⌊P.normalCoord b a / ρ⌋) n := by
  classical
  have hR0 : 0 < R := hρ.trans_le hR
  let A := P.pairAlpha b * (1 + P.pairSlope b ^ 2)
  let B := fun a => P.tangentU (D.pairAt b).1 a + P.pairSlope b * P.tangentV (D.pairAt b).1 a
  have hs := P.slope_bound (D.pairAt b).1 (D.pairAt b).2
  have hsq : P.pairSlope b ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one (P.pairSlope b)).mpr hs
  have hAlo : ρ ^ ε ≤ |A| := by
    have ha : ρ ^ ε ≤ |P.pairAlpha b| := P.separated _ _ hb
    have hα := abs_nonneg (P.pairAlpha b)
    dsimp [A]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + P.pairSlope b ^ 2)]
    nlinarith [sq_nonneg (P.pairSlope b)]
  have hA0 : 0 < |A| := (Real.rpow_pos_of_pos hρ ε).trans_le hAlo
  have hA : A ≠ 0 := abs_pos.mp hA0
  have hA1 : |A| ≤ 1 := by
    have hα := P.pairAlpha_bound b
    dsimp [A]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + P.pairSlope b ^ 2)]
    nlinarith [abs_nonneg (P.pairAlpha b)]
  have hchange (a : Fin D.N) : P.longCoord b a = B a + A * D.o a (D.pairAt b).1 0 :=
    P.long_change hρ hb a
  have hCcap : 0 ≤ 4 * C * ρ ^ (-κ) * ρ ^ (-(ε * x)) * R ^ x := by positivity
  apply fiber_comparison_coarsen m _ (P.refinedMiddle b 0)
    (fun a => ⌊P.normalCoord b a / ρ⌋) (fun a c h => congrArg Prod.snd h) ?_ n
  intro u
  let E := univ.filter (fun a => P.refinedMiddle b 0 a = u ∧ |P.longCoord b a - t| ≤ R)
  have hleft : fiberIn (fun a => if |P.longCoord b a - t| ≤ R then m a else 0)
      univ (P.refinedMiddle b 0) u = ∑ a ∈ E, m a := by
    unfold fiberIn
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext a
    simp [E, and_assoc]
  rw [hleft]
  by_cases hE : E.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hE
    let c := (t - B a₀) / A
    let ℓ := (R + 2 * ρ) / |A|
    have hℓ : 0 ≤ ℓ := by dsimp [ℓ]; positivity
    have hwindow (a : Fin D.N) (ha : a ∈ E) : |D.o a (D.pairAt b).1 0 - c| ≤ ℓ := by
      have heq : D.groupBins (D.pairAt b).1 a 1 = D.groupBins (D.pairAt b).1 a₀ 1 := by
        have hh := congrArg Prod.fst ((mem_filter.mp ha).2.1.trans (mem_filter.mp ha₀).2.1.symm)
        simpa [refinedMiddle, pairLabel] using hh
      obtain ⟨hU, hV⟩ := P.tangent_close_of_group hρ heq
      have hB : |B a - B a₀| ≤ 2 * ρ := by
        have he : B a - B a₀ = (P.tangentU (D.pairAt b).1 a - P.tangentU (D.pairAt b).1 a₀) +
            P.pairSlope b * (P.tangentV (D.pairAt b).1 a - P.tangentV (D.pairAt b).1 a₀) := by dsimp [B]; ring
        rw [he]
        have hh : |P.pairSlope b * (P.tangentV (D.pairAt b).1 a - P.tangentV (D.pairAt b).1 a₀)| ≤ ρ := by
          rw [abs_mul]; exact (mul_le_mul hs hV (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact (abs_add_le _ _).trans (by linarith)
      apply (le_div_iff₀ hA0).mpr
      rw [← abs_mul]
      have he : (D.o a (D.pairAt b).1 0 - c) * A = (P.longCoord b a - t) - (B a - B a₀) := by
        rw [hchange]
        dsimp [c]
        field_simp
        ring
      rw [he]
      exact (abs_sub _ _).trans (by linarith [(mem_filter.mp ha).2.2])
    have hX := D.frame_x_image_cap hρ _ hk E c ℓ hℓ hwindow
    have hℓR : ℓ + ρ ≤ 4 * R / ρ ^ ε := by
      apply le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hρ ε) hAlo)
      apply (le_div_iff₀ hA0).mpr
      dsimp [ℓ]
      rw [add_mul, div_mul_cancel₀ _ hA0.ne']
      nlinarith
    have hX' : (∑ c ∈ E.image (fun a => D.groupBins (D.pairAt b).1 a 0),
        fiberIn (D.frameLaw (D.pairAt b).1) univ (fun a => D.groupBins (D.pairAt b).1 a 0) c) ≤
        (4 * ρ ^ (-κ) * ρ ^ (-(ε * x))) * R ^ x := by
      apply hX.trans
      apply le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hℓR hx)
        (Real.rpow_nonneg hρ.le _))
      rw [Real.div_rpow (by positivity) (Real.rpow_nonneg hρ.le _),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hR0.le, ← Real.rpow_mul hρ.le]
      have hfour : (4 : ℝ) ^ x ≤ 4 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hx1
      rw [Real.rpow_neg hρ.le (ε * x)]
      have hh := mul_le_mul_of_nonneg_left hfour
        (mul_nonneg (Real.rpow_nonneg hρ.le (-κ))
          (div_nonneg (Real.rpow_nonneg hR0.le x) (Real.rpow_nonneg hρ.le (ε * x))))
      convert hh using 1 <;> ring
    have hZ := fiber_reference_subprob (D.frameLaw (D.pairAt b).1) (D.frameLaw_nonneg _)
      (D.frameLaw_total _ hk) (fun a => D.groupBins (D.pairAt b).1 a 2)
      (univ.image (fun a => D.groupBins (D.pairAt b).1 a 2))
    have hmass := mass_le_named_triple m hm _ _ _ _ _ _ hprod
      (E.image (fun a => D.groupBins (D.pairAt b).1 a 0)) {u}
      (univ.image (fun a => D.groupBins (D.pairAt b).1 a 2)) E (by
        intro a ha _
        exact ⟨mem_image_of_mem _ ha, by simpa using (mem_filter.mp ha).2.1,
          mem_image_of_mem _ (mem_univ a)⟩)
    simp only [sum_singleton] at hmass
    apply hmass.trans
    have hn := fiberIn_nonneg hm univ (P.refinedMiddle b 0) u
    have hZnn : 0 ≤ ∑ c ∈ univ.image (fun a => D.groupBins (D.pairAt b).1 a 2),
        fiberIn (D.frameLaw (D.pairAt b).1) univ (fun a => D.groupBins (D.pairAt b).1 a 2) c :=
      sum_nonneg (fun c _ => fiberIn_nonneg (D.frameLaw_nonneg _) _ _ c)
    calc
      _ ≤ C * ((4 * ρ ^ (-κ) * ρ ^ (-(ε * x))) * R ^ x) *
          fiberIn m univ (P.refinedMiddle b 0) u * 1 := by gcongr
      _ = _ := by ring
  · have hz : E = ∅ := not_nonempty_iff_eq_empty.mp hE
    rw [hz, sum_empty]
    exact mul_nonneg hCcap (fiberIn_nonneg hm _ _ _)

end PairDirectionData
end Submission.Obl.br3_affine_block_law_closure_rules
