import Submission.Obl.k4_general_wide_layer_offset_comparison.ProjectedLayers
import Submission.Obl.k4_general_wide_layer_offset_comparison.ShortDomainMenus

/-!
# Short-code menus of a projected layer and their original budget

Every point of a projected label, at every unit time, has its exact short
domain code in a finite menu of the label. The menus, weighted by the
short-domain reference `q χ (q g) a^d π(bin)`, cost at most `240 H₀^5`:
the menus are paid by the label's own original reference weight.
-/

namespace Submission.Obl.k4_general_wide_layer_offset_comparison

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace ProjectedLayer

variable {α : Type} [MeasurableSpace α]

theorem short_menus (L : ProjectedLayer α) (p : Parent α) {k : ℕ} {s m H₀ q g : ℝ}
    (hL : L.Valid p k s m H₀) (hH₀ : 1 ≤ H₀) (hq : 0 < q) (hq1 : q ≤ 1) (hg : 0 < g)
    (hbβ : q * g ≤ L.β) (hβg : L.β ≤ H₀ * g) :
    ∃ D : Fin L.count → Finset (ℤ × ℤ × ℤ),
      (∀ j, ∀ l ∈ L.C j, ∀ t ∈ Icc (0 : ℝ) 1,
        movingDomainCode q g (q * g) (p.b k l 1) (p.b k l 4) t ∈ D j) ∧
      (∑ j, ∑ _D ∈ D j, ENNReal.ofReal (q * p.N k ^ (-m) * (q * g) * (p.N k ^ (-s)) ^ p.d) *
        p.π k {w : ℝ | ⌊w / p.N k ^ (-m)⌋ = L.tag j 0}) ≤ ENNReal.ofReal (240 * H₀ ^ 5) := by
  rcases hL with ⟨hβ, hlo, hhi, hmeas, hdisj, hi, hbudget⟩
  have hbg : q * g ≤ g := mul_le_of_le_one_left hg.le hq1
  obtain ⟨D, hcover, hcost⟩ := exists_moving_domain_menus_with_budget_relaxed
    hH₀ hq hq1 (mul_pos hq hg) hbg (fun _ : Fin L.count => L.β) L.u L.v
    (fun _ => hbβ) (fun _ => hβg) (L.unscaledWeight p k s m)
  refine ⟨D, ?_, ?_⟩
  · intro j l hl t ht
    apply hcover j _ _ t ht
    intro t' ht'
    have hh := ((hi j).2.2.2.1 l hl).2.2 t' ht'
    simpa [Submission.Obl.k4_critical_intercept_concentration.Data.x] using hh.1
  · have href (j : Fin L.count) :
        ENNReal.ofReal L.β * L.unscaledWeight p k s m j = L.referenceWeight p k s m j := by
      dsimp [unscaledWeight, referenceWeight]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hβ.le]
      rw [mul_comm L.β]
    simp_rw [href] at hcost
    have hsplit (j : Fin L.count) :
        ENNReal.ofReal (q * p.N k ^ (-m) * (q * g) * (p.N k ^ (-s)) ^ p.d) *
          p.π k {w : ℝ | ⌊w / p.N k ^ (-m)⌋ = L.tag j 0} =
        ENNReal.ofReal (q * (q * g)) * L.unscaledWeight p k s m j := by
      dsimp only [unscaledWeight]
      rw [show q * p.N k ^ (-m) * (q * g) * (p.N k ^ (-s)) ^ p.d =
          (q * (q * g)) * (p.N k ^ (-m) * (p.N k ^ (-s)) ^ p.d) by ring,
        ENNReal.ofReal_mul (by positivity), mul_assoc]
    calc
      _ = ∑ j, ((D j).card : ℝ≥0∞) * (ENNReal.ofReal (q * (q * g)) *
          L.unscaledWeight p k s m j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_const, nsmul_eq_mul, hsplit]
      _ ≤ ENNReal.ofReal (240 * H₀ ^ 4) * ∑ j, L.referenceWeight p k s m j := hcost
      _ ≤ ENNReal.ofReal (240 * H₀ ^ 4) * ENNReal.ofReal H₀ := mul_le_mul' le_rfl hbudget
      _ = ENNReal.ofReal (240 * H₀ ^ 5) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end ProjectedLayer
end
end Submission.Obl.k4_general_wide_layer_offset_comparison
