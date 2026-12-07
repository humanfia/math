-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralBushWindowCounts.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushWindowSpread
import Submission.Obl.br3_rw_epsilon_gain.GeneralWindowNumeric

open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high

/-! Window cardinality bounds from actual moments. -/

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.window_lines_card_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowJCount.lean:82-153, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped Classical

/-- **The `δ`-lines of a window tube**: `#J(T) ≤ K² #(δ-lines) / #(composed tubes)`. -/
theorem window_lines_card_le {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2}
    {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)}
    {tb : ℕ → E2 × E2 → E2 × E2}
    (hC : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb) {a h : ℕ} (ha : a ≤ n) (hh : h ≤ n)
    {T : E2 × E2} (hT : T ∈ S.image (fun q => tb h (tb a (cls q)))) :
    ((windowLines S cls tb a h T).card : ℝ) *
        (S.image (fun q => tb h (tb a (cls q)))).card ≤
      (r ^ (-ε)) ^ 2 * (S.image (fun q => tb a (cls q))).card := by
  classical
  set K := r ^ (-ε) with hK
  have hr0 : 0 < r := hC.fail.r_pos
  have hK0 : 0 < K := Real.rpow_pos_of_pos hr0 _
  obtain ⟨qT, hqT, hqTT⟩ := Finset.mem_image.mp hT
  set FT := S.filter (fun q => tb h (tb a (cls q)) = T) with hFT
  have hS0 : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr ⟨qT, hqT⟩
  -- the composed tube holds at most `K |S| / #composed` labels
  have hup := fiber_le_of_balanced (hC.bal_tube2 h hh a ha) hqT
  rw [hqTT] at hup
  -- each `δ`-line holds at least `|S| / (K #δ-lines)` labels
  have hlow : ∀ j ∈ windowLines S cls tb a h T,
      (S.card : ℝ) ≤ K * (S.image (fun q => tb a (cls q))).card *
        (S.filter (fun q => tb a (cls q) = j)).card := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    exact fiber_ge_of_balanced (hC.bal_tube a ha) (mem_windowLabels.mp hq).1
  -- the `δ`-lines of `T` hold disjoint sets of labels of `T`
  have hdisj : ((windowLines S cls tb a h T : Finset (E2 × E2)) : Set (E2 × E2)).PairwiseDisjoint
      (fun j => S.filter (fun q => tb a (cls q) = j)) := by
    intro j _ j' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq hq'
    exact hne ((Finset.mem_filter.mp hq).2.symm.trans (Finset.mem_filter.mp hq').2)
  have hsub : (windowLines S cls tb a h T).biUnion (fun j => S.filter (fun q => tb a (cls q) = j))
      ⊆ FT := by
    intro q hq
    obtain ⟨j, hj, hqj⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqS, hqj'⟩ := Finset.mem_filter.mp hqj
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hj
    refine Finset.mem_filter.mpr ⟨hqS, ?_⟩
    rw [hqj']; exact (mem_windowLabels.mp hq').2
  have hsum := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
  rw [Finset.card_biUnion hdisj] at hsum
  push_cast at hsum
  set NA := ((S.image (fun q => tb a (cls q))).card : ℝ) with hNA
  set NC := ((S.image (fun q => tb h (tb a (cls q)))).card : ℝ) with hNC
  have hNA0 : 0 < NA := by
    rw [hNA]; exact_mod_cast Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hqT⟩
  have hlow' : ∀ j ∈ windowLines S cls tb a h T,
      (S.card : ℝ) / (K * NA) ≤ ((S.filter (fun q => tb a (cls q) = j)).card : ℝ) := by
    intro j hj
    rw [div_le_iff₀ (by positivity)]
    have := hlow j hj
    linarith
  have hsumlow : ((windowLines S cls tb a h T).card : ℝ) * ((S.card : ℝ) / (K * NA)) ≤
      ∑ j ∈ windowLines S cls tb a h T, ((S.filter (fun q => tb a (cls q) = j)).card : ℝ) := by
    have := Finset.sum_le_sum hlow'
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  -- combine
  have h1 : ((windowLines S cls tb a h T).card : ℝ) * ((S.card : ℝ) / (K * NA)) * NC ≤ K * S.card :=
    calc ((windowLines S cls tb a h T).card : ℝ) * ((S.card : ℝ) / (K * NA)) * NC
        ≤ (FT.card : ℝ) * NC := mul_le_mul_of_nonneg_right (hsumlow.trans hsum) (Nat.cast_nonneg _)
      _ ≤ K * S.card := by rw [hFT]; exact hup
  have h2 : ((windowLines S cls tb a h T).card : ℝ) * NC * S.card ≤ K ^ 2 * NA * S.card := by
    have e : ((windowLines S cls tb a h T).card : ℝ) * ((S.card : ℝ) / (K * NA)) * NC =
        ((windowLines S cls tb a h T).card : ℝ) * NC * S.card / (K * NA) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)] at h1
    nlinarith
  have := le_of_mul_le_mul_right h2 hS0
  linarith

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.window_lines_card_le_avg, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowJCount.lean:155-225, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped Classical

/-- **`#J(T)` against the arc averages.** With `K = r^-ε`, `avg_j = arcAvg (palScale r n j) S p₀`:
`#J(T) · (avg_a / (K² C))² · (r^(ε-s) / (2·49·K·avg_h))² ≤ K² · quadConst · #lines ·
nearTubeConst · pinConst`. -/
theorem window_lines_card_le_avg_of_moment {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2}
    {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)}
    {tb : ℕ → E2 × E2 → E2 × E2}
    (hC : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {a h : ℕ} (ha : a ≤ n) (hh : h ≤ n)
    (hrδ : 10 * r ≤ palScale r n a) (hδρ : 2 * palScale r n a ≤ palScale r n h)
    (hρ2 : 142 * palScale r n h ≤ 1 / 2)
    {T : E2 × E2} (hT : T ∈ S.image (fun q => tb h (tb a (cls q))))
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) {c : ℝ} (hrc : r ≤ c)
    (hcfar : r ^ (-κ) * c ^ (θ - s) ≤ 1 / 2) (Cp : ℝ) (hCp0 : 0 ≤ Cp)
    (hsecond : (∑ t ∈ S.image (fun q => tb h (cls q)),
      (((S.filter (fun q => tb h (cls q) = t)).image Prod.fst).card : ℝ) ^ 2) ≤
        Cp * ((S.image Prod.fst).card : ℝ) ^ 2) :
    ((windowLines S cls tb a h T).card : ℝ) *
        ((arcAvg (palScale r n a) S p₀ / ((r ^ (-ε)) ^ 2 * arcTubeConst)) ^ 2 *
          (r ^ (ε - s) / (2 * (49 * (r ^ (-ε) * arcAvg (palScale r n h) S p₀)))) ^ 2) ≤
      (r ^ (-ε)) ^ 2 * (quadConst r s ε (r ^ (-ε)) c * (S.image cls).card) *
        (nearTubeConst * Cp) := by
  classical
  have hr0 : 0 < r := hC.fail.r_pos
  set δ := palScale r n a with hδ
  set ρ := palScale r n h with hρ
  have hδ0 : 0 < δ := by linarith
  set NA := ((S.image (fun q => tb a (cls q))).card : ℝ) with hNA
  set NC := ((S.image (fun q => tb h (tb a (cls q)))).card : ℝ) with hNC
  set NP := ((S.image (fun q => tb h (cls q))).card : ℝ) with hNP
  set X := (arcAvg δ S p₀ / ((r ^ (-ε)) ^ 2 * arcTubeConst)) ^ 2 with hX
  set Y := (r ^ (ε - s) / (2 * (49 * (r ^ (-ε) * arcAvg ρ S p₀)))) ^ 2 with hY
  set Q := quadConst r s ε (r ^ (-ε)) c * (S.image cls).card with hQ
  set PC := Cp with hPC
  have h1 := window_lines_card_le hC ha hh hT
  have h2 : NA * X ≤ Q := hC.tubes_upper hs0 hs1 ha hrδ (by linarith) hp₀ hrc hcfar
  have h3 : Y ≤ PC * NP := hC.tubes_lower_of_moment hh (by linarith) (by linarith) hp₀ Cp hsecond
  -- plain tubes against composed tubes
  have h4 : NP ≤ nearTubeConst * NC := by
    refine plain_tubes_le_composed hδ0 hδρ (by linarith) (J₀ := J₀) (J₁ := J₁ h)
      (fun q hq => hC.cls_mem q (hC.sub hq))
      (fun ℓ hℓ => (hC.fail.P_norm _ (hC.fail.D_mem ℓ (hC.lines_sub hℓ)).1))
      (fun ℓ hℓ => hC.tubes_sub a (hC.tube_mem a ha ℓ hℓ))
      (fun ℓ hℓ => hC.tube_geo a ha ℓ hℓ)
      (fun ℓ hℓ => hC.tube_mem h hh ℓ hℓ)
      (fun ℓ hℓ => hC.tube_geo h hh ℓ hℓ)
      (fun j hj => ⟨hC.fail.P_norm _ (hC.fail.D_mem j (hC.lines_sub (hC.tubes_sub h hj))).1,
        (hC.fail.D_mem j (hC.lines_sub (hC.tubes_sub h hj))).2⟩)
      (fun x hx y hy hne => hC.tubes_sep h hh x hx y hy hne)
  have hX0 : 0 ≤ X := sq_nonneg _
  have hY0 : 0 ≤ Y := sq_nonneg _
  have hK2 : 0 ≤ (r ^ (-ε)) ^ 2 := sq_nonneg _
  have hJ0 : (0 : ℝ) ≤ (windowLines S cls tb a h T).card := Nat.cast_nonneg _
  have hNC0 : 0 ≤ NC := Nat.cast_nonneg _
  have hNP0 : 0 ≤ NP := Nat.cast_nonneg _
  have hPC0 : 0 ≤ PC := hCp0
  have hnTC : 0 ≤ nearTubeConst := nearTubeConst_pos.le
  have hY' : Y ≤ PC * (nearTubeConst * NC) :=
    h3.trans (mul_le_mul_of_nonneg_left h4 hPC0)
  have h1' : ((windowLines S cls tb a h T).card : ℝ) * NC ≤ (r ^ (-ε)) ^ 2 * NA := by
    rw [hNC, hNA]; exact h1
  calc ((windowLines S cls tb a h T).card : ℝ) * (X * Y)
      ≤ ((windowLines S cls tb a h T).card : ℝ) * (X * (PC * (nearTubeConst * NC))) := by
        apply mul_le_mul_of_nonneg_left _ hJ0
        exact mul_le_mul_of_nonneg_left hY' hX0
    _ = (((windowLines S cls tb a h T).card : ℝ) * NC) * X * (nearTubeConst * PC) := by ring
    _ ≤ ((r ^ (-ε)) ^ 2 * NA) * X * (nearTubeConst * PC) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hnTC hPC0)
        exact mul_le_mul_of_nonneg_right h1' hX0
    _ = (r ^ (-ε)) ^ 2 * (NA * X) * (nearTubeConst * PC) := by ring
    _ ≤ (r ^ (-ε)) ^ 2 * Q * (nearTubeConst * PC) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hnTC hPC0)
        exact mul_le_mul_of_nonneg_left h2 hK2

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
/-- The window cardinality coefficient with a true assigned-pin moment. -/
noncomputable def windowCountConstant (r s ε c Cp L : ℝ) : ℝ :=
  (r ^ (-ε)) ^ 2 * (quadConst r s ε (r ^ (-ε)) c * L) * (nearTubeConst * Cp)
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
