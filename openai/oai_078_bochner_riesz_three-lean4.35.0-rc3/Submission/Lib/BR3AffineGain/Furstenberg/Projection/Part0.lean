-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Projection/Part0.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Projection.Base

/-! Robust graph projection from the scalar expansion library.
All reused declarations retain the attribution supplied by LOT global search. -/

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.CoverLower.mono_set, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/Basic.lean:45-46, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Set Metric
open scoped NNReal ENNReal
section Cover
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
variable {r s N M : ℝ} {S T : Set X} {U : Set Y}
open scoped Classical

theorem CoverLower.mono_set (h : CoverLower r S N) (hST : S ⊆ T) :
    CoverLower r T N := fun m c hc => h m c (hc.mono_set hST)

end Cover
end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.CoverLower.weaken, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/Basic.lean:51-52, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Set Metric
open scoped NNReal ENNReal
section Cover
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
variable {r s N M : ℝ} {S T : Set X} {U : Set Y}
open scoped Classical

theorem CoverLower.weaken (h : CoverLower r S N) (hMN : M ≤ N) :
    CoverLower r S M := fun m c hc => hMN.trans (h m c hc)

end Cover
end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RectangleFrostman, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RectangleFrostman.lean:14-18, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped BigOperators
open scoped Classical

/-- Square counts in Cartesian coordinates. -/
def RectangleFrostman (δ C β : ℝ) (G : Finset (ℝ × ℝ)) : Prop :=
  ∀ x y r : ℝ, δ ≤ r →
    ((G.filter (fun p => dist p.1 x ≤ r ∧ dist p.2 y ≤ r)).card : ℝ) ≤
      C * r ^ β * (G.card : ℝ)

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RectangleFrostman.first_strip, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RectangleFrostman.lean:20-64, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped BigOperators
open scoped Classical

/-- Covering the bounded second coordinate by intervals loses one dimension
when a square-count bound is transferred to a vertical strip. -/
theorem RectangleFrostman.first_strip {δ C β r : ℝ} {G : Finset (ℝ × ℝ)}
    (hG : RectangleFrostman δ C β G) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hbound : ∀ p ∈ G, |p.2| ≤ 4) (hr : δ ≤ r) (hr1 : r ≤ 1) (x : ℝ) :
    ((G.filter (fun p => dist p.1 x ≤ r)).card : ℝ) ≤
      5 * C * r ^ (β - 1) * (G.card : ℝ) := by
  classical
  have hrp : 0 < r := hδ.trans_le hr
  let n := ⌊4 / r⌋₊
  have hnlow : 4 / r < (n : ℝ) + 1 := by
    simpa [n] using Nat.lt_floor_add_one (4 / r)
  have hnhi : (n : ℝ) ≤ 4 / r := by
    exact Nat.floor_le (by positivity)
  obtain ⟨cc, hcover⟩ := real_closedBall_mul_cover r n
  let W := G.filter (fun p => dist p.1 x ≤ r)
  let U (i : Fin (n + 1)) := G.filter (fun p => dist p.1 x ≤ r ∧ dist p.2 (cc i) ≤ r)
  have hsub : W ⊆ Finset.univ.biUnion U := by
    intro p hp
    obtain ⟨hpG, hpx⟩ := Finset.mem_filter.mp hp
    have hR : 4 ≤ ((n + 1 : ℕ) : ℝ) * r := by
      have hh := (div_lt_iff₀ hrp).mp hnlow
      push_cast
      linarith
    have hpball : p.2 ∈ Metric.closedBall 0 (((n + 1 : ℕ) : ℝ) * r) := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using (hbound p hpG).trans hR
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hpball)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hpG, hpx, hi⟩⟩
  have hc : (W.card : ℝ) ≤ ∑ i : Fin (n + 1), ((U i).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hn : ((n + 1 : ℕ) : ℝ) ≤ 5 / r := by
    have hh := (le_div_iff₀ hrp).mp hnhi
    apply (le_div_iff₀ hrp).mpr
    push_cast
    nlinarith
  calc
    (W.card : ℝ) ≤ ∑ i : Fin (n + 1), ((U i).card : ℝ) := hc
    _ ≤ ∑ _i : Fin (n + 1), C * r ^ β * (G.card : ℝ) :=
      Finset.sum_le_sum (fun i _ => hG x (cc i) r hr)
    _ = ((n + 1 : ℕ) : ℝ) * (C * r ^ β * (G.card : ℝ)) := by simp
    _ ≤ (5 / r) * (C * r ^ β * (G.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = 5 * C * r ^ (β - 1) * (G.card : ℝ) := by
      rw [Real.rpow_sub hrp, Real.rpow_one]
      ring

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RectangleFrostman.first_marginal, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RectangleFrostman.lean:83-143, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped BigOperators
open scoped Classical

/-- A coordinate projection of a graph with positive minimum degree inherits
one less dimension than the graph's square-count bound. -/
theorem RectangleFrostman.first_marginal {δ C β d : ℝ} {G : Finset (ℝ × ℝ)}
    (hG : RectangleFrostman δ C β G) (hδ : 0 < δ) (hC : 1 ≤ C) (hβ : 1 ≤ β)
    (hd : 0 < d) (hd1 : d ≤ 1) (hGne : G.Nonempty)
    (hbound : ∀ p ∈ G, |p.2| ≤ 4)
    (hdegree : ∀ a ∈ G.image Prod.fst,
      d * ((G.image Prod.snd).card : ℝ) ≤ ((G.filter (fun p => p.1 = a)).card : ℝ)) :
    RealFiniteFrostman δ (5 * C / d) (β - 1) (G.image Prod.fst) := by
  classical
  let A := G.image Prod.fst
  let B := G.image Prod.snd
  have hBp : (0 : ℝ) < B.card := by exact_mod_cast (hGne.image Prod.snd).card_pos
  have hGc : (G.card : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by
    have hh : G ⊆ A ×ˢ B := fun p hp => Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    have hh' := Finset.card_le_card hh
    rw [Finset.card_product] at hh'
    exact_mod_cast hh'
  intro x r hr
  have hrp : 0 < r := hδ.trans_le hr
  change ((A.filter (fun a => dist a x ≤ r)).card : ℝ) ≤ _
  by_cases hr1 : r ≤ 1
  · let T := A.filter (fun a => dist a x ≤ r)
    have heq : (∑ a ∈ T, ((G.filter (fun p => p.1 = a)).card : ℝ)) =
        ((G.filter (fun p => dist p.1 x ≤ r)).card : ℝ) := by
      have hh := Finset.sum_card_fiberwise_eq_card_filter G T Prod.fst
      have hf : G.filter (fun p => p.1 ∈ T) = G.filter (fun p => dist p.1 x ≤ r) := by
        apply Finset.filter_congr
        intro p hp
        have hpa : p.1 ∈ A := Finset.mem_image.mpr ⟨p, hp, rfl⟩
        simp [T, hpa]
      rw [hf] at hh
      exact_mod_cast hh
    have hcount : d * (B.card : ℝ) * (T.card : ℝ) ≤
        5 * C * r ^ (β - 1) * (A.card : ℝ) * (B.card : ℝ) := by
      calc
        _ = ∑ _a ∈ T, d * (B.card : ℝ) := by simp; ring
        _ ≤ ∑ a ∈ T, ((G.filter (fun p => p.1 = a)).card : ℝ) :=
          Finset.sum_le_sum (fun a ha => hdegree a (Finset.mem_filter.mp ha).1)
        _ = ((G.filter (fun p => dist p.1 x ≤ r)).card : ℝ) := heq
        _ ≤ 5 * C * r ^ (β - 1) * (G.card : ℝ) := hG.first_strip hδ (by linarith) hbound hr hr1 x
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left hGc
            (by positivity : 0 ≤ 5 * C * r ^ (β - 1))
          nlinarith [hh]
    have hc : d * (T.card : ℝ) ≤ 5 * C * r ^ (β - 1) * (A.card : ℝ) := by
      apply (mul_le_mul_iff_left₀ hBp).mp
      nlinarith [hcount]
    change (T.card : ℝ) ≤ _
    calc
      _ ≤ (5 * C * r ^ (β - 1) * (A.card : ℝ)) / d := (le_div_iff₀ hd).mpr (by nlinarith)
      _ = _ := by ring
  · have hrp : 1 ≤ r := (lt_of_not_ge hr1).le
    have hpow : 1 ≤ r ^ (β - 1) := Real.one_le_rpow hrp (by linarith)
    have hconst : 1 ≤ 5 * C / d := (le_div_iff₀ hd).mpr (by linarith)
    have hh : 1 ≤ (5 * C / d) * r ^ (β - 1) := by
      nlinarith [mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ 5 * C / d)]
    have hcard : ((A.filter (fun a => dist a x ≤ r)).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le A _
    exact hcard.trans (by nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg A.card)])

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RectangleFrostman.swap, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RectangleFrostman.lean:145-159, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped BigOperators
open scoped Classical

theorem RectangleFrostman.swap {δ C β : ℝ} {G : Finset (ℝ × ℝ)}
    (hG : RectangleFrostman δ C β G) : RectangleFrostman δ C β (G.image Prod.swap) := by
  intro x y r hr
  have heq : (G.image Prod.swap).filter (fun p => dist p.1 x ≤ r ∧ dist p.2 y ≤ r) =
      (G.filter (fun p => dist p.1 y ≤ r ∧ dist p.2 x ≤ r)).image Prod.swap := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, h⟩
      exact ⟨q, ⟨hq, h.2, h.1⟩, rfl⟩
    · rintro ⟨q, ⟨hq, h⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, h.2, h.1⟩
  rw [heq, Finset.card_image_of_injective _ Prod.swap_injective,
    Finset.card_image_of_injective _ Prod.swap_injective]
  exact hG y x r hr

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RectangleFrostman.second_marginal, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RectangleFrostman.lean:161-189, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped BigOperators
open scoped Classical

theorem RectangleFrostman.second_marginal {δ C β d : ℝ} {G : Finset (ℝ × ℝ)}
    (hG : RectangleFrostman δ C β G) (hδ : 0 < δ) (hC : 1 ≤ C) (hβ : 1 ≤ β)
    (hd : 0 < d) (hd1 : d ≤ 1) (hGne : G.Nonempty)
    (hbound : ∀ p ∈ G, |p.1| ≤ 4)
    (hdegree : ∀ b ∈ G.image Prod.snd,
      d * ((G.image Prod.fst).card : ℝ) ≤ ((G.filter (fun p => p.2 = b)).card : ℝ)) :
    RealFiniteFrostman δ (5 * C / d) (β - 1) (G.image Prod.snd) := by
  have hbound' : ∀ p ∈ G.image Prod.swap, |p.2| ≤ 4 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact hbound q hq
  have hdegree' : ∀ a ∈ (G.image Prod.swap).image Prod.fst,
      d * (((G.image Prod.swap).image Prod.snd).card : ℝ) ≤
        (((G.image Prod.swap).filter (fun p => p.1 = a)).card : ℝ) := by
    intro a ha
    have ha' : a ∈ G.image Prod.snd := by simpa [Finset.image_image, Function.comp_def] using ha
    have heq : (G.image Prod.swap).filter (fun p => p.1 = a) =
        (G.filter (fun p => p.2 = a)).image Prod.swap := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, h⟩
        exact ⟨q, ⟨hq, h⟩, rfl⟩
      · rintro ⟨q, ⟨hq, h⟩, rfl⟩
        exact ⟨⟨q, hq, rfl⟩, h⟩
    rw [heq, Finset.card_image_of_injective _ Prod.swap_injective]
    simpa [Finset.image_image, Function.comp_def] using hdegree a ha'
  simpa [Finset.image_image, Function.comp_def] using hG.swap.first_marginal hδ hC hβ hd hd1
    (hGne.image Prod.swap) hbound' hdegree'

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RectangleFrostman.subset, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RectangleFrostman.lean:66-81, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped BigOperators
open scoped Classical

/-- Passing to a subset costs only its reciprocal relative cardinality. -/
theorem RectangleFrostman.subset {δ C β d : ℝ} {G H : Finset (ℝ × ℝ)}
    (hG : RectangleFrostman δ C β G) (hδ : 0 < δ) (hC : 0 ≤ C) (hd : 0 < d)
    (hHG : H ⊆ G) (hsize : d * (G.card : ℝ) ≤ (H.card : ℝ)) :
    RectangleFrostman δ (C / d) β H := by
  intro x y r hr
  have hrp : 0 < r := hδ.trans_le hr
  have hc : ((H.filter (fun p => dist p.1 x ≤ r ∧ dist p.2 y ≤ r)).card : ℝ) ≤
      ((G.filter (fun p => dist p.1 x ≤ r ∧ dist p.2 y ≤ r)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hHG)
  calc
    _ ≤ ((G.filter (fun p => dist p.1 x ≤ r ∧ dist p.2 y ≤ r)).card : ℝ) := hc
    _ ≤ C * r ^ β * (G.card : ℝ) := hG x y r hr
    _ ≤ (C / d) * r ^ β * (H.card : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ (C / d) * r ^ β)
      convert hh using 1 <;> field_simp <;> ring

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_separated_projection_dichotomy.exists_dense_fiber_refinement, obligation o143, Submission/Obl/wz_separated_projection_dichotomy/Refinement.lean:12-70, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_separated_projection_dichotomy
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open scoped BigOperators
section Refinement
variable {X I : Type*} [Fintype I] [DecidableEq I]
variable {Y : I → Type*} [∀ i, DecidableEq (Y i)]
open scoped Classical

/-- Simultaneous removal of small fibers. The budget for each family of fibers is
its threshold times the number of labels appearing in the original finite set.
This is the finite hypergraph refinement used in Section 8.1.1. -/
theorem exists_dense_fiber_refinement (H : Finset X) (f : ∀ i, X → Y i)
    (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ∃ S ⊆ H,
      (H.card : ℝ) - ∑ i, t i * ((H.image (f i)).card : ℝ) ≤ (S.card : ℝ) ∧
      ∀ i x, x ∈ S → t i ≤ ((S.filter (fun y => f i y = f i x)).card : ℝ) := by
  classical
  let cost (S : Finset X) : ℝ := ∑ i, t i * ((S.image (f i)).card : ℝ)
  let score (S : Finset X) : ℝ := (S.card : ℝ) - cost S
  obtain ⟨S, hSH, hmax⟩ := H.powerset.exists_max_image score ⟨∅, by simp⟩
  have hSH' : S ⊆ H := Finset.mem_powerset.mp hSH
  have hcost : 0 ≤ cost S := Finset.sum_nonneg fun i _ => mul_nonneg (ht i) (Nat.cast_nonneg _)
  refine ⟨S, hSH', ?_, ?_⟩
  · have hm := hmax H (by simp)
    change score H ≤ score S at hm
    dsimp [score, cost] at hm hcost ⊢
    linarith
  · intro i x hx
    by_contra hsmall
    have hsmall' : ((S.filter (fun y => f i y = f i x)).card : ℝ) < t i :=
      lt_of_not_ge hsmall
    let R := S.filter (fun y => f i y ≠ f i x)
    have hRS : R ⊆ S := Finset.filter_subset _ _
    have hRH : R ⊆ H := hRS.trans hSH'
    have hmaxR : score R ≤ score S := hmax R (Finset.mem_powerset.mpr hRH)
    have himage : R.image (f i) = (S.image (f i)).erase (f i x) := by
      ext a
      simp only [R, Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨y, ⟨hy, hne⟩, rfl⟩
        exact ⟨hne, y, hy, rfl⟩
      · rintro ⟨ha, y, hy, rfl⟩
        exact ⟨y, ⟨hy, ha⟩, rfl⟩
    have hximage : f i x ∈ S.image (f i) := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hcardi : ((R.image (f i)).card : ℝ) + 1 = ((S.image (f i)).card : ℝ) := by
      rw [himage]
      exact_mod_cast Finset.card_erase_add_one hximage
    have hcostloss : cost R + t i ≤ cost S := by
      have hother :
          ∑ j ∈ Finset.univ.erase i, t j * ((R.image (f j)).card : ℝ) ≤
            ∑ j ∈ Finset.univ.erase i, t j * ((S.image (f j)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (ht j)
        exact_mod_cast Finset.card_le_card (Finset.image_subset_image hRS)
      dsimp [cost]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      nlinarith
    have hcards : (R.card : ℝ) +
        ((S.filter (fun y => f i y = f i x)).card : ℝ) = (S.card : ℝ) := by
      have hc : R.card + (S.filter (fun y => f i y = f i x)).card = S.card := by
        simpa only [R, not_not] using
          Finset.card_filter_add_card_filter_not (s := S) (fun y => f i y ≠ f i x)
      exact_mod_cast hc
    dsimp [score] at hmaxR
    linarith

end Refinement
end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_separated_projection_dichotomy


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.coordinate_min_degree_core, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RectangleRefinement.lean:13-35, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped BigOperators
open scoped Classical

/-- Prune the two coordinate fibers simultaneously, using the actual occupied
coordinate sets to measure the cost. -/
theorem coordinate_min_degree_core (G : Finset (ℝ × ℝ)) {m n : ℝ}
    (hm : 0 ≤ m) (hn : 0 ≤ n) :
    ∃ H ⊆ G, (G.card : ℝ) - m * (G.image Prod.fst).card -
        n * (G.image Prod.snd).card ≤ (H.card : ℝ) ∧
      (∀ a ∈ H.image Prod.fst, m ≤ ((H.filter (fun p => p.1 = a)).card : ℝ)) ∧
      (∀ b ∈ H.image Prod.snd, n ≤ ((H.filter (fun p => p.2 = b)).card : ℝ)) := by
  classical
  let f : Bool → (ℝ × ℝ) → ℝ := fun b => if b then Prod.snd else Prod.fst
  let t : Bool → ℝ := fun b => if b then n else m
  have ht : ∀ b, 0 ≤ t b := by intro b; cases b <;> assumption
  obtain ⟨H, hHG, hcard, hdegree⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_separated_projection_dichotomy.exists_dense_fiber_refinement G f t ht
  refine ⟨H, hHG, ?_, ?_, ?_⟩
  · simp only [Fintype.sum_bool, f, t, Bool.false_eq_true, ↓reduceIte] at hcard
    linarith
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    exact hdegree false p hp
  · intro b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    exact hdegree true p hp

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.dense_rectangle_frostman_refinement, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RectangleRefinement.lean:37-97, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped BigOperators
open scoped Classical

/-- A dense graph with planar dimension greater than one has a large
subgraph whose two coordinate sets are positively nonconcentrated. -/
theorem dense_rectangle_frostman_refinement (G : Finset (ℝ × ℝ))
    {δ C β d e : ℝ} (hδ : 0 < δ) (hC : 1 ≤ C) (hβ : 1 ≤ β)
    (hd : 0 < d) (hd1 : d ≤ 1) (he : 0 < e) (he1 : e ≤ 1 / 4)
    (hGne : G.Nonempty) (hG : RectangleFrostman δ C β G)
    (hbound : ∀ p ∈ G, |p.1| ≤ 4 ∧ |p.2| ≤ 4)
    (hdense : d * ((G.image Prod.fst).card : ℝ) * (G.image Prod.snd).card ≤ (G.card : ℝ)) :
    ∃ H ⊆ G, H.Nonempty ∧ (1 - 2 * e) * (G.card : ℝ) ≤ (H.card : ℝ) ∧
      RealFiniteFrostman δ (10 * C / (e * d)) (β - 1) (H.image Prod.fst) ∧
      RealFiniteFrostman δ (10 * C / (e * d)) (β - 1) (H.image Prod.snd) ∧
      (d / 2) * ((G.image Prod.fst).card : ℝ) ≤ (H.image Prod.fst).card ∧
      (d / 2) * ((G.image Prod.snd).card : ℝ) ≤ (H.image Prod.snd).card := by
  classical
  let A := G.image Prod.fst
  let B := G.image Prod.snd
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast (hGne.image Prod.fst).card_pos
  have hBp : (0 : ℝ) < B.card := by exact_mod_cast (hGne.image Prod.snd).card_pos
  have hGp : (0 : ℝ) < G.card := by exact_mod_cast hGne.card_pos
  obtain ⟨H, hHG, hsize, hrows, hcols⟩ := coordinate_min_degree_core G
    (m := e * d * (B.card : ℝ)) (n := e * d * (A.card : ℝ)) (by positivity) (by positivity)
  have hkeep : (1 - 2 * e) * (G.card : ℝ) ≤ (H.card : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hdense (show 0 ≤ 2 * e by positivity)
    dsimp [A, B] at hsize ⊢
    nlinarith [hh]
  have hhalf : (1 / 2 : ℝ) * (G.card : ℝ) ≤ (H.card : ℝ) := by nlinarith
  have hHp : (0 : ℝ) < H.card := by nlinarith
  have hHne : H.Nonempty := Finset.card_pos.mp (by exact_mod_cast hHp)
  have hAmono : ((H.image Prod.fst).card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.image_subset_image hHG)
  have hBmono : ((H.image Prod.snd).card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.image_subset_image hHG)
  have hHF : RectangleFrostman δ (2 * C) β H := by
    convert hG.subset hδ (show 0 ≤ C by linarith) (by norm_num : (0 : ℝ) < 1 / 2) hHG hhalf using 1 <;> ring
  have hed : 0 < e * d := mul_pos he hd
  have hed1 : e * d ≤ 1 := by nlinarith
  have hrow' : ∀ a ∈ H.image Prod.fst,
      (e * d) * ((H.image Prod.snd).card : ℝ) ≤ ((H.filter (fun p => p.1 = a)).card : ℝ) :=
    fun a ha => (mul_le_mul_of_nonneg_left hBmono hed.le).trans (hrows a ha)
  have hcol' : ∀ b ∈ H.image Prod.snd,
      (e * d) * ((H.image Prod.fst).card : ℝ) ≤ ((H.filter (fun p => p.2 = b)).card : ℝ) :=
    fun b hb => (mul_le_mul_of_nonneg_left hAmono hed.le).trans (hcols b hb)
  have hAF := hHF.first_marginal hδ (by linarith) hβ hed hed1 hHne
    (fun p hp => (hbound p (hHG hp)).2) hrow'
  have hBF := hHF.second_marginal hδ (by linarith) hβ hed hed1 hHne
    (fun p hp => (hbound p (hHG hp)).1) hcol'
  have hHprod : (H.card : ℝ) ≤ ((H.image Prod.fst).card : ℝ) * (H.image Prod.snd).card := by
    have hh : H ⊆ (H.image Prod.fst) ×ˢ (H.image Prod.snd) := fun p hp =>
      Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    have hh' := Finset.card_le_card hh
    rw [Finset.card_product] at hh'
    exact_mod_cast hh'
  refine ⟨H, hHG, hHne, hkeep, ?_, ?_, ?_, ?_⟩
  · convert hAF using 1 <;> ring
  · convert hBF using 1 <;> ring
  · have hh := mul_le_mul_of_nonneg_left hBmono (Nat.cast_nonneg (H.image Prod.fst).card)
    apply (mul_le_mul_iff_left₀ hBp).mp
    nlinarith [hHprod, hh]
  · have hh := mul_le_mul_of_nonneg_right hAmono (Nat.cast_nonneg (H.image Prod.snd).card)
    apply (mul_le_mul_iff_right₀ hAp).mp
    nlinarith [hHprod, hh]

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.rectangle_relation_image, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphRelation.lean:11-24, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped Classical

/-- A finite graph in a product is exactly the relation on its ambient
coordinate subtypes. -/
theorem rectangle_relation_image (A B : Finset ℝ) (G : Finset (ℝ × ℝ))
    (hG : G ⊆ A ×ˢ B) :
    (Finset.univ.filter (fun p : A × B => ((p.1 : ℝ), (p.2 : ℝ)) ∈ G)).image
        (fun p => ((p.1 : ℝ), (p.2 : ℝ))) = G := by
  ext p
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq
  · intro hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp (hG hp)
    exact ⟨(⟨p.1, ha⟩, ⟨p.2, hb⟩), hp, rfl⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.rectangle_relation_card, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphRelation.lean:26-33, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped Classical

theorem rectangle_relation_card (A B : Finset ℝ) (G : Finset (ℝ × ℝ))
    (hG : G ⊆ A ×ˢ B) :
    (Finset.univ.filter (fun p : A × B => ((p.1 : ℝ), (p.2 : ℝ)) ∈ G)).card = G.card := by
  have hinj : Function.Injective (fun p : A × B => ((p.1 : ℝ), (p.2 : ℝ))) := by
    intro p q h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hh := congrArg Finset.card (rectangle_relation_image A B G hG)
  rwa [Finset.card_image_of_injective _ hinj] at hh

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.rectangle_relation_projection, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphRelation.lean:35-40, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped Classical

theorem rectangle_relation_projection (A B : Finset ℝ) (G : Finset (ℝ × ℝ))
    (hG : G ⊆ A ×ˢ B) (t : ℝ) :
    (fun p : A × B => (p.1 : ℝ) + t * (p.2 : ℝ)) ''
        (↑(Finset.univ.filter (fun p : A × B => ((p.1 : ℝ), (p.2 : ℝ)) ∈ G)) : Set (A × B)) =
      (fun p : ℝ × ℝ => p.1 + t * p.2) '' (↑G : Set (ℝ × ℝ)) := by
  conv_rhs => rw [← rectangle_relation_image A B G hG, Finset.coe_image, Set.image_image]

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealCoverBound.nonneg, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealCoverAlgebra.lean:16-18, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped Pointwise
open scoped Classical

theorem RealCoverBound.nonneg {δ M : ℝ} {A : Finset ℝ} (h : RealCoverBound δ A M) : 0 ≤ M := by
  obtain ⟨m, cc, hc, hm⟩ := h
  exact (Nat.cast_nonneg m).trans hm

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealCoverBound.ruzsa_sum_grid, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/CoverRuzsaBounds.lean:13-29, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped Pointwise
open scoped Classical

/-- Ruzsa's sum inequality with a real-valued lower bound for the middle
set's occupied grid cells. -/
theorem RealCoverBound.ruzsa_sum_grid {δ M N L : ℝ} {A B C : Finset ℝ}
    (hAB : RealCoverBound δ (A + B) M) (hBC : RealCoverBound δ (B + C) N)
    (hδ : 0 < δ) (hL : 0 < L)
    (hB : L ≤ ((B.image (realGridIndex δ)).card : ℝ)) :
    RealCoverBound δ (A + C) (36 * M * N / L) := by
  have hM := hAB.nonneg
  have hN := hBC.nonneg
  obtain ⟨m, ca, hca, hm⟩ := hAB
  obtain ⟨n, cb, hcb, hn⟩ := hBC
  obtain ⟨k, cc, hc, hk⟩ := real_ruzsa_sum hδ A B C ca cb hca hcb
  refine ⟨k, cc, hc, (le_div_iff₀ hL).mpr ?_⟩
  calc
    (k : ℝ) * L ≤ (k : ℝ) * ((B.image (realGridIndex δ)).card : ℝ) := by gcongr
    _ ≤ 36 * (m : ℝ) * (n : ℝ) := hk
    _ ≤ 36 * M * N := by gcongr

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
