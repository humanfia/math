/-
Adapted from: here:o191
Own finite coherent sampling proof, session x0712, commits c9b2f43 through
3691e05. Original file: Submission/Obl/br3_rw_lower_edge_fine_collision/FiniteThinning.lean.
Only module and namespace paths changed for this shared library.
-/
import Submission.Lib.BR3CoherentSampling.GlobalCosts

namespace Submission.Lib.BR3CoherentSampling.FiniteThinning

open Finset
open ThinningMoments

variable {X Y I : Type*} [DecidableEq Y] [DecidableEq I]

/-- Coherent finite tree thinning of an actual incidence system. The single
global sample controls the union and all global covers, while row cores have
the new upper populations. All returned objects are actual subsets. -/
theorem exists_thinned_system (P : Finset X) (T : X → Finset Y)
    (hP : P.Nonempty) (m : ℕ) (hm : 0 < m)
    (hcard : ∀ x ∈ P, (T x).card = m)
    (q : ℕ → Y → I)
    (hnest : ∀ k l, k ≤ l → ∀ y z, q l y = q l z → q k y = q k z)
    (n : ℕ) {A a p C D B : ℝ}
    (hA : 1 ≤ A) (ha : 0 < a) (hp : 0 < p) (hp1 : p ≤ 1) (hap : a < p)
    (hC : 0 < C) (hD : 0 < D) (hB : 0 < B)
    (hCbound : A / (1 - a / p) ≤ C) (hDbound : A * (n + 1) ≤ D)
    (hsource : ∀ x ∈ P, ∀ y ∈ T x, ∀ k, 0 < k → k ≤ n →
      (((T x).filter (fun z => q k z = q k y)).card : ℝ) ≤ A * a ^ k * m)
    (hcover : ∀ k, k ≤ n → (((P.biUnion T).image (q k)).card : ℝ) * a ^ k ≤ B) :
    ∃ Q ⊆ P, ∃ V : X → Finset Y,
      (P.card : ℝ) ≤ 32 * C * Q.card ∧
      (∀ x ∈ Q, V x ⊆ T x ∧ (p ^ n * m) / 8 ≤ ((V x).card : ℝ) ∧
        ((V x).card : ℝ) ≤ 8 * C * (p ^ n * m) ∧
        ∀ k, k ≤ n → ∀ i : I,
          (((V x).filter (fun y => q k y = i)).card : ℝ) ≤
            (512 * C * D * (p ^ n * m)) * (a / p) ^ k) ∧
      ((Q.biUnion V).card : ℝ) ≤ 64 * C * p ^ n * (P.biUnion T).card ∧
      ∀ k, k ≤ n →
        (((Q.biUnion V).image (q k)).card : ℝ) * (a / p) ^ k ≤
          64 * C * B * (n + 1) := by
  classical
  let U := P.biUnion T
  let G := U.biUnion (PrefixPaths.path q n)
  have hG (y : Y) (hy : y ∈ U) : PrefixPaths.path q n y ⊆ G :=
    subset_biUnion_of_mem (PrefixPaths.path q n) hy
  have hU : U.Nonempty := by
    obtain ⟨x, hx⟩ := hP
    have hT : (T x).Nonempty := card_pos.mp (by simpa only [hcard x hx] using hm)
    obtain ⟨y, hy⟩ := hT
    exact ⟨y, mem_biUnion.mpr ⟨x, hx, hy⟩⟩
  let cost := GlobalCosts.penalty U q n p a C B
  have hcost0 : ∀ W ∈ G.powerset, 0 ≤ cost W := by
    intro W _
    exact GlobalCosts.penalty_nonneg U q n hp.le ha.le hC.le hB.le W
  have hbudget : 32 * C *
      (∑ W ∈ G.powerset, Submission.Lib.BR3AffineGain.SamplingCore.weight G p W * cost W) ≤ 1 :=
    GlobalCosts.expected_penalty_le U hU q hnest n G hG hp hp1 hC hB hcover
  obtain ⟨W, hWG, Q, hQP, hQcard, hrows, hcost⟩ :=
    exists_sample_rows P T hP m hm hcard q hnest n G
      (fun x hx y hy => hG y (mem_biUnion.mpr ⟨x, hx, hy⟩))
      hA ha hp hp1 hap hC hD hCbound hDbound hsource cost hcost0 hbudget
  let μ : ℝ := p ^ n * m
  let J : ℝ := 64 * C * D
  have hμ : 0 < μ := mul_pos (pow_pos hp n) (Nat.cast_pos.mpr hm)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hr : 0 < a / p := div_pos ha hp
  have hr1 : a / p ≤ 1 := ((div_lt_one hp).mpr hap).le
  have hcore (x : X) : ∃ S : Finset Y, x ∈ Q →
      S ⊆ retained (T x) q n W ∧ μ / 8 ≤ (S.card : ℝ) ∧
        ∀ k, k ≤ n → ∀ i : I,
          ((S.filter (fun y => q k y = i)).card : ℝ) ≤ (8 * J * μ) * (a / p) ^ k := by
    by_cases hx : x ∈ Q
    · obtain ⟨S, hS, hmS, hcap⟩ :=
        exists_row_core (retained (T x) q n W) q hnest n hr hr1 hμ hJ
          (hrows x hx).1 (hrows x hx).2.2
      exact ⟨S, fun _ => ⟨hS, hmS, hcap⟩⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  choose V hV using hcore
  have hVU : Q.biUnion V ⊆ retained U q n W := by
    intro y hy
    obtain ⟨x, hx, hyV⟩ := mem_biUnion.mp hy
    obtain ⟨hyT, hyW⟩ := mem_filter.mp ((hV x hx).1 hyV)
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, hQP hx, hyT⟩, hyW⟩
  refine ⟨Q, hQP, V, hQcard, ?_, ?_, ?_⟩
  · intro x hx
    have hsub := (hV x hx).1
    refine ⟨hsub.trans (filter_subset _ _), (hV x hx).2.1, ?_, ?_⟩
    · exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hrows x hx).2.1
    · intro k hkn i
      have hh := (hV x hx).2.2 k hkn i
      convert hh using 1 <;> dsimp [J, μ] <;> ring
  · have hh := GlobalCosts.union_bound_of_penalty U hU q n hp ha.le hC hB W hcost
    exact (Nat.cast_le.mpr (card_le_card hVU)).trans (by
      simpa only [U, mul_assoc] using hh)
  · intro k hkn
    have hsub : Q.biUnion V ⊆ retained U q k W := by
      intro y hy
      obtain ⟨hyU, hyW⟩ := mem_filter.mp (hVU hy)
      exact mem_filter.mpr ⟨hyU, (PrefixPaths.path_mono q hkn y).trans hyW⟩
    have hcount : (((Q.biUnion V).image (q k)).card : ℝ) ≤
        ((retained U q k W).image (q k)).card :=
      Nat.cast_le.mpr (card_le_card (image_subset_image hsub (f := q k)))
    have hh := mul_le_mul_of_nonneg_right hcount (pow_nonneg hr.le k)
    exact hh.trans (GlobalCosts.cover_bound_of_penalty U q n hp ha.le hC hB W hcost hkn)

end Submission.Lib.BR3CoherentSampling.FiniteThinning
