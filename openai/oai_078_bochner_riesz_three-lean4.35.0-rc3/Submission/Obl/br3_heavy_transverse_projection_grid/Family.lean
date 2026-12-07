import Mathlib

namespace Submission.Obl.br3_heavy_transverse_projection_grid.SP

open scoped BigOperators

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.finite_family_intersection_energy, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/FiniteFamilyEnergy.lean:14-56, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
/-- The intersection energy of a finite family is bounded below by
Cauchy-Schwarz on the union supporting it. -/
theorem finite_family_intersection_energy {I X : Type*} [Fintype I] [DecidableEq X]
    (F : I → Finset X) (S : Finset X) (hsub : ∀ i, F i ⊆ S) :
    (∑ i, ((F i).card : ℝ)) ^ 2 ≤ (S.card : ℝ) *
      (∑ i, ∑ j, ((F i ∩ F j).card : ℝ)) := by
  classical
  have hfilter (i : I) : S.filter (fun z => z ∈ F i) = F i := by
    ext z
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hz => ⟨hsub i hz, hz⟩⟩
  have hfilterPair (i j : I) : S.filter (fun z => z ∈ F i ∧ z ∈ F j) = F i ∩ F j := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun hz => hz.2, fun hz => ⟨hsub i hz.1, hz⟩⟩
  have hrow (i : I) : ((F i).card : ℝ) = ∑ z ∈ S, if z ∈ F i then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hfilter]
  have hpair (i j : I) : ((F i ∩ F j).card : ℝ) =
      ∑ z ∈ S, if z ∈ F i ∧ z ∈ F j then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hfilterPair]
  have hsum : (∑ i, ((F i).card : ℝ)) = ∑ z ∈ S, ∑ i : I, if z ∈ F i then (1 : ℝ) else 0 := by
    simp_rw [hrow]
    exact Finset.sum_comm
  have hsquare (z : X) : (∑ i : I, if z ∈ F i then (1 : ℝ) else 0) ^ 2 =
      ∑ i : I, ∑ j : I, if z ∈ F i ∧ z ∈ F j then (1 : ℝ) else 0 := by
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hzi : z ∈ F i <;> by_cases hzj : z ∈ F j <;> simp [hzi, hzj]
  have henergy : (∑ i, ∑ j, ((F i ∩ F j).card : ℝ)) =
      ∑ z ∈ S, (∑ i : I, if z ∈ F i then (1 : ℝ) else 0) ^ 2 := by
    simp_rw [hpair]
    calc
      _ = ∑ i : I, ∑ z ∈ S, ∑ j : I, if z ∈ F i ∧ z ∈ F j then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ z ∈ S, ∑ i : I, ∑ j : I, if z ∈ F i ∧ z ∈ F j then (1 : ℝ) else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun z _ => (hsquare z).symm)
  rw [hsum, henergy]
  exact sq_sum_le_card_mul_sum_sq

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.finite_large_values_mass, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/FiniteValueSelection.lean:39-49, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
/-- Markov's bound in a form with no divisions. -/
theorem finite_large_values_mass {X : Type*} (S : Finset X) (f : X → ℝ) (t : ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) :
    t * ((S.filter (fun x => t ≤ f x)).card : ℝ) ≤ ∑ x ∈ S, f x := by
  classical
  let T := S.filter (fun x => t ≤ f x)
  calc
    t * (T.card : ℝ) = ∑ _x ∈ T, t := by simp; ring
    _ ≤ ∑ x ∈ T, f x := Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
    _ ≤ ∑ x ∈ S, f x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun x hx _ => hf x hx)

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.finite_many_large_values, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/FiniteValueSelection.lean:13-37, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
/-- A bounded nonnegative function with large sum has many values at
least half its average lower bound. -/
theorem finite_many_large_values {X : Type*} (S : Finset X) (f : X → ℝ)
    {M d : ℝ} (hM : 0 < M) (hd : 0 ≤ d)
    (hf : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ M)
    (hsum : d * M * (S.card : ℝ) ≤ ∑ x ∈ S, f x) :
    ∃ T : Finset X, T ⊆ S ∧ (d / 2) * (S.card : ℝ) ≤ (T.card : ℝ) ∧
      ∀ x ∈ T, (d / 2) * M ≤ f x := by
  classical
  let T := S.filter (fun x => (d / 2) * M ≤ f x)
  have hT : T ⊆ S := Finset.filter_subset _ _
  have hterm (x : X) (hx : x ∈ S) : f x ≤ (if x ∈ T then M else 0) + (d / 2) * M := by
    by_cases hxt : x ∈ T
    · rw [if_pos hxt]
      exact (hf x hx).2.trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg hxt, zero_add]
      exact le_of_lt (lt_of_not_ge (fun hh => hxt (Finset.mem_filter.mpr ⟨hx, hh⟩)))
  have hupper : (∑ x ∈ S, f x) ≤ (T.card : ℝ) * M + (S.card : ℝ) * ((d / 2) * M) := by
    have hh := Finset.sum_le_sum (fun x hx => hterm x hx)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hh
    have heq : S.filter (fun x => x ∈ T) = T := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hT)
    simpa only [heq, Finset.sum_const, nsmul_eq_mul] using hh
  refine ⟨T, hT, ?_, fun x hx => (Finset.mem_filter.mp hx).2⟩
  apply (mul_le_mul_iff_left₀ hM).mp
  nlinarith

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.popular_family_intersections, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PopularFamilyIntersections.lean:15-55, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
/-- A family of large subsets has an anchor with large intersections
with a positive proportion of the whole family. -/
theorem popular_family_intersections {I X : Type*} [Fintype I] [Nonempty I] [DecidableEq X]
    (F : I → Finset X) (S : Finset X) {q : ℝ} (hq : 0 < q) (hS : S.Nonempty)
    (hsub : ∀ i, F i ⊆ S) (hsize : ∀ i, q * (S.card : ℝ) ≤ ((F i).card : ℝ)) :
    ∃ (a : I) (T : Finset I), T.Nonempty ∧
      (q ^ 2 / 2) * (Fintype.card I : ℝ) ≤ (T.card : ℝ) ∧
      ∀ i ∈ T, (q ^ 2 / 2) * (S.card : ℝ) ≤ ((F a ∩ F i).card : ℝ) := by
  classical
  have hN : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hM : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  let f (i : I) : ℝ := ∑ j : I, ((F i ∩ F j).card : ℝ)
  obtain ⟨a, ha, hmax⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  have hsum : q * (S.card : ℝ) * (Fintype.card I : ℝ) ≤ ∑ i, ((F i).card : ℝ) := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hsize i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
    convert hh using 1 <;> ring
  have henergy := finite_family_intersection_energy F S hsub
  have hupper : (∑ i : I, ∑ j : I, ((F i ∩ F j).card : ℝ)) ≤
      (Fintype.card I : ℝ) * f a := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i hi => hmax i hi)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, f] using hh
  have hrow : q ^ 2 * (S.card : ℝ) * (Fintype.card I : ℝ) ≤ f a := by
    have hh := (pow_le_pow_left₀ (by positivity : 0 ≤ q * (S.card : ℝ) * (Fintype.card I : ℝ)) hsum 2).trans
      (henergy.trans (mul_le_mul_of_nonneg_left hupper hN.le))
    apply (mul_le_mul_iff_right₀ (mul_pos hN hM)).mp
    convert hh using 1 <;> ring
  let g (i : I) : ℝ := (F a ∩ F i).card
  have hg (i : I) : 0 ≤ g i ∧ g i ≤ (S.card : ℝ) := by
    constructor
    · exact Nat.cast_nonneg _
    · dsimp only [g]
      exact_mod_cast Finset.card_le_card ((Finset.inter_subset_left).trans (hsub a))
  obtain ⟨T, hTsub, hTsize, hTlarge⟩ := finite_many_large_values (Finset.univ : Finset I) g hN
    (sq_nonneg q) (fun i _ => hg i) (by simpa only [Finset.card_univ, f, g] using hrow)
  simp only [Finset.card_univ] at hTsize
  have hT : T.Nonempty := by
    apply Finset.card_pos.mp
    have hh : (0 : ℝ) < T.card := (mul_pos (by positivity : 0 < q ^ 2 / 2) hM).trans_le hTsize
    exact_mod_cast hh
  exact ⟨a, T, hT, hTsize, hTlarge⟩

end Submission.Obl.br3_heavy_transverse_projection_grid.SP
