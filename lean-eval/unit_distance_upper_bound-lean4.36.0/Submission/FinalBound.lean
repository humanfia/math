import Submission.ArcCrossings
import Submission.Power
import Submission.SectorCombinatorics

namespace Submission.FinalBound

open scoped Classical Finset
open Submission.ArcCrossings Submission.CircleArcs Submission.CrossingSystem

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The sole topological input required by the numerical crossing argument:
every independent-crossing-free selected regular arc graph is sparse. -/
def ArcSparse : Prop :=
  ∀ (P : Finset Plane) (S : Finset ↥P) (F : Finset (Sym2 ↥P)),
    F ⊆ Submission.SectorCombinatorics.regularArcEdgesInP P →
    (∀ e ∈ F, e.toFinset ⊆ S) →
    CrossingFree (properCrossingPairs P) F →
    #F ≤ 36 * #S

/-- Proper crossing pairs both of whose edges survive the global sector
boundary deletion. -/
noncomputable def regularProperCrossingPairs
    (P : Finset Plane) : Finset (Sym2 (Sym2 ↥P)) :=
  (properCrossingPairs P).filter fun x =>
    x.toFinset ⊆ Submission.SectorCombinatorics.regularArcEdgesInP P

lemma card_regularProperCrossingPairs_le (P : Finset Plane) :
    #(regularProperCrossingPairs P) ≤ 2 * #P ^ 2 :=
  (Finset.card_filter_le _ _).trans (card_properCrossingPairs_le P)

private lemma card_le_rpow_four_thirds
    {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 3) := by
  have hbound :
      (n : ℝ) ≤ 1 * (n : ℝ) ^ ((4 : ℝ) / 3) := by
    apply Submission.Power.le_mul_rpow_four_thirds_of_cube_le
        (x := (n : ℝ)) (n := (n : ℝ)) (K := 1)
    · positivity
    · positivity
    · norm_num
    · calc
      (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 * n := by
        apply le_mul_of_one_le_right
        · positivity
        · exact_mod_cast hn
      _ = 1 * (n : ℝ) ^ 4 := by ring
  simpa only [one_mul] using hbound

/-- The crossing lemma and the quadratic geometric crossing count imply the
required `4/3`-power estimate for the simple arc graph. -/
lemma regularArcEdges_le_rpow
    (hsparse : ArcSparse) (P : Finset Plane) :
    (#(Submission.SectorCombinatorics.regularArcEdgesInP P) : ℝ) ≤
      20736 * (#P : ℝ) ^ ((4 : ℝ) / 3) := by
  by_cases hP : P = ∅
  · subst P
    simp [Submission.SectorCombinatorics.regularArcEdgesInP,
      simpleArcEdgesInP, arcWitnesses]
  have hPcard : 0 < #P := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hP)
  have hV : 0 < Fintype.card ↥P := by simpa using hPcard
  by_cases hlarge : 2 * 36 * Fintype.card ↥P <
      #(Submission.SectorCombinatorics.regularArcEdgesInP P)
  · have hcubic :=
      cubic_edge_bound 36 (by omega)
        (Submission.SectorCombinatorics.regularArcEdgesInP P)
        (regularProperCrossingPairs P) hV hlarge
        (fun e he => simpleArcEdge_not_isDiag P
          (Submission.SectorCombinatorics.regularArcEdgesInP_subset P he))
        (fun x hx => (Finset.mem_filter.1 hx).2)
        (fun x hx => properCrossingPairs_four_vertices P
          (Finset.mem_filter.1 hx).1)
        (fun S F hFE hsupport hfree => hsparse P S F hFE hsupport <| by
          intro x hx hsub
          have hxRegular :
              x.toFinset ⊆
                Submission.SectorCombinatorics.regularArcEdgesInP P :=
            fun e he => hFE (hsub he)
          exact hfree x (Finset.mem_filter.2 ⟨hx, hxRegular⟩) hsub)
    have hcross :
        (#(regularProperCrossingPairs P) : ℝ) ≤
          2 * (#P : ℝ) ^ 2 := by
      exact_mod_cast card_regularProperCrossingPairs_le P
    have hcubic' :
        (#(Submission.SectorCombinatorics.regularArcEdgesInP P) : ℝ) ^ 3 ≤
          20736 * (#P : ℝ) ^ 4 := by
      calc
        (#(Submission.SectorCombinatorics.regularArcEdgesInP P) : ℝ) ^ 3
            ≤ 8 * (36 : ℝ) ^ 2 * (#P : ℝ) ^ 2 *
                (#(regularProperCrossingPairs P) : ℝ) := by
              simpa using hcubic
        _ ≤ 8 * (36 : ℝ) ^ 2 * (#P : ℝ) ^ 2 *
                (2 * (#P : ℝ) ^ 2) := by
              gcongr
        _ ≤ 20736 * (#P : ℝ) ^ 4 := by
              ring_nf
              exact le_rfl
    exact Submission.Power.le_mul_rpow_four_thirds_of_cube_le
      (by positivity) (by positivity) (by norm_num) hcubic'
  · have hedgeNat :
        #(Submission.SectorCombinatorics.regularArcEdgesInP P) ≤
          72 * #P := by
      simpa using (Nat.le_of_not_gt hlarge)
    have hedge :
        (#(Submission.SectorCombinatorics.regularArcEdgesInP P) : ℝ) ≤
          72 * (#P : ℝ) := by
      exact_mod_cast hedgeNat
    have hn := card_le_rpow_four_thirds hPcard
    have hrpow : 0 ≤ (#P : ℝ) ^ ((4 : ℝ) / 3) :=
      Real.rpow_nonneg (by positivity) _
    nlinarith

lemma simpleArcEdges_le_rpow
    (hsparse : ArcSparse) (P : Finset Plane) :
    (#(simpleArcEdgesInP P) : ℝ) ≤
      20739 * (#P : ℝ) ^ ((4 : ℝ) / 3) := by
  by_cases hP : P = ∅
  · subst P
    have h0 : simpleArcEdgesInP (∅ : Finset Plane) = ∅ := by
      unfold simpleArcEdgesInP
      rw [Finset.image_eq_empty, Finset.attach_eq_empty_iff]
      simp [arcWitnesses, Finset.sigma_eq_empty]
    simp [h0]
  have hPcard : 0 < #P :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hP)
  have hregular := regularArcEdges_le_rpow hsparse P
  have hsplitNat :=
    Submission.SectorCombinatorics.card_simpleArcEdgesInP_le_regular_add P
  have hsplit :
      (#(simpleArcEdgesInP P) : ℝ) ≤
        #(Submission.SectorCombinatorics.regularArcEdgesInP P) +
          3 * (#P : ℝ) := by
    exact_mod_cast hsplitNat
  have hn := card_le_rpow_four_thirds hPcard
  nlinarith

/-- Once the planar sparse certificate is supplied, a single explicit
coefficient completes the benchmark statement. -/
theorem unit_distance_upper_bound_of_arcSparse
    (hsparse : ArcSparse) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Finset Plane,
        (LeanEval.Combinatorics.unitDist P : ℝ) ≤
          C * (P.card : ℝ) ^ ((4 : ℝ) / 3) := by
  refine ⟨165913, by norm_num, ?_⟩
  intro P
  by_cases hP : P = ∅
  · subst P
    simp [LeanEval.Combinatorics.unitDist]
  have hPcard : 0 < #P := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hP)
  have hedge := simpleArcEdges_le_rpow hsparse P
  have hn := card_le_rpow_four_thirds hPcard
  have hdirectedNat :=
    directedUnitDist_le_eight_mul_simpleArcEdgesInP_add_card P
  have hdirected :
      (Submission.Helpers.directedUnitDist P : ℝ) ≤
        8 * (#(simpleArcEdgesInP P) : ℝ) + #P := by
    exact_mod_cast hdirectedNat
  have hunit :
      (LeanEval.Combinatorics.unitDist P : ℝ) ≤
        Submission.Helpers.directedUnitDist P := by
    exact_mod_cast Submission.Helpers.unitDist_le_directedUnitDist P
  calc
    (LeanEval.Combinatorics.unitDist P : ℝ)
        ≤ Submission.Helpers.directedUnitDist P := hunit
    _ ≤ 8 * (#(simpleArcEdgesInP P) : ℝ) + #P := hdirected
    _ ≤ 165913 * (#P : ℝ) ^ ((4 : ℝ) / 3) := by nlinarith

end Submission.FinalBound
