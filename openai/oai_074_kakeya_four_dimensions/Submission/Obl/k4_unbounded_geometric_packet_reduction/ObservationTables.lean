import Submission.Lib.K4XInterface.Formats
import Submission.Lib.K4MeshListRecovery.MeshFormat

namespace Submission.Obl.k4_unbounded_geometric_packet_reduction

open MeasureTheory MvPolynomial
open Submission.Lib.K4XInterface
open Submission.Lib.K4MeshListRecovery

noncomputable section

/-- Only the three exactly observed base coordinates are rounded by this tag.
The fourth coordinate is the original hidden bin, unchanged. -/
def observationTag (ρ : ℝ) (o : EuclideanSpace ℝ (Fin 3) × ℤ) : Fin 4 → ℤ :=
  ![⌊o.1 0 / ρ⌋, ⌊o.1 1 / ρ⌋, ⌊o.1 2 / ρ⌋, o.2]

def observationPolys (B : ℝ) : Fin 4 → MvPolynomial (Fin 7) ℝ :=
  ![X 6, X 0 + X 6 * X 3, X 1 + X 6 * X 4, C B * (X 2 + X 6 * X 5)]

def observationWidths (ρ a : ℝ) : Fin 4 → ℝ := ![ρ, ρ, ρ, a]

theorem observationPolys_degree (B : ℝ) (i : Fin 4) :
    (observationPolys B i).totalDegree ≤ 2 := by
  have hprod (j : Fin 7) : ((X 6 : MvPolynomial (Fin 7) ℝ) * X j).totalDegree ≤ 2 := by
    simpa using totalDegree_mul (X (6 : Fin 7) : MvPolynomial (Fin 7) ℝ) (X j)
  have hsum (j k : Fin 7) : ((X j : MvPolynomial (Fin 7) ℝ) + X 6 * X k).totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans (max_le (by simp) (hprod k))
  fin_cases i
  · simp [observationPolys]
  · exact hsum _ _
  · exact hsum _ _
  · exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hsum 2 5)

theorem observationTag_eq (ρ B a : ℝ) (i : ℕ) (z : Fin 7 → ℝ) :
    observationTag ρ (gobs B a ((i, fun j : Fin 6 => z j.castSucc), z 6)) =
      fun j => ⌊eval z (observationPolys B j) / observationWidths ρ a j⌋ := by
  funext j
  fin_cases j <;> simp [observationTag, observationPolys, observationWidths, gobs, gx]

def tableList {β : Type*} (F : Finset (Fin 4 → ℤ))
    (table : Option F → Finset β) (ρ : ℝ)
    (o : EuclideanSpace ℝ (Fin 3) × ℤ) : Finset β :=
  table (finiteObservedCode F (observationTag ρ) o)

theorem tableList_card {β : Type*} (F : Finset (Fin 4 → ℤ))
    (table : Option F → Finset β) (ρ : ℝ) (D : ℕ)
    (hD : ∀ c, (table c).card ≤ D) (o : EuclideanSpace ℝ (Fin 3) × ℤ) :
    (tableList F table ρ o).card ≤ D := hD _

theorem observationTag_measurable (ρ : ℝ) : Measurable (observationTag ρ) := by
  apply Measurable.of_eval
  intro j
  fin_cases j <;> unfold observationTag <;> fun_prop

theorem tableList_membership_measurable {β : Type*} (F : Finset (Fin 4 → ℤ))
    (table : Option F → Finset β) (ρ : ℝ) (b : β) :
    MeasurableSet {o | b ∈ tableList F table ρ o} := by
  classical
  have hcode (c : Option F) :
      MeasurableSet {o | finiteObservedCode F (observationTag ρ) o = c} :=
    measurableSet_finiteObservedCode F _
      (fun x => (measurableSet_singleton x).preimage (observationTag_measurable ρ)) c
  convert (Finset.univ.filter (fun c : Option F => b ∈ table c)).measurableSet_biUnion
    (fun c _ => hcode c) using 1
  ext o
  simp [tableList]

/-- An arbitrary finite table at the original observation has a uniform
Boolean polynomial format.  The table's contents and its label count add no
degree; only the number of observable cells contributes tests. -/
theorem tableList_incidence_format {β : Type*} (F : Finset (Fin 4 → ℤ))
    (table : Option F → Finset β) (ρ B a : ℝ) (b : β) (i : ℕ) :
    gfmt 7 (8 * (F.card : ℝ)) 2
      {z : Fin 7 → ℝ |
        b ∈ tableList F table ρ (gobs B a ((i, fun j : Fin 6 => z j.castSucc), z 6))} := by
  classical
  obtain ⟨m, hm, polys, hpolys, rule, hrule⟩ := polynomial_mixed_mesh_lookup_format
    (observationPolys B) (observationPolys_degree B) (observationWidths ρ a) F
    {c | b ∈ table c}
  refine ⟨m, by norm_num [Nat.cast_mul] at hm ⊢; exact hm,
    polys, hpolys, rule, ?_⟩
  intro z
  have hcode : finiteObservedCode F (observationTag ρ)
      (gobs B a ((i, fun j : Fin 6 => z j.castSucc), z 6)) =
    finiteObservedCode F
      (fun z : Fin 7 → ℝ => fun j =>
        ⌊eval z (observationPolys B j) / observationWidths ρ a j⌋) z := by
    unfold finiteObservedCode
    simp only [observationTag_eq]
  simpa only [Set.mem_ofPred_eq, tableList, hcode] using hrule z

end
end Submission.Obl.k4_unbounded_geometric_packet_reduction
