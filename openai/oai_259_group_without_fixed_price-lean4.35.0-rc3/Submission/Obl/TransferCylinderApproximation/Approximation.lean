import Submission.Obl.TransferCylinderApproximation.Cylinders
import Submission.Obl.TransferCylinderApproximation.FiniteTests
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

namespace Submission.Obl.TransferCylinderApproximation

open MeasureTheory Set
open scoped ENNReal symmDiff BigOperators

variable {G Γ Y : Type*} [Group G] [Countable G] [MeasurableSpace Y]

/-- Finite cylinder certificates for a countable family of paid domains.
Only preservation of the measure and the coordinate form of each shift are needed. -/
theorem finite_cylinder_certificate (μ : Measure (Γ → Y)) [IsFiniteMeasure μ]
    (r : G → (Γ → Y) → (Γ → Y))
    (hr : ∀ h, MeasurePreserving (r h) μ μ) (c : G → Γ → Γ)
    (hcoord : ∀ h, r h = fun x k => x (c h k))
    (J : Subgroup G) (a : G) (g₀ : ℕ → G) (L₀ : ℕ → Set (Γ → Y))
    (hL₀ : ∀ i, MeasurableSet (L₀ i))
    (hpath : ∀ᵐ x ∂μ, Relation.EqvGen (fun h q : G =>
      (∃ j : J, q = h * (j : G)) ∨ ∃ i : ℕ, q = h * g₀ i ∧ r h x ∈ L₀ i) 1 a)
    {ε : ENNReal} (hε : 0 < ε) :
    ∃ (m : ℕ) (g : Fin m → G) (M : Fin m → Set (Γ → Y)) (P : Set (Γ → Y)),
      (∀ i, M i ∈ measurableCylinders (fun _ : Γ => Y)) ∧
      P ∈ measurableCylinders (fun _ : Γ => Y) ∧
      (∑ i, μ (M i)) + μ Pᶜ ≤ (∑' i, μ (L₀ i)) + ε ∧
      ∀ x ∈ P, Relation.EqvGen (fun h q : G =>
        (∃ j : J, q = h * (j : G)) ∨ ∃ i : Fin m, q = h * g i ∧ r h x ∈ M i) 1 a := by
  classical
  let C := {s : Finset (G × ℕ) // Relation.EqvGen (edgeRel J g₀ s) 1 a}
  let D : C → Set (Γ → Y) := fun s => testDomain r L₀ s.val
  have hD : ∀ s, MeasurableSet (D s) := fun s =>
    measurableSet_testDomain r (fun h => (hr h).measurable) L₀ hL₀ s.val
  have hcover : ∀ᵐ x ∂μ, ∃ s, x ∈ D s := by
    filter_upwards [hpath] with x hx
    obtain ⟨s, hs, hxs⟩ := exists_finite_tests J g₀ r L₀ x hx
    exact ⟨⟨s, hs⟩, hxs⟩
  obtain ⟨K, hK⟩ := exists_finset_cover μ D hD hcover (ENNReal.half_pos hε.ne')
  let T : Finset (G × ℕ) := K.biUnion Subtype.val
  let m := T.sup Prod.snd + 1
  have hbound : ∀ t ∈ T, t.2 < m := by
    intro t ht
    exact Nat.lt_succ_of_le (Finset.le_sup ht)
  let n := m + T.card + 1
  let δ := (ε / 2) / (n : ENNReal)
  have hn0 : (n : ENNReal) ≠ 0 := by simp [n]
  have hnfin : (n : ENNReal) ≠ ⊤ := by simp
  have hδ : 0 < δ := ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' hnfin
  have hbudget : (m : ENNReal) * δ + (T.card : ENNReal) * δ ≤ ε / 2 := by
    calc
      _ = ((m + T.card : ℕ) : ENNReal) * δ := by
        simpa only [Nat.cast_add] using (add_mul (m : ENNReal) (T.card : ENNReal) δ).symm
      _ ≤ (n : ENNReal) * δ := by
        apply mul_le_mul_left
        exact_mod_cast Nat.le_succ (m + T.card)
      _ = ε / 2 := ENNReal.mul_div_cancel hn0 hnfin
  have happ (i : Fin m) : ∃ M : Set (Γ → Y),
      M ∈ measurableCylinders (fun _ : Γ => Y) ∧ μ (M ∆ L₀ i) < δ := by
    obtain ⟨F, B, hB, hd⟩ := exists_cylinder_measure_symmDiff_lt μ (hL₀ i) hδ
    exact ⟨cylinder F B, (mem_measurableCylinders _).mpr ⟨F, B, hB, rfl⟩, hd⟩
  choose M hM hdist using happ
  let L : ℕ → Set (Γ → Y) := fun i => if hi : i < m then M ⟨i, hi⟩ else ∅
  have hL (i : ℕ) : L i ∈ measurableCylinders (fun _ : Γ => Y) := by
    dsimp [L]
    split_ifs
    · exact hM _
    · exact empty_mem_measurableCylinders _
  have hrcyl (h : G) {A : Set (Γ → Y)}
      (hA : A ∈ measurableCylinders (fun _ : Γ => Y)) :
      r h ⁻¹' A ∈ measurableCylinders (fun _ : Γ => Y) := by
    rw [hcoord h]
    exact cylinder_preimage_coordinates (c h) hA
  let P := ⋃ s ∈ K, testDomain r L s.val
  have hP : P ∈ measurableCylinders (fun _ : Γ => Y) := by
    apply cylinder_biUnion
    intro s hs
    rw [testDomain_eq_biInter]
    exact cylinder_biInter s.val _ (fun t _ => hrcyl t.1 (hL t.2))
  have hT : ∀ s ∈ K, s.val ⊆ T := by
    intro s hs t ht
    exact Finset.mem_biUnion.mpr ⟨s, hs, ht⟩
  have herror : ∑ t ∈ T, μ (L t.2 ∆ L₀ t.2) ≤ (T.card : ENNReal) * δ := by
    calc
      _ ≤ ∑ _t ∈ T, δ := Finset.sum_le_sum fun t ht => by
        simpa only [L, dif_pos (hbound t ht)] using (hdist ⟨t.2, hbound t ht⟩).le
      _ = _ := by simp [nsmul_eq_mul]
  have hfailure : μ Pᶜ ≤ ε / 2 + (T.card : ENNReal) * δ := by
    exact (measure_failure_le μ r hr L₀ L K Subtype.val T hT).trans
      (add_le_add hK.le herror)
  have hcost : (∑ i : Fin m, μ (M i)) ≤ (∑' i, μ (L₀ i)) + (m : ENNReal) * δ := by
    calc
      _ ≤ ∑ i : Fin m, (μ (L₀ i) + δ) := Finset.sum_le_sum fun i _ =>
        (measure_le_add_symmDiff μ (M i) (L₀ i)).trans (add_le_add le_rfl (hdist i).le)
      _ = (∑ i : Fin m, μ (L₀ i)) + (m : ENNReal) * δ := by
        rw [Finset.sum_add_distrib]
        simp [nsmul_eq_mul]
      _ ≤ _ := add_le_add (by
        rw [Fin.sum_univ_eq_sum_range (fun i => μ (L₀ i)) m]
        exact ENNReal.sum_le_tsum (Finset.range m)) le_rfl
  refine ⟨m, fun i => g₀ i, M, P, hM, hP, ?_, ?_⟩
  · calc
      _ ≤ ((∑' i, μ (L₀ i)) + (m : ENNReal) * δ) +
          (ε / 2 + (T.card : ENNReal) * δ) := add_le_add hcost hfailure
      _ = (∑' i, μ (L₀ i)) + (ε / 2 + ((m : ENNReal) * δ + (T.card : ENNReal) * δ)) :=
        by ac_rfl
      _ ≤ (∑' i, μ (L₀ i)) + (ε / 2 + ε / 2) :=
        add_le_add le_rfl (add_le_add le_rfl hbudget)
      _ = _ := by rw [ENNReal.add_halves]
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    apply s.property.mono
    intro h q he
    rcases he with he | ⟨i, hi, hq⟩
    · exact Or.inl he
    · have hb := hbound (h, i) (hT s hs hi)
      refine Or.inr ⟨⟨i, hb⟩, hq, ?_⟩
      simpa only [L, dif_pos hb] using hxs (h, i) hi

end Submission.Obl.TransferCylinderApproximation
