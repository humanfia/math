/- Adapted from this LOT tree, o131, session x0435, commit
   499b59e9f608a4903a16e12b411068af56e1de91,
   Submission/Obl/k4_scalar_chart_normalization/LiftedSets.lean.
   Uses this obligation's already checked dyadic label API. -/
import Submission.Obl.k4_scalar_true_terminal_lifting.DyadicComposition

namespace Submission.Obl.k4_scalar_true_terminal_lifting

open MeasureTheory Set
open k4_scalar_linear_critical_extremizers.Split

def liftedAssignment {Ω Ω' ι κ : Type*} (A : ι → Set Ω) (θ : ι → Ω → Ω')
    (parent : κ → ι) (A' : κ → Set Ω') (a : κ) : Set Ω :=
  A (parent a) ∩ θ (parent a) ⁻¹' A' a

noncomputable def incidenceNormalization {Ω Ω' : Type*} (T : ℕ) (j : Fin (2 ^ T))
    (θ : Ω → Ω') (z : Ω × ℝ) : Ω' × ℝ :=
  (θ z.1, (z.2 - (j.val : ℝ) * ((2 : ℝ) ^ T)⁻¹) / ((2 : ℝ) ^ T)⁻¹)

noncomputable def liftedSelection {Ω Ω' ι κ : Type*} (T : ℕ)
    (j : ι → Fin (2 ^ T)) (θ : ι → Ω → Ω') (C : ι → Set (Ω × ℝ))
    (parent : κ → ι) (C' : κ → Set (Ω' × ℝ)) (a : κ) : Set (Ω × ℝ) :=
  C (parent a) ∩ incidenceNormalization T (j (parent a)) (θ (parent a)) ⁻¹' C' a

theorem measurable_incidenceNormalization {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (T : ℕ) (j : Fin (2 ^ T))
    (θ : Ω → Ω') (hθ : Measurable θ) : Measurable (incidenceNormalization T j θ) :=
  (hθ.comp measurable_fst).prodMk ((measurable_snd.sub_const _).div_const _)

theorem measurableSet_liftedAssignment {Ω Ω' ι κ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (A : ι → Set Ω) (θ : ι → Ω → Ω')
    (parent : κ → ι) (A' : κ → Set Ω') (hA : ∀ i, MeasurableSet (A i))
    (hθ : ∀ i, Measurable (θ i)) (hA' : ∀ a, MeasurableSet (A' a)) (a : κ) :
    MeasurableSet (liftedAssignment A θ parent A' a) :=
  (hA _).inter (hθ _ (hA' a))

theorem measurableSet_liftedSelection {Ω Ω' ι κ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (T : ℕ)
    (j : ι → Fin (2 ^ T)) (θ : ι → Ω → Ω') (C : ι → Set (Ω × ℝ))
    (parent : κ → ι) (C' : κ → Set (Ω' × ℝ)) (hC : ∀ i, MeasurableSet (C i))
    (hθ : ∀ i, Measurable (θ i)) (hC' : ∀ a, MeasurableSet (C' a)) (a : κ) :
    MeasurableSet (liftedSelection T j θ C parent C' a) :=
  (hC _).inter (measurable_incidenceNormalization T _ _ (hθ _) (hC' a))

/-- Separation at both levels gives separation for the combined dyadic label. -/
theorem liftedAssignment_disjoint {Ω Ω' ι κ Γ : Type*} {T U : ℕ}
    (A : ι → Set Ω) (θ : ι → Ω → Ω') (parent : κ → ι) (A' : κ → Set Ω')
    (world : ι → Γ) (j : ι → Fin (2 ^ T)) (j' : κ → Fin (2 ^ U))
    (hA : ∀ i i', i ≠ i' → world i = world i' → j i = j i' → Disjoint (A i) (A i'))
    (hA' : ∀ a a', a ≠ a' → parent a = parent a' → j' a = j' a' → Disjoint (A' a) (A' a'))
    (a a' : κ) (haa' : a ≠ a') (hw : world (parent a) = world (parent a'))
    (hj : composeDyadicLabel T U (j (parent a)) (j' a) =
      composeDyadicLabel T U (j (parent a')) (j' a')) :
    Disjoint (liftedAssignment A θ parent A' a) (liftedAssignment A θ parent A' a') := by
  obtain ⟨hjp, hjc⟩ := (composeDyadicLabel_eq_iff T U _ _ _ _).mp hj
  apply Set.disjoint_left.mpr
  rintro l ⟨hl, hchild⟩ ⟨hl', hchild'⟩
  by_cases hp : parent a = parent a'
  · rw [hp] at hchild
    exact Set.disjoint_left.mp (hA' a a' haa' hp hjc) hchild hchild'
  · exact Set.disjoint_left.mp (hA _ _ hp hw hjp) hl hl'

/-- The lifted selected set uses the exact combined dyadic time interval. -/
theorem liftedSelection_subset {Ω Ω' ι κ Γ : Type*} {T U : ℕ}
    (A : ι → Set Ω) (θ : ι → Ω → Ω') (C : ι → Set (Ω × ℝ))
    (parent : κ → ι) (A' : κ → Set Ω') (C' : κ → Set (Ω' × ℝ))
    (world : ι → Γ) (E : Γ → Set (Ω × ℝ))
    (j : ι → Fin (2 ^ T)) (j' : κ → Fin (2 ^ U))
    (hC : ∀ i, C i ⊆ E (world i) ∩ (A i ×ˢ I T (j i)))
    (hC' : ∀ a, C' a ⊆ A' a ×ˢ I U (j' a)) (a : κ) :
    liftedSelection T j θ C parent C' a ⊆ E (world (parent a)) ∩
      (liftedAssignment A θ parent A' a ×ˢ I (T + U)
        (composeDyadicLabel T U (j (parent a)) (j' a))) := by
  rintro z ⟨hz, hz'⟩
  have hp := hC _ hz
  have hc := hC' _ hz'
  refine ⟨hp.1, ⟨hp.2.1, hc.1⟩, ?_⟩
  exact (normalized_time_mem_composed_interval T U _ _ _).mp hc.2

end Submission.Obl.k4_scalar_true_terminal_lifting
