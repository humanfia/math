import Mathlib

noncomputable section

namespace Submission.Obl.k4_matching_switching_target_certificate

open Set MeasureTheory

/-- A product of a final-time cell and the internal-time cells. -/
def timeBox {m : ℕ} {τ : Type*} (cell : τ → Set ℝ) (c : τ × (Fin m → τ)) :
    Set (ℝ × (Fin m → ℝ)) := cell c.1 ×ˢ univ.pi (fun j => cell (c.2 j))

lemma measurableSet_timeBox {m : ℕ} {τ : Type*} {cell : τ → Set ℝ}
    (hcell : ∀ t, MeasurableSet (cell t)) (c : τ × (Fin m → τ)) :
    MeasurableSet (timeBox cell c) := by
  exact (hcell c.1).prod (MeasurableSet.pi (to_countable univ) fun j _ => hcell (c.2 j))

lemma timeBox_disjoint {m : ℕ} {τ : Type*} {cell : τ → Set ℝ}
    (hcell : Pairwise (fun s t => Disjoint (cell s) (cell t))) :
    Pairwise (fun c d : τ × (Fin m → τ) => Disjoint (timeBox cell c) (timeBox cell d)) := by
  intro c d hcd
  rw [Set.disjoint_left]
  intro x hx hy
  apply hcd
  apply Prod.ext
  · by_contra hne
    exact Set.disjoint_left.mp (hcell hne) hx.1 hy.1
  · funext j
    by_contra hne
    exact Set.disjoint_left.mp (hcell hne) (hx.2 j (mem_univ _)) (hy.2 j (mem_univ _))

lemma volume_timeBox {m : ℕ} {τ : Type*} {cell : τ → Set ℝ} {δ : ℝ}
    (hcell : ∀ t, volume (cell t) = ENNReal.ofReal δ) (c : τ × (Fin m → τ)) :
    volume (timeBox cell c) = ENNReal.ofReal δ ^ (m + 1) := by
  rw [timeBox, Measure.volume_eq_prod, Measure.prod_prod]
  change volume (cell c.1) * volume (univ.pi (fun j : Fin m => cell (c.2 j))) = _
  rw [volume_pi_pi, hcell c.1]
  simp only [hcell, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- A disjoint collection of equal-sized time boxes inside a set is bounded by its volume. -/
theorem timeBox_count_le_volume {m : ℕ} {τ : Type*} (I : Finset (τ × (Fin m → τ)))
    {cell : τ → Set ℝ} (hcell : ∀ t, MeasurableSet (cell t))
    (hdisj : Pairwise (fun s t => Disjoint (cell s) (cell t)))
    {δ : ℝ} (hδ : 0 ≤ δ) (hvol : ∀ t, volume (cell t) = ENNReal.ofReal δ)
    {A : Set (ℝ × (Fin m → ℝ))} (hsub : ∀ c ∈ I, timeBox cell c ⊆ A) :
    ENNReal.ofReal ((I.card : ℝ) * δ ^ (m + 1)) ≤ volume A := by
  have hunion : volume (⋃ c ∈ I, timeBox cell c) =
      (I.card : ENNReal) * ENNReal.ofReal δ ^ (m + 1) := by
    rw [measure_biUnion_finset (fun _ _ _ _ hne => timeBox_disjoint hdisj hne)
      (fun c _ => measurableSet_timeBox hcell c)]
    simp only [volume_timeBox hvol, Finset.sum_const, nsmul_eq_mul]
  calc
    ENNReal.ofReal ((I.card : ℝ) * δ ^ (m + 1)) =
        (I.card : ENNReal) * ENNReal.ofReal δ ^ (m + 1) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hδ]
      simp
    _ = volume (⋃ c ∈ I, timeBox cell c) := hunion.symm
    _ ≤ volume A := measure_mono (iUnion₂_subset hsub)

theorem timeBox_count_le_volume_real {m : ℕ} {τ : Type*} (I : Finset (τ × (Fin m → τ)))
    {cell : τ → Set ℝ} (hcell : ∀ t, MeasurableSet (cell t))
    (hdisj : Pairwise (fun s t => Disjoint (cell s) (cell t)))
    {δ : ℝ} (hδ : 0 ≤ δ) (hvol : ∀ t, volume (cell t) = ENNReal.ofReal δ)
    {A : Set (ℝ × (Fin m → ℝ))} (hA : volume A ≠ ⊤)
    (hsub : ∀ c ∈ I, timeBox cell c ⊆ A) :
    (I.card : ℝ) * δ ^ (m + 1) ≤ (volume A).toReal := by
  have h := ENNReal.toReal_mono hA (timeBox_count_le_volume I hcell hdisj hδ hvol hsub)
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

end Submission.Obl.k4_matching_switching_target_certificate
