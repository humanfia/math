import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.CellCapPlanks

/-!
# Plank menus: bounded per-point lists of T1 planks

A family of physical planks can overlap heavily at a point (a bush). For the frozen width only
lists that are correct on most of the mass are needed. At a point `z = (t, y)` of the normalized
base, the menu is the set of planks whose full-time tube contains `z`, or empty when more than
`K` tubes contain `z`.

* `plankMenu_card_le`, `measurableSet_plankMenu`: menus have at most `K` planks and measurable
  membership.
* `mem_plankMenu`: a fitting incidence of plank `j` at an uncrowded point has `j` in its menu.
* `crowded_volume_le` (Markov): `K` times the volume of the crowded points is at most
  `Σ_j 4 narrow_j wide_j`.
* `crowded_mass_le`: a base law of density at most `c` has, `K` times over, crowded mass at most
  `c Σ_j 4 narrow_j wide_j`.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open scoped ENNReal
open Submission.Lib.K4ContinuousPlanks Submission.Lib.K4FinitePlankAtlases
open Submission.Obl.k4_initial_horizon_bound

noncomputable section

/-- The full-time tube of a physical plank in the normalized base `(t, y)`. -/
def plankTube {D : ℕ} (P : PhysicalPlank D) : Set (ℝ × Plane) :=
  tubeHull P.center P.speed P.axis₁ P.axis₂ P.narrow P.wide 1

theorem measurableSet_plankTube {D : ℕ} (P : PhysicalPlank D) : MeasurableSet (plankTube P) :=
  measurableSet_tubeHull _ _ _ _ _ _ _

theorem volume_plankTube_le {D : ℕ} (P : PhysicalPlank D) :
    volume (plankTube P) ≤ ENNReal.ofReal (4 * P.narrow * P.wide) := by
  have hn : 0 ≤ P.narrow := le_trans (by positivity) P.narrow_ge_mesh
  have hw : 0 ≤ P.wide := hn.trans P.narrow_le_wide
  calc volume (plankTube P) ≤ ENNReal.ofReal (4 * P.narrow * P.wide) * volume (Icc (0 : ℝ) 1) :=
        volume_tubeHull_le _ _ _ _ P.unit₁ P.unit₂ P.orthogonal hn hw
    _ = ENNReal.ofReal (4 * P.narrow * P.wide) := by
        rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]

/-- A fitting line's trace lies in the plank's tube at every time of `[0, 1]`. -/
theorem mem_plankTube {D : ℕ} {α : Type*} (P : PhysicalPlank D) (b u : α → Plane) {x : α}
    (hx : x ∈ P.fitSet b u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t, b x + t • u x) ∈ plankTube P := by
  obtain ⟨h1, h2⟩ := hx t ht
  exact ⟨ht, h1, h2⟩

/-- The planks of a family whose tube contains a point. -/
def plankHits {D m : ℕ} (P : Fin m → PhysicalPlank D) (z : ℝ × Plane) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j => z ∈ plankTube (P j)

theorem mem_plankHits {D m : ℕ} (P : Fin m → PhysicalPlank D) (z : ℝ × Plane) (j : Fin m) :
    j ∈ plankHits P z ↔ z ∈ plankTube (P j) := by
  classical
  simp [plankHits]

theorem plankHits_card_eq {D m : ℕ} (P : Fin m → PhysicalPlank D) (z : ℝ × Plane) :
    ((plankHits P z).card : ℝ≥0∞) =
      ∑ j, (plankTube (P j)).indicator (fun _ => (1 : ℝ≥0∞)) z := by
  classical
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => z ∈ plankTube (P j))]
  have h1 : ∀ j ∈ Finset.univ.filter (fun j => z ∈ plankTube (P j)),
      (plankTube (P j)).indicator (fun _ => (1 : ℝ≥0∞)) z = 1 := fun j hj =>
    indicator_of_mem (Finset.mem_filter.mp hj).2 _
  have h2 : ∀ j ∈ Finset.univ.filter (fun j => z ∉ plankTube (P j)),
      (plankTube (P j)).indicator (fun _ => (1 : ℝ≥0∞)) z = 0 := fun j hj =>
    indicator_of_notMem (Finset.mem_filter.mp hj).2 _
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const_zero, add_zero]
  congr 1

theorem measurable_plankHits_card {D m : ℕ} (P : Fin m → PhysicalPlank D) :
    Measurable fun z => ((plankHits P z).card : ℝ≥0∞) := by
  simp only [plankHits_card_eq]
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_const.indicator (measurableSet_plankTube (P j)))

/-- The plank menu at a point: the planks whose tube contains it, unless more than `K` do. -/
def plankMenu {D m : ℕ} (P : Fin m → PhysicalPlank D) (K : ℕ) (z : ℝ × Plane) :
    Finset (Fin m) :=
  if (plankHits P z).card ≤ K then plankHits P z else ∅

theorem plankMenu_card_le {D m : ℕ} (P : Fin m → PhysicalPlank D) (K : ℕ) (z : ℝ × Plane) :
    (plankMenu P K z).card ≤ K := by
  unfold plankMenu
  split_ifs with h
  · exact h
  · simp

theorem measurableSet_plankMenu {D m : ℕ} (P : Fin m → PhysicalPlank D) (K : ℕ) (j : Fin m) :
    MeasurableSet {z | j ∈ plankMenu P K z} := by
  have heq : {z | j ∈ plankMenu P K z} =
      {z | ((plankHits P z).card : ℝ≥0∞) ≤ K} ∩ plankTube (P j) := by
    ext z
    simp only [plankMenu, mem_ofPred_eq, mem_inter_iff, Nat.cast_le]
    split_ifs with h
    · simp [h, mem_plankHits]
    · simp [h]
  rw [heq]
  exact (measurableSet_le (measurable_plankHits_card P) measurable_const).inter
    (measurableSet_plankTube (P j))

/-- A fitting incidence of plank `j` at a point met by at most `K` tubes has `j` in its menu. -/
theorem mem_plankMenu {D m : ℕ} {α : Type*} (P : Fin m → PhysicalPlank D) (K : ℕ)
    (b u : α → Plane) {j : Fin m} {x : α} (hx : x ∈ (P j).fitSet b u) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hK : (plankHits P (t, b x + t • u x)).card ≤ K) :
    j ∈ plankMenu P K (t, b x + t • u x) := by
  simp only [plankMenu, hK, ↓reduceIte, mem_plankHits]
  exact mem_plankTube (P j) b u hx ht

/-- **Markov.** `K` times the volume of the points met by more than `K` tubes is at most the
total tube volume. -/
theorem crowded_volume_le {D m : ℕ} (P : Fin m → PhysicalPlank D) (K : ℕ) :
    (K : ℝ≥0∞) * volume {z : ℝ × Plane | K < (plankHits P z).card} ≤
      ∑ j, ENNReal.ofReal (4 * (P j).narrow * (P j).wide) := by
  calc (K : ℝ≥0∞) * volume {z : ℝ × Plane | K < (plankHits P z).card}
      ≤ (K : ℝ≥0∞) * volume {z | (K : ℝ≥0∞) ≤ ((plankHits P z).card : ℝ≥0∞)} := by
        refine mul_le_mul' le_rfl (measure_mono fun z hz => ?_)
        have hz' : K < (plankHits P z).card := hz
        show (K : ℝ≥0∞) ≤ ((plankHits P z).card : ℝ≥0∞)
        exact_mod_cast hz'.le
    _ ≤ ∫⁻ z, ((plankHits P z).card : ℝ≥0∞) :=
        mul_meas_ge_le_lintegral (measurable_plankHits_card P) _
    _ = ∑ j, volume (plankTube (P j)) := by
        simp only [plankHits_card_eq]
        rw [lintegral_finsetSum _ fun j _ =>
          measurable_const.indicator (measurableSet_plankTube (P j))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_indicator_const (measurableSet_plankTube (P j)), one_mul]
    _ ≤ ∑ j, ENNReal.ofReal (4 * (P j).narrow * (P j).wide) :=
        Finset.sum_le_sum fun j _ => volume_plankTube_le (P j)

/-- **Crowded mass.** A base law of density at most `c` puts, `K` times over, at most
`c Σ_j 4 narrow_j wide_j` on the crowded points. -/
theorem crowded_mass_le {D m : ℕ} (P : Fin m → PhysicalPlank D) (K : ℕ)
    (ν : Measure (ℝ × Plane)) {c : ℝ≥0∞} (hν : ν ≤ c • volume) :
    (K : ℝ≥0∞) * ν {z : ℝ × Plane | K < (plankHits P z).card} ≤
      c * ∑ j, ENNReal.ofReal (4 * (P j).narrow * (P j).wide) := by
  calc (K : ℝ≥0∞) * ν {z : ℝ × Plane | K < (plankHits P z).card}
      ≤ (K : ℝ≥0∞) * (c * volume {z : ℝ × Plane | K < (plankHits P z).card}) := by
        gcongr
        exact hν _
    _ = c * ((K : ℝ≥0∞) * volume {z : ℝ × Plane | K < (plankHits P z).card}) := by ring
    _ ≤ c * ∑ j, ENNReal.ofReal (4 * (P j).narrow * (P j).wide) := by
        gcongr
        exact crowded_volume_le P K

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
