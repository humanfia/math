import Mathlib
import Submission.Obl.br3_rw_critical_endpoint.KatzTao
import Submission.Obl.br3_rw_critical_endpoint.Cells

/-!
# Tools for the light part

* the iteration of a recursive inequality over finitely many scales;
* one step of the high-low inequality for sets with bounded local counts
  (x0285's `high_low_of_two_colorings` with metric colorings);
* local counts of a set all of whose cells are light;
* cell counts: a disjoint union of heavy cells, and the number of cells of a
  set with bounded cell populations.
-/

namespace Submission.Obl.br3_rw_critical_endpoint.Boot

open scoped BigOperators
open Submission.Lib.BR3HighLow (incidenceCount HighLow)
open Submission.Lib.BR3Incidence (Plane)

theorem iterate_le {F H : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (n : ℕ)
    (hrec : ∀ j < n, F j ≤ H j + c * F (j + 1)) :
    F 0 ≤ (∑ j ∈ Finset.range n, c ^ j * H j) + c ^ n * F n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun j hj => hrec j (by omega))
    have h2 := hrec n (by omega)
    rw [Finset.sum_range_succ]
    have h3 : c ^ n * F n ≤ c ^ n * H n + c ^ (n + 1) * F (n + 1) := by
      have := mul_le_mul_of_nonneg_left h2 (pow_nonneg hc n)
      calc c ^ n * F n ≤ c ^ n * (H n + c * F (n + 1)) := this
        _ = _ := by rw [pow_succ]; ring
    linarith

/-- One high-low step for sets with bounded local counts at the width. -/
theorem colored_step {A R K : ℝ} (h : HighLow A) (hA : 0 ≤ A) (hR : 0 < R)
    (hK : 2 ≤ K) (hKR : K * R ≤ 1) (P L : Finset Plane)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) (hLbox : ∀ x ∈ L, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    {D E : ℕ} (hD : 0 < D) (hE : 0 < E)
    (hPloc : ∀ x ∈ P, (P.filter (fun y => dist y x ≤ R)).card ≤ D)
    (hLloc : ∀ x ∈ L, (L.filter (fun y => dist y x ≤ R)).card ≤ E) :
    incidenceCount R P L ≤
      A * K ^ 2 * Real.sqrt (((D : ℝ) * E) * (P.card : ℝ) * L.card / R) +
        A / K * incidenceCount (K * R) P L := by
  classical
  obtain ⟨f, hf⟩ := metric_coloring_of_local_card P hR.le hD hPloc
  obtain ⟨g, hg⟩ := metric_coloring_of_local_card L hR.le hE hLloc
  refine high_low_of_two_colorings h hA hR hK hKR P L f g ?_
    (fun x hx y hy hne hfg => (hf x hx y hy hne hfg).le)
    (fun x hx y hy hne hfg => (hg x hx y hy hne hfg).le)
  intro S hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl
  · exact hPbox
  · exact hLbox

lemma floor_div_close {h u v : ℝ} (hh : 0 < h) (huv : |u - v| ≤ h) :
    ⌊v / h⌋ - 1 ≤ ⌊u / h⌋ ∧ ⌊u / h⌋ ≤ ⌊v / h⌋ + 1 := by
  have hq : |u / h - v / h| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos hh, div_le_one hh]
    exact huv
  have hq' := abs_le.mp hq
  have hu1 := Int.floor_le (u / h)
  have hu2 := Int.lt_floor_add_one (u / h)
  have hv1 := Int.floor_le (v / h)
  have hv2 := Int.lt_floor_add_one (v / h)
  constructor
  · have : ((⌊v / h⌋ : ℤ) : ℝ) - 1 < (⌊u / h⌋ : ℝ) + 1 := by linarith
    have : (⌊v / h⌋ : ℤ) - 1 < ⌊u / h⌋ + 1 := by exact_mod_cast this
    omega
  · have : ((⌊u / h⌋ : ℤ) : ℝ) < (⌊v / h⌋ : ℝ) + 1 + 1 := by linarith
    have : (⌊u / h⌋ : ℤ) < ⌊v / h⌋ + 1 + 1 := by exact_mod_cast this
    omega

/-- A ball of radius `h` meets at most nine cells of side `h`. -/
lemma cells_of_ball_card {h : ℝ} (hh : 0 < h) (S : Finset Plane) (x : Plane)
    (hS : ∀ y ∈ S, dist y x ≤ h) : (S.image (cell h)).card ≤ 9 := by
  classical
  let c := cell h x
  have hsub : S.image (cell h) ⊆
      Finset.Icc (c.1 - 1) (c.1 + 1) ×ˢ Finset.Icc (c.2 - 1) (c.2 + 1) := by
    intro d hd
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
    have h0 := floor_div_close hh ((abs_coord0_le_dist y x).trans (hS y hy))
    have h1 := floor_div_close hh ((abs_coord1_le_dist y x).trans (hS y hy))
    simp only [Finset.mem_product, Finset.mem_Icc, cell, c]
    exact ⟨⟨h0.1, h0.2⟩, ⟨h1.1, h1.2⟩⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at this
  have e1 : (c.1 + 1 + 1 - (c.1 - 1)).toNat = 3 := by omega
  have e2 : (c.2 + 1 + 1 - (c.2 - 1)).toNat = 3 := by omega
  rw [e1, e2] at this
  simpa using this

/-- Local counts of a set whose cells all have small populations in `U`. -/
lemma local_count_of_light {h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β) (U S : Finset Plane)
    (hSU : S ⊆ U)
    (hlight : ∀ y ∈ S, ((U.filter (fun z => cell h z = cell h y)).card : ℝ) < β)
    (x : Plane) : ((S.filter (fun y => dist y x ≤ h)).card : ℝ) ≤ 9 * β := by
  classical
  set B := S.filter (fun y => dist y x ≤ h)
  have hcells := cells_of_ball_card hh B x (fun y hy => (Finset.mem_filter.mp hy).2)
  rw [Finset.card_eq_sum_card_image (cell h) B]
  push_cast
  calc
    (∑ c ∈ B.image (cell h), ((B.filter (fun y => cell h y = c)).card : ℝ)) ≤
        ∑ _c ∈ B.image (cell h), β := by
      apply Finset.sum_le_sum
      intro c hc
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
      have hyS := (Finset.mem_filter.mp hy).1
      have hsub : B.filter (fun z => cell h z = cell h y) ⊆
          U.filter (fun z => cell h z = cell h y) :=
        Finset.filter_subset_filter _ ((Finset.filter_subset _ _).trans hSU)
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hlight y hyS).le
    _ = (B.image (cell h)).card * β := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 9 * β := by
      apply mul_le_mul_of_nonneg_right _ hβ
      exact_mod_cast hcells

/-- Heavy cells are disjoint: `β` times their number is at most `#U`. -/
lemma card_ge_of_heavy_cells {h β : ℝ} (U H : Finset Plane)
    (hheavy : ∀ l ∈ H, β ≤ ((U.filter (fun z => cell h z = cell h l)).card : ℝ)) :
    β * (H.image (cell h)).card ≤ (U.card : ℝ) := by
  classical
  have hdisj : ∀ c ∈ H.image (cell h), ∀ c' ∈ H.image (cell h), c ≠ c' →
      Disjoint (U.filter (fun z => cell h z = c)) (U.filter (fun z => cell h z = c')) := by
    intro c _ c' _ hne
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact hne (h1.symm.trans h2)
  have hsub : (H.image (cell h)).biUnion (fun c => U.filter (fun z => cell h z = c)) ⊆ U := by
    intro x hx
    obtain ⟨c, _, hx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hx).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hcard
  calc
    β * (H.image (cell h)).card = ∑ _c ∈ H.image (cell h), β := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ c ∈ H.image (cell h), ((U.filter (fun z => cell h z = c)).card : ℝ) := by
      apply Finset.sum_le_sum
      intro c hc
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      exact hheavy l hl
    _ ≤ _ := by exact_mod_cast hcard

/-- A set whose cells have at most `M` points occupies at least `#S / M` cells. -/
lemma card_le_cells_mul {h M : ℝ} (S : Finset Plane)
    (hM : ∀ c ∈ S.image (cell h), ((S.filter (fun z => cell h z = c)).card : ℝ) ≤ M) :
    (S.card : ℝ) ≤ (S.image (cell h)).card * M := by
  classical
  rw [Finset.card_eq_sum_card_image (cell h) S]
  push_cast
  calc
    (∑ c ∈ S.image (cell h), ((S.filter (fun z => cell h z = c)).card : ℝ)) ≤
        ∑ _c ∈ S.image (cell h), M := Finset.sum_le_sum hM
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Submission.Obl.br3_rw_critical_endpoint.Boot
