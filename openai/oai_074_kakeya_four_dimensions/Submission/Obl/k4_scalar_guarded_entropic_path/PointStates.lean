/- Adapted from same-tree o168/x0569-o196port, commit c22aeb8a. -/
/-
Adapted from: here:o168 (session x0569, branch x0569,
Submission/Obl/k4_scalar_guarded_tangent_preparation/PointStates.lean), renamed into the o196
namespace. Its own provenance comments are retained below.
-/
import Mathlib

/-!
# Point-state ambiguity inside a short chart cell

If finitely many points have real coordinates confined, coordinate by coordinate, to
intervals of length `ℓ i`, then their floor bins at widths `δ i` take at most
`∏ i, (⌊ℓ i / δ i⌋₊ + 2)` values. Inside one deep chart cell (time block of length `q`,
spatial fit `|y − u − t v| ≤ w`, hidden fit `|x − P(t, y)| ≤ εx`, and a Lipschitz bound `G`
for the graph on the cell) the three coordinates `(t, y, x)` of all incidences lie in
intervals of lengths `q`, `|v| q + 2w` and `2 εx + G (q + |v| q + 2w)`; choosing the deep
cell much shorter than the grid widths makes the point-state record nearly determined.
-/

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_guarded_entropic_path

open Set

/-- Floors of reals in an interval of length `ℓ` take at most `⌊ℓ/δ⌋₊ + 2` values. -/
theorem card_image_floor_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℝ)
    {δ a ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 ≤ ℓ) (hv : ∀ x ∈ s, v x ∈ Icc a (a + ℓ)) :
    (s.image fun x => (⌊v x / δ⌋ : ℤ)).card ≤ ⌊ℓ / δ⌋₊ + 2 := by
  have hsub : (s.image fun x => (⌊v x / δ⌋ : ℤ)) ⊆ Finset.Icc ⌊a / δ⌋ ⌊(a + ℓ) / δ⌋ := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h1, h2⟩ := hv x hx
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right h1 hδ.le),
      Int.floor_mono (div_le_div_of_nonneg_right h2 hδ.le)⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Int.card_Icc]
  have hfl : ⌊(a + ℓ) / δ⌋ ≤ ⌊a / δ⌋ + ⌊ℓ / δ⌋ + 1 := by
    have h1 := Int.lt_floor_add_one (a / δ)
    have h2 := Int.lt_floor_add_one (ℓ / δ)
    have h3 := Int.floor_le ((a + ℓ) / δ)
    have hsplit : (a + ℓ) / δ = a / δ + ℓ / δ := add_div a ℓ δ
    have : (⌊(a + ℓ) / δ⌋ : ℝ) < ⌊a / δ⌋ + ⌊ℓ / δ⌋ + 2 := by linarith
    have : ⌊(a + ℓ) / δ⌋ < ⌊a / δ⌋ + ⌊ℓ / δ⌋ + 2 := by exact_mod_cast this
    omega
  have hℓδ : (0 : ℤ) ≤ ⌊ℓ / δ⌋ := Int.floor_nonneg.mpr (div_nonneg hℓ hδ.le)
  have hnat : ((⌊ℓ / δ⌋₊ : ℕ) : ℤ) = ⌊ℓ / δ⌋ := Int.natCast_floor_eq_floor (div_nonneg hℓ hδ.le)
  omega

/-- Floors of vectors with coordinates in short intervals take boundedly many values. -/
theorem card_image_floor_pi_le {ι : Type*} [DecidableEq ι] {d : ℕ} (s : Finset ι)
    (v : ι → Fin d → ℝ) (δ a ℓ : Fin d → ℝ) (hδ : ∀ i, 0 < δ i) (hℓ : ∀ i, 0 ≤ ℓ i)
    (hv : ∀ x ∈ s, ∀ i, v x i ∈ Icc (a i) (a i + ℓ i)) :
    (s.image fun x i => (⌊v x i / δ i⌋ : ℤ)).card ≤ ∏ i, (⌊ℓ i / δ i⌋₊ + 2) := by
  classical
  have hsub : (s.image fun x i => (⌊v x i / δ i⌋ : ℤ)) ⊆
      Fintype.piFinset fun i => s.image fun x => (⌊v x i / δ i⌋ : ℤ) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image.mpr ⟨x, hx, rfl⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  exact Finset.prod_le_prod' fun i _ =>
    card_image_floor_le s (fun x => v x i) (hδ i) (hℓ i) (fun x hx => hv x hx i)

/-- The spatial and hidden extents of a chart cell over its time block. -/
theorem cell_extent {t₀ q u v w εx G : ℝ} {P : ℝ → ℝ → ℝ}
    (hq : 0 ≤ q)
    (hP : ∀ t ∈ Icc t₀ (t₀ + q), ∀ y ∈ Icc (u + t₀ * v - (|v| * q + w)) (u + t₀ * v + (|v| * q + w)),
      |P t y - P t₀ (u + t₀ * v)| ≤ G * (q + (|v| * q + w)))
    {t y x : ℝ} (ht : t ∈ Icc t₀ (t₀ + q)) (hy : |y - u - t * v| ≤ w)
    (hx : |x - P t y| ≤ εx) :
    y ∈ Icc (u + t₀ * v - (|v| * q + w)) (u + t₀ * v + (|v| * q + w)) ∧
      |x - P t₀ (u + t₀ * v)| ≤ εx + G * (q + (|v| * q + w)) := by
  obtain ⟨ht1, ht2⟩ := ht
  have hdt : |t - t₀| ≤ q := by rw [abs_le]; constructor <;> linarith
  have hvt : |(t - t₀) * v| ≤ |v| * q := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hdt (abs_nonneg v)
  have hyy : |y - (u + t₀ * v)| ≤ |v| * q + w := by
    have : y - (u + t₀ * v) = (y - u - t * v) + (t - t₀) * v := by ring
    rw [this]
    calc |(y - u - t * v) + (t - t₀) * v| ≤ |y - u - t * v| + |(t - t₀) * v| := abs_add_le _ _
      _ ≤ w + |v| * q := add_le_add hy hvt
      _ = |v| * q + w := add_comm _ _
  have hyI : y ∈ Icc (u + t₀ * v - (|v| * q + w)) (u + t₀ * v + (|v| * q + w)) := by
    rw [abs_le] at hyy; constructor <;> linarith
  refine ⟨hyI, ?_⟩
  have hPt := hP t ⟨ht1, ht2⟩ y hyI
  calc |x - P t₀ (u + t₀ * v)| = |(x - P t y) + (P t y - P t₀ (u + t₀ * v))| := by ring_nf
    _ ≤ |x - P t y| + |P t y - P t₀ (u + t₀ * v)| := abs_add_le _ _
    _ ≤ εx + G * (q + (|v| * q + w)) := add_le_add hx hPt

end Submission.Obl.k4_scalar_guarded_entropic_path
