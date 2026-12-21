/- Adapted from: here:o289
   Session x1051, checked commits 45170c911 and b7d45ad82.
   Source: Submission/Obl/k4_profile_adapted_potential_completion/.
   Only the geometric atlas upgrade is exported; no completion theorem is assumed. -/
import Submission.Lib.K4PotentialAtlasUpgrade.Budgets
noncomputable section
namespace Submission.Lib.K4PotentialAtlasUpgrade.CoherentStripAtlas
open Set MeasureTheory Quadratic
open Submission.Lib.K4PotentialStripAtlas.Narrowing
open Submission.Lib.K4VelocityStrips
open scoped RealInnerProductSpace
def singleRefinement {ι : Type} (κ r : ℝ) (n : ι → P2) (β : ι → ℝ) : StripRefinement ι where
  count := 1
  bins := ⌈κ / r⌉₊
  normalBudget := 1
  radius := r
  normal := fun b _ => n b
  tangent := fun b _ => Submission.Lib.K4NativeNormalProjection.perp (n b)
  offset := fun b _ => β b

theorem singleRefinement_axes {ι : Type} {κ r : ℝ} {n : ι → P2} {β : ι → ℝ}
    (hn : ∀ b, ‖n b‖ = 1) :
    (∀ b j, ‖(singleRefinement κ r n β).tangent b j‖ = 1) ∧
      (∀ b j, ‖(singleRefinement κ r n β).normal b j‖ = 1) ∧
      ∀ b j, inner ℝ ((singleRefinement κ r n β).tangent b j)
        ((singleRefinement κ r n β).normal b j) = 0 := by
  refine ⟨fun b _ => ?_, fun b _ => hn b, fun b _ => ?_⟩
  · exact (Submission.Lib.K4NativeNormalProjection.norm_perp _).trans (hn b)
  · rw [real_inner_comm]
    exact Submission.Lib.K4NativeNormalProjection.inner_perp_self _

theorem singleRefinement_bins {ι : Type} {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r)
    (n : ι → P2) (β : ι → ℝ) :
    κ ≤ ((singleRefinement κ r n β).bins : ℝ) * r ∧
      ((singleRefinement κ r n β).bins : ℝ) * r ≤ κ + r := by
  change κ ≤ (⌈κ / r⌉₊ : ℝ) * r ∧ (⌈κ / r⌉₊ : ℝ) * r ≤ κ + r
  constructor
  · exact (div_le_iff₀ hr).mp (Nat.le_ceil _)
  · have hh := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hκ hr.le)).le hr.le
    have he : (κ / r + 1) * r = κ + r := by field_simp
    exact hh.trans_eq he

theorem strip_offset_bound_at_line {W T M D : ℕ} {N κ depth r : ℝ}
    {B : Fin W → ℝ} {E : Fin W → Set Ev}
    (p : StripParent W T) (hp : p.Valid N M D κ depth B E) (hκ : 1 ≤ κ)
    {n : P2} {β : ℝ} (hn : ‖n‖ = 1) (l : Ln) (hl : l ∈ p.trajectories)
    (hstrip : packetVelocity (((2 : ℝ) ^ T)⁻¹) p.frame p.velocity l ∈ affineStrip n β r) :
    |β| ≤ 4 * κ + r := by
  have hv := Submission.Lib.K4PotentialStripAtlas.PlaneTemplateRefinement.chart_native_bounds p hp hκ l hl
  let F := Submission.Lib.K4PotentialStripAtlas.PlaneTemplateRefinement.nativeFrame p
  let V := Submission.Lib.K4PotentialStripAtlas.CoarsePlaneAssignments.nativeVelocity F l
  have hV : ‖V‖ ≤ 4 * κ := by
    apply (euclidean_norm_le_sum_abs V).trans
    simp only [Fin.sum_univ_two]
    change |(F.normTraj l).2 3| + |(F.normTraj l).2 4| ≤ 4 * κ
    linarith [hv.1, hv.2.1]
  have hvel : V = packetVelocity (((2 : ℝ) ^ T)⁻¹) p.frame p.velocity l :=
    Submission.Lib.K4PotentialStripAtlas.CoarsePlaneAssignments.nativeVelocity_eq_packetVelocity F l
  have hb : |inner ℝ V n - β| ≤ r := by rw [hvel]; exact hstrip
  have hinner : |inner ℝ V n| ≤ 4 * κ :=
    (abs_real_inner_le_norm V n).trans (by simpa only [hn, mul_one] using hV)
  calc
    |β| = |inner ℝ V n - (inner ℝ V n - β)| := by congr 1; ring
    _ ≤ |inner ℝ V n| + |inner ℝ V n - β| := abs_sub _ _
    _ ≤ _ := add_le_add hinner hb

theorem strip_offset_bound {W T M D : ℕ} {N κ depth r : ℝ}
    {B : Fin W → ℝ} {E : Fin W → Set Ev}
    (p : StripParent W T) (hp : p.Valid N M D κ depth B E) (hκ : 1 ≤ κ)
    {n : P2} {β : ℝ} (hn : ‖n‖ = 1) (hA : p.trajectories.Nonempty)
    (hstrip : ∀ l ∈ p.trajectories,
      packetVelocity (((2 : ℝ) ^ T)⁻¹) p.frame p.velocity l ∈ affineStrip n β r) :
    |β| ≤ 4 * κ + r := by
  obtain ⟨l, hl⟩ := hA
  exact strip_offset_bound_at_line p hp hκ hn l hl (hstrip l hl)


end Submission.Lib.K4PotentialAtlasUpgrade.CoherentStripAtlas
