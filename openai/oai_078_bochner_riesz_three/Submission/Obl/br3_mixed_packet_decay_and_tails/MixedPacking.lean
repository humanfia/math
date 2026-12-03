/- Adapted from this LOT tree, o083 session x0307, commit 82e536d,
   Submission/Obl/br3_intermediate_packet_decomposition/MixedPacking.lean. Original attributions are retained below. -/
import Mathlib
import Submission.Obl.br3_restricted_root_packet_bounds.Packing
import Submission.Obl.br3_restricted_root_packet_bounds.Decay

/-!
Packing after characteristic transport, with the velocity and test scales
kept separate. The factor `(rho/s)^2` cancels the square of the normalized
mixed Gram entry.
-/

open Finset
open scoped BigOperators

namespace Submission.Obl.br3_mixed_packet_decay_and_tails.MixedPacking

open Submission.Obl.br3_restricted_root_packet_bounds

abbrev E := EuclideanSpace ℝ (Fin 2)

theorem separation_after_shear {s δ : ℝ} {v v' x x' : E}
    (hδ : |δ| ≤ 1) (h : s ≤ ‖v - v'‖ ∨ s ≤ ‖x - x'‖) :
    s / 2 ≤ ‖v - v'‖ ∨ s / 2 ≤ ‖(x + δ • v) - (x' + δ • v')‖ := by
  by_cases hv : s / 2 ≤ ‖v - v'‖
  · exact Or.inl hv
  · right
    have hv' : ‖v - v'‖ < s / 2 := lt_of_not_ge hv
    have hx : s ≤ ‖x - x'‖ := h.resolve_left (by linarith [norm_nonneg (v - v')])
    have heq : x - x' = (x + δ • v - (x' + δ • v')) - δ • (v - v') := by module
    have hn : ‖x - x'‖ ≤ ‖x + δ • v - (x' + δ • v')‖ + ‖v - v'‖ := by
      calc
        _ ≤ ‖x + δ • v - (x' + δ • v')‖ + ‖δ • (v - v')‖ := by
          conv_lhs => rw [heq]
          exact norm_sub_le _ _
        _ ≤ _ := by
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
          simpa using mul_le_mul_of_nonneg_right hδ (norm_nonneg (v - v'))
    linarith

/-- The quadratic transported-position count for one separated colour. -/
theorem transported_quadratic_count {ι : Type*} (F : Finset ι) (V X : ι → E)
    {s rho K δ : ℝ} (hs : 0 < s) (hsrho : s ≤ rho) (hK : 0 ≤ K) (hδ : |δ| ≤ 1)
    (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖)
    (W Y : E) (hV : ∀ i ∈ F, ‖V i - W‖ ≤ K * rho) :
    ∀ r : ℝ, 1 ≤ r →
      ((F.filter (fun i => ‖Y - X i - δ • V i‖ / s ≤ r)).card : ℝ) ≤
        (400 * (16 * K + 2) ^ 2 * (rho / s) ^ 2) * r ^ 2 := by
  classical
  intro r hr
  let A : ι → E := fun i => X i + δ • V i
  have hhalf : 0 < s / 2 := by linarith
  have hratio : 1 ≤ rho / s := (one_le_div hs).mpr hsrho
  have hsep' : ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      s / 2 ≤ ‖V i - V j‖ ∨ s / 2 ≤ ‖A i - A j‖ := by
    intro i hi j hj hij
    exact separation_after_shear hδ (hsep i hi j hj hij)
  have hvel : ∀ i ∈ F, ‖V i - W‖ ≤ (2 * K * (rho / s)) * (s / 2) := by
    intro i hi
    convert hV i hi using 1 <;> field_simp <;> ring
  have hc := quadratic_count_of_scaled_phase_space_separation F V A hhalf
    (by positivity : 0 ≤ 2 * K * (rho / s)) hsep' W Y hvel
    (2 * r) (by linarith)
  have hsubset : F.filter (fun i => ‖Y - X i - δ • V i‖ / s ≤ r) ⊆
      F.filter (fun i => ‖A i - Y‖ / (s / 2) ≤ 2 * r) := by
    intro i hi
    obtain ⟨hi, hd⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi, ?_⟩
    have heq : ‖A i - Y‖ = ‖Y - X i - δ • V i‖ := by
      rw [norm_sub_rev]
      congr 1
      dsimp [A]
      abel
    rw [heq]
    apply (div_le_iff₀ hhalf).mpr
    have hd' := (div_le_iff₀ hs).mp hd
    nlinarith
  apply (Nat.cast_le.mpr (card_le_card hsubset)).trans (hc.trans ?_)
  have hb : 8 * (2 * K * (rho / s)) + 2 ≤ (16 * K + 2) * (rho / s) := by
    nlinarith
  have hb0 : 0 ≤ 8 * (2 * K * (rho / s)) + 2 := by positivity
  have hb2 := sq_le_sq₀ hb0 (by positivity : 0 ≤ (16 * K + 2) * (rho / s))
  have hb2' := hb2.mpr hb
  nlinarith [mul_le_mul_of_nonneg_right hb2' (sq_nonneg r)]

/-- A fixed separation colouring only multiplies the count by its size. -/
theorem coloured_transported_quadratic_count {ι : Type*} {J : ℕ}
    (F : Finset ι) (V X : ι → E) (col : ι → Fin J)
    {s rho K δ : ℝ} (hs : 0 < s) (hsrho : s ≤ rho) (hK : 0 ≤ K) (hδ : |δ| ≤ 1)
    (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → col i = col j →
      s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖)
    (W Y : E) (hV : ∀ i ∈ F, ‖V i - W‖ ≤ K * rho) :
    ∀ r : ℝ, 1 ≤ r →
      ((F.filter (fun i => ‖Y - X i - δ • V i‖ / s ≤ r)).card : ℝ) ≤
        (J * (400 * (16 * K + 2) ^ 2 * (rho / s) ^ 2)) * r ^ 2 := by
  classical
  intro r hr
  let S := F.filter (fun i => ‖Y - X i - δ • V i‖ / s ≤ r)
  have hcard : (S.card : ℝ) = ∑ j : Fin J, ((S.filter (fun i => col i = j)).card : ℝ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise (f := col) (s := S) (t := univ)
      (fun _ _ => mem_univ _))
  change (S.card : ℝ) ≤ _
  rw [hcard]
  calc
    _ ≤ ∑ j : Fin J, (400 * (16 * K + 2) ^ 2 * (rho / s) ^ 2) * r ^ 2 := by
      apply sum_le_sum
      intro j hj
      have hsF : ∀ i ∈ F.filter (fun i => col i = j),
          ∀ l ∈ F.filter (fun i => col i = j), i ≠ l →
          s ≤ ‖V i - V l‖ ∨ s ≤ ‖X i - X l‖ := by
        intro i hi l hl hil
        exact hsep i (mem_filter.mp hi).1 l (mem_filter.mp hl).1 hil
          ((mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm)
      have hb := transported_quadratic_count (F.filter (fun i => col i = j)) V X
        hs hsrho hK hδ hsF W Y (fun i hi => hV i (mem_filter.mp hi).1) r hr
      simpa only [S, filter_filter, and_comm] using hb
    _ = _ := by simp [mul_assoc]

end Submission.Obl.br3_mixed_packet_decay_and_tails.MixedPacking
