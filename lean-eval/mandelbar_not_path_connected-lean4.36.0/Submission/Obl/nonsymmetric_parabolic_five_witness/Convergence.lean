import Submission.Port.RealIrreducible
import Submission.Obl.nonsymmetric_parabolic_five_witness.Bounds
import Submission.Obl.nonsymmetric_parabolic_five_witness.Petal

open Function Filter
open LeanEval.ComplexAnalysis
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.nonsymmetric_parabolic_five_witness

lemma normalized_return_bound {F : ℂ → ℂ} {z b : ℂ}
    (hb : 750 ≤ ‖b‖)
    (hF : ∀ w : ℂ, ‖w‖ ≤ 1 / 10000 →
      ‖F (z + w) - z - w - b * w ^ 2‖ ≤ 500000 * ‖w‖ ^ 3) :
    ∀ t : ℂ, ‖t‖ ≤ 1 / 20 →
      ‖b * (F (z + t / b) - z) - t - t ^ 2‖ ≤ ‖t‖ ^ 3 := by
  have hbp : 0 < ‖b‖ := by linarith
  have hbn : b ≠ 0 := norm_pos_iff.mp hbp
  intro t ht
  have hr : ‖t / b‖ ≤ 1 / 10000 := by
    rw [norm_div]
    apply (div_le_iff₀ hbp).mpr
    linarith
  have he := hF (t / b) hr
  have hid : b * (F (z + t / b) - z) - t - t ^ 2 =
      b * (F (z + t / b) - z - t / b - b * (t / b) ^ 2) := by
    field_simp
    <;> ring
  rw [hid, norm_mul]
  calc
    _ ≤ ‖b‖ * (500000 * ‖t / b‖ ^ 3) := mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ = (500000 / ‖b‖ ^ 2) * ‖t‖ ^ 3 := by rw [norm_div]; field_simp <;> ring
    _ ≤ 1 * ‖t‖ ^ 3 := by
      gcongr
      apply (div_le_one (sq_pos_of_pos hbp)).mpr
      nlinarith
    _ = ‖t‖ ^ 3 := one_mul _

/-- Convergence from one explicitly verified point in a simple parabolic petal. -/
theorem return_petal_convergence {F : ℂ → ℂ} {z b w : ℂ}
    (hb : 750 ≤ ‖b‖)
    (hF : ∀ v : ℂ, ‖v‖ ≤ 1 / 10000 →
      ‖F (z + v) - z - v - b * v ^ 2‖ ≤ 500000 * ‖v‖ ^ 3)
    (hw : ‖b * (w - z) + 1 / 28‖ ≤ 1 / 1000) :
    Tendsto (fun n : ℕ => F^[n] w) atTop (𝓝 z) ∧
      Injective (fun n : ℕ => F^[n] w) := by
  let H : ℂ → ℂ := fun t => b * (F (z + t / b) - z)
  let L : ℂ → ℂ := fun v => b * (v - z)
  have hbn : b ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖b‖)
  have hs : Semiconj L F H := by
    intro v
    dsimp [H, L]
    congr 2
    field_simp
    <;> ring
  obtain ⟨hn, hr⟩ := disk_mem_petal hw
  obtain ⟨ht, hi⟩ := petal_convergence (normalized_return_bound hb hF) hn hr
  change Tendsto (fun n : ℕ => H^[n] (L w)) atTop (𝓝 0) at ht
  change Injective (fun n : ℕ => H^[n] (L w)) at hi
  have he : ∀ n : ℕ, L (F^[n] w) = H^[n] (L w) := fun n => hs.iterate_right n w
  have hm : Continuous (fun t : ℂ => z + t / b) :=
    continuous_const.add (continuous_id.div_const b)
  have ht' := (hm.tendsto 0).comp ht
  refine ⟨?_, ?_⟩
  · have hseq : (fun n : ℕ => z + H^[n] (L w) / b) = (fun n => F^[n] w) := by
      funext n
      rw [← he]
      dsimp [L]
      field_simp
      <;> ring
    change Tendsto (fun n : ℕ => z + H^[n] (L w) / b) atTop (𝓝 (z + 0 / b)) at ht'
    rw [hseq, zero_div, add_zero] at ht'
    exact ht'
  · intro m n hmn
    apply hi
    change H^[m] (L w) = H^[n] (L w)
    rw [← he, ← he]
    exact congrArg L hmn

/-- Even and odd return subsequences determine the full return sequence. -/
lemma tendsto_five_of_ten {c z : ℂ} (hz : (Tantibar c)^[5] z = z)
    (h : Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] c) atTop (𝓝 z)) :
    Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z) := by
  have hcont : Continuous ((Tantibar c)^[5]) := by
    apply Continuous.iterate
    exact (Complex.continuous_conj.pow 2).add continuous_const
  have hodd := (hcont.tendsto z).comp h
  rw [hz] at hodd
  apply Filter.tendsto_atTop'.mpr
  intro S hS
  obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop'.mp h S hS
  obtain ⟨N₁, hN₁⟩ := Filter.tendsto_atTop'.mp hodd S hS
  refine ⟨2 * max N₀ N₁, ?_⟩
  intro n hn
  have hn₀ : N₀ ≤ n / 2 := by omega
  have hn₁ : N₁ ≤ n / 2 := by omega
  have hnmod := Nat.mod_lt n (by norm_num : 0 < 2)
  by_cases he : n % 2 = 0
  · have heq : 5 * n = 10 * (n / 2) := by omega
    rw [heq]
    exact hN₀ _ hn₀
  · have heq : 5 * n = 5 + 10 * (n / 2) := by omega
    rw [heq, Function.iterate_add_apply]
    exact hN₁ _ hn₁

lemma injective_orbit_of_sparse {α : Type*} (f : α → α) (a : α)
    (hs : Injective (fun n : ℕ => f^[10 * n + 251] a)) :
    Injective (fun n : ℕ => f^[n] a) := by
  intro n m hnm
  wlog hle : n ≤ m generalizing n m
  · exact (this hnm.symm (by omega)).symm
  have hp : IsFixedPt (f^[m - n]) (f^[n] a) := by
    change f^[m - n] (f^[n] a) = f^[n] a
    rw [← iterate_add_apply, Nat.sub_add_cancel hle]
    exact hnm.symm
  have h10 := hp.iterate 10
  change (f^[m - n])^[10] (f^[n] a) = f^[n] a at h10
  rw [← iterate_mul, ← iterate_add_apply] at h10
  have hh := congrArg (f^[9 * n + 251]) h10
  simp only [← iterate_add_apply] at hh
  rw [show 9 * n + 251 + ((m - n) * 10 + n) = 10 * m + 251 by omega,
    show 9 * n + 251 + n = 10 * n + 251 by omega] at hh
  exact (hs hh).symm

lemma critical_tail_eq (c : ℂ) (n : ℕ) :
    ((Tantibar c)^[10])^[n] ((Tantibar c)^[250] c) =
      (Tantibar c)^[10 * n + 251] 0 := by
  rw [← iterate_mul, ← iterate_add_apply]
  have hc : Tantibar c 0 = c := by simp [Tantibar]
  calc
    (Tantibar c)^[10 * n + 250] c =
        (Tantibar c)^[10 * n + 250] (Tantibar c 0) := congrArg _ hc.symm
    _ = (Tantibar c)^[10 * n + 251] 0 := by
      rw [← iterate_succ_apply]

end Submission.Obl.nonsymmetric_parabolic_five_witness
