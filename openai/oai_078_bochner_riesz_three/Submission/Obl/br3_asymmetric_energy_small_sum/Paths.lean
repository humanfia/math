import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part6
import Submission.Lib.BR3IntegerEnergy.Popular

open scoped Pointwise BigOperators

namespace Submission.Obl.br3_asymmetric_energy_small_sum

open Finset
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

/-- Count integer sum values by their disjoint families of three-edge paths. -/
theorem sumset_card_mul_paths_le (X B : Finset ℤ) (G : Finset (ℤ × ℤ))
    (A C : Finset ℤ) (P : ℝ)
    (hpaths : ∀ a ∈ A, ∀ c ∈ C, P ≤ ((pathSet X B G a c).card : ℝ)) :
    ((A + C).card : ℝ) * P ≤ ((G.image (fun p => p.1 + p.2)).card : ℝ) ^ 3 := by
  classical
  let S := G.image (fun p => p.1 + p.2)
  have hrep : ∀ z ∈ A + C, ∃ p : ℤ × ℤ, p ∈ A ×ˢ C ∧ p.1 + p.2 = z := by
    intro z hz
    obtain ⟨a, ha, c, hc, he⟩ := mem_add.mp hz
    exact ⟨(a,c), mem_product.mpr ⟨ha,hc⟩, he⟩
  let rep : ℤ → ℤ × ℤ := fun z => if hz : z ∈ A + C then (hrep z hz).choose else (0,0)
  have hrep_mem (z : ℤ) (hz : z ∈ A + C) : rep z ∈ A ×ˢ C ∧ (rep z).1 + (rep z).2 = z := by
    simp only [rep, dite_eq_left hz]
    exact (hrep z hz).choose_spec
  let T := (A + C).sigma fun z => pathSet X B G (rep z).1 (rep z).2
  let f : (Σ _z : ℤ, ℤ × ℤ) → ℤ × (ℤ × ℤ) := fun v =>
    ((rep v.1).1 + v.2.2, v.2.1 + v.2.2, v.2.1 + (rep v.1).2)
  have hf (v : Σ _z : ℤ, ℤ × ℤ) (hv : v ∈ T) : f v ∈ S ×ˢ (S ×ˢ S) := by
    obtain ⟨hz, hp⟩ := mem_sigma.mp hv
    obtain ⟨_, h₁, h₂, h₃⟩ := mem_filter.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ h₁,
      mem_product.mpr ⟨mem_image_of_mem _ h₂, mem_image_of_mem _ h₃⟩⟩
  have hi : Set.InjOn f (T : Set (Σ _z : ℤ, ℤ × ℤ)) := by
    intro v hv w hw he
    have hvz := (hrep_mem v.1 (mem_sigma.mp hv).1).2
    have hwz := (hrep_mem w.1 (mem_sigma.mp hw).1).2
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg (fun p : ℤ × (ℤ × ℤ) => p.2.1) he
    have he₃ := congrArg (fun p : ℤ × (ℤ × ℤ) => p.2.2) he
    dsimp [f] at he₁ he₂ he₃
    have hzw : v.1 = w.1 := by omega
    apply Sigma.ext hzw
    have hr : rep v.1 = rep w.1 := congrArg rep hzw
    have hq₁ : v.2.1 = w.2.1 := by rw [hr] at he₃; omega
    have hq₂ : v.2.2 = w.2.2 := by omega
    simpa using Prod.ext hq₁ hq₂
  have hcard : (T.card : ℝ) ≤ (S.card : ℝ) ^ 3 := by
    have hc := card_le_card_of_injOn f hf hi
    rw [card_product, card_product] at hc
    exact_mod_cast (show T.card ≤ S.card ^ 3 by nlinarith [hc])
  calc
    ((A + C).card : ℝ) * P = ∑ z ∈ A + C, P := by simp
    _ ≤ ∑ z ∈ A + C, ((pathSet X B G (rep z).1 (rep z).2).card : ℝ) := by
      apply sum_le_sum
      intro z hz
      have hm := mem_product.mp (hrep_mem z hz).1
      exact hpaths _ hm.1 _ hm.2
    _ = (T.card : ℝ) := by simp [T]
    _ ≤ _ := hcard

/-- The ordinary graph BSG extraction, keeping the cardinality ratio explicit. -/
theorem graph_small_sum (X B : Finset ℤ) (G : Finset (ℤ × ℤ))
    (hG : G ⊆ X ×ˢ B) (hX : X.Nonempty) (hB : B.Nonempty)
    {α : ℝ} (hα : 0 < α)
    (hdense : α * (X.card : ℝ) * B.card ≤ (G.card : ℝ)) :
    ∃ A C : Finset ℤ, A ⊆ X ∧ C ⊆ B ∧ A.Nonempty ∧ C.Nonempty ∧
      α * (X.card : ℝ) / 6 ≤ A.card ∧ α * (B.card : ℝ) / 4 ≤ C.card ∧
      ((A + C).card : ℝ) * (α ^ 5 * X.card * B.card / 3072) ≤
        ((G.image (fun p => p.1 + p.2)).card : ℝ) ^ 3 := by
  obtain ⟨A, hAX, C, hCB, hAc, hCc, hp⟩ := bsg_path_lemma X B G hG hX hB hα hdense
  have hAp : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hAc
  have hCp : (0 : ℝ) < C.card := lt_of_lt_of_le (by positivity) hCc
  refine ⟨A, C, hAX, hCB, card_pos.mp (by exact_mod_cast hAp),
    card_pos.mp (by exact_mod_cast hCp), hAc, hCc, ?_⟩
  exact sumset_card_mul_paths_le X B G A C _ hp

/-- Ordinary BSG in the energy normalization, with its explicit size-ratio loss. -/
theorem energy_small_sum_ratio (X B : Finset ℤ) (hX : X.Nonempty) (hB : B.Nonempty)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hE : ρ * X.card * (B.card : ℝ) ^ 2 ≤ (X.addEnergy B : ℝ)) :
    ∃ A C : Finset ℤ, A ⊆ X ∧ C ⊆ B ∧ A.Nonempty ∧ C.Nonempty ∧
      ρ * (X.card : ℝ) / 12 ≤ A.card ∧ ρ * (B.card : ℝ) / 8 ≤ C.card ∧
      ρ ^ 9 * ((A + C).card : ℝ) * B.card ≤ 9437184 * X.card * A.card := by
  obtain ⟨G, hG, _, hdense, hsum⟩ :=
    Submission.Lib.BR3IntegerEnergy.dense_graph_of_energy X B hX hB ρ hρ hE
  obtain ⟨A, C, hAX, hCB, hA, hC, hAc, hCc, hp⟩ :=
    graph_small_sum X B G hG hX hB (by positivity : 0 < ρ / 2) hdense
  refine ⟨A, C, hAX, hCB, hA, hC, by linarith, by linarith, ?_⟩
  have hx : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have h₁ : ((A + C).card : ℝ) * ((ρ / 2) ^ 8 * X.card * B.card / 3072) ≤
      (X.card : ℝ) ^ 3 := by
    calc
      _ = (ρ / 2) ^ 3 * (((A + C).card : ℝ) *
          ((ρ / 2) ^ 5 * X.card * B.card / 3072)) := by ring
      _ ≤ (ρ / 2) ^ 3 * ((G.image (fun p => p.1 + p.2)).card : ℝ) ^ 3 := by
        gcongr
      _ = ((ρ / 2) * ((G.image (fun p => p.1 + p.2)).card : ℝ)) ^ 3 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hsum 3
  have h₂ : ρ ^ 8 * ((A + C).card : ℝ) * B.card ≤ 786432 * (X.card : ℝ) ^ 2 := by
    apply (mul_le_mul_iff_right₀ hx).mp
    nlinarith [h₁]
  have h₃ := mul_le_mul_of_nonneg_left h₂ hρ.le
  have h₄ : 786432 * ρ * (X.card : ℝ) ^ 2 ≤ 9437184 * X.card * A.card := by
    nlinarith [mul_le_mul_of_nonneg_left hAc hx.le]
  calc
    _ = ρ * (ρ ^ 8 * ((A + C).card : ℝ) * B.card) := by ring
    _ ≤ ρ * (786432 * (X.card : ℝ) ^ 2) := h₃
    _ ≤ _ := by linarith

end Submission.Obl.br3_asymmetric_energy_small_sum
