-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/SlopeSelection.lean.
-- Original source attributions are retained below.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part32
import Submission.Lib.BR3AffineGain.SamplingCore.PointGrid

/-! Actual coarse slope representatives with normalized Frostman bounds. -/
namespace Submission.Obl.br3_rw_epsilon_gain.SlopeSelection

open Submission.Lib.BR3AffineGain.SamplingCore
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open scoped Classical

/-- A balanced scalar grid preserves every Frostman exponent between zero and one. -/
theorem balanced_representatives {δ β C K : ℝ} (hδ : 0 < δ)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (S : Finset ℝ) (hS : S.Nonempty) (hbal : Balanced S (scalarCell δ) K)
    (hcount : ∀ z R : ℝ, δ ≤ R →
      ((S.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ C * R ^ β * S.card) :
    ∃ Y ⊆ S, Y.Nonempty ∧ Set.InjOn (scalarCell δ) (↑Y : Set ℝ) ∧
      ∀ z R : ℝ, δ ≤ R →
        ((Y.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ 2 * K * C * R ^ β * Y.card := by
  classical
  have htrivial : ∀ z R : ℝ, δ ≤ R →
      ((S.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ (1 / δ) * R * S.card := by
    intro z R hR
    have hh : (1 : ℝ) ≤ (1 / δ) * R := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]
      simpa using hR
    calc
      _ ≤ (S.card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
      _ = 1 * (S.card : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)
  obtain ⟨rep, hrep, hinj, _, _, _⟩ :=
    balanced_cell_representatives S hS (scalarCell δ) hδ (le_refl δ)
      (show 0 ≤ 1 / δ by positivity) hK hbal
      (fun x _ y _ hxy => by
        simpa only [Real.dist_eq] using (scalarCell_close hδ hxy).le.trans (by linarith : δ ≤ 2 * δ))
      htrivial
  let Y := (S.image (scalarCell δ)).image rep
  have hYsub : Y ⊆ S := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
    exact (hrep c hc).1
  have hYne : Y.Nonempty := (hS.image _).image _
  have hYcard : Y.card = (S.image (scalarCell δ)).card :=
    Finset.card_image_of_injOn hinj
  have hcellinj : Set.InjOn (scalarCell δ) (↑Y : Set ℝ) := by
    intro x hx y hy heq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
    rw [(hrep c hc).2, (hrep d hd).2] at heq
    exact congrArg rep heq
  refine ⟨Y, hYsub, hYne, hcellinj, ?_⟩
  intro z R hR
  have hclose : ∀ x ∈ S, dist x (rep (scalarCell δ x)) ≤ δ := by
    intro x hx
    exact (scalarCell_close hδ (hrep _ (Finset.mem_image_of_mem _ hx)).2.symm).le
  have heq : Y.filter (fun y => dist y z ≤ R) =
      ((S.image (scalarCell δ)).filter (fun c => dist (rep c) z ≤ R)).image rep := by
    ext y
    simp only [Y, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, hh⟩
      exact ⟨c, ⟨hc, hh⟩, rfl⟩
    · rintro ⟨c, ⟨hc, hh⟩, rfl⟩
      exact ⟨⟨c, hc, rfl⟩, hh⟩
  rw [heq, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
  have hh := balanced_quantized_count S hS (scalarCell δ) id rep hK hbal hδ.le
    (by simpa only [id_eq] using hclose) (by simpa only [id_eq] using hcount) z R hR
  have hRp : 0 < R := hδ.trans_le hR
  have hpow : (R + δ) ^ β ≤ 2 * R ^ β := by
    calc
      _ ≤ (2 * R) ^ β := Real.rpow_le_rpow (by positivity) (by linarith) hβ
      _ = (2 : ℝ) ^ β * R ^ β := Real.mul_rpow (by norm_num) hRp.le
      _ ≤ 2 * R ^ β := mul_le_mul_of_nonneg_right
        (by simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ1)
        (Real.rpow_nonneg hRp.le _)
  calc
    _ ≤ K * (C * (R + δ) ^ β) * (S.image (scalarCell δ)).card := hh
    _ ≤ K * (C * (2 * R ^ β)) * (S.image (scalarCell δ)).card := by
      gcongr
    _ = 2 * K * C * R ^ β * Y.card := by rw [hYcard]; ring

/-- A single parity class of distinct scalar cells gives actual coarse separation. -/
theorem separated_parity {δ β C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (Y : Finset ℝ) (hY : Y.Nonempty) (hinj : Set.InjOn (scalarCell δ) (↑Y : Set ℝ))
    (hcount : ∀ z R : ℝ, δ ≤ R →
      ((Y.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ C * R ^ β * Y.card) :
    ∃ Q ⊆ Y, Q.Nonempty ∧
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ dist x y) ∧
      ∀ z R : ℝ, δ ≤ R →
        ((Q.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ 2 * C * R ^ β * Q.card := by
  classical
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod 2))
    (fun c => (Y.filter (fun x => slopeColor δ x = c)).card) Finset.univ_nonempty
  let Q := Y.filter (fun x => slopeColor δ x = c)
  have hcard : Y.card ≤ 2 * Q.card := by
    calc
      _ = ∑ c : ZMod 2, (Y.filter (fun x => slopeColor δ x = c)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _) 
      _ ≤ ∑ _c : ZMod 2, Q.card :=
        Finset.sum_le_sum (fun d hd => hc d hd)
      _ = _ := by simp
  have hQ : Q.Nonempty := by
    rw [← Finset.card_pos]
    have hp := hY.card_pos
    omega
  have hQsub : Q ⊆ Y := Finset.filter_subset _ _
  refine ⟨Q, hQsub, hQ, ?_, ?_⟩
  · intro x hx y hy hne
    have hcolor := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    simpa only [Real.dist_eq] using scalarCell_separated hδ hcolor
      (fun hxy => hne (hinj (hQsub hx) (hQsub hy) hxy))
  · intro z R hR
    have hRp : 0 < R := hδ.trans_le hR
    have hcardR : (Y.card : ℝ) ≤ 2 * Q.card := by exact_mod_cast hcard
    calc
      _ ≤ ((Y.filter (fun x => dist x z ≤ R)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hQsub))
      _ ≤ C * R ^ β * Y.card := hcount z R hR
      _ ≤ C * R ^ β * (2 * Q.card) :=
        mul_le_mul_of_nonneg_left hcardR (mul_nonneg hC (Real.rpow_nonneg hRp.le _))
      _ = _ := by ring

/-- At every coarse mesh a polynomially sized Frostman set has an actual
separated Frostman subset, with only an arbitrarily small fine-scale power loss. -/
theorem coarse_frostman_subset {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ δ β C : ℝ,
      0 < δ → 0 ≤ β → β ≤ 1 → 0 ≤ C → ∀ I : Finset ℝ,
      I.Nonempty → (I.card : ℝ) ≤ r ^ (-7 : ℝ) →
      (∀ z R : ℝ, δ ≤ R →
        ((I.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ C * R ^ β * I.card) →
      ∃ Q ⊆ I, Q.Nonempty ∧
        (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ dist x y) ∧
        ∀ z R : ℝ, δ ≤ R →
          ((Q.filter (fun x => dist x z ≤ R)).card : ℝ) ≤
            4 * C * r ^ (-(2 * ε)) * R ^ β * Q.card := by
  classical
  obtain ⟨r₀, hr₀, hr₀1, hreg⟩ := regularize_finite_partitions_power ε hε 1
  refine ⟨r₀, hr₀, hr₀1, ?_⟩
  intro r hr hsmall δ β C hδ hβ hβ1 hC I hI hIcard hcount
  obtain ⟨S, hsub, hS, hret, hbal⟩ := hreg r hr hsmall
    (I := Unit) (Y := fun _ => ℤ) (by simp) I hI hIcard (fun _ => scalarCell δ)
  let K := r ^ (-ε)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hIle : (I.card : ℝ) ≤ K * S.card := by
    have hmul := mul_le_mul_of_nonneg_left hret hK
    have he : K * r ^ ε = 1 := by
      dsimp [K]
      rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
    simpa only [← mul_assoc, he, one_mul] using hmul
  have hScount : ∀ z R : ℝ, δ ≤ R →
      ((S.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ (C * K) * R ^ β * S.card := by
    intro z R hR
    have hRp : 0 < R := hδ.trans_le hR
    calc
      _ ≤ ((I.filter (fun x => dist x z ≤ R)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hsub))
      _ ≤ C * R ^ β * I.card := hcount z R hR
      _ ≤ C * R ^ β * (K * S.card) :=
        mul_le_mul_of_nonneg_left hIle (mul_nonneg hC (Real.rpow_nonneg hRp.le _))
      _ = _ := by ring
  obtain ⟨Y, hYS, hY, hYinj, hYcount⟩ := balanced_representatives hδ hβ hβ1
    (mul_nonneg hC hK) hK S hS (hbal ()) hScount
  obtain ⟨Q, hQY, hQ, hsep, hQcount⟩ := separated_parity hδ (by positivity)
    Y hY hYinj hYcount
  refine ⟨Q, hQY.trans (hYS.trans hsub), hQ, hsep, ?_⟩
  intro z R hR
  have hh := hQcount z R hR
  have he : 2 * (2 * K * (C * K)) = 4 * C * r ^ (-(2 * ε)) := by
    have hK2 : K * K = r ^ (-(2 * ε)) := by
      dsimp [K]
      rw [← Real.rpow_add hr]
      congr 1
      ring
    calc _ = 4 * C * (K * K) := by ring
         _ = _ := by rw [hK2]
  rw [he] at hh
  exact hh

end Submission.Obl.br3_rw_epsilon_gain.SlopeSelection
