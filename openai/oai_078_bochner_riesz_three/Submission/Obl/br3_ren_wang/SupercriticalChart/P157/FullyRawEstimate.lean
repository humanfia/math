-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/FullyRawEstimate.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.RawEstimate
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.FiberSampling

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/FullyRawEstimate.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

/-- The original finite incidence configuration with both separation
conditions omitted. All spatial and pencil Frostman laws remain explicit. -/
structure FullyRawConfiguration (δ η s d : ℝ)
    (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane) : Prop where
  nonempty : P.Nonempty
  point_box : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1
  point_nc : ∀ (z : Plane) (R : ℝ), δ ≤ R → R ≤ 1 →
    ((P.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ δ ^ (-η) * R ^ d * P.card
  mass_pos : 0 < m
  fiber : ∀ x ∈ P, (T x).card = m ∧
    (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
    (∀ (z : Plane) (R : ℝ), δ ≤ R → R ≤ 1 →
      (((T x).filter (fun l => dist l z ≤ R)).card : ℝ) ≤
        δ ^ (-η) * R ^ s * (T x).card) ∧
    (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ δ)

/-- R extends to configurations with no separation of either population.
The global sample preserves the original union-to-pencil ratio. Polynomial
population bounds may use arbitrary fixed powers of the new mesh. -/
theorem RwEstimate.on_fully_raw {s d b : ℝ} (hR : RwEstimate s d b)
    (hs : 0 < s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (A B : ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ δ : ℝ, 0 < δ → δ < D → δ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        FullyRawConfiguration δ η s d P m T →
        (P.card : ℝ) ≤ δ ^ (-A) → ((P.biUnion T).card : ℝ) ≤ δ ^ (-B) →
        c * δ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  obtain ⟨ηR, DR, c, hηR, hDR, hc, hbound⟩ :=
    hR.on_raw hd hd2 (show 0 < α / 2 by positivity)
  let h := min ηR α / 8
  let η := h / 2
  have hh : 0 < h := div_pos (lt_min hηR hα) (by norm_num)
  have hη : 0 < η := by dsimp [η]; positivity
  have hhR : h ≤ ηR / 8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hhα : h ≤ α / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hηRle : η ≤ ηR := by dsimp [η]; linarith
  have hmargin : 0 < ηR - η - 2 * h := by dsimp [η]; linarith
  have houtput : α / 2 + η + h ≤ α := by dsimp [η]; linarith
  obtain ⟨DS, hDS, hsample⟩ := sample_polynomial_frostman_families hs hs2 hh A B
  obtain ⟨D64, hD64, hsmall⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    hmargin (show (0 : ℝ) < 64 by norm_num)
  refine ⟨η, min DR (min DS D64), c / 128, hη,
    lt_min hDR (lt_min hDS hD64), by positivity, ?_⟩
  intro δ hδ hδD hδ1 P m T cfg hPcap hUcap
  have hδR : δ < DR := hδD.trans_le (min_le_left _ _)
  have hδS : δ < DS := hδD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ64 : δ < D64 := hδD.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hfactor : 64 * δ ^ (-η - 2 * h) ≤ δ ^ (-ηR) := by
    calc
      _ = (64 * δ ^ (ηR - η - 2 * h)) * δ ^ (-ηR) := by
        rw [mul_assoc, ← Real.rpow_add hδ]; congr 1; congr 1; ring
      _ ≤ 1 * δ ^ (-ηR) := mul_le_mul_of_nonneg_right (hsmall δ hδ hδ64) (by positivity)
      _ = _ := one_mul _
  obtain ⟨W, hWU, hWsize, hWlow, hWcounts⟩ := hsample δ η hδ hδS hδ1 hη.le
    (by dsimp [η]; rfl) P m T cfg.nonempty cfg.mass_pos hPcap hUcap
    (fun x hx => (cfg.fiber x hx).1) (fun x hx => (cfg.fiber x hx).2.2.1)
  obtain ⟨m', S, hm', hMlow, hS⟩ :=
    separate_sampled_families hδ hδ1.le hh.le P T W hWlow hWcounts
  have hcfg : RawConfiguration δ ηR s d P m' S := by
    refine ⟨cfg.nonempty, cfg.point_box, ?_, hm', ?_⟩
    · intro z R hδR hR1
      have hηpow : δ ^ (-η) ≤ δ ^ (-ηR) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (neg_le_neg hηRle)
      exact (cfg.point_nc z R hδR hR1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hηpow
          (Real.rpow_nonneg (hδ.le.trans hδR) _)) (Nat.cast_nonneg _))
    · intro x hx
      obtain ⟨hsub, hcard, hsep, hnc⟩ := hS x hx
      obtain ⟨_, hbox, _, hinc⟩ := cfg.fiber x hx
      refine ⟨hcard, fun l hl => hbox l (Finset.mem_inter.mp (hsub hl)).2,
        hsep, ?_, fun l hl => hinc l (Finset.mem_inter.mp (hsub hl)).2⟩
      intro z R hδR hR1
      exact (hnc z R hδR hR1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hfactor
          (Real.rpow_nonneg (hδ.le.trans hδR) _)) (Nat.cast_nonneg _))
  have hSU : P.biUnion S ⊆ W := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    exact (Finset.mem_inter.mp ((hS x hx).1 hl)).1
  have hratio : c * δ ^ (-b + α / 2) * m' ≤
      (4 * δ ^ (-s) / m) * (P.biUnion T).card :=
    (hbound δ hδ hδR hδ1 P m' S hcfg).trans
      ((Nat.cast_le.mpr (Finset.card_le_card hSU)).trans hWsize)
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr cfg.mass_pos
  have hp : δ ^ s * δ ^ (-s) = 1 := by
    rw [← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero]
  have hp' : δ ^ s * δ ^ (-b + α / 2) * δ ^ (η + h - s) =
      δ ^ (-b + α / 2 + η + h) := by
    rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; congr 1; ring
  calc
    (c / 128) * δ ^ (-b + α) * m ≤ (c / 128) * δ ^ (-b + α / 2 + η + h) * m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)) (by positivity))
          (Nat.cast_nonneg _)
    _ = ((m : ℝ) * δ ^ s / 4) *
        (c * δ ^ (-b + α / 2) * (δ ^ (η + h - s) / 32)) := by
      rw [← hp']; ring
    _ ≤ ((m : ℝ) * δ ^ s / 4) * (c * δ ^ (-b + α / 2) * m') :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hMlow (by positivity)) (by positivity)
    _ ≤ ((m : ℝ) * δ ^ s / 4) *
        ((4 * δ ^ (-s) / m) * (P.biUnion T).card) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = (δ ^ s * δ ^ (-s)) * (P.biUnion T).card := by field_simp
    _ = ((P.biUnion T).card : ℝ) := by rw [hp, one_mul]

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
