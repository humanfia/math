import Submission.Obl.br3_abc_own_frostman.CommonRows

namespace Submission.Obl.br3_abc_own_frostman

open Submission.Obl.br3_bourgain_subset_projection
open Submission.Obl.br3_bourgain_subset_projection.SP
open Submission.Obl.br3_bourgain_subset_projection.Counting

/-- The conclusion of the frozen theorem, with its three exponents fixed. -/
def GeneralABCAt (a b g : ℝ) : Prop :=
  ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧
    ∀ δ : ℝ, 0 < δ → δ < D → ∀ A B C : Finset ℝ,
      A.Nonempty → B.Nonempty → C.Nonempty →
      (∀ U ∈ ({A, B, C} : Finset (Finset ℝ)),
        (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x - y|)) →
      (A.card : ℝ) ≤ δ ^ (-a) → δ ^ (-b) ≤ (B.card : ℝ) →
      (B.card : ℝ) ≤ δ ^ (-b - h) →
      (∀ z r : ℝ, δ ≤ r → r ≤ 1 →
        ((B.filter (fun y => |y - z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ b * B.card) →
      (∀ z r : ℝ, δ ≤ r → r ≤ 1 →
        ((C.filter (fun y => |y - z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ g * C.card) →
      ∃ c ∈ C, ∀ H : Finset (ℝ × ℝ), H ⊆ A.product B →
        δ ^ e * A.card * B.card ≤ (H.card : ℝ) →
        δ ^ (-e) * A.card ≤
          ((H.image (fun p => ⌊(p.1 + c * p.2) / δ⌋)).card : ℝ)

/-- The ABC input with an additional normalized b-Frostman bound on A. -/
def RegularABCAt (a b g : ℝ) : Prop :=
  ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧
    ∀ δ : ℝ, 0 < δ → δ < D → ∀ A B C : Finset ℝ,
      A.Nonempty → B.Nonempty → C.Nonempty →
      (∀ U ∈ ({A, B, C} : Finset (Finset ℝ)),
        (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x - y|)) →
      (A.card : ℝ) ≤ δ ^ (-a) → δ ^ (-b) ≤ (B.card : ℝ) →
      (B.card : ℝ) ≤ δ ^ (-b - h) →
      (∀ z r : ℝ, δ ≤ r → r ≤ 1 →
        ((A.filter (fun y => |y - z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ b * A.card) →
      (∀ z r : ℝ, δ ≤ r → r ≤ 1 →
        ((B.filter (fun y => |y - z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ b * B.card) →
      (∀ z r : ℝ, δ ≤ r → r ≤ 1 →
        ((C.filter (fun y => |y - z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ g * C.card) →
      ∃ c ∈ C, ∀ H : Finset (ℝ × ℝ), H ⊆ A.product B →
        δ ^ e * A.card * B.card ≤ (H.card : ℝ) →
        δ ^ (-e) * A.card ≤
          ((H.image (fun p => ⌊(p.1 + c * p.2) / δ⌋)).card : ℝ)

/-- Quantitative dense-graph reduction to the case where both coordinates are
b-Frostman. No comparability of the coordinate cardinalities is assumed. -/
theorem general_abc_of_regular {a b g : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hg : 0 < g)
    (hregular : RegularABCAt a b g) : GeneralABCAt a b g := by
  classical
  obtain ⟨η, h₀, D₀, hη, hh₀, hD₀, hexpand⟩ := hregular
  let s := min (h₀ / 100) (1 / 100)
  let e := min (η / 100) (min (h₀ / 100) (min (s * g / 100) (1 / 100)))
  have hs : 0 < s := by dsimp [s]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  have hs₀ : 100 * s ≤ h₀ := by dsimp [s]; linarith [min_le_left (h₀ / 100) (1 / 100 : ℝ)]
  have hs1 : 100 * s ≤ 1 := by dsimp [s]; linarith [min_le_right (h₀ / 100) (1 / 100 : ℝ)]
  have heη : 100 * e ≤ η := by dsimp [e]; linarith [min_le_left (η / 100) (min (h₀ / 100) (min (s * g / 100) (1 / 100)))]
  have he₀ : 100 * e ≤ h₀ := by
    have h := (min_le_right (η / 100) (min (h₀ / 100) (min (s * g / 100) (1 / 100)))).trans (min_le_left _ _)
    dsimp only [e]
    linarith
  have hegs : 100 * e ≤ s * g := by
    have h := (min_le_right (η / 100) (min (h₀ / 100) (min (s * g / 100) (1 / 100)))).trans
      ((min_le_right _ _).trans (min_le_left _ _))
    dsimp only [e]
    linarith
  obtain ⟨d, hd, hd1, hconstants⟩ := exists_power_bound 48 he
  refine ⟨e, e, min D₀ (min d (1 / 2)), he, he,
    lt_min hD₀ (lt_min hd (by norm_num)), ?_⟩
  intro δ hδ hδD A B C hA hB hC hABC hAc hBlo hBhi hBF hCF
  have hδ₀ : δ < D₀ := hδD.trans_le (min_le_left _ _)
  have hδd : δ ≤ d := hδD.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδhalf : δ < 1 / 2 := hδD.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hδlt : δ < 1 := by linarith
  have hδ1 : δ ≤ 1 := hδlt.le
  have hconst : 48 ≤ δ ^ (-e) := hconstants δ hδ hδd
  have h2 : (2 : ℝ) ≤ δ ^ (-e) := (by norm_num : (2 : ℝ) ≤ 48).trans hconst
  have h16 : (16 : ℝ) ≤ δ ^ (-e) := (by norm_num : (16 : ℝ) ≤ 48).trans hconst
  have herror : δ ^ (-e) ≤ δ ^ (-h₀) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hBFull := frostman_of_interval_bound B hδ hδ1 he.le hb hBF
  have hCFull := frostman_of_interval_bound C hδ hδ1 he.le hg.le hCF
  have hδq : δ ≤ δ ^ s := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : s ≤ 1)
  have htrim : δ ^ (-e) * (δ ^ s) ^ g ≤ 1 / 2 := by
    have hh := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hδ.le e)
    have hid : δ ^ (-e) * δ ^ e = 1 := by rw [← Real.rpow_add hδ]; simp
    rw [hid] at hh
    calc
      _ = δ ^ (s * g - e) := by
        rw [← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
        congr 1
        ring
      _ ≤ δ ^ e := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      _ ≤ 1 / 2 := by linarith
  obtain ⟨C₀, hC₀C, hC₀, hC₀low, hCC₀, _⟩ := hCFull.trim_zero hδ
    (Real.rpow_nonneg hδ.le _) hδq hC
    (fun c hc => (hABC C (by simp)).1 c hc |>.1) htrim
  by_contra hgood
  push Not at hgood
  have hbad : ∀ c ∈ C₀, ∃ H : Finset (ℝ × ℝ), H ⊆ A.product B ∧
      δ ^ e * A.card * B.card ≤ (H.card : ℝ) ∧
      ((H.image (fun p => ⌊(p.1 + c * p.2) / δ⌋)).card : ℝ) ≤ δ ^ (-e) * A.card := by
    intro c hc
    obtain ⟨H, hH, hHlarge, hHsmall⟩ := hgood c (hC₀C hc)
    exact ⟨H, hH, hHlarge, hHsmall.le⟩
  have hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ dist x y := by
    simpa only [Real.dist_eq] using (hABC A (by simp)).2
  obtain ⟨X, S, hXA, hX, hXsize, hXF, hSC₀, hS, hSsize, hbadS⟩ :=
    common_frostman_rows hδ (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hδ.le _)
      hb hb1 (Real.rpow_pos_of_pos hδ s) (Real.rpow_pos_of_pos hδ e) A B C₀ hA hB hC₀
      (fun c hc => ⟨hC₀low c hc, (hABC C (by simp)).1 c (hC₀C hc) |>.2⟩)
      hAsep hBFull hbad
  have hSC : S ⊆ C := hSC₀.trans hC₀C
  have hXbudget : 48 * δ ^ (-e) * δ ^ (-e) * (δ ^ s) ^ (-b) / (δ ^ e) ^ 2 ≤ δ ^ (-h₀) := by
    calc
      _ ≤ δ ^ (-e) * δ ^ (-e) * δ ^ (-e) * (δ ^ s) ^ (-b) / (δ ^ e) ^ 2 := by gcongr
      _ = δ ^ (-(5 * e + s * b)) := by
        rw [← Real.rpow_mul hδ.le, ← Real.rpow_mul_natCast hδ.le,
          ← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ,
          ← Real.rpow_sub hδ]
        congr 1
        norm_num
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by
        have hh := mul_le_mul_of_nonneg_left hb1 hs.le
        nlinarith)
  have hSbudget : δ ^ (-e) / ((δ ^ e) ^ 2 / 16) ≤ δ ^ (-h₀) := by
    calc
      _ = (16 * δ ^ (-e)) / (δ ^ e) ^ 2 := by ring
      _ ≤ (δ ^ (-e) * δ ^ (-e)) / (δ ^ e) ^ 2 := by gcongr
      _ = δ ^ (-4 * e) := by
        rw [← Real.rpow_mul_natCast hδ.le, ← Real.rpow_add hδ, ← Real.rpow_sub hδ]
        congr 1
        norm_num
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hSretained : ((δ ^ e) ^ 2 / 16) * (C.card : ℝ) ≤ S.card := by
    calc
      _ ≤ ((δ ^ e) ^ 2 / 16) * (2 * (C₀.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hCC₀ (by positivity)
      _ = ((δ ^ e) ^ 2 / 8) * (C₀.card : ℝ) := by ring
      _ ≤ _ := hSsize
  have hXF₀ := hXF.weaken hδ hXbudget
  have hSF₀ := (hCFull.subset hδ (Real.rpow_nonneg hδ.le _)
    (by positivity : 0 < (δ ^ e) ^ 2 / 16) hSC hSretained).weaken hδ hSbudget
  have hBF₀ := hBFull.weaken hδ herror
  have hXcard : (X.card : ℝ) ≤ δ ^ (-a) :=
    (show (X.card : ℝ) ≤ A.card by exact_mod_cast Finset.card_le_card hXA).trans hAc
  have hBcard : (B.card : ℝ) ≤ δ ^ (-b - h₀) := hBhi.trans
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hgeometry : ∀ U ∈ ({X, B, S} : Finset (Finset ℝ)),
      (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x - y|) := by
    intro U hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with hUX | hUB | hUS
    · subst U
      exact ⟨fun x hx => (hABC A (by simp)).1 x (hXA hx),
        fun x hx y hy hne => (hABC A (by simp)).2 x (hXA hx) y (hXA hy) hne⟩
    · subst U
      exact hABC B (by simp)
    · subst U
      exact ⟨fun x hx => (hABC C (by simp)).1 x (hSC hx),
        fun x hx y hy hne => (hABC C (by simp)).2 x (hSC hx) y (hSC hy) hne⟩
  obtain ⟨c, hc, hgoodc⟩ := hexpand δ hδ hδ₀ X B S hX hB hS hgeometry hXcard hBlo hBcard
    (fun z r hr _ => by simpa only [Real.dist_eq] using hXF₀ z r hr)
    (fun z r hr _ => by simpa only [Real.dist_eq] using hBF₀ z r hr)
    (fun z r hr _ => by simpa only [Real.dist_eq] using hSF₀ z r hr)
  obtain ⟨G, hG, hGlarge, hGsmall⟩ := hbadS c hc
  have hdensity : δ ^ η ≤ (δ ^ e) ^ 3 / 16 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
    calc
      _ ≤ δ ^ η * δ ^ (-e) :=
        mul_le_mul_of_nonneg_left h16 (Real.rpow_nonneg hδ.le η)
      _ = δ ^ (η - e) := by rw [← Real.rpow_add hδ]; congr 1
      _ ≤ δ ^ (3 * e) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      _ = _ := by rw [← Real.rpow_mul_natCast hδ.le]; congr 1; norm_num; ring
  have hbins : 2 * δ ^ (-e) / δ ^ e < δ ^ (-η) := by
    calc
      _ ≤ δ ^ (-e) * δ ^ (-e) / δ ^ e := by gcongr
      _ = δ ^ (-3 * e) := by
        rw [← Real.rpow_add hδ, ← Real.rpow_sub hδ]
        congr 1
        ring
      _ < _ := Real.rpow_lt_rpow_of_exponent_gt hδ hδlt (by linarith)
  have hGp : δ ^ η * X.card * B.card ≤ (G.card : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdensity
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans hGlarge
  have hXp : (0 : ℝ) < X.card := by exact_mod_cast Finset.card_pos.mpr hX
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hbins hXp))
    ((hgoodc G hG hGp).trans hGsmall)

end Submission.Obl.br3_abc_own_frostman
