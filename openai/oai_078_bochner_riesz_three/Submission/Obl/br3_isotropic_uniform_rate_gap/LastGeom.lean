import Submission.Obl.br3_isotropic_uniform_rate_gap.LastDefs
import Submission.Obl.br3_isotropic_uniform_rate_gap.Star

/-!
# Counting bounds of the last block

* the fine time given the particle and the coarse time has entropy at most `l ℓ + log 2`;
* the last-block label given the particle and the coarse time takes boundedly many values;
* two particles through one fine observation determine it up to
  `16 min(6√2/|V₁ - V₂| + 1, ε^(-l) + 1)` possibilities, which bounds
  `H(O₁ | T₁, T₂, B₁)` in terms of the probability that the two velocities are close.
-/

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport Submission.Obl.br3_fixed_shape_cap_standardization
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Obs

/-- A rectangle with equal widths `e` and a unit frame lies in the disc of radius `√2 e`. -/
theorem lg_norm_sub_le_of_rect {v z r : ℂ} {e : ℝ} (hr : ‖r‖ = 1)
    (h : InRectangle v z r e e) : ‖v - z‖ ≤ √2 * e := by
  have h1 : ‖v - z‖ = ‖(v - z) * r‖ := by rw [norm_mul, hr, mul_one]
  rw [h1]
  calc ‖(v - z) * r‖ ≤ √2 * max |((v - z) * r).re| |((v - z) * r).im| :=
        Complex.norm_le_sqrt_two_mul_max _
    _ ≤ √2 * e := mul_le_mul_of_nonneg_left (max_le h.1 h.2) (Real.sqrt_nonneg 2)

/-- Two points with the same grid cell of mesh `e` in the frame `r` are within `√2 e`. -/
theorem lg_norm_sub_le_of_gridIndex {v v' r : ℂ} {e : ℝ} (he : 0 < e) (hr : ‖r‖ = 1)
    (h : gridIndex e (v * r) = gridIndex e (v' * r)) : ‖v - v'‖ ≤ √2 * e := by
  have h1 : ‖v - v'‖ = ‖v * r - v' * r‖ := by rw [← sub_mul, norm_mul, hr, mul_one]
  rw [h1]
  have hre : realGridIndex e (v * r).re = realGridIndex e (v' * r).re := congrArg Prod.fst h
  have him : realGridIndex e (v * r).im = realGridIndex e (v' * r).im := congrArg Prod.snd h
  have key : ∀ x y : ℝ, realGridIndex e x = realGridIndex e y → |x - y| ≤ e := by
    intro x y hxy
    have hx := realGridIndex_error he x
    have hy := realGridIndex_error he y
    rw [hxy] at hx
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  calc ‖v * r - v' * r‖ ≤ √2 * max |(v * r - v' * r).re| |(v * r - v' * r).im| :=
        Complex.norm_le_sqrt_two_mul_max _
    _ ≤ √2 * e := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
        apply max_le
        · rw [Complex.sub_re]; exact key _ _ hre
        · rw [Complex.sub_im]; exact key _ _ him

/-- A separated finite set of reals inside a window of length `L` has at most `L/ε + 1`
elements. -/
theorem lg_card_le_of_window (S : Finset ℝ) {ε a L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ a + L)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε ≤ |x - y|) :
    (S.card : ℝ) ≤ L / ε + 1 := by
  classical
  have hinj : Function.Injective (fun x : ℝ => x - a) := sub_left_injective
  have h := separated_interval_card_le (S.image (fun x => x - a)) hε hL
    (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      constructor <;> linarith [(hS x hx).1, (hS x hx).2])
    (by
      intro y hy y' hy' hne
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨x', hx', rfl⟩ := mem_image.mp hy'
      have hxx : x ≠ x' := fun h => hne (by rw [h])
      have := hsep x hx x' hx' hxx
      simpa [sub_sub_sub_cancel_right] using this)
  rwa [card_image_of_injective _ hinj] at h

/-- The floor cell of a point in a window of length at most `K s` is among `K + 1` cells. -/
theorem lg_floor_mem_Icc {s a x L : ℝ} (K : ℕ) (hs : 0 < s) (h1 : a ≤ x) (h2 : x ≤ a + L)
    (hL : L ≤ K * s) : realGridIndex s x ∈ Icc (realGridIndex s a) (realGridIndex s a + K) := by
  unfold realGridIndex
  refine mem_Icc.mpr ⟨Int.floor_le_floor (div_le_div_of_nonneg_right h1 hs.le), ?_⟩
  have h3 : x / s ≤ a / s + K := by
    rw [div_le_iff₀ hs]
    have : (a / s + K) * s = a + K * s := by field_simp
    linarith
  have h4 : a / s < ⌊a / s⌋ + 1 := Int.lt_floor_add_one _
  have h5 : x / s < ((⌊a / s⌋ + K + 1 : ℤ) : ℝ) := by push_cast; linarith
  exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr h5)

theorem lg_card_Icc_add (a : ℤ) (K : ℕ) : (Icc a (a + K)).card = K + 1 := by
  rw [Int.card_Icc]
  omega

/-- The coarse time cell contains the time. -/
theorem lg_coarse_bounds {ε l t : ℝ} (hε : 0 < ε) :
    ε ^ (1 - l) * (coarseIdx ε l t : ℝ) ≤ t ∧
      t < ε ^ (1 - l) * (coarseIdx ε l t : ℝ) + ε ^ (1 - l) := by
  have hτ : 0 < ε ^ (1 - l) := Real.rpow_pos_of_pos hε _
  have h := realGridIndex_error hτ t
  unfold coarseIdx
  constructor <;> linarith [h.1, h.2]

/-- The quotient of the coarse mesh by the fine mesh. -/
theorem lg_coarse_div {ε l : ℝ} (hε : 0 < ε) : ε ^ (1 - l) / ε = ε ^ (-l) := by
  rw [div_eq_iff hε.ne', ← Real.rpow_add_one hε.ne']
  congr 1
  ring


theorem coarse_time_condEnt {γ ε h l : ℝ} {n m : ℕ} {p : Fin n → Fin m → ℝ}
    {V A₀ : Fin n → ℂ} {c : Fin m → ℝ} {r z w : Fin m → ℂ}
    (hε : 0 < ε) (hε1 : ε < 1) (hl : 0 < l) (hl1 : l < 1)
    (hT : ZeroTable ε γ h p V A₀ c r z w) :
    condEnt (lawOf p) (fun x => c x.2) (fun x => (x.1, coarseIdx ε l (c x.2))) ≤
      l * Real.log (1 / ε) + Real.log 2 := by
  classical
  obtain ⟨hp, hprob, -, -, hsep, -, -⟩ := hT
  have hP : ∀ x, 0 ≤ lawOf p x := fun x => hp x.1 x.2
  have hP1 : ∑ x, lawOf p x = 1 := by rw [Fintype.sum_prod_type]; exact hprob
  have hτ : 0 < ε ^ (1 - l) := Real.rpow_pos_of_pos hε _
  have hge1 : 1 ≤ ε ^ (-l) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1.le (by linarith)
  have hcount : ∀ ω, 0 < lawOf p ω →
      ((univ.filter fun ω' => 0 < lawOf p ω' ∧
          (ω'.1, coarseIdx ε l (c ω'.2)) = (ω.1, coarseIdx ε l (c ω.2))).image
          (fun x => c x.2)).card ≤ 2 * ε ^ (-l) := by
    intro ω _
    set k := coarseIdx ε l (c ω.2) with hk
    have hwin := lg_card_le_of_window ((univ.filter fun ω' => 0 < lawOf p ω' ∧
          (ω'.1, coarseIdx ε l (c ω'.2)) = (ω.1, k)).image (fun x => c x.2)) hε hτ.le
      (a := ε ^ (1 - l) * (k : ℝ))
      (by
        intro t ht
        obtain ⟨ω', hω', rfl⟩ := mem_image.mp ht
        have hk' : coarseIdx ε l (c ω'.2) = k := (Prod.mk.inj (mem_filter.mp hω').2.2).2
        have hb := lg_coarse_bounds (l := l) (t := c ω'.2) hε
        rw [hk'] at hb
        exact ⟨hb.1, hb.2.le⟩)
      (by
        intro t ht t' ht' hne
        obtain ⟨ω', -, rfl⟩ := mem_image.mp ht
        obtain ⟨ω'', -, rfl⟩ := mem_image.mp ht'
        exact hsep _ _ hne)
    rw [lg_coarse_div hε] at hwin
    linarith
  have h := condEnt_le_log_of_card hP (fun x => c x.2)
    (fun x => (x.1, coarseIdx ε l (c x.2))) hcount
  rw [hP1, mul_one] at h
  have hlog : Real.log (2 * ε ^ (-l)) = l * Real.log (1 / ε) + Real.log 2 := by
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hε _).ne', Real.log_rpow hε,
      one_div, Real.log_inv]
    ring
  linarith

theorem lastLabel_condEnt {γ ε h l s : ℝ} {n m : ℕ} {p : Fin n → Fin m → ℝ}
    {V A₀ : Fin n → ℂ} {c : Fin m → ℝ} {r z w : Fin m → ℂ}
    (rS zS : ℤ × (ℤ × ℤ) → ℂ) (hrS : ∀ x, ‖rS x‖ = 1) (hzS : ∀ x, ‖zS x‖ ≤ 4)
    (hε : 0 < ε) (hε1 : ε < 1) (hl : 0 < l) (hl4 : l ≤ 1 / 4) (hεl : ε ^ l ≤ 1 / 8)
    (hs : 8 * ε ^ (1 - l) ≤ s)
    (hT : ZeroTable ε γ h p V A₀ c r z w)
    (hstrip : ∀ i j, 0 < p i j →
      |((V i - zS (childCell s (c j) (w j))) * rS (childCell s (c j) (w j))).im| ≤
        ε ^ (2 * l)) :
    condEnt (lawOf p) (fun x => lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2)))
      (fun x => (x.1, coarseIdx ε l (c x.2))) ≤ Real.log 1000 := by
  classical
  obtain ⟨hp, hprob, hnorm, hc, -, hcompat, -⟩ := hT
  have hP : ∀ x, 0 ≤ lawOf p x := fun x => hp x.1 x.2
  have hP1 : ∑ x, lawOf p x = 1 := by rw [Fintype.sum_prod_type]; exact hprob
  set τ := ε ^ (1 - l) with hτdef
  have hτ : 0 < τ := Real.rpow_pos_of_pos hε _
  have hετ : ε ≤ τ / 8 := by
    have h1 : ε = ε ^ l * τ := by
      rw [hτdef, ← Real.rpow_add hε]; norm_num
    have hpos := Real.rpow_pos_of_pos hε l
    rw [h1]
    nlinarith
  have hε2l : τ * ε ^ (2 * l) ≤ ε := by
    rw [hτdef, ← Real.rpow_add hε]
    calc ε ^ (1 - l + 2 * l) ≤ ε ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hε hε1.le (by linarith)
      _ = ε := Real.rpow_one ε
  have hsqrt : √2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 : 0 < s := by linarith
  have hcount : ∀ ω, 0 < lawOf p ω →
      (((univ.filter fun ω' => 0 < lawOf p ω' ∧
          (ω'.1, coarseIdx ε l (c ω'.2)) = (ω.1, coarseIdx ε l (c ω.2))).image
          (fun x => lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2)))).card : ℝ) ≤
        1000 := by
    intro ω _
    obtain ⟨i, j⟩ := ω
    show (((univ.filter fun ω' => 0 < lawOf p ω' ∧
          (ω'.1, coarseIdx ε l (c ω'.2)) = (i, coarseIdx ε l (c j))).image
          (fun x => lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2)))).card : ℝ) ≤ 1000
    set k := coarseIdx ε l (c j) with hk
    set c₀ : ℝ := τ * (k : ℝ) with hc₀
    set X₀ : ℂ := A₀ i + c₀ • V i with hX₀
    -- facts on the fiber
    have hfib : ∀ j', 0 < p i j' → coarseIdx ε l (c j') = k →
        c₀ ≤ c j' ∧ c j' < c₀ + τ ∧ ‖w j' - X₀‖ ≤ 2 * τ + 2 * ε ∧
        ‖A₀ i + c j' • V i - w j'‖ ≤ 2 * ε := by
      intro j' hpj hkj
      have hb := lg_coarse_bounds (l := l) (t := c j') hε
      rw [hkj] at hb
      have hinc := lg_norm_sub_le_of_rect (hc j').2 (hcompat i j' hpj).2
      have hinc2 : ‖A₀ i + c j' • V i - w j'‖ ≤ 2 * ε := by nlinarith
      refine ⟨hb.1, hb.2, ?_, hinc2⟩
      have hdiff : w j' - X₀ = -(A₀ i + c j' • V i - w j') + (c j' - c₀) • V i := by
        simp only [hX₀, Complex.real_smul]; push_cast; ring
      rw [hdiff]
      have hcc : 0 ≤ c j' - c₀ := by linarith [hb.1]
      calc ‖-(A₀ i + c j' • V i - w j') + (c j' - c₀) • V i‖
          ≤ ‖-(A₀ i + c j' • V i - w j')‖ + ‖(c j' - c₀) • V i‖ := norm_add_le _ _
        _ ≤ 2 * ε + τ * 2 := by
            rw [norm_neg]
            apply add_le_add hinc2
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcc]
            exact mul_le_mul (by linarith [hb.2]) (hnorm i).1 (norm_nonneg _) hτ.le
        _ = 2 * τ + 2 * ε := by ring
    -- the target finset
    have hsub : ((univ.filter fun ω' => 0 < lawOf p ω' ∧
          (ω'.1, coarseIdx ε l (c ω'.2)) = (i, k)).image
          (fun x => lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2)))) ⊆
        (Icc (realGridIndex s c₀) (realGridIndex s c₀ + (1 : ℕ)) ×ˢ
          (Icc (realGridIndex s (X₀.re - (2 * τ + 2 * ε)))
              (realGridIndex s (X₀.re - (2 * τ + 2 * ε)) + (1 : ℕ)) ×ˢ
            Icc (realGridIndex s (X₀.im - (2 * τ + 2 * ε)))
              (realGridIndex s (X₀.im - (2 * τ + 2 * ε)) + (1 : ℕ)))).biUnion
          (fun P => {P} ×ˢ ({k} ×ˢ
            (Icc (realGridIndex τ ((X₀ * rS P).re - (2 * τ + 3 * ε)))
                (realGridIndex τ ((X₀ * rS P).re - (2 * τ + 3 * ε)) + (5 : ℕ)) ×ˢ
              Icc (realGridIndex ε ((X₀ * rS P).im - 4 * ε))
                (realGridIndex ε ((X₀ * rS P).im - 4 * ε) + (8 : ℕ))))) := by
      intro b hb
      obtain ⟨⟨i', j'⟩, hmem, rfl⟩ := mem_image.mp hb
      obtain ⟨hpos, heq⟩ := (mem_filter.mp hmem).2
      have hi' : i' = i := (Prod.mk.inj heq).1
      have hkj : coarseIdx ε l (c j') = k := (Prod.mk.inj heq).2
      subst hi'
      have hpj : 0 < p i' j' := hpos
      obtain ⟨hc1, hc2, hwX, hinc⟩ := hfib j' hpj hkj
      set P := childCell s (c j') (w j') with hPdef
      set rr := rS P with hrr
      have hr1 : ‖rr‖ = 1 := hrS P
      apply mem_biUnion.mpr
      refine ⟨P, ?_, ?_⟩
      · -- the child cell lies in the box
        have hre : |(w j' - X₀).re| ≤ 2 * τ + 2 * ε := (Complex.abs_re_le_norm _).trans hwX
        have him : |(w j' - X₀).im| ≤ 2 * τ + 2 * ε := (Complex.abs_im_le_norm _).trans hwX
        rw [Complex.sub_re, abs_le] at hre
        rw [Complex.sub_im, abs_le] at him
        simp only [hPdef, childCell, gridIndex, mem_product]
        refine ⟨lg_floor_mem_Icc 1 hs0 hc1 (by linarith : c j' ≤ c₀ + τ) (by push_cast; linarith),
          lg_floor_mem_Icc 1 hs0 (by linarith) (by linarith : (w j').re ≤
            X₀.re - (2 * τ + 2 * ε) + 2 * (2 * τ + 2 * ε)) (by push_cast; linarith),
          lg_floor_mem_Icc 1 hs0 (by linarith) (by linarith : (w j').im ≤
            X₀.im - (2 * τ + 2 * ε) + 2 * (2 * τ + 2 * ε)) (by push_cast; linarith)⟩
      · simp only [mem_product, mem_singleton]
        refine ⟨rfl, ?_, ?_, ?_⟩
        · simp only [lastLabel, fineObs]
          exact hkj
        · -- tangent label
          simp only [lastLabel, fineObs, gridIndex]
          rw [← hPdef, ← hrr]
          set y := (w j' * rr).re with hy
          have hg := realGridIndex_error hε y
          have hyX : |y - (X₀ * rr).re| ≤ 2 * τ + 2 * ε := by
            have : y - (X₀ * rr).re = ((w j' - X₀) * rr).re := by
              rw [hy, sub_mul, Complex.sub_re]
            rw [this]
            calc |((w j' - X₀) * rr).re| ≤ ‖(w j' - X₀) * rr‖ := Complex.abs_re_le_norm _
              _ = ‖w j' - X₀‖ := by rw [norm_mul, hr1, mul_one]
              _ ≤ 2 * τ + 2 * ε := hwX
          rw [abs_le] at hyX
          apply lg_floor_mem_Icc 5 hτ (L := 4 * τ + 6 * ε)
          · nlinarith [hg.1, hg.2]
          · nlinarith [hg.1, hg.2]
          · push_cast; linarith
        · -- normal label
          simp only [lastLabel, fineObs, gridIndex]
          rw [← hPdef, ← hrr, hkj]
          set v := (w j' * rr).im with hv
          have hg := realGridIndex_error hε v
          have hstr := hstrip i' j' hpj
          rw [← hPdef, ← hrr] at hstr
          set σ := (zS P * rr).im with hσ
          -- decomposition of the normal coordinate
          have hdec : v - (c j' - c₀) * σ = (X₀ * rr).im +
              ((w j' - (A₀ i' + c j' • V i')) * rr).im +
              (c j' - c₀) * ((V i' - zS P) * rr).im := by
            simp only [hv, hσ, hX₀, Complex.real_smul, Complex.mul_im, Complex.add_im,
              Complex.add_re, Complex.sub_im, Complex.sub_re, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im]
            ring
          have he2 : |((w j' - (A₀ i' + c j' • V i')) * rr).im| ≤ 2 * ε := by
            calc |((w j' - (A₀ i' + c j' • V i')) * rr).im|
                ≤ ‖(w j' - (A₀ i' + c j' • V i')) * rr‖ := Complex.abs_im_le_norm _
              _ = ‖A₀ i' + c j' • V i' - w j'‖ := by
                  rw [norm_mul, hr1, mul_one, norm_sub_rev]
              _ ≤ 2 * ε := hinc
          have he3 : |(c j' - c₀) * ((V i' - zS P) * rr).im| ≤ ε := by
            rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ c j' - c₀)]
            calc (c j' - c₀) * |((V i' - zS P) * rr).im| ≤ τ * ε ^ (2 * l) :=
                  mul_le_mul (by linarith) hstr (abs_nonneg _) hτ.le
              _ ≤ ε := hε2l
          rw [abs_le] at he2 he3
          have hcoef : τ * (k : ℝ) = c₀ := rfl
          rw [hcoef]
          apply lg_floor_mem_Icc 8 hε (L := 8 * ε)
          · nlinarith [hg.1, hg.2, hdec]
          · nlinarith [hg.1, hg.2, hdec]
          · push_cast; linarith
    have hcard := card_le_card hsub
    have hbu := card_biUnion_le (s := (Icc (realGridIndex s c₀) (realGridIndex s c₀ + (1 : ℕ)) ×ˢ
          (Icc (realGridIndex s (X₀.re - (2 * τ + 2 * ε)))
              (realGridIndex s (X₀.re - (2 * τ + 2 * ε)) + (1 : ℕ)) ×ˢ
            Icc (realGridIndex s (X₀.im - (2 * τ + 2 * ε)))
              (realGridIndex s (X₀.im - (2 * τ + 2 * ε)) + (1 : ℕ)))))
      (t := fun P => {P} ×ˢ ({k} ×ˢ
            (Icc (realGridIndex τ ((X₀ * rS P).re - (2 * τ + 3 * ε)))
                (realGridIndex τ ((X₀ * rS P).re - (2 * τ + 3 * ε)) + (5 : ℕ)) ×ˢ
              Icc (realGridIndex ε ((X₀ * rS P).im - 4 * ε))
                (realGridIndex ε ((X₀ * rS P).im - 4 * ε) + (8 : ℕ)))))
    simp only [card_product, card_singleton, lg_card_Icc_add, one_mul, sum_const,
      smul_eq_mul] at hbu
    have htot := hcard.trans hbu
    have : ((2 * (2 * 2) * (6 * 9) : ℕ) : ℝ) ≤ 1000 := by norm_num
    calc _ ≤ ((2 * (2 * 2) * (6 * 9) : ℕ) : ℝ) := by exact_mod_cast htot
      _ ≤ 1000 := this
  have h := condEnt_le_log_of_card hP
    (fun x => lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2)))
    (fun x => (x.1, coarseIdx ε l (c x.2))) hcount
  rw [hP1, mul_one] at h
  exact h

/-- On the support of `star2`, both copies have positive mass and the same observation. -/
theorem lg_star2_pos {Ω κ : Type*} [Fintype Ω] [DecidableEq κ] {P : Ω → ℝ}
    (hP : ∀ ω, 0 ≤ P ω) (O : Ω → κ) {x : Ω × Ω} (hx : 0 < star2 P O x) :
    O x.1 = O x.2 ∧ 0 < P x.1 ∧ 0 < P x.2 := by
  unfold star2 at hx
  split_ifs at hx with h
  · refine ⟨h, ?_, ?_⟩
    · rcases (hP x.1).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_div] at hx; exact absurd hx (lt_irrefl 0)
      · exact h0
    · rcases (hP x.2).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero, zero_div] at hx; exact absurd hx (lt_irrefl 0)
      · exact h0
  · exact absurd hx (lt_irrefl 0)

theorem E2_bound {γ ε h l s d₀ : ℝ} {n m : ℕ} {p : Fin n → Fin m → ℝ}
    {V A₀ : Fin n → ℂ} {c : Fin m → ℝ} {r z w : Fin m → ℂ}
    (rS zS : ℤ × (ℤ × ℤ) → ℂ) (hrS : ∀ x, ‖rS x‖ = 1)
    (hε : 0 < ε) (hε1 : ε < 1) (hl : 0 < l) (hl4 : l ≤ 1 / 4) (hd : 0 < d₀) (hd1 : d₀ ≤ 1)
    (hT : ZeroTable ε γ h p V A₀ c r z w) :
    condEnt (star2 (lawOf p) (fun x => fineObs ε s rS (c x.2) (w x.2)))
        (fun x => fineObs ε s rS (c x.1.2) (w x.1.2))
        (fun x => (x.1.1, x.2.1, lastLabel ε l rS zS (fineObs ε s rS (c x.1.2) (w x.1.2)))) ≤
      d₀ * l * Real.log (1 / ε) + Real.log 160 +
        (∑ x, if ‖V x.1.1 - V x.2.1‖ < ε ^ (d₀ * l) then
            star2 (lawOf p) (fun x => fineObs ε s rS (c x.2) (w x.2)) x else 0) *
          (l * Real.log (1 / ε) + Real.log 32) := by
  classical
  obtain ⟨hp, hprob, hnorm, hc, hsep, hcompat, -⟩ := hT
  have hP : ∀ x, 0 ≤ lawOf p x := fun x => hp x.1 x.2
  have hP1 : ∑ x, lawOf p x = 1 := by rw [Fintype.sum_prod_type]; exact hprob
  set Ob : Fin n × Fin m → (ℤ × (ℤ × ℤ)) × ℝ × (ℤ × ℤ) :=
    fun x => fineObs ε s rS (c x.2) (w x.2) with hOb
  set Q := star2 (lawOf p) Ob with hQdef
  set Xo : (Fin n × Fin m) × (Fin n × Fin m) → (ℤ × (ℤ × ℤ)) × ℝ × (ℤ × ℤ) :=
    fun x => fineObs ε s rS (c x.1.2) (w x.1.2) with hXo
  set Ylab : (Fin n × Fin m) × (Fin n × Fin m) → Fin n × Fin n × ((ℤ × (ℤ × ℤ)) × ℤ × ℤ × ℤ) :=
    fun x => (x.1.1, x.2.1, lastLabel ε l rS zS (fineObs ε s rS (c x.1.2) (w x.1.2)))
    with hYlab
  have hQ : ∀ x, 0 ≤ Q x := star2_nonneg hP Ob
  have hQ1 : ∑ x, Q x = 1 := sum_star2 hP hP1 Ob
  have hτ : 0 < ε ^ (1 - l) := Real.rpow_pos_of_pos hε _
  have hsqrt : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsqrt0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hℓ : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr hε1)
  have hdl : 0 < d₀ * l := mul_pos hd hl
  have hge1 : 1 ≤ ε ^ (-l) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1.le (by linarith)
  have hge1' : 1 ≤ ε ^ (-(d₀ * l)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1.le (by linarith)
  set K : Fin n × Fin n × ((ℤ × (ℤ × ℤ)) × ℤ × ℤ × ℤ) → ℝ := fun y =>
    if ε ^ (d₀ * l) ≤ ‖V y.1 - V y.2.1‖ then 160 * ε ^ (-(d₀ * l)) else 32 * ε ^ (-l)
    with hKdef
  have hcount : ∀ x, 0 < Q x →
      (((univ.filter fun x' => 0 < Q x' ∧ Ylab x' = Ylab x)).image Xo).card ≤ K (Ylab x) := by
    intro x hx
    obtain ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩ := x
    set F := (univ.filter fun x' => 0 < Q x' ∧ Ylab x' = Ylab ((i₁, j₁), (i₂, j₂))) with hF
    set P := childCell s (c j₁) (w j₁) with hPdef
    set k := coarseIdx ε l (c j₁) with hk
    have hr1 : ‖rS P‖ = 1 := hrS P
    -- facts on the fiber
    have hfib : ∀ x' ∈ F, childCell s (c x'.1.2) (w x'.1.2) = P ∧
        coarseIdx ε l (c x'.1.2) = k ∧
        ‖A₀ i₁ + c x'.1.2 • V i₁ - w x'.1.2‖ ≤ √2 * ε ∧
        ‖(A₀ i₁ + c x'.1.2 • V i₁) - (A₀ i₂ + c x'.1.2 • V i₂)‖ ≤ 3 * (√2 * ε) := by
      intro x' hx'
      obtain ⟨hQx', hY⟩ := (mem_filter.mp hx').2
      have e1 : x'.1.1 = i₁ := (Prod.mk.inj hY).1
      have e23 := (Prod.mk.inj hY).2
      have e2 : x'.2.1 = i₂ := (Prod.mk.inj e23).1
      have e3 := (Prod.mk.inj e23).2
      have hcc : childCell s (c x'.1.2) (w x'.1.2) = P := by
        have := congrArg Prod.fst e3
        simpa only [lastLabel, fineObs] using this
      have hkk : coarseIdx ε l (c x'.1.2) = k := by
        have := congrArg (fun b => b.2.1) e3
        simpa only [lastLabel, fineObs] using this
      obtain ⟨hO, hp1, hp2⟩ := lg_star2_pos hP Ob hQx'
      have hO' : fineObs ε s rS (c x'.1.2) (w x'.1.2) = fineObs ε s rS (c x'.2.2) (w x'.2.2) := hO
      simp only [fineObs, Prod.mk.injEq] at hO'
      obtain ⟨hcc2, ht2, hg⟩ := hO'
      rw [← hcc2, hcc] at hg
      have hp1' : 0 < p i₁ x'.1.2 := by rw [← e1]; exact hp1
      have hp2' : 0 < p i₂ x'.2.2 := by rw [← e2]; exact hp2
      have hinc1 := lg_norm_sub_le_of_rect (hc x'.1.2).2 (hcompat i₁ x'.1.2 hp1').2
      have hinc2 := lg_norm_sub_le_of_rect (hc x'.2.2).2 (hcompat i₂ x'.2.2 hp2').2
      rw [← ht2] at hinc2
      have hww := lg_norm_sub_le_of_gridIndex hε hr1 hg
      refine ⟨hcc, hkk, hinc1, ?_⟩
      have hsplit : (A₀ i₁ + c x'.1.2 • V i₁) - (A₀ i₂ + c x'.1.2 • V i₂) =
          (A₀ i₁ + c x'.1.2 • V i₁ - w x'.1.2) + (w x'.1.2 - w x'.2.2) -
            (A₀ i₂ + c x'.1.2 • V i₂ - w x'.2.2) := by ring
      rw [hsplit]
      calc ‖(A₀ i₁ + c x'.1.2 • V i₁ - w x'.1.2) + (w x'.1.2 - w x'.2.2) -
            (A₀ i₂ + c x'.1.2 • V i₂ - w x'.2.2)‖
          ≤ ‖(A₀ i₁ + c x'.1.2 • V i₁ - w x'.1.2) + (w x'.1.2 - w x'.2.2)‖ +
            ‖A₀ i₂ + c x'.1.2 • V i₂ - w x'.2.2‖ := norm_sub_le _ _
        _ ≤ (‖A₀ i₁ + c x'.1.2 • V i₁ - w x'.1.2‖ + ‖w x'.1.2 - w x'.2.2‖) +
            ‖A₀ i₂ + c x'.1.2 • V i₂ - w x'.2.2‖ := by gcongr; exact norm_add_le _ _
        _ ≤ 3 * (√2 * ε) := by linarith
    -- the times of the fiber
    set Cset := F.image (fun x' => c x'.1.2) with hCset
    have hxF : ((i₁, j₁), (i₂, j₂)) ∈ F := by
      rw [hF, mem_filter]
      exact ⟨mem_univ _, hx, rfl⟩
    have hne : Cset.Nonempty := ⟨_, mem_image_of_mem _ hxF⟩
    -- the image lies in a small union
    have hsub : F.image Xo ⊆ Cset.biUnion (fun t => {P} ×ˢ ({t} ×ˢ
        (Icc (realGridIndex ε (((A₀ i₁ + t • V i₁) * rS P).re - √2 * ε))
            (realGridIndex ε (((A₀ i₁ + t • V i₁) * rS P).re - √2 * ε) + (3 : ℕ)) ×ˢ
          Icc (realGridIndex ε (((A₀ i₁ + t • V i₁) * rS P).im - √2 * ε))
            (realGridIndex ε (((A₀ i₁ + t • V i₁) * rS P).im - √2 * ε) + (3 : ℕ))))) := by
      intro y hy
      obtain ⟨x', hx', rfl⟩ := mem_image.mp hy
      obtain ⟨hcc, -, hinc1, -⟩ := hfib x' hx'
      apply mem_biUnion.mpr
      refine ⟨c x'.1.2, mem_image_of_mem _ hx', ?_⟩
      have hXo' : Xo x' = (P, c x'.1.2, gridIndex ε (w x'.1.2 * rS P)) := by
        simp only [hXo, fineObs, hcc]
      rw [hXo']
      simp only [mem_product, mem_singleton, true_and, gridIndex]
      have hre : |((w x'.1.2 - (A₀ i₁ + c x'.1.2 • V i₁)) * rS P).re| ≤ √2 * ε := by
        calc |((w x'.1.2 - (A₀ i₁ + c x'.1.2 • V i₁)) * rS P).re|
            ≤ ‖(w x'.1.2 - (A₀ i₁ + c x'.1.2 • V i₁)) * rS P‖ := Complex.abs_re_le_norm _
          _ = ‖A₀ i₁ + c x'.1.2 • V i₁ - w x'.1.2‖ := by
              rw [norm_mul, hr1, mul_one, norm_sub_rev]
          _ ≤ √2 * ε := hinc1
      have him : |((w x'.1.2 - (A₀ i₁ + c x'.1.2 • V i₁)) * rS P).im| ≤ √2 * ε := by
        calc |((w x'.1.2 - (A₀ i₁ + c x'.1.2 • V i₁)) * rS P).im|
            ≤ ‖(w x'.1.2 - (A₀ i₁ + c x'.1.2 • V i₁)) * rS P‖ := Complex.abs_im_le_norm _
          _ = ‖A₀ i₁ + c x'.1.2 • V i₁ - w x'.1.2‖ := by
              rw [norm_mul, hr1, mul_one, norm_sub_rev]
          _ ≤ √2 * ε := hinc1
      rw [sub_mul, Complex.sub_re, abs_le] at hre
      rw [sub_mul, Complex.sub_im, abs_le] at him
      refine ⟨lg_floor_mem_Icc 3 hε (L := 2 * (√2 * ε)) (by linarith) (by linarith)
          (by push_cast; nlinarith),
        lg_floor_mem_Icc 3 hε (L := 2 * (√2 * ε)) (by linarith) (by linarith)
          (by push_cast; nlinarith)⟩
    have hcard := card_le_card hsub
    have hbu := card_biUnion_le (s := Cset) (t := fun t => {P} ×ˢ ({t} ×ˢ
        (Icc (realGridIndex ε (((A₀ i₁ + t • V i₁) * rS P).re - √2 * ε))
            (realGridIndex ε (((A₀ i₁ + t • V i₁) * rS P).re - √2 * ε) + (3 : ℕ)) ×ˢ
          Icc (realGridIndex ε (((A₀ i₁ + t • V i₁) * rS P).im - √2 * ε))
            (realGridIndex ε (((A₀ i₁ + t • V i₁) * rS P).im - √2 * ε) + (3 : ℕ)))))
    simp only [card_product, card_singleton, lg_card_Icc_add, one_mul, sum_const,
      smul_eq_mul] at hbu
    have h16 : ((F.image Xo).card : ℝ) ≤ 16 * (Cset.card : ℝ) := by
      have := hcard.trans hbu
      have h' : ((F.image Xo).card : ℝ) ≤ ((Cset.card * ((3 + 1) * (3 + 1)) : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h'
      linarith
    -- the times lie in the coarse cell
    have hwin1 : (Cset.card : ℝ) ≤ ε ^ (-l) + 1 := by
      have h := lg_card_le_of_window Cset hε hτ.le (a := ε ^ (1 - l) * (k : ℝ))
        (by
          intro t ht
          obtain ⟨x', hx', rfl⟩ := mem_image.mp ht
          have hkk := (hfib x' hx').2.1
          have hb := lg_coarse_bounds (l := l) (t := c x'.1.2) hε
          rw [hkk] at hb
          exact ⟨hb.1, hb.2.le⟩)
        (by
          intro t ht t' ht' hne
          obtain ⟨x', -, rfl⟩ := mem_image.mp ht
          obtain ⟨x'', -, rfl⟩ := mem_image.mp ht'
          exact hsep _ _ hne)
      rwa [lg_coarse_div hε] at h
    -- the times lie in a short window when the velocities differ
    have hwin2 : 0 < ‖V i₁ - V i₂‖ →
        (Cset.card : ℝ) ≤ 6 * √2 / ‖V i₁ - V i₂‖ + 1 := by
      intro hν
      set tmin := Cset.min' hne with htmin
      have hmin_mem : tmin ∈ Cset := min'_mem Cset hne
      have hclose : ∀ t ∈ Cset,
          ‖(A₀ i₁ + t • V i₁) - (A₀ i₂ + t • V i₂)‖ ≤ 3 * (√2 * ε) := by
        intro t ht
        obtain ⟨x', hx', rfl⟩ := mem_image.mp ht
        exact (hfib x' hx').2.2.2
      have h := lg_card_le_of_window Cset hε (L := 6 * (√2 * ε) / ‖V i₁ - V i₂‖)
        (by positivity) (a := tmin)
        (by
          intro t ht
          refine ⟨min'_le Cset t ht, ?_⟩
          have h1 := hclose t ht
          have h2 := hclose tmin hmin_mem
          have hdiff : (t - tmin) • (V i₁ - V i₂) =
              ((A₀ i₁ + t • V i₁) - (A₀ i₂ + t • V i₂)) -
                ((A₀ i₁ + tmin • V i₁) - (A₀ i₂ + tmin • V i₂)) := by
            simp only [Complex.real_smul]; push_cast; ring
          have hn : |t - tmin| * ‖V i₁ - V i₂‖ ≤ 6 * (√2 * ε) := by
            rw [← Real.norm_eq_abs, ← norm_smul, hdiff]
            calc _ ≤ ‖(A₀ i₁ + t • V i₁) - (A₀ i₂ + t • V i₂)‖ +
                  ‖(A₀ i₁ + tmin • V i₁) - (A₀ i₂ + tmin • V i₂)‖ := norm_sub_le _ _
              _ ≤ 6 * (√2 * ε) := by linarith
          have hle : t - tmin ≤ 6 * (√2 * ε) / ‖V i₁ - V i₂‖ := by
            rw [le_div_iff₀ hν]
            calc (t - tmin) * ‖V i₁ - V i₂‖ ≤ |t - tmin| * ‖V i₁ - V i₂‖ :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
              _ ≤ 6 * (√2 * ε) := hn
          linarith)
        (by
          intro t ht t' ht' hne
          obtain ⟨x', -, rfl⟩ := mem_image.mp ht
          obtain ⟨x'', -, rfl⟩ := mem_image.mp ht'
          exact hsep _ _ hne)
      have heq : 6 * (√2 * ε) / ‖V i₁ - V i₂‖ / ε = 6 * √2 / ‖V i₁ - V i₂‖ := by
        field_simp
      rwa [heq] at h
    -- conclude by cases on the velocity gap
    show ((F.image Xo).card : ℝ) ≤ K (Ylab ((i₁, j₁), (i₂, j₂)))
    simp only [hKdef, hYlab]
    split_ifs with hfar
    · have hν : 0 < ‖V i₁ - V i₂‖ := lt_of_lt_of_le (Real.rpow_pos_of_pos hε _) hfar
      have h2 := hwin2 hν
      have hinv : 1 / ‖V i₁ - V i₂‖ ≤ ε ^ (-(d₀ * l)) := by
        rw [Real.rpow_neg hε.le, one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos hε _) hfar
      have h3 : 6 * √2 / ‖V i₁ - V i₂‖ ≤ 6 * √2 * ε ^ (-(d₀ * l)) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      nlinarith
    · nlinarith
  have hmain := condEnt_le_sum_log_card hQ Xo Ylab K hcount
  -- bound the average logarithm
  have hlogfar : Real.log (160 * ε ^ (-(d₀ * l))) =
      d₀ * l * Real.log (1 / ε) + Real.log 160 := by
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hε _).ne', Real.log_rpow hε,
      one_div, Real.log_inv]
    ring
  have hlogclose : Real.log (32 * ε ^ (-l)) = l * Real.log (1 / ε) + Real.log 32 := by
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hε _).ne', Real.log_rpow hε,
      one_div, Real.log_inv]
    ring
  have hfar0 : 0 ≤ d₀ * l * Real.log (1 / ε) + Real.log 160 := by
    have : 0 ≤ Real.log 160 := Real.log_nonneg (by norm_num)
    positivity
  have hpt : ∀ x, Q x * Real.log (K (Ylab x)) ≤
      Q x * (d₀ * l * Real.log (1 / ε) + Real.log 160) +
        (if ‖V x.1.1 - V x.2.1‖ < ε ^ (d₀ * l) then Q x else 0) *
          (l * Real.log (1 / ε) + Real.log 32) := by
    intro x
    simp only [hKdef, hYlab]
    by_cases hfar : ε ^ (d₀ * l) ≤ ‖V x.1.1 - V x.2.1‖
    · simp only [hfar, not_lt.mpr hfar, ↓reduceIte, hlogfar, zero_mul, add_zero, le_refl]
    · simp only [hfar, not_le.mp hfar, ↓reduceIte, hlogclose]
      have := mul_nonneg (hQ x) hfar0
      linarith
  have hsum := sum_le_sum fun x (_ : x ∈ univ) => hpt x
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, hQ1, one_mul] at hsum
  exact hmain.trans hsum

end Submission.Obl.br3_isotropic_uniform_rate_gap
