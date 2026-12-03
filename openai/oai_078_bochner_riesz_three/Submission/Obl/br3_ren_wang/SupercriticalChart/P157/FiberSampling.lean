-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/FiberSampling.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.Sampling
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.Separation

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/FiberSampling.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

open scoped Classical
open Submission.Lib.BR3Incidence (Nonconcentrated)
open Submission.Lib.BR3AffineGain.SamplingCore

/-- Simultaneous box sampling admits arbitrary fixed polynomial bounds on
both the number of rows and the original global population. -/
theorem sampling_budget_for_polynomial_families (s h A B : ℝ)
    (hs : 0 < s) (hh : 0 < h) :
    ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D → ∀ n u : ℕ,
      (n : ℝ) ≤ δ ^ (-A) → (u : ℝ) ≤ δ ^ (-B) →
      (n : ℝ) * Real.exp (-(δ ^ (-s)) / 4) +
        (n : ℝ) * (u : ℝ) ^ 4 * Real.exp (-(δ ^ (-h)) / 4) +
        Real.exp (-2 * δ ^ (-s)) < 1 := by
  obtain ⟨D1, hD1, h1⟩ := exists_power_exp_small 1 A s (1 / 4) (1 / 3)
    hs (by norm_num) (by norm_num)
  obtain ⟨D2, hD2, h2⟩ := exists_power_exp_small 1 (A + 4 * B) h (1 / 4) (1 / 3)
    hh (by norm_num) (by norm_num)
  obtain ⟨D3, hD3, h3⟩ := exists_power_exp_small 1 0 s 2 (1 / 3)
    hs (by norm_num) (by norm_num)
  refine ⟨min D1 (min D2 D3), lt_min hD1 (lt_min hD2 hD3), ?_⟩
  intro δ hδ hδD n u hn hu
  have he1 := h1 δ hδ (hδD.trans_le (min_le_left _ _))
  have he2 := h2 δ hδ (hδD.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have he3 := h3 δ hδ (hδD.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  simp only [one_mul, neg_zero, Real.rpow_zero] at he1 he2 he3
  have he1' : δ ^ (-A) * Real.exp (-(δ ^ (-s)) / 4) < 1 / 3 := by
    simpa only [show -(1 / 4 : ℝ) * δ ^ (-s) = -(δ ^ (-s)) / 4 by ring] using he1
  have he2' : δ ^ (-(A + 4 * B)) * Real.exp (-(δ ^ (-h)) / 4) < 1 / 3 := by
    simpa only [show -(1 / 4 : ℝ) * δ ^ (-h) = -(δ ^ (-h)) / 4 by ring] using he2
  have hu4 : (u : ℝ) ^ 4 ≤ δ ^ (-(4 * B)) := by
    calc (u : ℝ) ^ 4 ≤ (δ ^ (-B)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hu 4
      _ = _ := by rw [← Real.rpow_mul_natCast hδ.le]; congr 1; ring
  have hnu : (n : ℝ) * u ^ 4 ≤ δ ^ (-(A + 4 * B)) := by
    calc
      _ ≤ δ ^ (-A) * δ ^ (-(4 * B)) := mul_le_mul hn hu4 (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hδ]; congr 1; ring
  have hb1 := (mul_le_mul_of_nonneg_right hn
    (Real.exp_pos (-(δ ^ (-s)) / 4)).le).trans_lt he1'
  have hb2 := (mul_le_mul_of_nonneg_right hnu
    (Real.exp_pos (-(δ ^ (-h)) / 4)).le).trans_lt he2'
  linarith

/-- One global sample controls every original pencil simultaneously. Neither
the original points nor the original pencils need to be separated. -/
theorem sample_large_frostman_families {I : Type*} [DecidableEq I]
    {δ η s h : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hη : 0 ≤ η) (hs : 0 ≤ s) (hs2 : s ≤ 2)
    (hsmall : 64 * δ ^ (h - η) ≤ 1)
    (P : Finset I) (hP : P.Nonempty) (m : ℕ) (T : I → Finset Plane)
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hNC : ∀ x ∈ P, Nonconcentrated δ s (δ ^ (-η)) (T x))
    (hlarge : δ ^ (-s) < (m : ℝ))
    (hbudget : (P.card : ℝ) * Real.exp (-(δ ^ (-s)) / 4) +
      (P.card : ℝ) * ((P.biUnion T).card : ℝ) ^ 4 * Real.exp (-(δ ^ (-h)) / 4) +
      Real.exp (-2 * δ ^ (-s)) < 1) :
    ∃ W ⊆ P.biUnion T,
      (W.card : ℝ) ≤ (4 * δ ^ (-s) / m) * (P.biUnion T).card ∧
      (∀ x ∈ P, δ ^ (-s) / 4 ≤ ((W ∩ T x).card : ℝ)) ∧
      ∀ x ∈ P, ∀ (z : Plane) (R : ℝ), δ ≤ R →
        (((W ∩ T x).filter (fun l => dist l z ≤ R)).card : ℝ) ≤
          2 * δ ^ (-s - h) * R ^ s := by
  classical
  let U := P.biUnion T
  let p := δ ^ (-s) / m
  let H := δ ^ (-s - h) / 2
  have hm : (0 : ℝ) < m := (Real.rpow_pos_of_pos hδ _).trans hlarge
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := (div_le_one hm).mpr hlarge.le
  have hpM : p * m = δ ^ (-s) := by dsimp [p]; field_simp
  have hC : 1 ≤ δ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hfactor : 64 * δ ^ (-s - η) ≤ δ ^ (-s - h) := by
    calc
      _ = (64 * δ ^ (h - η)) * δ ^ (-s - h) := by
        rw [mul_assoc, ← Real.rpow_add hδ]; congr 1; congr 1; ring
      _ ≤ 1 * δ ^ (-s - h) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := one_mul _
  have htwo : (2 : ℝ) ^ s ≤ 4 := by
    calc (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hs2
      _ = 4 := by norm_num
  have hend : ∀ x ∈ P, ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ U, ∀ t ∈ U,
      4 * p * ((rectangleTrace (T x) (fun l => l 0) (fun l => l 1) u v w t).card : ℝ) ≤
        H * (max δ (rectangleWidth (fun l : Plane => l 0) (fun l => l 1) u v w t)) ^ s := by
    intro x hx u hu v hv w hw t ht
    let q := max δ (rectangleWidth (fun l : Plane => l 0) (fun l => l 1) u v w t)
    have hq : 0 < q := hδ.trans_le (le_max_left _ _)
    have hcount := rectangle_trace_count_le hδ hs hC (hNC x hx) u v w t
    rw [hcard x hx] at hcount
    have hsplit : δ ^ (-s - η) = δ ^ (-s) * δ ^ (-η) := by
      rw [← Real.rpow_add hδ]; congr 1
    calc
      _ ≤ 4 * p * (δ ^ (-η) * (2 * q) ^ s * m) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = (4 * (2 : ℝ) ^ s * δ ^ (-s - η)) * q ^ s := by
        rw [Real.mul_rpow (by norm_num) hq.le, hsplit]
        dsimp [p]
        field_simp
      _ ≤ (16 * δ ^ (-s - η)) * q ^ s := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [Real.rpow_pos_of_pos hδ (-s - η)]
      _ ≤ H * q ^ s := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [H]
        nlinarith [Real.rpow_pos_of_pos hδ (-s - η)]
  have hUm : (m : ℝ) ≤ U.card := by
    obtain ⟨x, hx⟩ := hP
    exact_mod_cast (hcard x hx ▸ Finset.card_le_card (Finset.subset_biUnion_of_mem T hx))
  have hpU : δ ^ (-s) ≤ p * U.card := by
    rw [← hpM]
    exact mul_le_mul_of_nonneg_left hUm hp
  have hHpow : H * δ ^ s = δ ^ (-h) / 2 := by
    dsimp [H]
    have hh : δ ^ (-s - h) * δ ^ s = δ ^ (-h) := by
      rw [← Real.rpow_add hδ]; congr 1; ring
    nlinarith [hh]
  have hb : (P.card : ℝ) * Real.exp (-(p * m) / 4) +
      (P.card : ℝ) * (U.card : ℝ) ^ 4 * Real.exp (-(H * δ ^ s) / 2) +
      Real.exp (-2 * p * U.card) < 1 := by
    rw [hpM, hHpow, show -(δ ^ (-h) / 2) / 2 = -(δ ^ (-h)) / 4 by ring]
    have he := Real.exp_le_exp.mpr (show -2 * p * U.card ≤ -2 * δ ^ (-s) by linarith)
    dsimp [U] at *
    linarith
  obtain ⟨W, hWU, hsize, hlow, hcounts⟩ := exists_box_sample U P T
    (fun l => l 0) (fun l => l 1) hδ hs (by dsimp [H]; positivity) hp hp1
    (fun x hx => Finset.subset_biUnion_of_mem T hx)
    (fun x hx => by rw [hcard x hx]) hend hb
  refine ⟨W, hWU, ?_, ?_, ?_⟩
  · convert hsize using 1
    dsimp [p]
    ring
  · simpa only [hpM] using hlow
  · intro x hx z R hδR
    have hR : 0 < R := hδ.trans_le hδR
    have hc := hcounts x hx (z 0) (z 1) R hδR
    calc
      _ ≤ (((W ∩ T x).filter (fun l => |l 0 - z 0| ≤ R ∧ |l 1 - z 1| ≤ R)).card : ℝ) :=
        metric_ball_count_le_box _ z R
      _ ≤ H * (2 * R) ^ s := hc
      _ = (H * (2 : ℝ) ^ s) * R ^ s := by
        rw [Real.mul_rpow (by norm_num) hR.le]; ring
      _ ≤ 2 * δ ^ (-s - h) * R ^ s := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [H]
        nlinarith [Real.rpow_pos_of_pos hδ (-s - h)]

/-- Global normalization with arbitrary polynomial populations and no source
separation. The same selected global set serves every original fiber. -/
theorem sample_polynomial_frostman_families {s h : ℝ}
    (hs : 0 < s) (hs2 : s ≤ 2) (hh : 0 < h) (A B : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ δ η : ℝ, 0 < δ → δ < D → δ < 1 →
      0 ≤ η → η ≤ h / 2 → ∀ {I : Type*} [DecidableEq I]
      (P : Finset I) (m : ℕ) (T : I → Finset Plane),
      P.Nonempty → 0 < m → (P.card : ℝ) ≤ δ ^ (-A) →
      ((P.biUnion T).card : ℝ) ≤ δ ^ (-B) →
      (∀ x ∈ P, (T x).card = m) →
      (∀ x ∈ P, Nonconcentrated δ s (δ ^ (-η)) (T x)) →
      ∃ W ⊆ P.biUnion T,
        (W.card : ℝ) ≤ (4 * δ ^ (-s) / m) * (P.biUnion T).card ∧
        (∀ x ∈ P, δ ^ (η - s) / 8 ≤ ((W ∩ T x).card : ℝ)) ∧
        ∀ x ∈ P, ∀ (z : Plane) (R : ℝ), δ ≤ R →
          (((W ∩ T x).filter (fun l => dist l z ≤ R)).card : ℝ) ≤
            2 * δ ^ (-s - h) * R ^ s := by
  classical
  obtain ⟨DB, hDB, hbudget⟩ := sampling_budget_for_polynomial_families s h A B hs hh
  obtain ⟨DS, hDS, hsmall⟩ := exists_small_power
    (show 0 < h / 2 by positivity) (show (0 : ℝ) < 64 by norm_num)
  refine ⟨min DB DS, lt_min hDB hDS, ?_⟩
  intro δ η hδ hδD hδ1 hη hηh I inst P m T hP hm hPcap hUcap hcard hNC
  have hC : 1 ≤ δ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1.le (by linarith)
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hM : (m : ℝ) ≤ δ ^ (-s)
  · refine ⟨P.biUnion T, Finset.Subset.refl _, ?_, ?_, ?_⟩
    · apply le_mul_of_one_le_left (Nat.cast_nonneg _)
      apply (le_div_iff₀ hmpos).mpr
      nlinarith [Real.rpow_pos_of_pos hδ (-s)]
    · intro x hx
      rw [Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem T hx)]
      have hne : (T x).Nonempty := Finset.card_pos.mp (by simpa only [hcard x hx] using hm)
      have hlow := (hNC x hx).card_lower hδ hδ1.le hne
      rw [hcard x hx] at hlow ⊢
      nlinarith [Real.rpow_pos_of_pos hδ (η - s)]
    · intro x hx z R hδR
      rw [Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem T hx)]
      have hcount := (hNC x hx).count_le hC hs.le z R hδR
      rw [hcard x hx] at hcount
      have hR0 : 0 ≤ R := hδ.le.trans hδR
      have hpow : δ ^ (-s - η) ≤ δ ^ (-s - h) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
      calc
        _ ≤ δ ^ (-η) * R ^ s * m := hcount
        _ ≤ δ ^ (-η) * R ^ s * δ ^ (-s) :=
          mul_le_mul_of_nonneg_left hM (by positivity)
        _ = δ ^ (-s - η) * R ^ s := by
          rw [show -s - η = -s + (-η) by ring, Real.rpow_add hδ]; ring
        _ ≤ 2 * δ ^ (-s - h) * R ^ s := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith [Real.rpow_pos_of_pos hδ (-s - h)]
  · have hsmall' : 64 * δ ^ (h - η) ≤ 1 := by
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith : h / 2 ≤ h - η))
        (by norm_num : (0 : ℝ) ≤ 64)).trans
          (hsmall δ hδ (hδD.trans_le (min_le_right _ _)))
    obtain ⟨W, hWU, hsize, hlow, hcounts⟩ := sample_large_frostman_families
      hδ hδ1.le hη hs.le hs2 hsmall' P hP m T hcard hNC (lt_of_not_ge hM)
      (hbudget δ hδ (hδD.trans_le (min_le_left _ _)) P.card (P.biUnion T).card hPcap hUcap)
    refine ⟨W, hWU, hsize, ?_, hcounts⟩
    intro x hx
    have hpow : δ ^ (η - s) ≤ δ ^ (-s) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
    exact (show δ ^ (η - s) / 8 ≤ δ ^ (-s) / 4 by
      nlinarith [Real.rpow_pos_of_pos hδ (-s)]).trans (hlow x hx)

/-- Separating each row of one global sample keeps a common exact mass.
All chosen rows remain subsets of that same global sample. -/
theorem separate_sampled_families {I : Type*} [DecidableEq I]
    {δ η s h : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 ≤ h)
    (P : Finset I) (T : I → Finset Plane) (W : Finset Plane)
    (hlow : ∀ x ∈ P, δ ^ (η - s) / 8 ≤ ((W ∩ T x).card : ℝ))
    (hcounts : ∀ x ∈ P, ∀ (z : Plane) (R : ℝ), δ ≤ R →
      (((W ∩ T x).filter (fun l => dist l z ≤ R)).card : ℝ) ≤
        2 * δ ^ (-s - h) * R ^ s) :
    ∃ (m' : ℕ) (S : I → Finset Plane), 0 < m' ∧
      δ ^ (η + h - s) / 32 ≤ (m' : ℝ) ∧
      ∀ x ∈ P, S x ⊆ W ∩ T x ∧ (S x).card = m' ∧
        (∀ l ∈ S x, ∀ l' ∈ S x, l ≠ l' → δ ≤ dist l l') ∧
        Nonconcentrated δ s (64 * δ ^ (-η - 2 * h)) (S x) := by
  classical
  let D := 2 * δ ^ (-h)
  let z := δ ^ (η + h - s) / 16
  let m' := max 1 ⌊z⌋₊
  have hD : 1 ≤ D := by
    have hp := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (neg_nonpos.mpr hh)
    dsimp [D]
    linarith
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hzpos : 0 < z := by dsimp [z]; positivity
  have hm'pos : 0 < m' := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hm'low : δ ^ (η + h - s) / 32 ≤ (m' : ℝ) := by
    have hf := Nat.lt_floor_add_one z
    have h1 : (1 : ℝ) ≤ m' := by exact_mod_cast le_max_left 1 ⌊z⌋₊
    have hfl : (⌊z⌋₊ : ℝ) ≤ m' := by exact_mod_cast le_max_right 1 ⌊z⌋₊
    dsimp [z] at hf
    nlinarith
  have hchoose (x : I) (hx : x ∈ P) :
      ∃ V : Finset Plane, V ⊆ W ∩ T x ∧ V.card = m' ∧
        (∀ l ∈ V, ∀ l' ∈ V, l ≠ l' → δ ≤ dist l l') := by
    have hne : (W ∩ T x).Nonempty := Finset.card_pos.mp (by
      have : (0 : ℝ) < (W ∩ T x).card :=
        (by positivity : 0 < δ ^ (η - s) / 8).trans_le (hlow x hx)
      exact_mod_cast this)
    have hlocal (l : Plane) (_hl : l ∈ W ∩ T x) :
        (((W ∩ T x).filter (fun v => dist v l ≤ δ)).card : ℝ) ≤ D := by
      have hc := hcounts x hx l δ le_rfl
      have he : 2 * δ ^ (-s - h) * δ ^ s = D := by
        dsimp [D]
        rw [mul_assoc, ← Real.rpow_add hδ]
        congr 1
        congr 1
        ring
      simpa only [he] using hc
    obtain ⟨Q, hQsub, hQ, hQmass, hQsep⟩ :=
      separated_subset_of_local_bound (W ∩ T x) hne hδ.le hD hlocal
    have hzD : z * D = δ ^ (η - s) / 8 := by
      dsimp [z, D]
      have hp : δ ^ (η + h - s) * δ ^ (-h) = δ ^ (η - s) := by
        rw [← Real.rpow_add hδ]; congr 1; ring
      nlinarith [hp]
    have hzQ : z ≤ (Q.card : ℝ) := by
      apply (mul_le_mul_iff_right₀ hDpos).mp
      rw [mul_comm D z, hzD]
      exact (hlow x hx).trans hQmass
    have hm'Q : m' ≤ Q.card := max_le hQ.card_pos (Nat.floor_le_of_le hzQ)
    obtain ⟨V, hVQ, hVcard⟩ := Finset.exists_subset_card_eq hm'Q
    exact ⟨V, hVQ.trans hQsub, hVcard, fun l hl l' hl' hne =>
      hQsep l (hVQ hl) l' (hVQ hl') hne⟩
  have hall : ∀ x : I, ∃ V : Finset Plane,
      x ∈ P → V ⊆ W ∩ T x ∧ V.card = m' ∧
        (∀ l ∈ V, ∀ l' ∈ V, l ≠ l' → δ ≤ dist l l') := by
    intro x
    by_cases hx : x ∈ P
    · obtain ⟨V, hV⟩ := hchoose x hx
      exact ⟨V, fun _ => hV⟩
    · exact ⟨∅, fun h => False.elim (hx h)⟩
  choose S hS using hall
  refine ⟨m', S, hm'pos, hm'low, ?_⟩
  intro x hx
  obtain ⟨hsub, hcard, hsep⟩ := hS x hx
  refine ⟨hsub, hcard, hsep, ?_⟩
  intro q R hδR hR1
  have hR0 : 0 ≤ R := hδ.le.trans hδR
  have hmass : δ ^ (-s) ≤ 32 * δ ^ (-η - h) * m' := by
    have hh := mul_le_mul_of_nonneg_left hm'low
      (show 0 ≤ 32 * δ ^ (-η - h) by positivity)
    have he : (32 * δ ^ (-η - h)) * (δ ^ (η + h - s) / 32) = δ ^ (-s) := by
      have hp : δ ^ (-η - h) * δ ^ (η + h - s) = δ ^ (-s) := by
        rw [← Real.rpow_add hδ]; congr 1; ring
      rw [← hp]
      ring
    simpa only [he] using hh
  calc
    _ ≤ (((W ∩ T x).filter (fun l => dist l q ≤ R)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hsub))
    _ ≤ 2 * δ ^ (-s - h) * R ^ s := hcounts x hx q R hδR
    _ = (2 * δ ^ (-h) * R ^ s) * δ ^ (-s) := by
      rw [show -s - h = -h + (-s) by ring, Real.rpow_add hδ]; ring
    _ ≤ (2 * δ ^ (-h) * R ^ s) * (32 * δ ^ (-η - h) * m') :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (64 * δ ^ (-η - 2 * h)) * R ^ s * (S x).card := by
      rw [hcard]
      have hp : δ ^ (-h) * δ ^ (-η - h) = δ ^ (-η - 2 * h) := by
        rw [← Real.rpow_add hδ]; congr 1; ring
      rw [← hp]
      ring

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
