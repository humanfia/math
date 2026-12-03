import Mathlib
import Submission.Obl.br3_rw_critical_endpoint.Coarse
import Submission.Obl.br3_rw_critical_endpoint.Light

/-!
# Heavy parts force many lines

If the lines lying in heavy cells of side `h` carry a fixed share of the
incidences, then the union has at least `Tg * m` lines, for the thresholds used
in the bootstrap: at fine scales through the coarse configuration and the
endpoint bound, at coarse scales through a single fiber.
-/

namespace Submission.Obl.br3_rw_critical_endpoint.Boot

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)

/-- Points whose fiber meets `H` in at least `θ m` lines. -/
lemma rich_points {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ} {θ : ℝ}
    (H : Finset Plane) (hθ : 0 ≤ θ) (hT : ∀ p ∈ P, (T p).card = m) (hm : (0 : ℝ) < m)
    (hW : 2 * θ * P.card * m ≤ ∑ p ∈ P, ((T p ∩ H).card : ℝ)) :
    θ * P.card ≤ ((P.filter (fun p => θ * m ≤ ((T p ∩ H).card : ℝ))).card : ℝ) := by
  classical
  set Ph := P.filter (fun p => θ * m ≤ ((T p ∩ H).card : ℝ))
  have hsplit := Finset.sum_filter_add_sum_filter_not P
    (fun p => θ * m ≤ ((T p ∩ H).card : ℝ)) (fun p => ((T p ∩ H).card : ℝ))
  have h1 : ∑ p ∈ Ph, ((T p ∩ H).card : ℝ) ≤ Ph.card * m := by
    calc
      _ ≤ ∑ _p ∈ Ph, (m : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := T p) (s₂ := H))
        rw [hT p (Finset.mem_filter.mp hp).1] at this
        exact_mod_cast this
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ p ∈ P.filter (fun p => ¬ θ * m ≤ ((T p ∩ H).card : ℝ)),
      ((T p ∩ H).card : ℝ) ≤ P.card * (θ * m) := by
    calc
      _ ≤ ∑ _p ∈ P.filter (fun p => ¬ θ * m ≤ ((T p ∩ H).card : ℝ)), θ * m :=
        Finset.sum_le_sum (fun p hp => (not_le.mp (Finset.mem_filter.mp hp).2).le)
      _ = ((P.filter (fun p => ¬ θ * m ≤ ((T p ∩ H).card : ℝ))).card : ℝ) * (θ * m) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ P.card * (θ * m) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_filter_le _ _
  have h3 : θ * P.card * m ≤ Ph.card * m := by linarith
  exact le_of_mul_le_mul_right h3 hm

lemma box_of_union {ρ η s : ℝ} {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hcfg : Cfg ρ η s P m T) : ∀ l ∈ P.biUnion T, |l 0| ≤ 1 ∧ |l 1| ≤ 1 := by
  classical
  intro l hl
  obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
  exact (hcfg.fiber x hx).2.1 l hl

/-- Heavy part at a fine scale: through the coarse configuration. -/
theorem heavy_fine {s a ηa ρa ca : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hB : ∀ ρ : ℝ, 0 < ρ → ρ < ρa → ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Cfg ρ ηa s P m T → ca * ρ ^ (-1 + a) * m ≤ ((P.biUnion T).card : ℝ))
    (hca : 0 < ca)
    {δ η h θinv Tg : ℝ} {J : ℕ} {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hcfg : Cfg δ η s P m T) (hδ : 0 < δ) (hδ1 : δ < 1) (hη : 0 ≤ η)
    (hδh : δ ≤ h) (h3 : 3 * h < ρa) (hθ : 1 ≤ θinv) (hJ1 : 1 ≤ J)
    (hPJ : P.card < 2 ^ J) (hmJ : m < 2 ^ J)
    (hloss : 128 * ((J : ℝ) * J) * (δ ^ (-η) * θinv) ≤ (3 * h) ^ (-ηa))
    (H : Finset Plane) (hHU : H ⊆ P.biUnion T)
    (hheavy : ∀ l ∈ H,
      Tg * m * (128 * J) * (3 * h) ^ (1 - a) * h ^ s * δ ^ (-η) * θinv / ca ≤
        (((P.biUnion T).filter (fun z => cell h z = cell h l)).card : ℝ))
    (hW : 2 * (1 / θinv) * P.card * m ≤ ∑ p ∈ P, ((T p ∩ H).card : ℝ)) (hTg : 0 ≤ Tg) :
    Tg * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  have hUbox := box_of_union hcfg
  obtain ⟨hPne, hPbox, hPsep, hPfrost, hmpos, hfib⟩ := hcfg
  set θ := 1 / θinv with hθdef
  have hθinv0 : 0 < θinv := by linarith
  have hθpos : 0 < θ := by positivity
  have hθθ : θ * θinv = 1 := by rw [hθdef]; field_simp
  have hm : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hh : 0 < h := hδ.trans_le hδh
  have hL1 : 1 ≤ δ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1.le (by linarith)
  set Ph := P.filter (fun p => θ * m ≤ ((T p ∩ H).card : ℝ))
  have hPh := rich_points H hθpos.le (fun p hp => (hfib p hp).1) hm hW
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr hPne
  have hPhpos : (0 : ℝ) < Ph.card := lt_of_lt_of_le (mul_pos hθpos hPpos) hPh
  have hPhne : Ph.Nonempty := Finset.card_pos.mp (by exact_mod_cast hPhpos)
  set A' := δ ^ (-η) * θinv with hA'def
  have hA' : 1 ≤ A' := one_le_mul_of_one_le_of_one_le hL1 hθ
  have hPP : (P.card : ℝ) ≤ θinv * Ph.card := by
    have := mul_le_mul_of_nonneg_left hPh hθinv0.le
    rw [← mul_assoc, mul_comm θinv θ, hθθ, one_mul] at this
    exact this
  have hcb := coarse_bound hs hs1 hB hca.le (δ := δ) (h := h) (A := A') (μ := θ * m) (J := J)
    hδ hδh h3 hA' (mul_pos hθpos hm) hJ1 hloss Ph hPhne
    (fun x hx => hPbox x (Finset.mem_filter.mp hx).1)
    ((Finset.card_le_card (Finset.filter_subset _ _)).trans_lt hPJ)
    (by
      intro z r hr
      rcases le_or_gt r 1 with hr1 | hr1
      · have h1 := hPfrost z r hr hr1
        have h2 : ((Ph.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
            ((P.filter (fun x => dist x z ≤ r)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        calc
          _ ≤ δ ^ (-η) * r ^ (2 - s) * P.card := h2.trans h1
          _ ≤ δ ^ (-η) * r ^ (2 - s) * (θinv * Ph.card) :=
            mul_le_mul_of_nonneg_left hPP (mul_nonneg (Real.rpow_pos_of_pos hδ _).le
              (Real.rpow_nonneg (by linarith) _))
          _ = A' * r ^ (2 - s) * Ph.card := by rw [hA'def]; ring
      · have hr2 : 1 ≤ r ^ (2 - s) := Real.one_le_rpow hr1.le (by linarith)
        calc
          ((Ph.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ Ph.card := by
            exact_mod_cast Finset.card_filter_le _ _
          _ = 1 * 1 * Ph.card := by ring
          _ ≤ A' * r ^ (2 - s) * Ph.card := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            exact mul_le_mul hA' hr2 zero_le_one (by linarith))
    (fun p => T p ∩ H) H (fun l hl => hUbox l (hHU hl))
    (by
      intro p hp
      obtain ⟨hpP, hpθ⟩ := Finset.mem_filter.mp hp
      obtain ⟨hcard, hbox, hsep, hfr, hinc⟩ := hfib p hpP
      refine ⟨Finset.inter_subset_right, ?_, hpθ, ?_, ?_⟩
      · exact (Finset.card_le_card Finset.inter_subset_left).trans_lt (hcard ▸ hmJ)
      · intro z r hr
        have hμ : A' * r ^ s * (θ * m) = δ ^ (-η) * r ^ s * m := by
          rw [hA'def]
          calc δ ^ (-η) * θinv * r ^ s * (θ * m) = δ ^ (-η) * r ^ s * m * (θ * θinv) := by ring
            _ = _ := by rw [hθθ, mul_one]
        rw [hμ]
        rcases le_or_gt r 1 with hr1 | hr1
        · have h1 := hfr z r hr hr1
          rw [hcard] at h1
          calc
            (((T p ∩ H).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
                (((T p).filter (fun l => dist l z ≤ r)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card
                (Finset.filter_subset_filter _ Finset.inter_subset_left)
            _ ≤ _ := h1
        · have hr2 : 1 ≤ r ^ s := Real.one_le_rpow hr1.le hs.le
          calc
            (((T p ∩ H).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ (T p).card := by
              exact_mod_cast (Finset.card_filter_le _ _).trans
                (Finset.card_le_card Finset.inter_subset_left)
            _ = 1 * 1 * m := by rw [hcard]; ring
            _ ≤ δ ^ (-η) * r ^ s * m := by
              apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
              exact mul_le_mul hL1 hr2 zero_le_one (by linarith)
      · intro l hl
        exact hinc l (Finset.mem_of_mem_inter_left hl))
  have hheavy' := card_ge_of_heavy_cells (P.biUnion T) H hheavy
  set β := Tg * m * (128 * J) * (3 * h) ^ (1 - a) * h ^ s * δ ^ (-η) * θinv / ca
  set X := ca * (3 * h) ^ (-1 + a) / (128 * J * A' * h ^ s)
  have hβ0 : 0 ≤ β := by positivity
  have huv : (3 * h) ^ (1 - a) * (3 * h) ^ (-1 + a) = 1 := by
    rw [← Real.rpow_add (by positivity)]
    simp
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hhs : 0 < h ^ s := Real.rpow_pos_of_pos hh s
  have hL0 : 0 < δ ^ (-η) := Real.rpow_pos_of_pos hδ _
  have hid : β * X = Tg * m * ((3 * h) ^ (1 - a) * (3 * h) ^ (-1 + a)) := by
    simp only [β, X, hA'def]
    field_simp
  rw [huv, mul_one] at hid
  calc
    Tg * m = β * X := hid.symm
    _ ≤ β * (H.image (cell h)).card := mul_le_mul_of_nonneg_left hcb hβ0
    _ ≤ _ := hheavy'

/-- Heavy part at a coarse scale: a single rich fiber meets many heavy cells. -/
theorem heavy_coarse {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    {δ η h θinv Tg : ℝ} {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hcfg : Cfg δ η s P m T) (hδ : 0 < δ) (hδh : δ ≤ h) (hh1 : 2 * h ≤ 1) (hθ : 1 ≤ θinv)
    (H : Finset Plane)
    (hheavy : ∀ l ∈ H, 2 * (Tg * m) * h ^ s * δ ^ (-η) * θinv ≤
      (((P.biUnion T).filter (fun z => cell h z = cell h l)).card : ℝ))
    (hW : 2 * (1 / θinv) * P.card * m ≤ ∑ p ∈ P, ((T p ∩ H).card : ℝ)) :
    Tg * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  obtain ⟨hPne, hPbox, hPsep, hPfrost, hmpos, hfib⟩ := hcfg
  set θ := 1 / θinv with hθdef
  have hθinv0 : 0 < θinv := by linarith
  have hθpos : 0 < θ := by positivity
  have hθθ : θ * θinv = 1 := by rw [hθdef]; field_simp
  have hm : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hh : 0 < h := hδ.trans_le hδh
  have hPh := rich_points H hθpos.le (fun p hp => (hfib p hp).1) hm hW
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr hPne
  have hPhpos : (0 : ℝ) <
      ((P.filter (fun p => θ * m ≤ ((T p ∩ H).card : ℝ))).card : ℝ) :=
    lt_of_lt_of_le (mul_pos hθpos hPpos) hPh
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by exact_mod_cast hPhpos)
  obtain ⟨hpP, hpθ⟩ := Finset.mem_filter.mp hp
  obtain ⟨hcard, hbox, hsep, hfr, hinc⟩ := hfib p hpP
  set L := T p ∩ H
  have hmass : ∀ c ∈ L.image (cell h),
      ((L.filter (fun z => cell h z = c)).card : ℝ) ≤ 2 * δ ^ (-η) * h ^ s * m := by
    intro c hc
    obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.mp hc
    have hsub : L.filter (fun z => cell h z = cell h l₀) ⊆
        (T p).filter (fun z => dist z l₀ ≤ 2 * h) := by
      intro z hz
      obtain ⟨hzL, hzc⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_inter_left hzL,
        (dist_lt_of_cell_eq hh hzc).le⟩
    have h1 := hfr l₀ (2 * h) (by linarith) hh1
    rw [hcard] at h1
    have h2 : (2 * h) ^ s ≤ 2 * h ^ s := by
      rw [Real.mul_rpow (by norm_num) hh.le]
      exact mul_le_mul_of_nonneg_right (two_rpow_le_two hs1.le)
        (Real.rpow_nonneg hh.le _)
    have hL0 : 0 ≤ δ ^ (-η) := (Real.rpow_pos_of_pos hδ _).le
    calc
      _ ≤ (((T p).filter (fun z => dist z l₀ ≤ 2 * h)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ ≤ δ ^ (-η) * (2 * h) ^ s * m := h1
      _ ≤ δ ^ (-η) * (2 * h ^ s) * m := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left h2 hL0
      _ = _ := by ring
  have hcells := card_le_cells_mul L hmass
  have hLH : (L.image (cell h)).card ≤ (H.image (cell h)).card :=
    Finset.card_le_card (Finset.image_subset_image Finset.inter_subset_right)
  have hheavy' := card_ge_of_heavy_cells (P.biUnion T) H hheavy
  have hTg : 0 ≤ Tg ∨ Tg < 0 := le_or_gt 0 Tg
  rcases hTg with hTg | hTg
  · have hM : 0 ≤ 2 * δ ^ (-η) * h ^ s * m := by positivity
    calc
      Tg * m = Tg * θinv * (θ * m) := by
        calc Tg * m = Tg * m * (θ * θinv) := by rw [hθθ, mul_one]
          _ = _ := by ring
      _ ≤ Tg * θinv * L.card := mul_le_mul_of_nonneg_left hpθ (by positivity)
      _ ≤ Tg * θinv * ((L.image (cell h)).card * (2 * δ ^ (-η) * h ^ s * m)) :=
        mul_le_mul_of_nonneg_left hcells (by positivity)
      _ ≤ Tg * θinv * ((H.image (cell h)).card * (2 * δ ^ (-η) * h ^ s * m)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hM
        exact_mod_cast hLH
      _ = 2 * (Tg * m) * h ^ s * δ ^ (-η) * θinv * (H.image (cell h)).card := by ring
      _ ≤ _ := hheavy'
  · have : Tg * m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hTg.le hm.le
    exact this.trans (Nat.cast_nonneg _)

end Submission.Obl.br3_rw_critical_endpoint.Boot
