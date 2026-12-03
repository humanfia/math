/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/Localized/CoarseGen.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Mathlib
import Submission.Obl.br3_rw_critical_endpoint.Coarse

/-!
# A coarse configuration bound at general dimensions

`LCfg ρ η s d P m T` is the configuration predicate `C` of the frozen statements of
this branch of the tree: points at dimension `d`, attached line sets at dimension `s`.
`coarse_bound_gen` turns an estimate `ca * ρ^(-b+α) * m ≤ #(union)` for all such
configurations into a lower bound for the number of occupied `h`-cells of an
arbitrary family of fine lines, exactly as accepted o077's `Boot.coarse_bound`
does at the endpoint dimensions `(s, 2 - s)` and exponent `1`.

Adapted from the proof of `Submission.Obl.br3_rw_critical_endpoint.Boot.coarse_bound`
(accepted obligation o077, file `Submission/Obl/br3_rw_critical_endpoint/Coarse.lean`),
generalized from the point dimension `2 - s` and the exponent `-1 + a` to an
arbitrary point dimension `d ≤ 2` and exponent `-b + α`. Its cell, selection and
representative lemmas are imported, not copied.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_critical_endpoint.Boot
  (cell select_cells cellRep cellRep_spec cellRep_mem_image SameRes dist_lt_of_cell_eq
    coord_close_of_cell_eq cells_near_card rep_sep card_image_rep card_filter_image_le
    two_rpow_le two_rpow_le_two)

/-- The hypotheses `C ρ η s d P m T` of the frozen statements. -/
structure LCfg (ρ η s d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane) :
    Prop where
  nonempty : P.Nonempty
  box : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1
  sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y
  frost : ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
    ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card
  mpos : 0 < m
  fiber : ∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
    (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
    (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * (T x).card) ∧
    (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)

/-- The coarse configuration bound at general dimensions `(s, d)` and exponent `b`. -/
theorem coarse_bound_gen {s d b α ηa ρa ca : ℝ} (hs1 : s ≤ 1) (hd2 : d ≤ 2)
    (hB : ∀ ρ : ℝ, 0 < ρ → ρ < ρa → ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      LCfg ρ ηa s d P m T → ca * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ))
    (hca : 0 ≤ ca)
    {δ h A μ : ℝ} {J : ℕ} (hδ : 0 < δ) (hδh : δ ≤ h) (h3 : 3 * h < ρa)
    (hA : 1 ≤ A) (hμ : 0 < μ) (hJ : 1 ≤ J)
    (hloss : 128 * ((J : ℝ) * J) * A ≤ (3 * h) ^ (-ηa))
    (P : Finset Plane) (hP : P.Nonempty)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPcard : P.card < 2 ^ J)
    (hPfrost : ∀ (z : Plane) (r : ℝ), δ ≤ r →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ A * r ^ d * P.card)
    (L : Plane → Finset Plane) (V : Finset Plane)
    (hVbox : ∀ l ∈ V, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hL : ∀ p ∈ P, L p ⊆ V ∧ (L p).card < 2 ^ J ∧ μ ≤ (L p).card ∧
      (∀ (z : Plane) (r : ℝ), δ ≤ r →
        (((L p).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ A * r ^ s * μ) ∧
      (∀ l ∈ L p, |p 1 - l 0 * p 0 - l 1| ≤ δ)) :
    ca * (3 * h) ^ (-b + α) / (128 * J * A * h ^ s) ≤ ((V.image (cell h)).card : ℝ) := by
  classical
  have hh : 0 < h := hδ.trans_le hδh
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJpos : (0 : ℝ) < J := by linarith
  have hhs : 0 < h ^ s := Real.rpow_pos_of_pos hh s
  ------------------------------------------------------------------
  -- points: one residue class and one dyadic population of cells
  obtain ⟨C₀, k₀, hC₀sub, hC₀mass, hC₀res, hC₀card⟩ := select_cells P (h := h) J hPcard
  let repP := cellRep P h
  have hrepP : ∀ c ∈ C₀, repP c ∈ P ∧ cell h (repP c) = c :=
    fun c hc => cellRep_mem_image (hC₀sub hc)
  let Pc := C₀.image repP
  have hPc_card : Pc.card = C₀.card := card_image_rep repP (fun c hc => (hrepP c hc).2)
  have hPcP : Pc ⊆ P := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    exact (hrepP c hc).1
  ------------------------------------------------------------------
  -- lines: the same selection in each fiber
  have hsel : ∀ p, ∃ (C : Finset (ℤ × ℤ)) (k : ℕ), (L p).card < 2 ^ J →
      (C ⊆ (L p).image (cell h) ∧
        (∀ c ∈ C, 2 ^ k ≤ ((L p).filter (fun x => cell h x = c)).card ∧
          ((L p).filter (fun x => cell h x = c)).card < 2 ^ (k + 1)) ∧
        (∀ c ∈ C, ∀ c' ∈ C, SameRes c c') ∧
        ((L p).card : ℝ) ≤ 16 * J * 2 ^ (k + 1) * C.card) := by
    intro p
    by_cases hp : (L p).card < 2 ^ J
    · obtain ⟨C, k, h1⟩ := select_cells (L p) (h := h) J hp
      exact ⟨C, k, fun _ => h1⟩
    · exact ⟨∅, 0, fun h' => absurd h' hp⟩
  choose Cl kl hCl using hsel
  let repV := cellRep V h
  have hrepV : ∀ p ∈ P, ∀ c ∈ Cl p, repV c ∈ V ∧ cell h (repV c) = c := by
    intro p hp c hc
    have hsub := (hCl p (hL p hp).2.1).1 hc
    obtain ⟨l, hl, hlc⟩ := Finset.mem_image.mp hsub
    exact cellRep_spec ⟨l, (hL p hp).1 hl, hlc⟩
  let Tc : Plane → Finset Plane := fun p => (Cl p).image repV
  have hTc_card : ∀ p ∈ P, (Tc p).card = (Cl p).card :=
    fun p hp => card_image_rep repV (fun c hc => (hrepV p hp c hc).2)
  -- each fiber has many cells
  have hTc_lower : ∀ p ∈ P, 1 / (64 * J * A * h ^ s) ≤ ((Tc p).card : ℝ) := by
    intro p hp
    obtain ⟨hLV, hLJ, hμL, hLfrost, hLinc⟩ := hL p hp
    obtain ⟨hCsub, hCmass, hCres, hCcard⟩ := hCl p hLJ
    rw [hTc_card p hp]
    have hLpos : (0 : ℝ) < (L p).card := hμ.trans_le hμL
    have hCpos : 0 < (Cl p).card := by
      by_contra h0
      have : (Cl p).card = 0 := by omega
      rw [this] at hCcard
      simp only [CharP.cast_eq_zero, mul_zero] at hCcard
      linarith
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hCpos
    obtain ⟨l₀, hl₀, hl₀c⟩ := Finset.mem_image.mp (hCsub hc)
    -- the population of a cell is at most `2 A h^s μ`
    have hmass_le : (((L p).filter (fun x => cell h x = c)).card : ℝ) ≤ 2 * A * h ^ s * μ := by
      have hsub : (L p).filter (fun x => cell h x = c) ⊆
          (L p).filter (fun x => dist x l₀ ≤ 2 * h) := by
        intro x hx
        obtain ⟨hxL, hxc⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxL,
          (dist_lt_of_cell_eq hh (hxc.trans hl₀c.symm)).le⟩
      have h1 := hLfrost l₀ (2 * h) (by linarith)
      have h2 : (2 * h) ^ s ≤ 2 * h ^ s := by
        rw [Real.mul_rpow (by norm_num) hh.le]
        exact mul_le_mul_of_nonneg_right (two_rpow_le_two hs1) hhs.le
      calc
        _ ≤ (((L p).filter (fun x => dist x l₀ ≤ 2 * h)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        _ ≤ A * (2 * h) ^ s * μ := h1
        _ ≤ A * (2 * h ^ s) * μ := by
          apply mul_le_mul_of_nonneg_right _ hμ.le
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = _ := by ring
    have hk : (2 : ℝ) ^ kl p ≤ 2 * A * h ^ s * μ :=
      le_trans (by exact_mod_cast (hCmass c hc).1) hmass_le
    have hmain : μ ≤ 32 * J * (2 : ℝ) ^ kl p * (Cl p).card := by
      have := hμL.trans hCcard
      calc μ ≤ 16 * J * 2 ^ (kl p + 1) * (Cl p).card := this
        _ = 32 * J * (2 : ℝ) ^ kl p * (Cl p).card := by rw [pow_succ]; ring
    have hden : 0 < 64 * J * A * h ^ s := by positivity
    rw [div_le_iff₀ hden]
    have hC0 : (0 : ℝ) ≤ (Cl p).card := Nat.cast_nonneg _
    calc
      (1 : ℝ) = μ / μ := (div_self hμ.ne').symm
      _ ≤ (32 * J * (2 : ℝ) ^ kl p * (Cl p).card) / μ :=
        div_le_div_of_nonneg_right hmain hμ.le
      _ ≤ (32 * J * (2 * A * h ^ s * μ) * (Cl p).card) / μ := by
        apply div_le_div_of_nonneg_right _ hμ.le
        apply mul_le_mul_of_nonneg_right _ hC0
        exact mul_le_mul_of_nonneg_left hk (by positivity)
      _ = ((Cl p).card : ℝ) * (64 * J * A * h ^ s) := by
        field_simp
        ring
  have hTc_upper : ∀ p ∈ P, (Tc p).card < 2 ^ J := by
    intro p hp
    rw [hTc_card p hp]
    obtain ⟨hCsub, -⟩ := hCl p (hL p hp).2.1
    exact (Finset.card_le_card hCsub).trans_lt
      (Finset.card_image_le.trans_lt (hL p hp).2.1)
  ------------------------------------------------------------------
  -- a common dyadic fiber size
  have hPc_ne : Pc.Nonempty := by
    have hPpos : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr hP
    have : 0 < C₀.card := by
      by_contra h0
      have : C₀.card = 0 := by omega
      rw [this] at hC₀card
      simp only [CharP.cast_eq_zero, mul_zero] at hC₀card
      linarith
    rw [← Finset.card_pos, hPc_card]
    exact this
  let g : Plane → ℕ := fun p => Nat.log 2 (Tc p).card
  have hg : ∀ p ∈ Pc, g p ∈ Finset.range J := by
    intro p hp
    have hpP := hPcP hp
    have hpos : 0 < (Tc p).card := by
      have := hTc_lower p hpP
      have h0 : (0 : ℝ) < 1 / (64 * J * A * h ^ s) := by positivity
      exact_mod_cast h0.trans_le this
    exact Finset.mem_range.mpr (Nat.log_lt_of_lt_pow hpos.ne' (hTc_upper p hpP))
  have hrange_ne : (Finset.range J).Nonempty := ⟨0, Finset.mem_range.mpr hJ⟩
  have hb : (Finset.range J).card • ((Pc.card : ℝ) / J) ≤ (Pc.card : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hJpos.ne']
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hg hrange_ne hb
  let Pc' := Pc.filter (fun p => g p = i₀)
  have hPc'_card : (Pc.card : ℝ) ≤ J * Pc'.card := by
    have := (div_le_iff₀' hJpos).mp hi₀
    linarith
  have hPc'P : Pc' ⊆ P := (Finset.filter_subset _ _).trans hPcP
  let mc : ℕ := 2 ^ i₀
  have hmc_pos : 0 < mc := by positivity
  have hTc_mc : ∀ p ∈ Pc', mc ≤ (Tc p).card ∧ (Tc p).card < 2 * mc := by
    intro p hp
    obtain ⟨hpPc, hgp⟩ := Finset.mem_filter.mp hp
    have hpP := hPcP hpPc
    have hpos : 0 < (Tc p).card := by
      have := hTc_lower p hpP
      have h0 : (0 : ℝ) < 1 / (64 * J * A * h ^ s) := by positivity
      exact_mod_cast h0.trans_le this
    have h1 := Nat.pow_log_le_self 2 hpos.ne'
    have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Tc p).card
    change Nat.log 2 (Tc p).card = i₀ at hgp
    rw [hgp] at h1 h2
    refine ⟨h1, ?_⟩
    calc (Tc p).card < 2 ^ (i₀ + 1) := h2
      _ = 2 * mc := by rw [pow_succ]; ring
  ------------------------------------------------------------------
  -- pruning to the exact common size
  have hprune : ∀ p, ∃ T' : Finset Plane, T' ⊆ Tc p ∧ (p ∈ Pc' → T'.card = mc) := by
    intro p
    by_cases hp : p ∈ Pc'
    · obtain ⟨T', hT', hcard⟩ := Finset.exists_subset_card_eq (hTc_mc p hp).1
      exact ⟨T', hT', fun _ => hcard⟩
    · exact ⟨∅, Finset.empty_subset _, fun h' => absurd h' hp⟩
  choose Tp hTp using hprune
  ------------------------------------------------------------------
  -- the coarse configuration at scale `3 h`
  have hloss1 : 128 * (J : ℝ) * A ≤ (3 * h) ^ (-ηa) := by
    refine le_trans ?_ hloss
    have : (J : ℝ) ≤ J * J := le_mul_of_one_le_right hJpos.le hJr
    have hA0 : 0 ≤ A := by linarith
    nlinarith
  have hcfg : LCfg (3 * h) ηa s d Pc' mc Tp := by
    refine ⟨?_, ?_, ?_, ?_, hmc_pos, ?_⟩
    · -- nonempty
      rw [← Finset.card_pos]
      have hPc_pos : (0 : ℝ) < Pc.card := by exact_mod_cast Finset.card_pos.mpr hPc_ne
      have : (0 : ℝ) < Pc'.card := by
        by_contra h0
        push Not at h0
        have := mul_le_mul_of_nonneg_left h0 hJpos.le
        linarith
      exact_mod_cast this
    · intro x hx
      exact hPbox x (hPc'P hx)
    · intro x hx y hy hxy
      exact rep_sep hh hC₀res repP (fun c hc => (hrepP c hc).2) x
        (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
    · -- normalized point counts
      intro z r hr hr1
      have h2h : 2 * h ≤ r := by linarith
      have hnear := cells_near_card hh (fun c hc => (hC₀mass c hc).1) repP
        (fun c hc => (hrepP c hc).2) z h2h
      have hfr := hPfrost z (2 * r) (by linarith)
      have hrpos : 0 < r := by linarith
      have h2r : (2 * r) ^ d ≤ 4 * r ^ d := by
        rw [Real.mul_rpow (by norm_num) hrpos.le]
        exact mul_le_mul_of_nonneg_right (two_rpow_le hd2)
          (Real.rpow_nonneg hrpos.le _)
      have hPcount : (P.card : ℝ) ≤ 32 * J * 2 ^ k₀ * Pc.card := by
        rw [hPc_card]
        calc (P.card : ℝ) ≤ 16 * J * 2 ^ (k₀ + 1) * C₀.card := hC₀card
          _ = _ := by rw [pow_succ]; ring
      have hk0 : (0 : ℝ) < 2 ^ k₀ := by positivity
      have hD : ((C₀.filter (fun c => dist (repP c) z ≤ r)).card : ℝ) ≤
          128 * J * A * r ^ d * Pc.card := by
        have hmul : ((C₀.filter (fun c => dist (repP c) z ≤ r)).card : ℝ) * 2 ^ k₀ ≤
            (128 * J * A * r ^ d * Pc.card) * 2 ^ k₀ := by
          calc
            _ ≤ ((P.filter (fun x => dist x z ≤ 2 * r)).card : ℝ) := hnear
            _ ≤ A * (2 * r) ^ d * P.card := hfr
            _ ≤ A * (4 * r ^ d) * (32 * J * 2 ^ k₀ * Pc.card) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left h2r (by linarith)) hPcount
                (Nat.cast_nonneg _)
              exact mul_nonneg (by linarith) (by positivity)
            _ = _ := by ring
        exact le_of_mul_le_mul_right hmul hk0
      calc
        ((Pc'.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
            ((Pc.filter (fun x => dist x z ≤ r)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        _ ≤ ((C₀.filter (fun c => dist (repP c) z ≤ r)).card : ℝ) :=
          card_filter_image_le repP z r
        _ ≤ 128 * J * A * r ^ d * Pc.card := hD
        _ ≤ 128 * J * A * r ^ d * (J * Pc'.card) :=
          mul_le_mul_of_nonneg_left hPc'_card (by positivity)
        _ = (128 * ((J : ℝ) * J) * A) * r ^ d * Pc'.card := by ring
        _ ≤ (3 * h) ^ (-ηa) * r ^ d * Pc'.card := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right hloss (by positivity)
    · intro p hp
      have hpP := hPc'P hp
      obtain ⟨hLV, hLJ, hμL, hLfrost, hLinc⟩ := hL p hpP
      obtain ⟨hCsub, hCmass, hCres, hCcard⟩ := hCl p hLJ
      have hTpTc := (hTp p).1
      have hTpcard := (hTp p).2 hp
      refine ⟨hTpcard, ?_, ?_, ?_, ?_⟩
      · intro l hl
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (hTpTc hl)
        exact hVbox _ (hrepV p hpP c hc).1
      · intro l hl l' hl' hne
        exact rep_sep hh hCres repV (fun c hc => (hrepV p hpP c hc).2) l (hTpTc hl)
          l' (hTpTc hl') hne
      · -- normalized line counts
        intro z r hr hr1
        have h2h : 2 * h ≤ r := by linarith
        have hnear := cells_near_card hh (fun c hc => (hCmass c hc).1) repV
          (fun c hc => (hrepV p hpP c hc).2) z h2h
        have hfr := hLfrost z (2 * r) (by linarith)
        have hrpos : 0 < r := by linarith
        have h2r : (2 * r) ^ s ≤ 2 * r ^ s := by
          rw [Real.mul_rpow (by norm_num) hrpos.le]
          exact mul_le_mul_of_nonneg_right (two_rpow_le_two hs1)
            (Real.rpow_nonneg hrpos.le _)
        have hμbound : μ ≤ 32 * J * 2 ^ kl p * (Tc p).card := by
          rw [hTc_card p hpP]
          calc μ ≤ 16 * J * 2 ^ (kl p + 1) * (Cl p).card := hμL.trans hCcard
            _ = _ := by rw [pow_succ]; ring
        have hk0 : (0 : ℝ) < 2 ^ kl p := by positivity
        have hD : ((Cl p |>.filter (fun c => dist (repV c) z ≤ r)).card : ℝ) ≤
            64 * J * A * r ^ s * (Tc p).card := by
          have hmul : ((Cl p |>.filter (fun c => dist (repV c) z ≤ r)).card : ℝ) * 2 ^ kl p ≤
              (64 * J * A * r ^ s * (Tc p).card) * 2 ^ kl p := by
            calc
              _ ≤ (((L p).filter (fun x => dist x z ≤ 2 * r)).card : ℝ) := hnear
              _ ≤ A * (2 * r) ^ s * μ := hfr
              _ ≤ A * (2 * r ^ s) * (32 * J * 2 ^ kl p * (Tc p).card) := by
                apply mul_le_mul (mul_le_mul_of_nonneg_left h2r (by linarith)) hμbound
                  hμ.le
                exact mul_nonneg (by linarith) (by positivity)
              _ = _ := by ring
          exact le_of_mul_le_mul_right hmul hk0
        have hTcmc : ((Tc p).card : ℝ) ≤ 2 * mc := by
          exact_mod_cast (hTc_mc p hp).2.le
        rw [hTpcard]
        calc
          (((Tp p).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
              (((Tc p).filter (fun l => dist l z ≤ r)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hTpTc)
          _ ≤ ((Cl p |>.filter (fun c => dist (repV c) z ≤ r)).card : ℝ) :=
            card_filter_image_le repV z r
          _ ≤ 64 * J * A * r ^ s * (Tc p).card := hD
          _ ≤ 64 * J * A * r ^ s * (2 * mc) :=
            mul_le_mul_of_nonneg_left hTcmc (by positivity)
          _ = (128 * J * A) * r ^ s * mc := by ring
          _ ≤ (3 * h) ^ (-ηa) * r ^ s * mc := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_right hloss1 (by positivity)
      · -- incidence at width `3 h`
        intro l hl
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (hTpTc hl)
        obtain ⟨l₀, hl₀, hl₀c⟩ := Finset.mem_image.mp (hCsub hc)
        have hcl := coord_close_of_cell_eq hh (hl₀c.trans (hrepV p hpP c hc).2.symm)
        have hinc := hLinc l₀ hl₀
        have hp0 := (hPbox p hpP).1
        set q := repV c
        have hprod : |(l₀ 0 - q 0) * p 0| ≤ h := by
          rw [abs_mul]
          calc |l₀ 0 - q 0| * |p 0| ≤ |l₀ 0 - q 0| * 1 :=
                mul_le_mul_of_nonneg_left hp0 (abs_nonneg _)
            _ ≤ h := by linarith [hcl.1]
        calc
          |p 1 - q 0 * p 0 - q 1| =
              |(p 1 - l₀ 0 * p 0 - l₀ 1) + (l₀ 0 - q 0) * p 0 + (l₀ 1 - q 1)| := by
            congr 1; ring
          _ ≤ |p 1 - l₀ 0 * p 0 - l₀ 1| + |(l₀ 0 - q 0) * p 0| + |l₀ 1 - q 1| :=
            abs_add_three _ _ _
          _ ≤ δ + h + h := by linarith [hcl.2]
          _ ≤ 3 * h := by linarith
  ------------------------------------------------------------------
  -- the bound at the coarse scale
  have hbound := hB (3 * h) (by positivity) h3 Pc' mc Tp hcfg
  have hunion : Pc'.biUnion Tp ⊆ (V.image (cell h)).image repV := by
    intro l hl
    obtain ⟨p, hp, hl⟩ := Finset.mem_biUnion.mp hl
    have hpP := hPc'P hp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ((hTp p).1 hl)
    apply Finset.mem_image_of_mem
    obtain ⟨hCsub, -⟩ := hCl p (hL p hpP).2.1
    obtain ⟨l₀, hl₀, hl₀c⟩ := Finset.mem_image.mp (hCsub hc)
    exact Finset.mem_image.mpr ⟨l₀, (hL p hpP).1 hl₀, hl₀c⟩
  have hU : ((Pc'.biUnion Tp).card : ℝ) ≤ ((V.image (cell h)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hunion).trans Finset.card_image_le
  -- the common size is large
  obtain ⟨p₀, hp₀⟩ : Pc'.Nonempty := hcfg.nonempty
  have hmc_lower : 1 / (128 * J * A * h ^ s) ≤ (mc : ℝ) := by
    have h1 := hTc_lower p₀ (hPc'P hp₀)
    have h2 : ((Tc p₀).card : ℝ) ≤ 2 * mc := by exact_mod_cast (hTc_mc p₀ hp₀).2.le
    have : 1 / (128 * J * A * h ^ s) = (1 / (64 * J * A * h ^ s)) / 2 := by
      field_simp; ring
    rw [this]
    linarith
  have hfac : 0 ≤ ca * (3 * h) ^ (-b + α) := mul_nonneg hca (by positivity)
  calc
    ca * (3 * h) ^ (-b + α) / (128 * J * A * h ^ s) =
        ca * (3 * h) ^ (-b + α) * (1 / (128 * J * A * h ^ s)) := by ring
    _ ≤ ca * (3 * h) ^ (-b + α) * mc := mul_le_mul_of_nonneg_left hmc_lower hfac
    _ ≤ _ := hbound.trans hU

/-- The coarse configuration bound with an explicit cap `M` on the number of lines of one
pencil in one `h`-cell. The conclusion counts the actual cells of the pencils:
`ca (3h)^(-b+α) μ / (64 J M) ≤ #cells`, without the Frostman lower bound `1/h^s` for the
number of cells of a pencil. -/
theorem coarse_bound_pop {s d b α ηa ρa ca : ℝ} (hs1 : s ≤ 1) (hd2 : d ≤ 2)
    (hB : ∀ ρ : ℝ, 0 < ρ → ρ < ρa → ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      LCfg ρ ηa s d P m T → ca * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ))
    (hca : 0 ≤ ca)
    {δ h A μ : ℝ} {J : ℕ} (hδ : 0 < δ) (hδh : δ ≤ h) (h3 : 3 * h < ρa)
    (hA : 1 ≤ A) (hμ : 0 < μ) (hJ : 1 ≤ J)
    (hloss : 128 * ((J : ℝ) * J) * A ≤ (3 * h) ^ (-ηa))
    (P : Finset Plane) (hP : P.Nonempty)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPcard : P.card < 2 ^ J)
    (hPfrost : ∀ (z : Plane) (r : ℝ), δ ≤ r →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ A * r ^ d * P.card)
    (L : Plane → Finset Plane) (V : Finset Plane)
    (hVbox : ∀ l ∈ V, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hL : ∀ p ∈ P, L p ⊆ V ∧ (L p).card < 2 ^ J ∧ μ ≤ (L p).card ∧
      (∀ (z : Plane) (r : ℝ), δ ≤ r →
        (((L p).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ A * r ^ s * μ) ∧
      (∀ l ∈ L p, |p 1 - l 0 * p 0 - l 1| ≤ δ))
    {M : ℝ} (hM : 0 < M)
    (hcap : ∀ p ∈ P, ∀ c : ℤ × ℤ, (((L p).filter (fun x => cell h x = c)).card : ℝ) ≤ M) :
    ca * (3 * h) ^ (-b + α) * μ / (64 * J * M) ≤ ((V.image (cell h)).card : ℝ) := by
  classical
  have hh : 0 < h := hδ.trans_le hδh
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJpos : (0 : ℝ) < J := by linarith
  have hhs : 0 < h ^ s := Real.rpow_pos_of_pos hh s
  ------------------------------------------------------------------
  -- points: one residue class and one dyadic population of cells
  obtain ⟨C₀, k₀, hC₀sub, hC₀mass, hC₀res, hC₀card⟩ := select_cells P (h := h) J hPcard
  let repP := cellRep P h
  have hrepP : ∀ c ∈ C₀, repP c ∈ P ∧ cell h (repP c) = c :=
    fun c hc => cellRep_mem_image (hC₀sub hc)
  let Pc := C₀.image repP
  have hPc_card : Pc.card = C₀.card := card_image_rep repP (fun c hc => (hrepP c hc).2)
  have hPcP : Pc ⊆ P := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    exact (hrepP c hc).1
  ------------------------------------------------------------------
  -- lines: the same selection in each fiber
  have hsel : ∀ p, ∃ (C : Finset (ℤ × ℤ)) (k : ℕ), (L p).card < 2 ^ J →
      (C ⊆ (L p).image (cell h) ∧
        (∀ c ∈ C, 2 ^ k ≤ ((L p).filter (fun x => cell h x = c)).card ∧
          ((L p).filter (fun x => cell h x = c)).card < 2 ^ (k + 1)) ∧
        (∀ c ∈ C, ∀ c' ∈ C, SameRes c c') ∧
        ((L p).card : ℝ) ≤ 16 * J * 2 ^ (k + 1) * C.card) := by
    intro p
    by_cases hp : (L p).card < 2 ^ J
    · obtain ⟨C, k, h1⟩ := select_cells (L p) (h := h) J hp
      exact ⟨C, k, fun _ => h1⟩
    · exact ⟨∅, 0, fun h' => absurd h' hp⟩
  choose Cl kl hCl using hsel
  let repV := cellRep V h
  have hrepV : ∀ p ∈ P, ∀ c ∈ Cl p, repV c ∈ V ∧ cell h (repV c) = c := by
    intro p hp c hc
    have hsub := (hCl p (hL p hp).2.1).1 hc
    obtain ⟨l, hl, hlc⟩ := Finset.mem_image.mp hsub
    exact cellRep_spec ⟨l, (hL p hp).1 hl, hlc⟩
  let Tc : Plane → Finset Plane := fun p => (Cl p).image repV
  have hTc_card : ∀ p ∈ P, (Tc p).card = (Cl p).card :=
    fun p hp => card_image_rep repV (fun c hc => (hrepV p hp c hc).2)
  -- each fiber has many cells
  have hTc_lower : ∀ p ∈ P, μ / (32 * J * M) ≤ ((Tc p).card : ℝ) := by
    intro p hp
    obtain ⟨hLV, hLJ, hμL, hLfrost, hLinc⟩ := hL p hp
    obtain ⟨hCsub, hCmass, hCres, hCcard⟩ := hCl p hLJ
    rw [hTc_card p hp]
    have hLpos : (0 : ℝ) < (L p).card := hμ.trans_le hμL
    have hCpos : 0 < (Cl p).card := by
      by_contra h0
      have : (Cl p).card = 0 := by omega
      rw [this] at hCcard
      simp only [CharP.cast_eq_zero, mul_zero] at hCcard
      linarith
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hCpos
    have hk : (2 : ℝ) ^ kl p ≤ M :=
      le_trans (by exact_mod_cast (hCmass c hc).1) (hcap p hp c)
    have hmain : μ ≤ 32 * J * (2 : ℝ) ^ kl p * (Cl p).card := by
      have := hμL.trans hCcard
      calc μ ≤ 16 * J * 2 ^ (kl p + 1) * (Cl p).card := this
        _ = 32 * J * (2 : ℝ) ^ kl p * (Cl p).card := by rw [pow_succ]; ring
    have hden : 0 < 32 * J * M := by positivity
    rw [div_le_iff₀ hden]
    have hC0 : (0 : ℝ) ≤ (Cl p).card := Nat.cast_nonneg _
    calc μ ≤ 32 * J * (2 : ℝ) ^ kl p * (Cl p).card := hmain
      _ ≤ 32 * J * M * (Cl p).card := by
        apply mul_le_mul_of_nonneg_right _ hC0
        exact mul_le_mul_of_nonneg_left hk (by positivity)
      _ = ((Cl p).card : ℝ) * (32 * J * M) := by ring
  have hTc_upper : ∀ p ∈ P, (Tc p).card < 2 ^ J := by
    intro p hp
    rw [hTc_card p hp]
    obtain ⟨hCsub, -⟩ := hCl p (hL p hp).2.1
    exact (Finset.card_le_card hCsub).trans_lt
      (Finset.card_image_le.trans_lt (hL p hp).2.1)
  ------------------------------------------------------------------
  -- a common dyadic fiber size
  have hPc_ne : Pc.Nonempty := by
    have hPpos : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr hP
    have : 0 < C₀.card := by
      by_contra h0
      have : C₀.card = 0 := by omega
      rw [this] at hC₀card
      simp only [CharP.cast_eq_zero, mul_zero] at hC₀card
      linarith
    rw [← Finset.card_pos, hPc_card]
    exact this
  let g : Plane → ℕ := fun p => Nat.log 2 (Tc p).card
  have hg : ∀ p ∈ Pc, g p ∈ Finset.range J := by
    intro p hp
    have hpP := hPcP hp
    have hpos : 0 < (Tc p).card := by
      have := hTc_lower p hpP
      have h0 : (0 : ℝ) < μ / (32 * J * M) := by positivity
      exact_mod_cast h0.trans_le this
    exact Finset.mem_range.mpr (Nat.log_lt_of_lt_pow hpos.ne' (hTc_upper p hpP))
  have hrange_ne : (Finset.range J).Nonempty := ⟨0, Finset.mem_range.mpr hJ⟩
  have hb : (Finset.range J).card • ((Pc.card : ℝ) / J) ≤ (Pc.card : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hJpos.ne']
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hg hrange_ne hb
  let Pc' := Pc.filter (fun p => g p = i₀)
  have hPc'_card : (Pc.card : ℝ) ≤ J * Pc'.card := by
    have := (div_le_iff₀' hJpos).mp hi₀
    linarith
  have hPc'P : Pc' ⊆ P := (Finset.filter_subset _ _).trans hPcP
  let mc : ℕ := 2 ^ i₀
  have hmc_pos : 0 < mc := by positivity
  have hTc_mc : ∀ p ∈ Pc', mc ≤ (Tc p).card ∧ (Tc p).card < 2 * mc := by
    intro p hp
    obtain ⟨hpPc, hgp⟩ := Finset.mem_filter.mp hp
    have hpP := hPcP hpPc
    have hpos : 0 < (Tc p).card := by
      have := hTc_lower p hpP
      have h0 : (0 : ℝ) < μ / (32 * J * M) := by positivity
      exact_mod_cast h0.trans_le this
    have h1 := Nat.pow_log_le_self 2 hpos.ne'
    have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Tc p).card
    change Nat.log 2 (Tc p).card = i₀ at hgp
    rw [hgp] at h1 h2
    refine ⟨h1, ?_⟩
    calc (Tc p).card < 2 ^ (i₀ + 1) := h2
      _ = 2 * mc := by rw [pow_succ]; ring
  ------------------------------------------------------------------
  -- pruning to the exact common size
  have hprune : ∀ p, ∃ T' : Finset Plane, T' ⊆ Tc p ∧ (p ∈ Pc' → T'.card = mc) := by
    intro p
    by_cases hp : p ∈ Pc'
    · obtain ⟨T', hT', hcard⟩ := Finset.exists_subset_card_eq (hTc_mc p hp).1
      exact ⟨T', hT', fun _ => hcard⟩
    · exact ⟨∅, Finset.empty_subset _, fun h' => absurd h' hp⟩
  choose Tp hTp using hprune
  ------------------------------------------------------------------
  -- the coarse configuration at scale `3 h`
  have hloss1 : 128 * (J : ℝ) * A ≤ (3 * h) ^ (-ηa) := by
    refine le_trans ?_ hloss
    have : (J : ℝ) ≤ J * J := le_mul_of_one_le_right hJpos.le hJr
    have hA0 : 0 ≤ A := by linarith
    nlinarith
  have hcfg : LCfg (3 * h) ηa s d Pc' mc Tp := by
    refine ⟨?_, ?_, ?_, ?_, hmc_pos, ?_⟩
    · -- nonempty
      rw [← Finset.card_pos]
      have hPc_pos : (0 : ℝ) < Pc.card := by exact_mod_cast Finset.card_pos.mpr hPc_ne
      have : (0 : ℝ) < Pc'.card := by
        by_contra h0
        push Not at h0
        have := mul_le_mul_of_nonneg_left h0 hJpos.le
        linarith
      exact_mod_cast this
    · intro x hx
      exact hPbox x (hPc'P hx)
    · intro x hx y hy hxy
      exact rep_sep hh hC₀res repP (fun c hc => (hrepP c hc).2) x
        (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
    · -- normalized point counts
      intro z r hr hr1
      have h2h : 2 * h ≤ r := by linarith
      have hnear := cells_near_card hh (fun c hc => (hC₀mass c hc).1) repP
        (fun c hc => (hrepP c hc).2) z h2h
      have hfr := hPfrost z (2 * r) (by linarith)
      have hrpos : 0 < r := by linarith
      have h2r : (2 * r) ^ d ≤ 4 * r ^ d := by
        rw [Real.mul_rpow (by norm_num) hrpos.le]
        exact mul_le_mul_of_nonneg_right (two_rpow_le hd2)
          (Real.rpow_nonneg hrpos.le _)
      have hPcount : (P.card : ℝ) ≤ 32 * J * 2 ^ k₀ * Pc.card := by
        rw [hPc_card]
        calc (P.card : ℝ) ≤ 16 * J * 2 ^ (k₀ + 1) * C₀.card := hC₀card
          _ = _ := by rw [pow_succ]; ring
      have hk0 : (0 : ℝ) < 2 ^ k₀ := by positivity
      have hD : ((C₀.filter (fun c => dist (repP c) z ≤ r)).card : ℝ) ≤
          128 * J * A * r ^ d * Pc.card := by
        have hmul : ((C₀.filter (fun c => dist (repP c) z ≤ r)).card : ℝ) * 2 ^ k₀ ≤
            (128 * J * A * r ^ d * Pc.card) * 2 ^ k₀ := by
          calc
            _ ≤ ((P.filter (fun x => dist x z ≤ 2 * r)).card : ℝ) := hnear
            _ ≤ A * (2 * r) ^ d * P.card := hfr
            _ ≤ A * (4 * r ^ d) * (32 * J * 2 ^ k₀ * Pc.card) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left h2r (by linarith)) hPcount
                (Nat.cast_nonneg _)
              exact mul_nonneg (by linarith) (by positivity)
            _ = _ := by ring
        exact le_of_mul_le_mul_right hmul hk0
      calc
        ((Pc'.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
            ((Pc.filter (fun x => dist x z ≤ r)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        _ ≤ ((C₀.filter (fun c => dist (repP c) z ≤ r)).card : ℝ) :=
          card_filter_image_le repP z r
        _ ≤ 128 * J * A * r ^ d * Pc.card := hD
        _ ≤ 128 * J * A * r ^ d * (J * Pc'.card) :=
          mul_le_mul_of_nonneg_left hPc'_card (by positivity)
        _ = (128 * ((J : ℝ) * J) * A) * r ^ d * Pc'.card := by ring
        _ ≤ (3 * h) ^ (-ηa) * r ^ d * Pc'.card := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right hloss (by positivity)
    · intro p hp
      have hpP := hPc'P hp
      obtain ⟨hLV, hLJ, hμL, hLfrost, hLinc⟩ := hL p hpP
      obtain ⟨hCsub, hCmass, hCres, hCcard⟩ := hCl p hLJ
      have hTpTc := (hTp p).1
      have hTpcard := (hTp p).2 hp
      refine ⟨hTpcard, ?_, ?_, ?_, ?_⟩
      · intro l hl
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (hTpTc hl)
        exact hVbox _ (hrepV p hpP c hc).1
      · intro l hl l' hl' hne
        exact rep_sep hh hCres repV (fun c hc => (hrepV p hpP c hc).2) l (hTpTc hl)
          l' (hTpTc hl') hne
      · -- normalized line counts
        intro z r hr hr1
        have h2h : 2 * h ≤ r := by linarith
        have hnear := cells_near_card hh (fun c hc => (hCmass c hc).1) repV
          (fun c hc => (hrepV p hpP c hc).2) z h2h
        have hfr := hLfrost z (2 * r) (by linarith)
        have hrpos : 0 < r := by linarith
        have h2r : (2 * r) ^ s ≤ 2 * r ^ s := by
          rw [Real.mul_rpow (by norm_num) hrpos.le]
          exact mul_le_mul_of_nonneg_right (two_rpow_le_two hs1)
            (Real.rpow_nonneg hrpos.le _)
        have hμbound : μ ≤ 32 * J * 2 ^ kl p * (Tc p).card := by
          rw [hTc_card p hpP]
          calc μ ≤ 16 * J * 2 ^ (kl p + 1) * (Cl p).card := hμL.trans hCcard
            _ = _ := by rw [pow_succ]; ring
        have hk0 : (0 : ℝ) < 2 ^ kl p := by positivity
        have hD : ((Cl p |>.filter (fun c => dist (repV c) z ≤ r)).card : ℝ) ≤
            64 * J * A * r ^ s * (Tc p).card := by
          have hmul : ((Cl p |>.filter (fun c => dist (repV c) z ≤ r)).card : ℝ) * 2 ^ kl p ≤
              (64 * J * A * r ^ s * (Tc p).card) * 2 ^ kl p := by
            calc
              _ ≤ (((L p).filter (fun x => dist x z ≤ 2 * r)).card : ℝ) := hnear
              _ ≤ A * (2 * r) ^ s * μ := hfr
              _ ≤ A * (2 * r ^ s) * (32 * J * 2 ^ kl p * (Tc p).card) := by
                apply mul_le_mul (mul_le_mul_of_nonneg_left h2r (by linarith)) hμbound
                  hμ.le
                exact mul_nonneg (by linarith) (by positivity)
              _ = _ := by ring
          exact le_of_mul_le_mul_right hmul hk0
        have hTcmc : ((Tc p).card : ℝ) ≤ 2 * mc := by
          exact_mod_cast (hTc_mc p hp).2.le
        rw [hTpcard]
        calc
          (((Tp p).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
              (((Tc p).filter (fun l => dist l z ≤ r)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hTpTc)
          _ ≤ ((Cl p |>.filter (fun c => dist (repV c) z ≤ r)).card : ℝ) :=
            card_filter_image_le repV z r
          _ ≤ 64 * J * A * r ^ s * (Tc p).card := hD
          _ ≤ 64 * J * A * r ^ s * (2 * mc) :=
            mul_le_mul_of_nonneg_left hTcmc (by positivity)
          _ = (128 * J * A) * r ^ s * mc := by ring
          _ ≤ (3 * h) ^ (-ηa) * r ^ s * mc := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_right hloss1 (by positivity)
      · -- incidence at width `3 h`
        intro l hl
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (hTpTc hl)
        obtain ⟨l₀, hl₀, hl₀c⟩ := Finset.mem_image.mp (hCsub hc)
        have hcl := coord_close_of_cell_eq hh (hl₀c.trans (hrepV p hpP c hc).2.symm)
        have hinc := hLinc l₀ hl₀
        have hp0 := (hPbox p hpP).1
        set q := repV c
        have hprod : |(l₀ 0 - q 0) * p 0| ≤ h := by
          rw [abs_mul]
          calc |l₀ 0 - q 0| * |p 0| ≤ |l₀ 0 - q 0| * 1 :=
                mul_le_mul_of_nonneg_left hp0 (abs_nonneg _)
            _ ≤ h := by linarith [hcl.1]
        calc
          |p 1 - q 0 * p 0 - q 1| =
              |(p 1 - l₀ 0 * p 0 - l₀ 1) + (l₀ 0 - q 0) * p 0 + (l₀ 1 - q 1)| := by
            congr 1; ring
          _ ≤ |p 1 - l₀ 0 * p 0 - l₀ 1| + |(l₀ 0 - q 0) * p 0| + |l₀ 1 - q 1| :=
            abs_add_three _ _ _
          _ ≤ δ + h + h := by linarith [hcl.2]
          _ ≤ 3 * h := by linarith
  ------------------------------------------------------------------
  -- the bound at the coarse scale
  have hbound := hB (3 * h) (by positivity) h3 Pc' mc Tp hcfg
  have hunion : Pc'.biUnion Tp ⊆ (V.image (cell h)).image repV := by
    intro l hl
    obtain ⟨p, hp, hl⟩ := Finset.mem_biUnion.mp hl
    have hpP := hPc'P hp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ((hTp p).1 hl)
    apply Finset.mem_image_of_mem
    obtain ⟨hCsub, -⟩ := hCl p (hL p hpP).2.1
    obtain ⟨l₀, hl₀, hl₀c⟩ := Finset.mem_image.mp (hCsub hc)
    exact Finset.mem_image.mpr ⟨l₀, (hL p hpP).1 hl₀, hl₀c⟩
  have hU : ((Pc'.biUnion Tp).card : ℝ) ≤ ((V.image (cell h)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hunion).trans Finset.card_image_le
  -- the common size is large
  obtain ⟨p₀, hp₀⟩ : Pc'.Nonempty := hcfg.nonempty
  have hmc_lower : μ / (64 * J * M) ≤ (mc : ℝ) := by
    have h1 := hTc_lower p₀ (hPc'P hp₀)
    have h2 : ((Tc p₀).card : ℝ) ≤ 2 * mc := by exact_mod_cast (hTc_mc p₀ hp₀).2.le
    have : μ / (64 * J * M) = (μ / (32 * J * M)) / 2 := by
      field_simp; ring
    rw [this]
    linarith
  have hfac : 0 ≤ ca * (3 * h) ^ (-b + α) := mul_nonneg hca (by positivity)
  calc
    ca * (3 * h) ^ (-b + α) * μ / (64 * J * M) =
        ca * (3 * h) ^ (-b + α) * (μ / (64 * J * M)) := by ring
    _ ≤ ca * (3 * h) ^ (-b + α) * mc := mul_le_mul_of_nonneg_left hmc_lower hfac
    _ ≤ _ := hbound.trans hU

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized
