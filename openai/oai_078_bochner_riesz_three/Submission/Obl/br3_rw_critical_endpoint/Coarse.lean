import Mathlib
import Submission.Obl.br3_rw_critical_endpoint.Cells
import Submission.Obl.br3_rw_critical_endpoint.Config

/-!
# The coarse configuration of a heavy part

Fine points `P` with normalized `(2 - s)`-ball counts and, for each point, fine
lines `L p` with `s`-ball counts relative to a lower bound `μ` on their number.
Representatives of selected cells of side `h` (one residue class modulo four,
one dyadic population) form a configuration of the frozen statement at scale
`3 h`, after a common dyadic fiber size is selected and the fibers are pruned.
The endpoint bound at scale `3 h` then bounds the number of occupied line cells
from below.
-/

namespace Submission.Obl.br3_rw_critical_endpoint.Boot

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)

lemma cells_near_card {S : Finset Plane} {h : ℝ} (hh : 0 < h) {C : Finset (ℤ × ℤ)} {k : ℕ}
    (hmass : ∀ c ∈ C, 2 ^ k ≤ (S.filter (fun x => cell h x = c)).card)
    (rep : ℤ × ℤ → Plane) (hrep : ∀ c ∈ C, cell h (rep c) = c)
    (z : Plane) {r : ℝ} (hr : 2 * h ≤ r) :
    ((C.filter (fun c => dist (rep c) z ≤ r)).card : ℝ) * 2 ^ k ≤
      ((S.filter (fun x => dist x z ≤ 2 * r)).card : ℝ) := by
  classical
  set D := C.filter (fun c => dist (rep c) z ≤ r)
  have hdisj : ∀ c ∈ D, ∀ c' ∈ D, c ≠ c' →
      Disjoint (S.filter (fun x => cell h x = c)) (S.filter (fun x => cell h x = c')) := by
    intro c _ c' _ hne
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact hne (h1.symm.trans h2)
  have hsub : D.biUnion (fun c => S.filter (fun x => cell h x = c)) ⊆
      S.filter (fun x => dist x z ≤ 2 * r) := by
    intro x hx
    obtain ⟨c, hc, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxS, hxc⟩ := Finset.mem_filter.mp hx
    obtain ⟨hcC, hcz⟩ := Finset.mem_filter.mp hc
    refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
    have hd := dist_lt_of_cell_eq hh (hxc.trans (hrep c hcC).symm)
    linarith [dist_triangle x (rep c) z]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hcard
  calc
    (D.card : ℝ) * 2 ^ k = ∑ _c ∈ D, (2 : ℝ) ^ k := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ D, ((S.filter (fun x => cell h x = c)).card : ℝ) := by
      apply Finset.sum_le_sum
      intro c hc
      exact_mod_cast hmass c (Finset.mem_filter.mp hc).1
    _ ≤ _ := by exact_mod_cast hcard

lemma rep_sep {h : ℝ} (hh : 0 < h) {C : Finset (ℤ × ℤ)}
    (hres : ∀ c ∈ C, ∀ c' ∈ C, SameRes c c')
    (rep : ℤ × ℤ → Plane) (hrep : ∀ c ∈ C, cell h (rep c) = c) :
    ∀ x ∈ C.image rep, ∀ y ∈ C.image rep, x ≠ y → 3 * h ≤ dist x y := by
  classical
  intro x hx y hy hxy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hy
  have hne : cell h (rep c) ≠ cell h (rep c') := by
    rw [hrep c hc, hrep c' hc']
    intro hcc
    exact hxy (by rw [hcc])
  have hr := hres c hc c' hc'
  rw [← hrep c hc, ← hrep c' hc'] at hr
  exact (three_lt_dist_of_cells hh hne hr.1 hr.2).le

lemma card_image_rep {h : ℝ} {C : Finset (ℤ × ℤ)} (rep : ℤ × ℤ → Plane)
    (hrep : ∀ c ∈ C, cell h (rep c) = c) : (C.image rep).card = C.card := by
  classical
  apply Finset.card_image_of_injOn
  intro c hc c' hc' hcc
  rw [← hrep c hc, ← hrep c' hc']
  exact congrArg (cell h) hcc

lemma card_filter_image_le {C : Finset (ℤ × ℤ)} (rep : ℤ × ℤ → Plane) (z : Plane) (r : ℝ) :
    (((C.image rep).filter (fun x => dist x z ≤ r)).card : ℝ) ≤
      ((C.filter (fun c => dist (rep c) z ≤ r)).card : ℝ) := by
  classical
  rw [Finset.filter_image]
  exact_mod_cast Finset.card_image_le

lemma two_rpow_le {u : ℝ} (hu : u ≤ 2) : (2 : ℝ) ^ u ≤ 4 := by
  calc (2 : ℝ) ^ u ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hu
    _ = 4 := by norm_num

lemma two_rpow_le_two {u : ℝ} (hu : u ≤ 1) : (2 : ℝ) ^ u ≤ 2 := by
  calc (2 : ℝ) ^ u ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hu
    _ = 2 := by norm_num

/-- The coarse configuration bound. -/
theorem coarse_bound {s a ηa ρa ca : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hB : ∀ ρ : ℝ, 0 < ρ → ρ < ρa → ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Cfg ρ ηa s P m T → ca * ρ ^ (-1 + a) * m ≤ ((P.biUnion T).card : ℝ))
    (hca : 0 ≤ ca)
    {δ h A μ : ℝ} {J : ℕ} (hδ : 0 < δ) (hδh : δ ≤ h) (h3 : 3 * h < ρa)
    (hA : 1 ≤ A) (hμ : 0 < μ) (hJ : 1 ≤ J)
    (hloss : 128 * ((J : ℝ) * J) * A ≤ (3 * h) ^ (-ηa))
    (P : Finset Plane) (hP : P.Nonempty)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPcard : P.card < 2 ^ J)
    (hPfrost : ∀ (z : Plane) (r : ℝ), δ ≤ r →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ A * r ^ (2 - s) * P.card)
    (L : Plane → Finset Plane) (V : Finset Plane)
    (hVbox : ∀ l ∈ V, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hL : ∀ p ∈ P, L p ⊆ V ∧ (L p).card < 2 ^ J ∧ μ ≤ (L p).card ∧
      (∀ (z : Plane) (r : ℝ), δ ≤ r →
        (((L p).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ A * r ^ s * μ) ∧
      (∀ l ∈ L p, |p 1 - l 0 * p 0 - l 1| ≤ δ)) :
    ca * (3 * h) ^ (-1 + a) / (128 * J * A * h ^ s) ≤ ((V.image (cell h)).card : ℝ) := by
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
        exact mul_le_mul_of_nonneg_right (two_rpow_le_two hs1.le) hhs.le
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
  have hcfg : Cfg (3 * h) ηa s Pc' mc Tp := by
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
      have h2r : (2 * r) ^ (2 - s) ≤ 4 * r ^ (2 - s) := by
        rw [Real.mul_rpow (by norm_num) hrpos.le]
        exact mul_le_mul_of_nonneg_right (two_rpow_le (by linarith))
          (Real.rpow_nonneg hrpos.le _)
      have hPcount : (P.card : ℝ) ≤ 32 * J * 2 ^ k₀ * Pc.card := by
        rw [hPc_card]
        calc (P.card : ℝ) ≤ 16 * J * 2 ^ (k₀ + 1) * C₀.card := hC₀card
          _ = _ := by rw [pow_succ]; ring
      have hk0 : (0 : ℝ) < 2 ^ k₀ := by positivity
      have hD : ((C₀.filter (fun c => dist (repP c) z ≤ r)).card : ℝ) ≤
          128 * J * A * r ^ (2 - s) * Pc.card := by
        have hmul : ((C₀.filter (fun c => dist (repP c) z ≤ r)).card : ℝ) * 2 ^ k₀ ≤
            (128 * J * A * r ^ (2 - s) * Pc.card) * 2 ^ k₀ := by
          calc
            _ ≤ ((P.filter (fun x => dist x z ≤ 2 * r)).card : ℝ) := hnear
            _ ≤ A * (2 * r) ^ (2 - s) * P.card := hfr
            _ ≤ A * (4 * r ^ (2 - s)) * (32 * J * 2 ^ k₀ * Pc.card) := by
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
        _ ≤ 128 * J * A * r ^ (2 - s) * Pc.card := hD
        _ ≤ 128 * J * A * r ^ (2 - s) * (J * Pc'.card) :=
          mul_le_mul_of_nonneg_left hPc'_card (by positivity)
        _ = (128 * ((J : ℝ) * J) * A) * r ^ (2 - s) * Pc'.card := by ring
        _ ≤ (3 * h) ^ (-ηa) * r ^ (2 - s) * Pc'.card := by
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
          exact mul_le_mul_of_nonneg_right (two_rpow_le_two hs1.le)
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
  -- the endpoint bound at the coarse scale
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
  have hfac : 0 ≤ ca * (3 * h) ^ (-1 + a) := mul_nonneg hca (by positivity)
  calc
    ca * (3 * h) ^ (-1 + a) / (128 * J * A * h ^ s) =
        ca * (3 * h) ^ (-1 + a) * (1 / (128 * J * A * h ^ s)) := by ring
    _ ≤ ca * (3 * h) ^ (-1 + a) * mc := mul_le_mul_of_nonneg_left hmc_lower hfac
    _ ≤ _ := hbound.trans hU

end Submission.Obl.br3_rw_critical_endpoint.Boot
