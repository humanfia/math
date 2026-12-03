import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.CoarseCells
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o168 (br3_rw_saturated_spatial_collision), branch x0620, file Submission/Obl/br3_rw_saturated_spatial_collision/Adapted/CoarseUnion.lean (commit c4314ea; own code of sessions x0618/x0620 on o168, first written by x0620; files under Adapted/ say where their own code came from). Only the namespace and module paths were changed (to Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain).
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o151 (br3_rw_ahlfors_preprojection_chart), branch x0553, file Submission/Obl/br3_rw_ahlfors_preprojection_chart/CoarseUnion.lean (commit 2754748; own code of session x0553, built on accepted o077). Only the namespace was changed.


/-!
# The coarse union bound for realized coarse fibres

This generalizes `coarse_bound` of the accepted endpoint obligation o077
(`Submission.Obl.br3_rw_critical_endpoint`, `Coarse.lean`) in three ways:

* the exponents are a general pair `(s, d)` and a general output exponent `b`;
* the coarse fibre of a point cell is an arbitrary set `K c` of line-cell labels, each
  realized by an actual incident pair formed by SOME point of the cell and a line of `V`
  (for instance a heavy class of the averaged slope law of the cell, a bush), not only
  the line cells met by one representative point;
* since the realizing point may differ from the representative, incidence holds at
  width `5 h`, and cells are selected modulo six.

Representatives of one residue class and one dyadic population of point cells, with
the representative lines of one residue class of each coarse fibre, trimmed to a common
dyadic size, form a configuration `Cfg` at scale `5 h`; an incidence bound at that scale
then bounds the number of distinct labels from below.
-/

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.Coarse

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_critical_endpoint.Boot
  (cell cellRep cellRep_spec cellRep_mem_image coord_close_of_cell_eq dist_lt_of_cell_eq
    cells_near_card card_image_rep card_filter_image_le two_rpow_le two_rpow_le_two)

/-- The configuration hypotheses `C` of the frozen statements at scale `ρ`, input loss
`η` and exponents `(s, d)`, with exact common fibre size `m`. -/
structure Cfg (ρ η s d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane) :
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

/-- Incidence of a representative point with a representative line at width `5 h`,
when another point of its cell is incident at width `δ ≤ h` to another line of the
line cell. -/
lemma incidence_of_cells {δ h : ℝ} (hδh : δ ≤ h) {p y l q : Plane}
    (hp0 : |p 0| ≤ 1) (hl0 : |l 0| ≤ 1)
    (hpy : |p 0 - y 0| < h ∧ |p 1 - y 1| < h)
    (hlq : |l 0 - q 0| < h ∧ |l 1 - q 1| < h)
    (hinc : |y 1 - l 0 * y 0 - l 1| ≤ δ) :
    |p 1 - q 0 * p 0 - q 1| ≤ 5 * h := by
  have h1 : |l 0 * (p 0 - y 0)| ≤ h := by
    rw [abs_mul]
    calc |l 0| * |p 0 - y 0| ≤ 1 * h :=
          mul_le_mul hl0 hpy.1.le (abs_nonneg _) zero_le_one
      _ = h := one_mul h
  have h2 : |(l 0 - q 0) * p 0| ≤ h := by
    rw [abs_mul]
    calc |l 0 - q 0| * |p 0| ≤ h * 1 :=
          mul_le_mul hlq.1.le hp0 (abs_nonneg _) (by linarith [abs_nonneg (l 0 - q 0)])
      _ = h := mul_one h
  have hsplit : p 1 - q 0 * p 0 - q 1 =
      (y 1 - l 0 * y 0 - l 1) + (p 1 - y 1) - l 0 * (p 0 - y 0) +
        (l 0 - q 0) * p 0 + (l 1 - q 1) := by ring
  rw [hsplit]
  obtain ⟨a1, a2⟩ := abs_le.mp hinc
  obtain ⟨b1, b2⟩ := abs_le.mp hpy.2.le
  obtain ⟨c1, c2⟩ := abs_le.mp h1
  obtain ⟨d1, d2⟩ := abs_le.mp h2
  obtain ⟨e1, e2⟩ := abs_le.mp hlq.2.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Coarse union bound with realized coarse fibres.** -/
theorem coarse_union_bound {s d b α ηa ρa ca : ℝ} (hd2 : d ≤ 2)
    (hB : ∀ ρ : ℝ, 0 < ρ → ρ < ρa → ∀ (P : Finset Plane) (m : ℕ)
      (T : Plane → Finset Plane),
      Cfg ρ ηa s d P m T → ca * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ))
    (hca : 0 ≤ ca)
    {δ h A μ : ℝ} {J : ℕ} (hδ : 0 < δ) (hδh : δ ≤ h) (h5 : 5 * h < ρa)
    (hA : 1 ≤ A) (hμ : 0 < μ) (hJ : 1 ≤ J)
    (hloss : 288 * ((J : ℝ) * J) * A ≤ (5 * h) ^ (-ηa))
    (P : Finset Plane) (hP : P.Nonempty)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPcard : P.card < 2 ^ J)
    (hPfrost : ∀ (z : Plane) (r : ℝ), δ ≤ r →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ A * r ^ d * P.card)
    (V : Finset Plane) (hVbox : ∀ l ∈ V, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (K : ℤ × ℤ → Finset (ℤ × ℤ))
    (hKreal : ∀ x ∈ P, ∀ c' ∈ K (cell h x), ∃ y ∈ P, cell h y = cell h x ∧
      ∃ l ∈ V, cell h l = c' ∧ |y 1 - l 0 * y 0 - l 1| ≤ δ)
    (hKcard : ∀ x ∈ P, (K (cell h x)).card < 2 ^ J ∧ μ ≤ (K (cell h x)).card)
    (hKfrost : ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), h ≤ r →
      (((K (cell h x)).filter (fun c' => dist (cellRep V h c') z ≤ r)).card : ℝ) ≤
        A * r ^ s * μ) :
    ca * (5 * h) ^ (-b + α) * μ / 72 ≤
      ((P.biUnion (fun x => K (cell h x))).card : ℝ) := by
  classical
  have hh : 0 < h := hδ.trans_le hδh
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJpos : (0 : ℝ) < J := by linarith
  ------------------------------------------------------------------
  -- points: one residue class modulo six and one dyadic population of cells
  obtain ⟨C₀, k₀, hC₀sub, hC₀mass, hC₀res, hC₀card⟩ := select_cells6 P (h := h) J hPcard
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
  -- lines: one residue class of each coarse fibre
  have hsel : ∀ c : ℤ × ℤ, ∃ K' ⊆ K c, (∀ a ∈ K', ∀ a' ∈ K', SameRes6 a a') ∧
      ((K c).card : ℝ) ≤ 36 * K'.card := fun c => select_res6 (K c)
  choose K' hK'sub hK'res hK'card using hsel
  let repV := cellRep V h
  have hrepV : ∀ x ∈ P, ∀ c' ∈ K' (cell h x), repV c' ∈ V ∧ cell h (repV c') = c' := by
    intro x hx c' hc'
    obtain ⟨y, -, -, l, hl, hlc, -⟩ := hKreal x hx c' (hK'sub _ hc')
    exact cellRep_spec ⟨l, hl, hlc⟩
  let Tc : Plane → Finset Plane := fun p => (K' (cell h p)).image repV
  have hTc_card : ∀ p ∈ P, (Tc p).card = (K' (cell h p)).card :=
    fun p hp => card_image_rep repV (fun c hc => (hrepV p hp c hc).2)
  have hTc_lower : ∀ p ∈ P, μ / 36 ≤ ((Tc p).card : ℝ) := by
    intro p hp
    rw [hTc_card p hp]
    have h1 := (hKcard p hp).2
    have h2 := hK'card (cell h p)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 36)]
    linarith
  have hTc_upper : ∀ p ∈ P, (Tc p).card < 2 ^ J := by
    intro p hp
    rw [hTc_card p hp]
    exact (Finset.card_le_card (hK'sub _)).trans_lt (hKcard p hp).1
  ------------------------------------------------------------------
  -- a common dyadic fibre size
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
  have hTc_pos : ∀ p ∈ P, 0 < (Tc p).card := by
    intro p hp
    have h1 := hTc_lower p hp
    have h0 : (0 : ℝ) < μ / 36 := by positivity
    exact_mod_cast h0.trans_le h1
  let g : Plane → ℕ := fun p => Nat.log 2 (Tc p).card
  have hg : ∀ p ∈ Pc, g p ∈ Finset.range J := by
    intro p hp
    have hpP := hPcP hp
    exact Finset.mem_range.mpr
      (Nat.log_lt_of_lt_pow (hTc_pos p hpP).ne' (hTc_upper p hpP))
  have hrange_ne : (Finset.range J).Nonempty := ⟨0, Finset.mem_range.mpr hJ⟩
  have hb : (Finset.range J).card • ((Pc.card : ℝ) / J) ≤ (Pc.card : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hJpos.ne']
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hg hrange_ne hb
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
    have h1 := Nat.pow_log_le_self 2 (hTc_pos p hpP).ne'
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
  -- the coarse configuration at scale `5 h`
  have hμmc : μ ≤ 72 * mc := by
    obtain ⟨p₀, hp₀⟩ : Pc'.Nonempty := by
      rw [← Finset.card_pos]
      have hPc_pos : (0 : ℝ) < Pc.card := by exact_mod_cast Finset.card_pos.mpr hPc_ne
      have : (0 : ℝ) < Pc'.card := by
        by_contra h0
        push Not at h0
        have := mul_le_mul_of_nonneg_left h0 hJpos.le
        linarith
      exact_mod_cast this
    have h1 := hTc_lower p₀ (hPc'P hp₀)
    have h2 : ((Tc p₀).card : ℝ) ≤ 2 * mc := by exact_mod_cast (hTc_mc p₀ hp₀).2.le
    linarith
  have hcfg : Cfg (5 * h) ηa s d Pc' mc Tp := by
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
      exact rep_sep6 hh hC₀res repP (fun c hc => (hrepP c hc).2) x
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
        exact mul_le_mul_of_nonneg_right (two_rpow_le hd2) (Real.rpow_nonneg hrpos.le _)
      have hPcount : (P.card : ℝ) ≤ 72 * J * 2 ^ k₀ * Pc.card := by
        rw [hPc_card]
        calc (P.card : ℝ) ≤ 36 * J * 2 ^ (k₀ + 1) * C₀.card := hC₀card
          _ = _ := by rw [pow_succ]; ring
      have hk0 : (0 : ℝ) < 2 ^ k₀ := by positivity
      have hD : ((C₀.filter (fun c => dist (repP c) z ≤ r)).card : ℝ) ≤
          288 * J * A * r ^ d * Pc.card := by
        have hmul : ((C₀.filter (fun c => dist (repP c) z ≤ r)).card : ℝ) * 2 ^ k₀ ≤
            (288 * J * A * r ^ d * Pc.card) * 2 ^ k₀ := by
          calc
            _ ≤ ((P.filter (fun x => dist x z ≤ 2 * r)).card : ℝ) := hnear
            _ ≤ A * (2 * r) ^ d * P.card := hfr
            _ ≤ A * (4 * r ^ d) * (72 * J * 2 ^ k₀ * Pc.card) := by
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
        _ ≤ 288 * J * A * r ^ d * Pc.card := hD
        _ ≤ 288 * J * A * r ^ d * (J * Pc'.card) :=
          mul_le_mul_of_nonneg_left hPc'_card (by positivity)
        _ = (288 * ((J : ℝ) * J) * A) * r ^ d * Pc'.card := by ring
        _ ≤ (5 * h) ^ (-ηa) * r ^ d * Pc'.card := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right hloss (by positivity)
    · intro p hp
      have hpP := hPc'P hp
      have hTpTc := (hTp p).1
      have hTpcard := (hTp p).2 hp
      refine ⟨hTpcard, ?_, ?_, ?_, ?_⟩
      · intro l hl
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (hTpTc hl)
        exact hVbox _ (hrepV p hpP c hc).1
      · intro l hl l' hl' hne
        exact rep_sep6 hh (hK'res _) repV (fun c hc => (hrepV p hpP c hc).2) l (hTpTc hl)
          l' (hTpTc hl') hne
      · -- normalized line counts
        intro z r hr hr1
        have hrh : h ≤ r := by linarith
        have hrpos : 0 < r := by linarith
        have hK := hKfrost p hpP z r hrh
        have hfilt : (((K' (cell h p)).filter (fun c => dist (repV c) z ≤ r)).card : ℝ) ≤
            (((K (cell h p)).filter (fun c => dist (repV c) z ≤ r)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hK'sub _))
        have hloss1 : 72 * A ≤ (5 * h) ^ (-ηa) := by
          refine le_trans ?_ hloss
          have hJJ : (1 : ℝ) ≤ J * J := by nlinarith
          nlinarith
        rw [hTpcard]
        calc
          (((Tp p).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
              (((Tc p).filter (fun l => dist l z ≤ r)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hTpTc)
          _ ≤ (((K' (cell h p)).filter (fun c => dist (repV c) z ≤ r)).card : ℝ) :=
            card_filter_image_le repV z r
          _ ≤ A * r ^ s * μ := hfilt.trans hK
          _ ≤ A * r ^ s * (72 * mc) :=
            mul_le_mul_of_nonneg_left hμmc (by positivity)
          _ = (72 * A) * r ^ s * mc := by ring
          _ ≤ (5 * h) ^ (-ηa) * r ^ s * mc := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_right hloss1 (by positivity)
      · -- incidence at width `5 h`
        intro l hl
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (hTpTc hl)
        obtain ⟨y, hyP, hyc, l₀, hl₀, hl₀c, hinc⟩ := hKreal p hpP c (hK'sub _ hc)
        have hpy := coord_close_of_cell_eq hh hyc.symm
        have hlq := coord_close_of_cell_eq hh (hl₀c.trans (hrepV p hpP c hc).2.symm)
        exact incidence_of_cells hδh (hPbox p hpP).1 (hVbox l₀ hl₀).1 hpy hlq hinc
  ------------------------------------------------------------------
  -- the incidence bound at the coarse scale
  have hbound := hB (5 * h) (by positivity) h5 Pc' mc Tp hcfg
  have hunion : Pc'.biUnion Tp ⊆ (P.biUnion (fun x => K (cell h x))).image repV := by
    intro l hl
    obtain ⟨p, hp, hl⟩ := Finset.mem_biUnion.mp hl
    have hpP := hPc'P hp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ((hTp p).1 hl)
    apply Finset.mem_image_of_mem
    exact Finset.mem_biUnion.mpr ⟨p, hpP, hK'sub _ hc⟩
  have hU : ((Pc'.biUnion Tp).card : ℝ) ≤
      ((P.biUnion (fun x => K (cell h x))).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hunion).trans Finset.card_image_le
  have hfac : 0 ≤ ca * (5 * h) ^ (-b + α) := mul_nonneg hca (by positivity)
  calc
    ca * (5 * h) ^ (-b + α) * μ / 72 = ca * (5 * h) ^ (-b + α) * (μ / 72) := by ring
    _ ≤ ca * (5 * h) ^ (-b + α) * mc := by
      apply mul_le_mul_of_nonneg_left _ hfac
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 72)]
      linarith
    _ ≤ _ := hbound.trans hU

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.Coarse
