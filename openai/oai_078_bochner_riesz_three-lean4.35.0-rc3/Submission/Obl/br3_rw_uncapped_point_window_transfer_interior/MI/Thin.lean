/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/Thin.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Mathlib
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Robust
import Submission.Obl.br3_rw_critical_endpoint.Cells

/-!
# Thinning: incidence constants cost a fixed factor

A `ρ`-separated planar set has a `Kρ`-separated subset carrying a `1/M^2` share,
by taking one residue class modulo `M` of the grid cells of side `ρ/2`. Applied
to the points and to every pencil, this turns a cardinality bound for the frozen
configurations at scale `Kρ` into one for configurations at scale `ρ` whose
incidences are only `Kρ`-accurate.
-/

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Submission.Lib.BR3Incidence (Plane Nonconcentrated plane_dist_le)
open Submission.Obl.br3_rw_critical_endpoint.Boot (cell abs_coord0_le_dist abs_coord1_le_dist
  dist_lt_of_cell_eq)
open scoped Classical

/-- Residues of the grid cell modulo `M`. -/
noncomputable def res (h : ℝ) (M : ℕ) (x : Plane) : ℤ × ℤ :=
  ((cell h x).1 % (M : ℤ), (cell h x).2 % (M : ℤ))

lemma far_of_floor_far_mod {h a b : ℝ} {M : ℕ} (hh : 0 < h)
    (hfar : (M : ℤ) ≤ |⌊a / h⌋ - ⌊b / h⌋|) : ((M : ℝ) - 1) * h < |a - b| := by
  have ha1 := Int.floor_le (a / h)
  have ha2 := Int.lt_floor_add_one (a / h)
  have hb1 := Int.floor_le (b / h)
  have hb2 := Int.lt_floor_add_one (b / h)
  have hfar' : (M : ℝ) ≤ |((⌊a / h⌋ : ℤ) : ℝ) - ((⌊b / h⌋ : ℤ) : ℝ)| := by
    exact_mod_cast hfar
  have hq : (M : ℝ) - 1 < |a / h - b / h| := by
    set D : ℝ := ((⌊a / h⌋ : ℤ) : ℝ) - ((⌊b / h⌋ : ℤ) : ℝ) with hD
    have hlo : D - 1 < a / h - b / h := by rw [hD]; linarith
    have hhi : a / h - b / h < D + 1 := by rw [hD]; linarith
    rcases le_or_gt 0 D with hD0 | hD0
    · rw [abs_of_nonneg hD0] at hfar'
      have := le_abs_self (a / h - b / h)
      linarith
    · rw [abs_of_neg hD0] at hfar'
      have := neg_abs_le (a / h - b / h)
      linarith
  have h2 : a - b = h * (a / h - b / h) := by field_simp
  rw [h2, abs_mul, abs_of_pos hh]
  nlinarith

lemma le_abs_of_dvd_ne {M : ℕ} {z : ℤ} (hd : (M : ℤ) ∣ z) (hz : z ≠ 0) : (M : ℤ) ≤ |z| := by
  by_contra h
  push_neg at h
  exact hz (Int.eq_zero_of_abs_lt_dvd hd h)

/-- Points in one residue class are far apart. -/
lemma far_of_same_res {ρ K : ℝ} {M : ℕ} (hρ : 0 < ρ)
    (hMK : K * ρ ≤ ((M : ℝ) - 1) * (ρ / 2)) {x y : Plane}
    (hsep : ρ ≤ dist x y) (hres : res (ρ / 2) M x = res (ρ / 2) M y) : K * ρ ≤ dist x y := by
  have hh : 0 < ρ / 2 := by positivity
  have hcell : cell (ρ / 2) x ≠ cell (ρ / 2) y := by
    intro hc
    have := dist_lt_of_cell_eq hh hc
    linarith
  simp only [res, Prod.mk.injEq] at hres
  have hd1 : (M : ℤ) ∣ (cell (ρ / 2) x).1 - (cell (ρ / 2) y).1 :=
    Int.ModEq.dvd hres.1.symm |>.trans (by rw [show (cell (ρ / 2) y).1 - (cell (ρ / 2) x).1 =
      -((cell (ρ / 2) x).1 - (cell (ρ / 2) y).1) by ring]; exact dvd_neg.mpr dvd_rfl) |>
      fun h => (dvd_neg.mp (by simpa using h))
  have hd2 : (M : ℤ) ∣ (cell (ρ / 2) x).2 - (cell (ρ / 2) y).2 :=
    Int.ModEq.dvd hres.2.symm |>.trans (by rw [show (cell (ρ / 2) y).2 - (cell (ρ / 2) x).2 =
      -((cell (ρ / 2) x).2 - (cell (ρ / 2) y).2) by ring]; exact dvd_neg.mpr dvd_rfl) |>
      fun h => (dvd_neg.mp (by simpa using h))
  by_cases h1 : (cell (ρ / 2) x).1 = (cell (ρ / 2) y).1
  · have h2 : (cell (ρ / 2) x).2 ≠ (cell (ρ / 2) y).2 := by
      intro h2
      exact hcell (Prod.ext h1 h2)
    have hM := le_abs_of_dvd_ne hd2 (sub_ne_zero.mpr h2)
    have hfar := far_of_floor_far_mod hh (a := x 1) (b := y 1) hM
    have := abs_coord1_le_dist x y
    linarith
  · have hM := le_abs_of_dvd_ne hd1 (sub_ne_zero.mpr h1)
    have hfar := far_of_floor_far_mod hh (a := x 0) (b := y 0) hM
    have := abs_coord0_le_dist x y
    linarith

/-- A separated set has a much more separated subset with a fixed share. -/
theorem exists_sparse_subset (S : Finset Plane) {ρ K : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y) {M : ℕ} (hM : 0 < M)
    (hMK : K * ρ ≤ ((M : ℝ) - 1) * (ρ / 2)) :
    ∃ S' ⊆ S, (S.card : ℝ) ≤ (M : ℝ) ^ 2 * S'.card ∧
      ∀ x ∈ S', ∀ y ∈ S', x ≠ y → K * ρ ≤ dist x y := by
  set R := S.image (res (ρ / 2) M) with hR
  have hRsub : R ⊆ (Finset.Ico (0 : ℤ) M) ×ˢ (Finset.Ico (0 : ℤ) M) := by
    intro r hr
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr
    have hM' : (0 : ℤ) < M := by exact_mod_cast hM
    simp only [res, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩,
      ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩⟩
  have hRcard : (R.card : ℝ) ≤ (M : ℝ) ^ 2 := by
    have h := Finset.card_le_card hRsub
    rw [Finset.card_product, Int.card_Ico, sub_zero] at h
    have : ((M : ℤ).toNat) = M := Int.toNat_natCast M
    rw [this] at h
    have h' : (R.card : ℝ) ≤ (M * M : ℕ) := by exact_mod_cast h
    rw [Nat.cast_mul] at h'
    nlinarith
  rcases S.eq_empty_or_nonempty with hS | hSne
  · exact ⟨∅, Finset.empty_subset _, by simp [hS], by simp⟩
  -- pigeonhole over residue classes
  have hsum : ∑ r ∈ R, ((S.filter (fun x => res (ρ / 2) M x = r)).card : ℝ) = S.card := by
    have := Finset.card_eq_sum_card_fiberwise (f := res (ρ / 2) M) (s := S) (t := R)
      (fun x hx => Finset.mem_image_of_mem _ hx)
    exact_mod_cast this.symm
  have hRne : R.Nonempty := hSne.image _
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image R
    (fun r => ((S.filter (fun x => res (ρ / 2) M x = r)).card : ℝ)) hRne
  refine ⟨S.filter (fun x => res (ρ / 2) M x = r), Finset.filter_subset _ _, ?_, ?_⟩
  · have hle : (S.card : ℝ) ≤ R.card * (S.filter (fun x => res (ρ / 2) M x = r)).card := by
      rw [← hsum]
      calc ∑ r' ∈ R, ((S.filter (fun x => res (ρ / 2) M x = r')).card : ℝ)
          ≤ ∑ _r' ∈ R, ((S.filter (fun x => res (ρ / 2) M x = r)).card : ℝ) :=
            Finset.sum_le_sum fun r' hr' => hmax r' hr'
        _ = R.card * (S.filter (fun x => res (ρ / 2) M x = r)).card := by
            rw [Finset.sum_const, nsmul_eq_mul]
    exact hle.trans (mul_le_mul_of_nonneg_right hRcard (Nat.cast_nonneg _))
  · intro x hx y hy hxy
    obtain ⟨hxS, hxr⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hyr⟩ := Finset.mem_filter.mp hy
    exact far_of_same_res hρ hMK (hsep x hxS y hyS hxy) (hxr.trans hyr.symm)

/-- A cardinality bound for the frozen configurations at scale `Kρ` gives one for
configurations at scale `ρ` whose incidences are `Kρ`-accurate. -/
theorem adm_bound_of_thin {ρ η η₀ K s d c b α : ℝ} {M : ℕ}
    (Extra : Finset Plane → Prop) (hmono : ∀ A B, A ⊆ B → Extra B → Extra A)
    (hρ : 0 < ρ) (hM : 0 < M) (hMK : K * ρ ≤ ((M : ℝ) - 1) * (ρ / 2)) (hK1 : 1 ≤ K)
    (hc : 0 ≤ c)
    (hR : ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Adm (K * ρ) η₀ 1 s d P m T → Extra P →
        c * (K * ρ) ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ))
    (hloss : (M : ℝ) ^ 2 * ρ ^ (-η) ≤ (K * ρ) ^ (-η₀)) :
    ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Adm ρ η K s d P m T → Extra P →
        c * (K * ρ) ^ (-b + α) / (M : ℝ) ^ 2 * m ≤ ((P.biUnion T).card : ℝ) := by
  intro P m T hadm hex
  obtain ⟨hPne, hPbox, hPsep, hPnc, hm, hT⟩ := hadm
  have hKρ : 0 < K * ρ := by nlinarith
  have hρK : ρ ≤ K * ρ := by nlinarith
  have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  -- thin the points
  obtain ⟨P', hP'P, hP'card, hP'sep⟩ := exists_sparse_subset P hρ hPsep hM hMK
  -- thin every pencil and cut it to a common size
  set m' : ℕ := ⌈(m : ℝ) / (M : ℝ) ^ 2⌉₊ with hm'
  have hm'pos : 0 < m' := Nat.ceil_pos.mpr (by positivity)
  have hm'ge : (m : ℝ) / (M : ℝ) ^ 2 ≤ m' := Nat.le_ceil _
  have hchoose : ∀ x, ∃ L : Finset Plane, x ∈ P → L ⊆ T x ∧ L.card = m' ∧
      ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → K * ρ ≤ dist l l' := by
    intro x
    by_cases hx : x ∈ P
    · obtain ⟨hTc, -, hTsep, -, -⟩ := hT x hx
      obtain ⟨L, hLT, hLcard, hLsep⟩ := exists_sparse_subset (T x) hρ hTsep hM hMK
      have hle : m' ≤ L.card := by
        apply Nat.ceil_le.mpr
        rw [div_le_iff₀ hM2, mul_comm]
        rw [hTc] at hLcard
        exact hLcard
      obtain ⟨L', hL'L, hL'card⟩ := Finset.exists_subset_card_eq hle
      exact ⟨L', fun _ => ⟨hL'L.trans hLT, hL'card,
        fun l hl l' hl' hll => hLsep l (hL'L hl) l' (hL'L hl') hll⟩⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose T' hT' using hchoose
  have hP'pos : (0 : ℝ) < P'.card := by
    have hPpos : (0 : ℝ) < P.card := by exact_mod_cast hPne.card_pos
    by_contra h
    push_neg at h
    have : (P'.card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this, mul_zero] at hP'card
    linarith
  have hadm' : Adm (K * ρ) η₀ 1 s d P' m' T' := by
    refine ⟨Finset.card_pos.mp (by exact_mod_cast hP'pos), fun x hx => hPbox x (hP'P hx),
      hP'sep, ?_, hm'pos, ?_⟩
    · intro z r hr hr1
      have h1 := hPnc z r (hρK.trans hr) hr1
      have hsub : ((P'.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
          (P.filter (fun x => dist x z ≤ r)).card := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hP'P)
      have hrd : 0 ≤ r ^ d := Real.rpow_nonneg (hKρ.le.trans hr) _
      calc ((P'.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card :=
            hsub.trans h1
        _ ≤ ρ ^ (-η) * r ^ d * ((M : ℝ) ^ 2 * P'.card) :=
            mul_le_mul_of_nonneg_left hP'card
              (mul_nonneg (Real.rpow_pos_of_pos hρ _).le hrd)
        _ = ((M : ℝ) ^ 2 * ρ ^ (-η)) * r ^ d * P'.card := by ring
        _ ≤ (K * ρ) ^ (-η₀) * r ^ d * P'.card :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hloss hrd)
              (Nat.cast_nonneg _)
    · intro x hx
      have hxP := hP'P hx
      obtain ⟨hL'T, hL'card, hL'sep⟩ := hT' x hxP
      obtain ⟨hTc, hTbox, -, hTnc, hTinc⟩ := hT x hxP
      refine ⟨hL'card, fun l hl => hTbox l (hL'T hl), hL'sep, ?_, ?_⟩
      · intro z r hr hr1
        have h1 := hTnc z r (hρK.trans hr) hr1
        have hsub : (((T' x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
            ((T x).filter (fun l => dist l z ≤ r)).card := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hL'T)
        have hrs : 0 ≤ r ^ s := Real.rpow_nonneg (hKρ.le.trans hr) _
        have hmm : (m : ℝ) ≤ (M : ℝ) ^ 2 * m' := by
          rw [div_le_iff₀ hM2] at hm'ge
          linarith
        rw [hL'card]
        rw [hTc] at h1
        calc (((T' x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * m :=
              hsub.trans h1
          _ ≤ ρ ^ (-η) * r ^ s * ((M : ℝ) ^ 2 * m') :=
              mul_le_mul_of_nonneg_left hmm
                (mul_nonneg (Real.rpow_pos_of_pos hρ _).le hrs)
          _ = ((M : ℝ) ^ 2 * ρ ^ (-η)) * r ^ s * m' := by ring
          _ ≤ (K * ρ) ^ (-η₀) * r ^ s * m' :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hloss hrs)
                (Nat.cast_nonneg _)
      · intro l hl
        rw [one_mul]
        exact hTinc l (hL'T hl)
  have hbound := hR P' m' T' hadm' (hmono P' P hP'P hex)
  have hsubU : P'.biUnion T' ⊆ P.biUnion T := by
    intro l hl
    obtain ⟨x, hx, hlx⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨x, hP'P hx, (hT' x (hP'P hx)).1 hlx⟩
  have hU : ((P'.biUnion T').card : ℝ) ≤ (P.biUnion T).card := by
    exact_mod_cast Finset.card_le_card hsubU
  have hpow : 0 ≤ c * (K * ρ) ^ (-b + α) := mul_nonneg hc (Real.rpow_pos_of_pos hKρ _).le
  calc c * (K * ρ) ^ (-b + α) / (M : ℝ) ^ 2 * m
      = c * (K * ρ) ^ (-b + α) * ((m : ℝ) / (M : ℝ) ^ 2) := by ring
    _ ≤ c * (K * ρ) ^ (-b + α) * m' := mul_le_mul_of_nonneg_left hm'ge hpow
    _ ≤ ((P'.biUnion T').card : ℝ) := hbound
    _ ≤ (P.biUnion T).card := hU

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
