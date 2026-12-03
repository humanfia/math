import Submission.Obl.br3_ren_wang.WeightedChart.OriginalScalarClock
import Submission.Obl.br3_ren_wang.ControlledJoinedClock

/-! Exact realization of controlled B scalar costs on original profiles. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ProfileFunctional

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open WeightedChart

/-- Stopping an ordinary tail at an earlier actual point prefix loses
at most its omitted rate-one terminal clock. No point regularity or
Lipschitz assumption is required. -/
theorem originalWindowProfile_trim_terminal {N b r M : ℕ}
    (hbr : b ≤ r) (hrM : r ≤ M) (P : Finset Plane) (κ : ℝ) :
    originalWindowProfile N P κ b (M - b) -
      ((N : ℝ) * Real.log 2) * ((M : ℝ) - r) ≤
        originalWindowProfile N P κ b (r - b) := by
  obtain ⟨q, hq, hvalue⟩ := Finset.exists_mem_eq_inf' (originalWindowCuts_nonempty b (r - b))
    (fun q : ℕ × ℕ => originalWindowCost N P κ b (b + (r - b)) q.1 q.2)
  obtain ⟨hprod, huv⟩ := mem_filter.mp hq
  obtain ⟨hu, hv⟩ := mem_product.mp hprod
  obtain ⟨hbu, _hur⟩ := mem_Icc.mp hu
  obtain ⟨_hbv, hvr⟩ := mem_Icc.mp hv
  have hbM : b ≤ M := hbr.trans hrM
  have hmin := originalWindowProfile_le N P κ hbu huv
    (show q.2 ≤ b + (M - b) by omega)
  change originalWindowProfile N P κ b (r - b) =
    originalWindowCost N P κ b (b + (r - b)) q.1 q.2 at hvalue
  rw [Nat.add_sub_of_le hbr] at hvalue
  rw [Nat.add_sub_of_le hbM] at hmin
  rw [hvalue]
  unfold originalWindowCost at hmin ⊢
  nlinarith only [hmin]

/-- A true normalized chord and its whole-window control match the
actual original grid profile exactly at all sampled grid points. -/
theorem controlled_chord_original_of_samples
    {N M a b : ℕ} (hM : 0 < M) (hab : a < b) (hbM : b ≤ M)
    (P : Finset Plane) {H : ℝ → ℝ} {C D ε : ℝ}
    (hmatch : ∀ j ≤ M, (M : ℝ) * H ((j : ℝ) / M) = gridLogProfile N P j - C)
    (hD : D * ((b : ℝ) / M - (a : ℝ) / M) = H ((b : ℝ) / M) - H ((a : ℝ) / M))
    (hchord : ∀ t ∈ Set.Icc (0 : ℝ) ((b : ℝ) / M - (a : ℝ) / M),
      |H ((a : ℝ) / M + t) - H ((a : ℝ) / M) - D * t| ≤
        ε * ((b : ℝ) / M - (a : ℝ) / M)) :
    chordSlope (gridLogProfile N P) a b = D ∧
      ChordControlled (gridLogProfile N P) ε a b := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have habR : (a : ℝ) < b := Nat.cast_lt.mpr hab
  have hclock (j : ℕ) : (M : ℝ) * ((j : ℝ) / M - (a : ℝ) / M) = (j : ℝ) - a := by
    field_simp
    <;> ring
  have ha := hmatch a (hab.le.trans hbM)
  have hb := hmatch b hbM
  have hDscaled := congrArg (fun x : ℝ => (M : ℝ) * x) hD
  have hDs : D * ((b : ℝ) - a) = gridLogProfile N P b - gridLogProfile N P a := by
    calc
      D * ((b : ℝ) - a) = (M : ℝ) * (D * ((b : ℝ) / M - (a : ℝ) / M)) := by
        rw [← hclock b]
        ring
      _ = (M : ℝ) * (H ((b : ℝ) / M) - H ((a : ℝ) / M)) := hDscaled
      _ = _ := by nlinarith only [ha, hb]
  have hslope : chordSlope (gridLogProfile N P) a b = D := by
    unfold chordSlope
    apply (div_eq_iff (sub_pos.mpr habR).ne').mpr
    exact hDs.symm
  refine ⟨hslope, ?_⟩
  intro j haj hjb
  rw [hslope]
  have hjM : j ≤ M := hjb.trans hbM
  have ht : (j : ℝ) / M - (a : ℝ) / M ∈
      Set.Icc (0 : ℝ) ((b : ℝ) / M - (a : ℝ) / M) := by
    have hlow := div_le_div_of_nonneg_right (Nat.cast_le.mpr haj : (a : ℝ) ≤ j) hMr.le
    have hhigh := div_le_div_of_nonneg_right (Nat.cast_le.mpr hjb : (j : ℝ) ≤ b) hMr.le
    constructor <;> linarith only [hlow, hhigh]
  have hh := hchord ((j : ℝ) / M - (a : ℝ) / M) ht
  rw [show (a : ℝ) / M + ((j : ℝ) / M - (a : ℝ) / M) = (j : ℝ) / M by ring] at hh
  have hj := hmatch j hjM
  have heq : gridLogProfile N P j - gridLogProfile N P a - D * ((j : ℝ) - a) =
      (M : ℝ) * (H ((j : ℝ) / M) - H ((a : ℝ) / M) -
        D * ((j : ℝ) / M - (a : ℝ) / M)) := by
    rw [← hclock j]
    nlinarith only [ha, hj]
  rw [heq, abs_mul, abs_of_pos hMr]
  have hm := mul_le_mul_of_nonneg_left hh hMr.le
  calc
    _ ≤ (M : ℝ) * (ε * ((b : ℝ) / M - (a : ℝ) / M)) := hm
    _ = ε * ((b : ℝ) - a) := by rw [← hclock b]; ring

/-- A normalized controlled B joined-window gain pays the actual two
original finite infima. A reserved terminal prefix loses its explicit
omitted clock only; all point samples are matched exactly. -/
theorem controlled_window_gain_realizes_original_profiles
    {N M a b r : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hab : a ≤ b) (hbr : b ≤ r) (hrM : r ≤ M) (P : Finset Plane)
    {H : ℝ → ℝ} {s γ eB D G C : ℝ}
    (hmatch : ∀ j ≤ M,
      ((N : ℝ) * Real.log 2) * M * H ((j : ℝ) / M) =
        Real.log (((P.image (blockGrid N j)).card : ℝ)) - C)
    (hgain : ∀ p q u v : ℝ, 0 ≤ p → p ≤ q → q ≤ (a : ℝ) / M →
      (b : ℝ) / M ≤ u → u ≤ v → v ≤ 1 →
      G ≤ controlledJoinedCost H s γ eB ((a : ℝ) / M) ((b : ℝ) / M) D p q u v) :
    ((N : ℝ) * Real.log 2) * M * G - ((N : ℝ) * Real.log 2) * ((M : ℝ) - r) ≤
      originalWindowProfile N P (s / 2 - γ) 0 a +
        ((D + s) / 2 - γ + eB) * (((N : ℝ) * Real.log 2) * ((b : ℝ) - a)) +
        originalWindowProfile N P (s / 2 - γ) b (r - b) := by
  have hbM := hbr.trans hrM
  have haM := hab.trans hbM
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hL : 0 < ((N : ℝ) * Real.log 2) * M := by positivity
  obtain ⟨o, ho, hoval⟩ := Finset.exists_mem_eq_inf' (originalWindowCuts_nonempty 0 a)
    (fun q : ℕ × ℕ => originalWindowCost N P (s / 2 - γ) 0 (0 + a) q.1 q.2)
  obtain ⟨t, ht, htval⟩ := Finset.exists_mem_eq_inf' (originalWindowCuts_nonempty b (M - b))
    (fun q : ℕ × ℕ => originalWindowCost N P (s / 2 - γ) b (b + (M - b)) q.1 q.2)
  obtain ⟨hoprod, hopq⟩ := mem_filter.mp ho
  obtain ⟨hop, hoq⟩ := mem_product.mp hoprod
  obtain ⟨_hop0, hopa⟩ := mem_Icc.mp hop
  obtain ⟨_hoq0, hoqa⟩ := mem_Icc.mp hoq
  simp only [Nat.zero_add] at hopa hoqa
  obtain ⟨htprod, htuv⟩ := mem_filter.mp ht
  obtain ⟨htu, htv⟩ := mem_product.mp htprod
  obtain ⟨hbtu, htuM⟩ := mem_Icc.mp htu
  obtain ⟨_hbtv, htvM⟩ := mem_Icc.mp htv
  rw [Nat.add_sub_of_le hbM] at htuM htvM
  have hcost := hgain ((o.1 : ℝ) / M) ((o.2 : ℝ) / M) ((t.1 : ℝ) / M) ((t.2 : ℝ) / M)
    (div_nonneg (Nat.cast_nonneg _) hMr.le)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hopq) hMr.le)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hoqa) hMr.le)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbtu) hMr.le)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr htuv) hMr.le)
    ((div_le_one hMr).mpr (Nat.cast_le.mpr htvM))
  have hsamphead := originalWindowCost_sampled (κ := s / 2 - γ) (b := a)
    hN hM P (Nat.zero_le _) (hopa.trans haM) (hoqa.trans haM) hmatch
  have hsamptail := originalWindowCost_sampled (κ := s / 2 - γ) (b := M)
    hN hM P hbM htuM htvM hmatch
  have hmid : (((N : ℝ) * Real.log 2) * M) *
      (((D + s) / 2 - γ + eB) * ((b : ℝ) / M - (a : ℝ) / M)) =
        ((D + s) / 2 - γ + eB) * (((N : ℝ) * Real.log 2) * ((b : ℝ) - a)) := by
    field_simp
    <;> ring
  have hscaled := mul_le_mul_of_nonneg_left hcost hL.le
  unfold controlledJoinedCost at hscaled
  simp only [Nat.cast_zero, zero_div] at hsamphead
  simp only [div_self hMr.ne'] at hsamptail
  rw [mul_add, mul_add, hsamphead, hsamptail, hmid] at hscaled
  change originalWindowProfile N P (s / 2 - γ) 0 a =
    originalWindowCost N P (s / 2 - γ) 0 (0 + a) o.1 o.2 at hoval
  change originalWindowProfile N P (s / 2 - γ) b (M - b) =
    originalWindowCost N P (s / 2 - γ) b (b + (M - b)) t.1 t.2 at htval
  simp only [Nat.zero_add] at hoval
  rw [Nat.add_sub_of_le hbM] at htval
  rw [← hoval, ← htval] at hscaled
  have htrim := originalWindowProfile_trim_terminal (N := N) hbr hrM P (s / 2 - γ)
  nlinarith only [hscaled, htrim]

end Submission.Obl.br3_ren_wang.ProfileFunctional
