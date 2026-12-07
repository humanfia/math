import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalPacking
import Submission.Obl.br3_forced_root_gap_rate_improvement.GridGeometry
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteMenu
import Submission.Obl.br3_packet_preliminary_rate.ContribGeometry
import Submission.Lib.BR3PacketCut.IntersectionEntropy

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical
open Submission.Lib.BR3PacketAssembly
open Submission.Lib.BR3PacketFinite.Information

noncomputable def bufferMultiplicity (B : ClassBounds) (C : ℝ) : ℝ :=
  2 * B.J * (1024 * C + 2) ^ 2 * (4096 * C + 2) ^ 2

namespace PacketSystem

variable {S : PacketSystem} {B : ClassBounds}

/-- The spatial-to-fine scale ratio at an earlier reference time. -/
theorem early_position_scale_ratio (hS : S.InClass B) (r : ℝ) :
    S.ρt * S.ε ^ r / S.σt = S.ε ^ (-(S.t - r)) := by
  have hρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have hσ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.sigmat_pos hS
  apply Real.log_injOn_pos (div_pos (mul_pos hρ (Real.rpow_pos_of_pos hS.1 _)) hσ)
    (Real.rpow_pos_of_pos hS.1 _)
  rw [Real.log_div (mul_pos hρ (Real.rpow_pos_of_pos hS.1 _)).ne' hσ.ne',
    Real.log_mul hρ.ne' (Real.rpow_pos_of_pos hS.1 _).ne', Real.log_rpow hS.1,
    Real.log_rpow hS.1,
    Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_rhot_eq hS,
    Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_sigmat_eq hS,
    Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq hS]
  ring

/-- A fiber of the actual buffered coarse key contains at most three
missing dimensions per unit of duration: one time and two position coordinates.
The bound is uniform in every packet and current probability law. -/
theorem card_bufferedKey_fiber_le (hS : S.InClass B) {C r : ℝ}
    (hC : 0 < C) (hr : 0 ≤ r) (hrt : r ≤ S.t) (j : Fin 16)
    (key : ℝ × (Fin 4 → ℤ)) :
    ((Finset.univ.filter (fun O => bufferedKey S C r ((S.HP - S.t) / 2) j
      (S.c O) (S.W O) (S.Y O) = key)).card : ℝ) ≤
      bufferMultiplicity B C * S.ε ^ (-3 * (S.t - r)) := by
  let u := (S.HP - S.t) / 2
  let T := Finset.univ.filter (fun O => bufferedKey S C r u j (S.c O) (S.W O) (S.Y O) = key)
  have hεu : 0 < S.ε ^ u := Real.rpow_pos_of_pos hS.1 _
  have hεr : 0 < S.ε ^ r := Real.rpow_pos_of_pos hS.1 _
  have hεru : 0 < S.ε ^ (r + u) := Real.rpow_pos_of_pos hS.1 _
  have hεend : 0 < S.ε ^ (-3 * (S.t - r)) := Real.rpow_pos_of_pos hS.1 _
  have hρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have hσ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.sigmat_pos hS
  have hscale : S.ε ^ u = S.ρt :=
    (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_eq_rpow hS).symm
  by_cases hT : T.Nonempty
  · obtain ⟨O₀, hO₀⟩ := hT
    have hkey₀ := (Finset.mem_filter.mp hO₀).2
    have hgeo (O : Fin S.m) (hO : O ∈ T) := bufferedKey_distances hS.1 hC j
      (((Finset.mem_filter.mp hO).2).trans hkey₀.symm)
    have hcard := card_sites_in_earlier_tube_le hS T hrt
      (earlierBox S r (S.c O₀)) (S.W O₀) (earlierPosition S r (S.c O₀) (S.W O₀) (S.Y O₀))
      (show 0 ≤ 128 * C * S.ε ^ u by positivity)
      (show 0 ≤ 256 * C * S.ε ^ (r + u) by positivity)
      (fun O hO => (hgeo O hO).1) (fun O hO => (hgeo O hO).2.1)
      (fun O hO => (hgeo O hO).2.2)
    have hRv : 128 * C * S.ε ^ u / S.ρt = 128 * C := by rw [hscale]; field_simp
    have hRx : (256 * C * S.ε ^ (r + u) + 2 * S.ε ^ r * (128 * C * S.ε ^ u)) / S.σt =
        512 * C * S.ε ^ (-(S.t - r)) := by
      rw [Real.rpow_add hS.1, hscale]
      calc
        _ = 512 * C * (S.ρt * S.ε ^ r / S.σt) := by ring
        _ = _ := by rw [early_position_scale_ratio hS]
    rw [hRv, hRx] at hcard
    have hz : 1 ≤ S.ε ^ (-(S.t - r)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hS.1 hS.2.1.le (by linarith)
    have htcount := time_refinement_count_bound hS.1 hS.2.1 hr hrt
    have hfactor : (8 * (512 * C * S.ε ^ (-(S.t - r))) + 2) ^ 2 ≤
        (4096 * C + 2) ^ 2 * (S.ε ^ (-(S.t - r))) ^ 2 := by
      have hlin : 8 * (512 * C * S.ε ^ (-(S.t - r))) + 2 ≤
          (4096 * C + 2) * S.ε ^ (-(S.t - r)) := by nlinarith only [hz]
      calc
        _ ≤ ((4096 * C + 2) * S.ε ^ (-(S.t - r))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlin 2
        _ = _ := mul_pow _ _ _
    have hpow : S.ε ^ (-(S.t - r)) * (S.ε ^ (-(S.t - r))) ^ 2 =
        S.ε ^ (-3 * (S.t - r)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS.1.le, ← Real.rpow_add hS.1]
      congr 1
      ring
    change (T.card : ℝ) ≤ _
    refine hcard.trans ?_
    calc
      _ ≤ B.J * (2 * S.ε ^ (-(S.t - r))) *
          ((8 * (128 * C) + 2) ^ 2 * ((4096 * C + 2) ^ 2 * (S.ε ^ (-(S.t - r))) ^ 2)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left htcount (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hfactor (by positivity)) (by positivity) (by positivity)
      _ = _ := by unfold bufferMultiplicity; rw [← hpow]; ring
  · have hz : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    change (T.card : ℝ) ≤ _
    rw [hz, Finset.card_empty, Nat.cast_zero]
    unfold bufferMultiplicity
    positivity

end PacketSystem

namespace ExtendedLaw

/-- Missing physical observation data in the prepared grid costs three
units per missing time depth, plus one fixed class constant. The law may
have arbitrary stochastic incoming labels and arbitrary prior restrictions. -/
theorem observation_entropy_given_buffered_grid
    {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B) (hJ : 0 < B.J)
    {C r : ℝ} (hC : 0 < C) (hr : 0 ≤ r) (hrt : r ≤ S.t) (j : Fin 16)
    {k : ℕ} {D : Fin k → Aperture}
    {Ω P : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]
    (p : ExtendedLaw S D Ω) (coarse : Fin S.m → P)
    (decode : P → ℝ × (Fin 4 → ℤ))
    (hkey : ∀ O, decode (coarse O) = PacketSystem.bufferedKey S C r ((S.HP - S.t) / 2) j
      (S.c O) (S.W O) (S.Y O)) :
    conditional (tableMeasure p.probability) p.site (fun ω => coarse (p.site ω)) ≤
      3 * (S.t - r) * S.ℓ + Real.log (bufferMultiplicity B C + 1) := by
  haveI : Nonempty Ω := by
    by_contra! he
    haveI : IsEmpty Ω := he
    have h := p.total
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
    norm_num at h
  haveI : Nonempty (Fin S.m) := ⟨p.site (Classical.choice inferInstance)⟩
  haveI := tableMeasure_probability p.probability p.nonneg p.total
  let scale := S.ε ^ (-3 * (S.t - r))
  have hscale : 0 < scale := Real.rpow_pos_of_pos hS.1 _
  have hscale1 : 1 ≤ scale := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    hS.1 hS.2.1.le (by linarith)
  have hM : 0 < bufferMultiplicity B C := by
    unfold bufferMultiplicity
    have hJ' : (0 : ℝ) < B.J := Nat.cast_pos.mpr hJ
    positivity
  let N := Nat.ceil (bufferMultiplicity B C * scale)
  have hN : 0 < N := Nat.ceil_pos.mpr (mul_pos hM hscale)
  let list := fun c : P => Finset.univ.filter (fun O => coarse O = c)
  have hcard (c : P) : (list c).card ≤ N := by
    have hsub : list c ⊆ Finset.univ.filter (fun O =>
        PacketSystem.bufferedKey S C r ((S.HP - S.t) / 2) j
          (S.c O) (S.W O) (S.Y O) = decode c) := by
      intro O hO
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← hkey, (Finset.mem_filter.mp hO).2]
    have hb := PacketSystem.card_bufferedKey_fiber_le hS hC hr hrt j (decode c)
    have hceil : bufferMultiplicity B C * scale ≤ (N : ℝ) := Nat.le_ceil _
    have hcard' : ((list c).card : ℝ) ≤ (N : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hb.trans hceil)
    exact_mod_cast hcard'
  have hentropy := conditional_le_log_of_lists (tableMeasure p.probability) p.site
    (fun ω => coarse (p.site ω)) list
    (fun ω => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) hcard
  have hNbound : (N : ℝ) ≤ (bufferMultiplicity B C + 1) * scale := by
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hM.le hscale.le)
    change (N : ℝ) < bufferMultiplicity B C * scale + 1 at hceil
    nlinarith only [hceil, hscale1]
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hN) hNbound
  rw [Real.log_mul (by positivity : bufferMultiplicity B C + 1 ≠ 0) hscale.ne',
    Real.log_rpow hS.1,
    Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq hS] at hlog
  exact hentropy.trans (by nlinarith only [hlog])

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
