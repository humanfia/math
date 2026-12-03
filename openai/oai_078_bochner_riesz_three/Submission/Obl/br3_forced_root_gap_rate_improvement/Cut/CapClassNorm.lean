-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/CapClassNorm.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.FloorFreeTransport
import Submission.Obl.br3_packet_preliminary_rate.ContribCover

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

/-- The unit caps of a bounded source region form a fixed finite cover.
Thus the same literal cap counts control the norm option, with only a
class-dependent fixed logarithmic error. -/
theorem cap_class_norm_le {S : PacketSystem} {B : ClassBounds}
    (hB : B.Valid) (hS : S.InClass B) {γ m g : ℝ} (hm : 0 < m)
    (hE : 0 < ∑ i, ‖S.co i‖ ^ 2)
    (hsource : ∀ i, S.co i ≠ 0 → ‖S.co i‖ ^ 2 ≤ m)
    (hcounts : ∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ S.HP / 2 →
      ∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2),
        ((activeRootCap S U z w b a).card : ℝ) ≤
          (1 / S.ε) ^ (g - apWeight γ b a)) :
    (3 / 2 : ℝ) * Real.log (∑ i, ‖S.co i‖ ^ 2) ≤ capClassValueNat S m g +
      (1 / 2 : ℝ) * Real.log (((2 * ⌈B.R⌉₊ + 1) ^ 4 : ℕ) : ℝ) := by
  classical
  let M := ⌈B.R⌉₊
  let cls := Finset.univ.filter fun i => S.co i ≠ 0
  let C := Tags.CoverAlphabet M
  let z (t : C) := Tags.tagCenter M LinearIsometry.id 0 1 1 t.1
  let w (t : C) := Tags.tagCenter M LinearIsometry.id 0 1 1 t.2
  have hHP : 0 ≤ S.HP := hB.2.1.le.trans
    (hS.2.2.2.2.2.1.trans hS.2.2.2.2.2.2.1)
  have htagged (v : E2) (hv : ‖v‖ ≤ B.R) :
      InRect LinearIsometry.id
        (Tags.tagCenter M LinearIsometry.id 0 1 1 (Tags.pointTag M LinearIsometry.id 0 1 1 v)) 1 1 v := by
    apply Tags.mem_tagged_rect LinearIsometry.id 0 v zero_lt_one zero_lt_one
    constructor
    · simpa only [InRect, LinearIsometry.id_apply, sub_zero, mul_one, Real.norm_eq_abs, M] using
        (PiLp.norm_apply_le v 0).trans (hv.trans (Nat.le_ceil B.R))
    · simpa only [InRect, LinearIsometry.id_apply, sub_zero, mul_one, Real.norm_eq_abs, M] using
        (PiLp.norm_apply_le v 1).trans (hv.trans (Nat.le_ceil B.R))
  have hsub : cls ⊆ Finset.univ.biUnion (fun t : C => activeRootCap S LinearIsometry.id (z t) (w t) 0 0) := by
    intro i hi
    let t : C := (Tags.pointTag M LinearIsometry.id 0 1 1 (S.V i),
      Tags.pointTag M LinearIsometry.id 0 1 1 (S.X i))
    apply Finset.mem_biUnion.mpr
    refine ⟨t, Finset.mem_univ _, Finset.mem_filter.mpr ?_⟩
    refine ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, ?_, ?_⟩
    · simpa only [Real.rpow_zero] using htagged (S.V i) (inClass_atomWindow hS i).1
    · simpa only [Real.rpow_zero] using htagged (S.X i) (inClass_atomWindow hS i).2.1
  have hCcard : Fintype.card C = (2 * M + 1) ^ 4 := by
    simp only [C, Tags.CoverAlphabet, Fintype.card_prod, Fintype.card_fin]
    ring
  have hcard : (cls.card : ℝ) ≤ ((2 * M + 1) ^ 4 : ℕ) * (1 / S.ε) ^ g := by
    have hc : cls.card ≤ ∑ t : C, (activeRootCap S LinearIsometry.id (z t) (w t) 0 0).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc
      _ ≤ ∑ t : C, ((activeRootCap S LinearIsometry.id (z t) (w t) 0 0).card : ℝ) := by exact_mod_cast hc
      _ ≤ ∑ _ : C, (1 / S.ε) ^ g := Finset.sum_le_sum fun t _ => by
        simpa only [apWeight, mul_zero, add_zero, sub_zero] using
          hcounts 0 0 le_rfl le_rfl (by linarith) LinearIsometry.id (z t) (w t)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, hCcard, nsmul_eq_mul]
  have henergy : (∑ i, ‖S.co i‖ ^ 2) ≤ (cls.card : ℝ) * m := by
    have heq : (∑ i, ‖S.co i‖ ^ 2) = ∑ i ∈ cls, ‖S.co i‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ cls)
      intro i _ hi
      have hz : S.co i = 0 := by simpa only [cls, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hi
      simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [heq]
    exact (Finset.sum_le_sum fun i hi => hsource i (Finset.mem_filter.mp hi).2).trans_eq (by simp only [Finset.sum_const, nsmul_eq_mul]; rfl)
  have hcls : (0 : ℝ) < cls.card := by nlinarith
  have hClog := Real.log_le_log hcls hcard
  have hCp : (0 : ℝ) < ((2 * M + 1) ^ 4 : ℕ) := by positivity
  rw [Real.log_mul hCp.ne' (Real.rpow_pos_of_pos (one_div_pos.mpr hS.1) g).ne',
    Real.log_rpow (one_div_pos.mpr hS.1)] at hClog
  have hlogE := Real.log_le_log hE henergy
  rw [Real.log_mul hcls.ne' hm.ne'] at hlogE
  change Real.log (cls.card : ℝ) ≤ Real.log (((2 * M + 1) ^ 4 : ℕ) : ℝ) + g * S.ℓ at hClog
  dsimp only [capClassValueNat, cls, M] at *
  nlinarith

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
