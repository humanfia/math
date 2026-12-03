import Submission.Obl.br3_forced_root_gap_rate_improvement.PhysicalBuffer
import Submission.Obl.br3_packet_preliminary_rate.Counting

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical
open Finset
open Submission.Lib.BR3PacketAssembly

namespace PacketSystem

variable {S : PacketSystem} {B : ClassBounds}

/-- Natural separation bounds a literal subset of observations by its
occupied fine time boxes and its two physical coordinate radii. -/
theorem card_local_sites_le (hS : S.InClass B) (T : Finset (Fin S.m))
    (V : E2) (X : ℤ → E2) {Rv Rx : ℝ} (hv : 0 ≤ Rv) (hx : 0 ≤ Rx)
    (hV : ∀ O ∈ T, ‖S.W O - V‖ ≤ Rv)
    (hX : ∀ O ∈ T, ‖S.refPos O - X (S.box (S.c O))‖ ≤ Rx) :
    (T.card : ℝ) ≤ B.J * ((T.image (fun O => S.box (S.c O))).card : ℝ) *
      ((8 * (Rv / S.ρt) + 2) ^ 2 * (8 * (Rx / S.σt) + 2) ^ 2) := by
  have hρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have hσ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.sigmat_pos hS
  let boxes := T.image (fun O => S.box (S.c O))
  have hmaps : ∀ O ∈ T, (S.scol O, S.box (S.c O)) ∈ Finset.range B.J ×ˢ boxes := by
    intro O hO
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hS.2.2.2.2.2.2.2.2.2.2.2.1 O), Finset.mem_image_of_mem _ hO⟩
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber : ∀ x ∈ Finset.range B.J ×ˢ boxes,
      ((T.filter (fun O => (S.scol O, S.box (S.c O)) = x)).card : ℝ) ≤
        (8 * (Rv / S.ρt) + 2) ^ 2 * (8 * (Rx / S.σt) + 2) ^ 2 := by
    intro x _
    refine Submission.Obl.br3_restricted_root_packet_bounds.phase_space_count_le _
      (fun O => S.ρt⁻¹ • S.W O) (fun O => S.σt⁻¹ • S.refPos O) ?_
      (S.ρt⁻¹ • V) (S.σt⁻¹ • X x.2) (div_nonneg hv hρ.le) (div_nonneg hx hσ.le) ?_ ?_
    · intro O hO O' hO' hne
      have heq := (Finset.mem_filter.mp hO).2.trans (Finset.mem_filter.mp hO').2.symm
      rcases hS.2.2.2.2.2.2.2.2.2.2.2.2.1 O O' hne
        (congrArg Prod.fst heq) (congrArg Prod.snd heq) with h | h
      · exact Or.inl (Submission.Obl.br3_packet_preliminary_rate.one_le_norm_smul_inv_sub hρ h)
      · exact Or.inr (Submission.Obl.br3_packet_preliminary_rate.one_le_norm_smul_inv_sub hσ h)
    · intro O hO
      rw [Submission.Obl.br3_packet_preliminary_rate.norm_smul_inv_sub hρ]
      exact div_le_div_of_nonneg_right (hV O (Finset.mem_filter.mp hO).1) hρ.le
    · intro O hO
      have hb := congrArg Prod.snd (Finset.mem_filter.mp hO).2
      rw [Submission.Obl.br3_packet_preliminary_rate.norm_smul_inv_sub hσ, ← hb]
      exact div_le_div_of_nonneg_right (hX O (Finset.mem_filter.mp hO).1) hσ.le
  rw [hcard]
  push_cast
  calc
    _ ≤ ∑ x ∈ Finset.range B.J ×ˢ boxes,
        (8 * (Rv / S.ρt) + 2) ^ 2 * (8 * (Rx / S.σt) + 2) ^ 2 :=
      Finset.sum_le_sum hfiber
    _ = _ := by simp [boxes, mul_assoc]

/-- One earlier dyadic box has exactly the expected number of possible
fine boxes, including sites at the closed final endpoint. -/
theorem card_fine_boxes_le (hS : S.InClass B) (T : Finset (Fin S.m))
    {r : ℝ} (hrt : r ≤ S.t) (b : ℤ)
    (hbox : ∀ O ∈ T, earlierBox S r (S.c O) = b) :
    (T.image (fun O => S.box (S.c O))).card ≤
      2 ^ (S.nt - TimeBoxes.exponent S.ε r) := by
  let N := 2 ^ (S.nt - TimeBoxes.exponent S.ε r)
  have hN : (0 : ℤ) < N := by dsimp [N]; positivity
  have hsub : T.image (fun O => S.box (S.c O)) ⊆ Finset.Ico (b * N) (b * N + N) := by
    intro v hv
    obtain ⟨O, hO, rfl⟩ := Finset.mem_image.mp hv
    have heq : S.box (S.c O) / (N : ℤ) = b := by
      rw [← hbox O hO]
      exact (timeBox_at_earlier_depth hS.1 hS.2.1 hrt (S.c O)).symm
    exact Finset.mem_Ico.mpr ((Int.ediv_eq_iff_of_pos hN).mp heq)
  apply (Finset.card_le_card hsub).trans
  rw [Int.card_Ico]
  simp only [add_sub_cancel_left]
  change (N : ℤ).toNat ≤ N
  simp only [Int.toNat_natCast, le_refl]

/-- The fine and earlier midpoint displacement is controlled by the earlier
scale, uniformly over the closed last box. -/
theorem fineCenter_sub_earlierCenter_le (hS : S.InClass B) {r : ℝ} (hrt : r ≤ S.t)
    (O : Fin S.m) :
    |S.boxCenter (S.box (S.c O)) - earlierCenter S r (S.c O)| ≤ 2 * S.ε ^ r := by
  have hc := (hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O).1
  have hf : |S.boxCenter (S.box (S.c O)) - S.c O| ≤ S.ε ^ S.t := by
    rw [abs_sub_comm]
    exact (TimeBoxes.dist_center_le S.nt hc).trans
      ((div_le_div_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 1) (by positivity)).trans
        (TimeBoxes.width_le hS.1 S.t))
  have he := earlierCenter_near hS.1 hc (r := r)
  have hpow := Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le hrt
  calc
    _ ≤ |S.boxCenter (S.box (S.c O)) - S.c O| +
        |S.c O - earlierCenter S r (S.c O)| := abs_sub_le _ _ _
    _ ≤ S.ε ^ S.t + S.ε ^ r := add_le_add hf (by rwa [abs_sub_comm])
    _ ≤ _ := by linarith

/-- Local packing for a physical earlier coarse tube. The center of the
fine position ball is allowed to vary with the fine time box, as required
by actual transport. -/
theorem card_sites_in_earlier_tube_le (hS : S.InClass B) (T : Finset (Fin S.m))
    {r : ℝ} (hrt : r ≤ S.t) (b : ℤ) (V X : E2) {Rv Rx : ℝ}
    (hv : 0 ≤ Rv) (hx : 0 ≤ Rx)
    (hbox : ∀ O ∈ T, earlierBox S r (S.c O) = b)
    (hV : ∀ O ∈ T, ‖S.W O - V‖ ≤ Rv)
    (hX : ∀ O ∈ T, ‖earlierPosition S r (S.c O) (S.W O) (S.Y O) - X‖ ≤ Rx) :
    (T.card : ℝ) ≤ B.J * (2 : ℝ) ^ (S.nt - TimeBoxes.exponent S.ε r) *
      ((8 * (Rv / S.ρt) + 2) ^ 2 *
        (8 * ((Rx + 2 * S.ε ^ r * Rv) / S.σt) + 2) ^ 2) := by
  have hεr : 0 < S.ε ^ r := Real.rpow_pos_of_pos hS.1 r
  let cr := TimeBoxes.center (TimeBoxes.exponent S.ε r) b
  have hcr (O : Fin S.m) (hO : O ∈ T) : earlierCenter S r (S.c O) = cr := by
    unfold earlierCenter
    rw [hbox O hO]
  have hpositions : ∀ O ∈ T, ‖S.refPos O - (X + (S.boxCenter (S.box (S.c O)) - cr) • V)‖ ≤
      Rx + 2 * S.ε ^ r * Rv := by
    intro O hO
    have heq : S.refPos O - (X + (S.boxCenter (S.box (S.c O)) - cr) • V) =
        (earlierPosition S r (S.c O) (S.W O) (S.Y O) - X) +
          (S.boxCenter (S.box (S.c O)) - cr) • (S.W O - V) := by
      unfold Submission.Obl.br3_packet_preliminary_rate.PacketSystem.refPos earlierPosition
      rw [hcr O hO]
      module
    rw [heq]
    calc
      _ ≤ ‖earlierPosition S r (S.c O) (S.W O) (S.Y O) - X‖ +
          ‖(S.boxCenter (S.box (S.c O)) - cr) • (S.W O - V)‖ := norm_add_le _ _
      _ = _ + |S.boxCenter (S.box (S.c O)) - cr| * ‖S.W O - V‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ Rx + (2 * S.ε ^ r) * Rv := add_le_add (hX O hO)
        (mul_le_mul (by simpa only [hcr O hO] using fineCenter_sub_earlierCenter_le hS hrt O)
          (hV O hO) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hcard := card_local_sites_le hS T V (fun box => X + (S.boxCenter box - cr) • V)
    hv (by positivity : 0 ≤ Rx + 2 * S.ε ^ r * Rv) hV hpositions
  have hboxes := card_fine_boxes_le hS T hrt b hbox
  have hboxes' : ((T.image (fun O => S.box (S.c O))).card : ℝ) ≤
      (2 : ℝ) ^ (S.nt - TimeBoxes.exponent S.ε r) := by exact_mod_cast hboxes
  exact hcard.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hboxes' (Nat.cast_nonneg _)) (by positivity))

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
