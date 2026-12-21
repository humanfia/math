import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeEntryNumerics
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassSource

/-! One small power envelope supplies every preclass mesh, norming scale and floor. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

def preclassRefinePower (J : ℕ) : ℕ := 312 * J + 5
def preclassMarkedPower (J : ℕ) : ℕ := 2000 * (J + 1)
def preclassRefineMesh (H : ℝ) (J : ℕ) : ℝ := (H ^ preclassRefinePower J)⁻¹

theorem preclass_mesh_bounds {H : ℝ} (hH : 729 ≤ H) (J : ℕ) :
    0 < preclassRefineMesh H J ∧ preclassRefineMesh H J ≤ 1 / 4 ∧
      2 ≤ H ^ 312 ∧ 2 ≤ H ^ preclassMarkedPower J := by
  have hH0 : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hT : 1 ≤ preclassRefinePower J := by unfold preclassRefinePower; omega
  have hP : 1 ≤ preclassMarkedPower J := by unfold preclassMarkedPower; omega
  have hpow : H ≤ H ^ preclassRefinePower J := by
    simpa only [pow_one] using pow_le_pow_right₀ hH1 hT
  refine ⟨by unfold preclassRefineMesh; positivity,?_,?_,?_⟩
  · unfold preclassRefineMesh
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 4) (by linarith : 4 ≤ H ^ preclassRefinePower J)
  · exact (by linarith : 2 ≤ H).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hH1 (by omega : 1 ≤ 312))
  · exact (by linarith : 2 ≤ H).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hH1 hP)

theorem preclass_norming_mesh {N α H : ℝ} (hN : 0 < N) (hH : 729 ≤ H)
    (hα : N ^ α ≤ H) (J : ℕ) :
    (H ^ 312) ^ J * (2 * N ^ α) * (2 * preclassRefineMesh H J) ≤ 1 / (4 * N ^ α) := by
  have hH0 : 0 < H := by linarith
  have hα0 : 0 < N ^ α := Real.rpow_pos_of_pos hN _
  have ht0 := (preclass_mesh_bounds hH J).1
  apply (le_div_iff₀ (by positivity : 0 < 4 * N ^ α)).mpr
  have hidentity : (H ^ 312) ^ J * H ^ 2 * preclassRefineMesh H J = (H ^ 3)⁻¹ := by
    unfold preclassRefineMesh preclassRefinePower
    rw [← pow_mul,← pow_add,show 312 * J + 5 = (312 * J + 2) + 3 by omega,pow_add]
    field_simp
    rw [← pow_add]
  calc _ = 16 * (H ^ 312) ^ J * (N ^ α) ^ 2 * preclassRefineMesh H J := by ring
       _ ≤ 16 * (H ^ 312) ^ J * H ^ 2 * preclassRefineMesh H J := by gcongr
       _ = 16 * (H ^ 3)⁻¹ := by rw [mul_assoc 16, mul_assoc 16, hidentity]
       _ ≤ 1 := by
         rw [← div_eq_mul_inv]
         apply (div_le_one (by positivity)).mpr
         exact (by linarith : 16 ≤ H).trans (by
           simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ H) (by omega : 1 ≤ 3))

set_option maxRecDepth 4096 in
theorem preclass_refined_count {H : ℝ} (hH : 729 ≤ H) (J : ℕ) :
    (Fintype.card (RefinedMark ((H ^ 100)⁻¹) (preclassRefineMesh H J)) : ℝ) ≤
      H ^ (1000 * (J + 1)) := by
  have hH0 : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hr : 0 < (H ^ 100)⁻¹ := by positivity
  have ht := (preclass_mesh_bounds hH J).1
  have hT : 1 ≤ H ^ preclassRefinePower J := one_le_pow₀ hH1
  have hinner : (1 / (2 * preclassRefineMesh H J) + 5) ^ 3 ≤
      H ^ (3 * preclassRefinePower J + 1) := by
    have hscalar : 1 / (2 * preclassRefineMesh H J) + 5 ≤ 6 * H ^ preclassRefinePower J := by
      have heq : 1 / (2 * preclassRefineMesh H J) = H ^ preclassRefinePower J / 2 := by
        unfold preclassRefineMesh
        field_simp
      rw [heq]
      linarith
    calc _ ≤ (6 * H ^ preclassRefinePower J) ^ 3 := by gcongr
         _ = 216 * H ^ (3 * preclassRefinePower J) := by rw [mul_pow,← pow_mul]; norm_num; congr 1; omega
         _ ≤ H * H ^ (3 * preclassRefinePower J) := by gcongr; linarith
         _ = _ := by rw [← pow_succ']
  calc _ ≤ 2 * (4 / ((H ^ 100)⁻¹) + 5) ^ 3 *
        (1 / (2 * preclassRefineMesh H J) + 5) ^ 3 := card_refinedMark_le hr ht
       _ ≤ 2 * H ^ 301 * H ^ (3 * preclassRefinePower J + 1) := by
         gcongr
         exact nativeEntry_core_count_envelope hH
       _ ≤ H * H ^ 301 * H ^ (3 * preclassRefinePower J + 1) := by gcongr; linarith
       _ = H ^ (3 * preclassRefinePower J + 303) := by
         rw [← pow_succ',← pow_add]
         congr 1
         omega
       _ ≤ _ := pow_le_pow_right₀ hH1 (by unfold preclassRefinePower; omega)

theorem quarterPacketBaseFactor_mono_radius {N loss τ κ r r' : ℝ}
    (hr : 0 ≤ r) (hrr' : r ≤ r') :
    quarterPacketBaseFactor N loss τ κ r ≤ quarterPacketBaseFactor N loss τ κ r' := by
  unfold quarterPacketBaseFactor
  apply mul_le_mul' le_rfl
  apply ENNReal.ofReal_le_ofReal
  gcongr

theorem preclass_quarter_factor {N loss τ κ H : ℝ}
    (hN : 0 < N) (hκ : 1 ≤ κ) (hH : 729 ≤ H)
    (hκH : κ ≤ H) (hloss : N ^ loss ≤ H) (hτ : N ^ τ ≤ H) (J : ℕ) :
    quarterPacketBaseFactor N loss τ κ ((H ^ 100)⁻¹ * preclassRefineMesh H J) ≤ 1 := by
  have ht := (preclass_mesh_bounds hH J).2.1
  have ht0 := (preclass_mesh_bounds hH J).1
  have hH0 : 0 < H := by linarith
  apply (quarterPacketBaseFactor_mono_radius (by positivity :
      0 ≤ (H ^ 100)⁻¹ * preclassRefineMesh H J) ?_).trans
    (quarterPacketBaseFactor_envelope hN hκ (by linarith) hκH hloss hτ)
  have hH0 : 0 < H := by linarith
  exact mul_le_of_le_one_right (by positivity) (by linarith : preclassRefineMesh H J ≤ 1)

set_option maxRecDepth 4096 in
theorem preclass_parent_norming_floor {N loss τ κ H : ℝ}
    (hN : 0 < N) (hκ : 1 ≤ κ) (hH : 729 ≤ H)
    (hκH : κ ≤ H) (hloss : N ^ loss ≤ H) (hτ : N ^ τ ≤ H) :
    quarterPacketBaseFactor N loss τ κ ((H ^ 100)⁻¹) * ENNReal.ofReal (H ^ 312)⁻¹ <
      ENNReal.ofReal (H ^ 310)⁻¹ := by
  have hH0 : 0 < H := by linarith
  calc _ ≤ 1 * ENNReal.ofReal (H ^ 312)⁻¹ :=
         mul_le_mul' (quarterPacketBaseFactor_envelope hN hκ (by linarith) hκH hloss hτ) le_rfl
       _ = ENNReal.ofReal (H ^ 312)⁻¹ := one_mul _
       _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
         (inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by linarith : 1 < H) (by norm_num : 310 < 312)))

theorem power_inverse_loss {H : ℝ} (hH : 1 ≤ H) {a p : ℕ} (hap : a + 8 ≤ p) :
    H ^ a * (H ^ p)⁻¹ * H ^ 2 ≤ (H ^ 6)⁻¹ := by
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hh : H ^ a * H ^ 2 * H ^ 6 ≤ H ^ p := by
    rw [← pow_add,← pow_add]
    exact pow_le_pow_right₀ hH (by omega)
  have hdiv : (H ^ a * H ^ 2) / H ^ p ≤ 1 / H ^ 6 :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa only [one_mul] using hh)
  convert hdiv using 1 <;> rw [div_eq_mul_inv] <;> ring

theorem preclass_floor_component {H : ℝ} (hH : 1 ≤ H) {a p : ℕ} (hap : a + 8 ≤ p)
    {count factor budget : ENNReal} (hc : count ≤ ENNReal.ofReal (H ^ a))
    (hf : factor ≤ 1) (hb : budget ≤ ENNReal.ofReal (H ^ 2)) :
    count * (factor * ENNReal.ofReal (H ^ p)⁻¹) * budget ≤ ENNReal.ofReal (H ^ 6)⁻¹ := by
  calc _ ≤ ENNReal.ofReal (H ^ a) * (1 * ENNReal.ofReal (H ^ p)⁻¹) *
           ENNReal.ofReal (H ^ 2) := mul_le_mul' (mul_le_mul' hc (mul_le_mul' hf le_rfl)) hb
       _ = ENNReal.ofReal (H ^ a * (H ^ p)⁻¹ * H ^ 2) := by
         rw [one_mul,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
       _ ≤ _ := ENNReal.ofReal_le_ofReal (power_inverse_loss hH hap)

set_option maxRecDepth 4096 in
theorem preclass_loss_envelope {N loss τ κ α H : ℝ} {m : ℕ}
    (hN : 0 < N) (hκ : 1 ≤ κ) (hH : 729 ≤ H)
    (hmH : 64 * (m : ℝ) ≤ H) (hκH : κ ≤ H) (hαH : N ^ α ≤ H)
    (hloss : N ^ loss ≤ H) (hτ : N ^ τ ≤ H) (J : ℕ) :
    preclassLoss N loss τ κ α m ((H ^ 100)⁻¹) (preclassRefineMesh H J)
      (H ^ preclassMarkedPower J) (ENNReal.ofReal (H ^ 310)⁻¹)
      (ENNReal.ofReal (H ^ preclassMarkedPower J)⁻¹) ≤ ENNReal.ofReal (3 * (H ^ 6)⁻¹) := by
  have hH0 : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  let budget := ENNReal.ofReal (N ^ α) * ENNReal.ofReal (m : ℝ)
  have hb : budget ≤ ENNReal.ofReal (H ^ 2) := by
    calc _ ≤ ENNReal.ofReal H * ENNReal.ofReal H :=
           mul_le_mul' (ENNReal.ofReal_le_ofReal hαH)
             (ENNReal.ofReal_le_ofReal (by nlinarith only [hmH,hm0] : (m : ℝ) ≤ H))
         _ = _ := by rw [← ENNReal.ofReal_mul hH0.le,pow_two]
  have hr : 0 < (H ^ 100)⁻¹ := by positivity
  have hparent : (Fintype.card (CoreSignMark ((H ^ 100)⁻¹)) : ℝ) ≤ H ^ 302 := by
    calc _ ≤ 2 * (4 / ((H ^ 100)⁻¹) + 5) ^ 3 := card_coreSignMark_le hr
         _ ≤ H * H ^ 301 := by gcongr; linarith; exact nativeEntry_core_count_envelope hH
         _ = _ := by rw [← pow_succ']
  have hpc : (Fintype.card (CoreSignMark ((H ^ 100)⁻¹)) : ENNReal) ≤ ENNReal.ofReal (H ^ 302) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hparent
  have hrc : (Fintype.card (RefinedMark ((H ^ 100)⁻¹) (preclassRefineMesh H J)) : ENNReal) ≤
      ENNReal.ofReal (H ^ (1000 * (J + 1))) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (preclass_refined_count hH J)
  have hp310 := preclass_floor_component hH1 (by norm_num : 302 + 8 ≤ 310) hpc (le_refl (1 : ENNReal)) hb
  have hpRef := preclass_floor_component hH1
    (by unfold preclassMarkedPower; omega : 1000 * (J + 1) + 8 ≤ preclassMarkedPower J)
    hrc (le_refl (1 : ENNReal)) hb
  have hpCrit := preclass_floor_component hH1
    (by unfold preclassMarkedPower; omega : 1000 * (J + 1) + 8 ≤ preclassMarkedPower J)
    hrc (preclass_quarter_factor hN hκ hH hκH hloss hτ J) hb
  simp only [one_mul] at hp310 hpRef
  unfold preclassLoss
  rw [add_mul,add_mul]
  exact (add_le_add (add_le_add hpCrit hp310) hpRef).trans_eq (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring)

theorem preclass_source_mass_floor {N κ α H : ℝ}
    (hN : 0 < N) (hκ : 0 < κ) (hH : 729 ≤ H) (hκH : κ ≤ H) (hαH : N ^ α ≤ H) :
    (H ^ 3)⁻¹ ≤ N ^ (-α) * κ⁻¹ / 32 := by
  have hH0 : 0 < H := by linarith
  have hα0 : 0 < N ^ α := Real.rpow_pos_of_pos hN _
  have hden : 32 * N ^ α * κ ≤ H ^ 3 := by
    calc _ ≤ H * H * H := by gcongr; linarith
         _ = _ := by ring
  have hh := inv_anti₀ (by positivity : 0 < 32 * N ^ α * κ) hden
  convert hh using 1 <;> rw [Real.rpow_neg hN.le] <;> field_simp

theorem preclass_retained_mass {H : ℝ} (hH : 729 ≤ H) {before after loss : ENNReal}
    (hm : ENNReal.ofReal (H ^ 3)⁻¹ ≤ before)
    (hl : loss ≤ ENNReal.ofReal (3 * (H ^ 6)⁻¹)) (hc : before ≤ after + loss) :
    ENNReal.ofReal (H ^ 4)⁻¹ ≤ after := by
  have hH0 : 0 < H := by linarith
  have hnum : (H ^ 4)⁻¹ + 3 * (H ^ 6)⁻¹ ≤ (H ^ 3)⁻¹ := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < H ^ 6)).mp
    have hscalar : H ^ 2 + 3 ≤ H ^ 3 := by
      have h2 : 4 ≤ H ^ 2 := by nlinarith
      nlinarith [mul_nonneg (by linarith : 0 ≤ H - 2) (sq_nonneg H)]
    convert hscalar using 1 <;> field_simp <;> ring
  have hh : ENNReal.ofReal (H ^ 4)⁻¹ + loss ≤ before := by
    calc _ ≤ ENNReal.ofReal (H ^ 4)⁻¹ + ENNReal.ofReal (3 * (H ^ 6)⁻¹) := add_le_add le_rfl hl
         _ = ENNReal.ofReal ((H ^ 4)⁻¹ + 3 * (H ^ 6)⁻¹) :=
           (ENNReal.ofReal_add (by positivity) (by positivity)).symm
         _ ≤ ENNReal.ofReal (H ^ 3)⁻¹ := ENNReal.ofReal_le_ofReal hnum
         _ ≤ _ := hm
  exact ENNReal.le_of_add_le_add_right (ne_of_lt (hl.trans_lt ENNReal.ofReal_lt_top)) (hh.trans hc)

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
