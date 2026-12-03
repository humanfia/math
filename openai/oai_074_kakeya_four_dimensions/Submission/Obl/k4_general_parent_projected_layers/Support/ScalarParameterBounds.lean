/- Adapted from this LOT tree o222, session x0774, commit 1823dd94,
   Submission/Obl/k4_projected_parent_contact_reduction/ScalarParameterBounds.lean. -/
import Submission.Obl.k4_general_parent_projected_layers.Support.MeshProjection
import Submission.Obl.k4_general_parent_projected_layers.NativeMesh.RootMeshTransport

/-! The scalar density parameter has fixed-power bounds without a prior-mass floor. -/

namespace Submission.Obl.k4_general_parent_projected_layers

open Submission.Obl.k4_general_parent_projected_layers.NativeMesh
open Submission.Lib.K4AffineMeshCaps

open MeasureTheory Set

noncomputable section

theorem scalar_unit_cap_mass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (time y x : Ω → ℝ) {sigma A L c : ℝ}
    (hs : 0 < sigma) (hs1 : sigma ≤ 1) (hA : 0 ≤ A) (hL : 1 ≤ L) (hc : 0 ≤ c)
    (hbound : ∀ᵐ p ∂μ, |time p| ≤ 1 ∧ |y p| ≤ L ∧ |x p| ≤ L)
    (hcap : ∀ q : Fin 3 → ℤ,
      μ {p | (![⌊time p / sigma⌋, ⌊y p / sigma⌋, ⌊x p⌋] : Fin 3 → ℤ) = q} ≤
        ENNReal.ofReal (A * sigma ^ 2 * c)) :
    μ univ ≤ ENNReal.ofReal (216 * A * L ^ 2 * c) := by
  classical
  have hL0 : 0 ≤ L := (zero_le_one : (0 : ℝ) ≤ 1).trans hL
  obtain ⟨Ft, hFt, htime⟩ := interval_mesh_cover hs (by norm_num : (0 : ℝ) ≤ 1) 0
  obtain ⟨Fy, hFy, hy⟩ := interval_mesh_cover hs hL0 0
  obtain ⟨Fx, hFx, hx⟩ := interval_mesh_cover (by norm_num : (0 : ℝ) < 1) hL0 0
  let Q : Fin 3 → Finset ℤ := ![Ft, Fy, Fx]
  let F := Fintype.piFinset Q
  let code : Ω → Fin 3 → ℤ := fun p => ![⌊time p / sigma⌋, ⌊y p / sigma⌋, ⌊x p⌋]
  have hcover : ∀ᵐ p ∂μ, code p ∈ F := by
    filter_upwards [hbound] with p hp
    apply Fintype.mem_piFinset.mpr
    intro i
    fin_cases i
    · exact htime _ (by simpa only [sub_zero] using hp.1)
    · exact hy _ (by simpa only [sub_zero] using hp.2.1)
    · change ⌊x p⌋ ∈ Fx
      simpa only [div_one] using hx _ (by simpa only [sub_zero] using hp.2.2)
  have htarea : (Ft.card : ℝ) * sigma ≤ 6 := by
    have h := mul_le_mul_of_nonneg_right hFt hs.le
    have heq : (4 * (1 : ℝ) / sigma + 2) * sigma = 4 + 2 * sigma := by field_simp <;> ring
    rw [heq] at h
    linarith
  have hyarea : (Fy.card : ℝ) * sigma ≤ 6 * L := by
    have h := mul_le_mul_of_nonneg_right hFy hs.le
    have heq : (4 * L / sigma + 2) * sigma = 4 * L + 2 * sigma := by field_simp <;> ring
    rw [heq] at h
    linarith
  have hxarea : (Fx.card : ℝ) ≤ 6 * L := by
    simp only [div_one] at hFx
    linarith
  have hcard : (F.card : ℝ) * sigma ^ 2 ≤ 216 * L ^ 2 := by
    have hprod : (F.card : ℝ) = (Ft.card : ℝ) * (Fy.card : ℝ) * (Fx.card : ℝ) := by
      simp only [F, Fintype.card_piFinset, Nat.cast_prod, Nat.cast_mul, Fin.prod_univ_three, Q,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc
      _ = ((Ft.card : ℝ) * sigma) * ((Fy.card : ℝ) * sigma) * (Fx.card : ℝ) := by rw [hprod]; ring
      _ ≤ 6 * (6 * L) * (6 * L) := mul_le_mul
        (mul_le_mul htarea hyarea (by positivity) (by norm_num)) hxarea
        (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hsub : univ ≤ᵐ[μ] ⋃ q ∈ F, {p | code p = q} := by
    filter_upwards [hcover] with p hp
    intro _
    exact mem_iUnion.mpr ⟨code p, mem_iUnion.mpr ⟨hp, rfl⟩⟩
  calc
    _ ≤ μ (⋃ q ∈ F, {p | code p = q}) := measure_mono_ae hsub
    _ ≤ ∑ q ∈ F, μ {p | code p = q} := measure_biUnion_finset_le F _
    _ ≤ ∑ _q ∈ F, ENNReal.ofReal (A * sigma ^ 2 * c) :=
      Finset.sum_le_sum (fun q hq => hcap q)
    _ = ENNReal.ofReal ((F.card : ℝ) * (A * sigma ^ 2 * c)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      calc
        _ = (A * c) * ((F.card : ℝ) * sigma ^ 2) := by ring
        _ ≤ (A * c) * (216 * L ^ 2) := mul_le_mul_of_nonneg_left hcard (mul_nonneg hA hc)
        _ = _ := by ring)

theorem scalar_parameter_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (time y x : Ω → ℝ) {sigma H c : ℝ}
    (hs : 0 < sigma) (hs1 : sigma ≤ 1) (hH : 1 ≤ H) (hc : 0 ≤ c)
    (hbound : ∀ᵐ p ∂μ, |time p| ≤ 1 ∧ |y p| ≤ 3 * H ∧ |x p| ≤ 3 * H)
    (hcap : ∀ q : Fin 3 → ℤ,
      μ {p | (![⌊time p / sigma⌋, ⌊y p / sigma⌋, ⌊x p⌋] : Fin 3 → ℤ) = q} ≤
        ENNReal.ofReal (H * sigma ^ 2 * c))
    (hmass : ENNReal.ofReal H⁻¹ ≤ μ univ) :
    (1944 * H ^ 4)⁻¹ ≤ c := by
  have hH0 : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hmu := scalar_unit_cap_mass μ time y x hs hs1 hH0.le (by linarith : 1 ≤ 3 * H)
    hc hbound hcap
  have hreal : H⁻¹ ≤ 216 * H * (3 * H) ^ 2 * c :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hmass.trans hmu)
  have h := mul_le_mul_of_nonneg_left hreal hH0.le
  rw [mul_inv_cancel₀ hH0.ne'] at h
  rw [← one_div]
  apply (div_le_iff₀ (by positivity : 0 < 1944 * H ^ 4)).mpr
  nlinarith

/-- The nonempty terminal support forces the upper parameter bound. -/
theorem scalar_parameter_upper {β : Type*} (F : Finset β) {sigma H a c d : ℝ}
    (hF : F.Nonempty) (hs : 0 < sigma) (hc : 0 < c)
    (hsupport : (F.card : ℝ) * sigma ^ 2 ≤ H * c⁻¹ * a ^ (-d)) :
    c ≤ H * a ^ (-d) / sigma ^ 2 := by
  have hcard : (1 : ℝ) ≤ F.card := by exact_mod_cast Finset.one_le_card.mpr hF
  have hbase : sigma ^ 2 ≤ H * c⁻¹ * a ^ (-d) :=
    (by nlinarith [sq_nonneg sigma] : sigma ^ 2 ≤ (F.card : ℝ) * sigma ^ 2).trans hsupport
  apply (le_div_iff₀ (sq_pos_of_pos hs)).mpr
  have h := mul_le_mul_of_nonneg_right hbase hc.le
  have heq : (H * c⁻¹ * a ^ (-d)) * c = H * a ^ (-d) := by field_simp [hc.ne']
  rw [heq] at h
  nlinarith

end

end Submission.Obl.k4_general_parent_projected_layers
