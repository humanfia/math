import Submission.Obl.br3_selected_profile_affine_block_laws.AffineExtractionMenu
import Submission.Obl.br3_selected_profile_affine_block_laws.AffineExtractionAe
import Submission.Obl.br3_selected_profile_affine_block_laws.NativeBlockExtractor

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Set PhysicalProfile AnalyticCertificate MeasureTheory
open Submission.Lib.BR3RateModel
open Submission.Lib.BR3CharacteristicTools
open scoped Topology Classical FiniteApertureMesh

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

namespace MixedSelectedMeshProfile

variable {γ β m : ℝ} (M : MixedSelectedMeshProfile γ β m)

/-- The outer affine scale and inner mesh precision yield arbitrarily
fine frozen block laws for every inward affine tuple at a regular time. -/
theorem affine_block_laws_of_native_extractor
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    (Hextract : NativeBlockExtractor M)
    {δ σ : ℝ} (Hbetter : FiniteBound γ (β - δ) 0)
    (hσ : 0 ≤ σ ∧ σ ≤ 1) (hσrate : σ ≤ δ / (2 * m))
    {q : ℝ × ℝ} (hi : 0 ≤ q.1) (hv : q.2 ∈ Ioo (0 : ℝ) 1)
    {s : ℝ} (HS : HasDerivAt M.limits.time s q.2) (hs : 0 ≤ s ∧ s ≤ 1)
    {A : Fin (M.physical.ambient hm).σ.n → ℝ} {D : ℝ}
    (hA : ∀ j, 0 ≤ A j ∧ A j ≤ 4)
    (H : IsBlowup (M.physical.ambient hm).σ (M.physical.ambient hm).f
      ((M.physical.ambient hm).σ.plane q) A D) :
    AffineBlockLaws (M.physical.ambient hm).σ.n (M.physical.ambient hm).σ.ι A s σ := by
  intro κ hκ ρ₁ hρ₁
  let η : ℝ := min 1 (κ / 32)
  have hη : 0 < η := lt_min zero_lt_one (div_pos hκ (by norm_num))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hκη : 16 * η ≤ κ := by
    have h := min_le_right (1 : ℝ) (κ / 32)
    dsimp only [η]
    nlinarith only [h, hκ]
  obtain ⟨N, hNr⟩ := exists_nat_gt (1 / η)
  have hNreal : 0 < (N : ℝ) := (div_pos zero_lt_one hη).trans hNr
  have hN : 0 < N := Nat.cast_pos.mp hNreal
  have hNη : 1 / (N : ℝ) ≤ η := by
    apply (div_le_iff₀ hNreal).mpr
    have ht := (div_lt_iff₀ hη).mp hNr
    nlinarith only [ht]
  obtain ⟨B, h, hB, hmB, hh, hwtop, ⟨C⟩, hinfo⟩ :=
    M.exists_native_block_tests hγ hγ1 hβ hm Hbase Hbelow Hbetter hσrate hi hv HS H hN hη
  have hvw : q.2 ≤ q.2 + h * B := le_add_of_nonneg_right (mul_nonneg hh.le (zero_le_one.trans hB))
  have hgap : h ≤ (q.2 + h * B) - q.2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hB hh.le]
  have hgapm : h ≤ m * ((q.2 + h * B) - q.2) := by
    nlinarith only [mul_le_mul_of_nonneg_left hmB hh.le]
  have hn : 0 < (M.physical.ambient hm).σ.n := lt_of_lt_of_le (by norm_num : 0 < 2)
    (M.physical.ambient hm).σ.two_le
  have Hlaw := Hextract hm (M.physical.ambient hm).σ.n N (M.physical.ambient hm).σ.ι A
    hn (M.physical.ambient hm).σ.num_groups_le_four hA hs hσ hN hNη hη hη1 hκη
    hi hv hvw hwtop hh hgap hgapm C hinfo
  have hlim : Tendsto (fun l => (M.limits.precisionAt l) ^ h) atTop (𝓝 0) :=
    M.limits.precisionAt_tendsto.rpow_const_nhds_zero hh
  obtain ⟨l, hlaw, hsmall⟩ := (Hlaw.and (hlim.eventually (gt_mem_nhds hρ₁))).exists
  exact ⟨(M.limits.precisionAt l) ^ h,
    Real.rpow_pos_of_pos (M.limits.precisionAt_pos l) h, hsmall, hlaw⟩

/-- One positive aspect-zero rate gap works at almost every base point
and for every inward affine tuple of the same selected profile. -/
theorem profileData_hasAffineBlocks_of_native_extractor
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    (Hextract : NativeBlockExtractor M) :
    (M.profileData hγ hγ1 hβ hm Hbase).HasAffineBlocks := by
  let Pr := M.profileData hγ hγ1 hβ hm Hbase
  obtain ⟨δ, hδ, Hbetter⟩ := Hbelow 0 le_rfl hm
  let σ : ℝ := min 1 (δ / (2 * m))
  have hσ : 0 < σ := lt_min zero_lt_one (div_pos hδ (mul_pos (by norm_num) hm))
  have hσ1 : σ ≤ 1 := min_le_left _ _
  change ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧
    ∀ᵐ q ∂volume.restrict strip, 0 < q.1 → q.1 + (1 + m) * q.2 < 1 + m →
      ∀ (A : Fin Pr.σ.n → ℝ) (D : ℝ), IsBlowup Pr.σ Pr.f (Pr.σ.plane q) A D →
        AffineBlockLaws Pr.σ.n Pr.σ.ι A (deriv Pr.S q.2) σ
  refine ⟨σ, hσ, hσ1, ?_⟩
  have hmem : ∀ᵐ q ∂volume.restrict strip, q ∈ strip :=
    ae_restrict_mem (measurableSet_Ioo.preimage measurable_snd)
  filter_upwards [M.ae_time_regular, hmem] with q hreg hq
  intro hi _htop A D H
  have hcap := Pr.affine_capacity hq H
  have hA (j : Fin Pr.σ.n) : 0 ≤ A j ∧ A j ≤ 4 :=
    ⟨(hcap j).1, (hcap j).2.trans (Pr.σ.groupSize_le_four j)⟩
  exact M.affine_block_laws_of_native_extractor hγ hγ1 hβ hm Hbase Hbelow Hextract Hbetter
    ⟨hσ.le, hσ1⟩ (min_le_right _ _) hi.le hq hreg.1 ⟨hreg.2.1.le, hreg.2.2⟩ hA H

end MixedSelectedMeshProfile

/-- Construct the selected profile from the frozen criticality
hypotheses once the finite native extractor is available. -/
theorem exists_profileData_with_blocks_of_native_extractor {γ β m : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hcritical : ∀ δ : ℝ, 0 < δ → ¬ FiniteBound γ (β - δ) m)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    (Hextract : ∀ M : MixedSelectedMeshProfile γ β m, NativeBlockExtractor M) :
    ∃ Pr : ProfileData γ β m, Pr.HasAffineBlocks := by
  obtain ⟨M⟩ := exists_mixed_selected_mesh_profile hγ hγ1 hβ hm Hbase Hcritical Hbelow
  exact ⟨M.profileData hγ hγ1 hβ hm Hbase,
    M.profileData_hasAffineBlocks_of_native_extractor hγ hγ1 hβ hm Hbase Hbelow (Hextract M)⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
