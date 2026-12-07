import Submission.Obl.br3_selected_profile_affine_block_laws.NativeBlockTests
import Submission.Obl.br3_selected_profile_affine_block_laws.AffineExtractionSetting

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Set PhysicalProfile AnalyticCertificate
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Topology Classical FiniteApertureMesh

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

namespace MixedSelectedMeshProfile

variable {γ β m : ℝ} (M : MixedSelectedMeshProfile γ β m)

/-- Every inward affine tuple supplies a finite homogeneous menu at a
sufficiently small positive block length. Its two averaged information
errors are made small BEFORE the original mesh precision is chosen. -/
theorem exists_native_block_tests
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    {δ σ : ℝ} (Hbetter : FiniteBound γ (β - δ) 0) (hσ : σ ≤ δ / (2 * m))
    {q : ℝ × ℝ} (hi : 0 ≤ q.1) (hv : q.2 ∈ Ioo (0 : ℝ) 1)
    {s : ℝ} (HS : HasDerivAt M.limits.time s q.2)
    {A : Fin (M.physical.ambient hm).σ.n → ℝ} {D : ℝ}
    (H : IsBlowup (M.physical.ambient hm).σ (M.physical.ambient hm).f
      ((M.physical.ambient hm).σ.plane q) A D)
    {N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η) :
    ∃ B h : ℝ, 1 ≤ B ∧ 1 ≤ m * B ∧ 0 < h ∧ q.2 + h * B < 1 ∧
      Nonempty (NativeBlockTests M (M.physical.ambient hm).σ.n N
        (M.physical.ambient hm).σ.ι A q.1 q.2 (q.2 + h * B) h s σ η) ∧
      ∀ᶠ l in atTop,
        M.limits.originalBlockPairInformation q.1 q.2 (q.2 + h * B) h l +
          clockGroupMultiInformation (M.limits.meshAt l).p
            (M.limits.blockParentAt q.1 q.2 (q.2 + h * B) l)
            (M.physical.ambient hm).σ.ι ((M.limits.precisionAt l) ^ h)
            (M.limits.blockDataAt q.1 q.2 (q.2 + h * B) h l) ≤
              (η / 64) * Real.log (1 / (M.limits.precisionAt l) ^ h) := by
  let P := M.physical.ambient hm
  let B : ℝ := 1 + 1 / m
  have hB : 1 ≤ B := le_add_of_nonneg_right (div_nonneg zero_le_one hm.le)
  have hmB : 1 ≤ m * B := by
    have heq : m * B = m + 1 := by
      dsimp only [B]
      field_simp [hm.ne']
    rw [heq]
    linarith only [hm]
  obtain ⟨h, hh, hlim, hlimits⟩ := P.exists_lifted_affine_limits
    (M.has_physical_block_coordinates hm) H
  obtain ⟨hgrouplim, hpairlim, hgrouperrlim⟩ := hlimits B hB hmB
  let w := fun t => q.2 + h t * B
  let gc := fun t j k => physicalBlockIncrement M.physical.profile m q.1 q.2 B (h t)
    (fun z => (Pi.single j (blockPrefixDepth N k) : Fin P.σ.n → ℝ) (P.σ.ι z))
  have hgroups : ∀ᶠ t in atTop, ∀ j k, |gc t j k - A j * blockPrefixDepth N k| ≤ η := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro k
    have Hlim : Tendsto (fun t => |gc t j k - A j * blockPrefixDepth N k|)
        atTop (𝓝 (0 : ℝ)) := by
      simpa only [gc, sub_self, abs_zero] using
        ((hgrouplim j (blockPrefixDepth N k) (blockPrefixDepth_bounds hN k)).sub_const
          (A j * blockPrefixDepth N k)).abs
    exact (Hlim.eventually (gt_mem_nhds hη)).mono (fun _ ht => ht.le)
  have htimes : ∀ᶠ t in atTop, ∀ k, s * blockPrefixDepth N k - η ≤
      (M.limits.time (q.2 + h t * blockPrefixDepth N k) - M.limits.time q.2) / h t := by
    apply eventually_all.mpr
    intro k
    exact ((time_prefix_derivative_limit HS hh hlim (blockPrefixDepth N k)).eventually
      (lt_mem_nhds (sub_lt_self _ hη))).mono (fun _ ht => ht.le)
  have hchildren : ∀ᶠ t in atTop, ∀ k₀ k₁,
      s * (blockPrefixDepth N k₁ - blockPrefixDepth N k₀) - η ≤
        (M.limits.time (q.2 + h t * blockPrefixDepth N k₁) -
          M.limits.time (q.2 + h t * blockPrefixDepth N k₀)) / h t := by
    apply eventually_all.mpr
    intro k₀
    apply eventually_all.mpr
    intro k₁
    exact ((time_child_derivative_limit HS hh hlim (blockPrefixDepth N k₀)
      (blockPrefixDepth N k₁)).eventually (lt_mem_nhds (sub_lt_self _ hη))).mono (fun _ ht => ht.le)
  have hwlim : Tendsto w atTop (𝓝 q.2) := by
    simpa only [w, zero_mul, add_zero] using
      (tendsto_const_nhds.add (hlim.mul_const B))
  have hwtop : ∀ᶠ t in atTop, w t < 1 := hwlim.eventually (gt_mem_nhds hv.2)
  have hd : 0 < η / 256 := div_pos hη (by norm_num)
  have hpairsmall : ∀ᶠ t in atTop,
      |physicalBlockIncrement M.physical.profile m q.1 q.2 0 (h t) (fun _ => 1) -
        physicalBlockIncrement M.physical.profile m q.1 q.2 B (h t) (fun _ => 1)| < η / 256 :=
    hpairlim.eventually (gt_mem_nhds hd)
  have hgroupsmall : ∀ᶠ t in atTop,
      (∑ j : Fin P.σ.n, physicalBlockIncrement M.physical.profile m q.1 q.2 B (h t)
        (fun z => (Pi.single j 1 : Fin P.σ.n → ℝ) (P.σ.ι z))) -
        physicalBlockIncrement M.physical.profile m q.1 q.2 B (h t) (fun _ => 1) < η / 256 :=
    hgrouperrlim.eventually (gt_mem_nhds hd)
  obtain ⟨t, hgc, htime, hchild, htop, hps, hgs⟩ :=
    (hgroups.and (htimes.and (hchildren.and (hwtop.and (hpairsmall.and hgroupsmall))))).exists
  have hvw : q.2 ≤ w t := le_add_of_nonneg_right (mul_nonneg (hh t).le (zero_le_one.trans hB))
  have hgap : h t ≤ w t - q.2 := by
    dsimp only [w]
    nlinarith only [mul_le_mul_of_nonneg_left hB (hh t).le]
  have hgapm : h t ≤ m * (w t - q.2) := by
    dsimp only [w]
    nlinarith only [mul_le_mul_of_nonneg_left hmB (hh t).le]
  have hgroupH (j : Fin P.σ.n) (k : Fin (N + 1)) :
      Homogeneous (fun l => (M.limits.precisionAt l) ^ h t) (fun l => (M.limits.meshAt l).p)
        (M.limits.blockParentAt q.1 q.2 (w t))
        (fun l => finiteGridTag (subsetSelectedGrid
          ((M.limits.precisionAt l) ^ (h t * blockPrefixDepth N k))
          (M.limits.blockDataAt q.1 q.2 (w t) (h t) l) (clockCoordinateGroup P.σ.ι j))) (gc t j k) := by
    have Hgroup := M.canonical_clock_group_homogeneity hm.le hi hv.1.le hvw (hh t)
      hgap hgapm (blockPrefixDepth_bounds hN k) P.σ.ι j
    simpa only [gc, physicalBlockIncrement, matchedBlockRefinedDepths, w] using! Hgroup
  have hparam (j : Fin 2) (k : Fin (N + 1)) : ∃ α : ℝ,
      Homogeneous (fun l => (M.limits.precisionAt l) ^ h t) (fun l => (M.limits.meshAt l).p)
        (M.limits.blockTestParentAt q.1 q.2 (w t) (h t) (.inr (j, k)))
        (fun l => rawObservationCode (M.limits.blockTestChildAt q.1 q.2 (w t) (h t) (.inr (j, k)) l)) α ∧
      (![s, σ] : Fin 2 → ℝ) j * blockPrefixDepth N k - η ≤ α := by
    fin_cases j
    · obtain ⟨α, Hα, hα⟩ := M.exists_time_prefix_center_lower (i := q.1) hγ hγ1 hβ hm Hbase Hbelow
        hv hvw (hh t) hgap hN k
      exact ⟨α, Hα, (htime k).trans hα⟩
    · obtain ⟨α, Hα, hα⟩ := M.exists_normal_prefix_center_lower (i := q.1) hγ hγ1 hβ hm Hbase Hbelow
        Hbetter hv hvw htop (hh t) hgapm hN k
      refine ⟨α, Hα, ?_⟩
      have hprod := mul_le_mul_of_nonneg_right hσ (blockPrefixDepth_bounds hN k).1
      simpa [Matrix.cons_val] using! (sub_le_self _ hη.le).trans (hprod.trans hα)
  choose pc hpcH hpclow using hparam
  have htied (k₀ k₁ : Fin (N + 1)) : ∃ α : ℝ,
      P.σ.ι 1 = P.σ.ι 2 ∧ k₀ ≤ k₁ →
      Homogeneous (fun l => (M.limits.precisionAt l) ^ h t) (fun l => (M.limits.meshAt l).p)
        (fun l ω => (M.limits.physicalAt q.2 (matchedApertureDepths m q.1 q.2) l ω,
          M.limits.blockJointFloorAt q.2 (w t) (h t) N k₀ l ω))
        (M.limits.blockJointFloorAt q.2 (w t) (h t) N k₁) α ∧
      s * (blockPrefixDepth N k₁ - blockPrefixDepth N k₀) - η ≤ α := by
    by_cases htie : P.σ.ι 1 = P.σ.ι 2
    · by_cases hkk : k₀ ≤ k₁
      · have hm1 : m = 1 := P.σ.eq_one_of_middle_tied htie
        subst m
        have hadv : q.2 + h t ≤ w t := by linarith only [hgap]
        have htop' : q.2 + h t * blockPrefixDepth N k₀ < 1 := by
          have hlo := mul_le_mul_of_nonneg_left (blockPrefixDepth_bounds hN k₀).2 (hh t).le
          nlinarith only [htop, hadv, hlo]
        obtain ⟨α, Hα, hα⟩ := M.exists_tied_mesh_center_lower (i := q.1) hγ hγ1 hβ Hbase Hbelow
          hv.1 (hh t) hN k₀ k₁ hkk hadv htop'
        exact ⟨α, fun _ => ⟨Hα, (hchild k₀ k₁).trans hα⟩⟩
      · exact ⟨0, fun h => False.elim (hkk h.2)⟩
    · exact ⟨0, fun h => False.elim (htie h.1)⟩
  choose tc htc using htied
  have htests : Nonempty (NativeBlockTests M P.σ.n N P.σ.ι A q.1 q.2 (w t) (h t) s σ η) :=
    ⟨{ groupCenter := gc t
       parameterCenter := pc
       tiedCenter := tc
       group_homogeneous := hgroupH
       parameter_homogeneous := hpcH
       tied_homogeneous := fun hr k₀ k₁ hkk => (htc k₀ k₁ ⟨hr, hkk⟩).1
       group_close := hgc
       parameter_lower := hpclow
       tied_lower := fun hr k₀ k₁ hkk => (htc k₀ k₁ ⟨hr, hkk⟩).2 }⟩
  have hpairdefect : |blockRefinementIncrement M.physical.profile m q.1 q.2 q.2 (h t) (fun _ => 1) -
      blockRefinementIncrement M.physical.profile m q.1 q.2 (w t) (h t) (fun _ => 1)| / h t < η / 256 := by
    dsimp only [blockRefinementIncrement, matchedBlockRefinedDepths, w]
    have hps' := hps
    dsimp only [physicalBlockIncrement] at hps'
    rw [← sub_div, abs_div, abs_of_pos (hh t)] at hps'
    simpa only [mul_zero, add_zero] using! hps'
  have hpairinfo := M.eventually_pair_information_le hm.le hi hv.1.le hvw (hh t)
    hgap hgapm hpairdefect
  have hgroupinfo := M.clock_group_information_tendsto hm.le hi hv.1.le hvw (hh t)
    hgap hgapm P.σ.ι
  have hgroupdefect :
      ((∑ j : Fin P.σ.n, blockRefinementIncrement M.physical.profile m q.1 q.2 (w t) (h t)
        (fun z => (Pi.single j 1 : Fin P.σ.n → ℝ) (P.σ.ι z))) -
        blockRefinementIncrement M.physical.profile m q.1 q.2 (w t) (h t) (fun _ => 1)) / h t < η / 256 := by
    simpa only [physicalBlockIncrement, blockRefinementIncrement, matchedBlockRefinedDepths,
      w, sum_div, sub_div] using! hgs
  have hgroupevent := hgroupinfo.eventually (gt_mem_nhds hgroupdefect)
  refine ⟨B, h t, hB, hmB, hh t, htop, htests, ?_⟩
  filter_upwards [hpairinfo, hgroupevent] with l hp hg
  have hell : 0 < Real.log (1 / (M.limits.precisionAt l) ^ h t) := by
    rw [log_inv_rpow_eq (M.limits.precisionAt_pos l)]
    exact mul_pos (hh t) (Real.log_pos ((one_lt_div (M.limits.precisionAt_pos l)).mpr
      (M.limits.precisionAt_lt_one l)))
  have hg' := (div_lt_iff₀ hell).mp hg
  have hc : η / 256 * Real.log (1 / (M.limits.precisionAt l) ^ h t) +
      η / 256 * Real.log (1 / (M.limits.precisionAt l) ^ h t) ≤
      η / 64 * Real.log (1 / (M.limits.precisionAt l) ^ h t) := by
    nlinarith only [mul_pos hη hell]
  exact (add_le_add hp hg'.le).trans hc

end MixedSelectedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
