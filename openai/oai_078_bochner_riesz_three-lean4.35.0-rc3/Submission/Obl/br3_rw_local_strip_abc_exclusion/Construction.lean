import Submission.Obl.br3_rw_local_strip_abc_exclusion.GeometryBounds
import Submission.Obl.br3_rw_local_strip_abc_exclusion.Frostman
import Submission.Obl.br3_rw_local_strip_abc_exclusion.LocalModel
import Submission.Obl.br3_rw_local_strip_abc_exclusion.Interface

set_option autoImplicit false

namespace Submission.Obl.br3_rw_local_strip_abc_exclusion

open Finset

/-- Turn the normalized strip-cell model into a single dense weighted ABC instance. -/
theorem construct_instance {a b g h r : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hh : 0 < h) (hr : 0 < r) (hr1 : r < 1)
    (hmodel : LocalModel a b g h r) : LocalABCInstance a b g h r 100 := by
  classical
  obtain ⟨Y, P, μ, K, v, ω, Q, u, i, hu, hYP, hP, hY, hYprob,
    hPbins, hK, hKprob, hYnc, hKnc, hQbins, hgood⟩ := hmodel
  have hμ : ∀ y ∈ Y, 0 ≤ μ y := fun y hy => (hY y hy).1
  have hstrip : ∀ y ∈ Y, ⌊(y 1-u*y 0)/r⌋ = i := fun y hy => (hY y hy).2
  have hT : 0 ≤ r ^ (-a-2*h) := Real.rpow_nonneg hr.le _
  have hYnonempty : Y.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hYprob
    norm_num at hYprob
  have hA : (modelA r u i Y P).Nonempty := by
    obtain ⟨y, hy⟩ := hYnonempty
    apply Finset.Nonempty.image
    exact ⟨y, mem_filter.mpr ⟨hYP hy, mem_image_of_mem (cellOf r) hy⟩⟩
  refine ⟨r/10, by positivity, by linarith, modelA r u i Y P, cellTags r Y, K,
    tagPos r false, (fun k => (u-v k)/(10*r)), tagMass r μ Y, ω,
    hA, modelA_mem hr hu Y P hstrip, modelA_sep hr Y P, ?_, ?_, ?_, ?_, hKprob, ?_, ?_, ?_⟩
  · exact (modelA_card hr hu Y P _ hT hstrip hPbins).trans (by nlinarith)
  · intro n hn
    exact ⟨tagMass_nonneg μ Y hμ n,
      tagPos_mem hr false Y (fun y hy => (hP y (hYP hy)).1) hn⟩
  · intro k hk
    refine ⟨(hK k hk).1, ?_⟩
    have hv := (hK k hk).2.2.1
    constructor
    · exact div_nonneg (sub_nonneg.mpr hv.2) (by positivity)
    · rw [div_le_one (by positivity : (0:ℝ)<10*r)]
      linarith [hv.1]
  · exact sum_tagMass μ Y (by rw [hYprob]; norm_num)
  · exact tagMass_nc hr hr1 hh.le hb hb1 Y μ hμ hYprob hYnc
  · exact slopeMass_nc hr hr1 hh.le hg hg1 K v ω (fun k hk => (hK k hk).1) hKprob hKnc
  · intro k hk hkpos
    refine ⟨modelH r u i Y P (Q k), modelH_subset r u i Y P (Q k), ?_, ?_⟩
    · have hmass := modelH_mass (u := u) (i := i) hr
        (Real.rpow_nonneg hr.le (-a+h)) Y P (Q k) μ hμ hYprob (hgood k hk hkpos)
      have hnonneg : 0 ≤ ∑ p ∈ modelH r u i Y P (Q k), tagMass r μ Y p.2 :=
        sum_nonneg (fun p hp => tagMass_nonneg μ Y hμ p.2)
      nlinarith only [hmass, hnonneg]
    · have hc := modelH_projection_card hr hu (hK k hk).2.2.1 Y P (Q k)
        (fun x hx => (hP x hx).1) hstrip (hQbins k hk hkpos) hT
      exact hc.trans (by nlinarith)

end Submission.Obl.br3_rw_local_strip_abc_exclusion
