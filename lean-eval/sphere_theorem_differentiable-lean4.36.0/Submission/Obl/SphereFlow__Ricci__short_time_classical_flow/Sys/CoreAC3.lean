import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreADefs
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAE1a
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAE3
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAC1a

/-!
# Group C3 — the localized chart derivatives `dpart i wd` read in another chart `l` are
differential operators of order `|wd|`

Proof: first a local representation on the overlap of the two charts (induction on the length
of the word, chain rule through the transition map), then a globalization with a cutoff equal to
`1` near the compact set and the partition function `σ i` (which vanishes near the points of the
target of `l` outside the source of `i`).

`d`-dimensional version of o071's `An/CoreAC3.lean`: the chain rule now produces one operator
`W_k · ∂_k ∘ Q'` for each of the `d` coordinates `k` (`List.flatMap` over `List.finRange d`).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

variable {d : ℕ}
namespace CA

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)

omit [CompactSpace M] [T2Space M] in
/-- A linear form on `Rn d` in the standard basis. -/
theorem c3_clm_apply_eq (L : Rn d →L[ℝ] ℝ) (v : Rn d) : L v = ∑ k, v k * L (eb k) := by
  conv_lhs => rw [e1a_eb_expand v]
  simp [map_sum, map_smul, smul_eq_mul]

omit [CompactSpace M] [T2Space M] in
/-- `DOapp` of a concatenation of operators indexed by a list. -/
theorem c3_DOapp_flatMap {α : Type*} (L : List α) (F : α → List (Mono d)) (G : Rn d → ℝ)
    (z : Rn d) : DOapp (L.flatMap F) G z = (L.map (fun a => DOapp (F a) G z)).sum := by
  induction L with
  | nil => simp [DOapp_nil]
  | cons a L ih => rw [List.flatMap_cons, DOapp_append, ih, List.map_cons, List.sum_cons]

/-- Local representation on the overlap: `∂^wd` in chart `i` is, read in chart `l`, a
differential operator of order `|wd|` with coefficients smooth on the overlap. -/
theorem c3_local (i l : A.ι) : ∀ (j : ℕ) (wd : Fin j → Fin d), ∃ Q : List (Mono d),
    (∀ t ∈ Q, t.r ≤ j ∧
      ContDiffOn ℝ ∞ t.c ((A.ch l).target ∩ (A.ch l).symm ⁻¹' (A.ch i).source)) ∧
    ∀ g : M → ℝ, A.Smooth g → ∀ z ∈ (A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch l).source,
      pd wd (A.hat i g) z = DOapp Q (A.hat l g) (A.tr i l z) := by
  set Ui := (A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch l).source with hUi
  set Ul := (A.ch l).target ∩ (A.ch l).symm ⁻¹' (A.ch i).source with hUl
  have hUio : IsOpen Ui := isOpen_dom A i l
  have hUlo : IsOpen Ul := isOpen_dom A l i
  intro j
  induction j with
  | zero =>
    intro wd
    refine ⟨[⟨0, fun _ => 1, wd⟩], ?_, ?_⟩
    · intro t ht
      rw [List.mem_singleton] at ht
      subst ht
      exact ⟨le_rfl, contDiffOn_const⟩
    · intro g _ z hz
      rw [DOapp_cons, DOapp_nil, pd_zero]
      simp only [Mono.app, pd_zero, one_mul, add_zero]
      exact (hat_eq_comp_tr A g hz).eq_of_nhds
  | succ j ih =>
    intro wd
    obtain ⟨Q', hQ'o, hQ'e⟩ := ih (Fin.tail wd)
    have hQo : ∀ t ∈ Q', t.r ≤ j := fun t ht => (hQ'o t ht).1
    have hQs : ∀ t ∈ Q', ContDiffOn ℝ ∞ t.c Ul := fun t ht => (hQ'o t ht).2
    set W : Fin d → Rn d → ℝ := fun k y => (fderiv ℝ (A.tr i l) (A.tr l i y) (eb (wd 0))) k
      with hWdef
    have hW : ∀ k, ContDiffOn ℝ ∞ (W k) Ul := by
      intro k
      have hD : ContDiffOn ℝ ∞ (fderiv ℝ (A.tr i l)) Ui :=
        ((contDiffOn_infty_iff_fderiv_of_isOpen hUio).1 (tr_contDiffOn A i l)).2
      have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (A.tr i l) (A.tr l i y) (eb (wd 0))) Ul :=
        (hD.comp (tr_contDiffOn A l i) (tr_mapsTo A l i)).clm_apply contDiffOn_const
      exact (PiLp.proj 2 (fun _ : Fin d => ℝ) k).contDiff.comp_contDiffOn h1
    refine ⟨(List.finRange d).flatMap (fun k => mulP (W k) (dP k Q')), ?_, ?_⟩
    · intro t ht
      obtain ⟨k, -, ht⟩ := List.mem_flatMap.1 ht
      exact ⟨mulP_ord (dP_ord hQo k) t ht,
        mulP_contDiffOn (hW k) (dP_contDiffOn hUlo hQs k) t ht⟩
    · intro g hg z hz
      have hGl : ContDiffOn ℝ ∞ (A.hat l g) Ul := (hat_contDiffOn A hg l).mono inter_subset_left
      have hF : ContDiffOn ℝ ∞ (DOapp Q' (A.hat l g)) Ul := DOapp_contDiffOn hUlo hQs hGl
      have hTz : A.tr i l z ∈ Ul := tr_mapsTo A i l hz
      have hFd : DifferentiableAt ℝ (DOapp Q' (A.hat l g)) (A.tr i l z) :=
        (hF.differentiableOn (by simp)).differentiableAt (hUlo.mem_nhds hTz)
      have hTd : DifferentiableAt ℝ (A.tr i l) z :=
        ((tr_contDiffOn A i l).differentiableOn (by simp)).differentiableAt (hUio.mem_nhds hz)
      have h1 : pd wd (A.hat i g) z = dk (wd 0) (pd (Fin.tail wd) (A.hat i g)) z := by
        have := pd_cons_on (wd 0) (Fin.tail wd) (A.ch i).open_target (hat_contDiffOn A hg i) hz.1
        rwa [Fin.cons_self_tail] at this
      have h2 : pd (Fin.tail wd) (A.hat i g) =ᶠ[𝓝 z] (DOapp Q' (A.hat l g) ∘ A.tr i l) :=
        Filter.eventually_of_mem (hUio.mem_nhds hz) (fun z' hz' => hQ'e g hg z' hz')
      have hW' : ∀ k, W k (A.tr i l z) = (fderiv ℝ (A.tr i l) z (eb (wd 0))) k := by
        intro k
        simp only [hWdef, tr_tr A hz]
      rw [h1, dk_congr (wd 0) h2, dk, fderiv_comp z hFd hTd, ContinuousLinearMap.comp_apply,
        c3_clm_apply_eq (fderiv ℝ (DOapp Q' (A.hat l g)) (A.tr i l z)), c3_DOapp_flatMap,
        ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [DOapp_mulP, hW' k, ← dk_DOapp_on hUlo hQs hGl hTz k]
      rfl

/-- The globalized coefficients are smooth with compact support. -/
theorem c3_SC_coef (i l : A.ι) {χ : Rn d → ℝ} (hχ : SC χ) (hχt : tsupport χ ⊆ (A.ch l).target)
    {f : Rn d → ℝ} (hf : ContDiffOn ℝ ∞ f ((A.ch l).target ∩ (A.ch l).symm ⁻¹' (A.ch i).source)) :
    SC (fun y => ((A.ch l).target ∩ (A.ch l).symm ⁻¹' (A.ch i).source).indicator
      (fun y => χ y * A.σ i ((A.ch l).symm y)) y * f y) := by
  set Ul := (A.ch l).target ∩ (A.ch l).symm ⁻¹' (A.ch i).source with hUl
  have hUlo : IsOpen Ul := isOpen_dom A l i
  apply SC_of_contDiffOn (A.ch l).open_target _ hχ.2.isCompact hχt
  · intro z hz
    have h0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
    by_cases hzU : z ∈ Ul
    · rw [Set.indicator_of_mem hzU, h0, zero_mul, zero_mul]
    · rw [Set.indicator_of_notMem hzU, zero_mul]
  · apply contDiffOn_of_locally_contDiffOn
    intro y hy
    by_cases hyU : y ∈ Ul
    · refine ⟨Ul, hUlo, hyU, ?_⟩
      have hs : ContDiffOn ℝ ∞ (fun y => χ y * A.σ i ((A.ch l).symm y) * f y) Ul := by
        refine ContDiffOn.mul (ContDiffOn.mul hχ.1.contDiffOn ?_) hf
        exact (σ_hat_contDiffOn A i l).mono inter_subset_left
      refine (hs.mono inter_subset_right).congr ?_
      intro z hz
      rw [Set.indicator_of_mem hz.2]
    · have hys : (A.ch l).symm y ∉ tsupport (A.σ i) := fun h => hyU ⟨hy, A.σ_supp i h⟩
      obtain ⟨u, hu0, huo, hyu⟩ := eventually_nhds_iff.1 (σ_hat_eventually_zero A hy hys)
      refine ⟨u, huo, hyu, ?_⟩
      refine (contDiffOn_const (c := (0 : ℝ))).congr ?_
      intro z hz
      have h0 : A.σ i ((A.ch l).symm z) = 0 := hu0 z hz.2
      by_cases hzU : z ∈ Ul
      · rw [Set.indicator_of_mem hzU, h0, mul_zero, zero_mul]
      · rw [Set.indicator_of_notMem hzU, zero_mul]

/-- On a compact subset `K` of the target of chart `l`, the operator `dpart i wd` read in chart
`l` is a differential operator of order `|wd|` with smooth compactly supported coefficients. -/
theorem dpart_chart (i l : A.ι) {j : ℕ} (wd : Fin j → Fin d) {K : Set (Rn d)} (hK : IsCompact K)
    (hKt : K ⊆ (A.ch l).target) :
    ∃ Q : List (Mono d), (∀ t ∈ Q, t.r ≤ j ∧ SC t.c) ∧
      ∀ g : M → ℝ, A.Smooth g → ∀ y ∈ K,
        A.dpart i wd g ((A.ch l).symm y) = DOapp Q (A.hat l g) y := by
  obtain ⟨Q', hQ'o, hQ'e⟩ := c3_local A i l j wd
  obtain ⟨χ, hχ, hχt, -, V, -, hKV, hχV⟩ := exists_cutoff (A.ch l).open_target hK hKt
  set Ul := (A.ch l).target ∩ (A.ch l).symm ⁻¹' (A.ch i).source with hUl
  set c : Rn d → ℝ := Ul.indicator (fun y => χ y * A.σ i ((A.ch l).symm y)) with hc
  refine ⟨mulP c Q', ?_, ?_⟩
  · intro t ht
    refine ⟨mulP_ord (fun t ht => (hQ'o t ht).1) t ht, ?_⟩
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    exact c3_SC_coef A i l hχ hχt (hQ'o t' ht').2
  · intro g hg y hy
    rw [DOapp_mulP]
    have hyt : y ∈ (A.ch l).target := hKt hy
    by_cases hys : (A.ch l).symm y ∈ (A.ch i).source
    · have hyU : y ∈ Ul := ⟨hyt, hys⟩
      have hz : A.ch i ((A.ch l).symm y) ∈
          (A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch l).source :=
        ⟨(A.ch i).map_source hys, by
          simp only [mem_preimage, (A.ch i).left_inv hys]
          exact (A.ch l).map_target hyt⟩
      have htr : A.tr i l (A.ch i ((A.ch l).symm y)) = y := by
        rw [tr_ch A hys, (A.ch l).right_inv hyt]
      have e := hQ'e g hg _ hz
      rw [htr] at e
      change A.σ i ((A.ch l).symm y) * pd wd (A.hat i g) (A.ch i ((A.ch l).symm y)) = _
      rw [e, hc, Set.indicator_of_mem hyU, hχV y (hKV hy), one_mul]
    · have h0 : A.σ i ((A.ch l).symm y) = 0 := by
        by_contra h
        exact hys (mem_source_of_σ_ne_zero A h)
      have hyU : y ∉ Ul := fun h => hys h.2
      change A.σ i ((A.ch l).symm y) * pd wd (A.hat i g) (A.ch i ((A.ch l).symm y)) = _
      rw [h0, hc, Set.indicator_of_notMem hyU, zero_mul, zero_mul]

end CA
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
