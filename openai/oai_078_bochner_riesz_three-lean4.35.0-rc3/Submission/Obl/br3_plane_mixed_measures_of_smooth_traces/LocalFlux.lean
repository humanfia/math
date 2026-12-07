import Submission.Obl.br3_plane_mixed_measures_of_smooth_traces.SmoothPlane

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

namespace Submission.Obl.br3_plane_mixed_measures_of_smooth_traces

open Filter MeasureTheory Set Topology

/-- A smooth compact cutoff between a compact patch and its open neighborhood. -/
lemma exists_smooth_cutoff {K W : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ χ : (ℝ × ℝ) → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
      (∀ x, 0 ≤ χ x) ∧ (∀ x ∈ K, χ x = 1) := by
  obtain ⟨V, hV, hKV, hVc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨U, hU, hKU, hUc⟩ := hK.exists_isOpen_closure_subset
    ((hW.inter hV).mem_nhdsSet.mpr (subset_inter hKW hKV))
  obtain ⟨χ, hχ, hrange, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (1 : ℕ∞)) hU hK.isClosed hKU
  refine ⟨χ, hχ, ?_, ?_, fun x => (hrange (mem_range_self x)).1,
    fun x hx => (hone x).mp hx⟩
  · change IsCompact (tsupport χ)
    rw [tsupport, hsupp]
    exact hVc.of_isClosed_subset isClosed_closure
      (hUc.trans (inter_subset_right.trans subset_closure))
  · rw [tsupport, hsupp]
    exact hUc.trans inter_subset_left

/-- Localize the smooth flux bound to the support of its test cutoff. -/
lemma local_flux_integral_bound {I : Type*} [Fintype I]
    {χ energy : ℝ × ℝ → ℝ} {M : ℝ}
    (g : I → ℝ × ℝ → ℝ) (w : I → ℝ) (v : I → ℝ × ℝ)
    (hχ : ContDiff ℝ 1 χ) (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hcompact : HasCompactSupport χ) (hM : 0 ≤ M)
    (hχpos : ∀ x, 0 ≤ χ x) (hw : ∀ i, 0 ≤ w i)
    (hbound : ∀ i x, x ∈ tsupport χ → |g i x| ≤ M)
    (henergy : Continuous energy)
    (hflux : ∀ x ∈ tsupport χ,
      energy x ≤ -(∑ i, w i * fderiv ℝ (g i) x (v i))) :
    (∫ x, χ x * energy x) ≤ M * ∑ i, w i * ∫ x, |fderiv ℝ χ x (v i)| := by
  classical
  have hprod (i : I) : Integrable (fun x => χ x * fderiv ℝ (g i) x (v i)) := by
    have hd : Continuous (fun x => fderiv ℝ (g i) x (v i)) :=
      ((hg i).continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (hχ.continuous.mul hd).integrable_of_hasCompactSupport hcompact.mul_right
  have hE : Integrable (fun x => χ x * energy x) :=
    (hχ.continuous.mul henergy).integrable_of_hasCompactSupport hcompact.mul_right
  calc
    _ ≤ ∫ x, ∑ i, (-w i) * (χ x * fderiv ℝ (g i) x (v i)) := by
      apply integral_mono hE (integrable_finsetSum _ (fun i _ => (hprod i).const_mul _))
      intro x
      change χ x * energy x ≤ ∑ i, (-w i) * (χ x * fderiv ℝ (g i) x (v i))
      by_cases hx : x ∈ tsupport χ
      · calc
          _ ≤ χ x * (-(∑ i, w i * fderiv ℝ (g i) x (v i))) :=
            mul_le_mul_of_nonneg_left (hflux x hx) (hχpos x)
          _ = _ := by
            rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro i _
            ring
      · simp [image_eq_zero_of_notMem_tsupport hx]
    _ = ∑ i, (-w i) * ∫ x, χ x * fderiv ℝ (g i) x (v i) := by
      rw [integral_finsetSum _ (fun i _ => (hprod i).const_mul _)]
      simp_rw [integral_const_mul]
    _ ≤ ∑ i, w i * (M * ∫ x, |fderiv ℝ χ x (v i)|) := by
      apply Finset.sum_le_sum
      intro i _
      have hb := Submission.Lib.BR3RateClosure.compact_directional_integral_bound
        hχ (hg i) hcompact hM (hbound i) (v i)
      have hn := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hb) (hw i)
      simpa only [mul_neg, neg_mul] using hn
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

lemma local_characteristic_mass_bound {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → ℝ) (C δ M : ℝ) (χ : ℝ × ℝ → ℝ) (g b : I → ℝ × ℝ → ℝ)
    (H : I → I → ℝ × ℝ → ℝ)
    (hc : ∀ i, c i ≤ C) (hδ : 0 ≤ δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ |c j - c i|)
    (hχ : ContDiff ℝ 1 χ) (hcompact : HasCompactSupport χ)
    (hχpos : ∀ x, 0 ≤ χ x) (hM : 0 ≤ M)
    (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hbound : ∀ i x, x ∈ tsupport χ → |g i x| ≤ M)
    (hbcont : ∀ i, Continuous (b i)) (hHcont : ∀ i j, Continuous (H i j))
    (hb : ∀ i x, x ∈ tsupport χ → b i x ≤ 0)
    (hH : ∀ i j x, x ∈ tsupport χ → i ≠ j → H i j x ≤ 0)
    (hsym : ∀ i j x, H i j x = H j i x)
    (hder : ∀ i x, fderiv ℝ (g i) x (-c i, 1) =
      b i x + ∑ j, (c j - c i) * H i j x) :
    (∫ x, χ x * ((∑ i, -b i x) + (δ ^ 2 / 2) *
      (∑ i, ∑ j, if i = j then 0 else -H i j x))) ≤
    M * ∑ i, (1 + C - c i) * ∫ x, |fderiv ℝ χ x (-c i, 1)| := by
  apply local_flux_integral_bound g (fun i => 1 + C - c i)
    (fun i => (-c i, 1)) hχ hg hcompact hM hχpos
    (fun i => by linarith [hc i]) hbound
  · apply Continuous.add
    · exact continuous_finsetSum _ (fun i _ => (hbcont i).neg)
    · apply Continuous.const_mul
      apply continuous_finsetSum
      intro i _
      apply continuous_finsetSum
      intro j _
      by_cases hij : i = j
      · simpa only [hij, ite_true] using
          (continuous_const : Continuous (fun _ : ℝ × ℝ => (0 : ℝ)))
      · simp only [hij, ite_false]
        exact (hHcont i j).neg
  · intro x hx
    simp_rw [hder]
    exact Submission.Lib.BR3RateClosure.characteristic_flux_coercive c (fun i => b i x)
      C δ (fun i j => H i j x) (fun i j => hsym i j x) hc hδ hsep
      (fun i => hb i x hx) (fun i j hij => hH i j x hx hij)

/-- The finite set of distinct clocks has a positive uniform gap. -/
lemma exists_clock_gap {n : ℕ} (hn : 2 ≤ n) {c : Fin n → ℝ} (hc : StrictMono c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → δ ≤ |c j - c i| := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  let a : Fin n × Fin n → ℝ := fun p => if p.1 = p.2 then 1 else |c p.2 - c p.1|
  have ha (p : Fin n × Fin n) : 0 < a p := by
    dsimp [a]
    split_ifs with hp
    · norm_num
    · exact abs_pos.mpr (sub_ne_zero.mpr (fun h => hp (hc.injective h).symm))
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  refine ⟨a p, ha p, fun i j hij => ?_⟩
  simpa only [a, hij, ite_false] using hp (i, j) (Finset.mem_univ _)

end Submission.Obl.br3_plane_mixed_measures_of_smooth_traces

namespace Submission.Obl.br3_plane_mixed_measures_of_smooth_traces

open Filter MeasureTheory Set Topology

lemma mixed_energy_domination {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → ℝ) (H : I → I → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ i, b i ≤ 0) (hH : ∀ i j, i ≠ j → H i j ≤ 0) :
    let E := (∑ i, -b i) + t * (∑ i, ∑ j, if i = j then 0 else -H i j)
    0 ≤ E ∧ (∀ i, -b i ≤ E) ∧ (∀ i j, i ≠ j → t * (-H i j) ≤ E) := by
  dsimp only
  have hp (i j : I) : 0 ≤ if i = j then 0 else -H i j := by
    split_ifs with hij
    · exact le_rfl
    · exact neg_nonneg.mpr (hH i j hij)
  have hrow (i : I) : 0 ≤ ∑ j, if i = j then 0 else -H i j :=
    Finset.sum_nonneg (fun j _ => hp i j)
  have hsum : 0 ≤ ∑ i, ∑ j, if i = j then 0 else -H i j :=
    Finset.sum_nonneg (fun i _ => hrow i)
  have hbsum : 0 ≤ ∑ i, -b i := Finset.sum_nonneg (fun i _ => neg_nonneg.mpr (hb i))
  refine ⟨add_nonneg hbsum (mul_nonneg ht hsum), ?_, ?_⟩
  · intro i
    exact (Finset.single_le_sum (fun j _ => neg_nonneg.mpr (hb j))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right (mul_nonneg ht hsum))
  · intro i j hij
    have h₁ : -H i j ≤ ∑ k, if i = k then 0 else -H i k := by
      simpa only [hij, ite_false] using
        Finset.single_le_sum (fun k _ => hp i k) (Finset.mem_univ j)
    have h₂ : (∑ k, if i = k then 0 else -H i k) ≤
        ∑ k, ∑ l, if k = l then 0 else -H k l :=
      Finset.single_le_sum (fun k _ => hrow k) (Finset.mem_univ i)
    exact (mul_le_mul_of_nonneg_left (h₁.trans h₂) ht).trans (le_add_of_nonneg_left hbsum)

/-- Comparing a nonnegative density on a compact patch with a cutoff energy. -/
lemma cutoff_mass_bound {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    {χ e E : (ℝ × ℝ) → ℝ} {a S : ℝ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hχpos : ∀ x, 0 ≤ χ x)
    (hone : ∀ x ∈ Q, χ x = 1) (he : Continuous e) (hepos : ∀ x, 0 ≤ e x)
    (hE : Continuous E) (hEpos : ∀ x ∈ tsupport χ, 0 ≤ E x)
    (ha : 0 < a) (hdom : ∀ x ∈ Q, a * e x ≤ E x)
    (hint : (∫ x, χ x * E x) ≤ S) :
    (∫ x in Q, e x) ≤ |S| / a := by
  have hprod : Integrable (fun x => χ x * E x) :=
    (hχ.mul hE).integrable_of_hasCompactSupport hc.mul_right
  have hprodpos (x : ℝ × ℝ) : 0 ≤ χ x * E x := by
    by_cases hx : x ∈ tsupport χ
    · exact mul_nonneg (hχpos x) (hEpos x hx)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hi : a * (∫ x in Q, e x) ≤ ∫ x, χ x * E x := by
    rw [← integral_const_mul, ← integral_indicator hQ.measurableSet]
    have heQ : IntegrableOn (fun x => a * e x) Q volume :=
      (he.continuousOn.integrableOn_compact hQ).const_mul a
    apply integral_mono (heQ.integrable_indicator hQ.measurableSet) hprod
    intro x
    change Q.indicator (fun y => a * e y) x ≤ χ x * E x
    by_cases hx : x ∈ Q
    · simpa only [indicator_of_mem hx, hone x hx, one_mul] using hdom x hx
    · simpa only [indicator_of_notMem hx] using hprodpos x
  apply (le_div_iff₀ ha).mpr
  simpa only [mul_comm a] using hi.trans (hint.trans (le_abs_self S))

end Submission.Obl.br3_plane_mixed_measures_of_smooth_traces
