import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.root_characteristic_loop_common_access.Petal
import Submission.Obl.root_characteristic_loop_common_access.BandWinding
import Submission.Obl.parabolic_characteristic_component_attachment
import Submission.Obl.transit_repelling_asymptotics

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

open normalized_fatou_coordinates_five parabolic_basin_jordan_boundary

/-- The repelling chart is an open map on its half-plane. -/
lemma repelling_isOpenMap {Ψ : ℂ → ℂ} {R : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    {s : Set ℂ} (hs : s ⊆ {ξ : ℂ | ξ.re < -R}) (hso : IsOpen s) : IsOpen (Ψ '' s) := by
  have hH : IsOpen {ξ : ℂ | ξ.re < -R} := isOpen_lt Complex.continuous_re continuous_const
  have hHc : IsPreconnected {ξ : ℂ | ξ.re < -R} := (convex_halfSpace_re_lt (-R)).isPreconnected
  rcases (hd.analyticOnNhd hH).is_constant_or_isOpen hHc with ⟨w, hw⟩ | hop
  · exfalso
    have h1 : (-R - 1 : ℂ) ∈ {ξ : ℂ | ξ.re < -R} := by simp
    have h2 : (-R - 2 : ℂ) ∈ {ξ : ℂ | ξ.re < -R} := by simp
    have := hi h1 h2 ((hw _ h1).trans (hw _ h2).symm)
    have := congrArg Complex.re this
    simp at this
  · exact hop s hs hso

/-- Deep points of the repelling chart are not the parabolic point. -/
lemma repelling_ne_center {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hfix : (Tantibar c)^[5] z = z) (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (heq : ∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    {ξ : ℂ} (hξ : ξ.re < -R - 2) : Ψ ξ ≠ z := by
  intro hz
  have h1 : (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2) := heq ξ (by linarith)
  have h2 : (Tantibar c)^[5] (Ψ (conj ξ + 1 / 2)) = Ψ (conj (conj ξ + 1 / 2) + 1 / 2) :=
    heq _ (by simp; linarith)
  have h3 : conj (conj ξ + 1 / 2) + 1 / 2 = ξ + 1 := by
    simp only [map_add, Complex.conj_conj, map_div₀, map_one, map_ofNat]; ring
  rw [h3, ← h1, hz, hfix, hfix] at h2
  have := hi (show ξ ∈ {ξ : ℂ | ξ.re < -R} by simp; linarith)
    (show ξ + 1 ∈ {ξ : ℂ | ξ.re < -R} by simp; linarith) (hz.trans h2)
  have := congrArg Complex.re this
  simp at this

/-- Far points of the repelling half-plane are mapped close to the parabolic point. -/
lemma repelling_eventually_near {z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z)) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ ξ : ℂ, ξ.re < -R → B < ‖ξ‖ → dist (Ψ ξ) z < ε := by
  have h := ht (ball_mem_nhds z hε)
  rw [Filter.mem_map, mem_inf_principal, mem_cocompact] at h
  obtain ⟨Kc, hKc, hsub⟩ := h
  obtain ⟨B, hB⟩ := hKc.isBounded.subset_closedBall 0
  refine ⟨B, fun ξ hξ hB' => ?_⟩
  have hnot : ξ ∈ Kcᶜ := by
    intro hK
    have := hB hK
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  exact hsub hnot hξ

lemma UnitCurve.isOpen_band {η : ℝ → ℂ} (h : UnitCurve η) : IsOpen (band η) := by
  rw [isOpen_iff_mem_nhds]
  intro ξ hξ
  obtain ⟨h1, h2, h3, h4⟩ := hξ
  filter_upwards [h.isOpen_compl_range.mem_nhds h1, h.tau.isOpen_compl_range.mem_nhds h2,
    h.wind_eventually h1, h.tau.wind_eventually h2] with ξ' e1 e2 e3 e4
  exact ⟨e1, e2, e3.trans h3, e4.trans h4⟩

lemma UnitCurve.mem_band_of_mem_closure {η : ℝ → ℂ} (h : UnitCurve η) {ξ : ℂ}
    (hξ : ξ ∈ closure (band η)) (h1 : ξ ∉ range η) (h2 : ξ ∉ range (tauCurve η)) :
    ξ ∈ band η := by
  obtain ⟨ξ', hb, e1, e2⟩ := ((mem_closure_iff_frequently.mp hξ).and_eventually
    ((h.wind_eventually h1).and (h.tau.wind_eventually h2))).exists
  exact ⟨h1, h2, e1.symm.trans hb.2.2.1, e2.symm.trans hb.2.2.2⟩


/-- The characteristic component as a component of the interior of the filled Julia set,
with the properties of o027 and the attachment of o028. -/
lemma characteristic_attachment {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ V : Set ℂ, IsOpen V ∧ IsConnected V ∧
      V ⊆ connectedComponentIn (interior (filledJulia c)) c ∩ ball z r ∧
      connectedComponentIn (interior (filledJulia c)) c ∩ ball z δ ⊆ V := by
  obtain ⟨U, hU, hprops⟩ :=
    Submission.parabolic_characteristic_component_properties c z hinj hfix hper hd hd2 ht
  have hU' : U = connectedComponentIn (interior (parabolic_characteristic_component_properties.basin
      (parabolic_characteristic_component_properties.returnMap c) z)) c := by
    rw [hU, parabolic_characteristic_component_properties.basin_returnMap]
  have hUK := basin_component_eq_filledJulia_component hU' hprops.1
  have := Submission.parabolic_characteristic_component_attachment c z hinj hfix hper hd hd2 ht U
    hU hprops r hr
  rwa [hUK] at this

/-- **The characteristic component avoids the deep band.** Points of the band between a lifted
escaping curve and its glide reflection, deep enough in the repelling half-plane, are not
mapped into the characteristic Fatou component. -/
theorem characteristic_avoids_band {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {η : ℝ → ℂ}
    (him : Complex.im (c ^ 3) ≠ 0)
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧
      (∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2)) ∧
      Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hη : UnitCurve η) (hdisj : Disjoint (range η) (range (tauCurve η)))
    (hesc : ∀ ξ ∈ range η ∪ range (tauCurve η), ξ.re < -R → Ψ ξ ∉ filledJulia c) :
    ∃ Y : ℝ, ∀ ξ ∈ band η, ξ.re < -Y →
      Ψ ξ ∉ connectedComponentIn (interior (filledJulia c)) c := by
  obtain ⟨hΨd, hΨi, hΨe, hΨt⟩ := hΨ
  set U0 := connectedComponentIn (interior (filledJulia c)) c with hU0def
  obtain ⟨H, hH⟩ := hη.band_im_bound hdisj
  set q := deriv (deriv ((Tantibar c)^[10])) z / 2 with hq
  set β : ℂ := 1 - deriv (deriv (deriv ((Tantibar c)^[10]))) z / (6 * q ^ 2) with hβ
  obtain ⟨Co, hCo⟩ := Submission.transit_repelling_asymptotics c z Ψ R him hinj hfix hper hd hd2
    ht ⟨hΨd, hΨi, hΨe, hΨt⟩ q β (kap q z)
    (fun w => kap q z w - β * Complex.log (-kap q z w)) rfl rfl (fun w => rfl) (fun w => rfl)
  obtain ⟨X₁, hX₁, -⟩ := hCo 1 (max H 1) one_pos (by positivity)
  obtain ⟨R₀, hR₀, hpet⟩ := petal_subset_characteristic hinj hfix hper hd hd2 ht
  have hP : petal q z R₀ ⊆ U0 := hpet R₀ le_rfl
  have hq0 : q ≠ 0 := by
    have := (cycle_petal hfix hd hd2 0).1
    simpa only [Function.iterate_zero, id_eq] using this
  have hzU0 : z ∉ U0 := by
    have hzJ : z ∈ frontier (filledJulia c) := markedCycle_subset_frontier hfix hd hd2 ⟨0, rfl⟩
    intro hz
    exact hzJ.2 (connectedComponentIn_subset _ _ hz)
  have hU0K : U0 ⊆ filledJulia c := (connectedComponentIn_subset _ _).trans interior_subset
  set X := max X₁ (R + 3) + 1 with hX
  have hXR : R + 3 < X := by
    have := le_max_right X₁ (R + 3); linarith
  -- the cross section at depth `X` stays away from `z`
  set Q := {ξ : ℂ | ξ.re = -X ∧ |ξ.im| ≤ H} with hQdef
  have hQc : IsCompact Q := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_eq Complex.continuous_re continuous_const).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := |X| + H)).subset ?_
      intro ξ hξ
      rw [mem_closedBall, dist_zero_right]
      have h1 : ‖ξ‖ ≤ |ξ.re| + |ξ.im| := Complex.norm_le_abs_re_add_abs_im ξ
      have h2 : ξ.re = -X := hξ.1
      have h3 : |ξ.im| ≤ H := hξ.2
      rw [h2, abs_neg] at h1
      linarith
  have hQH : Q ⊆ {ξ : ℂ | ξ.re < -R} := by
    intro ξ hξ
    have h2 : ξ.re = -X := hξ.1
    show ξ.re < -R
    linarith
  have hQcont : ContinuousOn (fun ξ => dist (Ψ ξ) z) Q :=
    fun x hx => ((hΨd.continuousOn.mono hQH) x hx).dist continuousWithinAt_const
  obtain ⟨dX, hdX, hdXle⟩ : ∃ d : ℝ, 0 < d ∧ ∀ ξ ∈ Q, d ≤ dist (Ψ ξ) z := by
    by_cases hne : Q.Nonempty
    · obtain ⟨ξ₀, hξ₀, hmin⟩ := hQc.exists_isMinOn hne hQcont
      refine ⟨dist (Ψ ξ₀) z, dist_pos.mpr (repelling_ne_center hfix hΨi hΨe ?_), fun ξ hξ => hmin hξ⟩
      have h2 : ξ₀.re = -X := hξ₀.1
      rw [h2]; linarith
    · exact ⟨1, one_pos, fun ξ hξ => absurd ⟨ξ, hξ⟩ hne⟩
  set r := dX / 2 with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨δ, hδ, V, hVo, hVc, hVsub, hUV⟩ :=
    characteristic_attachment hinj hfix hper hd hd2 ht hr0
  set D := band η ∩ {ξ : ℂ | ξ.re < -X} with hDdef
  have hDH : D ⊆ {ξ : ℂ | ξ.re < -R} := by
    intro ξ hξ
    have h2 : ξ.re < -X := hξ.2
    show ξ.re < -R
    linarith
  have hDo : IsOpen D := hη.isOpen_band.inter (isOpen_lt Complex.continuous_re continuous_const)
  set A := Ψ '' D with hAdef
  have hAo : IsOpen A := repelling_isOpenMap hΨd hΨi hDH hDo
  have hAP : Disjoint A (petal q z R₀) := by
    rw [Set.disjoint_left]
    rintro _ ⟨ξ, hξD, rfl⟩ hP'
    have hξX : ξ.re < -X := hξD.2
    have hsec := (hX₁ ξ (by have := le_max_left X₁ (R + 3); linarith)
      ((hH ξ hξD.1).trans (le_max_left _ _))).1
    have h1 := hP'.2
    have : (kap q z (Ψ ξ)).re < -1 := by linarith [abs_nonneg (kap q z (Ψ ξ)).im]
    linarith
  have hVA : V ∩ A = ∅ := by
    by_contra hne
    have hcl : closure A ∩ V ⊆ A := by
      rintro w ⟨hwA, hwV⟩
      have hwU0 : w ∈ U0 := (hVsub hwV).1
      have hwr : dist w z < r := (hVsub hwV).2
      have hwz : 0 < dist w z := dist_pos.mpr (fun h => hzU0 (h ▸ hwU0))
      obtain ⟨wk, hwkA, hwklim⟩ := mem_closure_iff_seq_limit.mp hwA
      choose ξk hξkD hξkw using hwkA
      obtain ⟨B', hB'⟩ := repelling_eventually_near hΨt (half_pos hwz)
      have hev : ∀ᶠ n in atTop, dist w z / 2 < dist (wk n) z := by
        have := (hwklim.dist (tendsto_const_nhds (x := z))).eventually
          (lt_mem_nhds (half_lt_self hwz))
        exact this
      have hbdd : ∀ᶠ n in atTop, ‖ξk n‖ ≤ B' := by
        filter_upwards [hev] with n hn
        by_contra hcon
        push Not at hcon
        have := hB' (ξk n) (hDH (hξkD n)) hcon
        rw [hξkw n] at this
        linarith
      obtain ⟨N, hN⟩ := eventually_atTop.mp hbdd
      obtain ⟨ξs, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) B').tendsto_subseq
        (x := fun n => ξk (n + N)) (fun n => mem_closedBall_zero_iff.mpr (hN _ (by omega)))
      have hξscl : ξs ∈ closure D :=
        mem_closure_of_tendsto hlim (Eventually.of_forall fun n => hξkD _)
      have hξsre : ξs.re ≤ -X := by
        have hcl : closure D ⊆ {ξ : ℂ | ξ.re ≤ -X} :=
          closure_minimal (fun ξ hξ => show ξ.re ≤ -X from le_of_lt hξ.2)
            (isClosed_le Complex.continuous_re continuous_const)
        exact hcl hξscl
      have hξsH : ξs.re < -R := by linarith
      have hΨξs : Ψ ξs = w := by
        have hcontAt : ContinuousAt Ψ ξs :=
          hΨd.continuousOn.continuousAt
            ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hξsH)
        have h1 := hcontAt.tendsto.comp hlim
        have h2 : Tendsto (fun n => Ψ (ξk (φ n + N))) atTop (𝓝 w) := by
          have := hwklim.comp (tendsto_atTop_mono (fun n => Nat.le_add_right (φ n) N)
            hφ.tendsto_atTop)
          refine this.congr fun n => ?_
          simp only [Function.comp_apply, hξkw]
        exact tendsto_nhds_unique h1 h2
      have hξsim : |ξs.im| ≤ H := by
        have hcl : closure D ⊆ {ξ : ℂ | |ξ.im| ≤ H} :=
          closure_minimal (fun ξ hξ => hH ξ hξ.1)
            (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
        exact hcl hξscl
      have hξsre' : ξs.re < -X := by
        rcases hξsre.lt_or_eq with h | h
        · exact h
        · exfalso
          have := hdXle ξs ⟨h, hξsim⟩
          rw [hΨξs] at this
          linarith
      have hwK : w ∈ filledJulia c := hU0K hwU0
      have hξsη : ξs ∉ range η := fun hm => hesc ξs (Or.inl hm) hξsH (hΨξs ▸ hwK)
      have hξsτ : ξs ∉ range (tauCurve η) := fun hm => hesc ξs (Or.inr hm) hξsH (hΨξs ▸ hwK)
      have hξsband := hη.mem_band_of_mem_closure (closure_mono inter_subset_left hξscl) hξsη
        hξsτ
      exact ⟨ξs, ⟨hξsband, hξsre'⟩, hΨξs⟩
    have hsub : V ⊆ A := hVc.isPreconnected.subset_of_closure_inter_subset hAo
      (nonempty_iff_ne_empty.mpr hne) hcl
    obtain ⟨v, hvB, hvP⟩ := mem_closure_iff.mp (mem_closure_petal hq0 hR₀) (ball z δ) isOpen_ball
      (mem_ball_self hδ)
    exact Set.disjoint_left.mp hAP (hsub (hUV ⟨hP hvP, hvB⟩)) hvP
  obtain ⟨B, hB⟩ := repelling_eventually_near hΨt hδ
  refine ⟨max X (B + 1), fun ξ hξ hξre hU => ?_⟩
  have hξX : ξ.re < -X := by have := le_max_left X (B + 1); linarith
  have hξD : ξ ∈ D := ⟨hξ, hξX⟩
  have hnorm : B < ‖ξ‖ := by
    have h1 : B + 1 ≤ max X (B + 1) := le_max_right _ _
    have h2 : |ξ.re| ≤ ‖ξ‖ := Complex.abs_re_le_norm ξ
    have h3 : -ξ.re ≤ |ξ.re| := neg_le_abs ξ.re
    linarith
  have hball : Ψ ξ ∈ ball z δ := hB ξ (hDH hξD) hnorm
  have hV := hUV ⟨hU, hball⟩
  exact (Set.eq_empty_iff_forall_notMem.mp hVA) (Ψ ξ) ⟨hV, mem_image_of_mem Ψ hξD⟩

end Submission.Obl.root_characteristic_loop_common_access
