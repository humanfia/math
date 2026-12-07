import Mathlib

/-!
# Extending solutions of smooth autonomous ODEs past an endpoint

Piece (D) of the insurance proof of o121 (minimizing curves) inside o083: a solution of a smooth
autonomous ODE on `(0, b)` which converges at `0` inside the domain of the field extends to a
solution on `(-δ, b)`; for second order equations `y'' = Φ(y, y')` it suffices that `y`
converges and `y'` stays bounded (then `y''` is bounded and `y'` converges too). Solutions of
smooth fields are smooth. The right endpoint follows by reflecting time.
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

namespace EndpointODE

open Set Filter Metric Function
open scoped Topology ContDiff

section FirstOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Solutions of a smooth autonomous ODE are smooth on open intervals. -/
theorem contDiffOn_Ioo_of_hasDerivAt {W : Set E} {H : E → E}
    (hH : ContDiffOn ℝ ∞ H W) {Z : ℝ → E} {a b : ℝ}
    (hZ : ∀ s ∈ Ioo a b, HasDerivAt Z (H (Z s)) s ∧ Z s ∈ W) :
    ContDiffOn ℝ ∞ Z (Ioo a b) := by
  intro s hs
  obtain ⟨c, hac, hcs⟩ := exists_between hs.1
  obtain ⟨d, hsd, hdb⟩ := exists_between hs.2
  have hsub : Icc c d ⊆ Ioo a b := Icc_subset_Ioo hac hdb
  have hIcc : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Z (Icc c d) := by
    apply ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (f := fun _ => H) (u := W)
    · have : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × E => H p.2) (Icc c d ×ˢ W) :=
        hH.comp contDiffOn_snd (fun p hp => hp.2)
      exact this
    · intro t ht
      exact (hZ t (hsub ht)).1.hasDerivWithinAt
    · intro t ht
      exact (hZ t (hsub ht)).2
  exact (hIcc.contDiffAt (Icc_mem_nhds hcs hsd)).contDiffWithinAt

/-- Left-endpoint extension of a solution of a smooth autonomous ODE which converges, at the
left end of its interval, to a point of the domain of the field. -/
theorem extend_left {W : Set E} (hW : IsOpen W) {H : E → E}
    (hH : ContDiffOn ℝ ∞ H W) {Y : ℝ → E} {b : ℝ} (hb : 0 < b)
    (hY : ∀ s ∈ Ioo 0 b, HasDerivAt Y (H (Y s)) s ∧ Y s ∈ W)
    {Y0 : E} (hY0 : Y0 ∈ W) (hlim : Tendsto Y (𝓝[>] 0) (𝓝 Y0)) :
    ∃ δ > 0, ∃ Z : ℝ → E, Z 0 = Y0 ∧ EqOn Z Y (Ioo 0 b) ∧
      ∀ s ∈ Ioo (-δ) b, HasDerivAt Z (H (Z s)) s ∧ Z s ∈ W := by
  have hH1 : ContDiffAt ℝ 1 H Y0 :=
    (hH.contDiffAt (hW.mem_nhds hY0)).of_le (by exact_mod_cast le_top)
  -- a local solution through `Y0`
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    hH1.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hα' : ∀ t ∈ Ioo (-ε) ε, HasDerivAt α (H (α t)) t := by
    intro t ht
    exact hα t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- a neighbourhood of `Y0` in `W` on which `H` is Lipschitz
  obtain ⟨K, s, hs, hK⟩ := hH1.exists_lipschitzOnWith
  set V := s ∩ W with hVdef
  have hV : V ∈ 𝓝 Y0 := inter_mem hs (hW.mem_nhds hY0)
  -- both curves stay in `V` near `0`
  have hαc : ContinuousAt α 0 := (hα' 0 ⟨by linarith, hε⟩).continuousAt
  have hαV : ∀ᶠ t in 𝓝 (0 : ℝ), α t ∈ V := by
    have := hαc.preimage_mem_nhds (by rw [hα0]; exact hV)
    exact this
  have hYV : ∀ᶠ t in 𝓝[>] (0 : ℝ), Y t ∈ V := hlim hV
  obtain ⟨c₁, hc₁, hc₁α⟩ := Metric.eventually_nhds_iff_ball.mp hαV
  obtain ⟨c₂, hc₂, hc₂Y⟩ : ∃ c₂ > (0 : ℝ), ∀ t ∈ Ioo 0 c₂, Y t ∈ V := by
    obtain ⟨u, hu, hYu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hYV
    exact ⟨u, hu, fun t ht => hYu ht⟩
  set c := min (min c₁ c₂) (min ε b) with hcdef
  have hc : 0 < c := lt_min (lt_min hc₁ hc₂) (lt_min hε hb)
  have hcc₁ : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hcc₂ : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hcε : c ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hcb : c ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  have hαVc : ∀ t ∈ Ioo (-c) c, α t ∈ V := by
    intro t ht
    apply hc₁α
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- uniqueness on `[0, c/2]`, with `Y` completed by its limit at `0`
  set c' := c / 2 with hc'def
  have hc' : 0 < c' := by positivity
  have hc'c : c' < c := by linarith
  set Ŷ := update Y 0 Y0 with hŶdef
  have hŶpos : ∀ t, t ≠ 0 → Ŷ =ᶠ[𝓝 t] Y := by
    intro t ht
    filter_upwards [isOpen_ne.mem_nhds ht] with u hu
    exact update_of_ne hu _ _
  have hŶcont0 : ∀ S : Set ℝ, S ⊆ Ici 0 → ContinuousWithinAt Ŷ S 0 := by
    intro S hS
    rw [hŶdef, continuousWithinAt_update_same]
    apply hlim.mono_left
    apply nhdsWithin_mono
    intro u hu
    exact lt_of_le_of_ne (hS hu.1) (Ne.symm hu.2)
  have hŶderiv : ∀ t ∈ Ioo 0 b, HasDerivAt Ŷ (H (Y t)) t := fun t ht =>
    (hY t ht).1.congr_of_eventuallyEq (hŶpos t (ne_of_gt ht.1))
  have hEq : EqOn Ŷ α (Icc 0 c') := by
    apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => H) (s := fun _ => V) (K := K)
    · intro t _
      exact hK.mono inter_subset_left
    · intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h]
        exact hŶcont0 _ (fun u hu => hu.1)
      · exact (hŶderiv t ⟨h, by linarith [ht.2]⟩).continuousAt.continuousWithinAt
    · intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h]
        have hval : Ŷ 0 = Y0 := update_self _ _ _
        rw [hval]
        apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 c')
        · intro u hu
          exact (hŶderiv u ⟨hu.1, by linarith [hu.2]⟩).differentiableAt.differentiableWithinAt
        · exact hŶcont0 _ (fun u hu => le_of_lt hu.1)
        · exact Ioo_mem_nhdsGT hc'
        · have h1 : Tendsto (fun u => H (Y u)) (𝓝[>] 0) (𝓝 (H Y0)) :=
            (hH1.continuousAt.tendsto).comp hlim
          apply h1.congr'
          filter_upwards [Ioo_mem_nhdsGT hb] with u hu
          exact ((hŶderiv u hu).deriv).symm
      · have h2 := hŶderiv t ⟨h, by linarith [ht.2]⟩
        have h3 : Ŷ t = Y t := update_of_ne (ne_of_gt h) _ _
        rw [h3]
        exact h2.hasDerivWithinAt
    · intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h]
        have hval : Ŷ 0 = Y0 := update_self _ _ _
        rw [hval]
        exact mem_of_mem_nhds hV
      · have h3 : Ŷ t = Y t := update_of_ne (ne_of_gt h) _ _
        rw [h3]
        exact hc₂Y t ⟨h, by linarith [ht.2, hcc₂]⟩
    · intro t ht
      exact (hα' t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
    · intro t ht
      exact (hα' t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt
    · intro t ht
      exact hαVc t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [hα0]
      exact update_self _ _ _
  -- glue `α` on the left with `Y` on the right
  refine ⟨c, hc, fun t => if 0 < t then Y t else α t, ?_, ?_, ?_⟩
  · simp only [lt_irrefl, ite_false]
    exact hα0
  · intro t ht
    simp only [ht.1, ite_true]
  · intro t ht
    rcases lt_trichotomy t 0 with h | h | h
    · have hZ : (fun t => if 0 < t then Y t else α t) =ᶠ[𝓝 t] α := by
        filter_upwards [isOpen_Iio.mem_nhds h] with u hu
        simp only [not_lt.mpr (le_of_lt (show u < 0 from hu)), ite_false]
      have htc : t ∈ Ioo (-c) c := ⟨ht.1, by linarith⟩
      simp only [not_lt.mpr (le_of_lt h), ite_false]
      exact ⟨(hα' t ⟨by linarith [htc.1], by linarith⟩).congr_of_eventuallyEq hZ,
        (hαVc t htc).2⟩
    · subst h
      have hZ : (fun t => if 0 < t then Y t else α t) =ᶠ[𝓝 0] α := by
        filter_upwards [Ioo_mem_nhds (show -c < (0 : ℝ) by linarith) hc'] with u hu
        by_cases hu0 : 0 < u
        · simp only [hu0, ite_true]
          have := hEq ⟨le_of_lt hu0, le_of_lt hu.2⟩
          rw [← this]
          exact (update_of_ne (ne_of_gt hu0) _ _).symm
        · simp only [hu0, ite_false]
      simp only [lt_irrefl, ite_false]
      exact ⟨(hα' 0 ⟨by linarith, hε⟩).congr_of_eventuallyEq hZ,
        (hαVc 0 ⟨by linarith, hc⟩).2⟩
    · have hZ : (fun t => if 0 < t then Y t else α t) =ᶠ[𝓝 t] Y := by
        filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr h)] with u hu
        simp only [show (0 : ℝ) < u from Set.mem_Ioi.mp hu, ite_true]
      simp only [h, ite_true]
      exact ⟨(hY t ⟨h, ht.2⟩).1.congr_of_eventuallyEq hZ, (hY t ⟨h, ht.2⟩).2⟩

end FirstOrder

section SecondOrder

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A function with derivative bounded by `C` on `(0, c)` converges at `0`. -/
theorem exists_tendsto_of_deriv_bound {f f' : ℝ → F} {c C : ℝ} (hc : 0 < c)
    (hf : ∀ s ∈ Ioo 0 c, HasDerivAt f (f' s) s) (hC : ∀ s ∈ Ioo 0 c, ‖f' s‖ ≤ C) :
    ∃ v, Tendsto f (𝓝[>] 0) (𝓝 v) := by
  have hlip : ∀ s ∈ Ioo 0 c, ∀ t ∈ Ioo 0 c, ‖f t - f s‖ ≤ C * ‖t - s‖ := fun s hs t ht =>
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun u hu => (hf u hu).hasDerivWithinAt) hC
      (convex_Ioo 0 c) hs ht
  have hC0 : 0 ≤ C := by
    have := hC (c / 2) ⟨by positivity, by linarith⟩
    exact (norm_nonneg _).trans this
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  set η := min c (ε / (C + 1)) with hηdef
  have hη : 0 < η := lt_min hc (by positivity)
  refine ⟨f '' Ioo 0 η, ?_, ?_⟩
  · rw [mem_map]
    filter_upwards [Ioo_mem_nhdsGT hη] with u hu
    exact mem_image_of_mem f hu
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hsc : s ∈ Ioo 0 c := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    have htc : t ∈ Ioo 0 c := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    rw [dist_eq_norm]
    have h1 := hlip t htc s hsc
    have h2 : ‖s - t‖ < η := by
      rw [Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have h3 : η * C ≤ ε / (C + 1) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC0
    have h4 : ε / (C + 1) * C < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    calc ‖f s - f t‖ ≤ C * ‖s - t‖ := h1
      _ ≤ C * η := mul_le_mul_of_nonneg_left h2.le hC0
      _ < ε := by linarith

/-- Left-endpoint extension for `y'' = Φ(y, y')`: if `y` converges at `0` inside `U` and `y'` is
bounded, the solution extends past `0`, and the extension is smooth. -/
theorem extend_left_second {U : Set F} (hU : IsOpen U) {Φ : F → F → F}
    (hΦ : ContDiffOn ℝ ∞ (fun p : F × F => Φ p.1 p.2) (U ×ˢ univ))
    {y y' : ℝ → F} {b : ℝ} (hb : 0 < b)
    (hy : ∀ s ∈ Ioo 0 b, HasDerivAt y (y' s) s ∧ HasDerivAt y' (Φ (y s) (y' s)) s ∧ y s ∈ U)
    {y0 : F} (hy0 : y0 ∈ U) (hlim : Tendsto y (𝓝[>] 0) (𝓝 y0))
    {B : ℝ} (hB : ∀ s ∈ Ioo 0 b, ‖y' s‖ ≤ B) :
    ∃ δ > 0, ∃ z z' : ℝ → F, z 0 = y0 ∧ EqOn z y (Ioo 0 b) ∧ EqOn z' y' (Ioo 0 b) ∧
      (∀ s ∈ Ioo (-δ) b,
        HasDerivAt z (z' s) s ∧ HasDerivAt z' (Φ (z s) (z' s)) s ∧ z s ∈ U) ∧
      ContDiffOn ℝ ∞ z (Ioo (-δ) b) := by
  -- `y''` is bounded near `0`, so `y'` converges
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU y0 hy0
  have hyball : ∀ᶠ s in 𝓝[>] (0 : ℝ), y s ∈ closedBall y0 (r / 2) :=
    hlim (closedBall_mem_nhds y0 (by positivity))
  obtain ⟨s₁, hs₁, hys₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hyball
  set c := min s₁ b with hcdef
  have hc : 0 < c := lt_min hs₁ hb
  have hKU : closedBall y0 (r / 2) ×ˢ closedBall (0 : F) B ⊆ U ×ˢ univ := by
    intro p hp
    exact ⟨hrU (closedBall_subset_ball (by linarith) hp.1), trivial⟩
  have hKc : IsCompact (closedBall y0 (r / 2) ×ˢ closedBall (0 : F) B) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hΦ.continuousOn.mono hKU)
  have hy'' : ∀ s ∈ Ioo 0 c, ‖Φ (y s) (y' s)‖ ≤ C := by
    intro s hs
    have hsb : s ∈ Ioo 0 b := ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
    apply hC (y s, y' s)
    refine ⟨hys₁ ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact hB s hsb
  obtain ⟨v0, hv0⟩ := exists_tendsto_of_deriv_bound hc
    (fun s hs => (hy s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩).2.1) hy''
  -- the first order system on `F × F`
  set H : F × F → F × F := fun p => (p.2, Φ p.1 p.2) with hHdef
  have hH : ContDiffOn ℝ ∞ H (U ×ˢ univ) := contDiffOn_snd.prodMk hΦ
  have hW : IsOpen (U ×ˢ (univ : Set F)) := hU.prod isOpen_univ
  obtain ⟨δ, hδ, Z, hZ0, hZY, hZ⟩ := extend_left hW hH (Y := fun s => (y s, y' s)) hb
    (fun s hs => ⟨((hy s hs).1.prodMk (hy s hs).2.1), ⟨(hy s hs).2.2, trivial⟩⟩)
    (Y0 := (y0, v0)) ⟨hy0, trivial⟩ (hlim.prodMk_nhds hv0)
  refine ⟨δ, hδ, fun s => (Z s).1, fun s => (Z s).2, by simp [hZ0], ?_, ?_, ?_, ?_⟩
  · intro s hs
    simp only [hZY hs]
  · intro s hs
    simp only [hZY hs]
  · intro s hs
    obtain ⟨hd, hm⟩ := hZ s hs
    exact ⟨hd.fst, hd.snd, hm.1⟩
  · exact contDiff_fst.comp_contDiffOn (contDiffOn_Ioo_of_hasDerivAt hH hZ)

/-- Right-endpoint extension for `y'' = Φ(y, y')`, by reflecting time. -/
theorem extend_right_second {U : Set F} (hU : IsOpen U) {Φ : F → F → F}
    (hΦ : ContDiffOn ℝ ∞ (fun p : F × F => Φ p.1 p.2) (U ×ˢ univ))
    {y y' : ℝ → F} {b : ℝ} (hb : 0 < b)
    (hy : ∀ s ∈ Ioo 0 b, HasDerivAt y (y' s) s ∧ HasDerivAt y' (Φ (y s) (y' s)) s ∧ y s ∈ U)
    {y1 : F} (hy1 : y1 ∈ U) (hlim : Tendsto y (𝓝[<] b) (𝓝 y1))
    {B : ℝ} (hB : ∀ s ∈ Ioo 0 b, ‖y' s‖ ≤ B) :
    ∃ δ > 0, ∃ z z' : ℝ → F, z b = y1 ∧ EqOn z y (Ioo 0 b) ∧ EqOn z' y' (Ioo 0 b) ∧
      (∀ s ∈ Ioo 0 (b + δ),
        HasDerivAt z (z' s) s ∧ HasDerivAt z' (Φ (z s) (z' s)) s ∧ z s ∈ U) ∧
      ContDiffOn ℝ ∞ z (Ioo 0 (b + δ)) := by
  -- the reflected problem
  set Ψ : F → F → F := fun u v => Φ u (-v) with hΨdef
  have hΨ : ContDiffOn ℝ ∞ (fun p : F × F => Ψ p.1 p.2) (U ×ˢ univ) := by
    have hm : ContDiffOn ℝ ∞ (fun p : F × F => (p.1, -p.2)) (U ×ˢ univ) :=
      contDiffOn_fst.prodMk contDiffOn_snd.neg
    exact hΦ.comp hm (fun p hp => ⟨hp.1, trivial⟩)
  have hrefl : ∀ s, HasDerivAt (fun u : ℝ => b - u) (-1) s := fun s => by
    simpa using (hasDerivAt_id s).const_sub b
  have hmaps : ∀ s ∈ Ioo 0 b, b - s ∈ Ioo 0 b := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hy' : ∀ s ∈ Ioo 0 b, HasDerivAt (fun u => y (b - u)) (-y' (b - s)) s ∧
      HasDerivAt (fun u => -y' (b - u)) (Ψ (y (b - s)) (-y' (b - s))) s ∧ y (b - s) ∈ U := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hy (b - s) (hmaps s hs)
    refine ⟨?_, ?_, h3⟩
    · have h := h1.scomp s (hrefl s)
      rw [neg_one_smul] at h
      exact h
    · have h := (h2.scomp s (hrefl s)).neg
      rw [neg_one_smul, neg_neg] at h
      have e : Ψ (y (b - s)) (-y' (b - s)) = Φ (y (b - s)) (y' (b - s)) := by
        simp only [hΨdef, neg_neg]
      rw [e]
      exact h
  have hlim' : Tendsto (fun u => y (b - u)) (𝓝[>] 0) (𝓝 y1) := by
    apply hlim.comp
    have hc : Tendsto (fun u : ℝ => b - u) (𝓝 0) (𝓝 b) := by
      simpa using (tendsto_const_nhds (x := b)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hc.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [mem_Iio]
    linarith [show (0 : ℝ) < u from hu]
  obtain ⟨δ, hδ, z, z', hz0, hzy, hz'y, hz, hzs⟩ := extend_left_second hU hΨ hb hy' hy1 hlim'
    (B := B) (fun s hs => by simpa using hB (b - s) (hmaps s hs))
  refine ⟨δ, hδ, fun s => z (b - s), fun s => -z' (b - s), by simpa using hz0, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have := hzy (hmaps s hs)
    simp only [sub_sub_cancel] at this
    exact this
  · intro s hs
    have := hz'y (hmaps s hs)
    simp only [sub_sub_cancel] at this
    simp only [this, neg_neg]
  · intro s hs
    have hm : b - s ∈ Ioo (-δ) b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    obtain ⟨h1, h2, h3⟩ := hz (b - s) hm
    refine ⟨?_, ?_, h3⟩
    · have h := h1.scomp s (hrefl s)
      rw [neg_one_smul] at h
      exact h
    · have h := (h2.scomp s (hrefl s)).neg
      rw [neg_one_smul, neg_neg] at h
      have e : Ψ (z (b - s)) (z' (b - s)) = Φ (z (b - s)) (-z' (b - s)) := by
        simp only [hΨdef]
      rw [e] at h
      exact h
  · have hcomp : ContDiffOn ℝ ∞ (fun u : ℝ => b - u) (Ioo 0 (b + δ)) :=
      (contDiff_const.sub contDiff_id).contDiffOn
    exact hzs.comp hcomp (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)

/-- Extension at both ends for `y'' = Φ(y, y')`: a solution on `(0, b)` with limits in `U` at
both ends and bounded velocity extends to a smooth solution on `(-δ, b + δ)`. -/
theorem extend_both_second {U : Set F} (hU : IsOpen U) {Φ : F → F → F}
    (hΦ : ContDiffOn ℝ ∞ (fun p : F × F => Φ p.1 p.2) (U ×ˢ univ))
    {y y' : ℝ → F} {b : ℝ} (hb : 0 < b)
    (hy : ∀ s ∈ Ioo 0 b, HasDerivAt y (y' s) s ∧ HasDerivAt y' (Φ (y s) (y' s)) s ∧ y s ∈ U)
    {y0 y1 : F} (hy0 : y0 ∈ U) (hlim0 : Tendsto y (𝓝[>] 0) (𝓝 y0))
    (hy1 : y1 ∈ U) (hlim1 : Tendsto y (𝓝[<] b) (𝓝 y1))
    {B : ℝ} (hB : ∀ s ∈ Ioo 0 b, ‖y' s‖ ≤ B) :
    ∃ δ > 0, ∃ z z' : ℝ → F, z 0 = y0 ∧ z b = y1 ∧ EqOn z y (Ioo 0 b) ∧ EqOn z' y' (Ioo 0 b) ∧
      (∀ s ∈ Ioo (-δ) (b + δ),
        HasDerivAt z (z' s) s ∧ HasDerivAt z' (Φ (z s) (z' s)) s ∧ z s ∈ U) ∧
      ContDiffOn ℝ ∞ z (Ioo (-δ) (b + δ)) := by
  obtain ⟨δ₁, hδ₁, z₁, z₁', hz₁0, hz₁y, hz₁'y, hz₁, -⟩ :=
    extend_left_second hU hΦ hb hy hy0 hlim0 hB
  obtain ⟨δ₂, hδ₂, z₂, z₂', hz₂b, hz₂y, hz₂'y, hz₂, -⟩ :=
    extend_right_second hU hΦ hb hy hy1 hlim1 hB
  set δ := min δ₁ δ₂ with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set m := b / 2 with hmdef
  set z : ℝ → F := fun s => if s < m then z₁ s else z₂ s with hzdef
  set z' : ℝ → F := fun s => if s < m then z₁' s else z₂' s with hz'def
  -- near any point, `z, z'` agree with one of the two extensions
  have hloc : ∀ s ∈ Ioo (-δ) (b + δ), (z =ᶠ[𝓝 s] z₁ ∧ z' =ᶠ[𝓝 s] z₁' ∧ s ∈ Ioo (-δ₁) b) ∨
      (z =ᶠ[𝓝 s] z₂ ∧ z' =ᶠ[𝓝 s] z₂' ∧ s ∈ Ioo 0 (b + δ₂)) := by
    intro s hs
    rcases lt_trichotomy s m with h | h | h
    · left
      refine ⟨?_, ?_, ⟨by linarith [hs.1, min_le_left δ₁ δ₂], by linarith⟩⟩ <;>
      · filter_upwards [isOpen_Iio.mem_nhds h] with u hu
        simp only [hzdef, hz'def, show u < m from hu, ite_true]
    · left
      have hmem : Ioo 0 b ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
      refine ⟨?_, ?_, ⟨by linarith, by linarith⟩⟩
      · filter_upwards [hmem] with u hu
        by_cases hum : u < m
        · simp only [hzdef, hum, ite_true]
        · simp only [hzdef, hum, ite_false]
          rw [hz₂y hu, hz₁y hu]
      · filter_upwards [hmem] with u hu
        by_cases hum : u < m
        · simp only [hz'def, hum, ite_true]
        · simp only [hz'def, hum, ite_false]
          rw [hz₂'y hu, hz₁'y hu]
    · right
      refine ⟨?_, ?_, ⟨by linarith, by linarith [hs.2, min_le_right δ₁ δ₂]⟩⟩ <;>
      · filter_upwards [isOpen_Ioi.mem_nhds h] with u hu
        simp only [hzdef, hz'def, not_lt.mpr (le_of_lt (show m < u from hu)), ite_false]
  have hode : ∀ s ∈ Ioo (-δ) (b + δ),
      HasDerivAt z (z' s) s ∧ HasDerivAt z' (Φ (z s) (z' s)) s ∧ z s ∈ U := by
    intro s hs
    rcases hloc s hs with ⟨e, e', hs'⟩ | ⟨e, e', hs'⟩
    · obtain ⟨h1, h2, h3⟩ := hz₁ s hs'
      rw [e.eq_of_nhds, e'.eq_of_nhds]
      exact ⟨h1.congr_of_eventuallyEq e, h2.congr_of_eventuallyEq e', h3⟩
    · obtain ⟨h1, h2, h3⟩ := hz₂ s hs'
      rw [e.eq_of_nhds, e'.eq_of_nhds]
      exact ⟨h1.congr_of_eventuallyEq e, h2.congr_of_eventuallyEq e', h3⟩
  refine ⟨δ, hδ, z, z', ?_, ?_, ?_, ?_, hode, ?_⟩
  · simp only [hzdef, show (0 : ℝ) < m by positivity, ite_true]
    exact hz₁0
  · simp only [hzdef, not_lt.mpr (show m ≤ b by linarith), ite_false]
    exact hz₂b
  · intro s hs
    by_cases hsm : s < m
    · simp only [hzdef, hsm, ite_true]; exact hz₁y hs
    · simp only [hzdef, hsm, ite_false]; exact hz₂y hs
  · intro s hs
    by_cases hsm : s < m
    · simp only [hz'def, hsm, ite_true]; exact hz₁'y hs
    · simp only [hz'def, hsm, ite_false]; exact hz₂'y hs
  · set H : F × F → F × F := fun p => (p.2, Φ p.1 p.2) with hHdef
    have hH : ContDiffOn ℝ ∞ H (U ×ˢ univ) := contDiffOn_snd.prodMk hΦ
    have hZ : ∀ s ∈ Ioo (-δ) (b + δ),
        HasDerivAt (fun u => (z u, z' u)) (H (z s, z' s)) s ∧ (z s, z' s) ∈ U ×ˢ univ := by
      intro s hs
      obtain ⟨h1, h2, h3⟩ := hode s hs
      exact ⟨h1.prodMk h2, ⟨h3, trivial⟩⟩
    exact contDiff_fst.comp_contDiffOn (contDiffOn_Ioo_of_hasDerivAt hH hZ)

end SecondOrder

section Clamp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A curve which is smooth on `(a - δ, b + δ)` agrees on `(a - δ/3, b + δ/3)` with a curve
which is smooth on all of `ℝ` (reparametrize by a smooth map which is the identity near
`[a, b]` and takes values in `(a - δ, b + δ)`). -/
theorem exists_contMDiff_eqOn_of_contMDiffOn {γ : ℝ → M} {a b δ : ℝ} (hab : a ≤ b)
    (hδ : 0 < δ) (hγ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I ∞ γ (Ioo (a - δ) (b + δ))) :
    ∃ γ' : ℝ → M, ContMDiff (modelWithCornersSelf ℝ ℝ) I ∞ γ' ∧
      EqOn γ' γ (Ioo (a - δ / 3) (b + δ / 3)) := by
  set m : ℝ := (a + b) / 2 with hmdef
  let μ : ContDiffBump m := ⟨(b - a) / 2 + δ / 3, (b - a) / 2 + 2 * δ / 3,
    by linarith, by linarith⟩
  set ψ : ℝ → ℝ := fun t => μ t * t + (1 - μ t) * m with hψdef
  have hμ : ContDiff ℝ ∞ μ := μ.contDiff
  have hψ : ContDiff ℝ ∞ ψ :=
    (hμ.mul contDiff_id).add ((contDiff_const.sub hμ).mul contDiff_const)
  have hψm : ∀ t, ψ t - m = μ t * (t - m) := fun t => by simp only [hψdef]; ring
  have hψmem : ∀ t, ψ t ∈ Ioo (a - δ) (b + δ) := by
    intro t
    have hbound : |ψ t - m| < (b - a) / 2 + 2 * δ / 3 := by
      by_cases ht : (b - a) / 2 + 2 * δ / 3 ≤ |t - m|
      · have h0 : μ t = 0 := μ.zero_of_le_dist (by rw [Real.dist_eq]; exact ht)
        rw [hψm, h0, zero_mul, abs_zero]
        linarith
      · push Not at ht
        rw [hψm, abs_mul, abs_of_nonneg μ.nonneg]
        calc μ t * |t - m| ≤ 1 * |t - m| :=
              mul_le_mul_of_nonneg_right μ.le_one (abs_nonneg _)
          _ < _ := by rw [one_mul]; exact ht
    rw [abs_lt] at hbound
    constructor <;> linarith [hbound.1, hbound.2]
  have hψid : ∀ t ∈ Ioo (a - δ / 3) (b + δ / 3), ψ t = t := by
    intro t ht
    have h1 : μ t = 1 := by
      apply μ.one_of_mem_closedBall
      have hrIn : μ.rIn = (b - a) / 2 + δ / 3 := rfl
      rw [mem_closedBall, Real.dist_eq, abs_le, hrIn]
      constructor <;> linarith [ht.1, ht.2]
    simp only [hψdef, h1, one_mul, sub_self, zero_mul, add_zero]
  refine ⟨γ ∘ ψ, ?_, ?_⟩
  · intro t
    have h1 : ContMDiffAt (modelWithCornersSelf ℝ ℝ) I ∞ γ (ψ t) :=
      hγ.contMDiffAt (isOpen_Ioo.mem_nhds (hψmem t))
    exact h1.comp t (hψ.contMDiff.contMDiffAt)
  · intro t ht
    simp only [Function.comp_apply, hψid t ht]

end Clamp

end EndpointODE

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
