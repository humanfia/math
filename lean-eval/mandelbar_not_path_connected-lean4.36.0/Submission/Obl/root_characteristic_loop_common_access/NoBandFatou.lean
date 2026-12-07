import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.root_characteristic_loop_common_access.FourArcs
import Submission.Obl.root_characteristic_loop_common_access.RayDynamics
import Submission.Obl.root_characteristic_loop_common_access.BoettcherBoundary

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

open parabolic_basin_jordan_boundary

lemma isPreconnected_punctured_ball (z : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsPreconnected (ball z ρ \ {z}) := by
  have : ball z ρ \ {z} = (fun p : ℝ × ℝ => z + (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
      (Ioo 0 ρ ×ˢ univ) := by
    ext w
    simp only [mem_diff, mem_ball, mem_singleton_iff, mem_image, mem_prod, mem_Ioo, mem_univ,
      and_true, Prod.exists]
    constructor
    · rintro ⟨hw, hwz⟩
      refine ⟨‖w - z‖, (w - z).arg, ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hwz), ?_⟩, ?_⟩
      · rwa [← dist_eq_norm]
      · rw [Complex.norm_mul_exp_arg_mul_I]; ring
    · rintro ⟨s, θ, ⟨hs0, hsρ⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hs0.le]; exact hsρ
      · intro h
        have h1 : (s : ℂ) * Complex.exp (θ * Complex.I) = 0 := by linear_combination h
        rcases mul_eq_zero.mp h1 with h2 | h2
        · exact hs0.ne' (by exact_mod_cast h2)
        · exact Complex.exp_ne_zero _ h2
  rw [this]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- A component of the interior of `K` whose closure contains `z ∉ interior K` has frontier
points arbitrarily close to `z` other than `z`. -/
lemma exists_frontier_near {K U : Set ℂ} {z : ℂ} (hK : IsClosed K) (hUo : IsOpen U)
    (hUK : U ⊆ interior K)
    (hz : z ∈ closure U) (hzK : z ∉ interior K) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ k ∈ frontier U, k ≠ z ∧ dist k z < ρ := by
  by_contra hcon
  push Not at hcon
  set B := ball z ρ \ {z}
  have hBc := isPreconnected_punctured_ball z hρ
  have hcl : closure U ∩ B ⊆ U := by
    rintro w ⟨hwU, hwB, hwz⟩
    by_contra hwU'
    exact absurd (mem_ball.mp hwB) (not_lt.mpr (hcon w ⟨hwU, by rwa [hUo.interior_eq]⟩ hwz))
  by_cases hne : (B ∩ U).Nonempty
  · have hsub : B ⊆ U := hBc.subset_of_closure_inter_subset hUo hne
      hcl
    apply hzK
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨ρ, hρ, fun w hw => ?_⟩
    by_cases hwz : w = z
    · rw [hwz]
      exact hK.closure_subset_iff.mpr (fun v hv => interior_subset (hUK hv)) hz
    · exact interior_subset (hUK (hsub ⟨hw, hwz⟩))
  · obtain ⟨u, huU⟩ : ∃ u, u ∈ U ∩ ball z ρ := by
      obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.mp hz (ball z ρ) isOpen_ball (mem_ball_self hρ)
      exact ⟨u, hu2, hu1⟩
    apply hne
    refine ⟨u, ⟨huU.2, fun huz => ?_⟩, huU.1⟩
    rw [mem_singleton_iff] at huz
    exact hzK (huz ▸ hUK huU.1)


/-- **A frontier point of an interior component in the band.** Going up vertically from a point
of the band mapped into an open subset of `K`, one meets its frontier before leaving the band. -/
lemma exists_frontier_in_band {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {η : ℝ → ℂ} {U : Set ℂ}
    (hΨd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) (hη : UnitCurve η)
    (hdisj : Disjoint (range η) (range (tauCurve η)))
    (hesc : ∀ ξ ∈ range η ∪ range (tauCurve η), ξ.re < -R → Ψ ξ ∉ filledJulia c)
    (hUo : IsOpen U) (hUK : U ⊆ filledJulia c)
    {ξ : ℂ} (hξ : ξ ∈ band η) (hξR : ξ.re < -R) (hξU : Ψ ξ ∈ U) :
    ∃ ξ₁ ∈ band η, ξ₁.re = ξ.re ∧ Ψ ξ₁ ∈ frontier U := by
  obtain ⟨H, hH⟩ := hη.band_im_bound hdisj
  set p : ℝ → ℂ := fun t => ξ + (t : ℂ) * Complex.I with hpdef
  have hpc : Continuous p := by simp only [hpdef]; fun_prop
  have hpre : ∀ t, (p t).re = ξ.re := fun t => by simp [hpdef]
  have hpim : ∀ t, (p t).im = ξ.im + t := fun t => by simp [hpdef]
  have hpH : ∀ t, p t ∈ {ξ : ℂ | ξ.re < -R} := fun t => by
    show (p t).re < -R; rw [hpre]; exact hξR
  have hΨpc : Continuous (fun t => Ψ (p t)) :=
    hΨd.continuousOn.comp_continuous hpc hpH
  -- leaving the band
  set T := Ici (0 : ℝ) ∩ p ⁻¹' (band η)ᶜ with hTdef
  have hTc : IsClosed T := isClosed_Ici.inter (hη.isOpen_band.isClosed_compl.preimage hpc)
  have hTn : T.Nonempty := by
    refine ⟨H + |ξ.im| + 1, ?_, fun hb => ?_⟩
    · have h0 : 0 ≤ H := le_trans (abs_nonneg _) (hH ξ hξ)
      show (0 : ℝ) ≤ H + |ξ.im| + 1
      positivity
    have := hH _ hb
    rw [hpim] at this
    have h1 : ξ.im + (H + |ξ.im| + 1) ≤ |ξ.im + (H + |ξ.im| + 1)| := le_abs_self _
    linarith [neg_abs_le ξ.im]
  have hTb : BddBelow T := ⟨0, fun t ht => ht.1⟩
  set ts := sInf T with htsdef
  have hts : ts ∈ T := hTc.csInf_mem hTn hTb
  have hts0 : 0 < ts := by
    have hts1 : (0 : ℝ) ≤ ts := hts.1
    rcases hts1.lt_or_eq with h | h
    · exact h
    · exfalso; apply hts.2; rw [← h]; simpa [hpdef] using hξ
  have hbefore : ∀ t, 0 ≤ t → t < ts → p t ∈ band η := by
    intro t ht0 hlt
    by_contra hnb
    exact absurd (csInf_le hTb ⟨ht0, hnb⟩) (not_le.mpr hlt)
  have hpts_cl : p ts ∈ closure (band η) := by
    have hlim : Tendsto p (𝓝[<] ts) (𝓝 (p ts)) := (hpc.tendsto ts).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT hts0] with t ht
    exact hbefore t ht.1.le ht.2
  have hpts_esc : Ψ (p ts) ∉ filledJulia c := by
    have hcurve : p ts ∈ range η ∪ range (tauCurve η) := by
      by_contra hn
      simp only [mem_union, not_or] at hn
      exact hts.2 (hη.mem_band_of_mem_closure hpts_cl hn.1 hn.2)
    exact hesc _ hcurve (by rw [hpre]; exact hξR)
  -- leaving `U`
  set T₂ := Icc 0 ts ∩ (fun t => Ψ (p t)) ⁻¹' Uᶜ with hT₂def
  have hT₂c : IsClosed T₂ := isClosed_Icc.inter (hUo.isClosed_compl.preimage hΨpc)
  have hT₂n : T₂.Nonempty := ⟨ts, ⟨hts0.le, le_rfl⟩, fun h => hpts_esc (hUK h)⟩
  have hT₂b : BddBelow T₂ := ⟨0, fun t ht => ht.1.1⟩
  set t₁ := sInf T₂ with ht₁def
  have ht₁ : t₁ ∈ T₂ := hT₂c.csInf_mem hT₂n hT₂b
  have ht₁0 : 0 < t₁ := by
    rcases ht₁.1.1.lt_or_eq with h | h
    · exact h
    · exfalso; apply ht₁.2; rw [← h]; simpa [hpdef] using hξU
  have hinU : ∀ t, 0 ≤ t → t < t₁ → Ψ (p t) ∈ U := by
    intro t ht0 hlt
    by_contra hn
    have hle : t ≤ ts := le_trans hlt.le ht₁.1.2
    exact absurd (csInf_le hT₂b ⟨⟨ht0, hle⟩, hn⟩) (not_le.mpr hlt)
  have hcl : Ψ (p t₁) ∈ closure U := by
    have hlim : Tendsto (fun t => Ψ (p t)) (𝓝[<] t₁) (𝓝 (Ψ (p t₁))) :=
      (hΨpc.tendsto t₁).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT ht₁0] with t ht
    exact hinU t ht.1.le ht.2
  have ht₁lt : t₁ < ts := by
    rcases ht₁.1.2.lt_or_eq with h | h
    · exact h
    · exfalso
      have hK : closure U ⊆ filledJulia c := closure_minimal hUK (isClosed_filledJulia c)
      exact hpts_esc (h ▸ hK hcl)
  refine ⟨p t₁, hbefore t₁ ht₁0.le ht₁lt, hpre t₁, ?_⟩
  rw [hUo.frontier_eq]
  exact ⟨hcl, ht₁.2⟩

/-- Each part of a separation of `K \ {z}` contains Julia points other than `z`. -/
lemma part_meets_julia {c z : ℂ} {u v : Set ℂ} (hu : IsOpen u) (hv : IsOpen v)
    (huv : filledJulia c \ {z} ⊆ u ∪ v) (hdisj : (filledJulia c \ {z}) ∩ (u ∩ v) = ∅)
    (hne : ((filledJulia c \ {z}) ∩ u).Nonempty) (hz : z ∉ interior (filledJulia c)) :
    ∃ k ∈ frontier (filledJulia c), k ≠ z ∧ k ∈ u := by
  obtain ⟨b, ⟨hbK, hbz⟩, hbu⟩ := hne
  by_cases hbi : b ∈ interior (filledJulia c)
  · set W := connectedComponentIn (interior (filledJulia c)) b with hWdef
    have hWo : IsOpen W := isOpen_interior.connectedComponentIn
    have hWK : W ⊆ filledJulia c \ {z} := by
      intro w hw
      have hwi : w ∈ interior (filledJulia c) := connectedComponentIn_subset _ _ hw
      exact ⟨interior_subset hwi, fun h => hz (by rw [mem_singleton_iff] at h; exact h ▸ hwi)⟩
    have hbW : b ∈ W := mem_connectedComponentIn hbi
    have hWu : W ⊆ u := by
      rcases preconnected_subset_part huv hdisj isPreconnected_connectedComponentIn hWK hu hv
        with h | h
      · exact h
      · exfalso
        have : b ∈ (filledJulia c \ {z}) ∩ (u ∩ v) := ⟨⟨hbK, hbz⟩, hbu, h hbW⟩
        rw [hdisj] at this; exact this
    have hWb : Bornology.IsBounded W :=
      (isCompact_filledJulia c).isBounded.subset (fun w hw => (hWK hw).1)
    obtain ⟨x₀, hx₀, hx₀z⟩ := exists_frontier_not_mem_of_finite hWo ⟨b, hbW⟩ hWb
      (Set.finite_singleton z) (Set.disjoint_left.mpr fun w hw hwz => (hWK hw).2 hwz)
    have hx₀J : x₀ ∈ frontier (filledJulia c) := by
      have h1 : frontier W ⊆ frontier (interior (filledJulia c)) :=
        frontier_connectedComponentIn_subset_frontier isOpen_interior b
      exact frontier_interior_subset (h1 hx₀)
    have hx₀K : x₀ ∈ filledJulia c :=
      (isClosed_filledJulia c).frontier_subset hx₀J
    refine ⟨x₀, hx₀J, hx₀z, closure_mem_part huv hdisj hv hWu hWK hx₀.1 ⟨hx₀K, hx₀z⟩⟩
  · refine ⟨b, ?_, hbz, hbu⟩
    rw [(isClosed_filledJulia c).frontier_eq]
    exact ⟨hbK, hbi⟩


/-- **No Fatou component meets the image of the band at all depths.** -/
theorem no_fatou_deep_band {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {b : OpenPartialHomeomorph ℂ ℂ}
    {η : ℝ → ℂ} {ξA ξB : Circle}
    (him : Complex.im (c ^ 3) ≠ 0)
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hroot : ¬ IsPreconnected (filledJulia c \ {z}))
    (hΨd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨe : ∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hb : BoettcherData c b)
    (hfib : ∀ ξ : Circle, externalLanding b.symm ξ = z ↔ ξ = ξA ∨ ξ = ξB)
    (hAB : ξA ≠ ξB) (hBA : ξB = ξA⁻¹ ^ 32)
    (hη : UnitCurve η) (hdisj : Disjoint (range η) (range (tauCurve η)))
    (hesc : ∀ ξ ∈ range η ∪ range (tauCurve η), ξ.re < -R → Ψ ξ ∉ filledJulia c) :
    ∀ w₀ : ℂ, ¬ ∀ Y : ℝ, ∃ ξ ∈ band η, ξ.re < -Y ∧
      Ψ ξ ∈ connectedComponentIn (interior (filledJulia c)) w₀ := by
  intro w₀ hall
  set K := filledJulia c with hKdef
  set U' := connectedComponentIn (interior K) w₀ with hU'def
  have hzJ : z ∈ frontier K := markedCycle_subset_frontier hfix hd hd2 ⟨0, rfl⟩
  have hzint : z ∉ interior K := hzJ.2
  obtain ⟨ξ0, -, -, hξ0U⟩ := hall 0
  have hw₀ : w₀ ∈ interior K := connectedComponentIn_nonempty_iff.mp ⟨_, hξ0U⟩
  -- the orbit of `w₀` is absorbed by the petal of a cycle point
  obtain ⟨i, hi⟩ := tendsto_markedCycle_of_mem_interior hinj hfix hper hd hd2 ht hw₀
  set zi := (Tantibar c)^[i.val] z with hzi
  obtain ⟨hai, Ri, hRi, hpeti⟩ := cycle_petal hfix hd hd2 i.val
  obtain ⟨R0', hR0', hpet0⟩ := petal_subset_characteristic hinj hfix hper hd hd2 ht
  set Rs := max Ri R0' with hRs
  obtain ⟨-, hbasin, habs⟩ := hpeti Rs (le_max_left _ _)
  set P := petal (deriv (deriv ((Tantibar c)^[10])) zi / 2) zi Rs with hPdef
  have hziJ : zi ∈ frontier K := markedCycle_subset_frontier hfix hd hd2 ⟨i, rfl⟩
  have horb : ∀ w ∈ interior K, ∀ n : ℕ, (Tantibar c)^[10 * n] w ∈ interior K :=
    fun w hw n => mapsTo_interior_filledJulia c _ hw
  obtain ⟨N, hN⟩ := habs w₀ hi (fun n h => hziJ.2 (by rw [hzi, ← h]; exact horb w₀ hw₀ n))
  -- the petal lies in the basin component of index `i`
  have hPi : P ⊆ basinComp c i.val := by
    have hcz : Tendsto (fun n => (Tantibar c)^[10 * n] c) atTop (𝓝 z) := by
      have := ht.comp (tendsto_id.const_mul_atTop' (by norm_num : (0:ℕ) < 2))
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, id_eq]; ring_nf
    have hconv : Tendsto (fun n => (Tantibar c)^[10 * n] ((Tantibar c)^[i.val] c)) atTop
        (𝓝 zi) := by
      have := (((continuous_tantibar c).iterate i.val).tendsto z).comp hcz
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, ← Function.iterate_add_apply, add_comm]
    have hci := critical_orbit_mem_interior hinj hfix hper hd hd2 ht i.val
    obtain ⟨M, hM⟩ := habs _ hconv (fun n h => hziJ.2 (by rw [hzi, ← h]; exact horb _ hci n))
    have hMi : (Tantibar c)^[10 * M] ((Tantibar c)^[i.val] c) ∈ basinComp c i.val := by
      have h1 : (Tantibar c)^[10 * M] c ∈ basinComp c 0 := by
        rw [Function.iterate_mul]
        exact (returnMap_mapsTo_basinComp_zero hinj hfix hper hd hd2 ht).iterate M
          (mem_connectedComponentIn (critical_orbit_mem_interior hinj hfix hper hd hd2 ht 0))
      have h2 := basinComp_image hinj hfix hper hd hd2 ht 0 i.val (mem_image_of_mem _ h1)
      rw [add_zero, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply] at h2
      exact h2
    have hsub := (isPreconnected_petal hai (hRi.trans (le_max_left _ _))).subset_connectedComponentIn
      hM (petal_subset_interior hai hbasin)
    unfold basinComp at hMi ⊢
    rwa [← connectedComponentIn_eq hMi] at hsub
  -- the images of `U'` stay in that component
  have hFU : (Tantibar c)^[10 * N] '' U' ⊆ basinComp c i.val := by
    have h1 := image_component_subset hw₀ (10 * N)
    have h2 : (Tantibar c)^[10 * N] w₀ ∈ basinComp c i.val := hPi hN
    unfold basinComp at h2 ⊢
    rwa [← connectedComponentIn_eq h2] at h1
  have hdeep : ∀ Y : ℝ, ∃ ξ ∈ band η, ξ.re < -Y ∧ Ψ ξ ∈ basinComp c i.val := by
    intro Y
    obtain ⟨ξ, hξb, hξre, hξU⟩ := hall (max Y 0 + N + |R| + 3)
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hY0 : Y ≤ max Y 0 := le_max_left _ _
    have hY1 : (0 : ℝ) ≤ max Y 0 := le_max_right _ _
    refine ⟨ξ + N, hη.band_add_nat hξb N, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.natCast_re]; linarith [abs_nonneg R]
    · rw [← repelling_iterate hΨe N ξ (by linarith [neg_abs_le R, le_abs_self R])]
      exact hFU (mem_image_of_mem _ hξU)
  obtain ⟨Y₀, hY₀⟩ := characteristic_avoids_band him hinj hfix hper hd hd2 ht
    ⟨hΨd, hΨi, hΨe, hΨt⟩ hη hdisj hesc
  -- the characteristic component cannot be met
  by_cases hi0 : i.val = 0
  · obtain ⟨ξ, hξb, hξre, hξU⟩ := hdeep Y₀
    rw [hi0] at hξU
    exact hY₀ ξ hξb hξre hξU
  have hi1 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hi0
  have hi4 : i.val ≤ 4 := Nat.lt_succ_iff.mp i.isLt
  -- the basin component of index `i` touches `z`
  have hzcl : z ∈ closure (basinComp c i.val) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨Y, -, hY⟩ := band_eventually_near hΨt hη hdisj hε
    obtain ⟨ξ, hξb, hξre, hξU⟩ := hdeep Y
    exact ⟨Ψ ξ, hξU, by rw [dist_comm]; exact hY ξ hξb hξre⟩
  -- the separation of `K \ {z}`
  unfold IsPreconnected at hroot
  push Not at hroot
  obtain ⟨u₀, v₀, hu₀, hv₀, huv₀, hne_u₀, hne_v₀, hdisj₀⟩ := hroot
  have hsubK := basinComp_subset_compl hinj hfix hper hd hd2 ht
  -- the landing data
  have hl := hb.uniformRadialLanding hinj hfix hper hd hd2 ht
  have hβc := hl.continuous_externalLanding hb.inverse_continuousOn
  have hβrange : range (externalLanding b.symm) = frontier K := hb.range_externalLanding hl
  have hβK : ∀ ξ, externalLanding b.symm ξ ∈ K := fun ξ =>
    (isClosed_filledJulia c).frontier_subset (hβrange ▸ mem_range_self ξ)
  have hg : ∀ ξ, (Tantibar c)^[5] (externalLanding b.symm ξ) =
      externalLanding b.symm (ξ⁻¹ ^ 32) := fun ξ => hb.landing_half hl ξ
  -- the band side `σ`
  set X := max (Y₀ + 1) (|R| + 3) with hXdef
  have hXR : R + 2 < X := by linarith [le_max_right (Y₀ + 1) (|R| + 3), le_abs_self R]
  have hXY : Y₀ < X := by linarith [le_max_left (Y₀ + 1) (|R| + 3)]
  set σ := Ψ '' (band η ∩ {ξ : ℂ | ξ.re < -X}) with hσdef
  have hσU0 : Disjoint σ (basinComp c 0) := by
    rw [Set.disjoint_left]
    rintro _ ⟨ξ, ⟨hξb, hξre⟩, rfl⟩ hU
    exact hY₀ ξ hξb (by have : ξ.re < -X := hξre; linarith) hU
  obtain ⟨r₁, hr₁, hclosed⟩ := band_image_closed hfix hΨd hΨi hΨe hΨt hη hdisj hesc hXR
  obtain ⟨r₂, hr₂, hglide⟩ := band_image_glide_iff hfix hd hΨd hΨi hΨe hΨt hη hdisj hXR
  set r := min r₁ r₂ with hrdef
  have hr : 0 < r := lt_min hr₁ hr₂
  have hσsplit : ∀ S : Set ℂ, IsPreconnected S → S ⊆ K → S ⊆ ball z r → z ∉ S →
      S ⊆ σ ∨ Disjoint S σ := by
    intro S hS hSK hSr hSz
    exact band_image_subset_or_disjoint hΨd hΨi hη (by linarith) (fun w hwK hwr hwz hwcl =>
      hclosed w hwK hwr hwz hwcl) hS hSK (hSr.trans (ball_subset_ball (min_le_left _ _))) hSz
  have hσg : ∀ k ∈ K, dist k z < r → (k ∈ σ ↔ (Tantibar c)^[5] k ∈ σ) := fun k _ hk =>
    hglide k (lt_of_lt_of_le hk (min_le_right _ _))
  -- the contradiction, for either labelling of the parts
  have key : ∀ u v : Set ℂ, IsOpen u → IsOpen v → K \ {z} ⊆ u ∪ v →
      (K \ {z}) ∩ (u ∩ v) = ∅ → ((K \ {z}) ∩ u).Nonempty → ((K \ {z}) ∩ v).Nonempty →
      basinComp c i.val ⊆ u → False := by
    intro u v hu hv huv hdisj' hneu hnev hiu
    have h0u := chain_same_part hinj hfix hper hd hd2 ht hu hv huv hdisj' hi1 hi4 hzcl hiu
    obtain ⟨ku, hkuJ, hkuz, hkuu⟩ := part_meets_julia hu hv huv hdisj' hneu hzint
    have hdisj'' : (K \ {z}) ∩ (v ∩ u) = ∅ := by rw [inter_comm v u]; exact hdisj'
    have huv' : K \ {z} ⊆ v ∪ u := by rw [union_comm]; exact huv
    obtain ⟨kv, hkvJ, hkvz, hkvv⟩ := part_meets_julia hv hu huv' hdisj'' hnev hzint
    obtain ⟨r₀, hr₀, hsides⟩ := landing_sides hr hβc hβK hfib hAB hBA hg hσsplit hσg hu hv huv
      hdisj' ⟨ku, hβrange ▸ hkuJ, hkuz, hkuu⟩ ⟨kv, hβrange ▸ hkvJ, hkvz, hkvv⟩
    -- a frontier point of the characteristic component off the band
    have hU0o : IsOpen (basinComp c 0) := isOpen_interior.connectedComponentIn
    obtain ⟨k₀, hk₀fr, hk₀z, hk₀d⟩ := exists_frontier_near (isClosed_filledJulia c) hU0o
      (basinComp_subset_interior hinj hfix hper hd hd2 ht 0)
      (z_mem_closure_basinComp_zero hinj hfix hper hd hd2 ht) hzint hr₀
    have hfrK : ∀ n, frontier (basinComp c n) ⊆ frontier K := fun n x hx =>
      frontier_interior_subset (frontier_connectedComponentIn_subset_frontier isOpen_interior _ hx)
    have hk₀β : k₀ ∈ range (externalLanding b.symm) := hβrange ▸ hfrK 0 hk₀fr
    have hk₀K : k₀ ∈ K \ {z} :=
      ⟨(isClosed_filledJulia c).frontier_subset (hfrK 0 hk₀fr), hk₀z⟩
    have hk₀σ : k₀ ∉ σ := by
      intro hk
      have hσo : IsOpen σ := repelling_isOpenMap hΨd hΨi
        (fun ξ hξ => by have : ξ.re < -X := hξ.2; show ξ.re < -R; linarith)
        (hη.isOpen_band.inter (isOpen_lt Complex.continuous_re continuous_const))
      obtain ⟨w, hwσ, hwU⟩ := mem_closure_iff.mp hk₀fr.1 σ hσo hk
      exact Set.disjoint_left.mp hσU0 hwσ hwU
    have hk₀u : k₀ ∈ u := closure_mem_part huv hdisj' hv h0u (hsubK 0) hk₀fr.1 hk₀K
    -- a frontier point of the basin component of index `i` in the band
    obtain ⟨Y₁, hY₁R, hY₁⟩ := band_eventually_near hΨt hη hdisj hr₀
    obtain ⟨ξ, hξb, hξre, hξU⟩ := hdeep (max X Y₁)
    have hiK : basinComp c i.val ⊆ K := fun w hw => (hsubK _ hw).1
    obtain ⟨ξ₁, hξ₁b, hξ₁re, hξ₁fr⟩ := exists_frontier_in_band hΨd hη hdisj hesc
      isOpen_interior.connectedComponentIn hiK hξb
      (by linarith [le_max_left X Y₁, hXR]) hξU
    have hξ₁X : ξ₁.re < -X := by rw [hξ₁re]; linarith [le_max_left X Y₁]
    have hk₁σ : Ψ ξ₁ ∈ σ := ⟨ξ₁, ⟨hξ₁b, hξ₁X⟩, rfl⟩
    have hk₁d : dist (Ψ ξ₁) z < r₀ := hY₁ ξ₁ hξ₁b (by rw [hξ₁re]; linarith [le_max_right X Y₁])
    have hk₁z : Ψ ξ₁ ≠ z := repelling_ne_center hfix hΨi hΨe (by linarith)
    have hk₁β : Ψ ξ₁ ∈ range (externalLanding b.symm) := hβrange ▸ hfrK _ hξ₁fr
    have hk₁K : Ψ ξ₁ ∈ K \ {z} :=
      ⟨(isClosed_filledJulia c).frontier_subset (hfrK _ hξ₁fr), hk₁z⟩
    have hk₁u : Ψ ξ₁ ∈ u := closure_mem_part huv hdisj' hv hiu (hsubK _) hξ₁fr.1 hk₁K
    have hk₁v : Ψ ξ₁ ∈ v := (hsides k₀ hk₀β (Ψ ξ₁) hk₁β hk₀d hk₁d hk₀z hk₁z hk₀σ hk₁σ).mp hk₀u
    have : Ψ ξ₁ ∈ (K \ {z}) ∩ (u ∩ v) := ⟨hk₁K, hk₁u, hk₁v⟩
    rw [hdisj'] at this
    exact this
  rcases preconnected_subset_part huv₀ hdisj₀ isPreconnected_connectedComponentIn (hsubK _)
    hu₀ hv₀ with h | h
  · exact key u₀ v₀ hu₀ hv₀ huv₀ hdisj₀ hne_u₀ hne_v₀ h
  · have hdisj₁ : (K \ {z}) ∩ (v₀ ∩ u₀) = ∅ := by rw [inter_comm v₀ u₀]; exact hdisj₀
    have huv₁ : K \ {z} ⊆ v₀ ∪ u₀ := by rw [union_comm]; exact huv₀
    exact key v₀ u₀ hv₀ hu₀ huv₁ hdisj₁ hne_v₀ hne_u₀ h

end Submission.Obl.root_characteristic_loop_common_access
