import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.root_characteristic_loop_common_access.LocalSides
import Submission.Obl.root_characteristic_loop_common_access.PathMixed

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

open parabolic_basin_jordan_boundary

/-- **Deep mixed components are bounded.** Assume (NFZ) no Fatou component meets the image of
the band at all depths, and (null) only finitely many Fatou components have diameter at least
`d`, for every `d > 0`. Then for some depth `X` and some `L`, every component of
`{Re < -X} \ closure E` through a point at depth `X + L` whose closure meets both closures is
bounded, with closure inside `{Re < -X}`. -/
theorem deep_mixed_bounded {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {η : ℝ → ℂ} {E C₁ C₂ : Set ℂ}
    (hfix : (Tantibar c)^[5] z = z)
    (hΨd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨe : ∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hη : UnitCurve η) (hdisj : Disjoint (range η) (range (tauCurve η)))
    (hEo : IsOpen E) (hEdeep : ∀ ξ : ℂ, ξ.re < -R → ξ ∉ E → Ψ ξ ∈ filledJulia c)
    (hC₁ : IsPreconnected C₁) (hη₁ : η 0 ∈ C₁) (hC₁τ : Disjoint C₁ (range (tauCurve η)))
    (hC₂ : IsPreconnected C₂) (hτ₂ : tauCurve η 0 ∈ C₂) (hC₂η : Disjoint C₂ (range η))
    (hηE : range η ⊆ E) (hτE : range (tauCurve η) ⊆ E)
    (hNFZ : ∀ w₀ : ℂ, ¬ ∀ Y : ℝ, ∃ ξ ∈ band η, ξ.re < -Y ∧
      Ψ ξ ∈ connectedComponentIn (interior (filledJulia c)) w₀)
    (hNull : ∀ d : ℝ, 0 < d → {U : Set ℂ | (∃ w₀ ∈ interior (filledJulia c),
      U = connectedComponentIn (interior (filledJulia c)) w₀) ∧ d ≤ Metric.diam U}.Finite) :
    ∃ X : ℝ, R + 3 < X ∧ ∃ L : ℕ, ∀ ξ₀ : ℂ, ξ₀.re = -X - L - 1 → ξ₀ ∉ closure E →
      (closure (connectedComponentIn ({ξ : ℂ | ξ.re < -X} \ closure E) ξ₀) ∩
        closure C₁).Nonempty →
      (closure (connectedComponentIn ({ξ : ℂ | ξ.re < -X} \ closure E) ξ₀) ∩
        closure C₂).Nonempty →
      closure (connectedComponentIn ({ξ : ℂ | ξ.re < -X} \ closure E) ξ₀) ⊆
          {ξ : ℂ | ξ.re < -X} ∧
        Bornology.IsBounded (connectedComponentIn ({ξ : ℂ | ξ.re < -X} \ closure E) ξ₀) := by
  obtain ⟨H, hH⟩ := hη.band_im_bound hdisj
  set X := max (R + 4) 1 with hX
  have hXR : R + 4 ≤ X := le_max_left _ _
  have hX1 : 1 ≤ X := le_max_right _ _
  refine ⟨X, by linarith, ?_⟩
  set Ω := {ξ : ℂ | ξ.re < -X} with hΩdef
  have hΩo : IsOpen Ω := isOpen_lt Complex.continuous_re continuous_const
  -- the strip at depth `X` is mapped away from `z`
  set Q := closure (band η) ∩ {ξ : ℂ | -X - 1 ≤ ξ.re ∧ ξ.re ≤ -X} with hQdef
  have hbandcl : closure (band η) ⊆ {ξ : ℂ | |ξ.im| ≤ H} :=
    closure_minimal (fun ξ hξ => hH ξ hξ)
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hQc : IsCompact Q := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_closure.inter ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := |X| + 1 + H)).subset ?_
      intro ξ hξ
      rw [mem_closedBall, dist_zero_right]
      have h1 : ‖ξ‖ ≤ |ξ.re| + |ξ.im| := Complex.norm_le_abs_re_add_abs_im ξ
      have h2 : |ξ.im| ≤ H := hbandcl hξ.1
      have h3 : |ξ.re| ≤ |X| + 1 := by
        have hh : -X - 1 ≤ ξ.re ∧ ξ.re ≤ -X := hξ.2
        rw [abs_le]; constructor <;> cases abs_cases X <;> linarith [hh.1, hh.2]
      linarith
  have hQH : Q ⊆ {ξ : ℂ | ξ.re < -R - 2} := by
    intro ξ hξ
    have h2 : -X - 1 ≤ ξ.re ∧ ξ.re ≤ -X := hξ.2
    show ξ.re < -R - 2
    linarith [h2.2]
  obtain ⟨d₀, hd₀, hd₀le⟩ : ∃ d : ℝ, 0 < d ∧ ∀ ξ ∈ Q, d ≤ dist (Ψ ξ) z := by
    by_cases hne : Q.Nonempty
    · have hcont : ContinuousOn (fun ξ => dist (Ψ ξ) z) Q :=
        fun x hx => ((hΨd.continuousOn.mono (fun y hy => by
          have h3 : y.re < -R - 2 := hQH hy
          show y.re < -R
          linarith))
          x hx).dist continuousWithinAt_const
      obtain ⟨ξ₁, hξ₁, hmin⟩ := hQc.exists_isMinOn hne hcont
      exact ⟨dist (Ψ ξ₁) z, dist_pos.mpr (repelling_ne_center hfix hΨi hΨe (hQH hξ₁)),
        fun ξ hξ => hmin hξ⟩
    · exact ⟨1, one_pos, fun ξ hξ => absurd ⟨ξ, hξ⟩ hne⟩
  obtain ⟨B, hB⟩ := repelling_eventually_near hΨt (half_pos hd₀)
  -- by contradiction
  by_contra hcon
  push Not at hcon
  have hbad : ∀ L : ℕ, ∃ ξ₀ : ℂ, ξ₀.re = -X - L - 1 ∧ ξ₀ ∉ closure E ∧
      (closure (connectedComponentIn (Ω \ closure E) ξ₀) ∩ closure C₁).Nonempty ∧
      (closure (connectedComponentIn (Ω \ closure E) ξ₀) ∩ closure C₂).Nonempty ∧
      (¬ closure (connectedComponentIn (Ω \ closure E) ξ₀) ⊆ Ω ∨
        ¬ Bornology.IsBounded (connectedComponentIn (Ω \ closure E) ξ₀)) := by
    intro L
    obtain ⟨ξ₀, h1, h2, h3, h4, h5⟩ := hcon L
    refine ⟨ξ₀, h1, h2, h3, h4, ?_⟩
    by_contra hh
    push Not at hh
    exact h5 hh.1 hh.2
  choose ξ₀ hξ₀re hξ₀E hmix₁ hmix₂ hbadL using hbad
  set W : ℕ → Set ℂ := fun L => connectedComponentIn (Ω \ closure E) (ξ₀ L) with hWdef
  have hξ₀Ω : ∀ L, ξ₀ L ∈ Ω := fun L => by
    show (ξ₀ L).re < -X; rw [hξ₀re]; have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  have hξ₀W : ∀ L, ξ₀ L ∈ W L := fun L => mem_connectedComponentIn ⟨hξ₀Ω L, hξ₀E L⟩
  have hWsub : ∀ L, W L ⊆ Ω \ closure E := fun L => connectedComponentIn_subset _ _
  have hWc : ∀ L, IsPreconnected (W L) := fun L => isPreconnected_connectedComponentIn
  have hWE : ∀ L, Disjoint (closure (W L)) E := by
    intro L
    rw [Set.disjoint_left]
    intro p hp hpE
    obtain ⟨q, hqE, hqW⟩ := mem_closure_iff.mp hp E hEo hpE
    exact (hWsub L hqW).2 (subset_closure hqE)
  -- the bad components lie in the band
  have hWband : ∀ L, W L ⊆ band η := by
    intro L
    apply hη.subset_band_of_mixed hC₁ hη₁ hC₁τ hC₂ hτ₂ hC₂η (hWc L)
    · exact Set.disjoint_left.mpr fun ξ hξ hm => (hWsub L hξ).2 (subset_closure (hηE hm))
    · exact Set.disjoint_left.mpr fun ξ hξ hm => (hWsub L hξ).2 (subset_closure (hτE hm))
    · obtain ⟨p, hp1, hp2⟩ := hmix₁ L
      exact ⟨p, ⟨hp1, hp2⟩, fun hm => Set.disjoint_left.mp (hWE L) hp1 (hτE hm)⟩
    · obtain ⟨q, hq1, hq2⟩ := hmix₂ L
      exact ⟨q, ⟨hq1, hq2⟩, fun hm => Set.disjoint_left.mp (hWE L) hq1 (hηE hm)⟩
  -- the Fatou component containing the image
  set U : ℕ → Set ℂ := fun L => connectedComponentIn (interior (filledJulia c)) (Ψ (ξ₀ L))
  have hΩH : Ω ⊆ {ξ : ℂ | ξ.re < -R} := fun ξ hξ => by
    show ξ.re < -R; have : ξ.re < -X := hξ; linarith
  have hWU : ∀ L, Ψ '' W L ⊆ U L := by
    intro L
    have hWo : IsOpen (W L) := (hΩo.sdiff isClosed_closure).connectedComponentIn
    have hsubK : Ψ '' W L ⊆ interior (filledJulia c) := by
      apply interior_maximal _ (repelling_isOpenMap hΨd hΨi
        (fun ξ hξ => hΩH (hWsub L hξ).1) hWo)
      rintro _ ⟨ξ, hξ, rfl⟩
      exact hEdeep ξ (hΩH (hWsub L hξ).1) (fun hE => (hWsub L hξ).2 (subset_closure hE))
    exact (isPreconnected_connectedComponentIn.image Ψ
      (hΨd.continuousOn.mono (fun ξ hξ => hΩH (hWsub L hξ).1))).subset_connectedComponentIn
        (mem_image_of_mem Ψ (hξ₀W L)) hsubK
  -- NFZ applied to a component meeting the band at all depths
  have hdeep_contra : ∀ w₀ : ℂ, (∀ Y : ℝ, ∃ L : ℕ, Y < X + L ∧
      U L = connectedComponentIn (interior (filledJulia c)) w₀) → False := by
    intro w₀ hY
    apply hNFZ w₀
    intro Y
    obtain ⟨L, hL, hUL⟩ := hY Y
    refine ⟨ξ₀ L, hWband L (hξ₀W L), by rw [hξ₀re]; linarith, ?_⟩
    rw [← hUL]
    exact hWU L (mem_image_of_mem Ψ (hξ₀W L))
  -- Case A: some bad component reaches arbitrarily far to the left
  by_cases hA : ∃ L, ∀ Y : ℝ, ∃ ξ ∈ W L, ξ.re < -Y
  · obtain ⟨L, hL⟩ := hA
    apply hNFZ (Ψ (ξ₀ L))
    intro Y
    obtain ⟨ξ, hξW, hξY⟩ := hL Y
    exact ⟨ξ, hWband L hξW, hξY, hWU L (mem_image_of_mem Ψ hξW)⟩
  push Not at hA
  -- Case B: every bad component crosses back to the line `Re = -X - 1`
  have hcross : ∀ L, ∃ ξ ∈ W L, -X - 1 < ξ.re := by
    intro L
    obtain ⟨Y, hY⟩ := hA L
    rcases hbadL L with hcl | hunb
    · rw [not_subset] at hcl
      obtain ⟨p, hpW, hpΩ⟩ := hcl
      have hpre : -X ≤ p.re := by
        by_contra hh; exact hpΩ (show p.re < -X by linarith)
      obtain ⟨ξ, hξW, hξd⟩ := Metric.mem_closure_iff.mp hpW 1 one_pos
      refine ⟨ξ, hξW, ?_⟩
      have h1 : |(p - ξ).re| ≤ ‖p - ξ‖ := Complex.abs_re_le_norm _
      have h2 : ‖p - ξ‖ < 1 := by rw [← dist_eq_norm]; exact hξd
      rw [Complex.sub_re] at h1
      have h3 := abs_lt.mp (lt_of_le_of_lt h1 h2)
      linarith [h3.2]
    · exfalso
      apply hunb
      refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := |Y| + |X| + H)).subset ?_
      intro ξ hξ
      rw [mem_closedBall, dist_zero_right]
      have h1 : ‖ξ‖ ≤ |ξ.re| + |ξ.im| := Complex.norm_le_abs_re_add_abs_im ξ
      have h2 : |ξ.im| ≤ H := hH ξ (hWband L hξ)
      have h3 : -Y ≤ ξ.re := hY ξ hξ
      have h4 : ξ.re < -X := (hWsub L hξ).1
      have h5 : |ξ.re| ≤ |Y| + |X| := by
        rw [abs_le]; constructor <;> cases abs_cases Y <;> cases abs_cases X <;> linarith
      linarith
  choose ξ' hξ'W hξ're using hcross
  -- the bad components have diameter at least `d₀ / 2` eventually
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℕ, B < X + L₀ := (exists_nat_gt (B - X)).imp fun n hn => by linarith
  have hUint : ∀ L, Ψ (ξ₀ L) ∈ interior (filledJulia c) := fun L =>
    connectedComponentIn_nonempty_iff.mp ⟨_, hWU L (mem_image_of_mem Ψ (hξ₀W L))⟩
  have hUK : ∀ L, U L ⊆ filledJulia c := fun L =>
    (connectedComponentIn_subset _ _).trans interior_subset
  have hdiam : ∀ L, L₀ ≤ L → d₀ / 2 ≤ Metric.diam (U L) := by
    intro L hL
    have hb : Bornology.IsBounded (U L) := (isCompact_filledJulia c).isBounded.subset (hUK L)
    have h1 : d₀ ≤ dist (Ψ (ξ' L)) z := by
      apply hd₀le
      refine ⟨subset_closure (hWband L (hξ'W L)), le_of_lt (hξ're L), ?_⟩
      exact le_of_lt (hWsub L (hξ'W L)).1
    have h2 : dist (Ψ (ξ₀ L)) z < d₀ / 2 := by
      apply hB (ξ₀ L) (hΩH (hξ₀Ω L))
      have h3 : |(ξ₀ L).re| ≤ ‖ξ₀ L‖ := Complex.abs_re_le_norm _
      rw [hξ₀re] at h3
      have h4 : (L₀ : ℝ) ≤ L := by exact_mod_cast hL
      have h5 : |-X - (L : ℝ) - 1| = X + L + 1 := by
        rw [abs_of_neg (by have : (0:ℝ) ≤ L := Nat.cast_nonneg L; linarith)]; ring
      rw [h5] at h3
      linarith
    have h6 := Metric.dist_le_diam_of_mem hb (hWU L (mem_image_of_mem Ψ (hξ'W L)))
      (hWU L (mem_image_of_mem Ψ (hξ₀W L)))
    have h7 := dist_triangle (Ψ (ξ' L)) (Ψ (ξ₀ L)) z
    linarith
  -- pigeonhole over the finitely many large components
  set S := {U : Set ℂ | (∃ w₀ ∈ interior (filledJulia c),
      U = connectedComponentIn (interior (filledJulia c)) w₀) ∧ d₀ / 2 ≤ Metric.diam U}
  have hS : S.Finite := hNull (d₀ / 2) (half_pos hd₀)
  have hmem : ∀ L, L₀ ≤ L → U L ∈ S := fun L hL => ⟨⟨_, hUint L, rfl⟩, hdiam L hL⟩
  obtain ⟨U₀, hU₀S, hinf⟩ : ∃ U₀ ∈ S, {L : ℕ | L₀ ≤ L ∧ U L = U₀}.Infinite := by
    by_contra hall
    push Not at hall
    have hfin : (⋃ U₀ ∈ S, {L : ℕ | L₀ ≤ L ∧ U L = U₀}).Finite :=
      hS.biUnion fun U₀ hU₀ => hall U₀ hU₀
    apply Set.Ici_infinite L₀ (hfin.subset _)
    intro L hL
    exact mem_biUnion (hmem L hL) ⟨hL, rfl⟩
  obtain ⟨⟨w₀, -, hw₀⟩, -⟩ := hU₀S
  apply hdeep_contra w₀
  intro Y
  obtain ⟨L, ⟨-, hUL⟩, hLY⟩ := hinf.exists_gt (⌈Y - X⌉₊)
  refine ⟨L, ?_, hUL.trans hw₀⟩
  have := Nat.le_ceil (Y - X)
  have h2 : ((⌈Y - X⌉₊ : ℕ) : ℝ) < L := by exact_mod_cast hLY
  linarith


lemma UnitCurve.exists_re_eq {η : ℝ → ℂ} (h : UnitCurve η) (y : ℝ) : ∃ s, (η s).re = y := by
  have hc : Continuous fun s => (η s).re := Complex.continuous_re.comp h.cont
  obtain ⟨N, hN⟩ := exists_nat_gt (|y| + |(η 0).re|)
  have h1 : (η (-(N : ℝ))).re = (η 0).re - N := by
    have := h.shift_int 0 (-N); push_cast at this; rw [zero_add] at this; rw [this]; simp; ring
  have h2 : (η (N : ℝ)).re = (η 0).re + N := by
    have := h.shift_nat 0 N; rw [zero_add] at this; rw [this]; simp
  have hmem : y ∈ Icc (η (-(N : ℝ))).re (η (N : ℝ)).re := by
    rw [h1, h2]
    constructor <;> cases abs_cases y <;> cases abs_cases (η 0).re <;> linarith
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith : -(N : ℝ) ≤ N) hc.continuousOn hmem
  exact ⟨s, hs⟩

lemma UnitCurve.not_isBounded_range {η : ℝ → ℂ} (h : UnitCurve η) :
    ¬ Bornology.IsBounded (range η) := by
  intro hb
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  obtain ⟨s, hs⟩ := h.exists_re_eq (M + 1)
  have := (Complex.re_le_norm (η s)).trans (hM _ (mem_range_self s))
  linarith

/-- **Common closure point from the two dynamical inputs.** -/
theorem closure_inter_of_dynamics {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {η : ℝ → ℂ} {E : Set ℂ}
    (hfix : (Tantibar c)^[5] z = z)
    (hΨd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨe : ∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hη : UnitCurve η) (hηE : range η ⊆ E) (hτE : range (tauCurve η) ⊆ E)
    (hEo : IsOpen E) (hEdeep : ∀ ξ : ℂ, ξ.re < -R → ξ ∉ E → Ψ ξ ∈ filledJulia c)
    (hEU : E ⊆ pathComponentIn E (η 0) ∪ pathComponentIn E (tauCurve η 0))
    (hNFZ : ∀ w₀ : ℂ, ¬ ∀ Y : ℝ, ∃ ξ ∈ band η, ξ.re < -Y ∧
      Ψ ξ ∈ connectedComponentIn (interior (filledJulia c)) w₀)
    (hNull : ∀ d : ℝ, 0 < d → {U : Set ℂ | (∃ w₀ ∈ interior (filledJulia c),
      U = connectedComponentIn (interior (filledJulia c)) w₀) ∧ d ≤ Metric.diam U}.Finite) :
    (closure (pathComponentIn E (η 0)) ∩ closure (pathComponentIn E (tauCurve η 0))).Nonempty := by
  set C₁ := pathComponentIn E (η 0) with hC₁def
  set C₂ := pathComponentIn E (tauCurve η 0) with hC₂def
  have hη0 : η 0 ∈ E := hηE (mem_range_self 0)
  have hτ0 : tauCurve η 0 ∈ E := hτE (mem_range_self 0)
  have hηC : range η ⊆ C₁ := (isPathConnected_range hη.cont).subset_pathComponentIn
    (mem_range_self 0) hηE
  have hτC : range (tauCurve η) ⊆ C₂ := (isPathConnected_range hη.tau.cont).subset_pathComponentIn
    (mem_range_self 0) hτE
  by_cases hC : (C₁ ∩ C₂).Nonempty
  · obtain ⟨x, hx1, hx2⟩ := hC
    exact ⟨x, subset_closure hx1, subset_closure hx2⟩
  have hdisjC : Disjoint C₁ C₂ := Set.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hC)
  have hdisj : Disjoint (range η) (range (tauCurve η)) := hdisjC.mono hηC hτC
  have hC₁c : IsPreconnected C₁ := (isPathConnected_pathComponentIn hη0).isConnected.isPreconnected
  have hC₂c : IsPreconnected C₂ := (isPathConnected_pathComponentIn hτ0).isConnected.isPreconnected
  obtain ⟨X, hXR, L, hL⟩ := deep_mixed_bounded hfix hΨd hΨi hΨe hΨt hη hdisj hEo hEdeep
    hC₁c (mem_pathComponentIn_self hη0) (hdisjC.mono_right hτC)
    hC₂c (mem_pathComponentIn_self hτ0) (hdisjC.symm.mono_right hηC) hηE hτE hNFZ hNull
  obtain ⟨s₁, hs₁⟩ := hη.exists_re_eq (-X - L - 1)
  obtain ⟨s₂, hs₂⟩ := hη.tau.exists_re_eq (-X - L - 1)
  set a := η s₁
  set b := tauCurve η s₂
  set γ : ℝ → ℂ := fun t => a + (t : ℂ) * (b - a) with hγdef
  have hγc : Continuous γ := by simp only [hγdef]; fun_prop
  have hγre : ∀ t : ℝ, (γ t).re = -X - L - 1 := by
    intro t
    simp only [hγdef, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, zero_mul, sub_zero]
    rw [hs₁, hs₂]; ring
  have hunb : ∀ e ∈ E, ∃ L' ⊆ E, IsPreconnected L' ∧ e ∈ L' ∧ ¬ Bornology.IsBounded L' := by
    intro e he
    rcases hEU he with h1 | h2
    · exact ⟨C₁, pathComponentIn_subset, hC₁c, h1, fun hb => hη.not_isBounded_range (hb.subset hηC)⟩
    · exact ⟨C₂, pathComponentIn_subset, hC₂c, h2,
        fun hb => hη.tau.not_isBounded_range (hb.subset hτC)⟩
  have hEC : E = C₁ ∪ C₂ :=
    Subset.antisymm hEU (union_subset pathComponentIn_subset pathComponentIn_subset)
  apply closure_inter_nonempty_of_path hunb hEC (isOpen_lt Complex.continuous_re continuous_const)
    hγc
  · intro t _
    show (γ t).re < -X
    rw [hγre]; have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  · simp only [hγdef, Complex.ofReal_zero, zero_mul, add_zero]
    exact subset_closure (hηC (mem_range_self s₁))
  · simp only [hγdef, Complex.ofReal_one, one_mul, add_sub_cancel]
    exact subset_closure (hτC (mem_range_self s₂))
  · intro t _ hγE hm1 hm2
    exact hL (γ t) (hγre t) hγE hm1 hm2

end Submission.Obl.root_characteristic_loop_common_access
