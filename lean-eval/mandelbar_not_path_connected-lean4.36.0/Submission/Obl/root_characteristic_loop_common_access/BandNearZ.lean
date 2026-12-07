import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.root_characteristic_loop_common_access.DeepSegment

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

open parabolic_basin_jordan_boundary

lemma UnitCurve.band_sub_one {η : ℝ → ℂ} (h : UnitCurve η) {ξ : ℂ} (hξ : ξ ∈ band η) :
    ξ - 1 ∈ band η := by
  obtain ⟨h1, h2, h3, h4⟩ := hξ
  have hm : ∀ {ζ : ℂ} {γ : ℝ → ℂ}, UnitCurve γ → ζ ∉ range γ → ζ - 1 ∉ range γ := by
    intro ζ γ hγ hζ hm
    have := hγ.add_int_mem_range hm 1
    push_cast at this
    rw [sub_add_cancel] at this
    exact hζ this
  refine ⟨hm h h1, hm h.tau h2, ?_, ?_⟩
  · have := wind_add_int η ξ (-1); push_cast at this; rw [← sub_eq_add_neg] at this
    rw [this, h3]
  · have := wind_add_int (tauCurve η) ξ (-1); push_cast at this; rw [← sub_eq_add_neg] at this
    rw [this, h4]

lemma UnitCurve.band_add_nat {η : ℝ → ℂ} (h : UnitCurve η) {ξ : ℂ} (hξ : ξ ∈ band η) (n : ℕ) :
    ξ + n ∈ band η := by
  induction n with
  | zero => simpa using hξ
  | succ n ih => push_cast; rw [← add_assoc]; exact h.band_add_one ih

/-- The return map on the repelling chart is the unit translation. -/
lemma repelling_iterate {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hΨe : ∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (n : ℕ) : ∀ ξ : ℂ, ξ.re + n < -R - 2 → (Tantibar c)^[10 * n] (Ψ ξ) = Ψ (ξ + n) := by
  induction n with
  | zero => intro ξ _; simp
  | succ n ih =>
    intro ξ hξ
    have h1 : ξ.re + n < -R - 2 := by push_cast at hξ; linarith
    rw [show 10 * (n + 1) = 5 + 5 + 10 * n by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, ih ξ h1]
    set ζ := ξ + n
    have hζ : ζ.re < -R - 3 := by
      simp only [ζ, Complex.add_re, Complex.natCast_re]; push_cast at hξ; linarith
    rw [hΨe ζ (by linarith), hΨe _ (by simp; linarith)]
    congr 1
    simp only [ζ, map_add, Complex.conj_conj, map_natCast, map_div₀, map_one, map_ofNat]
    push_cast; ring

/-- Points of the band far to the left are mapped close to `z`. -/
lemma band_eventually_near {z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {η : ℝ → ℂ}
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hη : UnitCurve η) (hdisj : Disjoint (range η) (range (tauCurve η))) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Y : ℝ, R < Y ∧ ∀ ξ ∈ band η, ξ.re < -Y → dist (Ψ ξ) z < ρ := by
  obtain ⟨H, hH⟩ := hη.band_im_bound hdisj
  obtain ⟨B, hB⟩ := repelling_eventually_near hΨt hρ
  refine ⟨max R |B| + 1, by linarith [le_max_left R |B|], fun ξ hξ hre => hB ξ ?_ ?_⟩
  · show ξ.re < -R; linarith [le_max_left R |B|]
  · have h1 : |ξ.re| ≤ ‖ξ‖ := Complex.abs_re_le_norm ξ
    have h2 : -ξ.re ≤ |ξ.re| := neg_le_abs ξ.re
    have h3 : B ≤ |B| := le_abs_self B
    linarith [le_max_right R |B|]

/-- A compact window of the band between two depths stays away from `z`. -/
lemma band_window_away {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {η : ℝ → ℂ}
    (hfix : (Tantibar c)^[5] z = z)
    (hΨd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨe : ∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hη : UnitCurve η) (hdisj : Disjoint (range η) (range (tauCurve η))) {X Y : ℝ}
    (hX : R + 2 < X) :
    ∃ r : ℝ, 0 < r ∧ ∀ ξ ∈ closure (band η), -Y ≤ ξ.re → ξ.re ≤ -X → r ≤ dist (Ψ ξ) z := by
  obtain ⟨H, hH⟩ := hη.band_im_bound hdisj
  have hbandcl : closure (band η) ⊆ {ξ : ℂ | |ξ.im| ≤ H} :=
    closure_minimal (fun ξ hξ => hH ξ hξ)
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  set Q := closure (band η) ∩ {ξ : ℂ | -Y ≤ ξ.re ∧ ξ.re ≤ -X} with hQdef
  have hQc : IsCompact Q := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_closure.inter ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := |X| + |Y| + H)).subset ?_
      intro ξ hξ
      rw [mem_closedBall, dist_zero_right]
      have h1 : ‖ξ‖ ≤ |ξ.re| + |ξ.im| := Complex.norm_le_abs_re_add_abs_im ξ
      have h2 : |ξ.im| ≤ H := hbandcl hξ.1
      have hh : -Y ≤ ξ.re ∧ ξ.re ≤ -X := hξ.2
      have h3 : |ξ.re| ≤ |X| + |Y| := by
        rw [abs_le]; constructor <;> cases abs_cases X <;> cases abs_cases Y <;>
          linarith [hh.1, hh.2]
      linarith
  have hQH : ∀ ξ ∈ Q, ξ.re < -R - 2 := fun ξ hξ => by
    have hh : -Y ≤ ξ.re ∧ ξ.re ≤ -X := hξ.2
    linarith [hh.2]
  by_cases hne : Q.Nonempty
  · have hcont : ContinuousOn (fun ξ => dist (Ψ ξ) z) Q :=
      fun x hx => ((hΨd.continuousOn.mono (fun y hy => by
        have := hQH y hy; show y.re < -R; linarith)) x hx).dist continuousWithinAt_const
    obtain ⟨ξ₁, hξ₁, hmin⟩ := hQc.exists_isMinOn hne hcont
    exact ⟨dist (Ψ ξ₁) z, dist_pos.mpr (repelling_ne_center hfix hΨi hΨe (hQH ξ₁ hξ₁)),
      fun ξ hξ h1 h2 => hmin ⟨hξ, h1, h2⟩⟩
  · exact ⟨1, one_pos, fun ξ hξ h1 h2 => absurd ⟨ξ, hξ, h1, h2⟩ hne⟩


/-- **The deep band is relatively closed in the filled Julia set near `z`.** -/
lemma band_image_closed {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {η : ℝ → ℂ}
    (hfix : (Tantibar c)^[5] z = z)
    (hΨd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨe : ∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hη : UnitCurve η) (hdisj : Disjoint (range η) (range (tauCurve η)))
    (hesc : ∀ ξ ∈ range η ∪ range (tauCurve η), ξ.re < -R → Ψ ξ ∉ filledJulia c)
    {X : ℝ} (hX : R + 2 < X) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ filledJulia c, dist w z < r → w ≠ z →
      w ∈ closure (Ψ '' (band η ∩ {ξ : ℂ | ξ.re < -X})) →
      w ∈ Ψ '' (band η ∩ {ξ : ℂ | ξ.re < -X}) := by
  obtain ⟨H, hH⟩ := hη.band_im_bound hdisj
  obtain ⟨r, hr, hrle⟩ := band_window_away (Y := X) hfix hΨd hΨi hΨe hη hdisj hX
  refine ⟨r, hr, fun w hwK hwr hwz hwcl => ?_⟩
  set D := band η ∩ {ξ : ℂ | ξ.re < -X} with hDdef
  have hDH : D ⊆ {ξ : ℂ | ξ.re < -R} := fun ξ hξ => by
    have : ξ.re < -X := hξ.2; show ξ.re < -R; linarith
  have hwzd : 0 < dist w z := dist_pos.mpr hwz
  obtain ⟨wk, hwkA, hwklim⟩ := mem_closure_iff_seq_limit.mp hwcl
  choose ξk hξkD hξkw using hwkA
  obtain ⟨B', hB'⟩ := repelling_eventually_near hΨt (half_pos hwzd)
  have hev : ∀ᶠ n in atTop, dist w z / 2 < dist (wk n) z :=
    (hwklim.dist (tendsto_const_nhds (x := z))).eventually (lt_mem_nhds (half_lt_self hwzd))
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
  have hξsband : ξs ∈ closure (band η) := closure_mono inter_subset_left hξscl
  have hξsre' : ξs.re < -X := by
    rcases hξsre.lt_or_eq with h | h
    · exact h
    · exfalso
      have := hrle ξs hξsband (le_of_eq h.symm) (le_of_eq h)
      rw [hΨξs] at this
      linarith
  have hξsη : ξs ∉ range η := fun hm => hesc ξs (Or.inl hm) hξsH (hΨξs ▸ hwK)
  have hξsτ : ξs ∉ range (tauCurve η) := fun hm => hesc ξs (Or.inr hm) hξsH (hΨξs ▸ hwK)
  exact ⟨ξs, ⟨hη.mem_band_of_mem_closure hξsband hξsη hξsτ, hξsre'⟩, hΨξs⟩

/-- **Preconnected subsets of the filled Julia set near `z` are on one side.** -/
lemma band_image_subset_or_disjoint {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {η : ℝ → ℂ} {X r : ℝ}
    (hΨd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hη : UnitCurve η) (hXR : R ≤ X)
    (hclosed : ∀ w ∈ filledJulia c, dist w z < r → w ≠ z →
      w ∈ closure (Ψ '' (band η ∩ {ξ : ℂ | ξ.re < -X})) →
      w ∈ Ψ '' (band η ∩ {ξ : ℂ | ξ.re < -X}))
    {S : Set ℂ} (hS : IsPreconnected S) (hSK : S ⊆ filledJulia c) (hSr : S ⊆ ball z r)
    (hSz : z ∉ S) :
    S ⊆ Ψ '' (band η ∩ {ξ : ℂ | ξ.re < -X}) ∨
      Disjoint S (Ψ '' (band η ∩ {ξ : ℂ | ξ.re < -X})) := by
  set A := Ψ '' (band η ∩ {ξ : ℂ | ξ.re < -X})
  have hAo : IsOpen A := repelling_isOpenMap hΨd hΨi
    (fun ξ hξ => by have : ξ.re < -X := hξ.2; show ξ.re < -R; linarith)
    (hη.isOpen_band.inter (isOpen_lt Complex.continuous_re continuous_const))
  by_cases hne : (S ∩ A).Nonempty
  · left
    refine hS.subset_of_closure_inter_subset hAo hne ?_
    rintro w ⟨hwA, hwS⟩
    exact hclosed w (hSK hwS) (hSr hwS) (fun h => hSz (h ▸ hwS)) hwA
  · right
    exact Set.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne)

/-- The half-return map is injective near the parabolic point. -/
lemma half_return_injOn_near {c z : ℂ} (hd : deriv ((Tantibar c)^[10]) z = 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ InjOn ((Tantibar c)^[5]) (ball z ρ) := by
  have hA : AnalyticAt ℂ ((Tantibar c)^[10]) z :=
    (parabolic_characteristic_component_properties.differentiable_returnMap c).analyticAt z
  have hd' : deriv ((Tantibar c)^[10]) z ≠ 0 := by rw [hd]; exact one_ne_zero
  have hq := hA.hasStrictDerivAt.eventually_left_inverse hd'
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hq
  refine ⟨ρ, hρ, fun a ha b hb hab => ?_⟩
  have hF : (Tantibar c)^[10] a = (Tantibar c)^[10] b := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, Function.iterate_add_apply,
      hab]
  calc a = _ := (hball a ha).symm
    _ = _ := by rw [hF]
    _ = b := hball b hb


lemma glide_glide_sub_one (ξ : ℂ) : glide (glide ξ - 1) = ξ := by
  unfold glide
  simp only [map_sub, map_add, Complex.conj_conj, map_one, map_div₀, map_ofNat]
  ring

/-- **Band membership near `z` is invariant under the half-return.** -/
lemma band_image_glide_iff {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {η : ℝ → ℂ}
    (hfix : (Tantibar c)^[5] z = z) (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hΨd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨe : ∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hη : UnitCurve η) (hdisj : Disjoint (range η) (range (tauCurve η)))
    {X : ℝ} (hX : R + 2 < X) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℂ, dist k z < r →
      (k ∈ Ψ '' (band η ∩ {ξ : ℂ | ξ.re < -X}) ↔
        (Tantibar c)^[5] k ∈ Ψ '' (band η ∩ {ξ : ℂ | ξ.re < -X})) := by
  obtain ⟨ρg, hρg, hinj⟩ := half_return_injOn_near hd
  obtain ⟨Y₀', hY₀'R, hY₀'⟩ := band_eventually_near hΨt hη hdisj hρg
  set Y₀ := max Y₀' (X + 1) with hY₀def
  have hY₀ : ∀ ξ ∈ band η, ξ.re < -Y₀ → dist (Ψ ξ) z < ρg := fun ξ hξ hre =>
    hY₀' ξ hξ (by linarith [le_max_left Y₀' (X + 1)])
  obtain ⟨r₁, hr₁, hr₁le⟩ := band_window_away (Y := Y₀ + 1) hfix hΨd hΨi hΨe hη hdisj hX
  have hgc : Continuous ((Tantibar c)^[5]) := (continuous_tantibar c).iterate 5
  obtain ⟨r₂, hr₂, hr₂le⟩ := Metric.continuous_iff.mp hgc z r₁ hr₁
  rw [hfix] at hr₂le
  refine ⟨min (min r₁ r₂) ρg, by positivity, fun k hk => ?_⟩
  have hk₁ : dist k z < r₁ := lt_of_lt_of_le hk ((min_le_left _ _).trans (min_le_left _ _))
  have hk₂ : dist k z < r₂ := lt_of_lt_of_le hk ((min_le_left _ _).trans (min_le_right _ _))
  have hkg : dist k z < ρg := lt_of_lt_of_le hk (min_le_right _ _)
  have hdeep : ∀ ξ ∈ band η, ξ.re < -X → dist (Ψ ξ) z < r₁ → ξ.re < -(Y₀ + 1) := by
    intro ξ hξ hre hdist
    by_contra hcon
    push Not at hcon
    have := hr₁le ξ (subset_closure hξ) hcon hre.le
    linarith
  constructor
  · rintro ⟨ξ, ⟨hξb, hξre⟩, rfl⟩
    have hξre' := hdeep ξ hξb hξre hk₁
    have hξre'' : ξ.re < -X := hξre
    refine ⟨glide ξ, ⟨hη.band_glide hdisj hξb, ?_⟩, ?_⟩
    · show (glide ξ).re < -X
      simp only [glide, Complex.add_re, Complex.conj_re]; norm_num; linarith [le_max_right Y₀' (X + 1)]
    · rw [hΨe ξ (by linarith [le_max_right Y₀' (X + 1)])]; rfl
  · rintro ⟨ξ', ⟨hξ'b, hξ're⟩, hξ'k⟩
    have hgk : dist ((Tantibar c)^[5] k) z < r₁ := hr₂le k hk₂
    rw [← hξ'k] at hgk
    have hξ're' := hdeep ξ' hξ'b hξ're hgk
    set ζ := glide ξ' - 1 with hζ
    have hζb : ζ ∈ band η := hη.band_sub_one (hη.band_glide hdisj hξ'b)
    have hζre : ζ.re = ξ'.re - 1 / 2 := by
      simp only [hζ, glide, Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.one_re]
      norm_num; ring
    have hζre' : ζ.re < -Y₀ := by rw [hζre]; linarith
    have hζX : ζ.re < -X := by linarith [le_max_right Y₀' (X + 1)]
    have hΨζ : (Tantibar c)^[5] (Ψ ζ) = (Tantibar c)^[5] k := by
      rw [hΨe ζ (by linarith [le_max_right Y₀' (X + 1)])]
      change Ψ (glide ζ) = _
      rw [hζ, glide_glide_sub_one, hξ'k]
    have := hinj (mem_ball.mpr (hY₀ ζ hζb hζre')) (mem_ball.mpr hkg) hΨζ
    exact ⟨ζ, ⟨hζb, hζX⟩, this⟩

end Submission.Obl.root_characteristic_loop_common_access
