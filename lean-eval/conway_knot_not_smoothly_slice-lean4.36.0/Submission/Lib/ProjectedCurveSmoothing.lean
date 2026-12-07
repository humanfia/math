-- Adapted from: here:o001
import Mathlib
import ChallengeDeps

/-! Uniform smoothing of compact families of periodic embedded curves with local positive projected secants. -/

namespace Submission.Lib.ProjectedCurveSmoothing

open Function Set Filter Metric MeasureTheory ContinuousLinearMap LeanEval.KnotTheory
open scoped Topology Convolution unitInterval


/-- A scalar projection of the curve has a positive lower bound on its secant slopes. -/
def ProjectionBound (f : ℝ → R3) (S : Set ℝ) (L : R3 →L[ℝ] ℝ) (m : ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≤ v → m * (v - u) ≤ L (f v - f u)

theorem ProjectionBound.mono {f S T L m} (h : ProjectionBound f S L m) (hT : T ⊆ S) :
    ProjectionBound f T L m :=
  fun _ hu _ hv => h _ (hT hu) _ (hT hv)

/-- Smoothing only affects the real curve parameter. -/
noncomputable def mollify (φ : ContDiffBump (0 : ℝ)) (f : ℝ → R3) : ℝ → R3 :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] f

theorem mollify_smooth (φ : ContDiffBump (0 : ℝ)) {f : ℝ → R3} (hf : Continuous f) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hf.locallyIntegrable

theorem mollify_reverse (φ : ContDiffBump (0 : ℝ)) (f : ℝ → R3) (s : ℝ) :
    mollify φ (fun y => f (-y)) s = mollify φ f (-s) := by
  simp only [mollify, convolution_lsmul]
  rw [← integral_neg_eq_self (fun t : ℝ => φ.normed volume t • f (-s - t))]
  simp only [φ.normed_neg, neg_sub, sub_neg_eq_add, neg_add_eq_sub]

theorem mollify_periodic (φ : ContDiffBump (0 : ℝ)) {f : ℝ → R3} {p : ℝ}
    (hf : Periodic f p) : Periodic (mollify φ f) p := by
  intro s
  simp only [mollify, convolution_lsmul, add_sub_right_comm s p]
  simp_rw [show ∀ u, f (u+p) = f u from hf]

theorem convolution_param_continuous {T : Type*} [TopologicalSpace T] {k : ℝ → ℝ}
    (hk : Continuous k) (hc : HasCompactSupport k) {q : T → ℝ → R3}
    (hq : Continuous (uncurry q)) :
    Continuous (fun z : T × ℝ => (k ⋆[lsmul ℝ ℝ, volume] q z.1) z.2) := by
  let g (z : T × ℝ) (y : ℝ) := k y • q z.1 (z.2 - y)
  have hg : Continuous (uncurry g) :=
    (hk.comp continuous_snd).smul (hq.comp
      ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).sub continuous_snd)))
  exact continuousOn_univ.mp (continuousOn_integral_of_compact_support (μ := volume) (f := g)
    hc hg.continuousOn fun _ y _ hy => by simp [g, image_eq_zero_of_notMem_tsupport hy])

theorem mollify_param_continuous {T : Type*} [TopologicalSpace T] {q : T → ℝ → R3}
    (hq : Continuous (uncurry q)) (φ : ContDiffBump (0 : ℝ)) :
    Continuous (fun z : T × ℝ => mollify φ (q z.1) z.2) ∧
    Continuous (fun z : T × ℝ => deriv (mollify φ (q z.1)) z.2) := by
  refine ⟨convolution_param_continuous (φ.contDiff_normed (n := ⊤)).continuous φ.hasCompactSupport_normed hq, ?_⟩
  have hder (z : T × ℝ) : deriv (mollify φ (q z.1)) z.2 =
      (deriv (φ.normed volume) ⋆[lsmul ℝ ℝ, volume] q z.1) z.2 :=
    (φ.hasCompactSupport_normed.hasDerivAt_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed
      (hq.comp (.prodMk_right z.1)).locallyIntegrable _).deriv
  simp_rw [hder]
  exact convolution_param_continuous ((φ.contDiff_normed (n := ⊤)).continuous_deriv (by simp))
    φ.hasCompactSupport_normed.deriv hq

/-- A positive mollifier preserves the secant estimate on an interval shrunk by its support radius. -/
theorem ProjectionBound.mollify {f : ℝ → R3} {s R r : ℝ} {L : R3 →L[ℝ] ℝ} {m : ℝ}
    (h : ProjectionBound f (ball s R) L m) (hf : Continuous f) (φ : ContDiffBump (0 : ℝ))
    (hr : r + φ.rOut ≤ R) : ProjectionBound (mollify φ f) (ball s r) L m := by
  let k := φ.normed volume
  intro u hu v hv huv
  have hi (a : ℝ) : Integrable (fun y => k y • f (a - y)) :=
    (φ.hasCompactSupport_normed.convolutionExists_left _ (φ.contDiff_normed (n := ⊤)).continuous
      hf.locallyIntegrable a : ConvolutionExistsAt _ _ _ (lsmul ℝ ℝ) _)
  change m * (v - u) ≤ L ((∫ y, k y • f (v - y)) - ∫ y, k y • f (u - y))
  have hdiff : Integrable (fun y => k y • f (v - y) - k y • f (u - y)) := (hi v).sub (hi u)
  rw [← integral_sub (hi v) (hi u), ← L.integral_comp_comm hdiff]
  calc
    _ = ∫ y, k y * (m * (v - u)) := by simp [k, integral_mul_const, φ.integral_normed]
    _ ≤ _ := by
      apply integral_mono (φ.integrable_normed.mul_const _) (L.integrable_comp hdiff)
      intro y
      change k y * (m * (v - u)) ≤ L (k y • f (v - y) - k y • f (u - y))
      rw [← smul_sub, map_smul, smul_eq_mul]
      by_cases hy : k y = 0
      · simp [hy]
      · have hmem : y ∈ ball (0 : ℝ) φ.rOut := by
          rw [← φ.support_normed_eq (μ := volume)]; exact hy
        have step {a : ℝ} (ha : a ∈ ball s r) : a - y ∈ ball s R := by
          refine mem_ball.mpr <| (dist_triangle (a-y) a s).trans_lt ?_
          have he : dist (a-y) a = dist y 0 := by simp
          rw [he]
          linarith [mem_ball.mp ha, mem_ball.mp hmem]
        have hb := h _ (step hu) _ (step hv) (sub_le_sub_right huv _)
        apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed _)
        simpa only [sub_sub_sub_cancel_right] using hb

theorem ProjectionBound.deriv_ne {f : ℝ → R3} {s r m : ℝ} {L : R3 →L[ℝ] ℝ}
    (h : ProjectionBound f (ball s r) L m) (hr : 0 < r) (hm : 0 < m)
    (hf : DifferentiableAt ℝ f s) : deriv f s ≠ 0 := by
  have hmono : MonotoneOn (fun a => L (f a) - m * a) (ball s r) := by
    intro u hu v hv huv
    have hb := h u hu v hv huv
    rw [map_sub] at hb
    linarith
  have hder : HasDerivAt (fun a => L (f a) - m * a) (L (deriv f s) - m * 1) s :=
    (L.hasFDerivAt.comp_hasDerivAt s hf.hasDerivAt).sub
    ((hasDerivAt_id s).const_mul m)
  have hd := hmono.derivWithin_nonneg (x := s)
  rw [derivWithin_of_mem_nhds (ball_mem_nhds _ hr), hder.deriv] at hd
  intro he
  simp [he, hm.not_ge] at hd


variable {T : Type*} [TopologicalSpace T]

/-- The same positive projection works along a short arc at nearby times. This allows corners. -/
def LocallyProjected (q : T → ℝ → R3) : Prop :=
  ∀ t a, ∃ V ∈ 𝓝 t, ∃ r > 0, ∃ m > 0, ∃ L : R3 →L[ℝ] ℝ,
    ∀ z ∈ V, ProjectionBound (q z) (ball a r) L m

noncomputable abbrev period : ℝ := 2 * Real.pi
noncomputable abbrev periodInterval := Icc 0 period

theorem uniform_projection_radius [CompactSpace T] {q : T → ℝ → R3}
    (h : LocallyProjected q) : ∃ R > 0, ∀ t s, s ∈ periodInterval →
      ∃ m > 0, ∃ L : R3 →L[ℝ] ℝ, ProjectionBound (q t) (ball s R) L m := by
  let P (r : ℝ) (z : T × ℝ) := ∃ m > 0, ∃ L : R3 →L[ℝ] ℝ, ProjectionBound (q z.1) (ball z.2 r) L m
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ p ∈ (univ : Set T) ×ˢ periodInterval, P r p := by
    apply (isCompact_univ.prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨t,s⟩ _
    obtain ⟨V, hV, r, hr, m, hm, L, hL⟩ := h t s
    have hd : Continuous (fun z : ℝ × (T × ℝ) => z.1 + dist z.2.2 s) := by fun_prop
    filter_upwards [hd.continuousAt.eventually_lt continuousAt_const
      (show 0 + dist s s < r by simpa using hr),
      ((continuous_fst.comp continuous_snd).tendsto ((0 : ℝ), (t,s))).eventually hV] with z hz hV'
    refine ⟨m, hm, L, (hL _ hV').mono ?_⟩
    intro y hy
    exact mem_ball.mpr <| (dist_triangle y z.2.2 s).trans_lt
      (by linarith [mem_ball.mp hy])
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨R, hR, h⟩ := (hpos.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨R, hR, fun t s hs => h (t,s) ⟨mem_univ _, hs⟩⟩

/-- Inputs separated in both directions around the circle have uniformly separated images. -/
theorem gap_separation [CompactSpace T] {q : T → ℝ → R3}
    (hq : Continuous (uncurry q)) (hp : ∀ t, Periodic (q t) period)
    (hi : ∀ t, InjOn (q t) (Ico 0 period)) {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∀ t u v, u ∈ periodInterval → v ∈ periodInterval →
      v-u ∈ Icc r (period-r) → η ≤ dist (q t u) (q t v) := by
  let D : Set (ℝ × ℝ) := (periodInterval ×ˢ periodInterval) ∩
    (fun x : ℝ × ℝ => x.2 - x.1) ⁻¹' Icc r (period-r)
  have hcD : IsCompact D := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_Icc.preimage (continuous_snd.sub continuous_fst))
  let f (z : T × ℝ × ℝ) := dist (q z.1 z.2.1) (q z.1 z.2.2)
  have hf : Continuous f := (hq.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).dist
    (hq.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  let S := f '' ((univ : Set T) ×ˢ D)
  have hc : IsClosed S := ((isCompact_univ.prod hcD).image hf).isClosed
  have hn : 0 ∉ S := by
    rintro ⟨⟨t,u,v⟩, ⟨_, ⟨⟨hu,hv⟩,hgap⟩⟩, he⟩
    have he' : q t u = q t v := dist_eq_zero.mp he
    have hru : u < v := by linarith [hgap.1]
    have hup : u ∈ Ico 0 period := ⟨hu.1, hru.trans_le hv.2⟩
    rcases hv.2.lt_or_eq with hlt | rfl
    · exact hru.ne (hi t hup ⟨hv.1, hlt⟩ he')
    · have h0 : q t period = q t 0 := by simpa using hp t 0
      have hu0 := hi t hup (show 0 ∈ Ico (0 : ℝ) period from ⟨le_rfl, by dsimp [period]; positivity⟩)
        (he'.trans h0)
      linarith [hgap.2]
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds hn)
  refine ⟨η, hη, ?_⟩
  intro t u v hu hv hgap
  by_contra! hlt
  have hx : f (t,u,v) ∈ ball (0 : ℝ) η := by simpa [f, Real.dist_eq, abs_of_nonneg dist_nonneg]
  exact (hsub hx) ⟨(t,u,v), ⟨mem_univ _, ⟨hu,hv⟩, hgap⟩, rfl⟩

theorem mollifier_closeness_radius [CompactSpace T] {q : T → ℝ → R3} (hq : Continuous (uncurry q))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ δ →
      ∀ t s, s ∈ periodInterval → dist (mollify φ (q t) s) (q t s) ≤ η := by
  let d (z : ℝ × T × ℝ) := dist (q z.2.1 (z.2.2 + z.1)) (q z.2.1 z.2.2)
  have hd : Continuous d := (hq.comp
    ((continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).add continuous_fst))).dist
    (hq.comp continuous_snd)
  have hnear : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ z ∈ (univ : Set T) ×ˢ periodInterval, d (w,z) < η := by
    apply (isCompact_univ.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro z _
    exact hd.continuousAt.eventually_lt continuousAt_const (by simpa [d] using hη)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ, hδ, fun φ hφ t s hs =>
    φ.dist_normed_convolution_le (hq.comp (.prodMk_right t)).aestronglyMeasurable ?_⟩
  intro y hy
  have hys : y-s ∈ ball (0 : ℝ) δ := by
    simpa [mem_ball, Real.dist_eq] using (ball_subset_ball hφ hy)
  simpa [d] using (hb hys (t,s) ⟨mem_univ _, hs⟩).le

noncomputable def blend (c : I) (f g : ℝ → R3) (s : ℝ) :=
  f s + (c : ℝ) • (g s - f s)

theorem blend_projection {f g : ℝ → R3} {U L m} (hf : ProjectionBound f U L m)
    (hg : ProjectionBound g U L m) (c : I) : ProjectionBound (blend c f g) U L m := by
  intro u hu v hv huv
  have hf' := hf u hu v hv huv
  have hg' := hg u hu v hv huv
  simp only [blend, map_sub, map_add, map_smul, smul_eq_mul] at *
  nlinarith only [mul_nonneg (sub_nonneg.mpr hf') (sub_nonneg.mpr c.2.2),
    mul_nonneg (sub_nonneg.mpr hg') c.2.1]

theorem blend_close (c : I) (f g : ℝ → R3) (s : ℝ) :
    dist (blend c f g s) (f s) ≤ dist (g s) (f s) := by
  simp only [dist_eq_norm, blend, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg c.2.1]
  exact mul_le_of_le_one_left (norm_nonneg _) c.2.2

theorem blend_periodic {f g : ℝ → R3} (hf : Periodic f period) (hg : Periodic g period)
    (c : I) : Periodic (blend c f g) period := fun s => by simp [blend, hf s, hg s]

theorem regular_of_estimates {f g : ℝ → R3} {r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hp : Periodic g period)
    (hproj : ∀ s ∈ periodInterval, ∃ m > 0, ∃ L, ProjectionBound g (ball s r) L m)
    (hgap : ∀ u v, u ∈ periodInterval → v ∈ periodInterval → v-u ∈ Icc r (period-r) →
      η ≤ dist (f u) (f v))
    (hclose : ∀ s ∈ periodInterval, dist (g s) (f s) ≤ η / 3) :
    InjOn g (Ico 0 period) ∧ (Differentiable ℝ g → ∀ s, deriv g s ≠ 0) := by
  have hshort {u v : ℝ} (hu : u ∈ periodInterval) (huv : u < v) (hnear : v-u < r) : g u ≠ g v := by
    obtain ⟨m, hm, L, hL⟩ := hproj u hu
    have hb := hL u (mem_ball_self hr) v (mem_ball.mpr (by simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr huv)]
      using hnear)) huv.le
    intro he
    rw [he, sub_self, map_zero] at hb
    exact (mul_pos hm (sub_pos.mpr huv)).not_ge hb
  have hne {u v : ℝ} (hu : u ∈ Ico 0 period) (hv : v ∈ Ico 0 period) (huv : u < v) : g u ≠ g v := by
    have huc := Ico_subset_Icc_self hu
    have hvc := Ico_subset_Icc_self hv
    rcases lt_or_ge (v-u) r with h | h
    · exact hshort huc huv h
    rcases lt_or_ge (period-r) (v-u) with h' | h'
    · have hn := hshort hvc (show v < u + period by linarith [hu.1, hv.2])
        (show u + period - v < r by linarith)
      rw [hp] at hn
      exact hn.symm
    · intro he
      have ht := dist_triangle (f u) (g u) (f v)
      rw [dist_comm (f u) (g u), he] at ht
      linarith [hgap u v huc hvc ⟨h, h'⟩, hclose u huc, hclose v hvc,
        show dist (g u) (f u) = dist (g v) (f u) by rw [he]]
  constructor
  · intro u hu v hv he
    exact le_antisymm (le_of_not_gt fun h => hne hv hu h he.symm) (le_of_not_gt fun h => hne hu hv h he)
  · intro hg s
    have hp' : Periodic (deriv g) period := fun v => by
      rw [← deriv_comp_add_const, show (fun x => g (x + period)) = g from funext hp]
    obtain ⟨v, hv, he⟩ := hp'.exists_mem_Ico₀ (by dsimp [period]; positivity) s
    obtain ⟨m, hm, L, hL⟩ := hproj v (Ico_subset_Icc_self hv)
    rw [he]
    exact hL.deriv_ne hr hm (hg v)

theorem regular_mollifier_radius [CompactSpace T] {q : T → ℝ → R3}
    (hq : Continuous (uncurry q)) (hp : ∀ t, Periodic (q t) period)
    (hi : ∀ t, InjOn (q t) (Ico 0 period)) (hlocal : LocallyProjected q) :
    ∃ r > 0, ∀ (φ : ContDiffBump (0 : ℝ)), φ.rOut ≤ r → ∀ t (c : I), let b := blend c (q t) (mollify φ (q t))
      InjOn b (Ico 0 period) ∧ (Differentiable ℝ b → ∀ s, deriv b s ≠ 0) := by
  obtain ⟨R, hR, hproj⟩ := uniform_projection_radius hlocal
  obtain ⟨η, hη, hgap⟩ := gap_separation hq hp hi (half_pos hR)
  obtain ⟨δ, hδ, happrox⟩ := mollifier_closeness_radius hq (show 0 < η/3 by positivity)
  refine ⟨min δ (R/2), lt_min hδ (half_pos hR), ?_⟩
  intro φ hφ t c
  obtain ⟨hδφ, hRφ⟩ := le_min_iff.mp hφ
  refine regular_of_estimates (half_pos hR) hη
    (blend_periodic (hp t) (mollify_periodic φ (hp t)) c) ?_ (hgap t)
    (fun s hs => (blend_close ..).trans (happrox φ hδφ t s hs))
  intro s hs
  obtain ⟨m, hm, L, hL⟩ := hproj t s hs
  exact ⟨m, hm, L, blend_projection (hL.mono (ball_subset_ball (by linarith : R/2 ≤ R)))
    (hL.mollify (hq.comp (.prodMk_right t)) φ (by linarith)) c⟩

/-- Every centered smooth mollifier with sufficiently small support gives embedded,
regular smooth slices, uniformly across a whole compact family. -/
theorem smooth_roundings_of_projected [CompactSpace T] {q : T → ℝ → R3}
    (hq : Continuous (uncurry q)) (hp : ∀ t, Periodic (q t) (2 * Real.pi))
    (hi : ∀ t, InjOn (q t) (Ico 0 (2 * Real.pi))) (hlocal : LocallyProjected q) :
    ∃ r > 0, ∀ (φ : ContDiffBump (0 : ℝ)), φ.rOut ≤ r →
      ∃ A : T → Knot, (∀ t, (A t).curve = mollify φ (q t)) ∧
        Continuous (fun p : T × ℝ => (A p.1).curve p.2) ∧
        Continuous (fun p : T × ℝ => deriv (A p.1).curve p.2) := by
  obtain ⟨r, hr, h⟩ := regular_mollifier_radius hq hp hi hlocal
  refine ⟨r, hr, fun φ hφ => ?_⟩
  have hs (t) := mollify_smooth φ (show Continuous (q t) from hq.comp (.prodMk_right t))
  have hreg (t) : InjOn (mollify φ (q t)) (Ico 0 period) ∧
      (Differentiable ℝ (mollify φ (q t)) → ∀ s, deriv (mollify φ (q t)) s ≠ 0) := by
    have he : blend 1 (q t) (mollify φ (q t)) = mollify φ (q t) := by funext; simp [blend]
    simpa only [he] using h φ hφ t 1
  let A (t : T) : Knot := {
    curve := mollify φ (q t)
    smooth := hs t
    periodic := mollify_periodic φ (hp t)
    injOn := (hreg t).1
    immersion := (hreg t).2 ((hs t).differentiable (by simp))
  }
  exact ⟨A, fun _ => rfl, mollify_param_continuous hq φ⟩

/-- Two disjoint periodic curves have a uniform positive separation throughout
a compact parameter family, even when each curve has its own parametrization. -/
theorem separation_of_families [CompactSpace T] {f g : T → ℝ → R3}
    (hf : Continuous (uncurry f)) (hg : Continuous (uncurry g))
    (hd : ∀ t, Disjoint (range (f t)) (range (g t))) :
    ∃ η > 0, ∀ t u v, u ∈ periodInterval → v ∈ periodInterval → η ≤ dist (f t u) (g t v) := by
  let D := (univ : Set T) ×ˢ (periodInterval ×ˢ periodInterval)
  let d (z : T × ℝ × ℝ) := dist (f z.1 z.2.1) (g z.1 z.2.2)
  have hc : Continuous d :=
    (hf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).dist
      (hg.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have hD : IsCompact D := isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  have hz : 0 ∉ d '' D := by
    rintro ⟨⟨t,u,v⟩,_,he⟩
    exact disjoint_left.mp (hd t) (mem_range_self u) ⟨v,(dist_eq_zero.mp he).symm⟩
  obtain ⟨η,hη,hsep⟩ := Metric.mem_nhds_iff.mp ((hD.image hc).isClosed.isOpen_compl.mem_nhds hz)
  refine ⟨η,hη,fun t u v hu hv => ?_⟩
  by_contra! h
  have hsmall : d (t,u,v) ∈ ball (0:ℝ) η := by
    simpa [d,Real.dist_eq,abs_of_nonneg dist_nonneg] using h
  exact (hsep hsmall) (mem_image_of_mem d (show (t,u,v) ∈ D from ⟨mem_univ _,hu,hv⟩))

/-- One support radius keeps two disjoint components separated after convolution. -/
theorem disjoint_mollifier_radius [CompactSpace T] {f g : T → ℝ → R3}
    (hf : Continuous (uncurry f)) (hg : Continuous (uncurry g))
    (hp : ∀ t, Periodic (f t) period) (hq : ∀ t, Periodic (g t) period)
    (hd : ∀ t, Disjoint (range (f t)) (range (g t))) :
    ∃ r > 0, ∀ (φ : ContDiffBump (0:ℝ)), φ.rOut ≤ r → ∀ t,
      Disjoint (range (mollify φ (f t))) (range (mollify φ (g t))) := by
  obtain ⟨η,hη,hsep⟩ := separation_of_families hf hg hd
  obtain ⟨r,hr,ha⟩ := mollifier_closeness_radius hf (show 0 < η/3 by positivity)
  obtain ⟨d,hD,hb⟩ := mollifier_closeness_radius hg (show 0 < η/3 by positivity)
  refine ⟨min r d,lt_min hr hD,fun φ hφ t => disjoint_left.mpr ?_⟩
  rintro y ⟨a,rfl⟩ ⟨b,eq⟩
  obtain ⟨u,hu,heu⟩ := (mollify_periodic φ (hp t)).exists_mem_Ico₀ (by dsimp [period]; positivity) a
  obtain ⟨v,hv,hev⟩ := (mollify_periodic φ (hq t)).exists_mem_Ico₀ (by dsimp [period]; positivity) b
  have eq' := heu.symm.trans (eq.symm.trans hev)
  have h1 := ha φ (hφ.trans (min_le_left ..)) t u (Ico_subset_Icc_self hu)
  have h2 := hb φ (hφ.trans (min_le_right ..)) t v (Ico_subset_Icc_self hv)
  have dist' := dist_triangle (f t u) (mollify φ (f t) u) (g t v)
  rw [dist_comm (f t u) (mollify φ (f t) u),eq'] at dist'
  rw [eq'] at h1
  linarith only [h1,h2,hη,dist',hsep t u v (Ico_subset_Icc_self hu) (Ico_subset_Icc_self hv)]

theorem common_positive_radius {ι : Type*} [Finite ι] (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ r > 0, ∀ i, r ≤ a i := by
  have small : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, r ≤ a i := eventually_all.mpr
    fun i => (ge_mem_nhds (ha i)).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  exact (Filter.Eventually.and pos small).exists

/-- Uniform smoothing keeps different components of a compact family of labeled
links disjoint. The positions and first derivatives vary continuously in time. -/
theorem smooth_link_roundings_of_projected [CompactSpace T] {n : ℕ} (q : T → Fin n → ℝ → R3)
    (hc : ∀ i, Continuous (fun z : T × ℝ => q z.1 i z.2))
    (hp : ∀ t i, Periodic (q t i) period) (hi : ∀ t i, InjOn (q t i) (Ico 0 period))
    (hl : ∀ i, LocallyProjected (fun t => q t i))
    (hd : ∀ t i j, i ≠ j → Disjoint (range (q t i)) (range (q t j))) :
    ∃ r > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ r →
      ∃ A : T → Fin n → Knot, (∀ t i, (A t i).curve = mollify φ (q t i)) ∧
        (∀ i, Continuous (fun z : T × ℝ => (A z.1 i).curve z.2)) ∧
        (∀ i, Continuous (fun z : T × ℝ => deriv (A z.1 i).curve z.2)) ∧
        ∀ t i j, i ≠ j → Disjoint (range (A t i).curve) (range (A t j).curve) := by
  classical
  choose r hpos hreg using fun i => smooth_roundings_of_projected (q := fun t => q t i)
    (hc i) (fun t => hp t i) (fun t => hi t i) (hl i)
  let Pair := {p : Fin n × Fin n // p.1 ≠ p.2}
  choose d hdpos hsep using fun p : Pair =>
    disjoint_mollifier_radius (f := fun t => q t p.val.1) (g := fun t => q t p.val.2)
      (hc _) (hc _) (fun t => hp t _) (fun t => hp t _) (fun t => hd t _ _ p.property)
  obtain ⟨a,ha,har⟩ := common_positive_radius r hpos
  obtain ⟨b,hb,hbd⟩ := common_positive_radius d hdpos
  refine ⟨min a b,lt_min ha hb,fun φ hφ => ?_⟩
  choose A hA hac had using fun i => hreg i φ ((hφ.trans (min_le_left ..)).trans (har i))
  refine ⟨fun t i => A i t,fun t i => hA i t,hac,had,fun t i j hij => ?_⟩
  rw [hA i t,hA j t]
  let p : Pair := ⟨(i,j),hij⟩
  exact hsep p φ ((hφ.trans (min_le_right ..)).trans (hbd p)) t

end Submission.Lib.ProjectedCurveSmoothing
