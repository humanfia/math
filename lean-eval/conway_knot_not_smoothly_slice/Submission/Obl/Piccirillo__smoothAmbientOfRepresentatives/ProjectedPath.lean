import Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives.Mollification
import Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives.Stability

open Function Set Filter Metric MeasureTheory
open LeanEval.KnotTheory
open scoped Topology unitInterval

namespace Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives

variable {T : Type*} [TopologicalSpace T]

/-- The same positive projection works along a short arc at nearby times. This allows corners. -/
def LocallyProjected (q : T → ℝ → R3) : Prop :=
  ∀ t a, ∃ V ∈ 𝓝 t, ∃ r > 0, ∃ m > 0, ∃ L : R3 →L[ℝ] ℝ,
    ∀ z ∈ V, ProjectionBound (q z) (ball a r) L m

private noncomputable abbrev period : ℝ := 2 * Real.pi
private noncomputable abbrev periodInterval := Icc 0 period

private theorem uniform_projection_radius [CompactSpace T] {q : T → ℝ → R3}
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
private theorem gap_separation [CompactSpace T] {q : T → ℝ → R3}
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

private theorem mollifier_closeness_radius [CompactSpace T] {q : T → ℝ → R3} (hq : Continuous (uncurry q))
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

private noncomputable def blend (c : I) (f g : ℝ → R3) (s : ℝ) :=
  f s + (c : ℝ) • (g s - f s)

private theorem blend_projection {f g : ℝ → R3} {U L m} (hf : ProjectionBound f U L m)
    (hg : ProjectionBound g U L m) (c : I) : ProjectionBound (blend c f g) U L m := by
  intro u hu v hv huv
  have hf' := hf u hu v hv huv
  have hg' := hg u hu v hv huv
  simp only [blend, map_sub, map_add, map_smul, smul_eq_mul] at *
  nlinarith only [mul_nonneg (sub_nonneg.mpr hf') (sub_nonneg.mpr c.2.2),
    mul_nonneg (sub_nonneg.mpr hg') c.2.1]

private theorem blend_close (c : I) (f g : ℝ → R3) (s : ℝ) :
    dist (blend c f g s) (f s) ≤ dist (g s) (f s) := by
  simp only [dist_eq_norm, blend, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg c.2.1]
  exact mul_le_of_le_one_left (norm_nonneg _) c.2.2

private theorem blend_periodic {f g : ℝ → R3} (hf : Periodic f period) (hg : Periodic g period)
    (c : I) : Periodic (blend c f g) period := fun s => by simp [blend, hf s, hg s]

private theorem regular_of_estimates {f g : ℝ → R3} {r η : ℝ} (hr : 0 < r) (hη : 0 < η)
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

private theorem regular_mollifier_radius [CompactSpace T] {q : T → ℝ → R3}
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

end Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives
