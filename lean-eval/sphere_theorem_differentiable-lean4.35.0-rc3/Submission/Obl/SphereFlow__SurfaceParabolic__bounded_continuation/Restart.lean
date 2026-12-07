import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__SurfaceParabolic__maximal_lifetime
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

/-!
# Interior restarts for the scalar surface equation

A restart at an interior time extends the original solution whenever its
lifespan reaches past the old horizon. Overlap uniqueness gives smooth gluing
on an open interval, with no endpoint jet-matching assumption.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

open Submission.Obl.SphereFlow__SurfaceParabolic__maximal_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Restriction of a solution to a shorter time interval. -/
theorem solution_mono
    {g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {k : ℝ} {phi : M → ℝ} {T S : WithTop ℝ} {w : ℝ → M → ℝ}
    (hw : Solution g cov k phi T w) (hST : S ≤ T) :
    Solution g cov k phi S w := by
  refine ⟨hw.1.mono ?_, hw.2.1.mono ?_, hw.2.2.1, ?_⟩
  · exact fun p hp => ⟨hp.1, hp.2.trans_le hST⟩
  · exact fun p hp => ⟨hp.1, hp.2.trans_le hST⟩
  · intro t ht htS
    exact hw.2.2.2 t ht (htS.trans_le hST)

/-- Time translation of a solution, restarted from an existing time slice. -/
theorem solution_translate
    {g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {k : ℝ} {phi : M → ℝ} {T a : ℝ} {w : ℝ → M → ℝ}
    (hw : Solution g cov k phi (T : WithTop ℝ) w) (ha : 0 ≤ a) :
    Solution g cov k (w a) ((T - a : ℝ) : WithTop ℝ) (fun t x => w (t + a) x) := by
  have hmap : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (p.1 + a, p.2)) :=
    (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hw.1.comp hmap.continuous.continuousOn fun p hp =>
      ⟨add_nonneg hp.1 ha, WithTop.coe_lt_coe.mpr (by
        have := WithTop.coe_lt_coe.mp hp.2
        linarith)⟩
  · exact hw.2.1.comp hmap.contMDiffOn fun p hp =>
      ⟨add_pos_of_pos_of_nonneg hp.1 ha, WithTop.coe_lt_coe.mpr (by
        have := WithTop.coe_lt_coe.mp hp.2
        linarith)⟩
  · intro x
    simp
  · intro t ht htT X Y hX hY x hXX hYY hXY
    have hta : 0 < t + a := add_pos_of_pos_of_nonneg ht ha
    have htaT : ((t + a : ℝ) : WithTop ℝ) < T :=
      WithTop.coe_lt_coe.mpr (by
        have := WithTop.coe_lt_coe.mp htT
        linarith)
    have hd := hw.2.2.2 (t + a) hta htaT X Y hX hY x hXX hYY hXY
    simpa only [Function.comp_def, id_eq, mul_one] using
      hd.comp t ((hasDerivAt_id t).add_const a)

/-- Gluing a restart that overlaps the existing solution and crosses its horizon. -/
theorem solution_glue_restart
    {g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {k : ℝ} {phi : M → ℝ} {T a tau : ℝ} {w u : ℝ → M → ℝ}
    (ha : 0 < a) (haT : a < T) (_hcross : T < a + tau)
    (hw : Solution g cov k phi (T : WithTop ℝ) w)
    (hu : Solution g cov k (w a) (tau : WithTop ℝ) u)
    (hagree : ∀ t : ℝ, a ≤ t → t < T → u (t - a) = w t) :
    ∃ v : ℝ → M → ℝ,
      Solution g cov k phi ((a + tau : ℝ) : WithTop ℝ) v ∧
      (∀ t : ℝ, 0 ≤ t → t < T → ∀ x : M, v t x = w t x) := by
  classical
  let v : ℝ → M → ℝ := fun t => if t < T then w t else u (t - a)
  have hearly (t : ℝ) (ht : t < T) : v t = w t := by simp only [v, ite_eq_left ht]
  have hlate (t : ℝ) (ht : a ≤ t) : v t = u (t - a) := by
    by_cases htT : t < T
    · exact (hearly t htT).trans (hagree t ht htT).symm
    · simp only [v, ite_eq_right htT]
  have hmap : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (p.1 - a, p.2)) :=
    (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
  have hlc : ContinuousOn (fun p : ℝ × M => u (p.1 - a) p.2)
      {p : ℝ × M | a ≤ p.1 ∧ p.1 < a + tau} :=
    hu.1.comp hmap.continuous.continuousOn fun p hp =>
      ⟨sub_nonneg.mpr hp.1, WithTop.coe_lt_coe.mpr (by linarith [hp.2])⟩
  have hls : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u (p.1 - a) p.2)
      {p : ℝ × M | a < p.1 ∧ p.1 < a + tau} :=
    hu.2.1.comp hmap.contMDiffOn fun p hp =>
      ⟨sub_pos.mpr hp.1, WithTop.coe_lt_coe.mpr (by linarith [hp.2])⟩
  refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply continuousOn_of_locally_continuousOn
    rintro ⟨t, x⟩ ⟨ht, htS⟩
    by_cases htT : t < T
    · refine ⟨{p : ℝ × M | p.1 < T}, isOpen_Iio.preimage continuous_fst, htT, ?_⟩
      refine (hw.1.mono ?_).congr ?_
      · rintro ⟨s, y⟩ ⟨hs, hsT⟩
        exact ⟨hs.1, WithTop.coe_lt_coe.mpr hsT⟩
      · rintro ⟨s, y⟩ ⟨hs, hsT⟩
        exact congrFun (hearly s hsT) y
    · have hat : a < t := haT.trans_le (le_of_not_gt htT)
      refine ⟨{p : ℝ × M | a < p.1}, isOpen_Ioi.preimage continuous_fst, hat, ?_⟩
      refine (hlc.mono ?_).congr ?_
      · rintro ⟨s, y⟩ ⟨hs, has⟩
        exact ⟨has.le, WithTop.coe_lt_coe.mp hs.2⟩
      · rintro ⟨s, y⟩ ⟨hs, has⟩
        exact congrFun (hlate s has.le) y
  · apply contMDiffOn_of_locally_contMDiffOn
    rintro ⟨t, x⟩ ⟨ht, htS⟩
    by_cases htT : t < T
    · refine ⟨{p : ℝ × M | p.1 < T}, isOpen_Iio.preimage continuous_fst, htT, ?_⟩
      refine (hw.2.1.mono ?_).congr ?_
      · rintro ⟨s, y⟩ ⟨hs, hsT⟩
        exact ⟨hs.1, WithTop.coe_lt_coe.mpr hsT⟩
      · rintro ⟨s, y⟩ ⟨hs, hsT⟩
        exact congrFun (hearly s hsT) y
    · have hat : a < t := haT.trans_le (le_of_not_gt htT)
      refine ⟨{p : ℝ × M | a < p.1}, isOpen_Ioi.preimage continuous_fst, hat, ?_⟩
      refine (hls.mono ?_).congr ?_
      · rintro ⟨s, y⟩ ⟨hs, has⟩
        exact ⟨has, WithTop.coe_lt_coe.mp hs.2⟩
      · rintro ⟨s, y⟩ ⟨hs, has⟩
        exact congrFun (hlate s has.le) y
  · intro x
    exact (congrFun (hearly 0 (ha.trans haT)) x).trans (hw.2.2.1 x)
  · intro t ht htS X Y hX hY x hXX hYY hXY
    by_cases htT : t < T
    · have heq : (fun s : ℝ => v s x) =ᶠ[𝓝 t] (fun s : ℝ => w s x) := by
        filter_upwards [Iio_mem_nhds htT] with s hs
        exact congrFun (hearly s hs) x
      have hd := (hw.2.2.2 t ht (WithTop.coe_lt_coe.mpr htT) X Y hX hY x hXX hYY hXY).congr_of_eventuallyEq heq
      simpa only [hearly t htT] using hd
    · have hat : a < t := haT.trans_le (le_of_not_gt htT)
      have hts : t - a < tau := by
        have := WithTop.coe_lt_coe.mp htS
        linarith
      have hd := hu.2.2.2 (t - a) (sub_pos.mpr hat) (WithTop.coe_lt_coe.mpr hts)
        X Y hX hY x hXX hYY hXY
      have hd' := hd.comp t ((hasDerivAt_id t).sub_const a)
      have heq : (fun s : ℝ => v s x) =ᶠ[𝓝 t] (fun s : ℝ => u (s - a) x) := by
        filter_upwards [Ioi_mem_nhds hat] with s hs
        exact congrFun (hlate s hs.le) x
      have hd'' := hd'.congr_of_eventuallyEq heq
      simpa only [Function.comp_def, id_eq, mul_one, hlate t hat.le] using hd''
  · intro t ht htT x
    exact congrFun (hearly t htT) x

section Uniqueness

variable [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- An interior restart whose lifespan crosses `T` gives the exact extension
required by bounded continuation. The geometric assumptions are used only for
accepted overlap uniqueness. -/
theorem continuation_of_restart
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g) cov)
    (k : ℝ) {phi : M → ℝ} {T a tau : ℝ} {w u : ℝ → M → ℝ}
    (ha : 0 < a) (haT : a < T) (hcross : T < a + tau)
    (hw : Solution g cov k phi (T : WithTop ℝ) w)
    (hu : Solution g cov k (w a) (tau : WithTop ℝ) u) :
    ∃ (S : WithTop ℝ) (v : ℝ → M → ℝ), (T : WithTop ℝ) < S ∧
      Solution g cov k phi S v ∧
      (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T → ∀ x : M, v t x = w t x) := by
  have hshift := solution_translate hw ha.le
  have huniq := Submission.SphereFlow.SurfaceParabolic.unique_on_overlap
    g hdim hg cov hcov htor hmet k (w a)
    ((T - a : ℝ) : WithTop ℝ) (tau : WithTop ℝ) (fun t x => w (t + a) x) u
    (WithTop.coe_pos.mpr (sub_pos.mpr haT))
    (WithTop.coe_pos.mpr (by linarith)) hshift hu
  have hagree : ∀ t : ℝ, a ≤ t → t < T → u (t - a) = w t := by
    intro t hat htT
    funext x
    have h1 : ((t - a : ℝ) : WithTop ℝ) < ((T - a : ℝ) : WithTop ℝ) :=
      WithTop.coe_lt_coe.mpr (by linarith)
    have h2 : ((t - a : ℝ) : WithTop ℝ) < (tau : WithTop ℝ) :=
      WithTop.coe_lt_coe.mpr (by linarith)
    simpa only [sub_add_cancel] using (huniq (t - a) (sub_nonneg.mpr hat) h1 h2 x).symm
  obtain ⟨v, hv, heq⟩ := solution_glue_restart ha haT hcross hw hu hagree
  exact ⟨((a + tau : ℝ) : WithTop ℝ), v, WithTop.coe_lt_coe.mpr hcross,
    hv, fun t ht htT x => heq t ht (WithTop.coe_lt_coe.mp htT) x⟩

/-- Uniform positive lifespans for restarts sufficiently close to a finite
terminal time suffice for continuation. No endpoint value is assumed. -/
theorem continuation_of_uniform_restarts
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g) cov)
    (k : ℝ) {phi : M → ℝ} {T : ℝ} {w : ℝ → M → ℝ} (hT : 0 < T)
    (hw : Solution g cov k phi (T : WithTop ℝ) w)
    (hr : ∃ delta : ℝ, 0 < delta ∧ ∀ a : ℝ, T / 2 < a → a < T →
      ∃ u : ℝ → M → ℝ, Solution g cov k (w a) (delta : WithTop ℝ) u) :
    ∃ (S : WithTop ℝ) (v : ℝ → M → ℝ), (T : WithTop ℝ) < S ∧
      Solution g cov k phi S v ∧
      (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T → ∀ x : M, v t x = w t x) := by
  obtain ⟨delta, hd, hr⟩ := hr
  let a : ℝ := T - min (T / 4) (delta / 2)
  have hmin : 0 < min (T / 4) (delta / 2) := lt_min (by positivity) (by positivity)
  have ha : T / 2 < a := by
    have := min_le_left (T / 4) (delta / 2)
    dsimp [a]
    linarith
  have haT : a < T := by dsimp [a]; linarith
  have hcross : T < a + delta := by
    have := min_le_right (T / 4) (delta / 2)
    dsimp [a]
    linarith
  obtain ⟨u, hu⟩ := hr a ha haT
  exact continuation_of_restart g hdim hg cov hcov htor hmet k
    (by linarith : 0 < a) haT hcross hw hu

end Uniqueness

end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
