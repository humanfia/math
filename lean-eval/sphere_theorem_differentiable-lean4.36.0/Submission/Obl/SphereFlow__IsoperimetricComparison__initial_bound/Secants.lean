import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.TurningIntegral
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.ArcLength

open Set MeasureTheory
open scoped Topology

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

/-- The average of a velocity along a chord. At zero chord length it is the
velocity itself, so this definition includes the tangent continuously. -/
noncomputable def averagedValue (g : ℝ → ℂ) (ε t : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..1, g (t + ε * u)

lemma averagedValue_zero (g : ℝ → ℂ) (t : ℝ) : averagedValue g 0 t = g t := by
  simp [averagedValue]

lemma continuous_averagedValue {g : ℝ → ℂ} (hg : Continuous g) :
    Continuous (Function.uncurry (averagedValue g)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hg.comp (continuous_fst.snd.add (continuous_fst.fst.mul continuous_snd))

lemma averagedValue_mul {g g' : ℝ → ℂ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') (ε t : ℝ) :
    (ε : ℂ) * averagedValue g' ε t = g (t + ε) - g t := by
  have hd (u : ℝ) : HasDerivAt (fun s => g (t + ε * s))
      ((ε : ℂ) * g' (t + ε * u)) u := by
    have hs : HasDerivAt (fun s : ℝ => t + ε * s) ε u := by
      simpa only [mul_one] using ((hasDerivAt_id' u).const_mul ε).const_add t
    simpa only [Complex.real_smul, Function.comp_def] using (hg (t + ε * u)).scomp u hs
  have hc : Continuous (fun u : ℝ => (ε : ℂ) * g' (t + ε * u)) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hc.intervalIntegrable 0 1)
  simpa only [intervalIntegral.integral_const_mul, mul_one, mul_zero, add_zero,
    averagedValue] using h

lemma averagedValue_eq_div {g g' : ℝ → ℂ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    averagedValue g' ε t = (g (t + ε) - g t) / (ε : ℂ) := by
  apply (eq_div_iff (by exact_mod_cast hε : (ε : ℂ) ≠ 0)).mpr
  rw [mul_comm]
  exact averagedValue_mul hg hg' ε t

/-- Differentiation in the base point of the chord, including at zero chord
length. The fundamental theorem of calculus avoids differentiation under an
integral sign. -/
lemma averagedValue_hasDerivAt {g g' g'' : ℝ → ℂ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (hc' : Continuous g') (hc'' : Continuous g'') (ε t : ℝ) :
    HasDerivAt (averagedValue g' ε) (averagedValue g'' ε t) t := by
  by_cases hε : ε = 0
  · subst ε
    rw [show averagedValue g' 0 = g' from funext (averagedValue_zero g'), averagedValue_zero]
    exact hg' t
  · have hs : HasDerivAt (fun s => g (s + ε)) (g' (t + ε)) t := by
      simpa only [one_smul, Function.comp_def] using
        (hg (t + ε)).scomp t ((hasDerivAt_id' t).add_const ε)
    have hd := (hs.sub (hg t)).div_const (ε : ℂ)
    rw [← averagedValue_eq_div hg' hc'' hε t] at hd
    convert hd using 1
    funext s
    exact averagedValue_eq_div hg hc' hε s

set_option maxHeartbeats 20000000 in
/-- A regular closed curve whose proper short chords never vanish has odd
tangent turning number. The nonvanishing chord condition follows from
injectivity of a parametrized embedded circle. -/
theorem tangent_turning_integral_odd {g g' g'' : ℝ → ℂ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (hc' : Continuous g') (hc'' : Continuous g'')
    (hp : Function.Periodic g (2 * Real.pi)) (hreg : ∀ t, g' t ≠ 0)
    (hchord : ∀ t ε, ε ∈ Ioc (0 : ℝ) Real.pi → g (t + ε) ≠ g t) :
    ∃ n : ℤ, (∫ t in (0 : ℝ)..(2 * Real.pi), g'' t / g' t) =
      ((2 * n + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
  let P := Icc (0 : ℝ) Real.pi
  haveI : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let F : P → ℝ → ℂ := fun ε => averagedValue g' ε
  let F' : P → ℝ → ℂ := fun ε => averagedValue g'' ε
  have hF (ε : P) (t : ℝ) : HasDerivAt (F ε) (F' ε t) t :=
    averagedValue_hasDerivAt hg hg' hc' hc'' ε t
  have hFc : Continuous (Function.uncurry F) :=
    (continuous_averagedValue hc').comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hF'c : Continuous (Function.uncurry F') :=
    (continuous_averagedValue hc'').comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hFn (ε : P) (t : ℝ) : F ε t ≠ 0 := by
    change averagedValue g' ε t ≠ 0
    by_cases he : (ε : ℝ) = 0
    · rw [he, averagedValue_zero]
      exact hreg t
    · rw [averagedValue_eq_div hg hc' he]
      exact div_ne_zero (sub_ne_zero.mpr (hchord t ε ⟨by
        have := ε.property.1
        exact lt_of_le_of_ne this (Ne.symm he), ε.property.2⟩)) (by exact_mod_cast he)
  have hp' := periodic_derivative hg hp
  have hloop (ε : P) : F ε (2 * Real.pi) = F ε 0 := by
    dsimp only [F, averagedValue]
    apply intervalIntegral.integral_congr
    intro u _
    simpa only [zero_add, add_comm (2 * Real.pi)] using hp' ((ε : ℝ) * u)
  let p₀ : P := ⟨0, le_rfl, Real.pi_pos.le⟩
  let p₁ : P := ⟨Real.pi, Real.pi_pos.le, le_rfl⟩
  have heq := integral_logDerivative_constant hF hFc hF'c hFn hloop p₀ p₁
  have hanti (t : ℝ) : F p₁ (t + Real.pi) = -F p₁ t := by
    change averagedValue g' Real.pi (t + Real.pi) = -averagedValue g' Real.pi t
    rw [averagedValue_eq_div hg hc' Real.pi_ne_zero,
      averagedValue_eq_div hg hc' Real.pi_ne_zero]
    have he : g (t + Real.pi + Real.pi) = g t := by
      convert hp t using 1 <;> congr 1 <;> ring
    rw [he]
    ring
  have hcp : Continuous (F' p₁) := hF'c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨n, hn⟩ := integral_logDerivative_antipodal (hF p₁) hcp (hFn p₁) hanti
  refine ⟨n, ?_⟩
  have hstart : (∫ t in (0 : ℝ)..(2 * Real.pi), g'' t / g' t) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), F' p₁ t / F p₁ t := by
    simpa only [F, F', p₀, averagedValue_zero] using heq
  exact hstart.trans hn

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
