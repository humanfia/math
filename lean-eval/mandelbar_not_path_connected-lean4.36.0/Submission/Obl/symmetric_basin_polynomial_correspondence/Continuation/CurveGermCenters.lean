import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.CurveGerms

open Set Filter Function Topology Metric

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- Regard a primitive normalization as a power-chart model, restricted
to the disk on which both injectivity and analyticity hold. -/
noncomputable def QuadraticPairNormalization.curveModel {p q : ℂ → ℂ} {a : ℂ}
    (L : QuadraticPairNormalization p q a) : PowerCurveModel := {
  base := p a
  degree := L.projection_degree
  degree_one_or_two := L.projection_degree_one_or_two
  second := L.second
  source := ball 0 L.radius ∩ {t | AnalyticAt ℂ L.second t}
  open_source := isOpen_ball.inter (isOpen_analyticAt ℂ L.second)
  second_analytic := fun t ht => ht.2
  injective_pair := by
    intro s hs t ht he
    apply L.injective_pair hs.1 ht.1
    simpa only [L.first_eq] using he }

theorem QuadraticPairNormalization.curveModel_zero_mem {p q : ℂ → ℂ} {a : ℂ}
    (L : QuadraticPairNormalization p q a) : (0 : ℂ) ∈ L.curveModel.source :=
  ⟨mem_ball_self L.radius_pos, L.second_analytic⟩

theorem QuadraticPairNormalization.curveModel_eval {p q : ℂ → ℂ} {a : ℂ}
    (L : QuadraticPairNormalization p q a) :
    L.curveModel.eval = fun t => (L.first t, L.second t) := by
  funext t
  exact Prod.ext (L.first_eq t).symm rfl

theorem QuadraticPairNormalization.curveModel_germData {p q : ℂ → ℂ} {a : ℂ}
    (L : QuadraticPairNormalization p q a) :
    L.curveModel.germData 0 = ((p a, q a), Filter.map (fun t => (p t, q t)) (𝓝 a)) := by
  apply Prod.ext
  · change L.curveModel.eval 0 = (p a, q a)
    rw [L.curveModel_eval]
    exact Prod.ext L.first_zero L.second_zero
  · change Filter.map L.curveModel.eval (𝓝 0) = Filter.map (fun t => (p t, q t)) (𝓝 a)
    rw [L.curveModel_eval, L.map_nhds_eq]

/-- Every parametrization of first-coordinate order one or two defines a
primitive power-chart germ, including a ramified parametrization. -/
theorem exists_power_curve_model {p q : ℂ → ℂ} {a : ℂ}
    (hp : AnalyticAt ℂ p a) (hq : AnalyticAt ℂ q a)
    (horder : analyticOrderAt (fun t => p t - p a) a = 1 ∨
      analyticOrderAt (fun t => p t - p a) a = 2) :
    ∃ M : PowerCurveModel, (0 : ℂ) ∈ M.source ∧
      M.germData 0 = ((p a, q a), Filter.map (fun t => (p t, q t)) (𝓝 a)) := by
  obtain ⟨L⟩ := exists_quadratic_pair_normalization hp hq horder
  exact ⟨L.curveModel, L.curveModel_zero_mem, L.curveModel_germData⟩

/-- The first coordinate of every power chart has local degree one or two. -/
theorem PowerCurveModel.first_order (M : PowerCurveModel) (a : ℂ) :
    analyticOrderAt (fun t => (M.eval t).1 - (M.eval a).1) a = 1 ∨
      analyticOrderAt (fun t => (M.eval t).1 - (M.eval a).1) a = 2 := by
  have hp : AnalyticAt ℂ (fun t : ℂ => M.base + t ^ M.degree) a :=
    analyticAt_const.add (analyticAt_id.pow M.degree)
  by_cases hd : deriv (fun t : ℂ => M.base + t ^ M.degree) a ≠ 0
  · exact Or.inl (hp.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd)
  have hk : M.degree = 2 := by
    rcases M.degree_one_or_two with h | h
    · rw [h] at hd
      simp at hd
    · exact h
  have ha : a = 0 := by
    rw [hk] at hd
    simpa using not_ne_iff.mp hd
  subst a
  right
  have he : (fun t => (M.eval t).1 - (M.eval 0).1) = fun t : ℂ => t ^ 2 := by
    funext t
    simp [PowerCurveModel.eval, hk]
  rw [he]
  simpa [Pi.pow_def, analyticOrderAt_id] using
    analyticOrderAt_pow (analyticAt_id : AnalyticAt ℂ (id : ℂ → ℂ) 0) 2

/-- Every point of the germ space has a centered normalization chart. -/
theorem PowerCurveGerm.exists_centered_model (g : PowerCurveGerm) :
    ∃ (M : PowerCurveModel) (h0 : (0 : ℂ) ∈ M.source), M.germ ⟨0, h0⟩ = g := by
  obtain ⟨N, a, ha, he⟩ := g.property
  obtain ⟨M, h0, hM⟩ := exists_power_curve_model
    (analyticAt_const.add (analyticAt_id.pow N.degree)) (N.second_analytic a ha) (N.first_order a)
  exact ⟨M, h0, Subtype.ext (hM.trans he)⟩

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
