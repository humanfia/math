import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.BoundaryAccess

open Set Filter Topology Function Complex
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

/-- Continuous functions into one exponential fiber are constant on a connected space. -/
lemma eq_of_continuous_exp_const {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℂ} (hf : Continuous f) {a : ℂ} (ha : ∀ x, exp (f x) = a) (x y : X) :
    f x = f y := by
  have hs : range f ⊆ exp ⁻¹' {a} := by
    rintro _ ⟨t, rfl⟩
    exact ha t
  exact (Set.countable_singleton a).preimage_cexp.isTotallyDisconnected
    (range f) hs (isPreconnected_range hf) (mem_range_self x) (mem_range_self y)

/-- A continuous nonvanishing family of conjugate-ended curves cannot pass
from the right half-plane to the left half-plane. This is an argument-lifting
form of planar crossing and does not use the Jordan curve theorem. -/
lemma conjugate_family_cannot_change_side {D : ℝ × ℝ → ℂ}
    (hD : Continuous D) (hne : ∀ u, D u ≠ 0)
    (hconj : ∀ v : ℝ, D (v, 1 / 2) = conj (D (v, 0)))
    {a b : ℝ} (ha : ∀ t : ℝ, 0 < (D (a, t)).re)
    (hb : ∀ t : ℝ, (D (b, t)).re < 0) : False := by
  let F : C(ℝ × ℝ, ℂ) := ⟨D, hD⟩
  obtain ⟨G, hG, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    (a₀ := (0, 0)) (e₀ := log (D (0, 0))) (exp_log (hne (0, 0))) hne
  have hexp (u : ℝ × ℝ) : exp (G u) = D u := congrFun hG.2 u
  let Q : ℝ → ℂ := fun v => G (v, 1 / 2) - conj (G (v, 0))
  have hQc : Continuous Q := by dsimp [Q]; fun_prop
  have hQe (v : ℝ) : exp (Q v) = 1 := by
    dsimp [Q]
    rw [exp_sub, exp_conj, hexp, hexp, hconj, div_self]
    exact (map_ne_zero (starRingEnd ℂ)).mpr (hne (v, 0))
  have hQab := eq_of_continuous_exp_const hQc hQe a b
  have hDa : Continuous (fun t : ℝ => D (a, t)) := hD.comp (by fun_prop)
  have hDb : Continuous (fun t : ℝ => D (b, t)) := hD.comp (by fun_prop)
  have hloga : Continuous (fun t : ℝ => log (D (a, t))) := by
    exact continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp (f := fun t : ℝ => D (a, t))
        ((Complex.hasStrictDerivAt_log (mem_slitPlane_iff.mpr (Or.inl (ha t)))).hasDerivAt.continuousAt)
        hDa.continuousAt
  have hlogb : Continuous (fun t : ℝ => log (-D (b, t))) := by
    exact continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp (f := fun t : ℝ => -D (b, t))
        ((Complex.hasStrictDerivAt_log (x := -D (b, t)) (mem_slitPlane_iff.mpr
          (Or.inl (by simpa only [neg_re] using neg_pos.mpr (hb t))))).hasDerivAt.continuousAt)
        hDb.neg.continuousAt
  have hAc : Continuous (fun t : ℝ => G (a, t) - log (D (a, t))) :=
    (G.continuous.comp (by fun_prop)).sub hloga
  have hAe (t : ℝ) : exp (G (a, t) - log (D (a, t))) = 1 := by
    rw [exp_sub, hexp, exp_log (hne _), div_self (hne _)]
  have hAeq := eq_of_continuous_exp_const hAc hAe (1 / 2) 0
  obtain ⟨m, hm⟩ := exp_eq_one_iff.mp (hAe 0)
  have hla : log (D (a, 1 / 2)) = conj (log (D (a, 0))) := by
    rw [hconj]
    exact log_conj _ (slitPlane_arg_ne_pi (mem_slitPlane_iff.mpr (Or.inl (ha 0))))
  have hQa : Q a = (4 * m : ℂ) * (Real.pi * I) := by
    dsimp [Q]
    rw [hla] at hAeq
    have hm' := congrArg conj hm
    simp only [map_sub, map_mul, map_ofNat, map_intCast, Complex.conj_ofReal,
      Complex.conj_I] at hm'
    linear_combination hAeq + hm - hm'
  have hBc : Continuous (fun t : ℝ => G (b, t) - log (-D (b, t))) :=
    (G.continuous.comp (by fun_prop)).sub hlogb
  have hBe (t : ℝ) : exp (G (b, t) - log (-D (b, t))) = -1 := by
    rw [exp_sub, hexp, exp_log (neg_ne_zero.mpr (hne _)), div_neg, div_self (hne _)]
  have hBeq := eq_of_continuous_exp_const hBc hBe (1 / 2) 0
  have hb1 : exp (G (b, 0) - log (-D (b, 0)) - Real.pi * I) = 1 := by
    rw [exp_sub, hBe, exp_pi_mul_I]
    norm_num
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp hb1
  have hlb : log (-D (b, 1 / 2)) = conj (log (-D (b, 0))) := by
    rw [hconj, ← map_neg]
    exact log_conj _ (slitPlane_arg_ne_pi
      (mem_slitPlane_iff.mpr (Or.inl (by simpa only [neg_re] using neg_pos.mpr (hb 0)))))
  have hQb : Q b = (4 * n + 2 : ℂ) * (Real.pi * I) := by
    dsimp [Q]
    rw [hlb] at hBeq
    have hn' := congrArg conj hn
    simp only [map_sub, map_mul, map_ofNat, map_intCast, Complex.conj_ofReal,
      Complex.conj_I] at hn'
    linear_combination hBeq + hn - hn'
  rw [hQa, hQb] at hQab
  have he : (4 * m : ℂ) = 4 * n + 2 :=
    mul_right_cancel₀ (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero) hQab
  have he' : (4 * m : ℤ) = 4 * n + 2 := by exact_mod_cast he
  omega

/-- A curve equivariant under the antiholomorphic half-return has bounded
deviation from the real horizontal parameter. -/
lemma glide_curve_bounded {η : ℝ → ℂ} (hη : Continuous η)
    (hhalf : ∀ t : ℝ, η (t + 1 / 2) = conj (η t) + 1 / 2) :
    ∃ M : ℝ, ∀ t : ℝ, ‖η t - (t : ℂ)‖ ≤ M := by
  have hshift (t : ℝ) : η (t + 1) = η t + 1 := by
    have hh := hhalf (t + 1 / 2)
    rw [hhalf t] at hh
    simp only [map_add, Complex.conj_conj, map_div₀, map_one, map_ofNat] at hh
    rw [show t + 1 / 2 + 1 / 2 = t + 1 by ring] at hh
    linear_combination hh
  have hp : Periodic (fun t : ℝ => η t - (t : ℂ)) 1 := by
    intro t
    dsimp only
    rw [hshift]
    push_cast
    ring
  obtain ⟨M, hM⟩ := (hp.isBounded_of_continuous one_ne_zero
    (hη.sub Complex.continuous_ofReal)).exists_norm_le
  exact ⟨M, fun t => hM _ (mem_range_self t)⟩

/-- Two curves invariant under the half-return glide reflection must intersect.
This applies to lifts of individually fixed external accesses. -/
lemma glide_curves_intersect {η χ : ℝ → ℂ} (hη : Continuous η) (hχ : Continuous χ)
    (hηhalf : ∀ t : ℝ, η (t + 1 / 2) = conj (η t) + 1 / 2)
    (hχhalf : ∀ t : ℝ, χ (t + 1 / 2) = conj (χ t) + 1 / 2) :
    ∃ s t : ℝ, η s = χ t := by
  by_contra hn
  push Not at hn
  obtain ⟨M, hM⟩ := glide_curve_bounded hη hηhalf
  obtain ⟨N, hN⟩ := glide_curve_bounded hχ hχhalf
  let D : ℝ × ℝ → ℂ := fun u => η (u.1 + u.2) - χ u.2
  have hcont : Continuous D := (hη.comp (continuous_fst.add continuous_snd)).sub
    (hχ.comp continuous_snd)
  have hne (u : ℝ × ℝ) : D u ≠ 0 := sub_ne_zero.mpr (hn _ _)
  have hc (v : ℝ) : D (v, 1 / 2) = conj (D (v, 0)) := by
    dsimp [D]
    rw [hηhalf, show χ (1 / 2) = conj (χ 0) + 1 / 2 by simpa using hχhalf 0,
      map_sub, add_zero]
    ring
  have hbound (v t : ℝ) : |(D (v, t)).re - v| ≤ M + N := by
    have hm := (Complex.abs_re_le_norm (η (v + t) - ((v + t : ℝ) : ℂ))).trans (hM _)
    have hn' := (Complex.abs_re_le_norm (χ t - (t : ℂ))).trans (hN _)
    simp only [Complex.sub_re, Complex.ofReal_re] at hm hn'
    change |(η (v + t) - χ t).re - v| ≤ M + N
    rw [Complex.sub_re]
    have he : (η (v + t)).re - (χ t).re - v =
        ((η (v + t)).re - (v + t)) - ((χ t).re - t) := by ring
    rw [he]
    exact (abs_sub _ _).trans (add_le_add hm hn')
  apply conjugate_family_cannot_change_side hcont hne hc (a := M + N + 1) (b := -(M + N + 1))
  · intro t
    have hh := neg_abs_le ((D (M + N + 1, t)).re - (M + N + 1))
    linarith [hbound (M + N + 1) t]
  · intro t
    have hh := le_abs_self ((D (-(M + N + 1), t)).re + (M + N + 1))
    have hb := hbound (-(M + N + 1)) t
    rw [sub_neg_eq_add] at hb
    linarith

end Submission.Obl.root_characteristic_loop_common_access
