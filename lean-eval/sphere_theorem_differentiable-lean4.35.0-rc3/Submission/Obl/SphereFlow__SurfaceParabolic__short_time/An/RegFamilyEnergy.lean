import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.RegFamilyBase

/-!
# Regularized family: the derivative of the energy along `φ + J ε (H t)`

If `H : ℝ → C(M, ℝ)` is differentiable (in the sup norm) near `t₀`, with `H` and `H'` bounded
there, then `t ↦ energy n (φ + J ε (H t))` is differentiable at `t₀` with derivative
`denergy n (φ + J ε (H t₀)) (J ε (H' t₀))`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time

namespace RF

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas M)

namespace En

omit [CompactSpace M] [T2Space M] in
/-- If `wt i z ≠ 0` then `z` lies in the compact set `Katlas A i`. -/
theorem mem_Katlas_of_wt_ne {i : A.ι} {z : R2} (h : A.wt i z ≠ 0) : z ∈ Katlas A i := by
  unfold Atlas.wt Atlas.ext0 at h
  by_cases hz : z ∈ (A.ch i).target
  · rw [Set.indicator_of_mem hz] at h
    have hσ : A.σ i ((A.ch i).symm z) ≠ 0 := by
      intro h0
      apply h
      simp [h0]
    exact ⟨(A.ch i).symm z, subset_tsupport _ hσ, (A.ch i).right_inv hz⟩
  · rw [Set.indicator_of_notMem hz] at h
    exact absurd rfl h

omit [CompactSpace M] [T2Space M] in
theorem wt_eq_zero {i : A.ι} {z : R2} (h : z ∉ Katlas A i) : A.wt i z = 0 := by
  by_contra h'
  exact h (mem_Katlas_of_wt_ne A h')

theorem wt_continuousOn (i : A.ι) : ContinuousOn (A.wt i) (A.ch i).target := by
  have h1 : ContinuousOn (fun z => A.σ i ((A.ch i).symm z) ^ 2 * A.dens i z) (A.ch i).target :=
    (((A.σ_smooth i i).continuousOn).pow 2).mul (dens_smooth A i).continuousOn
  refine h1.congr (fun z hz => ?_)
  simp [Atlas.wt, Atlas.ext0, Set.indicator_of_mem hz]

theorem wt_mul_continuous {i : A.ι} {G : R2 → ℝ} (hG : ContinuousOn G (A.ch i).target) :
    Continuous (fun z => A.wt i z * G z) := by
  have hsupp : tsupport (fun z => A.wt i z * G z) ⊆ Katlas A i := by
    refine closure_minimal ?_ (Katlas_compact A i).isClosed
    intro z hz
    apply mem_Katlas_of_wt_ne A
    intro h0
    apply hz
    simp [h0]
  exact ((wt_continuousOn A i).mul hG).continuous_of_tsupport_subset (A.ch i).open_target
    (hsupp.trans (Katlas_subset A i))

omit [T2Space M] in
theorem wt_mul_hasCompactSupport (i : A.ι) (G : R2 → ℝ) :
    HasCompactSupport (fun z => A.wt i z * G z) := by
  apply HasCompactSupport.intro (Katlas_compact A i)
  intro z hz
  simp [wt_eq_zero A hz]

theorem wt_mul_integrable {i : A.ι} {G : R2 → ℝ} (hG : ContinuousOn G (A.ch i).target) :
    Integrable (fun z => A.wt i z * G z) :=
  (wt_mul_continuous A hG).integrable_of_hasCompactSupport (wt_mul_hasCompactSupport A i G)

theorem wt_integrable (i : A.ι) : Integrable (A.wt i) := by
  simpa using wt_mul_integrable A (i := i) (G := fun _ => (1 : ℝ)) continuousOn_const

omit [CompactSpace M] [T2Space M] in
theorem D_continuousOn {f : M → ℝ} (hf : A.Smooth f) (i : A.ι) (j : ℕ) (v : Fin j → R2) :
    ContinuousOn (fun z => iteratedFDeriv ℝ j (A.hat i f) z v) (A.ch i).target :=
  (ContinuousOn.continuousOn_iteratedFDeriv (hf i) (A.ch i).open_target
    (nat_le_infty j)).eval_const v

theorem norm_apply_eb_le {j : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => R2) ℝ)
    (wd : Fin j → Fin 2) : ‖T (fun m => eb (wd m))‖ ≤ ‖T‖ := by
  have h := T.le_opNorm (fun m => eb (wd m))
  have h1 : ∏ m, ‖eb (wd m)‖ = 1 := by simp [eb]
  rwa [h1, mul_one] at h

theorem abs_hsPair_le {j : ℕ} {g h : R2 → ℝ} {z : R2} {a b : ℝ}
    (ha : ‖iteratedFDeriv ℝ j g z‖ ≤ a) (hb : ‖iteratedFDeriv ℝ j h z‖ ≤ b) :
    |hsPair j g h z| ≤ ∑ _wd : Fin j → Fin 2, a * b := by
  unfold hsPair
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun wd _ => ?_)
  rw [abs_mul]
  have h1 := norm_apply_eb_le (iteratedFDeriv ℝ j g z) wd
  have h2 := norm_apply_eb_le (iteratedFDeriv ℝ j h z) wd
  rw [Real.norm_eq_abs] at h1 h2
  exact mul_le_mul (h1.trans ha) (h2.trans hb) (abs_nonneg _) ((norm_nonneg _).trans ha)

/-- For `z ∈ Katlas A i`, `h ↦ D^j (hat i (J ε h)) z v` is a continuous linear functional. -/
theorem exists_clm {ε : ℝ} (hε : 0 < ε) {i : A.ι} {z : R2} (hz : z ∈ Katlas A i) (j : ℕ)
    (v : Fin j → R2) : ∃ Λ : C(M, ℝ) →L[ℝ] ℝ, ∀ h : C(M, ℝ),
      Λ h = iteratedFDeriv ℝ j (A.hat i (A.J ε ⇑h)) z v := by
  have hzt : z ∈ (A.ch i).target := Katlas_subset A i hz
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨CJ, hCJ0, hCJ⟩ := J_deriv_le' A hε j
  let L : C(M, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun h => iteratedFDeriv ℝ j (A.hat i (A.J ε ⇑h)) (A.ch i x) v
      map_add' := fun f g => by
        simp only [iteratedFDeriv_J_add A hε i j f g hzt, add_apply]
      map_smul' := fun c f => by
        simp only [iteratedFDeriv_J_smul A hε i j c f hzt, smul_apply,
          smul_eq_mul, RingHom.id_apply] }
  refine ⟨L.mkContinuousOfExistsBound ⟨CJ * ∏ m, ‖v m‖, fun h => ?_⟩, fun h => rfl⟩
  calc ‖L h‖ = ‖iteratedFDeriv ℝ j (A.hat i (A.J ε ⇑h)) (A.ch i x) v‖ := rfl
    _ ≤ ‖iteratedFDeriv ℝ j (A.hat i (A.J ε ⇑h)) (A.ch i x)‖ * ∏ m, ‖v m‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ (CJ * ‖h‖) * ∏ m, ‖v m‖ :=
        mul_le_mul_of_nonneg_right (hCJ h i x hx) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = CJ * (∏ m, ‖v m‖) * ‖h‖ := by ring

theorem hasDerivAt_D {ε : ℝ} (hε : 0 < ε) {φ : M → ℝ} (hφ : A.Smooth φ) {H H' : ℝ → C(M, ℝ)}
    {t : ℝ} (hH : HasDerivAt H (H' t) t) {i : A.ι} {z : R2} (hz : z ∈ Katlas A i) (j : ℕ)
    (v : Fin j → R2) :
    HasDerivAt (fun t => iteratedFDeriv ℝ j (A.hat i (φ + A.J ε ⇑(H t))) z v)
      (iteratedFDeriv ℝ j (A.hat i (A.J ε ⇑(H' t))) z v) t := by
  have hzt : z ∈ (A.ch i).target := Katlas_subset A i hz
  obtain ⟨Λ, hΛ⟩ := exists_clm A hε hz j v
  have heq : (fun t => iteratedFDeriv ℝ j (A.hat i (φ + A.J ε ⇑(H t))) z v) =
      fun t => iteratedFDeriv ℝ j (A.hat i φ) z v + Λ (H t) := by
    funext s
    rw [hΛ, hat_add, iteratedFDeriv_add_apply (smooth_contDiffAt A hφ i hzt _ (nat_le_infty j))
      (J_contDiffAt A hε (H s) i hzt _ (nat_le_infty j)), add_apply]
  rw [heq, ← hΛ]
  exact (Λ.hasFDerivAt.comp_hasDerivAt t hH).const_add _

theorem hasDerivAt_F {ε : ℝ} (hε : 0 < ε) {φ : M → ℝ} (hφ : A.Smooth φ) {H H' : ℝ → C(M, ℝ)}
    {t : ℝ} (hH : HasDerivAt H (H' t) t) (i : A.ι) (z : R2) (n : ℕ) :
    HasDerivAt
      (fun t => A.wt i z * ∑ j ∈ Finset.range (n + 1), hs2 j (A.hat i (φ + A.J ε ⇑(H t))) z)
      (A.wt i z * ∑ j ∈ Finset.range (n + 1),
        2 * hsPair j (A.hat i (φ + A.J ε ⇑(H t))) (A.hat i (A.J ε ⇑(H' t))) z) t := by
  by_cases hz : z ∈ Katlas A i
  · apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro j _
    unfold hs2 hsPair
    rw [Finset.mul_sum]
    apply HasDerivAt.fun_sum
    intro wd _
    have := (hasDerivAt_D A hε hφ hH hz j (fun m => eb (wd m))).fun_pow 2
    convert this using 1
    norm_num
    ring
  · rw [wt_eq_zero A hz]
    simp only [zero_mul]
    exact hasDerivAt_const t 0

/-- The derivative of the `i`-th term of the energy. -/
theorem hasDerivAt_integral_i {ε : ℝ} (hε : 0 < ε) (φ : M → ℝ) (hφ : A.Smooth φ) (n : ℕ)
    (H H' : ℝ → C(M, ℝ)) (t₀ : ℝ) (U : Set ℝ) (hU : U ∈ 𝓝 t₀)
    (hH : ∀ t ∈ U, HasDerivAt H (H' t) t) (C : ℝ) (hb : ∀ t ∈ U, ‖H t‖ ≤ C ∧ ‖H' t‖ ≤ C)
    (i : A.ι) :
    HasDerivAt
      (fun t => ∫ z, A.wt i z * ∑ j ∈ Finset.range (n + 1), hs2 j (A.hat i (φ + A.J ε ⇑(H t))) z)
      (∫ z, A.wt i z * ∑ j ∈ Finset.range (n + 1),
        2 * hsPair j (A.hat i (φ + A.J ε ⇑(H t₀))) (A.hat i (A.J ε ⇑(H' t₀))) z) t₀ := by
  -- constants
  have hJ := fun j => J_deriv_le' A hε j
  choose CJ hCJ0 hCJ using hJ
  have hM : ∀ j : ℕ, ∃ Mj : ℝ, ∀ z ∈ Katlas A i, ‖iteratedFDeriv ℝ j (A.hat i φ) z‖ ≤ Mj :=
    fun j => (Katlas_compact A i).exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv (hφ i) (A.ch i).open_target
        (nat_le_infty j)).mono (Katlas_subset A i))
  choose Mφ hMφ using hM
  set K : ℝ := ∑ j ∈ Finset.range (n + 1),
    2 * ∑ _wd : Fin j → Fin 2, (Mφ j + CJ j * C) * (CJ j * C) with hK
  -- smoothness
  have hsm : ∀ t, A.Smooth (φ + A.J ε ⇑(H t)) := fun t =>
    smooth_add A hφ (J_smooth A hε _ (H t).continuous)
  have hsm' : ∀ t, A.Smooth (A.J ε ⇑(H' t)) := fun t => J_smooth A hε _ (H' t).continuous
  -- continuity of the integrands on the chart target
  have hGc : ∀ t, ContinuousOn
      (fun z => ∑ j ∈ Finset.range (n + 1), hs2 j (A.hat i (φ + A.J ε ⇑(H t))) z)
      (A.ch i).target := by
    intro t
    apply continuousOn_finsetSum
    intro j _
    apply continuousOn_finsetSum
    intro wd _
    exact (D_continuousOn A (hsm t) i j _).pow 2
  have hG'c : ∀ t, ContinuousOn
      (fun z => ∑ j ∈ Finset.range (n + 1),
        2 * hsPair j (A.hat i (φ + A.J ε ⇑(H t))) (A.hat i (A.J ε ⇑(H' t))) z)
      (A.ch i).target := by
    intro t
    apply continuousOn_finsetSum
    intro j _
    apply ContinuousOn.mul continuousOn_const
    apply continuousOn_finsetSum
    intro wd _
    exact (D_continuousOn A (hsm t) i j _).mul (D_continuousOn A (hsm' t) i j _)
  have hbound : ∀ᵐ z ∂(volume : Measure R2), ∀ t ∈ U,
      ‖A.wt i z * ∑ j ∈ Finset.range (n + 1),
        2 * hsPair j (A.hat i (φ + A.J ε ⇑(H t))) (A.hat i (A.J ε ⇑(H' t))) z‖ ≤
        ‖A.wt i z‖ * K := by
    refine Filter.Eventually.of_forall fun z t ht => ?_
    by_cases hz : z ∈ Katlas A i
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_two]
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      have hzt : z ∈ (A.ch i).target := Katlas_subset A i hz
      have hMz := hMφ j z hz
      obtain ⟨x, hx, rfl⟩ := hz
      apply abs_hsPair_le
      · rw [hat_add, iteratedFDeriv_add_apply (smooth_contDiffAt A hφ i hzt _ (nat_le_infty j))
          (J_contDiffAt A hε (H t) i hzt _ (nat_le_infty j))]
        exact (norm_add_le _ _).trans (add_le_add hMz ((hCJ j (H t) i x hx).trans
          (mul_le_mul_of_nonneg_left (hb t ht).1 (hCJ0 j))))
      · exact (hCJ j (H' t) i x hx).trans (mul_le_mul_of_nonneg_left (hb t ht).2 (hCJ0 j))
    · simp [wt_eq_zero A hz]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure R2))
    (bound := fun z => ‖A.wt i z‖ * K) hU
    (Filter.Eventually.of_forall fun t => (wt_mul_continuous A (hGc t)).aestronglyMeasurable)
    (wt_mul_integrable A (hGc t₀))
    (wt_mul_continuous A (hG'c t₀)).aestronglyMeasurable
    hbound
    ((wt_integrable A i).norm.mul_const K)
    (Filter.Eventually.of_forall fun z t ht => hasDerivAt_F A hε hφ (hH t ht) i z n)
  exact key.2

end En

/-- The derivative of the energy along a curve `φ + J ε (H t)`. -/
theorem hasDerivAt_energy_J {ε : ℝ} (hε : 0 < ε) (φ : M → ℝ) (hφ : A.Smooth φ) (n : ℕ)
    (H H' : ℝ → C(M, ℝ)) (t₀ : ℝ) (U : Set ℝ) (hU : U ∈ 𝓝 t₀)
    (hH : ∀ t ∈ U, HasDerivAt H (H' t) t) (C : ℝ) (hb : ∀ t ∈ U, ‖H t‖ ≤ C ∧ ‖H' t‖ ≤ C) :
    HasDerivAt (fun t => A.energy n (φ + A.J ε (H t)))
      (A.denergy n (φ + A.J ε (H t₀)) (A.J ε (H' t₀))) t₀ := by
  unfold Atlas.energy Atlas.denergy
  exact HasDerivAt.fun_sum fun i _ => En.hasDerivAt_integral_i A hε φ hφ n H H' t₀ U hU hH C hb i

end RF

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
