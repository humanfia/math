import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.characteristic_basin_antiquadratic_cover.Exhaustion
import Submission.Obl.characteristic_basin_antiquadratic_cover.Fourth
import Submission.Obl.parabolic_basin_jordan_boundary.OrbitCompactness
import Submission.Obl.parabolic_basin_jordan_boundary.FilledJulia
import Submission.Obl.parabolic_basin_covering_of_jordan.PeriodicJets

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.root_characteristic_loop_common_access

/-- Near an attracting fixed point a differentiable map contracts a closed ball. -/
lemma exists_contracting_ball {G : ℂ → ℂ} {p : ℂ} (hG : DifferentiableAt ℂ G p) (hp : G p = p)
    (hl : ‖deriv G p‖ < 1) :
    ∃ r > (0 : ℝ), ∃ μ : ℝ, μ < 1 ∧ 0 ≤ μ ∧
      ∀ v ∈ closedBall p r, ‖G v - p‖ ≤ μ * ‖v - p‖ := by
  set μ := (1 + ‖deriv G p‖) / 2 with hμdef
  have hμ1 : μ < 1 := by rw [hμdef]; linarith
  have hε : 0 < μ - ‖deriv G p‖ := by rw [hμdef]; linarith
  have hd := hG.hasDerivAt
  rw [hasDerivAt_iff_isLittleO] at hd
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hd.def hε)
  refine ⟨r / 2, by positivity, μ, hμ1, by positivity, fun v hv => ?_⟩
  have hvr : v ∈ ball p r := closedBall_subset_ball (by linarith) hv
  have h1 := hball v hvr
  rw [hp] at h1
  have h2 : ‖(v - p) • deriv G p‖ ≤ ‖deriv G p‖ * ‖v - p‖ := by
    rw [norm_smul, mul_comm]
  calc ‖G v - p‖ = ‖(G v - p - (v - p) • deriv G p) + (v - p) • deriv G p‖ := by
        congr 1; ring
    _ ≤ ‖G v - p - (v - p) • deriv G p‖ + ‖(v - p) • deriv G p‖ := norm_add_le _ _
    _ ≤ (μ - ‖deriv G p‖) * ‖v - p‖ + ‖deriv G p‖ * ‖v - p‖ := add_le_add h1 h2
    _ = μ * ‖v - p‖ := by ring


open characteristic_basin_antiquadratic_cover in
/-- An attracting fixed point of an even iterate whose basin carries no critical point is
impossible: on the simply connected immediate basin the iterate is a covering, hence a
bijection, and its inverse would expand at the fixed point against Cauchy's estimate. -/
theorem no_attracting_of_basin_noncritical {c : ℂ} {N : ℕ} {p : ℂ}
    (hp : (Tantibar c)^[2 * N] p = p) (hl : ‖deriv ((Tantibar c)^[2 * N]) p‖ < 1)
    (hcrit : ∀ w, Tendsto (fun n => ((Tantibar c)^[2 * N])^[n] w) atTop (𝓝 p) →
      deriv ((Tantibar c)^[2 * N]) w ≠ 0)
    (hbdd : ∃ R : ℝ, ∀ w, Tendsto (fun n => ((Tantibar c)^[2 * N])^[n] w) atTop (𝓝 p) →
      ‖w‖ ≤ R) : False := by
  set G := (Tantibar c)^[2 * N] with hGdef
  set P := parabolic_basin_jordan_boundary.evenPolynomial c N
  have hGP : G = fun w => P.eval w := by
    funext w; exact (parabolic_basin_jordan_boundary.eval_evenPolynomial c N w).symm
  have hGd : Differentiable ℂ G := by rw [hGP]; exact P.differentiable
  have hGc : Continuous G := hGd.continuous
  obtain ⟨r, hr, μ, hμ1, hμ0, hcon⟩ := exists_contracting_ball (hGd p) hp hl
  -- the basin
  set B : Set ℂ := {w | Tendsto (fun n => G^[n] w) atTop (𝓝 p)} with hBdef
  have hballB : closedBall p r ⊆ B := by
    intro v hv
    have hit : ∀ n : ℕ, G^[n] v ∈ closedBall p r ∧ ‖G^[n] v - p‖ ≤ μ ^ n * ‖v - p‖ := by
      intro n
      induction n with
      | zero => simpa using hv
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have h1 := hcon _ ih.1
        refine ⟨?_, ?_⟩
        · rw [mem_closedBall, dist_eq_norm]
          calc ‖G (G^[n] v) - p‖ ≤ μ * ‖G^[n] v - p‖ := h1
            _ ≤ 1 * r := by
              apply mul_le_mul hμ1.le _ (norm_nonneg _) zero_le_one
              simpa [mem_closedBall, dist_eq_norm] using ih.1
            _ = r := one_mul r
        · calc ‖G (G^[n] v) - p‖ ≤ μ * ‖G^[n] v - p‖ := h1
            _ ≤ μ * (μ ^ n * ‖v - p‖) := mul_le_mul_of_nonneg_left ih.2 hμ0
            _ = μ ^ (n + 1) * ‖v - p‖ := by ring
    rw [hBdef, mem_ofPred_eq, tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => (hit n).2)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1).mul_const ‖v - p‖
  have hpB : p ∈ B := hballB (mem_closedBall_self hr.le)
  have hBback : ∀ w k, G^[k] w ∈ B → w ∈ B := by
    intro w k hw
    rw [hBdef, mem_ofPred_eq] at hw ⊢
    rw [← tendsto_add_atTop_iff_nat k]
    refine hw.congr fun n => ?_
    rw [Function.iterate_add_apply]
  have hBo : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    obtain ⟨k, hk⟩ := (hw.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))).exists
    have hcont : Continuous (G^[k]) := hGc.iterate k
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hk)] with v hv
    exact hBback v k (hballB (ball_subset_closedBall hv))
  have hGB : MapsTo G B B := by
    intro w hw
    rw [hBdef, mem_ofPred_eq] at hw ⊢
    have := hw.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, Function.iterate_add_apply, Function.iterate_one]
  -- the immediate basin
  set U := connectedComponentIn B p with hUdef
  have hpU : p ∈ U := mem_connectedComponentIn hpB
  have hUo : IsOpen U := hBo.connectedComponentIn
  have hUB : U ⊆ B := connectedComponentIn_subset B p
  have hUc : IsConnected U := ⟨⟨p, hpU⟩, isPreconnected_connectedComponentIn⟩
  have hGU : MapsTo G U U := by
    intro w hw
    have himg : G '' U ⊆ U := by
      apply (isPreconnected_connectedComponentIn.image G hGc.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem G hpU |> fun h => by rw [hp] at h; exact h)
      exact (image_mono hUB).trans (image_subset_iff.mpr hGB)
    exact himg (mem_image_of_mem G hw)
  -- simple connectivity by exhaustion with preimages of the contracted ball
  set W : ℕ → Set ℂ := fun k => connectedComponentIn ((G^[k]) ⁻¹' ball p r) p with hWdef
  have hGball : MapsTo G (ball p r) (ball p r) := by
    intro v hv
    rw [mem_ball, dist_eq_norm]
    calc ‖G v - p‖ ≤ μ * ‖v - p‖ := hcon v (ball_subset_closedBall hv)
      _ ≤ ‖v - p‖ := by
        have := norm_nonneg (v - p)
        nlinarith
      _ < r := by simpa [mem_ball, dist_eq_norm] using hv
  have hpre_mono : Monotone fun k => (G^[k]) ⁻¹' ball p r := by
    apply monotone_nat_of_le_succ
    intro k v hv
    change G^[k + 1] v ∈ ball p r
    rw [Function.iterate_succ_apply']
    exact hGball hv
  have hpW : ∀ k, p ∈ (G^[k]) ⁻¹' ball p r := by
    intro k
    change G^[k] p ∈ ball p r
    rw [Function.iterate_fixed hp]
    exact mem_ball_self hr
  have hWmono : Monotone W := fun _ _ h => connectedComponentIn_mono p (hpre_mono h)
  have hWo : ∀ k, IsOpen (W k) := fun k =>
    (isOpen_ball.preimage (hGc.iterate k)).connectedComponentIn
  have hWU : ∀ k, W k ⊆ U := by
    intro k
    apply (isPreconnected_connectedComponentIn).subset_connectedComponentIn
      (mem_connectedComponentIn (hpW k))
    intro v hv
    have hv' : v ∈ (G^[k]) ⁻¹' ball p r := connectedComponentIn_subset _ p hv
    exact hBback v k (hballB (ball_subset_closedBall hv'))
  have hWsc : ∀ k, IsSimplyConnected (W k) := by
    intro k
    have hiter : G^[k] = (Tantibar c)^[2 * N * k] :=
      (Function.iterate_mul (Tantibar c) (2 * N) k).symm
    simp only [hWdef, hiter]
    have hballsc : IsSimplyConnected (ball p r) := by
      have : ContractibleSpace (ball p r) :=
        (convex_ball p r).contractibleSpace ⟨p, mem_ball_self hr⟩
      exact (inferInstance : SimplyConnectedSpace (ball p r))
    apply simplyConnected_iterated_preimage_component isOpen_ball hballsc ?_ _ p
    · rw [← hiter]; exact hpW k
    · intro h
      have : (p + (r + r : ℝ)) ∈ ball p r := h ▸ mem_univ _
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)] at this
      linarith
  have hUcover : U ⊆ ⋃ k, W k := by
    intro w hw
    obtain ⟨γ, hγ⟩ := (hUo.isConnected_iff_isPathConnected.mp hUc).joinedIn p hpU w hw
    obtain ⟨k, hk⟩ := (isCompact_range γ.continuous).elim_directed_cover
      (fun k => (G^[k]) ⁻¹' ball p r) (fun k => isOpen_ball.preimage (hGc.iterate k))
      (by
        rintro _ ⟨t, rfl⟩
        have htB : γ t ∈ B := hUB (hγ t)
        obtain ⟨k, hk⟩ := (htB.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))).exists
        exact mem_iUnion.mpr ⟨k, hk⟩)
      hpre_mono.directed_le
    have hrange : range γ ⊆ W k :=
      (isPreconnected_range γ.continuous).subset_connectedComponentIn
        ⟨0, by simp⟩ hk
    exact mem_iUnion.mpr ⟨k, hrange ⟨1, by simp⟩⟩
  have hUsc : IsSimplyConnected U :=
    simplyConnected_of_open_exhaustion (hUo.isConnected_iff_isPathConnected.mp hUc) hWo
      hWmono hWsc hWU hUcover
  -- the iterate is a covering of the immediate basin, hence a bijection
  have hN : N ≠ 0 := by
    rintro rfl
    simp only [mul_zero, Function.iterate_zero, hGdef] at hl
    rw [deriv_id, norm_one] at hl
    exact lt_irrefl _ hl
  have hderU : ∀ w ∈ U, deriv G w ≠ 0 := fun w hw => hcrit w (hUB hw)
  have hPne : ∀ y : ℂ, P ≠ Polynomial.C y := by
    intro y hPy
    have hconst : G = fun _ => y := by rw [hGP, hPy]; funext w; simp
    have := hderU p hpU
    rw [hconst, deriv_const] at this
    exact this rfl
  have hfin : ∀ y : ℂ, (G ⁻¹' {y}).Finite := by
    intro y
    rw [hGP, Polynomial.preimage_eval_singleton (hPne y)]
    exact Polynomial.rootSet_finite _ _
  have hclosed : IsClosedMap G := by rw [hGP]; exact P.isClosedMap_eval
  have hloc : IsLocalHomeomorphOn G U := by
    intro w hw
    have ha : AnalyticAt ℂ G w := by rw [hGP]; exact (P.differentiable).analyticAt w
    exact ⟨_, (ha.hasStrictDerivAt.hasStrictFDerivAt_equiv
      (hderU w hw)).mem_toOpenPartialHomeomorph_source, by simp⟩
  have hback : G ⁻¹' U ⊆ B := fun w hw => hBback w 1 (by simpa using hUB hw)
  have hcov : IsCoveringMap (fun w : U => (⟨G w, hGU w.property⟩ : U)) :=
    covering_component_to_set hBo hpB hUo hGc hclosed hfin hback hGU hloc
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hUc
  let : SimplyConnectedSpace U := hUsc
  let : LocallyPathConnectedSpace U := hUo.locallyPathConnectedSpace
  have hbij := covering_bijective_of_simplyConnected hcov
  let φ : U ≃ₜ U := (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen hcov.continuous
    hcov.isLocalHomeomorph.isOpenMap
  -- the inverse branch
  classical
  let h : ℂ → ℂ := fun v => if hv : v ∈ U then (φ.symm ⟨v, hv⟩ : ℂ) else v
  have hhU : ∀ v ∈ U, h v ∈ U := by
    intro v hv
    simp only [h, dif_pos hv]
    exact (φ.symm ⟨v, hv⟩).property
  have hGh : ∀ v ∈ U, G (h v) = v := by
    intro v hv
    simp only [h, dif_pos hv]
    have := congrArg Subtype.val (φ.apply_symm_apply ⟨v, hv⟩)
    exact this
  have hhp : h p = p := by
    have h1 := hGh p hpU
    have h2 : (⟨h p, hhU p hpU⟩ : U) = ⟨p, hpU⟩ := by
      apply hbij.1
      apply Subtype.ext
      change G (h p) = G p
      rw [h1, hp]
    exact congrArg Subtype.val h2
  have hhcont : ∀ v ∈ U, ContinuousAt h v := by
    intro v hv
    have hc : ContinuousOn h U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : U.domRestrict h = Subtype.val ∘ φ.symm := by
        funext ⟨v, hv⟩
        change h v = _
        simp only [h, Function.comp_apply]
        rw [dif_pos hv]
      rw [this]
      exact continuous_subtype_val.comp φ.symm.continuous
    exact hc.continuousAt (hUo.mem_nhds hv)
  have hhd : ∀ v ∈ U, HasDerivAt h (deriv G (h v))⁻¹ v := by
    intro v hv
    apply HasDerivAt.of_local_left_inverse (hhcont v hv)
      ((hGd (h v)).hasDerivAt) (hderU _ (hhU v hv))
    filter_upwards [hUo.mem_nhds hv] with y hy
    exact hGh y hy
  -- iterates of the inverse branch
  have hiterU : ∀ n : ℕ, ∀ v ∈ U, h^[n] v ∈ U := by
    intro n
    induction n with
    | zero => intro v hv; simpa using hv
    | succ n ih =>
      intro v hv
      rw [Function.iterate_succ_apply']
      exact hhU _ (ih v hv)
  have hiterD : ∀ n : ℕ, DifferentiableOn ℂ (h^[n]) U := by
    intro n
    induction n with
    | zero => exact differentiableOn_id
    | succ n ih =>
      rw [Function.iterate_succ']
      intro v hv
      have h1 := (hhd _ (hiterU n v hv)).differentiableAt
      exact (h1.comp v ((ih v hv).differentiableAt (hUo.mem_nhds hv))).differentiableWithinAt
  obtain ⟨R, hR⟩ := hbdd
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hUo p hpU
  set ρ' := ρ / 2
  have hρ' : 0 < ρ' := by positivity
  have hcl : closedBall p ρ' ⊆ U := (closedBall_subset_ball (half_lt_self hρ)).trans hρU
  have hl0 : deriv G p ≠ 0 := hderU p hpU
  have hcauchy : ∀ n : ℕ, ‖(deriv G p)⁻¹‖ ^ n ≤ (R + ‖p‖) / ρ' := by
    intro n
    have hdn : HasDerivAt (h^[n]) ((deriv G p)⁻¹ ^ n) p := by
      have := (hhd p hpU)
      rw [hhp] at this
      exact this.iterate p hhp n
    have hdc : DiffContOnCl ℂ (fun v => h^[n] v - p) (ball p ρ') := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball p hρ'.ne']
      exact ((hiterD n).mono hcl).sub_const p
    have hb : ∀ v ∈ sphere p ρ', ‖h^[n] v - p‖ ≤ R + ‖p‖ := by
      intro v hv
      have hvU : v ∈ U := hcl (sphere_subset_closedBall hv)
      have h1 : ‖h^[n] v‖ ≤ R := hR _ (hUB (hiterU n v hvU))
      calc ‖h^[n] v - p‖ ≤ ‖h^[n] v‖ + ‖p‖ := norm_sub_le _ _
        _ ≤ R + ‖p‖ := add_le_add_left h1 _
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ' hdc hb
    have hderiv : deriv (fun v => h^[n] v - p) p = (deriv G p)⁻¹ ^ n := by
      rw [deriv_sub_const]
      exact hdn.deriv
    rw [hderiv, norm_pow] at this
    exact this
  have hgt : 1 < ‖(deriv G p)⁻¹‖ := by
    rw [norm_inv]
    exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hl0, hl⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((R + ‖p‖) / ρ') hgt
  exact absurd (hcauchy n) (not_le.mpr hn)


/-- Orbits converging somewhere are bounded, so the basin lies in the escape disc. -/
lemma norm_le_of_iterate_tendsto {c p w : ℂ} {N : ℕ} (hN : N ≠ 0)
    (hw : Tendsto (fun n => ((Tantibar c)^[2 * N])^[n] w) atTop (𝓝 p)) :
    ‖w‖ ≤ ‖c‖ + 2 := by
  by_contra hlt
  push Not at hlt
  have hesc : ∀ n : ℕ, ‖w‖ + (2 * N * n : ℕ) ≤ ‖((Tantibar c)^[2 * N])^[n] w‖ := by
    intro n
    rw [← Function.iterate_mul]
    exact parabolic_characteristic_component_properties.linear_escape hlt.le _
  obtain ⟨n0, hn0⟩ := (hw.eventually (Metric.ball_mem_nhds p one_pos)).exists_forall_of_atTop
  obtain ⟨n, hn⟩ := exists_nat_gt (‖p‖ + 1)
  set m := max n0 n
  have h1 : ‖((Tantibar c)^[2 * N])^[m] w - p‖ < 1 := by
    have := hn0 m (le_max_left _ _)
    simpa only [mem_ball, dist_eq_norm] using this
  have h2 := hesc m
  have h3 : ‖((Tantibar c)^[2 * N])^[m] w‖ < ‖p‖ + 1 := by
    have := norm_sub_norm_le (((Tantibar c)^[2 * N])^[m] w) p
    linarith
  have h4 : (n : ℝ) ≤ (2 * N * m : ℕ) := by
    have : n ≤ 2 * N * m := by
      have hm : n ≤ m := le_max_right _ _
      have : 1 ≤ 2 * N := by omega
      calc n ≤ m := hm
        _ = 1 * m := (one_mul m).symm
        _ ≤ 2 * N * m := Nat.mul_le_mul_right m this
    exact_mod_cast this
  have h5 := norm_nonneg w
  linarith


/-- A point of exact period five returns to itself exactly at multiples of five. -/
lemma iterate_eq_self_iff_five_dvd {c z : ℂ} (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z) (m : ℕ) :
    (Tantibar c)^[m] z = z ↔ 5 ∣ m := by
  have hP : Function.IsPeriodicPt (Tantibar c) 5 z := hfix
  constructor
  · intro hm
    have hmod : (Tantibar c)^[m % 5] z = z := by
      rw [hP.iterate_mod_apply]; exact hm
    by_contra hnd
    exact hper (m % 5) (Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h)))
      (Nat.mod_lt m (by norm_num)) hmod
  · rintro ⟨k, rfl⟩
    exact (hP.mul_const k).eq

/-- No critical point of an even iterate is attracted to an attracting fixed point of it. -/
lemma basin_noncritical {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {N : ℕ} {p : ℂ} (hp : (Tantibar c)^[2 * N] p = p)
    (hl : ‖deriv ((Tantibar c)^[2 * N]) p‖ < 1) (w : ℂ)
    (hw : Tendsto (fun n => ((Tantibar c)^[2 * N])^[n] w) atTop (𝓝 p)) :
    deriv ((Tantibar c)^[2 * N]) w ≠ 0 := by
  intro hder
  have hN : N ≠ 0 := by
    rintro rfl
    simp only [mul_zero, Function.iterate_zero] at hl
    rw [deriv_id, norm_one] at hl
    exact lt_irrefl _ hl
  obtain ⟨i, hi, hi0⟩ := parabolic_basin_jordan_boundary.critical_even_iterate_hits_zero hder
  -- the orbit of `w` is a tail of the critical orbit
  have htail : ∀ n : ℕ, ((Tantibar c)^[2 * N])^[n + 1] w =
      (Tantibar c)^[2 * N * (n + 1) - i - 1] c := by
    intro n
    have hle : i + 1 ≤ 2 * N * (n + 1) := by
      have : 2 * N ≤ 2 * N * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      omega
    rw [← Function.iterate_mul]
    have h1 : 2 * N * (n + 1) = (2 * N * (n + 1) - i - 1) + 1 + i := by omega
    rw [h1, Function.iterate_add_apply, hi0, Function.iterate_add_apply]
    simp [Tantibar]
  have hcl : p ∈ closure (parabolic_basin_jordan_boundary.criticalTail c) := by
    apply mem_closure_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr hw)
    exact Eventually.of_forall fun n => ⟨_, (htail n).symm⟩
  rw [parabolic_basin_jordan_boundary.closure_criticalTail ht] at hcl
  rcases hcl with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · -- `p` on the critical tail makes the critical orbit periodic
    have h1 : (Tantibar c)^[2 * N + j + 1] 0 = (Tantibar c)^[j + 1] 0 := by
      have he : ∀ k : ℕ, (Tantibar c)^[k + 1] 0 = (Tantibar c)^[k] c := by
        intro k
        rw [Function.iterate_succ_apply]
        simp [Tantibar]
      rw [he, he, Function.iterate_add_apply]
      exact hp
    have := hinj h1
    omega
  · -- `p` on the parabolic cycle has multiplier one
    have hp' : (Tantibar c)^[2 * N] ((Tantibar c)^[j.val] z) = (Tantibar c)^[j.val] z := hp
    have hz5 : (Tantibar c)^[5 - j.val] ((Tantibar c)^[j.val] z) = z := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel j.isLt.le, hfix]
    have hz2N : (Tantibar c)^[2 * N] z = z := by
      calc (Tantibar c)^[2 * N] z
          = (Tantibar c)^[2 * N] ((Tantibar c)^[5 - j.val] ((Tantibar c)^[j.val] z)) := by
            rw [hz5]
        _ = (Tantibar c)^[5 - j.val] ((Tantibar c)^[2 * N] ((Tantibar c)^[j.val] z)) := by
            simp only [← Function.iterate_add_apply]
            congr 1
            omega
        _ = (Tantibar c)^[5 - j.val] ((Tantibar c)^[j.val] z) := by rw [hp']
        _ = z := hz5
    have h5d : 5 ∣ 2 * N := (iterate_eq_self_iff_five_dvd hfix hper _).mp hz2N
    obtain ⟨q, hq⟩ : 5 ∣ N := (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) h5d)
    have hqpos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · exact absurd (by rw [hq, h]) hN
      · exact h
    have hcyc := (parabolic_basin_covering_of_jordan.cycle_simple_parabolic hfix hd hd2
      j.val q hqpos).2.1
    have hiter : (parabolic_characteristic_component_properties.returnMap c)^[q] =
        (Tantibar c)^[2 * N] := by
      rw [parabolic_characteristic_component_properties.returnMap_iterate, hq]
      ring_nf
    rw [hiter] at hcyc
    rw [hcyc, norm_one] at hl
    exact lt_irrefl _ hl

/-- **No attracting periodic points.** Under the frozen parabolic hypotheses no even
iterate of the map has an attracting fixed point. -/
theorem no_attracting_even_periodic {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {N : ℕ} {p : ℂ} (hp : (Tantibar c)^[2 * N] p = p)
    (hl : ‖deriv ((Tantibar c)^[2 * N]) p‖ < 1) : False := by
  have hN : N ≠ 0 := by
    rintro rfl
    simp only [mul_zero, Function.iterate_zero] at hl
    rw [deriv_id, norm_one] at hl
    exact lt_irrefl _ hl
  exact no_attracting_of_basin_noncritical hp hl
    (basin_noncritical hinj hfix hper hd hd2 ht hp hl)
    ⟨‖c‖ + 2, fun w hw => norm_le_of_iterate_tendsto hN hw⟩

end Submission.Obl.root_characteristic_loop_common_access
