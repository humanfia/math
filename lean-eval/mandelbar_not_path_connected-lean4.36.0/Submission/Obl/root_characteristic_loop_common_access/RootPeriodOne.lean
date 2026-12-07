import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.EscapingUnion
import Submission.Obl.root_characteristic_loop_common_access.RotationCrossing


/-!
# Root rays have full-return period one

A ray landing at the parabolic point has some period `q` under the full return
(`root_landing_periodic`). Its tail lies in the repelling petal (flower), so the inverse chart
lifts it to a curve advancing by `q` over `q` units of potential time; near `z` the lift is
backward periodic because the iterated return is locally injective there. By
`curve_meets_translate` the lift meets a translate of itself by an integer `n ≡ 1 (mod q)`,
so the ray meets its own image under `F^n`; injectivity of the Böttcher coordinate then gives
`ξ ^ (1024 ^ n) = ξ`, and `gcd(n, q) = 1` gives `ξ ^ 1024 = ξ`.
-/

open Set Filter Topology Function Complex Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

lemma BoettcherData.iterate_externalRay {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (hb : BoettcherData c b) (ξ : Circle) (j : ℕ) (s : ℝ) :
    ((Tantibar c)^[10])^[j] (externalRay b ξ s) = externalRay b (ξ ^ (1024 ^ j)) (s + j) := by
  induction j generalizing ξ s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, hb.externalRay_return, ih]
    congr 1
    · rw [← pow_mul, pow_succ', mul_comm]
    · push_cast
      ring

lemma RepellingData.extension_add_nat' {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) (w : ℂ) (n : ℕ) :
    repellingExtension c ψ R (w + (n : ℂ)) =
      ((Tantibar c)^[10])^[n] (repellingExtension c ψ R w) := by
  rw [h.extension_add_nat, ← Function.iterate_mul]

/-- Chart preimages of a curve tending to the parabolic point go to infinity. -/
lemma RepellingData.lift_tendsto_cocompact {c z : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) (hf : (Tantibar c)^[10] z = z) {γ : ℝ → ℂ}
    (hγz : Tendsto γ atBot (𝓝 z)) {x : ℝ → ℂ}
    (hx : ∀ s, (x s).re < -R - 2 ∧ ψ (x s) = γ s) :
    Tendsto x atBot (cocompact ℂ) := by
  have hopen : IsOpen {w : ℂ | w.re < -R} := isOpen_lt continuous_re continuous_const
  refine tendsto_cocompact_of_tendsto_dist_comp_atTop (x := 0) ?_
  rw [Filter.tendsto_atTop]
  intro M
  by_contra hcon
  rw [not_eventually] at hcon
  rw [frequently_atBot] at hcon
  choose σ hσle hσM using fun n : ℕ => hcon (-(n : ℝ))
  have hbd : Bornology.IsBounded (closedBall (0 : ℂ) M) := isBounded_closedBall
  have hmem : ∀ n, x (σ n) ∈ closedBall (0 : ℂ) M := by
    intro n
    have := hσM n
    simp only [not_le, mem_closedBall] at this ⊢
    exact this.le
  obtain ⟨x0, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded hbd hmem
  have hσt : Tendsto (fun n => σ (φ n)) atTop atBot := by
    rw [tendsto_atBot]
    intro a
    obtain ⟨N, hN⟩ := exists_nat_gt (-a)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 := hσle (φ n)
    have h2 : (N : ℝ) ≤ φ n := by exact_mod_cast hn.trans (hφ.id_le n)
    linarith
  have hre : x0.re ≤ -R - 2 := by
    have hc : Tendsto (fun n => (x (σ (φ n))).re) atTop (𝓝 x0.re) :=
      (continuous_re.tendsto x0).comp hlim
    exact le_of_tendsto' hc (fun n => (hx _).1.le)
  have hx0R : x0.re < -R := by linarith
  have hψc : ContinuousAt ψ x0 :=
    (h.diff.differentiableAt (hopen.mem_nhds hx0R)).continuousAt
  have hψx0 : ψ x0 = z := by
    have h1 : Tendsto (fun n => ψ (x (σ (φ n)))) atTop (𝓝 (ψ x0)) := hψc.tendsto.comp hlim
    have h2 : Tendsto (fun n => ψ (x (σ (φ n)))) atTop (𝓝 z) := by
      simp only [fun n => (hx (σ (φ n))).2]
      exact hγz.comp hσt
    exact tendsto_nhds_unique h1 h2
  have hstep := h.extension_add_nat' x0 1
  rw [h.extension_eq hx0R, hψx0, h.extension_eq (by simp; linarith)] at hstep
  simp only [Function.iterate_one] at hstep
  rw [hf] at hstep
  have hinj := h.inj (show x0 + ((1 : ℕ) : ℂ) ∈ {w : ℂ | w.re < -R} by simp; linarith)
    (show x0 ∈ {w : ℂ | w.re < -R} from hx0R) (hstep.trans hψx0.symm)
  have := congrArg Complex.re hinj
  simp at this


/-- Every external angle landing at the parabolic point is fixed by the full return. -/
lemma BoettcherData.root_angle_return_fixed {c z : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    {b : OpenPartialHomeomorph ℂ ℂ} (h : RepellingData c ψ R) (hb : BoettcherData c b)
    (hl : UniformRadialLanding b.symm)
    (hψz : Tendsto ψ (cocompact ℂ ⊓ 𝓟 {w : ℂ | w.re < -R}) (𝓝 z))
    (hfl : FlowerData c z ψ (R + 2))
    (hf : (Tantibar c)^[5] z = z) (hd : deriv ((Tantibar c)^[10]) z = 1)
    {ξ : Circle} (hξ : externalLanding b.symm ξ = z) : ξ ^ 1024 = ξ := by
  obtain ⟨q, hq, hqξ⟩ := hb.root_landing_periodic hl hf (by rw [hd]; exact one_ne_zero) hξ
  set F := (Tantibar c)^[10] with hFdef
  have hFz : F z = z := by
    rw [hFdef, show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hf, hf]
  set γ : ℝ → ℂ := externalRay b ξ with hγdef
  have hγc : Continuous γ := hb.externalRay_continuous ξ
  have hγz : Tendsto γ atBot (𝓝 z) := by
    have := hb.externalRay_tendsto hl ξ
    rwa [hξ] at this
  have hγK : ∀ s, γ s ∉ filledSet c := hb.externalRay_escaping ξ
  have hγq : ∀ s, F^[q] (γ s) = γ (s + q) := by
    intro s
    rw [hb.iterate_externalRay, hqξ]
  -- local injectivity of the iterated return at the parabolic point
  obtain ⟨Nz, hNz, hinj⟩ : ∃ N ∈ 𝓝 z, InjOn (F^[q]) N := by
    have hF : Differentiable ℂ F :=
      parabolic_characteristic_component_properties.differentiable_returnMap c
    have hFqd : Differentiable ℂ (F^[q]) := hF.iterate q
    have hder : HasDerivAt (F^[q]) 1 z := by
      have h1 : HasDerivAt F 1 z := by
        rw [← hd]
        exact (hF z).hasDerivAt
      simpa using HasDerivAt.iterate (x := z) h1 hFz q
    have hA : AnalyticAt ℂ (F^[q]) z := hFqd.analyticAt z
    have hd1 : deriv (F^[q]) z ≠ 0 := by
      rw [hder.deriv]
      exact one_ne_zero
    have hev := hA.hasStrictDerivAt.eventually_left_inverse hd1
    refine ⟨_, hev, ?_⟩
    intro a ha a' ha' he
    have h1 : _ = a := ha
    have h2 : _ = a' := ha'
    rw [← h1, ← h2]
    simp only [he]
  -- the flower lifts the ray tail into the deep half-plane
  obtain ⟨rf, hrf, hflower⟩ := hfl
  have hlift : ∀ s, dist (γ s) z < rf →
      (h.chart.symm (γ s)).re < -R - 2 ∧ ψ (h.chart.symm (γ s)) = γ s := by
    intro s hs
    obtain ⟨y, hy, hψy⟩ := hflower (γ s) (hγK s) hs
    have hyR : y.re < -R := by linarith
    have hy' : h.chart.symm (γ s) = y := by rw [← hψy, h.chart_symm_apply hyR]
    rw [hy']
    exact ⟨by linarith, hψy⟩
  obtain ⟨s1, hs1⟩ := eventually_atBot.mp (hγz.eventually (ball_mem_nhds z hrf))
  let x : ℝ → ℂ := fun s => h.chart.symm (γ (min s s1))
  have hxs : ∀ s, (x s).re < -R - 2 ∧ ψ (x s) = γ (min s s1) := fun s =>
    hlift _ (hs1 _ (min_le_right _ _))
  have hxc : Continuous x := by
    have hg : Continuous fun s => γ (min s s1) := hγc.comp (continuous_id.min continuous_const)
    refine h.chart.continuousOn_symm.comp_continuous hg (fun s => ?_)
    obtain ⟨y, hy, hψy⟩ := hflower (γ (min s s1)) (hγK _) (hs1 _ (min_le_right _ _))
    exact ⟨y, by simp only [mem_setOf_eq]; linarith, hψy⟩
  have hγ'z : Tendsto (fun s => γ (min s s1)) atBot (𝓝 z) := by
    refine hγz.congr' ?_
    filter_upwards [eventually_le_atBot s1] with s hs
    rw [min_eq_left hs]
  have hxinf : Tendsto x atBot (cocompact ℂ) := h.lift_tendsto_cocompact hFz hγ'z hxs
  -- the lifted tail is backward periodic
  have hback : ∀ᶠ s in atBot, x (s - q) = x s - q := by
    have hA : ∀ᶠ s in atBot, ψ (x s - q) ∈ Nz := by
      have ht : Tendsto (fun s => x s - (q : ℂ)) atBot (cocompact ℂ ⊓ 𝓟 {w : ℂ | w.re < -R}) := by
        refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr (Eventually.of_forall fun s => ?_)⟩
        · refine tendsto_cocompact_of_tendsto_dist_comp_atTop (x := (0 : ℂ)) ?_
          have h1 : Tendsto (fun s => dist (x s) 0 + (-(q : ℝ))) atBot atTop :=
            tendsto_atTop_add_const_right _ _
              ((tendsto_dist_right_cocompact_atTop (0 : ℂ)).comp hxinf)
          refine tendsto_atTop_mono (fun s => ?_) h1
          simp only [dist_zero_right]
          have := norm_sub_norm_le (x s) (q : ℂ)
          simp only [Complex.norm_natCast] at this
          linarith
        · simp only [mem_setOf_eq, sub_re, natCast_re]
          have := (hxs s).1
          have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
          linarith
      exact (hψz.comp ht) hNz
    have hB : ∀ᶠ s in atBot, γ (s - q) ∈ Nz :=
      (hγz.comp (tendsto_atBot_add_const_right _ (-(q : ℝ)) tendsto_id)) hNz
    filter_upwards [hA, hB, eventually_le_atBot s1] with s hsA hsB hss1
    have hxsR : (x s).re < -R := by linarith [(hxs s).1]
    have hxqR : (x s - q).re < -R := by
      simp only [sub_re, natCast_re]
      have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      linarith
    have e1 : F^[q] (ψ (x s - q)) = γ s := by
      have := h.extension_add_nat' (x s - q) q
      rw [sub_add_cancel, h.extension_eq hxsR, (hxs s).2, min_eq_left hss1,
        h.extension_eq hxqR] at this
      exact this.symm
    have e2 : F^[q] (γ (s - q)) = γ s := by
      rw [hγq]
      congr 1
      ring
    have e3 : ψ (x s - q) = γ (s - q) := hinj hsA hsB (e1.trans e2.symm)
    show h.chart.symm (γ (min (s - q) s1)) = x s - q
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    rw [min_eq_left (by linarith : s - q ≤ s1), ← e3, h.chart_symm_apply hxqR]
  obtain ⟨s3, hs3⟩ := eventually_atBot.mp hback
  set s4 := min s3 s1 with hs4def
  let η : ℝ → ℂ := fun t => x (s4 - q + q * t)
  have hη1 : η 1 = η 0 + q := by
    simp only [η, mul_one, mul_zero, add_zero]
    rw [show s4 - q + q = s4 by ring, hs3 s4 (min_le_left _ _)]
    ring
  obtain ⟨t1, ht1, t2, ht2, k, hk⟩ :=
    curve_meets_translate (η := η)
      (hxc.comp (by fun_prop : Continuous fun t : ℝ => s4 - q + q * t)) hq hη1
  set u := s4 - q + q * t1 with hudef
  set v := s4 - q + q * t2 with hvdef
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hu1 : u ≤ s1 := by
    have : q * t1 ≤ q := by nlinarith [ht1.2]
    linarith [min_le_right s3 s1]
  have hv1 : v ≤ s1 := by
    have : q * t2 ≤ q := by nlinarith [ht2.2]
    linarith [min_le_right s3 s1]
  have hxu : ψ (x u) = γ u := by rw [(hxs u).2, min_eq_left hu1]
  have hxv : ψ (x v) = γ v := by rw [(hxs v).2, min_eq_left hv1]
  have hkey : x u = x v + ((1 + k * q : ℤ) : ℂ) := by
    change η t1 = η t2 + ((1 + k * q : ℤ) : ℂ)
    rw [hk]
    push_cast
    ring
  -- the full-return period divides the translation
  set T : Circle → Circle := fun θ => θ ^ 1024 with hTdef
  have hper_of : ∀ (m : ℕ) (u' v' : ℝ), u' ≤ s1 → v' ≤ s1 →
      x u' = x v' + (m : ℂ) → IsPeriodicPt T m ξ := by
    intro m u' v' hu' hv' he
    have hxu' : (x u').re < -R := by linarith [(hxs u').1]
    have hxv' : (x v').re < -R := by linarith [(hxs v').1]
    have hstep := h.extension_add_nat' (x v') m
    rw [← he, h.extension_eq hxu', h.extension_eq hxv', (hxs u').2, (hxs v').2,
      min_eq_left hu', min_eq_left hv', hb.iterate_externalRay] at hstep
    have hang := hb.inverse_radial_angle (rayRadius_gt_one _) (rayRadius_gt_one _) hstep
    change T^[m] ξ = ξ
    rw [iterate_circle_return]
    exact hang.symm
  have hcop : Nat.gcd (Int.natAbs (1 + k * q)) q = 1 := by
    have : IsCoprime (1 + k * (q : ℤ)) (q : ℤ) := ⟨1, -k, by ring⟩
    have h2 := Int.isCoprime_iff_gcd_eq_one.mp this
    simpa [Int.gcd] using h2
  have hTm : IsPeriodicPt T (Int.natAbs (1 + k * q)) ξ := by
    rcases le_or_gt 0 (1 + k * (q : ℤ)) with hn | hn
    · apply hper_of _ u v hu1 hv1
      have hc : ((Int.natAbs (1 + k * q) : ℕ) : ℂ) = ((1 + k * q : ℤ) : ℂ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn]
      rw [hkey, hc]
    · apply hper_of _ v u hv1 hu1
      have hc : ((Int.natAbs (1 + k * q) : ℕ) : ℂ) = -((1 + k * q : ℤ) : ℂ) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hn.le, Int.cast_neg]
      rw [hkey, hc]
      ring
  have hTq : IsPeriodicPt T q ξ := by
    change T^[q] ξ = ξ
    rw [iterate_circle_return]
    exact hqξ
  have h1 := hTm.gcd hTq
  rw [hcop] at h1
  exact h1

end Submission.Obl.root_characteristic_loop_common_access
