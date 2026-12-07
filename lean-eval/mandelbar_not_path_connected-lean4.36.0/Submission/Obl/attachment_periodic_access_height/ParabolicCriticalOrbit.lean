import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.ParabolicCritical
import Submission.Obl.attachment_periodic_access_height.CycleMultiplier
import Submission.Obl.normalized_fatou_coordinates_five.Main

/-!
# The critical orbit at a simple parabolic cycle of period five

Let `z` be fixed by `f_c^5` with `F = f_c^10` satisfying `F'(z) = 1` and `F''(z) ≠ 0`. The abstract
Fatou coordinate of `normalized_fatou_coordinates_five` (which uses neither the injectivity of the
critical orbit nor its convergence) gives an attracting petal with an inverse Fatou coordinate
(`exists_attracting_petal`). Fatou's theorem (`exists_critical_point_in_basin`) then puts a
critical point of `F` in the interior of the basin of `z`, so the critical orbit of `f_c`
converges to the cycle of `z`, and, since `z` is not interior to its basin, it is infinite
(`parabolic_critical_orbit`):

* the critical orbit `n ↦ f_c^n(0)` is injective;
* `f_c^{5n}(c) → f_c^k(z)` for some `k ≤ 10`.
-/

open Complex Filter Topology Set Function Metric Polynomial
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis
open Submission.Obl.normalized_fatou_coordinates_five (kap kapInv exists_Q deriv_iterate_ten
  deriv_deriv_iterate_ten taylor_bound G0_approx k_re G0_diff fatou_abstract kapInv_kap kap_kapInv
  kapInv_ne kap_self continuousOn_kap tendsto_kapInv differentiableAt_kapInv kapInv_injOn
  iterate_ten_eq)

namespace Submission.Obl.attachment_periodic_access_height

/-- An attracting petal of a simple parabolic point of `f_c^5`, with an inverse Fatou coordinate
for `f_c^10`. -/
theorem exists_attracting_petal {c z : ℂ} (h5 : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1) (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0) :
    ∃ (V : Set ℂ) (χ : ℂ → ℂ) (R : ℝ), IsOpen V ∧ V ⊆ basinOf ((Tantibar c)^[10]) z ∧
      (∀ ξ : ℂ, R < ξ.re → χ ξ ∈ V) ∧ DifferentiableOn ℂ χ {ξ : ℂ | R < ξ.re} ∧
      InjOn χ {ξ : ℂ | R < ξ.re} ∧
      ∀ ξ : ℂ, R < ξ.re → (Tantibar c)^[10] (χ ξ) = χ (ξ + 1) := by
  obtain ⟨Q, hQ⟩ := exists_Q c
  have hz : Q.eval z = conj z := by
    have h := congrArg conj (hQ z)
    rw [h5, Complex.conj_conj] at h
    exact h.symm
  have e1 := deriv_iterate_ten hQ hz
  have e2 := deriv_deriv_iterate_ten hQ hz
  obtain ⟨K, hK, hT⟩ := taylor_bound Q z
  set q1 := Q.derivative.eval z with hq1def
  set q2 := Q.derivative.derivative.eval z / 2 with hq2def
  set q3 := (taylor z Q).coeff 3 with hq3def
  have hq1 : q1 * conj q1 = 1 := by rw [← hd1, e1]
  set a := conj q2 * q1 ^ 2 + conj q1 * q2 with hadef
  have ha0 : a ≠ 0 := by
    intro h0
    apply hd2
    rw [e2]
    have h2 : Q.derivative.derivative.eval z = 2 * q2 := by rw [hq2def]; ring
    rw [h2, map_mul, map_ofNat]
    rw [hadef] at h0
    linear_combination 2 * h0
  have hT' : ∀ h : ℂ, ‖h‖ ≤ 1 →
      ‖Q.eval (z + h) - (conj z + q1 * h + q2 * h ^ 2 + q3 * h ^ 3)‖ ≤ K * ‖h‖ ^ 4 := by
    intro h hh
    have := hT h hh
    rwa [hz] at this
  obtain ⟨R1, C, hR1, hC, hG0⟩ := G0_approx hq1 hadef ha0 hK hT'
  have hk := k_re hq1 hadef ha0
  have hG0d : ∀ u : ℂ, R1 < ‖u‖ →
      DifferentiableAt ℂ (fun v => conj (kap a z (conj (Q.eval (kapInv a z v))))) u := by
    intro u hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hu
      linarith
    exact G0_diff ha0 hu0 (hG0 u hu.le).1
  obtain ⟨P, φ, χ, R₀, hP⟩ :=
    fatou_abstract (G := fun u => kap a z (conj (Q.eval (kapInv a z u)))) hk hR1 hC
      (fun u hu => (hG0 u hu).2) hG0d
  obtain ⟨hPo, -, hPn, hPm, hPorb, -, -, hφi, hφG, hχ, hχd, -⟩ := hP
  set G0 : ℂ → ℂ := fun u => kap a z (conj (Q.eval (kapInv a z u))) with hG0def
  set f := Tantibar c with hf
  have hP0 : ∀ u ∈ P, u ≠ 0 := by
    intro u hu h
    have := hPn u hu
    rw [h, norm_zero] at this
    linarith
  have hconj : ∀ y : ℂ, y ≠ z → kap a z (f^[5] y) = G0 (kap a z y) := by
    intro y hy
    simp only [hG0def, kapInv_kap ha0 hy, hQ]
  set V : Set ℂ := {w : ℂ | w ≠ z ∧ kap a z w ∈ P} with hV
  have hmaps : MapsTo (f^[5]) V V := by
    intro w hw
    have h1 : kap a z (f^[5] w) ∈ P := by rw [hconj w hw.1]; exact hPm hw.2
    refine ⟨fun h => ?_, h1⟩
    rw [h, kap_self] at h1
    exact hP0 0 h1 rfl
  have hF : ∀ w ∈ V, f^[10] w ∈ V ∧ kap a z (f^[10] w) = G0 (G0 (kap a z w)) := by
    intro w hw
    have h1 := hmaps hw
    have e : f^[10] w = f^[5] (f^[5] w) := by
      rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply]
    rw [e]
    exact ⟨hmaps h1, by rw [hconj _ h1.1, hconj _ hw.1]⟩
  have hiter : ∀ n : ℕ, ∀ w ∈ V, (f^[10])^[n] w ∈ V ∧
      kap a z ((f^[10])^[n] w) = (fun v => G0 (G0 v))^[n] (kap a z w) := by
    intro n
    induction n with
    | zero => intro w hw; simpa using hw
    | succ n ih =>
      intro w hw
      obtain ⟨h1, h2⟩ := ih w hw
      obtain ⟨h3, h4⟩ := hF _ h1
      refine ⟨by rw [Function.iterate_succ_apply']; exact h3, ?_⟩
      rw [Function.iterate_succ_apply', h4, h2, Function.iterate_succ_apply']
  have hVo : IsOpen V := by
    have : V = {w : ℂ | w ≠ z} ∩ kap a z ⁻¹' P := rfl
    rw [this]
    exact (continuousOn_kap ha0).isOpen_inter_preimage isOpen_ne hPo
  have hVB : V ⊆ basinOf (f^[10]) z := by
    intro w hw
    have h1 : Tendsto (fun n => kapInv a z ((fun v => G0 (G0 v))^[n] (kap a z w))) atTop
        (𝓝 z) := (tendsto_kapInv ha0).comp (hPorb _ hw.2)
    refine h1.congr (fun n => ?_)
    obtain ⟨h2, h3⟩ := hiter n w hw
    rw [← h3, kapInv_kap ha0 h2.1]
  have hχ0 : ∀ ξ : ℂ, R₀ < ξ.re → χ ξ ≠ 0 := fun ξ hξ => hP0 _ (hχ ξ hξ).1
  have hχV : ∀ ξ : ℂ, R₀ < ξ.re → kapInv a z (χ ξ) ∈ V := fun ξ hξ =>
    ⟨kapInv_ne ha0 (hχ0 ξ hξ), by rw [kap_kapInv ha0 (hχ0 ξ hξ)]; exact (hχ ξ hξ).1⟩
  have hGG : ∀ ξ : ℂ, R₀ < ξ.re → G0 (G0 (χ ξ)) = χ (ξ + 1) := by
    intro ξ hξ
    have hξ1 : R₀ < (ξ + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
    obtain ⟨hP1, hφ1⟩ := hχ ξ hξ
    obtain ⟨hP2, hφ2⟩ := hχ (ξ + 1) hξ1
    apply hφi (hPm (hPm hP1)) hP2
    rw [hφG _ (hPm hP1), hφG _ hP1, hφ1, hφ2]
    simp only [map_add, Complex.conj_conj, map_div₀, map_one, map_ofNat]
    ring
  refine ⟨V, fun ξ => kapInv a z (χ ξ), R₀, hVo, hVB, hχV, ?_, ?_, ?_⟩
  · intro ξ hξ
    have hopen : IsOpen {ξ : ℂ | R₀ < ξ.re} := isOpen_lt continuous_const Complex.continuous_re
    have h1 : DifferentiableAt ℂ χ ξ := hχd.differentiableAt (hopen.mem_nhds hξ)
    exact ((differentiableAt_kapInv (hχ0 ξ hξ)).comp ξ h1).differentiableWithinAt
  · intro ξ₁ h₁ ξ₂ h₂ heq
    have h3 : χ ξ₁ = χ ξ₂ := kapInv_injOn ha0 (hχ0 ξ₁ h₁) (hχ0 ξ₂ h₂) heq
    have h4 := congrArg φ h3
    rwa [(hχ ξ₁ h₁).2, (hχ ξ₂ h₂).2] at h4
  · intro ξ hξ
    obtain ⟨h1, h2⟩ := hF _ (hχV ξ hξ)
    rw [kap_kapInv ha0 (hχ0 ξ hξ), hGG ξ hξ] at h2
    calc f^[10] (kapInv a z (χ ξ)) = kapInv a z (kap a z (f^[10] (kapInv a z (χ ξ)))) :=
          (kapInv_kap ha0 h1.1).symm
      _ = kapInv a z (χ (ξ + 1)) := by rw [h2]

/-- Points whose `f_c^10`-orbit converges have bounded `f_c`-orbits. -/
lemma mem_filled_of_mem_basinOf {c z w : ℂ} (hw : w ∈ basinOf ((Tantibar c)^[10]) z) :
    w ∈ filled c := by
  have hb : Bornology.IsBounded (range fun n : ℕ => ((Tantibar c)^[10])^[n] w) :=
    Metric.isBounded_range_of_tendsto _ hw
  obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.mp hb
  set S : Set ℂ := ⋃ r ∈ Finset.range 10, (Tantibar c)^[r] '' closedBall 0 M₁ with hS
  have hSc : IsCompact S := (Finset.range 10).isCompact_biUnion fun r _ =>
    (isCompact_closedBall 0 M₁).image (continuous_iterate_tantibar' c r)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hSc.isBounded
  refine ⟨M, fun n => hM _ ?_⟩
  have hn : n = 10 * (n / 10) + n % 10 := (Nat.div_add_mod n 10).symm
  have hmem : ((Tantibar c)^[10])^[n / 10] w ∈ closedBall (0 : ℂ) M₁ := by
    rw [mem_closedBall_zero_iff]
    exact hM₁ _ ⟨n / 10, rfl⟩
  have heq : (Tantibar c)^[n] w = (Tantibar c)^[n % 10] (((Tantibar c)^[10])^[n / 10] w) := by
    conv_lhs => rw [hn]
    rw [add_comm, Function.iterate_add_apply, Function.iterate_mul]
  rw [heq]
  exact mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt n (by norm_num))))
    (mem_image_of_mem _ hmem)

/-- If `F'(w) = 0` for `F = f_c^10`, then `f_c^j(w) = 0` for some `j < 10`. -/
lemma exists_iterate_eq_zero_of_deriv_eq_zero {c w : ℂ}
    (hw : deriv ((Tantibar c)^[10]) w = 0) : ∃ j < 10, (Tantibar c)^[j] w = 0 := by
  by_contra hne
  push Not at hne
  set g : ℂ → ℂ := fun x => (Submission.Seed.Mandelbar.secondIterate c).eval x with hg
  have hgd : Differentiable ℂ g := Polynomial.differentiable _
  have hgder : ∀ u, deriv g u = 4 * u * (u ^ 2 + conj c) := by
    intro u
    rw [hg, Polynomial.deriv, Submission.Seed.Mandelbar.derivative_secondIterate]
    simp
  have hgi : ∀ n, g^[n] w = (Tantibar c)^[2 * n] w := by
    intro n
    rw [Submission.Seed.Mandelbar.iterate_two_mul]
  have key : ∀ n, n ≤ 5 → deriv (g^[n]) w ≠ 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Function.iterate_succ', deriv_comp w (hgd _) ((hgd.iterate n) w), hgder, hgi]
      have h1 : (Tantibar c)^[2 * n] w ≠ 0 := hne _ (by omega)
      have h2 : (Tantibar c)^[2 * n + 1] w ≠ 0 := hne _ (by omega)
      have h3 : ((Tantibar c)^[2 * n] w) ^ 2 + conj c ≠ 0 := by
        intro h0
        apply h2
        rw [Function.iterate_succ_apply', tantibar_eq_conj, h0, map_zero]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1) h3) (ih (by omega))
  apply key 5 le_rfl
  rw [← hw, show (10 : ℕ) = 2 * 5 from rfl, Submission.Seed.Mandelbar.iterate_two_mul]

/-- **The critical orbit at a simple parabolic cycle.** If `f_c^5 z = z`, `F'(z) = 1` and
`F''(z) ≠ 0` for `F = f_c^10`, then the critical orbit is infinite and `f_c^{5n}(c)` converges to
a point of the cycle of `z`. -/
theorem parabolic_critical_orbit {c z : ℂ} (h5 : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1) (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0) :
    Injective (fun n : ℕ => (Tantibar c)^[n] 0) ∧
      ∃ k : ℕ, k ≤ 10 ∧
        Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 ((Tantibar c)^[k] z)) := by
  set f := Tantibar c with hf
  obtain ⟨Q, hQ⟩ := exists_Q c
  set p : ℂ[X] := (Q.map (starRingEnd ℂ)).comp Q with hp
  have hFp : f^[10] = p.eval := iterate_ten_eq hQ
  have h10 : f^[10] z = z := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, h5, h5]
  obtain ⟨V, χ, R, hVo, hVB, hχV, hχd, hχi, hχF⟩ := exists_attracting_petal h5 hd1 hd2
  have hbound : ∀ w ∈ basinOf p.eval z, ‖w‖ ≤ escR c := by
    intro w hw
    rw [← hFp] at hw
    exact (norm_lt_escR_of_mem_filled (mem_filled_of_mem_basinOf hw)).le
  rw [hFp] at hVB hχF
  obtain ⟨w, hwU, hw0⟩ :=
    exists_critical_point_in_basin p hbound hVo hVB hχV hχd hχi hχF
  rw [← hFp] at hbound hwU
  -- the forward orbit of `w` stays in the interior of the basin, which does not contain `z`
  have hFd : Differentiable ℂ (f^[10]) := by rw [hFp]; exact p.differentiable
  have hopen : IsOpenMap (f^[10]) := by
    have han : AnalyticOnNhd ℂ (f^[10]) univ := fun x _ => hFd.analyticAt x
    rcases han.is_constant_or_isOpen isPreconnected_univ with ⟨y, hy⟩ | h
    · exfalso
      have : deriv (f^[10]) z = 0 := by
        have : f^[10] = fun _ => y := funext fun x => hy x (mem_univ x)
        rw [this, deriv_const]
      rw [hd1] at this
      exact one_ne_zero this
    · exact fun s hs => h s (subset_univ s) hs
  have hzI : z ∉ interior (basinOf (f^[10]) z) :=
    not_mem_interior_basinOf hFd h10 hd1 hbound
  have hwI : w ∈ interior (basinOf (f^[10]) z) := connectedComponentIn_subset _ _ hwU
  have horbI : ∀ n, (f^[10])^[n] w ∈ interior (basinOf (f^[10]) z) := by
    intro n
    induction n with
    | zero => simpa using hwI
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact image_interior_basinOf_subset hopen z (mem_image_of_mem _ ih)
  have hne : ∀ n, (f^[10])^[n] w ≠ z := fun n h => hzI (h ▸ horbI n)
  have htend : Tendsto (fun n => (f^[10])^[n] w) atTop (𝓝 z) := interior_subset hwI
  -- a critical point of `F` lands on `0`
  have hdw : deriv (f^[10]) w = 0 := by rw [hFp, Polynomial.deriv]; exact hw0
  obtain ⟨j, hj, hjw⟩ := exists_iterate_eq_zero_of_deriv_eq_zero hdw
  -- `F^m(w)` lies on the critical orbit
  have hcrit : ∀ m, (f^[10])^[m + 1] w = f^[10 * (m + 1) - j] 0 := by
    intro m
    rw [← Function.iterate_mul, ← hjw, ← Function.iterate_add_apply]
    congr 1
    omega
  refine ⟨?_, ⟨j + 1, by omega, ?_⟩⟩
  · -- injectivity
    intro a b hab
    by_contra hab'
    have key : ∀ {a b : ℕ}, a < b → f^[a] 0 = f^[b] 0 → False := by
      intro a b hlt heq
      set S : Set ℂ := (fun i => f^[i] 0) '' Iio b with hS
      have hSf : S.Finite := (finite_Iio b).image _
      have hmem : ∀ n, f^[n] 0 ∈ S := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          by_cases hn : n < b
          · exact mem_image_of_mem _ hn
          · have e : f^[n] 0 = f^[n - b + a] 0 := by
              rw [Function.iterate_add_apply, heq, ← Function.iterate_add_apply]
              congr 1
              omega
            rw [e]
            exact ih _ (by omega)
      have hev : ∀ᶠ m in atTop, (f^[10])^[m + 1] w ∈ (S \ {z})ᶜ := by
        have h1 : Tendsto (fun m => (f^[10])^[m + 1] w) atTop (𝓝 z) :=
          (tendsto_add_atTop_iff_nat 1).mpr htend
        exact h1 ((hSf.sdiff).isClosed.isOpen_compl.mem_nhds (by simp))
      obtain ⟨m, hm⟩ := hev.exists
      apply hne (m + 1)
      by_contra hz'
      apply hm
      refine ⟨?_, hz'⟩
      rw [hcrit m]
      exact hmem _
    rcases lt_or_gt_of_ne hab' with h | h
    · exact key h hab
    · exact key h hab.symm
  · -- convergence of the critical value along `f^5`
    have hc : f 0 = c := by simp [hf, Tantibar]
    have hj1 : Continuous (f^[j + 1]) := continuous_iterate_tantibar' c (j + 1)
    have hA : Tendsto (fun m : ℕ => f^[10 * (m + 1)] c) atTop (𝓝 (f^[j + 1] z)) := by
      have h1 : Tendsto (fun m => f^[j + 1] ((f^[10])^[m + 1] w)) atTop (𝓝 (f^[j + 1] z)) :=
        (hj1.tendsto z).comp ((tendsto_add_atTop_iff_nat 1).mpr htend)
      refine h1.congr (fun m => ?_)
      rw [← Function.iterate_mul, ← Function.iterate_add_apply, ← hc,
        ← Function.iterate_succ_apply, ← hjw, ← Function.iterate_add_apply]
      congr 1
      omega
    have hA' : Tendsto (fun m : ℕ => f^[10 * m] c) atTop (𝓝 (f^[j + 1] z)) :=
      (tendsto_add_atTop_iff_nat 1).mp hA
    have hfix : f^[5] (f^[j + 1] z) = f^[j + 1] z := by
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, h5]
    have hB : Tendsto (fun m : ℕ => f^[10 * m + 5] c) atTop (𝓝 (f^[j + 1] z)) := by
      have h1 := ((continuous_iterate_tantibar' c 5).tendsto _).comp hA'
      rw [hfix] at h1
      refine h1.congr (fun m => ?_)
      simp only [Function.comp_apply]
      rw [← Function.iterate_add_apply, add_comm]
    rw [Metric.tendsto_atTop] at hA' hB ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hA' ε hε
    obtain ⟨N₂, hN₂⟩ := hB ε hε
    refine ⟨2 * (N₁ + N₂), fun n hn => ?_⟩
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have : 5 * n = 10 * m := by omega
      rw [this]
      exact hN₁ m (by omega)
    · have : 5 * n = 10 * m + 5 := by omega
      rw [this]
      exact hN₂ m (by omega)

end Submission.Obl.attachment_periodic_access_height
