import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Loops
import Submission.Obl.periodic_escaping_access_fundamental_loop.Lift

/-!
# The repelling cylinder

Facts about the outgoing coordinate `Ψ` (accepted o012) and the lifts of accesses through it
(accepted o066): `Ψ` is an open map on its half-plane; the lift identity `Ψ (η s) = γ s` holds
wherever the lift is far out; a lift has bounded imaginary part and real parts filling `ℝ`;
and every backward orbit converging to the parabolic point eventually lies in the image of `Ψ`,
arbitrarily far out (petal absorption and the affine comparison `kext` of o066).
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open Submission.Obl.periodic_escaping_access_fundamental_loop
  (Petal Outgoing Access kext)

variable {g : ℂ → ℂ} {z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}

/-- The outgoing coordinate maps open subsets of its half-plane to open sets. -/
theorem Outgoing.isOpen_image (hΨ : Outgoing g z Ψ R) {s : Set ℂ}
    (hs : s ⊆ {ξ : ℂ | ξ.re < -R}) (hso : IsOpen s) : IsOpen (Ψ '' s) := by
  have hHo : IsOpen {ξ : ℂ | ξ.re < -R} := isOpen_lt Complex.continuous_re continuous_const
  have hHc : IsPreconnected {ξ : ℂ | ξ.re < -R} :=
    (convex_halfSpace_re_lt (-R)).isPreconnected
  rcases (hΨ.diff.analyticOnNhd hHo).is_constant_or_isOpen hHc with ⟨w, hw⟩ | hopen
  · exfalso
    have h1 : ((-R - 1 : ℝ) : ℂ) ∈ {ξ : ℂ | ξ.re < -R} := by
      simp only [mem_setOf_eq, Complex.ofReal_re]; linarith
    have h2 : ((-R - 2 : ℝ) : ℂ) ∈ {ξ : ℂ | ξ.re < -R} := by
      simp only [mem_setOf_eq, Complex.ofReal_re]; linarith
    have := hΨ.inj h1 h2 ((hw _ h1).trans (hw _ h2).symm)
    have h3 := congrArg Complex.re this
    simp only [Complex.ofReal_re] at h3
    linarith
  · exact hopen s hs hso

/-- **The lift identity far out**: `Ψ (η s) = γ s` wherever `η s` is in the half-plane. -/
theorem lift_far (hΨ : Outgoing g z Ψ R) {γ : ℝ → ℂ} (hγ : Access g z γ) {η : ℝ → ℂ} {a : ℝ}
    (hη1 : ∀ s, η (s + 1) = η s + 1)
    (hηa : ∀ s ≤ a, (η s).re < -R - 2 ∧ Ψ (η s) = γ s) {s : ℝ}
    (hs : (η s).re < -R - 1 / 2) : Ψ (η s) = γ s := by
  obtain ⟨m, hm⟩ := exists_nat_ge (s - a)
  have hsm : s - m ≤ a := by linarith
  have hηm : η (s - m) = η s - m := by
    have := add_int_of_add_one hη1 s (-(m : ℤ))
    push_cast at this
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at this
    exact this
  have h1 := hΨ.iterate hs m
  have h2 := hγ.iterate s m
  rw [← h1, ← h2, ← hηm, (hηa _ hsm).2]

/-- A lift of period one has bounded imaginary part. -/
theorem exists_im_bound {η : ℝ → ℂ} (hηc : Continuous η) (hη1 : ∀ s, η (s + 1) = η s + 1) :
    ∃ M : ℝ, ∀ s, |(η s).im| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Complex.continuous_im.comp hηc).continuousOn
  refine ⟨M, fun s => ?_⟩
  have h := add_int_of_add_one hη1 (Int.fract s) ⌊s⌋
  rw [Int.fract_add_floor] at h
  have hmem : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have := hM _ hmem
  rw [h]
  simpa only [Function.comp_apply, Complex.add_im, Complex.intCast_im, add_zero,
    Real.norm_eq_abs] using this

/-- The real parts of a lift of period one fill `ℝ`. -/
theorem exists_re_eq {η : ℝ → ℂ} (hηc : Continuous η) (hη1 : ∀ s, η (s + 1) = η s + 1)
    (x : ℝ) : ∃ s, (η s).re = x := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Complex.continuous_re.comp hηc).continuousOn
  have hre : ∀ s, |(η s).re - ⌊s⌋| ≤ M := by
    intro s
    have h := add_int_of_add_one hη1 (Int.fract s) ⌊s⌋
    rw [Int.fract_add_floor] at h
    have hmem : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    have := hM _ hmem
    rw [h]
    simpa only [Function.comp_apply, Complex.add_re, Complex.intCast_re, add_sub_cancel_right,
      Real.norm_eq_abs] using this
  have hcont : Continuous fun s => (η s).re := Complex.continuous_re.comp hηc
  -- below and above `x`
  set s₁ : ℝ := x - M - 2 with hs₁
  set s₂ : ℝ := x + M + 2 with hs₂
  have h₁ : (η s₁).re ≤ x := by
    have := hre s₁
    have hf := Int.floor_le s₁
    have := (abs_le.mp this).2
    linarith
  have h₂ : x ≤ (η s₂).re := by
    have := hre s₂
    have hf := Int.lt_floor_add_one s₂
    have := (abs_le.mp this).1
    linarith
  have hle : s₁ ≤ s₂ := by
    have := (abs_nonneg _).trans (hre 0); linarith
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨h₁, h₂⟩
  exact ⟨s, hs⟩

/-- **Backward orbits converging to the parabolic point enter the outgoing coordinate**,
arbitrarily far out. -/
theorem exists_outgoing_of_backward (hg : Continuous g) (hgz : g z = z) (P : Petal g z)
    (hΨ : Outgoing g z Ψ R) {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 z)) (hune : ∀ n, u n ≠ z)
    (hstep : ∀ n, g (g (u (n + 1))) = u n) (S : ℝ) :
    ∃ n : ℕ, ∃ ζ : ℂ, ζ.re < -S ∧ Ψ ζ = u n := by
  have hW := P.absorb u hu hune (Eventually.of_forall hstep)
  have hnear1 : ∀ᶠ n in atTop, ‖u n - z‖ < P.ε := by
    have := hu.eventually (Metric.ball_mem_nhds z P.ε_pos)
    filter_upwards [this] with n hn
    rwa [dist_eq_norm] at hn
  have hgu : Tendsto (fun n => g (u n)) atTop (𝓝 z) := by
    have := (hg.tendsto z).comp hu
    rwa [hgz] at this
  have hnear2 : ∀ᶠ n in atTop, ‖g (u n) - z‖ < P.ε := by
    have := hgu.eventually (Metric.ball_mem_nhds z P.ε_pos)
    filter_upwards [this] with n hn
    rwa [dist_eq_norm] at hn
  obtain ⟨n₁, hn₁⟩ := (hW.and (hnear1.and hnear2)).exists_forall_of_atTop
  -- the chain from `u n₁`
  set x : ℕ → ℂ := fun j => u (n₁ + j) with hx
  have hchain := P.chain (x := x) (by simpa [hx] using (hn₁ n₁ le_rfl).1)
    (fun j => by simpa [hx, add_assoc] using hstep (n₁ + j))
    (fun j => by
      have := (hn₁ (n₁ + (j + 1)) (by omega)).2
      simpa [hx, add_assoc] using this)
  obtain ⟨β, hβ⟩ := P.kext_affine hgz hΨ
  obtain ⟨M, hM⟩ := hΨ.near P.ε_pos
  set ξ : ℂ := P.φ (x 0) - β with hξ
  obtain ⟨N, hN⟩ := P.works_exists hgz hΨ hM ξ
  obtain ⟨j, hj⟩ := exists_nat_gt (ξ.re + |S| + N)
  have hwork := P.works_mono hΨ hM hN (show N ≤ N + j by omega)
  have hk := P.kext_eq hΨ hM hwork
  rw [hβ] at hk
  have hφ : P.φ (Ψ (ξ - ((N + j : ℕ) : ℂ))) = P.φ (x (N + j)) := by
    rw [(hchain (N + j)).2, hξ] at *
    linear_combination -hk
  have hWΨ : Ψ (ξ - ((N + j : ℕ) : ℂ)) ∈ P.W := hwork.2.2.2
  refine ⟨n₁ + (N + j), ξ - ((N + j : ℕ) : ℂ), ?_, ?_⟩
  · simp only [Complex.sub_re, Complex.natCast_re]
    push_cast
    linarith [le_abs_self S, neg_abs_le S]
  · exact P.inj hWΨ (hchain (N + j)).1 hφ

end Submission.Obl.basin_graph_saturation_local_equations
