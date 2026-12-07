import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Rotation
import Submission.Obl.basin_graph_saturation_local_equations.AccessRigidity
import Submission.Obl.periodic_escaping_access_fundamental_loop.Lift
import Submission.Obl.periodic_escaping_access_fundamental_loop.Petal
import Submission.Obl.normalized_fatou_coordinates_five.Main
import Submission.Obl.symmetric_basin_petal_gluing
import Submission.Obl.parabolic_boundary_conjugacy_germs.Dynamics

/-!
# The holomorphic square root of the return map near the parabolic point

`h = f^5 ∘ conj ∘ E` commutes with `f^5`, and `h ∘ h = f^10` near `z` (`Marking.lean`). In the
repelling Fatou coordinate `Ψ` (accepted o012), `h ∘ Ψ` is again a normalized outgoing
coordinate, so comparing both with the petal coordinate of accepted o066 shows that `h` is a
translation, necessarily by `1/2`: `h (Ψ ξ) = Ψ (ξ + 1/2)`.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.periodic_escaping_access_fundamental_loop
  (Petal Outgoing Access exists_lift kext Petal.Works)

section Outgoing

variable {g : ℂ → ℂ} {z : ℂ}

/-- **Two normalized outgoing coordinates differ by a translation** far out in the half-plane.
Both have affine comparison maps with the same petal coordinate (accepted o066). -/
theorem outgoing_translate (hgz : g z = z) (P : Petal g z) {Ψ Ψ' : ℂ → ℂ} {R R' : ℝ}
    (hΨ : Outgoing g z Ψ R) (hΨ' : Outgoing g z Ψ' R') :
    ∃ c₀ : ℂ, ∃ S : ℝ, ∀ ξ : ℂ, ξ.re < -S → Ψ' ξ = Ψ (ξ + c₀) := by
  obtain ⟨β, hβ⟩ := P.kext_affine hgz hΨ
  obtain ⟨β', hβ'⟩ := P.kext_affine hgz hΨ'
  obtain ⟨M, hM⟩ := hΨ.near P.ε_pos
  obtain ⟨M', hM'⟩ := hΨ'.near P.ε_pos
  refine ⟨β' - β, |R| + |R'| + ‖β' - β‖ + 1, fun ξ hξ => ?_⟩
  obtain ⟨N₁, h₁⟩ := P.works_exists hgz hΨ' hM' ξ
  obtain ⟨N₂, h₂⟩ := P.works_exists hgz hΨ hM (ξ + (β' - β))
  set N := max N₁ N₂ with hN
  have h₁' := P.works_mono hΨ' hM' h₁ (le_max_left N₁ N₂)
  have h₂' := P.works_mono hΨ hM h₂ (le_max_right N₁ N₂)
  have e₁ := P.kext_eq hΨ' hM' h₁'
  have e₂ := P.kext_eq hΨ hM h₂'
  rw [hβ'] at e₁
  rw [hβ] at e₂
  have hφ : P.φ (Ψ' (ξ - (N : ℂ))) = P.φ (Ψ (ξ + (β' - β) - (N : ℂ))) := by
    linear_combination e₂ - e₁
  have hW := P.inj h₁'.2.2.2 h₂'.2.2.2 hφ
  have hre : |(β' - β).re| ≤ ‖β' - β‖ := Complex.abs_re_le_norm _
  have hR := le_abs_self R
  have hR' := le_abs_self R'
  have hre1 : ξ.re < -R' - 1 / 2 := by
    have := abs_nonneg R; linarith [abs_nonneg (β' - β).re]
  have hre2 : (ξ + (β' - β)).re < -R - 1 / 2 := by
    rw [Complex.add_re]
    have := (abs_le.1 hre).2
    linarith [abs_nonneg R']
  rw [← hΨ'.iterate hre1 N, ← hΨ.iterate hre2 N, hW]

end Outgoing

section Return

variable {c z : ℂ}

/-- The repelling petal of accepted o066 for the first return `f^5`. -/
theorem nonempty_returnPetal (hfix : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0) :
    Nonempty (Petal ((Tantibar c)^[5]) z) := by
  obtain ⟨W, φ, L, ε, hε, hWo, hWne, hφd, hφi, hstep, hleft, habs⟩ :=
    Submission.Obl.periodic_escaping_access_fundamental_loop.exists_repelling_petal hfix hd1 hd2
  have hTT : ∀ w, (Tantibar c)^[5] ((Tantibar c)^[5] w) = (Tantibar c)^[10] w := fun w => by
    rw [← iterate_add_apply]
  exact ⟨⟨W, φ, L, ε, hε, hWo, hWne, hφd, hφi, fun w hw => by rw [hTT]; exact hstep w hw,
    fun w h1 h2 => by rw [hTT]; exact hleft w h1 h2,
    fun s h1 h2 h3 => habs s h1 h2 (h3.mono fun n hn => by rwa [hTT] at hn)⟩⟩

/-- The repelling parametrization of accepted o012 is a normalized outgoing coordinate. -/
theorem exists_outgoing (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hconv : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    ∃ (Ψ : ℂ → ℂ) (R : ℝ), Outgoing ((Tantibar c)^[5]) z Ψ R := by
  obtain ⟨-, Ψ, R, h1, h2, h3, h4⟩ :=
    Submission.Obl.normalized_fatou_coordinates_five.main_theorem c z hinj hfix hd1 hd2 hconv
  exact ⟨Ψ, R, ⟨h1, h2, h3, h4⟩⟩

/-- `w ↦ f^5 (conj (E w))` is differentiable wherever `E` is. -/
lemma differentiableAt_return_conj {E : ℂ → ℂ} {w : ℂ} (hE : DifferentiableAt ℂ E w) :
    DifferentiableAt ℂ (fun w => (Tantibar c)^[5] (conj (E w))) w := by
  obtain ⟨Q, hQ⟩ := Submission.Obl.normalized_fatou_coordinates_five.exists_Q c
  have hfun : (fun w => (Tantibar c)^[5] (conj (E w))) =
      (fun u => conj (Q.eval (conj u))) ∘ E := by
    funext u; simp only [Function.comp, hQ]
  rw [hfun]
  exact ((Submission.Obl.symmetric_basin_petal_gluing.analyticAt_conj_comp_conj'
    (f := fun v => Q.eval v) (Q.differentiable.analyticAt _)).differentiableAt).comp w hE

/-- **The square root of the return map is the half translation** in the repelling
coordinate. -/
theorem square_root_translates {E : ℂ → ℂ} {D : Set ℂ} (hDo : IsOpen D) (hzD : z ∈ D)
    (hEd : DifferentiableOn ℂ E D) (hEz : E z = conj z)
    (hcomm : ∀ w ∈ D, conj (E ((Tantibar c)^[5] w)) = (Tantibar c)^[5] (conj (E w)))
    (hinv : ∀ w ∈ D, conj (E (conj (E w))) = w)
    (hfix : (Tantibar c)^[5] z = z)
    {Ψ : ℂ → ℂ} {R : ℝ} (hΨ : Outgoing ((Tantibar c)^[5]) z Ψ R)
    (P : Petal ((Tantibar c)^[5]) z) :
    ∃ S : ℝ, ∀ ξ : ℂ, ξ.re < -S → (Tantibar c)^[5] (conj (E (Ψ ξ))) = Ψ (ξ + 1 / 2) := by
  set T := (Tantibar c)^[5] with hT
  set h : ℂ → ℂ := fun w => T (conj (E w)) with hh
  have hTc : Continuous T :=
    Submission.Obl.parabolic_boundary_conjugacy_germs.continuous_tantibar_iterate c 5
  have hEc : ContinuousOn E D := hEd.continuousOn
  have hιc : ContinuousOn (fun w => conj (E w)) D := Complex.continuous_conj.comp_continuousOn hEc
  have hhz : h z = z := by simp only [hh, hEz, Complex.conj_conj, hfix]
  -- the neighbourhood where both `w` and `conj (E w)` lie in `D`
  set D' := D ∩ (fun w => conj (E w)) ⁻¹' D with hD'
  have hD'o : IsOpen D' := hιc.isOpen_inter_preimage hDo hDo
  have hzD' : z ∈ D' := ⟨hzD, by simp only [mem_preimage, hEz, Complex.conj_conj]; exact hzD⟩
  have hhh : ∀ w ∈ D', h (h w) = T (T w) := by
    intro w hw
    simp only [hh]
    rw [hcomm _ hw.2, hinv w hw.1]
  have hTh : ∀ w ∈ D, T (h w) = h (T w) := by
    intro w hw
    simp only [hh]
    rw [hcomm w hw]
  have hhd : ∀ w ∈ D, DifferentiableAt ℂ h w := fun w hw =>
    differentiableAt_return_conj (hEd.differentiableAt (hDo.mem_nhds hw))
  have hhcz : ContinuousAt h z := (hhd z hzD).continuousAt
  -- far out, `Ψ` lands in `D'`
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hD'o z hzD'
  obtain ⟨M, hM⟩ := hΨ.near hε
  set Rh : ℝ := |R| + |M| + 2 with hRh
  have hin : ∀ ζ : ℂ, ζ.re < -Rh → Ψ ζ ∈ D' := by
    intro ζ hζ
    apply hεD
    rw [mem_ball, dist_eq_norm]
    apply hM ζ (by linarith [le_abs_self R, abs_nonneg M])
    have h1 : |ζ.re| ≤ ‖ζ‖ := Complex.abs_re_le_norm ζ
    have h2 : -ζ.re ≤ |ζ.re| := neg_le_abs ζ.re
    linarith [le_abs_self M, abs_nonneg R]
  -- `h ∘ Ψ` is a normalized outgoing coordinate
  have hΨh : Outgoing T z (h ∘ Ψ) Rh := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ζ hζ
      have hζ' : ζ.re < -R := by
        simp only [mem_setOf_eq] at hζ; linarith [le_abs_self R, abs_nonneg M]
      have hΨd : DifferentiableAt ℂ Ψ ζ :=
        hΨ.diff.differentiableAt ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hζ')
      exact ((hhd _ (hin ζ hζ).1).comp ζ hΨd).differentiableWithinAt
    · intro ζ₁ h₁ ζ₂ h₂ heq
      simp only [mem_setOf_eq] at h₁ h₂
      have e : T (T (Ψ ζ₁)) = T (T (Ψ ζ₂)) := by
        rw [← hhh _ (hin ζ₁ h₁), ← hhh _ (hin ζ₂ h₂)]
        exact congrArg h heq
      rw [Outgoing.feq2 hΨ (by linarith [le_abs_self R, abs_nonneg M]),
        Outgoing.feq2 hΨ (by linarith [le_abs_self R, abs_nonneg M])] at e
      have := hΨ.inj (show (ζ₁ + 1).re < -R by simp; linarith [le_abs_self R, abs_nonneg M])
        (show (ζ₂ + 1).re < -R by simp; linarith [le_abs_self R, abs_nonneg M]) e
      exact add_right_cancel this
    · intro ζ hζ
      show T (h (Ψ ζ)) = h (Ψ (conj ζ + 1 / 2))
      rw [hTh _ (hin ζ (by linarith)).1, hΨ.feq ζ (by linarith [le_abs_self R, abs_nonneg M])]
    · have h1 : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -Rh}) (𝓝 z) :=
        hΨ.tend.mono_left (inf_le_inf_left _ (principal_mono.2 fun ξ hξ => by
          simp only [mem_setOf_eq] at hξ ⊢; linarith [le_abs_self R, abs_nonneg M]))
      have h2 := hhcz.tendsto.comp h1
      rwa [hhz] at h2
  obtain ⟨c₀, S, hS⟩ := outgoing_translate hfix P hΨ hΨh
  -- the translation is by one half, since `h ∘ h = F`
  have hc₀ : c₀ = 1 / 2 := by
    set K : ℝ := |S| + |Rh| + |R| + 2 * ‖c₀‖ + 10 with hK
    set ξ : ℂ := ((-K : ℝ) : ℂ) with hξ
    have hξre : ξ.re = -K := by simp [hξ]
    have hcre : |c₀.re| ≤ ‖c₀‖ := Complex.abs_re_le_norm c₀
    have hc1 := (abs_le.1 hcre).1
    have hc2 := (abs_le.1 hcre).2
    have hSa := le_abs_self S
    have hRa := le_abs_self Rh
    have hRa' := le_abs_self R
    have hn1 := abs_nonneg S
    have hn2 := abs_nonneg Rh
    have hn3 := abs_nonneg R
    have hn4 := norm_nonneg c₀
    have i1 : ξ.re < -S := by rw [hξre]; linarith
    have i2 : (ξ + c₀).re < -S := by rw [Complex.add_re, hξre]; linarith
    have i3 : ξ.re < -Rh := by rw [hξre]; linarith
    have i4 : ξ.re < -R - 3 / 2 := by rw [hξre]; linarith
    have i5 : (ξ + c₀ + c₀).re < -R := by
      simp only [Complex.add_re]; rw [hξre]; linarith
    have i6 : (ξ + 1).re < -R := by
      simp only [Complex.add_re, Complex.one_re]; rw [hξre]; linarith
    have e1 : h (Ψ ξ) = Ψ (ξ + c₀) := hS ξ i1
    have e2 : h (Ψ (ξ + c₀)) = Ψ (ξ + c₀ + c₀) := hS _ i2
    have e3 : h (h (Ψ ξ)) = Ψ (ξ + 1) := by
      rw [hhh _ (hin ξ i3)]
      exact Outgoing.feq2 hΨ i4
    have e4 : Ψ (ξ + c₀ + c₀) = Ψ (ξ + 1) := by rw [← e2, ← e1, e3]
    have := hΨ.inj i5 i6 e4
    linear_combination this / 2
  exact ⟨S, fun ξ hξ => by rw [← hc₀]; exact hS ξ hξ⟩

end Return

end Submission.Obl.basin_graph_saturation_local_equations
