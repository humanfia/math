import Submission.Obl.hs304_smooth_identity_chart.ExpCoord.AdExp

/-!
# The local group law is `C^∞`

`D mu (X, Y) = (Φ (-mu X Y) * Ψ (-X), Φ (mu X Y) * Ψ Y)` with `Ψ` smooth and `Φ = Ψ⁻¹` smooth
near `0`; so `mu ∈ C^n` gives `D mu ∈ C^n`, i.e. `mu ∈ C^{n+1}`.
-/

open Filter Topology Metric Set
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.hs304_smooth_identity_chart

namespace LocalExp

variable {L G : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [FiniteDimensional ℝ L]
variable (E : LocalExp L G)

lemma contDiffAt_Phi {W : L} (hW : ‖W‖ < E.ρΨ) : ContDiffAt ℝ ∞ E.Phi W := by
  obtain ⟨u, hu⟩ := isUnit_of_norm_sub_one_lt (E.Psi_near_one hW)
  have h := contDiffAt_ringInverse ℝ (n := ∞) u
  rw [hu] at h
  exact h.comp W E.contDiff_Psi.contDiffAt

lemma Dmu_eq : E.Dmu = fun p : L × L => (E.A p.1 p.2).comp (ContinuousLinearMap.fst ℝ L L) +
    (E.B p.1 p.2).comp (ContinuousLinearMap.snd ℝ L L) := by
  ext p v <;> simp [Dmu]

/-- **The local group law is `C^∞` near `(0, 0)`.** -/
theorem contDiffOn_mu : ContDiffOn ℝ ∞ (fun q : L × L => E.mu q.1 q.2) E.Ω := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact E.contDiffOn_mu_one.of_le (by norm_num)
  | succ n ih =>
    have hn : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen E.isOpen_Ω]
    refine ⟨E.contDiffOn_mu_one.differentiableOn one_ne_zero, by simp, ?_⟩
    refine ContDiffOn.congr ?_ (fun p hp => E.fderiv_mu hp)
    have hPhi1 : ContDiffOn ℝ n (fun p : L × L => E.Phi (E.mu p.1 p.2)) E.Ω := by
      intro p hp
      have hp' := E.mem_Ω.mp hp
      exact ContDiffAt.comp_contDiffWithinAt (g := E.Phi) (f := fun p : L × L => E.mu p.1 p.2) p
        ((E.contDiffAt_Phi (E.norm_mu_lt_ρΨ hp'.1 hp'.2)).of_le hn) (ih p hp)
    have hPhi2 : ContDiffOn ℝ n (fun p : L × L => E.Phi (-E.mu p.1 p.2)) E.Ω := by
      intro p hp
      have hp' := E.mem_Ω.mp hp
      have h0 : ‖-E.mu p.1 p.2‖ < E.ρΨ := by rw [norm_neg]; exact E.norm_mu_lt_ρΨ hp'.1 hp'.2
      exact ContDiffAt.comp_contDiffWithinAt (g := E.Phi) (f := fun p : L × L => -E.mu p.1 p.2) p
        ((E.contDiffAt_Phi h0).of_le hn) (ih p hp).neg
    have hPsi1 : ContDiffOn ℝ n (fun p : L × L => E.Psi (-p.1)) E.Ω :=
      ((E.contDiff_Psi.comp contDiff_fst.neg).of_le hn).contDiffOn
    have hPsi2 : ContDiffOn ℝ n (fun p : L × L => E.Psi p.2) E.Ω :=
      ((E.contDiff_Psi.comp contDiff_snd).of_le hn).contDiffOn
    have hA : ContDiffOn ℝ n (fun p : L × L => E.A p.1 p.2) E.Ω := hPhi2.mul hPsi1
    have hB : ContDiffOn ℝ n (fun p : L × L => E.B p.1 p.2) E.Ω := hPhi1.mul hPsi2
    rw [E.Dmu_eq]
    exact (hA.clm_comp contDiffOn_const).add (hB.clm_comp contDiffOn_const)

end LocalExp

end Submission.Obl.hs304_smooth_identity_chart
