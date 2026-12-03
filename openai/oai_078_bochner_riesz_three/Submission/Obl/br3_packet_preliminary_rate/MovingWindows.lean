-- Adapted from this LOT tree, obligation o060 (br3_finite_synthesis_moment_of_positive_transport),
-- session x0227, branch x0227, commit 813bd77, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/MovingWindows.lean.
-- Only the namespace and the module paths were changed (and, where noted, the class bounds).
import Submission.Obl.br3_packet_preliminary_rate.MovingPhase

namespace Submission.Obl.br3_packet_preliminary_rate

open Set Finset
open scoped ContDiff
open br3_restricted_root_packet_bounds.GramDecay.GramPhase (pDeriv)

noncomputable def movedWindow (Φ : ℝ → Plane → Plane → ℝ)
    (lam cb c ρ : ℝ) (V Y : Plane) (ψ : Plane → ℂ) (z : Plane) : ℂ :=
  Complex.exp (Complex.I * (MovingPhase.phase Φ lam cb c ρ V Y z : ℂ)) * ψ z

/-- Moving a packet to a nearby time changes its window within a uniform
smooth class. The controlled quantity is `lambda * rho^2 * |c-cb|`. -/
theorem exists_moved_window_bounds (B M : ℕ → ℝ) (K R : ℝ) :
    ∃ M' : ℕ → ℝ, ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      ContDiff ℝ ∞ (Function.uncurry ζ) →
      (∀ k q, ‖iteratedFDeriv ℝ k (pDeriv ζ) q‖ ≤ B k) →
      (∀ c ∈ Icc (0 : ℝ) 1, ∀ x v,
        HasGradientAt (Φ c x) (ζ v (x - c • v)) v) →
      ∀ (lam cb c ρ : ℝ) (V Y : Plane) (ψ : Plane → ℂ),
      cb ∈ Icc (0 : ℝ) 1 → c ∈ Icc (0 : ℝ) 1 →
      0 ≤ ρ → ρ ≤ 1 → |lam * ρ ^ 2 * (c - cb)| ≤ K →
      IsModelWindow R M ψ → IsModelWindow R M' (movedWindow Φ lam cb c ρ V Y ψ) := by
  let H : ℕ → ℝ := fun j => MovingPhase.jetBound B K R (j - 1)
  refine ⟨fun n => ∑ j ∈ range (n + 1), (n.choose j : ℝ) *
    ((j.factorial : ℝ) * PhaseWindows.phaseEnvelope H j ^ j) * |M (n - j)|, ?_⟩
  intro ζ Φ hζ hB hgrad lam cb c ρ V Y ψ hcb hc hρ hρ1 hclose hψ
  have hθ := MovingPhase.contDiff_phase hζ hgrad hcb hc lam ρ V Y
  have hexp : ContDiff ℝ ∞ (fun z => Complex.exp
      (Complex.I * (MovingPhase.phase Φ lam cb c ρ V Y z : ℂ))) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hθ)).cexp
  refine ⟨hexp.mul hψ.1, ?_, ?_⟩
  · intro z hz
    exact hψ.2.1 z (mul_ne_zero_iff.mp hz).2
  · intro n z
    apply PhaseWindows.norm_iteratedFDeriv_window_le hθ hψ.1 H M _ hψ.2.2 n z
    intro j x hx hj
    have hs : tsupport ψ ⊆ Metric.closedBall (0 : Plane) R := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro y hy
      simpa using hψ.2.1 y hy
    have hxR : ‖x‖ ≤ R := by simpa using hs hx
    cases j with
    | zero => omega
    | succ j =>
      simpa only [H, Nat.add_sub_cancel] using
        MovingPhase.norm_iteratedFDeriv_phase_le hζ B hB hgrad hcb hc hρ hρ1 hclose V Y j hxR

/-- Literal kernel equality after transporting the position center to the
new anchor. -/
theorem kernel_eq_movedWindow (Φ : ℝ → Plane → Plane → ℝ)
    (lam cb c : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (V Y : Plane) (ψ : Plane → ℂ) (v : Plane) :
    Complex.exp (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)) * ψ (ρ⁻¹ • (v - V)) =
      Complex.exp (Complex.I * ((lam * Φ cb (Y + (cb - c) • V) v : ℝ) : ℂ)) *
        movedWindow Φ lam cb c ρ V Y ψ (ρ⁻¹ • (v - V)) := by
  have hv : V + ρ • (ρ⁻¹ • (v - V)) = v := by
    rw [smul_smul, mul_inv_cancel₀ hρ, one_smul]
    abel
  simp only [movedWindow, MovingPhase.phase, hv]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end Submission.Obl.br3_packet_preliminary_rate
