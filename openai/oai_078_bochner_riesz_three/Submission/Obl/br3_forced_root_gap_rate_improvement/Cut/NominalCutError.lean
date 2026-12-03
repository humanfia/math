-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalCutError.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit ea120450f9e27651f62b72ef22b3371b5123e35f, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalCutError.lean.
The underlying packet model is imported from accepted o110 through aliases.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalRoots
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CentralCut
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.LocalGeometry
import Submission.Obl.br3_finite_gevrey_packet_frame.Pairing

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open MeasureTheory
open scoped BigOperators

theorem PacketSystem.memLp_input {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B) :
    MemLp S.input 2 volume := by
  obtain ⟨he, _, hlam, _, _, _, _, hphase, _, _, hroot, _, _, _⟩ := hS
  have hρ : 0 < S.ρ0 := Real.rpow_pos_of_pos (by linarith) _
  have hh := memLp_rootSynthesis Finset.univ hphase.2.2.2.2.2.2 S.lam hρ S.V S.X S.η S.co
    (fun i _ => (hroot i).2.2.1.continuous) (fun i _ => (hroot i).2.2.2.1)
  convert hh using 1
  funext v
  simp only [PacketSystem.input, synth, rootAtom, Submission.Obl.br3_mixed_packet_decay_and_tails.atom, mul_assoc]

theorem memLp_timeSynthesis {n : ℕ} (F : Finset (Fin n))
    {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ}
    (hgrad : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v,
      HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam : ℝ) {c s R : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (hs : 0 < s)
    (V X : Fin n → E2) (η : Fin n → E2 → ℂ) (co : Fin n → ℂ)
    (hη : ∀ i ∈ F, Continuous (η i))
    (hsupp : ∀ i ∈ F, ∀ z, η i z ≠ 0 → ‖z‖ ≤ R) :
    MemLp (fun v => ∑ i ∈ F, co i * timeAtom lam c s Φ (V i) (X i) (η i) v) 2 volume := by
  apply memLp_finsetSum
  intro i hi
  apply MemLp.const_mul
  rw [timeAtom_as_packet]
  exact Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet.memLp_packet hc
    hgrad lam hs (V i) (X i) (Complex.continuous_conj.comp (hη i hi))
    (fun z hz => hsupp i hi z (by simpa using hz)) 2

/-- Linearity for the actual L2 inputs uses the ACCEPTED frame kernel. -/
theorem packetTest_sub {Φ : ℝ → E2 → E2 → ℝ}
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry (fun c => Function.uncurry (Φ c))))
    (lam c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (W Y : E2)
    {R : ℝ} {M : ℕ → ℝ} {ψ : E2 → ℂ} (hψ : PacketWindow R M ψ)
    {f g : E2 → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    packetTest lam Φ c ρ W Y ψ (fun v => f v - g v) =
      packetTest lam Φ c ρ W Y ψ f - packetTest lam Φ c ρ W Y ψ g := by
  have hk := Submission.Obl.br3_finite_gevrey_packet_frame.normalized_testKernel_memLp
    hΦ lam c hρ W Y hψ
  change Submission.Obl.br3_finite_gevrey_packet_frame.test Φ lam c ρ W Y ψ _ =
    Submission.Obl.br3_finite_gevrey_packet_frame.test Φ lam c ρ W Y ψ _ -
      Submission.Obl.br3_finite_gevrey_packet_frame.test Φ lam c ρ W Y ψ _
  rw [← Submission.Obl.br3_finite_gevrey_packet_frame.integral_testKernel,
    ← Submission.Obl.br3_finite_gevrey_packet_frame.integral_testKernel,
    ← Submission.Obl.br3_finite_gevrey_packet_frame.integral_testKernel]
  simpa only [Pi.mul_apply, Pi.sub_apply, mul_sub] using
    integral_sub (hk.integrable_mul hf) (hk.integrable_mul hg)

/-- The actual retained root input gives the SAME physical test integral. -/
theorem PacketSystem.normalizedRetained_pairing {n J : ℕ} (G : Finset (Fin n))
    (S : PacketSystem) (r bstar Cr : ℝ) (V X : E2)
    (Vi Xi : Fin n → E2) (η : Fin n → E2 → ℂ) (co : Fin n → ℂ) (col : Fin n → Fin J)
    (he : 0 < S.ε) (hlam : 0 < S.lam) (s : ℝ)
    (hs : s = (S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ (-(1 : ℝ) / 2))
    {l : ℕ} (obs : Fin l → Fin S.m) (scol : Fin l → ℕ) (O : Fin l) :
    let R := normalizedRetainedRoots G (S.ε ^ bstar) (S.ε ^ r) V X Vi Xi η co col
    ((PacketSystem.nominalLocalize S) r bstar Cr V X obs R scol).pairing O
      ((PacketSystem.nominalLocalize S) r bstar Cr V X obs R scol).input =
        S.pairing (obs O) (fun v => ∑ i ∈ G, co i *
          timeAtom S.lam Cr (S.ε ^ bstar * s) S.Φ (Vi i) (Xi i) (η i) v) := by
  let R := normalizedRetainedRoots G (S.ε ^ bstar) (S.ε ^ r) V X Vi Xi η co col
  let T := (PacketSystem.nominalLocalize S) r bstar Cr V X obs R scol
  have hi := normalizedRetainedRoots_input G S r bstar Cr V X Vi Xi η co col he hlam s hs obs scol
  exact (congrArg (T.pairing O) hi).trans
    ((PacketSystem.nominalLocalize_pairing S) r bstar Cr V X obs R scol he hlam O _)

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
