-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/PhysicalDecomposition.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/PhysicalDecomposition.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.LocalDecomposition
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PhysicalAtoms

/-! The local decomposition returned in actual physical coordinates. The
canonical coefficients, approximation, and every subset transport tail
use literal physical packet tests at the earlier anchor. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open MeasureTheory
open scoped BigOperators

def HasPhysicalFiniteDecomposition (R D C Q B P : ℝ) (J : ℕ) (H M : ℕ → ℝ)
    (lam sv sc Cr s : ℝ) (V X : E2) (Φ : ℝ → E2 → E2 → ℝ)
    (f : E2 → ℂ) (N : ℝ) : Prop :=
  ∃ (n : ℕ) (Vi Xi : Fin n → E2) (η : Fin n → E2 → ℂ)
    (co : Fin n → ℂ) (col : Fin n → Fin J),
    (n : ℝ) ≤ C * (lam * (sc * sv ^ 2)) ^ Q ∧
    (∀ i j, i ≠ j → col i = col j →
      sv * s ≤ ‖Vi i - Vi j‖ ∨ (sc * sv) * s ≤ ‖Xi i - Xi j‖) ∧
    (∀ i, ‖Vi i - V‖ ≤ D * sv ∧ ‖Xi i - X‖ ≤ D * (sc * sv) ∧
      PacketWindow 4 (fun k => D ^ (k + 1) * (Nat.factorial k : ℝ) ^ 5) (η i)) ∧
    (∀ i, PacketWindow 100 (fun k => (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10)
      (fun v => star (η i v) / (C : ℂ)) ∧
      co i = (C : ℂ) * packetTest lam Φ Cr (sv * s) (Vi i) (Xi i)
        (fun v => star (η i v) / (C : ℂ)) f) ∧
    (∑ i, ‖co i‖ ^ 2) ≤ C * N ^ 2 ∧
    (∀ i, (lam * (sc * sv ^ 2)) ^ (-B) * N ^ 2 ≤ ‖co i‖ ^ 2) ∧
    ∀ (c ρ : ℝ) (W Y : E2) (ψ : E2 → ℂ),
      c ∈ Set.Icc (0 : ℝ) 1 → s ≤ ρ → ρ ≤ 1 → ‖W‖ ≤ R → ‖Y‖ ≤ R →
      PacketWindow R M ψ →
      ‖packetTest lam Φ (localTime sc Cr c) (sv * ρ) (localVelocity sv V W)
        (localPosition sv sc Cr V X c Y) ψ
        (fun v => f v - ∑ i, co i * timeAtom lam Cr (sv * s) Φ (Vi i) (Xi i) (η i) v)‖ ≤
          C * (lam * (sc * sv ^ 2)) ^ (-P) * N ∧
      ∀ (F : Finset (Fin n)) (T : ℝ), 2 ≤ T → ∀ k : ℕ,
        ‖packetTest lam Φ (localTime sc Cr c) (sv * ρ) (localVelocity sv V W)
          (localPosition sv sc Cr V X c Y) ψ (fun v =>
          ∑ i ∈ F.filter (fun i => T * ((sc * sv) * s) ≤
            ‖localPosition sv sc Cr V X c Y - Xi i -
              (localTime sc Cr c - Cr) • Vi i‖),
            co i * timeAtom lam Cr (sv * s) Φ (Vi i) (Xi i) (η i) v)‖ ≤
          H k * T ^ (-((k : ℝ) + 1)) * N

/-- Exact passage of the whole decomposition, including its universal subset
tail assertion, back to physical coordinates. -/
theorem physical_finite_decomposition_of_local
    {R D C Q B P : ℝ} {J : ℕ} {H M : ℕ → ℝ}
    {lam sv sc Cr s : ℝ} (hsv : 0 < sv) (hsc : 0 < sc) (hs : 0 < s)
    (V X : E2) (Φ : ℝ → E2 → E2 → ℝ) (f : E2 → ℂ) (N : ℝ)
    (hd : HasFiniteDecomposition R D C Q B P J H M (lam * (sc * sv ^ 2)) s
      (localPhase Φ sv sc Cr V X)
      (normalizedLocalInput sv V (fun v => lam * Φ Cr X v) f) N) :
    HasPhysicalFiniteDecomposition R D C Q B P J H M lam sv sc Cr s V X Φ f N := by
  classical
  obtain ⟨n, Vi, Xi, η, co, col, hn, hsep, hwin, hco, henergy, hfloor, htest⟩ := hd
  refine ⟨n, (fun i => localVelocity sv V (Vi i)), (fun i => X + (sc * sv) • Xi i),
    η, co, col, hn, physical_source_separation col Vi Xi hsv hsc V X hsep,
    ?_, ?_, henergy, hfloor, ?_⟩
  · intro i
    refine ⟨?_, ?_, (hwin i).2.2⟩
    · simpa [localVelocity, norm_smul, Real.norm_eq_abs, abs_of_pos hsv, mul_comm]
        using mul_le_mul_of_nonneg_left (hwin i).1 hsv.le
    · simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hsc, abs_of_pos hsv, mul_comm]
        using mul_le_mul_of_nonneg_left (hwin i).2.1 (mul_pos hsc hsv).le
  · intro i
    refine ⟨(hco i).1, ?_⟩
    rw [← packetTest_root_rescale Φ lam hsv hsc hs]
    exact (hco i).2
  · intro c ρ W Y ψ hc hsρ hρ1 hW hY hψ
    have hρ : 0 < ρ := hs.trans_le hsρ
    have hratio : sv * ρ / sv = ρ := by field_simp
    have ht := htest c ρ W Y ψ hc hsρ hρ1 hW hY hψ
    constructor
    · have hp := packetTest_rescale Φ lam hsv hsc (mul_pos hsv hρ) Cr V X c W Y ψ
        (fun v => f v - ∑ i, co i * timeAtom lam Cr (sv * s) Φ
          (localVelocity sv V (Vi i)) (X + (sc * sv) • Xi i) (η i) v)
      rw [hratio, normalized_timeError Finset.univ Φ lam hsv hsc hs Cr V X Vi Xi η co f] at hp
      rw [← hp]
      exact ht.1
    · intro F T hT k
      have hfilter : F.filter (fun i => T * ((sc * sv) * s) ≤
          ‖localPosition sv sc Cr V X c Y - (X + (sc * sv) • Xi i) -
            (localTime sc Cr c - Cr) • localVelocity sv V (Vi i)‖) =
          F.filter (fun i => T * s ≤ ‖Y - Xi i - (c - 1 / 2) • Vi i‖) := by
        apply Finset.filter_congr
        intro i hi
        exact physical_transport_cutoff hsv hsc Cr c s T V X (Vi i) (Xi i) Y
      rw [hfilter]
      have hp := packetTest_rescale Φ lam hsv hsc (mul_pos hsv hρ) Cr V X c W Y ψ
        (fun v => ∑ i ∈ F.filter (fun i => T * s ≤ ‖Y - Xi i - (c - 1 / 2) • Vi i‖),
          co i * timeAtom lam Cr (sv * s) Φ
            (localVelocity sv V (Vi i)) (X + (sc * sv) • Xi i) (η i) v)
      rw [hratio, normalized_timeSynthesis _ Φ lam hsv hsc hs Cr V X Vi Xi η co] at hp
      rw [← hp]
      exact ht.2 F T hT k

/-- Constants for actual physical decompositions are fixed before all scales,
phase/localizer data, and inputs. Every error retains the original L2 norm. -/
theorem uniform_physical_decomposition (R a₀ a₁ A P : ℝ)
    (hR : 1 ≤ R) (ha₀ : 0 < a₀) (hA : 1 ≤ A) (hP : 0 < P) (M : ℕ → ℝ) :
    ∃ (D C Q B : ℝ) (J : ℕ) (H : ℕ → ℝ),
      R ≤ D ∧ 1 ≤ D ∧ 0 < C ∧ 0 ≤ Q ∧ 0 ≤ B ∧ 0 < J ∧ (∀ k, 0 ≤ H k) ∧
      ∀ (lam sv sc Cr : ℝ) (V X : E2),
      0 < sv → sv ≤ 1 → 0 < sc → sc ≤ 1 → Cr ∈ Set.Icc (sc / 2) (1 - sc / 2) →
      2 ≤ lam * (sc * sv ^ 2) →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ), PhaseHyp a₀ a₁ A σ ζ Φ →
      ∀ s : ℝ, s = (lam * (sc * sv ^ 2)) ^ (-(1 : ℝ) / 2) →
      ∀ f : E2 → ℂ, MemLp f 2 volume →
      (∀ v, f v ≠ 0 → ‖v - V‖ ≤ R * sv) →
      HasPhysicalFiniteDecomposition R D C Q B P J H M lam sv sc Cr s V X Φ f
        (eLpNorm f 2 volume).toReal := by
  obtain ⟨D, C, Q, B, J, H, hRD, hD, hC, hQ, hB, hJ, hH, hdec⟩ :=
    uniform_local_decomposition R a₀ a₁ A P hR ha₀ hA hP M
  refine ⟨D, C, Q, B, J, H, hRD, hD, hC, hQ, hB, hJ, hH, ?_⟩
  intro lam sv sc Cr V X hsv hsv1 hsc hsc1 hCr hlam σ hσ ζ Φ hphase s hs f hf hsupp
  have hspos : 0 < s := by
    rw [hs]
    exact Real.rpow_pos_of_pos (by linarith) _
  exact physical_finite_decomposition_of_local hsv hsc hspos V X Φ f _
    (hdec lam sv sc Cr V X hsv hsv1 hsc hsc1 hCr hlam σ hσ ζ Φ hphase s hs f hf hsupp)

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
