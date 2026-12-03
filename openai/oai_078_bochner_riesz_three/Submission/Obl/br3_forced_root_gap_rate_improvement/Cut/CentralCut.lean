-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/CentralCut.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/CentralCut.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CutInput

/-! A concrete central cut of the actual input. The finite retained set,
canonical coefficients, approximation, energy, coefficient floor and every
subset tail all refer to the same intermediate decomposition. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open MeasureTheory
open scoped BigOperators

def HasCentralPhysicalCut (R D C Q B P : ℝ) (J : ℕ) (H M : ℕ → ℝ)
    (lam sv sc Cr s : ℝ) (V X : E2) (Φ : ℝ → E2 → E2 → ℝ)
    (f : E2 → ℂ) (N : ℝ) : Prop :=
  ∃ (n : ℕ) (Vi Xi : Fin n → E2) (η : Fin n → E2 → ℂ)
    (co : Fin n → ℂ) (col : Fin n → Fin J) (G : Finset (Fin n)),
    (∀ i, i ∈ G ↔ ‖Vi i - V‖ ≤ (2 * R + 4) * sv) ∧
    (n : ℝ) ≤ C * (lam * (sc * sv ^ 2)) ^ Q ∧
    (∀ i j, i ≠ j → col i = col j →
      sv * s ≤ ‖Vi i - Vi j‖ ∨ (sc * sv) * s ≤ ‖Xi i - Xi j‖) ∧
    (∀ i, ‖Vi i - V‖ ≤ D * sv ∧ ‖Xi i - X‖ ≤ D * (sc * sv) ∧
      PacketWindow 4 (fun k => D ^ (k + 1) * (Nat.factorial k : ℝ) ^ 5) (η i)) ∧
    (∀ i ∈ G, PacketWindow 100
      (fun k => (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10)
      (fun v => star (η i v) / (C : ℂ)) ∧
      co i = (C : ℂ) * packetTest lam Φ Cr (sv * s) (Vi i) (Xi i)
        (fun v => star (η i v) / (C : ℂ)) f) ∧
    (∑ i ∈ G, ‖co i‖ ^ 2) ≤ C * N ^ 2 ∧
    (∀ i ∈ G, (lam * (sc * sv ^ 2)) ^ (-B) * N ^ 2 ≤ ‖co i‖ ^ 2) ∧
    ∀ (c ρ : ℝ) (W Y : E2) (ψ : E2 → ℂ),
      c ∈ Set.Icc (0 : ℝ) 1 → s ≤ ρ → ρ ≤ 1 → ‖W‖ ≤ R → ‖Y‖ ≤ R →
      PacketWindow R M ψ →
      ‖packetTest lam Φ (localTime sc Cr c) (sv * ρ) (localVelocity sv V W)
        (localPosition sv sc Cr V X c Y) ψ
        (fun v => f v - ∑ i ∈ G,
          co i * timeAtom lam Cr (sv * s) Φ (Vi i) (Xi i) (η i) v)‖ ≤
          C * (lam * (sc * sv ^ 2)) ^ (-P) * N ∧
      ∀ (F : Finset (Fin n)), F ⊆ G → ∀ (T : ℝ), 2 ≤ T → ∀ k : ℕ,
        ‖packetTest lam Φ (localTime sc Cr c) (sv * ρ) (localVelocity sv V W)
          (localPosition sv sc Cr V X c Y) ψ (fun v =>
          ∑ i ∈ F.filter (fun i => T * ((sc * sv) * s) ≤
            ‖localPosition sv sc Cr V X c Y - Xi i -
              (localTime sc Cr c - Cr) • Vi i‖),
            co i * timeAtom lam Cr (sv * s) Φ (Vi i) (Xi i) (η i) v)‖ ≤
          H k * T ^ (-((k : ℝ) + 1)) * N

/-- Central trimming is exact for the original synthesis, and its canonical
coefficients are literal tests of that same synthesis. The source cutoff
uses only the input support constants, never the output center radius. -/
theorem central_cut_of_physical_decomposition
    {n₀ : ℕ} (F₀ : Finset (Fin n₀))
    (V₀ X₀ : Fin n₀ → E2) (η₀ : Fin n₀ → E2 → ℂ) (co₀ : Fin n₀ → ℂ)
    {R Rη Rdec D C Q B P lam sv sc Cr s s₀ N : ℝ}
    {J : ℕ} {H M : ℕ → ℝ} (V X : E2) (Φ : ℝ → E2 → E2 → ℝ)
    (hR : 1 ≤ R) (hRη : 0 ≤ Rη) (hRR : R ≤ Rdec)
    (hsv : 0 < sv) (hs : 0 < s) (hs1 : s ≤ 1)
    (hs₀ : 0 < s₀) (hs₀sv : s₀ ≤ sv)
    (hη₀ : ∀ i ∈ F₀, ∀ z, η₀ i z ≠ 0 → ‖z‖ ≤ Rη)
    (hd : HasPhysicalFiniteDecomposition Rdec D C Q B P J H M lam sv sc Cr s V X Φ
      (velocityCutInput F₀ lam s₀ Φ V₀ X₀ η₀ co₀ V sv (cutSourceRadius R Rη)) N) :
    HasCentralPhysicalCut R D C Q B P J H M lam sv sc Cr s V X Φ
      (fun v => ∑ i ∈ F₀, co₀ i * rootAtom lam s₀ Φ (V₀ i) (X₀ i) (η₀ i) v) N := by
  classical
  obtain ⟨n, Vi, Xi, η, co, col, hn, hsep, hwin, hco, henergy, hfloor, htest⟩ := hd
  let G := Finset.univ.filter (fun i => ‖Vi i - V‖ ≤ (2 * R + 4) * sv)
  have hG (i : Fin n) : i ∈ G ↔ ‖Vi i - V‖ ≤ (2 * R + 4) * sv := by
    simp [G]
  have hssv : sv * s ≤ sv := by simpa using mul_le_mul_of_nonneg_left hs1 hsv.le
  refine ⟨n, Vi, Xi, η, co, col, G, hG, hn, hsep, hwin, ?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨(hco i).1, ?_⟩
    have h := canonical_coefficient_velocity_localize F₀ G lam (1 / 2) Cr C Φ
      V₀ X₀ η₀ co₀ Vi Xi η co V hs₀ (mul_pos hsv hs) hs₀sv hssv hRη hη₀
      (fun j _ => (hwin j).2.2.2.1) (fun j hj => (hG j).mp hj)
      (by dsimp [cutSourceRadius]; linarith)
      (fun j _ => (hco j).2)
    simpa only [rootAtom, Submission.Obl.br3_mixed_packet_decay_and_tails.atom, timeAtom] using h i hi
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
      (fun i _ _ => sq_nonneg ‖co i‖)).trans henergy
  · exact fun i _ => hfloor i
  · intro c ρ W Y ψ hc hsρ hρ1 hW hY hψ
    have hρ : 0 < ρ := hs.trans_le hsρ
    have hρsv : sv * ρ ≤ sv := by simpa using mul_le_mul_of_nonneg_left hρ1 hsv.le
    have hψdec : PacketWindow Rdec M ψ :=
      ⟨hψ.1, fun z hz => (hψ.2.1 z hz).trans hRR, hψ.2.2⟩
    have hWphys : ‖localVelocity sv V W - V‖ ≤ R * sv := by
      simpa [localVelocity, norm_smul, Real.norm_eq_abs, abs_of_pos hsv, mul_comm]
        using mul_le_mul_of_nonneg_left hW hsv.le
    have ht := htest c ρ W Y ψ hc hsρ hρ1 (hW.trans hRR) (hY.trans hRR) hψdec
    constructor
    · have heq := packetTest_localized_error F₀ Finset.univ lam (1 / 2) Cr
        (localTime sc Cr c) Φ V₀ X₀ Vi Xi η₀ η co₀ co
        (localVelocity sv V W) (localPosition sv sc Cr V X c Y) V ψ
        hs₀ (mul_pos hsv hs) (mul_pos hsv hρ) hs₀sv hssv hρsv hRη
        (by norm_num : (0 : ℝ) ≤ 4) (by linarith : 0 ≤ R) hη₀
        (fun i _ => (hwin i).2.2.2.1) hψ.2.1 hWphys
        (by dsimp [cutSourceRadius]; linarith : R + R + Rη ≤ cutSourceRadius R Rη)
        (by linarith : R + R + 4 ≤ 2 * R + 4)
      change ‖packetTest lam Φ (localTime sc Cr c) (sv * ρ) (localVelocity sv V W)
        (localPosition sv sc Cr V X c Y) ψ (fun v =>
          (∑ i ∈ F₀, co₀ i * rootAtom lam s₀ Φ (V₀ i) (X₀ i) (η₀ i) v) -
          ∑ i ∈ G, co i * timeAtom lam Cr (sv * s) Φ (Vi i) (Xi i) (η i) v)‖ ≤ _
      simpa only [rootAtom, Submission.Obl.br3_mixed_packet_decay_and_tails.atom, timeAtom, velocityCutInput, G] using
        heq ▸ ht.1
    · intro F _ T hT k
      exact ht.2 F T hT k

/-- Uniform constants for a genuine cut of the original finite synthesis.
The input norm is that of the literal fixed-margin velocity restriction;
all retained canonical tests and all output errors use the original input. -/
theorem uniform_central_cut (R Rη a₀ a₁ A P : ℝ)
    (hR : 1 ≤ R) (hRη : 0 ≤ Rη) (ha₀ : 0 < a₀) (hA : 1 ≤ A) (hP : 0 < P)
    (M : ℕ → ℝ) :
    ∃ (D C Q B : ℝ) (J : ℕ) (H : ℕ → ℝ),
      cutInputRadius R Rη ≤ D ∧ 1 ≤ D ∧ 0 < C ∧ 0 ≤ Q ∧ 0 ≤ B ∧ 0 < J ∧
      (∀ k, 0 ≤ H k) ∧
      ∀ (lam sv sc Cr : ℝ) (V X : E2),
      0 < sv → sv ≤ 1 → 0 < sc → sc ≤ 1 → Cr ∈ Set.Icc (sc / 2) (1 - sc / 2) →
      2 ≤ lam * (sc * sv ^ 2) →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ), PhaseHyp a₀ a₁ A σ ζ Φ →
      ∀ s : ℝ, s = (lam * (sc * sv ^ 2)) ^ (-(1 : ℝ) / 2) →
      ∀ s₀ : ℝ, 0 < s₀ → s₀ ≤ sv →
      ∀ (n₀ : ℕ) (F₀ : Finset (Fin n₀)) (V₀ X₀ : Fin n₀ → E2)
        (η₀ : Fin n₀ → E2 → ℂ) (co₀ : Fin n₀ → ℂ),
      (∀ i ∈ F₀, Continuous (η₀ i) ∧ ∀ z, η₀ i z ≠ 0 → ‖z‖ ≤ Rη) →
      let fJ := velocityCutInput F₀ lam s₀ Φ V₀ X₀ η₀ co₀ V sv (cutSourceRadius R Rη)
      HasCentralPhysicalCut R D C Q B P J H M lam sv sc Cr s V X Φ
        (fun v => ∑ i ∈ F₀, co₀ i * rootAtom lam s₀ Φ (V₀ i) (X₀ i) (η₀ i) v)
        (eLpNorm fJ 2 volume).toReal := by
  obtain ⟨D, C, Q, B, J, H, hRD, hD, hC, hQ, hB, hJ, hH, hcut⟩ :=
    uniform_cut_input_decomposition R Rη a₀ a₁ A P hR hRη ha₀ hA hP M
  refine ⟨D, C, Q, B, J, H, hRD, hD, hC, hQ, hB, hJ, hH, ?_⟩
  intro lam sv sc Cr V X hsv hsv1 hsc hsc1 hCr hlam σ hσ ζ Φ hphase s hs
    s₀ hs₀ hs₀sv n₀ F₀ V₀ X₀ η₀ co₀ hη₀
  have hd := hcut lam sv sc Cr V X hsv hsv1 hsc hsc1 hCr hlam σ hσ ζ Φ hphase s hs
    s₀ hs₀ hs₀sv n₀ F₀ V₀ X₀ η₀ co₀ hη₀
  have hspos : 0 < s := by
    rw [hs]
    exact Real.rpow_pos_of_pos (by linarith) _
  have hs1 : s ≤ 1 := by
    rw [hs]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  exact central_cut_of_physical_decomposition F₀ V₀ X₀ η₀ co₀ V X Φ hR hRη
    (by dsimp [cutInputRadius, cutSourceRadius]; linarith) hsv hspos hs1 hs₀ hs₀sv
    (fun i hi => (hη₀ i hi).2) hd.2.2.1

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
