-- Adapted from this LOT tree, obligation o060, session x0568, commit d286eaef7fc8a792cb438b28444aef30f52fd5f2
-- Source: Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Direct/EarlierCoverMetadata.lean
-- Earlier attributions retained; existing owned canonical-score/refinement and
-- reference-cap modules are imported in place of duplicated local lemmas.

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.ReferenceCaps
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.LocalScales
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Fixed.CanonicalCoverMetadata
import Submission.Lib.BR3PacketAssembly.TimeBoxes

/- Adapted from this LOT tree, o150 x0544 at4282d90,
FiniteCut/EarlierComparison.lean, adding exact frame/parent metadata.
Original attributions: LOT o133 x0474,
270e36b1bcdeda3392531c0a2273622a918162ae, EarlierComparison.lean;
LOT o084 x0308, 449941407bfa856d87b27f81b0263c1cc300be81,
Submission/Obl/br3_gevrey_unit_population_moment/Packet/EarlierComparison.lean.
The accepted time-box API is imported, never duplicated. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Fixed

open scoped BigOperators Classical
open Submission.Obl.br3_packet_preliminary_rate
open Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
open Submission.Lib.BR3PacketAssembly

/-- The finite geometric cover is fixed before the probability law. -/
theorem earlier_aperture_cover_metadata (S : PacketSystem) (he : 0 < S.ε)
    (r Cr b₀ : ℝ) (V X : E2) (Vi Xi : Fin S.m → E2)
    (ht : S.t = r) (hc : ∀ i, S.c i = Cr) (hCr : Cr ∈ Set.Icc (0 : ℝ) 1)
    (hV : ∀ i, S.W i = localVelocity (S.ε ^ b₀) V (Vi i))
    (hX : ∀ i, S.Y i = localVelocity (S.ε ^ r * S.ε ^ b₀) X (Xi i))
    (hb₀ : 0 ≤ b₀) {k : ℕ} (U : Fin k → E2 →ₗᵢ[ℝ] E2) (z w : Fin k → E2)
    (b a : Fin k → ℝ)
    (hshape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ ((PacketSystem.HP S) - r - 2 * b₀) / 2) :
    ∃ D : Fin k × (Bool × Bool) → Aperture,
      (∀ j tag, (D (j, tag)).U = U j) ∧
      (∀ j tag, (D (j, tag)).b = b₀ + b j) ∧
      (∀ j tag, (D (j, tag)).a = b₀ + a j) ∧
      (∀ j tag, (PacketSystem.Admissible S) (D (j, tag))) ∧
      ∀ i j, InRect (U j) (z j) (S.ε ^ b j) (S.ε ^ a j) (Vi i) →
        InRect (U j) (w j) (S.ε ^ b j) (S.ε ^ a j) (Xi i) →
        ∃ tag, (PacketSystem.Compat S) i (D (j, tag)) := by
  classical
  let sv := S.ε ^ b₀
  let sc := S.ε ^ r
  let d := (PacketSystem.boxCenter S) ((PacketSystem.box S) Cr) - Cr
  have hsv : 0 < sv := Real.rpow_pos_of_pos he _
  have hsc : 0 < sc := Real.rpow_pos_of_pos he _
  have hshift : |d| ≤ sc := by
    calc
      _ = |Cr - (PacketSystem.boxCenter S) ((PacketSystem.box S) Cr)| := abs_sub_comm _ _
      _ ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ (PacketSystem.nt S) := TimeBoxes.dist_center_le (PacketSystem.nt S) hCr
      _ ≤ 1 / (2 : ℝ) ^ (PacketSystem.nt S) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ S.ε ^ S.t := TimeBoxes.width_le he S.t
      _ = _ := by rw [ht]
  have hcover (j : Fin k) := reference_cap_four_cover (U j)
    (localVelocity sv V (z j)) (localVelocity (sc * sv) X (w j))
    (B := sv * S.ε ^ b j) (A := sv * S.ε ^ a j) hshift
  choose centers hcenters using hcover
  let D : Fin k × (Bool × Bool) → Aperture := fun jt =>
    ⟨(PacketSystem.box S) Cr, U jt.1, localVelocity sv V (z jt.1), centers jt.1 jt.2,
      b₀ + b jt.1, b₀ + a jt.1⟩
  refine ⟨D, (fun _ _ => rfl), (fun _ _ => rfl), (fun _ _ => rfl), ?_, ?_⟩
  · intro j tag
    change 0 ≤ b₀ + b j ∧ b₀ + b j ≤ b₀ + a j ∧
      b₀ + a j ≤ ((PacketSystem.HP S) - S.t) / 2
    obtain ⟨hb, hba, ha⟩ := hshape j
    rw [ht]
    constructor
    · linarith
    constructor <;> linarith
  · intro i j hv hx
    have hvp : InRect (U j) (localVelocity sv V (z j))
        (sv * S.ε ^ b j) (sv * S.ε ^ a j) (S.W i) := by
      rw [hV]
      exact (inRect_localVelocity hsv _ _ _ _ _ _).mpr hv
    have hxp : InRect (U j) (localVelocity (sc * sv) X (w j))
        ((sv * S.ε ^ b j) * sc) ((sv * S.ε ^ a j) * sc) (S.Y i) := by
      rw [hX, show (sv * S.ε ^ b j) * sc = (sc * sv) * S.ε ^ b j by ring,
        show (sv * S.ε ^ a j) * sc = (sc * sv) * S.ε ^ a j by ring]
      exact (inRect_localVelocity (mul_pos hsc hsv) _ _ _ _ _ _).mpr hx
    obtain ⟨tag, hposition⟩ := hcenters j (S.W i) (S.Y i) hvp hxp
    refine ⟨tag, ?_, ?_, ?_⟩
    · change (PacketSystem.box S) (S.c i) = (PacketSystem.box S) Cr
      rw [hc]
    · change InRect (U j) (localVelocity sv V (z j))
        (S.ε ^ (b₀ + b j)) (S.ε ^ (b₀ + a j)) (S.W i)
      simpa only [Real.rpow_add he] using hvp
    · change InRect (U j) (centers j tag)
        (S.ε ^ (b₀ + b j + S.t)) (S.ε ^ (b₀ + a j + S.t)) ((PacketSystem.refPos S) i)
      simpa only [PacketSystem.refPos, hc i, ht, Real.rpow_add he] using hposition


/-- The physical earlier endpoint query exposes the exact chosen frame,
the shifted depths and its parent column of the original root query. -/
theorem canonical_root_earlier_metadata (S : PacketSystem) (he : 0 < S.ε)
    (r Cr b₀ : ℝ) (V X : E2) (Vi Xi : Fin S.m → E2)
    (ht : S.t = r) (hc : ∀ i, S.c i = Cr) (hCr : Cr ∈ Set.Icc (0 : ℝ) 1)
    (hV : ∀ i, S.W i = localVelocity (S.ε ^ b₀) V (Vi i))
    (hX : ∀ i, S.Y i = localVelocity (S.ε ^ r * S.ε ^ b₀) X (Xi i))
    (hb₀ : 0 ≤ b₀) {C : ℝ} (hC : 0 < C) (co : Fin S.m → ℂ)
    (hco : ∀ i, co i = (C : ℂ) * S.pairing i S.input)
    {k : ℕ} (q : Fin S.m → Fin k → ℝ) (γ : ℝ)
    (U : Fin k → E2 →ₗᵢ[ℝ] E2) (z w : Fin k → E2) (b a : Fin k → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hqsum : (∑ i, ∑ j, q i j) = 1)
    (hshape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ (S.HP - r - 2 * b₀) / 2)
    (hsupp : ∀ i j, 0 < q i j → co i ≠ 0 ∧
      InRect (U j) (z j) (S.ε ^ b j) (S.ε ^ a j) (Vi i) ∧
      InRect (U j) (w j) (S.ε ^ b j) (S.ε ^ a j) (Xi i)) :
    ∃ (N : ℕ) (p : Fin S.m → Fin N → ℝ) (A : Fin N → Aperture)
      (parent : Fin N → Fin k),
      (∀ i, (∑ l, p i l) = ∑ j, q i j) ∧ S.EndpointLaw p A ∧
      (∀ l, (A l).U = U (parent l) ∧ (A l).b = b₀ + b (parent l) ∧
        (A l).a = b₀ + a (parent l)) ∧
      (∀ i l, 0 < p i l → 0 < q i (parent l)) ∧
      rootScoreNat q co γ S.ℓ b a ≤ S.scoreNat γ p A - b₀ * S.ℓ +
        3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 := by
  obtain ⟨D, hU, hb, ha, hadm, hcover⟩ := earlier_aperture_cover_metadata S he
    r Cr b₀ V X Vi Xi ht hc hCr hV hX hb₀ U z w b a hshape
  obtain ⟨N, p, A, parent, coverTag, hrows, hlaw, hap, hpos, hscore⟩ :=
    canonical_root_endpoint_of_cover_metadata S hC co hco q γ b₀ b a D hq hqsum
      (fun i j hij => (hsupp i j hij).1) hb ha hadm
      (fun i j hij => hcover i j (hsupp i j hij).2.1 (hsupp i j hij).2.2)
  refine ⟨N, p, A, parent, hrows, hlaw, ?_, hpos, ?_⟩
  · intro l
    rw [hap]
    exact ⟨hU _ _, hb _ _, ha _ _⟩
  · norm_num only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at hscore
    exact hscore

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Fixed
