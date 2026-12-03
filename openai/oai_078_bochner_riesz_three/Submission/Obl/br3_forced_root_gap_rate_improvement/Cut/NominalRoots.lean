-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalRoots.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit ea120450f9e27651f62b72ef22b3371b5123e35f, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalRoots.lean.
The underlying packet model is imported from accepted o110 through aliases.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalPairing
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PhysicalAtoms

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

/-- Earlier physical source positions are normalized at their OWN anchor. -/
noncomputable def nominalRootPosition (sv sc : ℝ) (X Xi : E2) : E2 :=
  (sc * sv)⁻¹ • (Xi - X)

theorem rootPosition_nominalRootPosition {sv sc : ℝ} (hsv : 0 < sv) (hsc : 0 < sc)
    (X Xi : E2) : X + (sc * sv) • nominalRootPosition sv sc X Xi = Xi := by
  simp only [nominalRootPosition, smul_smul, mul_inv_cancel₀ (mul_pos hsc hsv).ne', one_smul]
  abel

/-- Normalize a literal retained physical family. The injection can be the
enumeration of ANY later retained subset of the original decomposition. -/
noncomputable def normalizedPhysicalRoots {n m J : ℕ} (ι : Fin m → Fin n)
    (sv sc : ℝ) (V X : E2) (Vi Xi : Fin n → E2) (η : Fin n → E2 → ℂ)
    (co : Fin n → ℂ) (col : Fin n → Fin J) : NominalRootData where
  n := m
  V := fun i => nominalLocalVelocity sv V (Vi (ι i))
  X := fun i => nominalRootPosition sv sc X (Xi (ι i))
  η := fun i => η (ι i)
  co := fun i => co (ι i)
  col := fun i => (col (ι i)).val

/-- Actual physical natural separation and window bounds imply the root
part of the localized class. No normalized geometry is assumed. -/
theorem normalizedPhysicalRoots_atomsIn {n m J : ℕ} (ι : Fin m → Fin n)
    (hι : Function.Injective ι) {sv sc : ℝ} (hsv : 0 < sv) (hsc : 0 < sc)
    (V X : E2) (Vi Xi : Fin n → E2) (η : Fin n → E2 → ℂ)
    (co : Fin n → ℂ) (col : Fin n → Fin J) (B : ClassBounds) (s D : ℝ)
    (hJ : J ≤ B.J) (hD : D ≤ B.R) (h4 : 4 ≤ B.R)
    (hM : ∀ k, D ^ (k + 1) * (Nat.factorial k : ℝ) ^ 5 ≤ B.M k)
    (hsep : ∀ i j, ι i ≠ ι j → col (ι i) = col (ι j) →
      sv * s ≤ ‖Vi (ι i) - Vi (ι j)‖ ∨ (sc * sv) * s ≤ ‖Xi (ι i) - Xi (ι j)‖)
    (hwin : ∀ i, ‖Vi (ι i) - V‖ ≤ D * sv ∧ ‖Xi (ι i) - X‖ ≤ D * (sc * sv) ∧
      PacketWindow 4 (fun k => D ^ (k + 1) * (Nat.factorial k : ℝ) ^ 5) (η (ι i))) :
    (normalizedPhysicalRoots ι sv sc V X Vi Xi η co col).AtomsIn B s := by
  dsimp only [NominalRootData.AtomsIn, normalizedPhysicalRoots]
  have hsx : 0 < sc * sv := mul_pos hsc hsv
  have hv (i j : Fin m) :
      nominalLocalVelocity sv V (Vi (ι i)) - nominalLocalVelocity sv V (Vi (ι j)) =
        sv⁻¹ • (Vi (ι i) - Vi (ι j)) := by
    dsimp [nominalLocalVelocity]
    module
  have hx (i j : Fin m) :
      nominalRootPosition sv sc X (Xi (ι i)) - nominalRootPosition sv sc X (Xi (ι j)) =
        (sc * sv)⁻¹ • (Xi (ι i) - Xi (ι j)) := by
    dsimp [nominalRootPosition]
    module
  refine ⟨fun i => (col (ι i)).isLt.trans_le hJ, ?_, ?_⟩
  · intro i j hij hcol
    have hi : ι i ≠ ι j := fun h => hij (hι h)
    have hc : col (ι i) = col (ι j) := Fin.ext hcol
    obtain h | h := hsep i j hi hc
    · left
      rw [hv, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsv, le_inv_mul_iff₀ hsv]
      exact h
    · right
      rw [hx, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsx, le_inv_mul_iff₀ hsx]
      exact h
  · intro i
    refine ⟨?_, ?_, (hwin i).2.2.1, fun v hv => ((hwin i).2.2.2.1 v hv).trans h4,
      fun k v => ((hwin i).2.2.2.2 k v).trans (hM k)⟩
    · change ‖sv⁻¹ • (Vi (ι i) - V)‖ ≤ B.R
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsv, inv_mul_le_iff₀ hsv]
      exact (hwin i).1.trans (by nlinarith only [hD, hsv])
    · change ‖(sc * sv)⁻¹ • (Xi (ι i) - X)‖ ≤ B.R
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsx, inv_mul_le_iff₀ hsx]
      exact (hwin i).2.1.trans (by nlinarith only [hD, hsx])

/-- The whole reindexed root synthesis is EXACTLY the normalized retained
physical synthesis, including the coefficients and phase modulation. -/
theorem normalizedPhysicalRoots_input {n m J : ℕ} (ι : Fin m → Fin n)
    (S : PacketSystem) (r bstar Cr : ℝ) (V X : E2)
    (Vi Xi : Fin n → E2) (η : Fin n → E2 → ℂ) (co : Fin n → ℂ) (col : Fin n → Fin J)
    (he : 0 < S.ε) (hlam : 0 < S.lam) (s : ℝ)
    (hs : s = (S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ (-(1 : ℝ) / 2))
    {l : ℕ} (obs : Fin l → Fin S.m) (scol : Fin l → ℕ) :
    let R := normalizedPhysicalRoots ι (S.ε ^ bstar) (S.ε ^ r) V X Vi Xi η co col
    ((PacketSystem.nominalLocalize S) r bstar Cr V X obs R scol).input =
      normalizedLocalInput (S.ε ^ bstar) V (fun v => S.lam * S.Φ Cr X v)
        (fun v => ∑ i : Fin m, co (ι i) * timeAtom S.lam Cr (S.ε ^ bstar * s) S.Φ
          (Vi (ι i)) (Xi (ι i)) (η (ι i)) v) := by
  have hsv : 0 < S.ε ^ bstar := Real.rpow_pos_of_pos he _
  have hsc : 0 < S.ε ^ r := Real.rpow_pos_of_pos he _
  have hs0 : 0 < s := by rw [hs]; positivity
  have hh := normalized_timeSynthesis Finset.univ S.Φ S.lam hsv hsc hs0 Cr V X
    (fun i => nominalLocalVelocity (S.ε ^ bstar) V (Vi (ι i)))
    (fun i => nominalRootPosition (S.ε ^ bstar) (S.ε ^ r) X (Xi (ι i)))
    (fun i => η (ι i)) (fun i => co (ι i))
  simp only [localVelocity_nominalLocalVelocity hsv,
    rootPosition_nominalRootPosition hsv hsc] at hh
  dsimp only [PacketSystem.input, PacketSystem.nominalLocalize, normalizedPhysicalRoots,
    PacketSystem.ρ0]
  rw [← hs]
  funext v
  simpa only [synth, rootAtom, Submission.Obl.br3_mixed_packet_decay_and_tails.atom, mul_assoc] using congrFun hh.symm v

noncomputable def retainedEnumeration {n : ℕ} (G : Finset (Fin n)) :
    Fin (Fintype.card G) → Fin n := fun i => ((Fintype.equivFin G).symm i).val

theorem retainedEnumeration_mem {n : ℕ} (G : Finset (Fin n)) (i : Fin (Fintype.card G)) :
    retainedEnumeration G i ∈ G := ((Fintype.equivFin G).symm i).property

theorem retainedEnumeration_injective {n : ℕ} (G : Finset (Fin n)) :
    Function.Injective (retainedEnumeration G) := by
  intro i j hij
  exact (Fintype.equivFin G).symm.injective (Subtype.ext hij)

theorem retainedEnumeration_surjective_on {n : ℕ} (G : Finset (Fin n))
    (i : Fin n) (hi : i ∈ G) : ∃ j, retainedEnumeration G j = i := by
  exact ⟨Fintype.equivFin G ⟨i, hi⟩, congrArg Subtype.val ((Fintype.equivFin G).symm_apply_apply _)⟩

theorem sum_retainedEnumeration {n : ℕ} (G : Finset (Fin n))
    {A : Type*} [AddCommMonoid A] (f : Fin n → A) :
    (∑ i, f (retainedEnumeration G i)) = ∑ i ∈ G, f i := by
  calc
    _ = ∑ i : G, f i.val := (Fintype.equivFin G).symm.sum_comp (fun i : G => f i.val)
    _ = _ := Finset.sum_coe_sort G f

/-- The literal finite set retained by a physical cut supplies the new
root alphabet. Empty sets are allowed; no dummy atom is inserted. -/
noncomputable def normalizedRetainedRoots {n J : ℕ} (G : Finset (Fin n))
    (sv sc : ℝ) (V X : E2) (Vi Xi : Fin n → E2) (η : Fin n → E2 → ℂ)
    (co : Fin n → ℂ) (col : Fin n → Fin J) : NominalRootData :=
  normalizedPhysicalRoots (retainedEnumeration G) sv sc V X Vi Xi η co col

theorem normalizedRetainedRoots_atomsIn {n J : ℕ} (G : Finset (Fin n))
    {sv sc : ℝ} (hsv : 0 < sv) (hsc : 0 < sc)
    (V X : E2) (Vi Xi : Fin n → E2) (η : Fin n → E2 → ℂ)
    (co : Fin n → ℂ) (col : Fin n → Fin J) (B : ClassBounds) (s D : ℝ)
    (hJ : J ≤ B.J) (hD : D ≤ B.R) (h4 : 4 ≤ B.R)
    (hM : ∀ k, D ^ (k + 1) * (Nat.factorial k : ℝ) ^ 5 ≤ B.M k)
    (hsep : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → col i = col j →
      sv * s ≤ ‖Vi i - Vi j‖ ∨ (sc * sv) * s ≤ ‖Xi i - Xi j‖)
    (hwin : ∀ i ∈ G, ‖Vi i - V‖ ≤ D * sv ∧ ‖Xi i - X‖ ≤ D * (sc * sv) ∧
      PacketWindow 4 (fun k => D ^ (k + 1) * (Nat.factorial k : ℝ) ^ 5) (η i)) :
    (normalizedRetainedRoots G sv sc V X Vi Xi η co col).AtomsIn B s :=
  normalizedPhysicalRoots_atomsIn (retainedEnumeration G) (retainedEnumeration_injective G)
    hsv hsc V X Vi Xi η co col B s D hJ hD h4 hM
    (fun i j hij hc => hsep _ (retainedEnumeration_mem G i) _ (retainedEnumeration_mem G j) hij hc)
    (fun i => hwin _ (retainedEnumeration_mem G i))

theorem normalizedRetainedRoots_energy {n J : ℕ} (G : Finset (Fin n))
    (sv sc : ℝ) (V X : E2) (Vi Xi : Fin n → E2) (η : Fin n → E2 → ℂ)
    (co : Fin n → ℂ) (col : Fin n → Fin J) :
    (∑ i, ‖(normalizedRetainedRoots G sv sc V X Vi Xi η co col).co i‖ ^ 2) =
      ∑ i ∈ G, ‖co i‖ ^ 2 := sum_retainedEnumeration G (fun i => ‖co i‖ ^ 2)

theorem normalizedRetainedRoots_input {n J : ℕ} (G : Finset (Fin n))
    (S : PacketSystem) (r bstar Cr : ℝ) (V X : E2)
    (Vi Xi : Fin n → E2) (η : Fin n → E2 → ℂ) (co : Fin n → ℂ) (col : Fin n → Fin J)
    (he : 0 < S.ε) (hlam : 0 < S.lam) (s : ℝ)
    (hs : s = (S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ (-(1 : ℝ) / 2))
    {l : ℕ} (obs : Fin l → Fin S.m) (scol : Fin l → ℕ) :
    let R := normalizedRetainedRoots G (S.ε ^ bstar) (S.ε ^ r) V X Vi Xi η co col
    ((PacketSystem.nominalLocalize S) r bstar Cr V X obs R scol).input =
      normalizedLocalInput (S.ε ^ bstar) V (fun v => S.lam * S.Φ Cr X v)
        (fun v => ∑ i ∈ G, co i * timeAtom S.lam Cr (S.ε ^ bstar * s) S.Φ
          (Vi i) (Xi i) (η i) v) := by
  have hh := normalizedPhysicalRoots_input (retainedEnumeration G) S r bstar Cr V X
    Vi Xi η co col he hlam s hs obs scol
  have hsum : (fun v => ∑ i, co (retainedEnumeration G i) *
      timeAtom S.lam Cr (S.ε ^ bstar * s) S.Φ (Vi (retainedEnumeration G i))
        (Xi (retainedEnumeration G i)) (η (retainedEnumeration G i)) v) =
      fun v => ∑ i ∈ G, co i * timeAtom S.lam Cr (S.ε ^ bstar * s) S.Φ (Vi i) (Xi i) (η i) v := by
    funext v
    exact sum_retainedEnumeration G (A := ℂ)
      (fun i => co i * timeAtom S.lam Cr (S.ε ^ bstar * s) S.Φ (Vi i) (Xi i) (η i) v)
  exact hh.trans (congrArg (normalizedLocalInput (S.ε ^ bstar) V (fun v => S.lam * S.Φ Cr X v)) hsum)

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
