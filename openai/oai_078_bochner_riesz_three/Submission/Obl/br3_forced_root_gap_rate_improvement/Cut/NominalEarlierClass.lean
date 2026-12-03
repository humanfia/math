-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalEarlierClass.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 8b0fb5a611fa38c8138231c10a10de661d992ab0, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalEarlierClass.lean.
The packet model is the accepted o110 model via aliases.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalGrid
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.JoinedObservationClass
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.LocalScales

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

/-- All canonical earlier observations over the ACTUAL occupied nominal
grid form ONE fixed class. Coarse separation, anchor domain/box identities,
global center bounds and the two natural-scale comparisons are constructed
here; only the actual within-cut separation/window bounds are inputs. -/
theorem nominal_grid_canonical_observation_class {S : PacketSystem} {B : ClassBounds}
    (hB : B.Valid) (hS : S.InClass B) (r bstar D : ℝ) (hb : 0 ≤ bstar) (hD : 0 ≤ D)
    (hrlo : B.tlo ≤ r) (hrHP : r ≤ S.HP)
    (hlam : 1 ≤ S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2))
    {m l J : ℕ} (labels : Fin l → LocalizerGridLabel) (hlabels : Function.Injective labels)
    (hoccupied : ∀ j, labels j ∈ occupiedNominalGridLocalizers S.ε r (S.ε ^ bstar) S.c S.W S.Y)
    (loc : Fin m → Fin l) (col : Fin m → Fin J) (W Y : Fin m → E2) (ψ : Fin m → E2 → ℂ)
    (hψ : ∀ i, PacketWindow 100
      (fun k => (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10) (ψ i))
    (hsep : ∀ i j, i ≠ j → loc i = loc j → col i = col j →
      ((PacketSystem.atDuration S) r).ρt ≤ ‖W i - W j‖ ∨ ((PacketSystem.atDuration S) r).σt ≤ ‖Y i - Y j‖)
    (hcenters : ∀ i,
      ‖W i - gridLocalizerVelocity (S.ε ^ bstar) (labels (loc i))‖ ≤ D * S.ε ^ bstar ∧
      ‖Y i - nominalGridLocalizerPosition S.ε r (S.ε ^ bstar) (labels (loc i))‖ ≤
        D * (S.ε ^ r * S.ε ^ bstar)) :
    ∃ f : Fin m → Fin (transportedLocalizerColorCount 1 J D),
      ((PacketSystem.withSites S) r (fun i => nominalGridAnchor S.ε r (labels (loc i)).1) W Y ψ
        (fun i => (f i).val)).InClass
          ((ClassBounds.withCanonicalTests B) (2 * B.R + 2 + D) (transportedLocalizerColorCount 1 J D)) := by
  classical
  have he := hS.1
  have he1 := hS.2.1
  have hlamS : 0 < S.lam := by linarith [hS.2.2.1]
  have hr : 0 ≤ r := hB.2.1.le.trans hrlo
  have hsv : 0 < S.ε ^ bstar := Real.rpow_pos_of_pos he _
  have hsc : 0 < S.ε ^ r := Real.rpow_pos_of_pos he _
  have hsv1 : S.ε ^ bstar ≤ 1 := Real.rpow_le_one he.le he1.le hb
  have hsc1 : S.ε ^ r ≤ 1 := Real.rpow_le_one he.le he1.le hr
  have hsx1 : S.ε ^ r * S.ε ^ bstar ≤ 1 :=
    (mul_le_mul_of_nonneg_right hsc1 hsv.le).trans (by simpa using hsv1)
  let s := (S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ (-(1 : ℝ) / 2)
  have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlam (by norm_num)
  have hρeq : S.ε ^ bstar * s = ((PacketSystem.atDuration S) r).ρt := local_earlier_velocity_scale he hlamS r bstar
  have hσeq : (S.ε ^ r * S.ε ^ bstar) * s = ((PacketSystem.atDuration S) r).σt :=
    local_earlier_position_scale he hlamS r bstar
  have hρsv : ((PacketSystem.atDuration S) r).ρt ≤ S.ε ^ bstar := by
    rw [← hρeq]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs1 hsv.le
  have hσsx : ((PacketSystem.atDuration S) r).σt ≤ S.ε ^ r * S.ε ^ bstar := by
    rw [← hσeq]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs1 (mul_pos hsc hsv).le
  have hbalance : ((PacketSystem.atDuration S) r).σt * S.ε ^ bstar =
      ((PacketSystem.atDuration S) r).ρt * (S.ε ^ r * S.ε ^ bstar) := by rw [← hρeq, ← hσeq]; ring
  have hCr (j : Fin l) : nominalGridAnchor S.ε r (labels j).1 ∈ Set.Icc (0 : ℝ) 1 := by
    have h := NominalAnchor.containedAnchor_mem hsc1
      (TimeBoxes.center (TimeBoxes.exponent S.ε r) (labels j).1)
    change nominalGridAnchor S.ε r (labels j).1 ∈ Set.Icc (S.ε ^ r / 2) (1 - S.ε ^ r / 2) at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hbox (j : Fin l) :
      ((PacketSystem.atDuration S) r).box (nominalGridAnchor S.ε r (labels j).1) = (labels j).1 := by
    obtain ⟨O, _, hO⟩ := Finset.mem_image.mp (hoccupied j)
    have ht : TimeBoxes.box (TimeBoxes.exponent S.ε r) (S.c O) = (labels j).1 := congrArg Prod.fst hO
    have hh := nominalGridLocalizer_anchor_box he he1.le hr (hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O).1
    rw [ht] at hh
    exact hh
  have hsite (O : Fin S.m) : S.c O ∈ Set.Icc (0 : ℝ) 1 ∧ ‖S.W O‖ ≤ B.R ∧ ‖S.Y O‖ ≤ B.R := by
    have hh := hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O
    exact ⟨hh.1, hh.2.1, hh.2.2.1⟩
  have hglob (j : Fin l) := occupiedNominalGridLocalizers_centers_bounded he he1.le hr hsv hsv1
    S.c S.W S.Y hsite (labels j) (hoccupied j)
  have hobs (i : Fin m) : ‖W i‖ ≤ 2 * B.R + 2 + D ∧ ‖Y i‖ ≤ 2 * B.R + 2 + D := by
    constructor
    · have htri : ‖W i‖ ≤ ‖W i - gridLocalizerVelocity (S.ε ^ bstar) (labels (loc i))‖ +
          ‖gridLocalizerVelocity (S.ε ^ bstar) (labels (loc i))‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (W i - gridLocalizerVelocity (S.ε ^ bstar) (labels (loc i)))
          (gridLocalizerVelocity (S.ε ^ bstar) (labels (loc i)))
      have hc := (hcenters i).1.trans (mul_le_of_le_one_right hD hsv1)
      linarith only [htri, hc, (hglob (loc i)).1]
    · have htri : ‖Y i‖ ≤ ‖Y i - nominalGridLocalizerPosition S.ε r (S.ε ^ bstar) (labels (loc i))‖ +
          ‖nominalGridLocalizerPosition S.ε r (S.ε ^ bstar) (labels (loc i))‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (Y i - nominalGridLocalizerPosition S.ε r (S.ε ^ bstar) (labels (loc i)))
          (nominalGridLocalizerPosition S.ε r (S.ε ^ bstar) (labels (loc i)))
      have hc := (hcenters i).2.trans (mul_le_of_le_one_right hD hsx1)
      linarith only [htri, hc, (hglob (loc i)).2]
  exact joined_canonical_observation_class hS (2 * B.R + 2 + D) D hD r
    (nominalGridAnchor S.ε r) loc (fun j => (labels j).1) (fun _ => (0 : Fin 1)) col W Y
    (fun j => gridLocalizerVelocity (S.ε ^ bstar) (labels j))
    (fun j => nominalGridLocalizerPosition S.ε r (S.ε ^ bstar) (labels j)) ψ hsv (mul_pos hsc hsv)
    hrlo hrHP hρsv hσsx hbalance hCr hbox hobs hψ
    (fun j j' hne ht _ => nominalGridLocalizers_separated he hsv
      (fun h => hne (hlabels h)) ht) hsep hcenters

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
