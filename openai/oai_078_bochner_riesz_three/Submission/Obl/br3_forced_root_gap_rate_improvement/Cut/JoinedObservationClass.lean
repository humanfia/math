-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/JoinedObservationClass.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/JoinedObservationClass.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ObservationClass
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.TransportedLocalizers

/-! All localizer families at one cut form observations in one fixed valid
class. Time-dependent anchor shear and the union over every localizer are
included in the construction. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

noncomputable def transportedLocalizerColorCount (Jloc Jatom : ℕ) (D : ℝ) : ℕ :=
  ⌈(((Jloc * 104976 + 1 : ℕ) : ℝ) * (8 * (2 * D + 1) + 2) ^ 4) *
    (((Jatom * 104976 + 1 : ℕ) : ℝ) * 10000)⌉₊ + 1

def PacketSystem.withSites (S : PacketSystem) (r : ℝ) {m : ℕ} (c : Fin m → ℝ)
    (W Y : Fin m → E2) (ψ : Fin m → E2 → ℂ) (col : Fin m → ℕ) : PacketSystem :=
  { S with t := r, m := m, c := c, W := W, Y := Y, ψ := ψ, scol := col }

theorem joined_canonical_observation_class {B : ClassBounds} {S : PacketSystem}
    (hS : S.InClass B) (Dobs Dloc : ℝ) (hDloc : 0 ≤ Dloc)
    {m l Jloc Jatom : ℕ} (r : ℝ) (Cr : ℤ → ℝ)
    (loc : Fin m → Fin l) (time : Fin l → ℤ)
    (lcol : Fin l → Fin Jloc) (acol : Fin m → Fin Jatom)
    (W Y : Fin m → E2) (VC XC : Fin l → E2) (ψ : Fin m → E2 → ℂ)
    {sv sx : ℝ} (hsv : 0 < sv) (hsx : 0 < sx)
    (hrlo : B.tlo ≤ r) (hrHP : r ≤ S.HP)
    (hρsv : (PacketSystem.atDuration S r).ρt ≤ sv) (hσsx : (PacketSystem.atDuration S r).σt ≤ sx)
    (hbalance : (PacketSystem.atDuration S r).σt * sv = (PacketSystem.atDuration S r).ρt * sx)
    (hCr : ∀ j, Cr (time j) ∈ Set.Icc (0 : ℝ) 1)
    (hbox : ∀ j, (PacketSystem.atDuration S r).box (Cr (time j)) = time j)
    (hobs : ∀ i, ‖W i‖ ≤ Dobs ∧ ‖Y i‖ ≤ Dobs)
    (hψ : ∀ i, PacketWindow 100
      (fun k => (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10) (ψ i))
    (hlsep : ∀ j j', j ≠ j' → time j = time j' → lcol j = lcol j' →
      sv ≤ ‖VC j - VC j'‖ ∨ sx ≤ ‖XC j - XC j'‖)
    (hasep : ∀ i j, i ≠ j → loc i = loc j → acol i = acol j →
      (PacketSystem.atDuration S r).ρt ≤ ‖W i - W j‖ ∨ (PacketSystem.atDuration S r).σt ≤ ‖Y i - Y j‖)
    (hcenters : ∀ i, ‖W i - VC (loc i)‖ ≤ Dloc * sv ∧
      ‖Y i - XC (loc i)‖ ≤ Dloc * sx) :
    ∃ f : Fin m → Fin (transportedLocalizerColorCount Jloc Jatom Dloc),
      (PacketSystem.withSites S r (fun i => Cr (time (loc i))) W Y ψ (fun i => (f i).val)).InClass
        (ClassBounds.withCanonicalTests B Dobs (transportedLocalizerColorCount Jloc Jatom Dloc)) := by
  obtain ⟨he, he1, hlam, hHlo, hHhi, _, _, hphase, hcol, hrootsep, hroot, _, _, _⟩ := hS
  let T := PacketSystem.atDuration S r
  let d : ℤ → ℝ := fun τ => T.boxCenter τ - Cr τ
  have hboxT (j : Fin l) : T.box (Cr (time j)) = time j := hbox j
  have hlampos : 0 < T.lam := by change 0 < S.lam; linarith
  have hρ : 0 < T.ρt := mul_pos (Real.rpow_pos_of_pos hlampos _) (Real.rpow_pos_of_pos he _)
  have hσ : 0 < T.σt := mul_pos (Real.rpow_pos_of_pos hlampos _) (Real.rpow_pos_of_pos he _)
  have hd (τ : ℤ) (hτ : ∃ j, time j = τ) : |d τ| * T.ρt ≤ T.σt ∧ |d τ| * sv ≤ sx := by
    obtain ⟨j, rfl⟩ := hτ
    have hdn : |d (time j)| * T.ρt ≤ T.σt := by
      change |T.boxCenter (time j) - Cr (time j)| * T.ρt ≤ T.σt
      have hh := PacketSystem.box_anchor_natural T he hlampos (hCr j)
      rw [hboxT j] at hh
      exact hh
    refine ⟨hdn, ?_⟩
    apply (mul_le_mul_iff_right₀ hρ).mp
    calc
      T.ρt * (|d (time j)| * sv) = (|d (time j)| * T.ρt) * sv := by ring
      _ ≤ T.σt * sv := mul_le_mul_of_nonneg_right hdn hsv.le
      _ = T.ρt * sx := hbalance
  obtain ⟨f, hf⟩ := color_transported_localizer_union loc time d lcol acol W Y VC XC
    hρ hσ hsv hsx hρsv hσsx hDloc hd hlsep hasep hcenters
  refine ⟨f, he, he1, hlam, hHlo, hHhi, hrlo, hrHP, hphase, ?_, hrootsep, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := hcol i
    change S.col i < B.J + (transportedLocalizerColorCount Jloc Jatom Dloc * 104976 + 1)
    omega
  · intro i
    obtain ⟨hV, hX, hsm, hsupp, hjets⟩ := hroot i
    refine ⟨hV.trans (le_max_left _ _), hX.trans (le_max_left _ _), hsm,
      (fun v hv => (hsupp v hv).trans (le_max_left _ _)), ?_⟩
    intro k v
    exact (hjets k v).trans (le_max_left _ _)
  · intro i
    have hi := (f i).isLt
    change (f i).val < transportedLocalizerColorCount Jloc Jatom Dloc at hi
    change (f i).val < B.J + (transportedLocalizerColorCount Jloc Jatom Dloc * 104976 + 1)
    omega
  · intro i j hij hcolor hsamebox
    have htime : time (loc i) = time (loc j) := by
      change T.box (Cr (time (loc i))) = T.box (Cr (time (loc j))) at hsamebox
      simpa only [hboxT (loc i), hboxT (loc j)] using hsamebox
    rcases hf i j hij htime (Fin.ext hcolor) with hv | hx
    · exact Or.inl hv
    · right
      change T.σt ≤ ‖(Y i + (T.boxCenter (T.box (Cr (time (loc i)))) - Cr (time (loc i))) • W i) -
        (Y j + (T.boxCenter (T.box (Cr (time (loc j)))) - Cr (time (loc j))) • W j)‖
      simpa only [d, hboxT (loc i), hboxT (loc j)] using hx
  · intro i
    obtain ⟨hsm, hsupp, hjets⟩ := hψ i
    have hD : Dobs ≤ max B.R (max Dobs 100) := (le_max_left _ _).trans (le_max_right _ _)
    have h100 : (100 : ℝ) ≤ max B.R (max Dobs 100) :=
      (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨hCr (loc i), (hobs i).1.trans hD, (hobs i).2.trans hD, hsm,
      (fun v hv => (hsupp v hv).trans h100), ?_⟩
    intro k v
    exact (hjets k v).trans (le_max_right _ _)

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
