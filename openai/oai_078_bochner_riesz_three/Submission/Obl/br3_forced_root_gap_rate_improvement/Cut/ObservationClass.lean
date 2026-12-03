-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/ObservationClass.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/ObservationClass.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Systems
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Atoms
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ShearColors
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.TimeBoxes

/-! Earlier canonical tests belong to one enlarged deterministic class.
The change from their physical anchor to the dyadic reference anchor is
handled by the proved finite recoloring, keeping the natural scales. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

noncomputable def ClassBounds.withCanonicalTests (B : ClassBounds) (D : ℝ) (J : ℕ) : ClassBounds :=
  { B with
    R := max B.R (max D 100)
    M := fun k => max (B.M k) ((100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10)
    J := B.J + (J * 104976 + 1) }

theorem ClassBounds.valid_withCanonicalTests {B : ClassBounds} (hB : B.Valid)
    (D : ℝ) (J : ℕ) : (ClassBounds.withCanonicalTests B D J).Valid := by
  obtain ⟨ha₀, htlo, htH, hHH, hR, hJ, hA⟩ := hB
  exact ⟨ha₀, htlo, htH, hHH, hR.trans (le_max_left _ _), by
    dsimp [withCanonicalTests]
    omega, hA⟩

def PacketSystem.atDuration (S : PacketSystem) (r : ℝ) : PacketSystem := { S with t := r }

def PacketSystem.withObservations (S : PacketSystem) (r Cr : ℝ) {m : ℕ}
    (W Y : Fin m → E2) (ψ : Fin m → E2 → ℂ) (col : Fin m → ℕ) : PacketSystem :=
  { S with t := r, m := m, c := fun _ => Cr, W := W, Y := Y, ψ := ψ, scol := col }

/-- Natural-scale separated canonical tests at one earlier anchor become
admissible observations in ONE enlarged class. The natural time-box bound
is proved for the literal dyadic reference anchor. -/
theorem canonical_observation_class {B : ClassBounds} {S : PacketSystem}
    (hS : S.InClass B) (D : ℝ) {J m : ℕ}
    (r Cr : ℝ) (W Y : Fin m → E2) (ψ : Fin m → E2 → ℂ) (col : Fin m → Fin J)
    (hrlo : B.tlo ≤ r) (hrHP : r ≤ S.HP) (hCr : Cr ∈ Set.Icc (0 : ℝ) 1)
    (hcenters : ∀ i, ‖W i‖ ≤ D ∧ ‖Y i‖ ≤ D)
    (hψ : ∀ i, PacketWindow 100
      (fun k => (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10) (ψ i))
    (hsep : ∀ i j, i ≠ j → col i = col j →
      (PacketSystem.atDuration S r).ρt ≤ ‖W i - W j‖ ∨ (PacketSystem.atDuration S r).σt ≤ ‖Y i - Y j‖) :
    ∃ f : Fin m → Fin (J * 104976 + 1),
      (PacketSystem.withObservations S r Cr W Y ψ (fun i => (f i).val)).InClass
        (ClassBounds.withCanonicalTests B D J) := by
  obtain ⟨he, he1, hlam, hHlo, hHhi, _, _, hphase, hcol, hrootsep, hroot, _, _, _⟩ := hS
  let T := PacketSystem.atDuration S r
  have hlampos : 0 < T.lam := by change 0 < S.lam; linarith
  have hanchor := PacketSystem.box_anchor_natural T he hlampos hCr
  have hρ : 0 < T.ρt := mul_pos (Real.rpow_pos_of_pos hlampos _)
    (Real.rpow_pos_of_pos he _)
  have hσ : 0 < T.σt := mul_pos (Real.rpow_pos_of_pos hlampos _)
    (Real.rpow_pos_of_pos he _)
  obtain ⟨f, hf⟩ := recolor_physical_anchor col W Y hρ hσ hanchor hsep
  refine ⟨f, he, he1, hlam, hHlo, hHhi, hrlo, hrHP, hphase, ?_, hrootsep, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := hcol i
    change S.col i < B.J + (J * 104976 + 1)
    omega
  · intro i
    obtain ⟨hV, hX, hsm, hsupp, hjets⟩ := hroot i
    refine ⟨hV.trans (le_max_left _ _), hX.trans (le_max_left _ _), hsm,
      (fun v hv => (hsupp v hv).trans (le_max_left _ _)), ?_⟩
    intro k v
    exact (hjets k v).trans (le_max_left _ _)
  · intro i
    have hi := (f i).isLt
    change (f i).val < B.J + (J * 104976 + 1)
    omega
  · intro i j hij hcolor _hbox
    have hcolor' : f i = f j := Fin.ext hcolor
    rcases hf i j hij hcolor' with hv | hx
    · exact Or.inl hv
    · right
      change T.σt ≤ ‖(Y i + (T.boxCenter (T.box Cr) - Cr) • W i) -
        (Y j + (T.boxCenter (T.box Cr) - Cr) • W j)‖
      exact hx
  · intro i
    obtain ⟨hsm, hsupp, hjets⟩ := hψ i
    have hD : D ≤ max B.R (max D 100) := (le_max_left _ _).trans (le_max_right _ _)
    have h100 : (100 : ℝ) ≤ max B.R (max D 100) :=
      (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨hCr, (hcenters i).1.trans hD, (hcenters i).2.trans hD, hsm,
      (fun v hv => (hsupp v hv).trans h100), ?_⟩
    intro k v
    exact (hjets k v).trans (le_max_right _ _)

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
