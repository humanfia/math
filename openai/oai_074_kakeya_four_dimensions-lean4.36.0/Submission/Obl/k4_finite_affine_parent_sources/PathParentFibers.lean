-- Adapted from o232 (k4_finite_positive_prepared_models), session branches merged: x0891 1eea2098, x0807 96b53fe0, x0812 ed32fd12, x0923 e804508c; namespace and module path renamed to k4_finite_affine_parent_sources.
import Submission.Obl.k4_finite_affine_parent_sources.PathHistories
import Submission.Obl.k4_finite_affine_parent_sources.PathMass

namespace Submission.Obl.k4_finite_affine_parent_sources

open MeasureTheory Set
open Submission.Obl.k4_finite_forest_width_selection

noncomputable section

section

variable {W m Mp Dp : ℕ} {p : PathData W} {ℓ Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid ℓ Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)

include hp

/-- On a terminal incidence away from the old dyadic endpoints, a
history fiber is exactly the full original parent packet in its true
world. This identifies the reference masses used for parent selection. -/
theorem PathData.Valid.history_eq_some_iff_packet
    (i : ℕ) (hi : i < m) (w : Fin W) (z : Incidence)
    (hz : z ∈ TerminalInc W p.C m p.lev p.world p.counted w)
    (hends : ∀ b : Fin p.C,
      z.2 ≠ (p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b) ∧
      z.2 ≠ ((p.bin b : ℝ) + 1) / (2 : ℝ) ^ p.T (p.lev b))
    (b : Fin p.C) :
    p.history m i (w, z) = some b ↔
      p.lev b = i ∧ p.world b = w ∧ z ∈ p.packet b := by
  obtain ⟨bt, hbt⟩ := p.terminalCode_exists m w hz
  have hspec := p.terminalCode_spec m hbt
  have hlevel : p.lev bt = m - 1 := hspec.1
  have hib : i ≤ p.lev bt := by omega
  have hhistory : p.history m i (w, z) = some (forestAncestor p.lev p.par bt i) := by
    simp only [PathData.history, Function.comp_apply, hbt, PathData.ancestorCode, Option.map_some]
  rw [hhistory]
  constructor
  · intro hb
    have heq : forestAncestor p.lev p.par bt i = b := Option.some.inj hb
    have hanc := hp.ancestor bt i hib
    rw [heq] at hanc
    have hsup := hp.counted_support b z (hanc.2.2 hspec.2.2)
    exact ⟨hanc.1, hanc.2.1.trans hspec.2.1, hsup.2.1, hsup.2.2.1⟩
  · rintro ⟨hlev, hw, hzA, hzt⟩
    have hlev' : p.lev b ≤ p.lev bt := by omega
    have hworld : p.world bt = p.world b := hspec.2.1.trans hw.symm
    have hint : z.2 ∈ Ioo ((p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b))
        (((p.bin b : ℝ) + 1) / (2 : ℝ) ^ p.T (p.lev b)) :=
      ⟨lt_of_le_of_ne hzt.1 (hends b).1.symm, lt_of_le_of_ne hzt.2 (hends b).2⟩
    have hanc := hp.ancestor_eq_of_interior hlev' hworld hspec.2.2 hzA hint
    exact congrArg some (by simpa only [hlev] using hanc)

end
end
end Submission.Obl.k4_finite_affine_parent_sources
