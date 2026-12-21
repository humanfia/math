/- Adapted from same-tree o119, session x0401, commit 19d6f4b3eda81f6d7228948a9996d889733ab672,
   Submission/Obl/k4_finite_width_critical_contradiction/Reindex.lean (namespace renamed; any
   earlier provenance is kept below). -/
import Submission.Obl.k4_finite_width_path_realization.Toolkit.ExpandedBridge

/-! Exact subsequences preserve all fields of the original complete problem. -/

namespace Submission.Obl.k4_finite_width_path_realization

open Filter

def Data.reindex (p : Data) (φ : ℕ → ℕ) : Data where
  N := p.N ∘ φ
  K := p.K ∘ φ
  L := p.L
  d := p.d
  S := p.S
  η := p.η
  W := p.W ∘ φ
  ω := fun k => p.ω (φ k)
  ν := fun k => p.ν (φ k)
  E := fun k => p.E (φ k)
  P := fun k => p.P (φ k)
  B := fun k => p.B (φ k)
  f := p.f
  g := fun k => p.g (φ k)
  G := fun k => p.G (φ k)

theorem Data.Valid.reindex {p : Data} (hp : p.Valid) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : (p.reindex φ).Valid := by
  obtain ⟨hN, hNt, hK, hL, hd, hd1, hS, hη, htemp, hg, hG, hf, htyp, hcap, hang⟩ := hp
  refine ⟨fun k => hN (φ k), hNt.comp hφ,
    ⟨fun k => hK.1 (φ k), fun ε hε => hφ.eventually (hK.2 ε hε)⟩,
    hL, hd, hd1, hS, hη, ?_, fun k => hg (φ k), fun k => hG (φ k),
    hf, ?_, hcap, ?_⟩
  · obtain ⟨M, D, htemp⟩ := htemp
    exact ⟨M, D, fun k => htemp (φ k)⟩
  · intro r τ hr hrL hτ
    obtain ⟨c, hc, hgood⟩ := htyp r τ hr hrL hτ
    exact ⟨c, hc, hφ.eventually hgood⟩
  · intro u τ hu huL hτ
    obtain ⟨c, hc, hgood⟩ := hang u τ hu huL hτ
    exact ⟨c, hc, hφ.eventually hgood⟩

theorem terminalAt_reindex_iff (p : Data) (φ : ℕ → ℕ) (M D : ℕ)
    (h ε : ℝ) (k : ℕ) :
    TerminalAt (p.reindex φ) M D h ε k ↔ TerminalAt p M D h ε (φ k) := by
  rw [terminalAt_iff_expanded, terminalAt_iff_expanded]
  rfl

theorem narrowTerminalAt_reindex_iff (p : Data) (φ : ℕ → ℕ) (M D : ℕ)
    (h w ε : ℝ) (k : ℕ) :
    NarrowTerminalAt (p.reindex φ) M D h w ε k ↔
      NarrowTerminalAt p M D h w ε (φ k) := by
  rw [narrowTerminalAt_iff_expanded, narrowTerminalAt_iff_expanded]
  rfl

/-- A system on a genuine exact subsequence remains frequent in the original
problem, with the same format bounds. -/
theorem Terminal.of_reindex {p : Data} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {h : ℝ} (ht : Terminal (p.reindex φ) h) :
    Terminal p h := by
  obtain ⟨M, D, hs⟩ := ht
  exact ⟨M, D, fun ε hε => hφ.frequently ((hs ε hε).mono
    fun k hk => (terminalAt_reindex_iff p φ M D h ε k).mp hk)⟩

theorem NarrowTerminal.of_reindex {p : Data} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {h w : ℝ} (ht : NarrowTerminal (p.reindex φ) h w) :
    NarrowTerminal p h w := by
  obtain ⟨M, D, hs⟩ := ht
  exact ⟨M, D, fun ε hε => hφ.frequently ((hs ε hε).mono
    fun k hk => (narrowTerminalAt_reindex_iff p φ M D h w ε k).mp hk)⟩

theorem horizon_le_reindex (hi : InitialHorizon) {p : Data} (hp : p.Valid)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    horizon p ≤ horizon (p.reindex φ) := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro h hh
  exact horizon_le hp ((terminal_of_horizon_lt hi (hp.reindex hφ) hh).of_reindex hφ)

/-- The fixed format is selected before extracting any exact subsequence. -/
-- Adapted to NarrowTerminal from same-tree o105, x0351, commit 3cd4459,
-- Submission/Obl/k4_critical_path_framework/TerminalSequence.lean.
theorem NarrowTerminal.diagonal {p : Data} {h w : ℝ} (ht : NarrowTerminal p h w) :
    ∃ (M D : ℕ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i : ℕ, NarrowTerminalAt p M D h w (1 / ((i : ℝ) + 1)) (φ i) := by
  obtain ⟨M, D, hs⟩ := ht
  obtain ⟨φ, hφ, hall⟩ := extraction_forall_of_frequently
    (fun i : ℕ => hs (1 / ((i : ℝ) + 1)) (by positivity))
  exact ⟨M, D, φ, hφ, hall⟩

end Submission.Obl.k4_finite_width_path_realization
