import Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.ChainCuts

/-! Candidate window parents are the actual remaining exact families of
the chosen grid. Their original-unit limits and common-law cuts agree. -/

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.PathNodes.TrueGridPath

open MeasureTheory Filter
open scoped Topology
open Submission.Obl.k4_scalar_linear_critical_extremizers.Split
open TrueLiftChains PathMeasures

noncomputable section

variable {ctx : CriticalContext} {source : MaximizingFamily ctx}
  {start : ℝ} {targets : List ℝ}

theorem trueChain_length (path : TrueGridPath ctx source start targets)
    (i : ℕ) (certs : path.Certificates i) (laws : path.forget.AllLayers i) :
    (path.trueChain i certs laws).length = targets.length := by
  induction path with
  | nil => rfl
  | cons r rs hstart hr node tail ih =>
    change (tail.trueChain i certs.2 laws.2).length + 1 = rs.length + 1
    rw [ih certs.2 laws.2]

theorem trueChain_codeAt (path : TrueGridPath ctx source start targets)
    (i : ℕ) (certs : path.Certificates i) (laws : path.forget.AllLayers i) (n : ℕ) :
    (path.trueChain i certs laws).codeAt n =
      (path.forget.take n).finalFamily.problem i := by
  induction path generalizing n with
  | nil => cases n <;> rfl
  | cons r rs hstart hr node tail ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih certs.2 laws.2 n

theorem trueChain_prefix_depth (path : TrueGridPath ctx source start targets)
    (i : ℕ) (certs : path.Certificates i) (laws : path.forget.AllLayers i) (n : ℕ) :
    ((path.trueChain i certs laws).initialPart n).depth =
      (path.forget.take n).totalDepth i := by
  induction path generalizing n with
  | nil => cases n <;> rfl
  | cons r rs hstart hr node tail ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change node.depth i + ((tail.trueChain i certs.2 laws.2).initialPart n).depth =
        node.depth i + (tail.forget.take n).totalDepth i
      rw [ih certs.2 laws.2 n]

theorem trueChain_prefix_cost (path : TrueGridPath ctx source start targets)
    (i : ℕ) (certs : path.Certificates i) (laws : path.forget.AllLayers i) (n : ℕ) :
    ((path.trueChain i certs laws).initialPart n).cost =
      (path.forget.take n).totalCost i := by
  induction path generalizing n with
  | nil => cases n <;> rfl
  | cons r rs hstart hr node tail ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change node.cost i + ((tail.trueChain i certs.2 laws.2).initialPart n).cost =
        node.cost i + (tail.forget.take n).totalCost i
      rw [ih certs.2 laws.2 n]

/-- Each noninitial candidate parent is an actual member of the original
angular class and has absolute profile zero on a common outer tail. -/
theorem eventually_parent_profile_zero (path : TrueGridPath ctx source start targets)
    (n : ℕ) (hn : 0 < n) (hnlength : n ≤ targets.length) :
    ∀ᶠ i in atTop, f ((path.forget.take n).finalFamily.problem i) 0 = 0 := by
  filter_upwards [path.eventually_certificates, path.forget.eventually_allLayers]
    with i hc hl
  obtain ⟨certs⟩ := hc
  rw [← path.trueChain_codeAt i certs hl n]
  apply Chain.codeAt_profile_zero _ _ hn
  simpa only [path.trueChain_length i certs hl] using hnlength

/-- All potential normalized parents in a fixed finite path share this
tail; the initial unnormalized root is deliberately excluded. -/
theorem eventually_all_parent_profiles_zero (path : TrueGridPath ctx source start targets) :
    ∀ᶠ i in atTop, ∀ n : Fin targets.length,
      f ((path.forget.take (n.1 + 1)).finalFamily.problem i) 0 = 0 := by
  apply Filter.eventually_all.2
  intro n
  exact path.eventually_parent_profile_zero (n.1 + 1) (by omega) (by omega)

end

end Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.PathNodes.TrueGridPath
