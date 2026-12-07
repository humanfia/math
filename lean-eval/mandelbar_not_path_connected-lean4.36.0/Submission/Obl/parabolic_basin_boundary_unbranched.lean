import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps

-- v4.36 port: noncomputable section
noncomputable section

set_option linter.unusedVariables false

/-!
# `Submission.parabolic_basin_boundary_unbranched`

Write `f = Tantibar c` and `U` for the component containing `c` of the interior of the
ten-step return basin of `z`.

* No forward orbit of a frontier point `w` of `U` ever enters `U`: if `f^[k] w ∈ U`, every
  point of the open set `(f^[k])⁻¹' U` has return orbit converging to `f^[9k] z`; this set
  meets `U`, so `f^[9k] z = z`, hence it lies in the interior of the basin, and then `w`
  would lie in the (open) component `U` itself.
* Boundary invariance follows from continuity and `f^[10] '' U ⊆ U`.
* `f^[2] w = (w ^ 2 + conj c) ^ 2 + c` is holomorphic, with critical points `0` and the
  zeros of `w ^ 2 + conj c`, the `f`-preimages of `0`. A frontier orbit never meets `0`
  (its next point would be `c ∈ U`), so the chain rule gives `deriv (f^[10n]) w ≠ 0`.
-/

open Set Filter Topology Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.parabolic_basin_boundary_unbranched

/-- The ten-step return basin of `z`, before taking its interior. -/
def returnBasin (c z : ℂ) : Set ℂ :=
  {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}

lemma continuous_tantibar (c : ℂ) : Continuous (Tantibar c) :=
  (Complex.continuous_conj.pow 2).add continuous_const

lemma tantibar_zero (c : ℂ) : Tantibar c 0 = c := by
  simp [Tantibar]

/-- If `f^[k] v` lies in the basin of `z`, the return orbit of `v` converges to `f^[9k] z`. -/
lemma tendsto_of_iterate_mem_returnBasin {c z v : ℂ} (k : ℕ)
    (hv : (Tantibar c)^[k] v ∈ returnBasin c z) :
    Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] v) atTop (𝓝 ((Tantibar c)^[9 * k] z)) := by
  have h1 : Tendsto (fun n : ℕ => (Tantibar c)^[9 * k] ((Tantibar c)^[10 * n]
      ((Tantibar c)^[k] v))) atTop (𝓝 ((Tantibar c)^[9 * k] z)) :=
    (((continuous_tantibar c).iterate (9 * k)).tendsto z).comp hv
  have h2 : (fun n : ℕ => (Tantibar c)^[9 * k] ((Tantibar c)^[10 * n] ((Tantibar c)^[k] v))) =
      fun n : ℕ => (Tantibar c)^[10 * (n + k)] v := by
    funext n
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    congr 1
    ring
  rw [h2] at h1
  exact (tendsto_add_atTop_iff_nat (f := fun n : ℕ => (Tantibar c)^[10 * n] v) k).mp h1

/-- No forward iterate of a frontier point of the component enters the component. -/
lemma iterate_not_mem_of_mem_frontier {c z : ℂ} {U : Set ℂ}
    (hU : U = connectedComponentIn (interior (returnBasin c z)) c)
    {w : ℂ} (hw : w ∈ frontier U) (k : ℕ) : (Tantibar c)^[k] w ∉ U := by
  intro hk
  have hUo : IsOpen U := hU ▸ isOpen_interior.connectedComponentIn
  have hUB : U ⊆ returnBasin c z :=
    hU ▸ (connectedComponentIn_subset _ _).trans interior_subset
  have hwcl : w ∈ closure U := frontier_subset_closure hw
  -- the open set of points whose `k`-th iterate lies in `U`
  have hPo : IsOpen ((Tantibar c)^[k] ⁻¹' U) :=
    hUo.preimage ((continuous_tantibar c).iterate k)
  obtain ⟨v, hvP, hvU⟩ := mem_closure_iff_nhds.mp hwcl _ (hPo.mem_nhds hk)
  have hfix : (Tantibar c)^[9 * k] z = z :=
    tendsto_nhds_unique (tendsto_of_iterate_mem_returnBasin k (hUB hvP)) (hUB hvU)
  have hPsub : (Tantibar c)^[k] ⁻¹' U ⊆ interior (returnBasin c z) := by
    refine interior_maximal (fun u hu => ?_) hPo
    have hu' := tendsto_of_iterate_mem_returnBasin k (hUB hu)
    rw [hfix] at hu'
    exact hu'
  have hwint : w ∈ interior (returnBasin c z) := hPsub hk
  have hVo : IsOpen (connectedComponentIn (interior (returnBasin c z)) w) :=
    isOpen_interior.connectedComponentIn
  obtain ⟨u, huV, huU⟩ :=
    mem_closure_iff_nhds.mp hwcl _ (hVo.mem_nhds (mem_connectedComponentIn hwint))
  have hUV : U = connectedComponentIn (interior (returnBasin c z)) w := by
    rw [hU] at huU ⊢
    rw [connectedComponentIn_eq huU, ← connectedComponentIn_eq huV]
  have hwU : w ∈ U := hUV ▸ mem_connectedComponentIn hwint
  rw [hUo.frontier_eq] at hw
  exact hw.2 hwU

/-- The return map preserves the frontier of a forward-invariant component. -/
lemma mapsTo_frontier {c z : ℂ} {U : Set ℂ}
    (hU : U = connectedComponentIn (interior (returnBasin c z)) c)
    (hF : MapsTo ((Tantibar c)^[10]) U U) :
    MapsTo ((Tantibar c)^[10]) (frontier U) (frontier U) := by
  intro w hw
  have hUo : IsOpen U := hU ▸ isOpen_interior.connectedComponentIn
  have hnot := iterate_not_mem_of_mem_frontier hU hw 10
  rw [hUo.frontier_eq] at hw ⊢
  exact ⟨map_mem_closure ((continuous_tantibar c).iterate 10) hw.1 hF, hnot⟩

/-- The second iterate, written as a holomorphic map. -/
def secondIter (c : ℂ) : ℂ → ℂ := fun w => (w ^ 2 + conj c) ^ 2 + c

lemma tantibar_iterate_two (c : ℂ) : (Tantibar c)^[2] = secondIter c := by
  funext w
  simp [secondIter, Tantibar]

lemma tantibar_iterate_two_mul (c : ℂ) (k : ℕ) :
    (Tantibar c)^[2 * k] = (secondIter c)^[k] := by
  rw [Function.iterate_mul, tantibar_iterate_two]

lemma hasDerivAt_secondIter (c u : ℂ) :
    HasDerivAt (secondIter c) (2 * (u ^ 2 + conj c) * (2 * u)) u := by
  have h1 : HasDerivAt (fun w : ℂ => w ^ 2 + conj c) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (conj c)
  have h2 := (h1.pow 2).add_const c
  convert h2 using 1
  · rfl
  · norm_num

lemma differentiable_secondIter (c : ℂ) : Differentiable ℂ (secondIter c) :=
  fun u => (hasDerivAt_secondIter c u).differentiableAt

/-- A vanishing derivative of an iterate comes from a critical point on the orbit. -/
lemma exists_deriv_eq_zero_of_deriv_iterate {q : ℂ → ℂ} (hq : Differentiable ℂ q)
    (m : ℕ) (w : ℂ) (h : deriv (q^[m]) w = 0) : ∃ k < m, deriv q (q^[k] w) = 0 := by
  induction m with
  | zero =>
      rw [Function.iterate_zero, deriv_id] at h
      exact absurd h one_ne_zero
  | succ m ih =>
      rw [Function.iterate_succ', deriv_comp w (hq _) ((hq.iterate m) w)] at h
      rcases mul_eq_zero.mp h with h | h
      · exact ⟨m, Nat.lt_succ_self m, h⟩
      · obtain ⟨k, hk, hk0⟩ := ih h
        exact ⟨k, hk.trans (Nat.lt_succ_self m), hk0⟩

/-- The return iterates have nonvanishing derivative on the frontier of the component. -/
lemma deriv_iterate_ne_zero {c z : ℂ} {U : Set ℂ}
    (hU : U = connectedComponentIn (interior (returnBasin c z)) c) (hc : c ∈ U)
    {w : ℂ} (hw : w ∈ frontier U) (n : ℕ) : deriv ((Tantibar c)^[10 * n]) w ≠ 0 := by
  have hzero : ∀ j : ℕ, (Tantibar c)^[j] w ≠ 0 := by
    intro j hj
    apply iterate_not_mem_of_mem_frontier hU hw (j + 1)
    rw [Function.iterate_succ_apply', hj, tantibar_zero]
    exact hc
  rw [show 10 * n = 2 * (5 * n) by ring, tantibar_iterate_two_mul]
  intro h
  obtain ⟨k, -, hk⟩ :=
    exists_deriv_eq_zero_of_deriv_iterate (differentiable_secondIter c) (5 * n) w h
  rw [(hasDerivAt_secondIter c _).deriv, ← tantibar_iterate_two_mul] at hk
  rcases mul_eq_zero.mp hk with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · norm_num at h2
    · apply hzero (2 * k + 1)
      rw [Function.iterate_succ_apply']
      have h3 : Tantibar c ((Tantibar c)^[2 * k] w) =
          conj ((Tantibar c)^[2 * k] w ^ 2 + conj c) := by
        simp [Tantibar]
      rw [h3, h2, map_zero]
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · norm_num at h2
    · exact hzero (2 * k) h2

end Submission.Obl.parabolic_basin_boundary_unbranched

theorem Submission.parabolic_basin_boundary_unbranched : ∀ (c z : ℂ) (U : Set ℂ), U = connectedComponentIn (interior {w : ℂ | Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w) Filter.atTop (nhds z)}) c → c ∈ U → Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) U U → Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) (frontier U) (frontier U) ∧ (∀ n : ℕ, ∀ w : ℂ, w ∈ frontier U → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n)) w ≠ 0) := by
  intro c z U hU hc hF
  exact ⟨Submission.Obl.parabolic_basin_boundary_unbranched.mapsTo_frontier hU hF,
    fun n w hw =>
      Submission.Obl.parabolic_basin_boundary_unbranched.deriv_iterate_ne_zero hU hc hw n⟩
