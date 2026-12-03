-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/DegreeOne.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.DegreeAxioms

set_option linter.unusedVariables false

/-!
# Degree one on a connected set of admissible targets

Adapted from this tree's completed o013/x0028 proof. That obligation was
superseded after split review; this file preserves its proof in the current
obligation's namespace.
-/

public section

theorem Submission.Seed.HSPort.hs_newman.degree_one_of_axioms : ∀ (A : Set (EuclideanSpace ℝ (Fin 3))), IsOpen A → ∀ d : (↥A → EuclideanSpace ℝ (Fin 3)) → Set ↥A → EuclideanSpace ℝ (Fin 3) → ℤ, (∀ (W : Set ↥A), IsOpen W → IsCompact (closure W) → ∀ z ∈ W, d (fun x : ↥A => (x : EuclideanSpace ℝ (Fin 3))) W (z : EuclideanSpace ℝ (Fin 3)) = 1) → (∀ (f : ↥A → EuclideanSpace ℝ (Fin 3)), Continuous f → ∀ (W : Set ↥A), IsOpen W → IsCompact (closure W) → ∀ (y : EuclideanSpace ℝ (Fin 3)), y ∉ f '' frontier W → ∀ (U V : Set ↥A), IsOpen U → IsOpen V → U ⊆ W → V ⊆ W → Disjoint U V → (∀ x ∈ W, f x = y → x ∈ U ∪ V) → d f W y = d f U y + d f V y) → (∀ (W : Set ↥A), IsOpen W → IsCompact (closure W) → ∀ (H : unitInterval × ↥A → EuclideanSpace ℝ (Fin 3)), Continuous H → ∀ (q : unitInterval → EuclideanSpace ℝ (Fin 3)), Continuous q → (∀ t : unitInterval, q t ∉ (fun x : ↥A => H (t, x)) '' frontier W) → d (fun x => H (0, x)) W (q 0) = d (fun x => H (1, x)) W (q 1)) → ∀ (f : ↥A → EuclideanSpace ℝ (Fin 3)), Continuous f → ∀ (W : Set ↥A), IsOpen W → IsCompact (closure W) → ∀ (D : Set (EuclideanSpace ℝ (Fin 3))), IsConnected D → Disjoint D (f '' frontier W) → ∀ (z : ↥A), z ∈ W → f z ∈ D → (∀ x ∈ W, f x = f z → x = z) → (∃ U : Set ↥A, IsOpen U ∧ z ∈ U ∧ U ⊆ W ∧ ∀ x ∈ U, f x = (x : EuclideanSpace ℝ (Fin 3))) → ∀ y ∈ D, d f W y = 1 := by
  intro A hA d hnorm hadd hhom f hf W hW hWc D hD havoid z hzW hfzD hsingle hlocal y hyD
  obtain ⟨U, hU, hzU, hUW, hidentity⟩ := hlocal
  have hfz : f z = (z : EuclideanSpace ℝ (Fin 3)) := hidentity z hzU
  have hUc : IsCompact (closure U) :=
    hWc.of_isClosed_subset isClosed_closure (closure_mono hUW)
  have hagree : Set.EqOn f (fun x : A => (x : EuclideanSpace ℝ (Fin 3)))
      (closure U) :=
    Set.EqOn.closure hidentity hf continuous_subtype_val
  have hfrontW : f z ∉ f '' frontier W := Set.disjoint_left.mp havoid hfzD
  have hfrontU : f z ∉ f '' frontier U := by
    rintro ⟨x, hx, hfx⟩
    have hxz : x = z := Subtype.coe_injective
      ((hagree (frontier_subset_closure hx)).symm.trans (hfx.trans hfz))
    subst x
    exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hU) hx hzU
  calc
    d f W y = d f W (f z) :=
      Submission.Seed.HSPort.hs_newman.degree_eq_on_preconnected hhom hf hW hWc
        hD.isPreconnected havoid hyD hfzD
    _ = d f U (f z) :=
      Submission.Seed.HSPort.hs_newman.degree_excision hadd hf hW hWc hfrontW hU hUW
        (fun x hx hfx => (hsingle x hx hfx).symm ▸ hzU)
    _ = d (fun x : A => (x : EuclideanSpace ℝ (Fin 3))) U (f z) :=
      Submission.Seed.HSPort.hs_newman.degree_eq_of_eqOn_frontier hhom hf
        continuous_subtype_val hU hUc (hagree.mono frontier_subset_closure) hfrontU
    _ = 1 := by
      rw [hfz]
      exact hnorm U hU hUc z hzU
