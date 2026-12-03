import Mathlib
import ChallengeDeps
import Submission.Lib.HS304HomotopyMaps
import Submission.Obl.hs304_simply_connected_cw_comparison
import Submission.Obl.hs304_cw_first_postnikov_stage
import Submission.Obl.hs304_em_loop_homology_finite
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy
import Submission.Obl.hs304_connected_cover_postnikov_model.HurewiczTransport
set_option linter.unusedVariables false

/-!
# `Submission.hs304_connected_cover_postnikov_model`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_connected_cover_postnikov_model`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_connected_cover_postnikov_model/`
belong to this obligation.
-/

theorem Submission.hs304_connected_cover_postnikov_model : ∀ (X : TopCat.{0}) (x : X) (r : ℕ), SimplyConnectedSpace X → (∀ (w : X) (i : ℕ), i < r → Subsingleton (HomotopyGroup.Pi (i + 2) X w)) → (∀ q : ℕ, Module.Finite ℤ (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (q)).obj (ModuleCat.of ℤ ℤ)).obj (X))) → Group.FG (HomotopyGroup.Pi (r + 2) X x) → ∃ (Z B : TopCat.{0}) (z : Z) (b : B) (f : C(Z, B)), f z = b ∧ SimplyConnectedSpace Z ∧ (∀ q : ℕ, Module.Finite ℤ (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (q)).obj (ModuleCat.of ℤ ℤ)).obj (Z))) ∧ (∀ q : ℕ, Module.Finite ℤ (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (q)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Path b b)))) ∧ ∃ y : ({p : Z × C(↥unitInterval, B) // p.2 0 = f p.1 ∧ p.2 1 = b}), SimplyConnectedSpace (({p : Z × C(↥unitInterval, B) // p.2 0 = f p.1 ∧ p.2 1 = b})) ∧ (∀ (w : (({p : Z × C(↥unitInterval, B) // p.2 0 = f p.1 ∧ p.2 1 = b}))) (i : ℕ), i < r + 1 → Subsingleton (HomotopyGroup.Pi (i + 2) (({p : Z × C(↥unitInterval, B) // p.2 0 = f p.1 ∧ p.2 1 = b})) w)) ∧ (∀ m : ℕ, r + 2 < m + 1 → Nonempty (HomotopyGroup.Pi (m + 1) (({p : Z × C(↥unitInterval, B) // p.2 0 = f p.1 ∧ p.2 1 = b})) y ≃* HomotopyGroup.Pi (m + 1) X x)) := by
  classical
  intro X x r hX hvanish hfinite hfg
  let : SimplyConnectedSpace X := hX
  obtain ⟨Z, hZcw, hZhausdorff, hZ, hhomology, hpi⟩ :=
    Submission.hs304_simply_connected_cw_comparison X hX
  let : SimplyConnectedSpace Z := hZ
  obtain ⟨z, ⟨ez⟩⟩ := hpi r x
  have hvanishZ :=
    Submission.Obl.hs304_connected_cover_postnikov_model.lower_vanishing_of_homology_comparison
      X Z x r hvanish hhomology
  have hfiniteZ : ∀ q : ℕ, Module.Finite ℤ
      (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
        (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj Z) := by
    intro q
    cases q with
    | zero =>
      exact Submission.Obl.hs304_connected_cover_postnikov_model.integralHomology_zero_finite Z
    | succ q =>
      obtain ⟨e⟩ := hhomology (q + 1) (by omega)
      let := hfinite (q + 1)
      exact Module.Finite.equiv e.symm
  have hfgZ : Group.FG (HomotopyGroup.Pi (r + 2) Z z) := by
    exact (isMulFG_congr ez).mpr hfg
  obtain ⟨B, f, hB, hvanishB, hbijective⟩ :=
    Submission.hs304_cw_first_postnikov_stage Z z r hZhausdorff ⟨hZcw⟩ hZ hvanishZ
  have hfgB : Group.FG (HomotopyGroup.Pi (r + 2) B (f z)) := by
    let := hfgZ
    exact Group.fg_of_surjective
      (f := Submission.Lib.HS304HomotopyMaps.inducedMapHom (r + 1) z f)
      hbijective.surjective
  have hfiniteLoops := Submission.hs304_em_loop_homology_finite
    B (f z) r hB hvanishB hfgB
  obtain ⟨y, hF, hvanishF, hcomparison⟩ :=
    Submission.hs304_postnikov_mapping_fiber_homotopy
      Z B z r f hZ hvanishZ hB hvanishB hbijective
  refine ⟨Z, B, z, f z, f, rfl, hZ, hfiniteZ, hfiniteLoops,
    y, hF, hvanishF, ?_⟩
  intro m hm
  cases m with
  | zero => omega
  | succ k =>
    obtain ⟨w, ⟨d⟩⟩ := hpi k x
    obtain ⟨e⟩ := hcomparison (k + 1) w hm
    exact ⟨e.trans d⟩
