import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_odd_sphere_higher_fg.HomotopyFiber
import Submission.Obl.hs304_odd_sphere_higher_fg.Normalization
import Submission.Obl.hs304_connected_cover_postnikov_model
import Submission.Obl.hs304_homotopy_fiber_finite_type

/-!
# Finite generation by a connected-cover induction

The needed first-nonzero-degree finite-generation input is proved in
Normalization. The two remaining inputs construct a Postnikov cover model
and preserve finite integral homology in its mapping-path fiber. This
module proves their assembly and the complete induction.
-/

namespace Submission.Obl.hs304_odd_sphere_higher_fg

noncomputable section

/-- Mathlib integral singular homology, in the universes of the frozen goal. -/
abbrev IntegralHomology (X : TopCat.{0}) (q : ℕ) :=
  (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
    (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj X)

/-- Finite generation of every integral singular homology group. -/
def HomologyFiniteType (X : TopCat.{0}) : Prop :=
  ∀ q : ℕ, Module.Finite ℤ (IntegralHomology X q)

/-- Vanishing below the first possible nonzero degree, at every point. -/
def LowerHomotopyVanishing (X : TopCat.{0}) (r : ℕ) : Prop :=
  ∀ (x : X) (i : ℕ), i < r → Subsingleton (HomotopyGroup.Pi (i + 2) X x)

/-- A stage of the induction, retaining the used cover properties. -/
def HasCoverStage (X : TopCat.{0}) (x : X) (r : ℕ) : Prop :=
  ∃ (Y : TopCat.{0}) (y : Y), SimplyConnectedSpace Y ∧
    LowerHomotopyVanishing Y r ∧ HomologyFiniteType Y ∧
    ∀ (m : ℕ), r + 2 ≤ m + 1 → Nonempty
      (HomotopyGroup.Pi (m + 1) Y y ≃* HomotopyGroup.Pi (m + 1) X x)

/-- Apply the proved homology-to-homotopy surjection in the first possible
nonzero degree. No full Hurewicz-isomorphism obligation is assumed. -/
theorem first_nonzero_homotopy_fg (X : TopCat.{0}) (x : X) (r : ℕ)
    (hsc : SimplyConnectedSpace X) (hv : LowerHomotopyVanishing X r)
    (hft : HomologyFiniteType X) :
    Group.FG (HomotopyGroup.Pi (r + 2) X x) := by
  have : SimplyConnectedSpace X := hsc
  exact homotopy_fg_of_connected_homology_finite r x (hv x) (hft (r + 2))

/-- Combine the model's homotopy properties with the second child's
homology conclusion for its concrete mapping-path fiber. -/
theorem finite_type_cover_step (X : TopCat.{0}) (x : X) (r : ℕ)
    (hsc : SimplyConnectedSpace X) (hv : LowerHomotopyVanishing X r)
    (hft : HomologyFiniteType X) (hfg : Group.FG (HomotopyGroup.Pi (r + 2) X x)) :
    ∃ (Y : TopCat.{0}) (y : Y), SimplyConnectedSpace Y ∧
      LowerHomotopyVanishing Y (r + 1) ∧ HomologyFiniteType Y ∧
      ∀ (m : ℕ), r + 2 < m + 1 → Nonempty
        (HomotopyGroup.Pi (m + 1) Y y ≃* HomotopyGroup.Pi (m + 1) X x) := by
  obtain ⟨Z, B, z, b, f, hfz, hscZ, hftZ, hloop, y, hscF, hvF, heF⟩ :=
    Submission.hs304_connected_cover_postnikov_model X x r hsc hv hft hfg
  have hftF := Submission.hs304_homotopy_fiber_finite_type Z B z b f hfz hscZ hftZ hloop
  exact ⟨TopCat.of (Fiber f b), y, hscF, hvF, hftF, heF⟩

/-- Kill one known finitely generated group at a time, retaining finite
homology and every higher group comparison. -/
theorem finite_type_connected_cover_stages (X : TopCat.{0}) (x : X)
    (hsc : SimplyConnectedSpace X) (hft : HomologyFiniteType X) :
    ∀ r : ℕ, HasCoverStage X x r := by
  intro r
  induction r with
  | zero =>
      refine ⟨X, x, hsc, ?_, hft, ?_⟩
      · intro y i hi
        omega
      · intro m hm
        exact ⟨MulEquiv.refl _⟩
  | succ r hr =>
      obtain ⟨Y, y, hscY, hvY, hftY, heY⟩ := hr
      have hfg := first_nonzero_homotopy_fg Y y r hscY hvY hftY
      obtain ⟨Z, z, hscZ, hvZ, hftZ, heZ⟩ :=
        finite_type_cover_step Y y r hscY hvY hftY hfg
      refine ⟨Z, z, hscZ, hvZ, hftZ, ?_⟩
      intro m hm
      obtain ⟨eZ⟩ := heZ m (by omega)
      obtain ⟨eY⟩ := heY m (by omega)
      exact ⟨eZ.trans eY⟩

/-- The completed induction gives finite generation in every degree at
least two for a simply connected space with finite-type integral homology. -/
theorem homotopy_fg_of_finite_homology (X : TopCat.{0}) (x : X) (r : ℕ)
    (hsc : SimplyConnectedSpace X) (hft : HomologyFiniteType X) :
    Group.FG (HomotopyGroup.Pi (r + 2) X x) := by
  obtain ⟨Y, y, hscY, hvY, hftY, heY⟩ :=
    finite_type_connected_cover_stages X x hsc hft r
  have := first_nonzero_homotopy_fg Y y r hscY hvY hftY
  obtain ⟨e⟩ := heY (r + 1) (by omega)
  exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

end

end Submission.Obl.hs304_odd_sphere_higher_fg
