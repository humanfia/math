import Submission.Obl.hs304_simply_connected_one_degree_torsion_hurewicz.ConnectedCase
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.BasepointPath

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.hs304_simply_connected_one_degree_torsion_hurewicz

open Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.BasepointPath.HomotopyGroup
  (torsion_of_path)

/-- A connected cover with rational homology comparison. The basepoint in the
cover may depend on both the original basepoint and the degree. -/
structure CoverData (Z : TopCat.{0}) (r : ℕ) where
  space : TopCat.{0}
  simplyConnected : SimplyConnectedSpace space
  lower : ∀ (w : space) (i : ℕ), i < r →
    Subsingleton (HomotopyGroup.Pi (i + 2) space w)
  homology : ∀ q : ℕ, Nonempty (RationalHomology space (q + 1) ≃ₗ[ℚ]
    RationalHomology Z (q + 1))
  homotopy : ∀ k : ℕ, r ≤ k → ∀ z : Z, ∃ w : space,
    Nonempty (HomotopyGroup.Pi (k + 2) space w ≃* HomotopyGroup.Pi (k + 2) Z z)

/-- The geometric step needed by the finite connected-cover induction. It makes
no vanishing assumption on homology and concludes no torsion statement. -/
def TorsionCoverStep : Prop :=
  ∀ (Z : TopCat.{0}) (r : ℕ), SimplyConnectedSpace Z →
    (∀ (z : Z) (i : ℕ), i < r → Subsingleton (HomotopyGroup.Pi (i + 2) Z z)) →
    (∀ (z : Z) (a : HomotopyGroup.Pi (r + 2) Z z), IsOfFinOrder a) →
    Nonempty (CoverData Z (r + 1))

/-- Finitely many torsion connected-cover steps give the exact model required by
ordinary Hurewicz in the desired degree. -/
theorem coverData_of_torsion_lower (step : TorsionCoverStep)
    (Z : TopCat.{0}) [SimplyConnectedSpace Z] (n : ℕ)
    (ht : ∀ k : ℕ, k < n → ∀ (z : Z) (a : HomotopyGroup.Pi (k + 2) Z z),
      IsOfFinOrder a) : Nonempty (CoverData Z n) := by
  have hd : ∀ r : ℕ, r ≤ n → Nonempty (CoverData Z r) := by
    intro r
    induction r with
    | zero =>
        intro _
        exact ⟨{
          space := Z
          simplyConnected := inferInstance
          lower := fun _ i hi => False.elim (Nat.not_lt_zero i hi)
          homology := fun _ => ⟨LinearEquiv.refl ℚ _⟩
          homotopy := fun _ _ z => ⟨z, ⟨MulEquiv.refl _⟩⟩ }⟩
    | succ r ih =>
        intro hrn
        obtain ⟨D⟩ := ih (by omega)
        let := D.simplyConnected
        obtain ⟨z₀⟩ := (inferInstance : Nonempty Z)
        obtain ⟨w₀, ⟨e⟩⟩ := D.homotopy r le_rfl z₀
        have hw₀ : IsMulTorsion (HomotopyGroup.Pi (r + 2) D.space w₀) := by
          intro a
          exact (Function.Injective.isOfFinOrder_iff (f := e.toMonoidHom)
            e.injective).mp (ht r (by omega) z₀ (e a))
        have hw : ∀ (w : D.space) (a : HomotopyGroup.Pi (r + 2) D.space w),
            IsOfFinOrder a := by
          intro w
          exact torsion_of_path (r + 1) (PathConnectedSpace.somePath w₀ w) hw₀
        obtain ⟨E⟩ := step D.space r D.simplyConnected D.lower hw
        refine ⟨{
          space := E.space
          simplyConnected := E.simplyConnected
          lower := E.lower
          homology := ?_
          homotopy := ?_ }⟩
        · intro q
          obtain ⟨eE⟩ := E.homology q
          obtain ⟨eD⟩ := D.homology q
          exact ⟨eE.trans eD⟩
        · intro k hk z
          obtain ⟨w, ⟨eD⟩⟩ := D.homotopy k (by omega) z
          obtain ⟨v, ⟨eE⟩⟩ := E.homotopy k hk w
          exact ⟨v, ⟨eE.trans eD⟩⟩
  exact hd n le_rfl

/-- The one-degree torsion Hurewicz conclusion follows from the geometric
connected-cover step, using the accepted ordinary Hurewicz theorem. -/
theorem torsion_hurewicz_of_cover_step (step : TorsionCoverStep)
    (Z : Type) [TopologicalSpace Z] [SimplyConnectedSpace Z] (n : ℕ)
    (ht : ∀ k : ℕ, k < n → ∀ (z : Z) (a : HomotopyGroup.Pi (k + 2) Z z),
      IsOfFinOrder a)
    (hQ : Subsingleton (RationalHomology Z (n + 2)))
    (z : Z) (a : HomotopyGroup.Pi (n + 2) Z z) : IsOfFinOrder a := by
  obtain ⟨D⟩ := coverData_of_torsion_lower step (TopCat.of Z) n ht
  let := D.simplyConnected
  apply torsion_of_connected_model n Z D.space inferInstance ?_
    (D.homology (n + 1)) (D.homotopy n le_rfl) hQ z a
  intro w m hm hmn
  cases m with
  | zero => omega
  | succ m =>
      cases m with
      | zero =>
          exact Submission.Obl.hs304_first_cyclic_homology_comparison.pi_one_subsingleton w
      | succ m => exact D.lower w m (by omega)

end Submission.Obl.hs304_simply_connected_one_degree_torsion_hurewicz
