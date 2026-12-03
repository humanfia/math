/- Original proof from o029, session x0165, offered by the same author. -/
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.ConnectedCover

namespace Submission.Obl.hs304_postnikov_mapping_fiber_homotopy

/-- The concrete Postnikov mapping-fiber conclusion, with all source and fiber basepoints. -/
theorem postnikov_mapping_fiber_homotopy :
    ∀ (Z B : TopCat.{0}) (z : Z) (r : ℕ) (f : C(Z, B)),
    SimplyConnectedSpace Z →
    (∀ (w : Z) (i : ℕ), i < r → Subsingleton (HomotopyGroup.Pi (i + 2) Z w)) →
    SimplyConnectedSpace B →
    (∀ (w : B) (i : ℕ), i ≠ r → Subsingleton (HomotopyGroup.Pi (i + 2) B w)) →
    Function.Bijective (Submission.Lib.HS304HomotopyMaps.inducedMapHom (r + 1) z f) →
    ∃ y : {p : Z × C(unitInterval, B) // p.2 0 = f p.1 ∧ p.2 1 = f z},
      SimplyConnectedSpace ({p : Z × C(unitInterval, B) // p.2 0 = f p.1 ∧ p.2 1 = f z}) ∧
      (∀ (w : {p : Z × C(unitInterval, B) // p.2 0 = f p.1 ∧ p.2 1 = f z}) (i : ℕ),
        i < r + 1 → Subsingleton (HomotopyGroup.Pi (i + 2)
          ({p : Z × C(unitInterval, B) // p.2 0 = f p.1 ∧ p.2 1 = f z}) w)) ∧
      (∀ (m : ℕ) (w : Z), r + 2 < m + 1 → Nonempty
        (HomotopyGroup.Pi (m + 1)
          ({p : Z × C(unitInterval, B) // p.2 0 = f p.1 ∧ p.2 1 = f z}) y ≃*
            HomotopyGroup.Pi (m + 1) Z w)) := by
  intro Z B z r f hZ hZπ hB hBπ hf
  let := hZ
  let := hB
  have hY : ∀ m : ℕ, m ≠ r + 2 → Subsingleton (HomotopyGroup.Pi m B (f z)) := by
    intro m hm
    cases m with
    | zero =>
      exact (HomotopyGroup.pi0EquivZerothHomotopy (X := B) (x := f z)).injective.subsingleton
    | succ m =>
      cases m with
      | zero =>
        exact (HomotopyGroup.pi1EquivFundamentalGroup (X := B) (x := f z)).injective.subsingleton
      | succ i => exact hBπ (f z) i (by omega)
  obtain ⟨hF, hlow, hhigh⟩ := connected_cover_homotopy_properties r f z (hZπ z) hY hf
  refine ⟨HomotopyFiber.basepoint f z, hF, hlow, ?_⟩
  intro m w hm
  obtain ⟨e⟩ := hhigh m hm
  exact ⟨e.trans (BasepointPath.HomotopyGroup.piMulEquiv m
    (PathConnectedSpace.somePath z w))⟩

end Submission.Obl.hs304_postnikov_mapping_fiber_homotopy
