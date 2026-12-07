module

-- Selected loop transport lemmas from session x0309 on o087.

public import Submission.Obl.hs304_em_loop_homology_finite.LoopHomotopy
public import Submission.Obl.hs304_em_loop_homology_finite.LowDegrees

public section

namespace Submission.Obl.hs304_em_loop_homology_finite

/-- Looping shifts the exceptional homotopy degree down by one. -/
theorem loop_em_vanishing {X : Type} [TopologicalSpace X] (x : X) (r : ℕ)
    (hvan : ∀ (y : X) (i : ℕ), i ≠ r →
      Subsingleton (HomotopyGroup.Pi (i + 2) X y))
    (i : ℕ) (hi : i ≠ r) :
    Subsingleton (HomotopyGroup.Pi (i + 1) (Path x x) (Path.refl x)) := by
  have := hvan x i hi
  exact (loopPiEquiv x (i + 1)).symm.injective.subsingleton

/-- Loop adjunction transports finite generation in the exceptional degree. -/
theorem loop_em_fg {X : Type} [TopologicalSpace X] (x : X) (r : ℕ)
    (hfg : Group.FG (HomotopyGroup.Pi (r + 2) X x)) :
    Group.FG (HomotopyGroup.Pi (r + 1) (Path x x) (Path.refl x)) := by
  let := hfg
  exact Group.fg_of_surjective (f := (loopPiMulEquiv x r).toMonoidHom)
    (loopPiMulEquiv x r).surjective

/-- The fundamental group of a based loop space is abelian. -/
theorem loop_pi_one_comm {X : Type} [TopologicalSpace X] (x : X)
    (a b : HomotopyGroup.Pi 1 (Path x x) (Path.refl x)) : a * b = b * a := by
  let e := loopPiMulEquiv x 0
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  rw [← e.map_mul, ← e.map_mul, mul_comm]

end Submission.Obl.hs304_em_loop_homology_finite
