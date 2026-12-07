module

-- Adapted from session x0309 on o087, commit 55318ce.

public import Submission.Obl.hs304_em_loop_homology_finite.LoopEM
public import Submission.Obl.hs304_em_loop_homology_finite.Basepoint

public section

noncomputable section

namespace Submission.Obl.hs304_em_loop_homology_finite

/-- The finite-type base case, formulated at one basepoint. -/
def AsphericalFiniteInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (x : X), PathConnectedSpace X →
    (∀ i : ℕ, Subsingleton (HomotopyGroup.Pi (i + 2) X x)) →
    Group.FG (HomotopyGroup.Pi 1 X x) →
    (∀ a b : HomotopyGroup.Pi 1 X x, a * b = b * a) →
    ∀ q : ℕ, Module.Finite ℤ (IntegralHomology X q)

/-- The base direction of finite generation in a simply connected path-loop fibration. -/
def DeloopingFiniteInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (x : X), SimplyConnectedSpace X →
    (∀ q : ℕ, Module.Finite ℤ (IntegralHomology (Path x x) q)) →
    ∀ q : ℕ, Module.Finite ℤ (IntegralHomology X q)

/-- Induction at a single chosen basepoint avoids changing higher homotopy basepoints. -/
theorem em_finite_by_loop_induction
    (hA : AsphericalFiniteInput) (hD : DeloopingFiniteInput) (r : ℕ) :
    ∀ (X : Type) [TopologicalSpace X] (x : X), PathConnectedSpace X →
      (∀ i : ℕ, i ≠ r → Subsingleton (HomotopyGroup.Pi (i + 1) X x)) →
      Group.FG (HomotopyGroup.Pi (r + 1) X x) →
      (∀ a b : HomotopyGroup.Pi 1 X x, a * b = b * a) →
      ∀ q : ℕ, Module.Finite ℤ (IntegralHomology X q) := by
  induction r with
  | zero =>
    intro X _ x hP hvan hfg hcomm q
    apply hA X x hP ?_ hfg hcomm q
    intro i
    simpa only [Nat.add_assoc] using hvan (i + 1) (by omega)
  | succ r ih =>
    intro X _ x hP hvan hfg _ q
    let := hP
    have hsc : SimplyConnectedSpace X :=
      simplyConnected_of_pi_one_at_point x (hvan 0 (by omega))
    let := hsc
    have hPloop : PathConnectedSpace (Path x x) := loop_pathConnectedSpace x
    have hvanloop (i : ℕ) (hi : i ≠ r) :
        Subsingleton (HomotopyGroup.Pi (i + 1) (Path x x) (Path.refl x)) := by
      have : Subsingleton (HomotopyGroup.Pi (i + 2) X x) :=
        hvan (i + 1) (by omega)
      exact (loopPiEquiv x (i + 1)).symm.injective.subsingleton
    have hfgloop : Group.FG (HomotopyGroup.Pi (r + 1) (Path x x) (Path.refl x)) := by
      have : Group.FG (HomotopyGroup.Pi (r + 2) X x) := hfg
      exact Group.fg_of_surjective (f := (loopPiMulEquiv x r).toMonoidHom)
        (loopPiMulEquiv x r).surjective
    have hfiniteLoop (s : ℕ) : Module.Finite ℤ (IntegralHomology (Path x x) s) :=
      ih (Path x x) (Path.refl x) hPloop hvanloop hfgloop (loop_pi_one_comm x) s
    exact hD X x hsc hfiniteLoop q

/-- The frozen conclusion follows from the aspherical base case and the path-loop finite-type step. -/
theorem loop_homology_finite_of_induction_inputs
    (hA : AsphericalFiniteInput) (hD : DeloopingFiniteInput)
    (B : TopCat.{0}) (b : B) (r : ℕ) (hB : SimplyConnectedSpace B)
    (hvan : ∀ (w : B) (i : ℕ), i ≠ r →
      Subsingleton (HomotopyGroup.Pi (i + 2) B w))
    (hfg : Group.FG (HomotopyGroup.Pi (r + 2) B b)) (q : ℕ) :
    Module.Finite ℤ (IntegralHomology (Path b b) q) := by
  let := hB
  exact em_finite_by_loop_induction hA hD r (Path b b) (Path.refl b)
    (loop_pathConnectedSpace b) (loop_em_vanishing b r hvan)
    (loop_em_fg b r hfg) (loop_pi_one_comm b) q

end Submission.Obl.hs304_em_loop_homology_finite
