import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.BasepointPath

/-!
Original work from o029, session x0165, commits 8e0acde and dc89936.
The allowed pinned-source adaptation in BasepointPath retains its own attribution.

# Homotopy invariance with moving basepoints

A homotopy induces equality of the two homotopy-group maps after transport
along the path traced by the image of the basepoint. Consequently genuine
homotopy equivalences induce bijections, and group isomorphisms in positive degrees.
-/

namespace Submission.Obl.hs304_postnikov_mapping_fiber_homotopy
namespace BasepointPath

open scoped Topology unitInterval Topology.Homotopy ContinuousMap

universe u

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace GenLoop

/-- A target homotopy gives a level homotopy on each based cube. -/
def levelHomotopyOfHomotopy (n : ℕ) (x : X) {f g : C(X, Y)} (H : f.Homotopy g)
    (p : _root_.GenLoop (Fin n) X x) :
    LevelHomotopy (_root_.GenLoop.inducedMap n x f p) (_root_.GenLoop.inducedMap n x g p)
      (H.evalAt x) where
  toFun z := H (z.1, p z.2)
  continuous_toFun := by fun_prop
  map_zero_left z := H.apply_zero (p z)
  map_one_left z := H.apply_one (p z)
  prop' t z hz := congrArg (fun w => H (t, w)) (p.property z hz)

end GenLoop

namespace HomotopyGroup

/-- The identity map acts as the identity, in all degrees. -/
theorem inducedMap_id (n : ℕ) (x : X) (a : π_ n X x) :
    _root_.HomotopyGroup.inducedMap n x (ContinuousMap.id X) a = a := by
  induction a using Quotient.inductionOn with
  | h p => rfl

/-- Functoriality on homotopy groups, in all degrees. -/
theorem inducedMap_comp (n : ℕ) (x : X) (f : C(X, Y)) (g : C(Y, Z)) (a : π_ n X x) :
    _root_.HomotopyGroup.inducedMap n (f x) g (_root_.HomotopyGroup.inducedMap n x f a) =
      _root_.HomotopyGroup.inducedMap n x (g.comp f) a := by
  induction a using Quotient.inductionOn with
  | h p => rfl

/-- Homotopic maps induce equal maps after transporting the moving basepoint. -/
theorem transport_inducedMap_of_homotopy (n : ℕ) (x : X) {f g : C(X, Y)}
    (H : f.Homotopy g) (a : π_ n X x) :
    changeBasePt n (H.evalAt x) (_root_.HomotopyGroup.inducedMap n x f a) =
      _root_.HomotopyGroup.inducedMap n x g a := by
  induction a using Quotient.inductionOn with
  | h p =>
    exact Quotient.sound (GenLoop.homotopic_of_levelHomotopy_along_homotopic_paths
      (GenLoop.ChangeBasePt.get (_root_.GenLoop.inducedMap n x f p) (H.evalAt x)).levelHomotopy
      (GenLoop.levelHomotopyOfHomotopy n x H p) (Path.Homotopic.refl _))

/-- A left homotopy inverse makes the induced homotopy-group map injective. -/
theorem inducedMap_injective_of_left_homotopy (n : ℕ) (x : X) (f : C(X, Y)) (g : C(Y, X))
    (H : (g.comp f).Homotopy (ContinuousMap.id X)) :
    Function.Injective (_root_.HomotopyGroup.inducedMap n x f) := by
  let T : π_ n Y (f x) → π_ n X x :=
    fun b => changeBasePt n (H.evalAt x) (_root_.HomotopyGroup.inducedMap n (f x) g b)
  have hT : Function.LeftInverse T (_root_.HomotopyGroup.inducedMap n x f) := by
    intro a
    exact (congrArg (changeBasePt n (H.evalAt x)) (inducedMap_comp n x f g a)).trans
      ((transport_inducedMap_of_homotopy n x H a).trans (inducedMap_id n x a))
  exact hT.injective

/-- A right homotopy inverse gives surjectivity at points in the image of that inverse. -/
theorem inducedMap_surjective_of_right_homotopy (n : ℕ) (y : Y) (f : C(X, Y)) (g : C(Y, X))
    (H : (f.comp g).Homotopy (ContinuousMap.id Y)) :
    Function.Surjective (_root_.HomotopyGroup.inducedMap n (g y) f) := by
  let p := H.evalAt y
  intro c
  let d := changeBasePt n p c
  refine ⟨_root_.HomotopyGroup.inducedMap n y g d, (piEquiv n p).injective ?_⟩
  exact (congrArg (changeBasePt n p) (inducedMap_comp n y g f d)).trans
    ((transport_inducedMap_of_homotopy n y H d).trans (inducedMap_id n y d))

/-- A homotopy equivalence induces a bijection at the image of each basepoint. -/
theorem inducedMap_bijective_of_homotopyEquiv (n : ℕ) (x : X) (e : X ≃ₕ Y) :
    Function.Bijective (_root_.HomotopyGroup.inducedMap n x e.toFun) := by
  let H := e.left_inv.some
  constructor
  · exact inducedMap_injective_of_left_homotopy n x e.toFun e.invFun H
  · intro b
    let p := H.evalAt x
    let q := p.map e.toFun.continuous
    let c := (piEquiv n q).symm b
    obtain ⟨a, ha⟩ := inducedMap_surjective_of_right_homotopy n (e x) e.toFun e.invFun
      e.right_inv.some c
    refine ⟨changeBasePt n p a, ?_⟩
    exact (changeBasePt_naturality n p e.toFun a).trans
      ((congrArg (changeBasePt n q) ha).trans ((piEquiv n q).apply_symm_apply b))

/-- The homotopy-group equivalence supplied by a homotopy equivalence of spaces. -/
noncomputable def piEquivOfHomotopyEquiv (n : ℕ) (x : X) (e : X ≃ₕ Y) :
    π_ n X x ≃ π_ n Y (e x) :=
  Equiv.ofBijective (_root_.HomotopyGroup.inducedMap n x e.toFun)
    (inducedMap_bijective_of_homotopyEquiv n x e)

/-- Positive-degree homotopy groups are isomorphic under homotopy equivalences. -/
noncomputable def piMulEquivOfHomotopyEquiv (n : ℕ) (x : X) (e : X ≃ₕ Y) :
    π_ (n + 1) X x ≃* π_ (n + 1) Y (e x) :=
  MulEquiv.ofBijective (Submission.Lib.HS304HomotopyMaps.inducedMapHom n x e.toFun)
    (inducedMap_bijective_of_homotopyEquiv (n + 1) x e)

end HomotopyGroup

end BasepointPath
end Submission.Obl.hs304_postnikov_mapping_fiber_homotopy
