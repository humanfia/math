-- Adapted from: here:o029
-- General induced-map API proved on branch x0090.
import Mathlib
import LeanPool.WhiteheadTheorem.HomotopyGroup.InducedMaps

/-!
# Continuous maps act by group homomorphisms on positive homotopy groups

This extends the type-valued induced maps imported from lean-pool. The
multiplication proof uses Mathlib's representative formula, whose two loop
arguments occur in reverse order.
-/

namespace Submission.Lib.HS304HomotopyMaps

open scoped Topology Topology.Homotopy

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Postcomposition commutes with concatenation of generalized loops. -/
theorem genLoop_map_transAt (n : ℕ) (x : X) (f : C(X, Y))
    (i : Fin (n + 1)) (p q : GenLoop (Fin (n + 1)) X x) :
    GenLoop.inducedMap (n + 1) x f (GenLoop.transAt i p q) =
      GenLoop.transAt i
        (GenLoop.inducedMap (n + 1) x f p) (GenLoop.inducedMap (n + 1) x f q) := by
  ext t
  change f ((GenLoop.transAt i p q) t) = _
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

/-- The homomorphism on positive homotopy groups induced by a continuous map. -/
def inducedMapHom (n : ℕ) (x : X) (f : C(X, Y)) :
    HomotopyGroup.Pi (n + 1) X x →* HomotopyGroup.Pi (n + 1) Y (f x) where
  toFun := HomotopyGroup.inducedMap (n + 1) x f
  map_one' := HomotopyGroup.inducedMap'_default _ _
  map_mul' := by
    intro a b
    refine Quotient.inductionOn₂ a b fun p q => ?_
    have hsource := HomotopyGroup.mul_spec (i := (0 : Fin (n + 1))) (p := p) (q := q)
    have htarget := HomotopyGroup.mul_spec (i := (0 : Fin (n + 1)))
      (p := GenLoop.inducedMap (n + 1) x f p)
      (q := GenLoop.inducedMap (n + 1) x f q)
    refine (congrArg (HomotopyGroup.inducedMap (n + 1) x f) hsource).trans ?_
    exact (congrArg Quotient.mk' (genLoop_map_transAt n x f 0 q p)).trans htarget.symm

/-- Functoriality of induced group homomorphisms. -/
theorem inducedMapHom_comp {Z : Type u} [TopologicalSpace Z] (n : ℕ) (x : X)
    (f : C(X, Y)) (g : C(Y, Z)) :
    inducedMapHom n x (g.comp f) =
      (inducedMapHom n (f x) g).comp (inducedMapHom n x f) := by
  ext a
  refine Quotient.inductionOn a fun p => ?_
  rfl

/-- The identity map induces the identity group homomorphism. -/
theorem inducedMapHom_id (n : ℕ) (x : X) :
    inducedMapHom n x (ContinuousMap.id X) = MonoidHom.id _ := by
  ext a
  refine Quotient.inductionOn a fun p => ?_
  rfl


/-- A homeomorphism induces a bijection on homotopy classes at corresponding
basepoints. -/
noncomputable def piEquivOfHomeomorph {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (m : ℕ) (x : X) :
    HomotopyGroup.Pi m X x ≃ HomotopyGroup.Pi m Y (e x) := by
  let f : C(X, Y) := ⟨e, e.continuous⟩
  apply Equiv.ofBijective (HomotopyGroup.inducedMap m x f)
  have h := HomotopyGroup.isIso_inducedPointedHom_of_isHomeomorph m x f e.isHomeomorph
  exact (Pointed.isIso_iff_bijective (HomotopyGroup.inducedPointedHom m x f)).mp h


/-- A homeomorphism induces a group isomorphism on positive homotopy groups. -/
noncomputable def piMulEquivOfHomeomorph {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) (x : X) :
    HomotopyGroup.Pi (n + 1) X x ≃* HomotopyGroup.Pi (n + 1) Y (e x) where
  toEquiv := piEquivOfHomeomorph e (n + 1) x
  map_mul' := (inducedMapHom n x ⟨e, e.continuous⟩).map_mul


end Submission.Lib.HS304HomotopyMaps
