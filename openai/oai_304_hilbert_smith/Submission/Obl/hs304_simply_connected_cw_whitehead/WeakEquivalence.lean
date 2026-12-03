-- Adapted from LOT session x0445, o123 branch x0445, commit 57e7e4d; Submission/Obl/hs304_cw_integral_em_homotopy_equiv/WeakEquivalence.lean
import LeanPool.WhiteheadTheorem.Defs
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.HomotopyInvariance

namespace Submission.Obl.hs304_simply_connected_cw_whitehead

open scoped ContinuousMap
open Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.BasepointPath

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A right homotopy inverse to a weak equivalence is itself a weak equivalence. -/
theorem weakEquiv_of_right_inverse {f : C(X, Y)} (hf : IsWeakHomotopyEquiv f)
    (g : C(Y, X)) (H : (f.comp g).Homotopic (ContinuousMap.id Y)) :
    IsWeakHomotopyEquiv g := by
  refine ⟨hf.1.map f, fun n y => ?_⟩
  let T := HomotopyGroup.piEquiv n (H.some.evalAt y)
  have heq : T ∘ _root_.HomotopyGroup.inducedMap n y (f.comp g) = id := by
    funext a
    exact (HomotopyGroup.transport_inducedMap_of_homotopy n y H.some a).trans
      (HomotopyGroup.inducedMap_id n y a)
  have hcomp : Function.Bijective (_root_.HomotopyGroup.inducedMap n y (f.comp g)) := by
    have hT : Function.Bijective (T ∘ _root_.HomotopyGroup.inducedMap n y (f.comp g)) := by
      rw [heq]
      exact Function.bijective_id
    exact (Function.Bijective.of_comp_iff' T.bijective _).mp hT
  have hc : Function.Bijective
      (_root_.HomotopyGroup.inducedMap n (g y) f ∘
        _root_.HomotopyGroup.inducedMap n y g) := by
    have he : (_root_.HomotopyGroup.inducedMap n (g y) f ∘
        _root_.HomotopyGroup.inducedMap n y g) =
        _root_.HomotopyGroup.inducedMap n y (f.comp g) := by
      funext a
      exact HomotopyGroup.inducedMap_comp n y g f a
    rw [he]
    exact hcomp
  exact (Function.Bijective.of_comp_iff' (hf.2 n (g y)) _).mp hc

/-- Naturality of basepoint transport transfers a homotopy-group bijection. -/
theorem inducedMap_bijective_of_path (n : ℕ) (f : C(X, Y)) {w x : X} (p : Path w x)
    (hf : Function.Bijective (_root_.HomotopyGroup.inducedMap n w f)) :
    Function.Bijective (_root_.HomotopyGroup.inducedMap n x f) := by
  let eS := HomotopyGroup.piEquiv n p
  let eT := HomotopyGroup.piEquiv n (p.map f.continuous)
  have he : _root_.HomotopyGroup.inducedMap n x f =
      eT ∘ _root_.HomotopyGroup.inducedMap n w f ∘ eS.symm := by
    funext a
    have h := HomotopyGroup.changeBasePt_naturality n p f (eS.symm a)
    change _root_.HomotopyGroup.inducedMap n x f (eS (eS.symm a)) =
      eT (_root_.HomotopyGroup.inducedMap n w f (eS.symm a)) at h
    simpa only [Equiv.apply_symm_apply, Function.comp_apply] using h
  rw [he]
  exact eT.bijective.comp (hf.comp eS.symm.bijective)

/-- Between simply connected spaces, higher homotopy-group bijections at one
point suffice for a weak homotopy equivalence. -/
theorem weakEquiv_of_one_point [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X, Y)) (w : X)
    (hf : ∀ m : ℕ, Function.Bijective (_root_.HomotopyGroup.inducedMap (m + 2) w f)) :
    IsWeakHomotopyEquiv f := by
  refine ⟨inferInstance, fun n x => ?_⟩
  rcases n with _ | (_ | n)
  · letI : Subsingleton (_root_.HomotopyGroup.Pi 0 X x) :=
      (_root_.HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := x)).injective.subsingleton
    letI : Subsingleton (_root_.HomotopyGroup.Pi 0 Y (f x)) :=
      (_root_.HomotopyGroup.pi0EquivZerothHomotopy (X := Y) (x := f x)).injective.subsingleton
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨default, Subsingleton.elim _ _⟩⟩
  · letI : Subsingleton (_root_.HomotopyGroup.Pi 1 X x) :=
      (_root_.HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).injective.subsingleton
    letI : Subsingleton (_root_.HomotopyGroup.Pi 1 Y (f x)) :=
      (_root_.HomotopyGroup.pi1EquivFundamentalGroup (X := Y) (x := f x)).injective.subsingleton
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨default, Subsingleton.elim _ _⟩⟩
  · exact inducedMap_bijective_of_path (n + 2) f (PathConnectedSpace.somePath w x) (hf n)

end Submission.Obl.hs304_simply_connected_cw_whitehead
