-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/VanishingPrimitive.lean.
-- Original provenance comments are retained below.
import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Isomorphisms

/-! Extending a primitive while retaining its prescribed vanishing submodule. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open LinearMap

noncomputable section

variable {B V W Z A : Type} [Ring B] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [AddCommGroup A] [Module B V] [Module B W] [Module B Z] [Module B A]

/-- Exactness after quotienting by specified submodules gives a primitive
which vanishes on the smaller specified submodule. -/
theorem exists_primitive_vanishing_on_submodule (hA : Module.Baer B A)
    (d : V →ₗ[B] W) (δ : Z →ₗ[B] V) (S : Submodule B V) (T : Submodule B W)
    (hd : S ≤ T.comap d)
    (hex : ∀ v : V, d v ∈ T → ∃ z : Z, v - δ z ∈ S)
    (f : V →ₗ[B] A) (hS : S ≤ LinearMap.ker f) (hf : ∀ z : Z, f (δ z) = 0) :
    ∃ g : W →ₗ[B] A, (∀ v : V, g (d v) = f v) ∧ T ≤ LinearMap.ker g := by
  let fQ : V ⧸ S →ₗ[B] A := S.liftQ f hS
  let dQ : V ⧸ S →ₗ[B] W ⧸ T := S.mapQ T d hd
  have hker : LinearMap.ker dQ ≤ LinearMap.ker fQ := by
    intro q hq
    obtain ⟨v, rfl⟩ := S.mkQ_surjective q
    have hdv : T.mkQ (d v) = 0 := hq
    obtain ⟨z, hz⟩ := hex v ((Submodule.Quotient.mk_eq_zero T).mp hdv)
    have he : f (v - δ z) = 0 := hS hz
    rw [map_sub, hf z, sub_zero] at he
    exact he
  let h : LinearMap.range dQ →ₗ[B] A :=
    ((LinearMap.ker dQ).liftQ fQ hker).comp dQ.quotKerEquivRange.symm.toLinearMap
  have hh (q : V ⧸ S) : h ⟨dQ q, LinearMap.mem_range_self _ q⟩ = fQ q := by
    change (LinearMap.ker dQ).liftQ fQ hker
      (dQ.quotKerEquivRange.symm ⟨dQ q, LinearMap.mem_range_self _ q⟩) = fQ q
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  obtain ⟨H, hH⟩ := hA.extension_property (LinearMap.range dQ).subtype Subtype.val_injective h
  refine ⟨H.comp T.mkQ, ?_, ?_⟩
  · intro v
    calc
      (H.comp T.mkQ) (d v) = H (dQ (S.mkQ v)) := rfl
      _ = h ⟨dQ (S.mkQ v), LinearMap.mem_range_self _ _⟩ :=
        LinearMap.congr_fun hH ⟨dQ (S.mkQ v), LinearMap.mem_range_self _ _⟩
      _ = fQ (S.mkQ v) := hh _
      _ = f v := rfl
  · intro w hw
    change H (T.mkQ w) = 0
    rw [show T.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero T).mpr hw, map_zero]

end

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
