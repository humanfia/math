import Submission.ModularForms41
import Submission.Phi41Data
import Mathlib.Geometry.Manifold.Notation

namespace Submission.Helpers

open Complex Matrix UpperHalfPlane
open scoped CongruenceSubgroup Manifold MatrixGroups ModularForm OnePoint Pointwise Real

noncomputable def chudnovskyJLevelOne : SlashInvariantForm 𝒮ℒ 0 where
  toFun z := ModularForm.E₄ z ^ 3 / CuspForm.discriminant z
  slash_action_eq' γ hγ := by
    funext z
    have hdet : γ.det = 1 := Subgroup.HasDetOne.det_eq hγ
    have hE4 := congrFun
      (SlashInvariantForm.slash_action_eqn ModularForm.E₄ γ hγ) z
    have hDelta := congrFun
      (SlashInvariantForm.slash_action_eqn CuspForm.discriminant γ hγ) z
    simp [ModularForm.slash_apply, hdet, UpperHalfPlane.σ] at hE4 hDelta ⊢
    have hd := UpperHalfPlane.denom_ne_zero γ z
    field_simp [hd] at hE4 hDelta
    rw [hE4, hDelta]
    field_simp [hd]

@[simp] lemma chudnovskyJLevelOne_apply (z : ℍ) :
    chudnovskyJLevelOne z =
      ModularForm.E₄ z ^ 3 / CuspForm.discriminant z := rfl

lemma chudnovskyJLevelOne_smul (γ : SL(2, ℤ)) (z : ℍ) :
    chudnovskyJLevelOne (γ • z) = chudnovskyJLevelOne z := by
  have h := congrFun (SlashInvariantForm.slash_action_eqn chudnovskyJLevelOne
    (Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, rfl⟩) z
  change (((chudnovskyJLevelOne : ℍ → ℂ) ∣[(0 : ℤ)] γ) z) = _ at h
  rw [ModularForm.SL_slash_apply] at h
  simpa using h

noncomputable def chudnovskyJ1 : SlashInvariantForm ChudnovskyGamma0_41 0 where
  toFun z := chudnovskyE4At1 z ^ 3 / chudnovskyDeltaAt1 z
  slash_action_eq' γ hγ := by
    funext z
    have hdet : γ.det = 1 := Subgroup.HasDetOne.det_eq hγ
    have hE4 := congrFun
      (SlashInvariantForm.slash_action_eqn chudnovskyE4At1 γ hγ) z
    have hDelta := congrFun
      (SlashInvariantForm.slash_action_eqn chudnovskyDeltaAt1 γ hγ) z
    simp [ModularForm.slash_apply, hdet, UpperHalfPlane.σ] at hE4 hDelta ⊢
    have hd := UpperHalfPlane.denom_ne_zero γ z
    field_simp [hd] at hE4 hDelta
    rw [hE4, hDelta]
    field_simp [hd]

noncomputable def chudnovskyJ41 : SlashInvariantForm ChudnovskyGamma0_41 0 where
  toFun z := chudnovskyE4At41 z ^ 3 / chudnovskyDeltaAt41 z
  slash_action_eq' γ hγ := by
    funext z
    have hdet : γ.det = 1 := Subgroup.HasDetOne.det_eq hγ
    have hE4 := congrFun
      (SlashInvariantForm.slash_action_eqn chudnovskyE4At41 γ hγ) z
    have hDelta := congrFun
      (SlashInvariantForm.slash_action_eqn chudnovskyDeltaAt41 γ hγ) z
    simp [ModularForm.slash_apply, hdet, UpperHalfPlane.σ] at hE4 hDelta ⊢
    have hd := UpperHalfPlane.denom_ne_zero γ z
    field_simp [hd] at hE4 hDelta
    rw [hE4, hDelta]
    field_simp [hd]

@[simp] lemma chudnovskyJ1_apply (z : ℍ) :
    chudnovskyJ1 z = ModularForm.E₄ z ^ 3 / CuspForm.discriminant z := rfl

@[simp] lemma chudnovskyJ41_apply (z : ℍ) :
    chudnovskyJ41 z =
      ModularForm.E₄ (chudnovskyScale41 • z) ^ 3 /
        CuspForm.discriminant (chudnovskyScale41 • z) := by
  change chudnovskyE4At41 z ^ 3 / chudnovskyDeltaAt41 z = _
  rw [chudnovskyE4At41_apply, chudnovskyDeltaAt41_apply]

lemma chudnovskyJ1_eq_levelOne (z : ℍ) :
    chudnovskyJ1 z = chudnovskyJLevelOne z := rfl

lemma chudnovskyJ41_eq_levelOne (z : ℍ) :
    chudnovskyJ41 z = chudnovskyJLevelOne (chudnovskyScale41 • z) := by
  rw [chudnovskyJ41_apply, chudnovskyJLevelOne_apply]

lemma mdifferentiable_chudnovskyJ1 : MDiff chudnovskyJ1 := by
  change MDiff fun z => chudnovskyE4At1 z ^ 3 / chudnovskyDeltaAt1 z
  have hDelta : ∀ z : ℍ, chudnovskyDeltaAt1 z ≠ 0 := by
    intro z
    rw [chudnovskyDeltaAt1_apply]
    exact ModularForm.discriminant_ne_zero z
  exact (chudnovskyE4At1.holo'.pow 3).div chudnovskyDeltaAt1.holo'
    hDelta

lemma mdifferentiable_chudnovskyJ41 : MDiff chudnovskyJ41 := by
  change MDiff fun z => chudnovskyE4At41 z ^ 3 / chudnovskyDeltaAt41 z
  have hDelta : ∀ z : ℍ, chudnovskyDeltaAt41 z ≠ 0 := by
    intro z
    rw [chudnovskyDeltaAt41_apply]
    exact ModularForm.discriminant_ne_zero _
  exact (chudnovskyE4At41.holo'.pow 3).div chudnovskyDeltaAt41.holo'
    hDelta

def phi41Eval {R : Type*} [CommRing R] (x y : R) : R :=
  phi41Coeffs.foldl (fun s t =>
    s + t.c * if t.i = t.j then x ^ t.i * y ^ t.j
      else x ^ t.i * y ^ t.j + x ^ t.j * y ^ t.i)
    (x ^ 42 + y ^ 42)

lemma phi41Eval_comm {R : Type*} [CommRing R] (x y : R) :
    phi41Eval x y = phi41Eval y x := by
  unfold phi41Eval
  congr 1
  · funext s t
    split_ifs with h
    · rw [h]
      ring
    · ring
  · ring

set_option maxRecDepth 100000 in
noncomputable def chudnovskyPhi41 : SlashInvariantForm ChudnovskyGamma0_41 0 where
  toFun z := phi41Eval (chudnovskyJ1 z) (chudnovskyJ41 z)
  slash_action_eq' γ hγ := by
    funext z
    have hdet : γ.det = 1 := Subgroup.HasDetOne.det_eq hγ
    have hJ1 := congrFun (SlashInvariantForm.slash_action_eqn chudnovskyJ1 γ hγ) z
    have hJ41 := congrFun (SlashInvariantForm.slash_action_eqn chudnovskyJ41 γ hγ) z
    simp [ModularForm.slash_apply, hdet, UpperHalfPlane.σ] at hJ1 hJ41 ⊢
    rw [hJ1, hJ41]

end Submission.Helpers
