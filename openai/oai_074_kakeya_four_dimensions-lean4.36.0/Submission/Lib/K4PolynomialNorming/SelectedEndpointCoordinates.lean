/-
Adapted from: here:root
Original proofs by session x0001.
-/
import Submission.Lib.K4PolynomialNorming.LinearEndpointCoordinates
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith

namespace Submission.Lib.K4PolynomialNorming

noncomputable def splitFirstLinearCoordinates (n : ℕ) :
    (Fin (n + 1) → ℝ) ≃L[ℝ] ((Fin n → ℝ) × ℝ) :=
  (show (Fin (n + 1) → ℝ) ≃ₗ[ℝ] ((Fin n → ℝ) × ℝ) from
    { toFun := fun x => (Fin.tail x,x 0)
      invFun := fun z => Fin.cons z.2 z.1
      left_inv := fun x => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      right_inv := fun z => rfl
      map_add' := fun x y => rfl
      map_smul' := fun a x => rfl }).toContinuousLinearEquiv

noncomputable def swapControlCoordinates (n : ℕ) (j : Fin (n + 1)) :
    (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  (show (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) from
    { toFun := fun x i => x (Equiv.swap 0 j i)
      invFun := fun x i => x (Equiv.swap 0 j i)
      left_inv := fun x => by ext i; simp
      right_inv := fun x => by ext i; simp
      map_add' := fun x y => rfl
      map_smul' := fun a x => rfl }).toContinuousLinearEquiv

theorem swapControlCoordinates_abs_det (n : ℕ) (j : Fin (n + 1)) :
    |LinearMap.det (swapControlCoordinates n j).toLinearMap| = 1 := by
  have hs : (swapControlCoordinates n j).toLinearMap ∘ₗ
      (swapControlCoordinates n j).toLinearMap = LinearMap.id := by
    ext x i
    simp [swapControlCoordinates]
  have hd := congrArg LinearMap.det hs
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  have ha : |LinearMap.det (swapControlCoordinates n j).toLinearMap| ^ 2 = 1 := by
    rw [pow_two, ← abs_mul, hd]
    norm_num
  nlinarith [abs_nonneg (LinearMap.det (swapControlCoordinates n j).toLinearMap)]

/-- Select any output coordinate as the extra fiber variable, preserving
the absolute determinant of the full linear endpoint. -/
noncomputable def selectedEndpointCoordinates (n : ℕ)
    (G : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) (j : Fin (n + 1)) :
    ((Fin n → ℝ) × ℝ) ≃L[ℝ] ((Fin n → ℝ) × ℝ) :=
  (splitFirstLinearCoordinates n).symm.trans
    (G.trans ((swapControlCoordinates n j).trans (splitFirstLinearCoordinates n)))

theorem selectedEndpointCoordinates_abs_det (n : ℕ)
    (G : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) (j : Fin (n + 1)) :
    |LinearMap.det (selectedEndpointCoordinates n G j).toLinearMap| =
      |LinearMap.det G.toLinearMap| := by
  let s := (splitFirstLinearCoordinates n).toLinearEquiv
  let f := (swapControlCoordinates n j).toLinearMap ∘ₗ G.toLinearMap
  change |LinearMap.det (s.toLinearMap ∘ₗ f ∘ₗ s.symm.toLinearMap)| = _
  rw [LinearMap.det_conj]
  change |LinearMap.det ((swapControlCoordinates n j).toLinearMap ∘ₗ G.toLinearMap)| = _
  rw [LinearMap.det_comp, abs_mul, swapControlCoordinates_abs_det, one_mul]

/-- In the original duration coordinates, the selected inverse kernel is
exactly the inverse image of that selected coordinate's unit vector. -/
theorem selectedEndpointCoordinates_inverse_direction (n : ℕ)
    (G : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) (j : Fin (n + 1)) :
    (splitFirstLinearCoordinates n).symm
        ((selectedEndpointCoordinates n G j).symm (0,1)) =
      G.symm (Pi.single (M := fun _ : Fin (n + 1) => ℝ) j (1 : ℝ)) := by
  have he : (splitFirstLinearCoordinates n).symm (0,1) = Pi.single (M := fun _ : Fin (n + 1) => ℝ) 0 (1 : ℝ) := by
    ext i
    change Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (1 : ℝ) (0 : Fin n → ℝ) i = _
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [Pi.single_apply]
    · simp [Pi.single_apply, Fin.succ_ne_zero]
  have hp : (swapControlCoordinates n j).symm (Pi.single (M := fun _ : Fin (n + 1) => ℝ) 0 (1 : ℝ)) =
      Pi.single (M := fun _ : Fin (n + 1) => ℝ) j (1 : ℝ) := by
    ext i
    change (Pi.single (M := fun _ : Fin (n + 1) => ℝ) 0 (1 : ℝ)) (Equiv.swap 0 j i) = _
    simp only [Pi.single_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  change (splitFirstLinearCoordinates n).symm
    ((splitFirstLinearCoordinates n)
      (G.symm ((swapControlCoordinates n j).symm
        ((splitFirstLinearCoordinates n).symm (0,1))))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, he, hp]

end Submission.Lib.K4PolynomialNorming

