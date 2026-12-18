import Submission.Obl.Clifford__roundProjection.Symmetry
import Submission.Lib.CliffordRotations.RotationProjected

/-! # Trial space with the prescribed norm

Only the restriction to the sphere is relevant. Inside the space of
signed polynomials take the perpendicular complement of the coefficients
vanishing on the sphere. All signed moments already lie in this space.
-/

open CliffordGaussianReturn MeasureTheory Set Filter
open Submission.Lib.CliffordProfile Submission.Lib.CliffordRound
open Submission.Lib.CliffordSobolev Submission.Lib.CliffordRotations
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Clifford__roundProjection

variable {k n : ℕ}

/-- The condition on the dot product removes all redundancy of the coordinates. -/
def trial (k n : ℕ) : Submodule ℝ (Coeffs k n) where
  carrier := {w | Signed (realize k n w) ∧
    ∀ v, (∀ p ∈ shell k, realize k n v p = 0) → dot v w = 0}
  zero_mem' := by simp [Signed, dot_def]
  add_mem' := by
    rintro u v ⟨⟨hu,hu'⟩,hou⟩ ⟨⟨hv,hv'⟩,hov⟩
    simp only [mem_ofPred_eq, map_add]
    refine ⟨⟨fun p hp q hq h e => ?_, fun p hp => ?_⟩, fun w hw => ?_⟩
    · rw [Pi.add_apply, Pi.add_apply, hu p hp q hq h e, hv p hp q hq h e]
    · rw [Pi.add_apply, Pi.add_apply, hu' p hp, hv' p hp, neg_add]
    · rw [dot_add_right, hou _ hw, hov _ hw, add_zero]
  smul_mem' := by
    rintro a u ⟨⟨hu,hu'⟩,hou⟩
    simp only [mem_ofPred_eq, map_smul]
    refine ⟨⟨fun p hp q hq h e => ?_, fun p hp => ?_⟩, fun w hw => ?_⟩
    · rw [Pi.smul_apply, Pi.smul_apply, hu p hp q hq h e]
    · rw [Pi.smul_apply, Pi.smul_apply, hu' p hp, smul_neg]
    · rw [dot_right, hou _ hw, mul_zero]

theorem moments_mem {f : Fn k} (hf : Smooth f) (hs : Signed f) (n : ℕ) :
    moments n f ∈ trial k n := by
  refine ⟨moments_signed hf hs n, fun v hv => ?_⟩
  rw [moments_pair hf]
  have h : mean (realize k n v * f) = mean (0 : Fn k) :=
    mean_congr fun p hp => by rw [Pi.mul_apply, hv p hp, zero_mul, Pi.zero_apply]
  simpa [mean, avg] using h

theorem word_add {u v : Fn k} (hu : Smooth u) (hv : Smooth v) (I : List (Spin k)) :
    ∀ p ∈ shell k, word I (u + v) p = word I u p + word I v p := by
  induction I with
  | nil => exact fun _ _ => rfl
  | cons i I ih =>
    intro p hp
    have hs : Smooth (u+v) := fun x hx => (hu x hx).add (hv x hx)
    have hI : Smooth (word I u + word I v) :=
      fun x hx => (smooth_word hu I x hx).add (smooth_word hv I x hx)
    exact (rot_congr (smooth_word hs I) hI ih i hp).trans
      (rot_add (smooth_word hu I) (smooth_word hv I) i hp)

theorem word_smul (u : Fn k) (a : ℝ) (I : List (Spin k)) :
    word I (a • u) = a • word I u := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    exact (congrArg (rot i) ih).trans (rot_scale_fun a _ i)

abbrev Words (k : ℕ) := {I : List (Spin k) // I.length ≤ 2*k + 20}

local instance wordsFinite (k : ℕ) : Fintype (Words k) :=
  (List.finite_length_le (Spin k) (2*k+20)).fintype

local instance shellCompact (k : ℕ) : CompactSpace (shell k) :=
  isCompact_iff_compactSpace.mp (shell_compact k)

def jets (k n : ℕ) : trial k n →ₗ[ℝ] (Words k → C(shell k, ℝ)) where
  toFun w I := ⟨fun p => word I.val (realize k n w) p, by
    have h : ContinuousOn (word I.val (realize k n w)) (shell k) :=
      fun x hx => (smooth_word (fun _ _ => (realize_diff w.val).contDiffAt)
        I.val x hx).continuousAt.continuousWithinAt
    exact h.domRestrict⟩
  map_add' u v := by
    ext I p
    change word I.val (realize k n (u.val + v.val)) p = _ + _
    rw [map_add]
    exact word_add (fun _ _ => (realize_diff _).contDiffAt)
      (fun _ _ => (realize_diff _).contDiffAt) _ _ p.property
  map_smul' a u := by
    ext I p
    change word I.val (realize k n (a • u.val)) p = _
    rw [map_smul, word_smul]
    rfl

theorem jets_injective (k n : ℕ) : Function.Injective (jets k n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  apply Subtype.ext
  apply (dot_eq_zero u.val).mp
  apply u.property.2 u.val
  intro p hp
  exact congrArg (fun z : Words k → C(shell k, ℝ) => z ⟨[], Nat.zero_le _⟩ ⟨p,hp⟩) hu

theorem jets_ball (u : trial k n) (h : ‖jets k n u‖ ≤ 1) :
    UnitBall (realize k n u) := by
  refine ⟨fun _ _ => (realize_diff _).contDiffAt, u.property.1, fun I hI p hp => ?_⟩
  have hi := (pi_norm_le_iff_of_nonneg zero_le_one).mp h ⟨I,hI⟩
  have hx := (ContinuousMap.norm_le _ zero_le_one).mp hi ⟨p,hp⟩
  rw [Real.norm_eq_abs] at hx
  exact hx

theorem jets_edge (u : trial k n) (h : ‖jets k n u‖ = 1) :
    Edge (realize k n u) := by
  have hu := jets_ball u h.le
  refine ⟨hu, ?_⟩
  by_contra! hn
  apply h.not_lt
  refine (pi_norm_lt_iff zero_lt_one).mpr fun I =>
    (ContinuousMap.norm_lt_iff _ zero_lt_one).mpr fun p => ?_
  rw [Real.norm_eq_abs]
  exact (hu.2.2 I.val I.property p.val p.property).lt_of_ne
    (hn I.val I.property p.val p.property)

/-- The finite-dimensional coordinates used both for the field and for the equation. -/
structure Scheme (k n : ℕ) (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] where
  read : D →L[ℝ] Coeffs k n
  pack : Coeffs k n →L[ℝ] D
  recover : ∀ f : Fn k, Smooth f → Signed f → read (pack (moments n f)) = moments n f
  ball : ∀ x : D, ‖x‖ ≤ 1 → UnitBall (realize k n (read x))
  edge : ∀ x : D, ‖x‖ = 1 → Edge (realize k n (read x))

theorem scheme_exists (k n : ℕ) :
    ∃ (D : Type) (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D)
      (_ : FiniteDimensional ℝ D), Nonempty (Scheme k n D) := by
  let e := LinearEquiv.ofInjective (jets k n) (jets_injective k n)
  let j := (trial k n).subtype
  obtain ⟨r, hr⟩ := j.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (trial k n).subtype_injective)
  refine ⟨(jets k n).range, inferInstance, inferInstance, inferInstance,
    ⟨⟨(j.comp e.symm.toLinearMap).toContinuousLinearMap,
      (e.toLinearMap.comp r).toContinuousLinearMap, ?_, ?_, ?_⟩⟩⟩
  · intro f hf hs
    let w : trial k n := ⟨moments n f, moments_mem hf hs n⟩
    change j (e.symm (e (r (j w)))) = j w
    rw [e.symm_apply_apply, show r (j w) = w from LinearMap.congr_fun hr w]
  · intro x
    obtain ⟨u,rfl⟩ := e.surjective x
    change ‖jets k n u‖ ≤ 1 → UnitBall (realize k n (j (e.symm (e u))))
    rw [e.symm_apply_apply]
    exact jets_ball u
  · intro x
    obtain ⟨u,rfl⟩ := e.surjective x
    change ‖jets k n u‖ = 1 → Edge (realize k n (j (e.symm (e u))))
    rw [e.symm_apply_apply]
    exact jets_edge u

end Submission.Obl.Clifford__roundProjection
