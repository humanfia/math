import Submission.Obl.Disk__framingKernelFromSixthHomotopy.Derivative
import Mathlib.Topology.Homotopy.Path

namespace Submission.Obl.Disk__framingKernelFromSixthHomotopy

open Set
open scoped unitInterval
open Submission.Lib.FramedDisk

noncomputable section

section Append

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable (p q : C(I × X, Y)) (join : ∀ x, p (1, x) = q (0, x))

/-- A family of paths on the double interval, extended constantly at both ends. -/
private def appendFields : C(ℝ × X, Y) where
  toFun z := if z.1 ≤ 1 then p (projIcc 0 1 zero_le_one z.1, z.2)
    else q (projIcc 0 1 zero_le_one (z.1 - 1), z.2)
  continuous_toFun := continuous_if_le continuous_fst continuous_const
    (p.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)).continuousOn
    (q.continuous.comp ((continuous_projIcc.comp
      (continuous_fst.sub continuous_const)).prodMk continuous_snd)).continuousOn
    fun z hz ↦ by simpa [hz, projIcc_right, projIcc_left] using join z.2

private theorem appendFields_left (u : I) (x : X) :
    appendFields p q join (u, x) = p (u, x) := by
  simp [appendFields, u.2.2]

private theorem appendFields_right (s : I) (x : X) :
    appendFields p q join (1 + (s : ℝ), x) = q (s, x) := by
  by_cases hs : s = 0
  · subst s
    simpa using appendFields_left p q join 1 x |>.trans (join x)
  · have h : ¬ 1 + (s : ℝ) ≤ 1 := by
      have : 0 < (s : ℝ) := (s.2.1).lt_of_ne (Ne.symm (unitInterval.coe_ne_zero.mpr hs))
      linarith
    simp [appendFields, h]

private theorem appendFields_const (x : X) (y : Y)
    (hp : ∀ u, p (u, x) = y) (hq : ∀ u, q (u, x) = y) (v : ℝ) :
    appendFields p q join (v, x) = y := by
  simp [appendFields, hp, hq]

end Append

variable {n : ℕ}

local notation "K" => (Submission.Lib.FixedDisk.ball n : Type)
local notation "b" => basepoint n
local notation "c" => forget n (basepoint n)

/-- Lift a based contraction of the underlying loop. At the end of the lift the
diffeomorphism is the identity at every point of the loop. -/
theorem exists_vertical_representative (p : Path b b)
    (H : (p.map (forget n).continuous).Homotopy (Path.refl c)) :
    ∃ q : Path b b, p.Homotopic q ∧ ∀ t, forget n (q t) = c := by
  let f : C(I × (I × K), Frame n) :=
    ⟨fun z ↦ (p z.2.1).val.2 (z.1, z.2.2),
      continuous_eval.comp (((p.continuous.comp continuous_snd.fst).subtype_val.snd).prodMk
        (continuous_fst.prodMk continuous_snd.snd))⟩
  let g : C(I × (I × K), Frame n) :=
    ⟨fun z ↦ derivativeFrame (H (z.1, z.2.1)) z.2.2.val,
      continuous_derivativeFrame.comp ((H.continuous.comp
        (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd.subtype_val)⟩
  have join (z : I × K) : f (1, z) = g (0, z) := by
    change (p z.1).val.2 (1, z.2) = derivativeFrame (H (0, z.1)) z.2.val
    rw [H.apply_zero]
    exact Subtype.ext ((p z.1).property.2.1 z.2)
  -- At stage s the framing runs through the original path, then through
  -- the derivative along the contraction from time 0 to s.
  let fields : C((I × I) × (I × K), Frame n) :=
    (appendFields f g join).comp ⟨fun z ↦
      ((1 + (z.1.1 : ℝ)) * (z.2.1 : ℝ), z.1.2, z.2.2), by fun_prop⟩
  let lift : C(I × I, Space n) := by
    refine ⟨fun z ↦ ⟨(H z, fields.curry z), ?_⟩, ?_⟩
    · refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun u x hx ↦ ?_⟩
      · change appendFields f g join ((1 + (z.1 : ℝ)) * (0 : I).val, z.2, x) = _
        simp only [Set.Icc.coe_zero, mul_zero]
        exact (appendFields_left f g join 0 (z.2, x)).trans ((p z.2).property.1 x)
      · change (appendFields f g join ((1 + (z.1 : ℝ)) * (1 : I).val, z.2, x)).val = _
        simp only [Set.Icc.coe_one, mul_one, appendFields_right]
        rfl
      · apply appendFields_const f g join
        · exact fun v ↦ (p z.2).property.2.2 v x hx
        · exact fun v ↦ derivativeFrame_boundary _ hx
    · exact (H.continuous.prodMk fields.curry.continuous).subtype_mk _
  have lift_zero (t : I) : lift (0, t) = p t := by
    apply Subtype.ext
    apply Prod.ext
    · exact H.apply_zero t
    · ext1 ⟨u, x⟩
      change appendFields f g join ((1 + (0 : I).val) * (u : ℝ), t, x) = f (u, t, x)
      simp only [Set.Icc.coe_zero, add_zero, one_mul]
      exact appendFields_left f g join u (t, x)
  have lift_end (s t : I) (hp : p t = b) (hH : ∀ v, H (v, t) = c) : lift (s, t) = b := by
    apply Subtype.ext
    apply Prod.ext
    · exact hH s
    · ext1 ⟨u, x⟩
      apply appendFields_const f g join
      · intro v
        change (p t).val.2 (v, x) = standard n
        rw [hp]
        rfl
      · intro v
        change derivativeFrame (H (v, t)) x.val = standard n
        rw [hH, derivativeFrame_basepoint]
  let q : Path b b := ⟨⟨fun t ↦ lift (1,t),
    lift.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    lift_end 1 0 p.source H.source, lift_end 1 1 p.target H.target⟩
  refine ⟨q, ⟨⟨⟨lift, lift_zero, fun _ ↦ rfl⟩, ?_⟩⟩, fun t ↦ H.apply_one t⟩
  intro s t ht
  rcases ht with ht | ht
  · subst t
    exact (lift_end s 0 p.source H.source).trans p.source.symm
  · obtain rfl : t = 1 := ht
    exact (lift_end s 1 p.target H.target).trans p.target.symm

end

end Submission.Obl.Disk__framingKernelFromSixthHomotopy
