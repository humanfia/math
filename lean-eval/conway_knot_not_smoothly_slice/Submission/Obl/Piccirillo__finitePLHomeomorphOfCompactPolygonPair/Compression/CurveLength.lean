-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CurveLength.lean.
import Mathlib

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CurveLength

open Set Filter Function Metric Asymptotics
open scoped Topology ContDiff ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E]

/-- Cumulative signed length on a parametrized real curve. -/
noncomputable def lengthFrom (f : ℝ → E) (a t : ℝ) : ℝ := variationOnFromTo f univ a t

theorem sub_length {f : ℝ → E} (bv : LocallyBoundedVariationOn f univ) (a x y : ℝ) :
    lengthFrom f a y - lengthFrom f a x = lengthFrom f x y :=
  variationOnFromTo.sub_right bv (mem_univ a) (mem_univ y) (mem_univ x)

theorem length_eq {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) :
    lengthFrom f a b = (eVariationOn f (Icc a b)).toReal := by
  simpa only [lengthFrom,univ_inter] using variationOnFromTo.eq_of_le f univ hab

/-- Local finiteness of variation on neighborhoods implies finiteness on
each compact interval. -/
theorem locally_bounded_of_neighbors {f : ℝ → E}
    (localBV : ∀ x : ℝ, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ BoundedVariationOn f U) :
    LocallyBoundedVariationOn f univ := by
  intro a b _ _
  rw [univ_inter]
  by_cases hab : a ≤ b
  · choose U op mem bv using localBV
    let C (x : ℝ) := (Subtype.val : Icc a b → ℝ) ⁻¹' U x
    obtain ⟨t,ta,mono,⟨m,hm⟩,each⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
      (c := C) (fun x => (op x).preimage continuous_subtype_val)
      (fun x _ => mem_iUnion.mpr ⟨x.val,mem x.val⟩)
    have part (n : ℕ) : BoundedVariationOn f (Icc a (t n).val) := by
      induction n with
      | zero => rw [ta,Icc_self]; exact BoundedVariationOn.of_subsingleton subsingleton_singleton
      | succ n ih =>
        obtain ⟨i,inc⟩ := each n
        have ab' := (t n).property.1
        have bc : (t n).val ≤ (t (n+1)).val := mono (Nat.le_succ n)
        have small := (bv i).mono (show Icc (t n).val (t (n+1)).val ⊆ U i by
          intro x hx
          exact inc (show (⟨x,ab'.trans hx.1,hx.2.trans (t (n+1)).property.2⟩ : Icc a b) ∈ _ from hx))
        have e := eVariationOn.Icc_add_Icc f ab' bc (mem_univ (t n).val)
        simp only [univ_inter] at e
        change eVariationOn f _ ≠ ⊤
        rw [← e]
        exact ENNReal.add_ne_top.mpr ⟨ih,small⟩
    simpa [hm m le_rfl] using part m
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hab)]
    exact BoundedVariationOn.of_subsingleton subsingleton_empty

theorem length_le_of_lipschitz {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) {L : ℝ≥0}
    (lip : LipschitzOnWith L f (Icc a b)) :
    lengthFrom f a b ≤ L*(b-a) := by
  have h := lip.comp_eVariationOn_le (g := id) (mapsTo_id (Icc a b))
  rw [Function.comp_id,eVariationOn_id_Icc] at h
  simpa only [length_eq hab,ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    using ENNReal.toReal_mono (by finiteness) h

variable [NormedSpace ℝ E]

theorem smooth_locally_bounded {f : ℝ → E} (sf : ContDiff ℝ ∞ f) :
    LocallyBoundedVariationOn f univ := by
  intro a b _ _
  simp only [univ_inter]
  obtain ⟨L,lip⟩ := sf.contDiffOn.exists_lipschitzOnWith (by decide) (convex_Icc a b) isCompact_Icc
  exact lip.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc a b)

/-- Differentiation of signed arc length along a smooth real parametrization. -/
theorem hasDerivAt_length {f : ℝ → E} (sf : ContDiff ℝ ∞ f) (a x : ℝ) :
    HasDerivAt (lengthFrom f a) ‖deriv f x‖ x := by
  let v := deriv f x
  have strict := sf.contDiffAt.hasStrictDerivAt (sf.differentiable (by decide) x).hasDerivAt (by decide)
  have lin := hasStrictFDerivAt_iff_isLittleO.mp strict.hasStrictFDerivAt
  rw [hasDerivAt_iff_isLittleO,isLittleO_iff]
  intro ε pos
  obtain ⟨U,uN,V,vN,near⟩ := mem_nhds_prod_iff.mp (lin.bound pos)
  obtain ⟨r,hr,uv⟩ := Metric.mem_nhds_iff.mp (inter_mem uN vN)
  let B := ball x r
  have est {u w : ℝ} (hu : u ∈ B) (hw : w ∈ B) :
      |dist (f u) (f w) - ‖v‖ * dist u w| ≤ ε * dist u w := by
    have p := near (show (u,w) ∈ U ×ˢ V from ⟨(uv hu).1,(uv hw).2⟩)
    change ‖f u - f w - (u-w) • v‖ ≤ ε*‖u-w‖ at p
    simpa only [dist_eq_norm,norm_smul,mul_comm ‖v‖] using
      (abs_norm_sub_norm_le (f u-f w) ((u-w) • v)).trans p
  let k : ℝ≥0 := ⟨‖v‖+ε,by positivity⟩
  have lip : LipschitzOnWith k f B := LipschitzOnWith.of_dist_le_mul fun u hu w hw => by
    change dist _ _ ≤ (‖v‖+ε)*_
    linarith [(abs_le.mp (est hu hw)).2,mul_add (dist u w) ‖v‖ ε,
      add_mul ‖v‖ ε (dist u w)]
  have bv := smooth_locally_bounded sf
  have ordered {u w : ℝ} (hu : u ∈ B) (hw : w ∈ B) (le : u ≤ w) :
      |lengthFrom f u w - ‖v‖*(w-u)| ≤ ε*(w-u) := by
    have sub : Icc u w ⊆ B := (convex_ball x r).ordConnected.out hu hw
    have l := length_le_of_lipschitz le (lip.mono sub)
    have b : BoundedVariationOn f (Icc u w) := by simpa using bv u w (mem_univ _) (mem_univ _)
    have lo := b.dist_le (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)
    rw [← length_eq le] at lo
    have e := (abs_le.mp (est hu hw)).1
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr le),neg_sub] at e
    change lengthFrom f u w ≤ (‖v‖+ε)*(w-u) at l
    rw [add_mul] at l
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  filter_upwards [ball_mem_nhds x hr] with y hy
  change ‖lengthFrom f a y - lengthFrom f a x - (y-x)*‖v‖‖ ≤ ε*‖y-x‖
  rw [sub_length bv,mul_comm (y-x),Real.norm_eq_abs,Real.norm_eq_abs]
  have hx : x ∈ B := mem_ball_self hr
  rcases le_total x y with h | h
  · simpa [abs_of_nonneg (sub_nonneg.mpr h)] using ordered hx hy h
  · have rev : lengthFrom f x y = -lengthFrom f y x := variationOnFromTo.eq_neg_swap ..
    rw [rev,show y-x = -(x-y) by abel,mul_neg,neg_sub_neg,abs_neg,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm]
    exact ordered hy hx h

/-- At a regular point signed length is a smooth coordinate with positive
derivative. -/
theorem smooth_length_at {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : ℝ → F} (sf : ContDiff ℝ ∞ f) (a x : ℝ) (reg : deriv f x ≠ 0) :
    ContDiffAt ℝ ∞ (lengthFrom f a) x := by
  let V := {s : ℝ | deriv f s ≠ 0}
  have sd := (contDiff_infty_iff_deriv.mp sf).2
  have op : IsOpen V := isOpen_ne_fun sd.continuous continuous_const
  apply ContDiffOn.contDiffAt (s := V) _ (op.mem_nhds reg)
  apply (contDiffOn_infty_iff_deriv_of_isOpen op).mpr
  refine ⟨fun t _ => (hasDerivAt_length sf a t).differentiableAt.differentiableWithinAt,?_⟩
  apply ContDiffOn.congr (f := fun t => ‖deriv f t‖)
  · exact fun t ht => (sd.contDiffAt.norm ℝ ht).contDiffWithinAt
  · exact fun t _ => (hasDerivAt_length sf a t).deriv

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CurveLength
