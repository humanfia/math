-- Adapted from o048, session x0111, d16597b, ExchangeSites.lean.
import Submission.Obl.Piccirillo__halfTwistOfBranchMeridian.ConfigurationPaths

namespace Submission.Obl.Piccirillo__halfTwistOfBranchMeridian

open Function Set

/-- A marked center, an oriented radius for two moving points, and a finite
listing of the stationary points outside the closed disk of that radius. -/
abbrev ExchangeSite (ι : Type*) :=
  {s : (Option ι → ℂ) × ℂ //
    Injective s.1 ∧ s.2 ≠ 0 ∧ ∀ i, ‖s.2‖ < dist (s.1 none) (s.1 (some i))}

/-- Moving a small disk and its oriented radius through a finite set of
stationary strands permits every other placement of the local half twist. -/
theorem joined_exchange_sites {ι : Type*} [Finite ι] (a b : ExchangeSite ι) : Joined a b := by
  classical
  let _ := Fintype.ofFinite ι
  let centers := (joined_ordered_configurations a.val.1 b.val.1 a.property.1 b.property.1).somePath
  let C (t : unitInterval) := (centers t).val
  have cc (i : Option ι) : Continuous (fun t => C t i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp centers.continuous)
  have c0 : C 0 = a.val.1 := congrArg Subtype.val centers.source
  have c1 : C 1 = b.val.1 := congrArg Subtype.val centers.target
  have ci (t) : Injective (C t) := (centers t).property
  let bound : Option ι → unitInterval → ℝ
    | none, _ => max ‖a.val.2‖ ‖b.val.2‖ + 1
    | some i, t => dist (C t none) (C t (some i))
  let δ (t : unitInterval) := Finset.univ.inf' Finset.univ_nonempty (fun i => bound i t)
  have bc (i) : Continuous (bound i) := by cases i with
    | none => exact continuous_const
    | some i => exact (cc none).dist (cc (some i))
  have dc : Continuous δ := Continuous.finset_inf'_apply _ (fun i _ => bc i)
  have dp (t) : 0 < δ t := by
    apply (Finset.lt_inf'_iff _).mpr
    intro i _
    cases i with
    | none => exact add_pos_of_nonneg_of_pos ((norm_nonneg _).trans (le_max_left _ _)) zero_lt_one
    | some i => exact dist_pos.mpr ((ci t).ne (by simp : (none : Option ι) ≠ some i))
  have d0 : ‖a.val.2‖ < δ 0 := by
    apply (Finset.lt_inf'_iff _).mpr
    intro i _
    cases i with
    | none => exact (le_max_left _ _).trans_lt (lt_add_one _)
    | some i => simpa only [bound, c0] using a.property.2.2 i
  have d1 : ‖b.val.2‖ < δ 1 := by
    apply (Finset.lt_inf'_iff _).mpr
    intro i _
    cases i with
    | none => exact (le_max_right _ _).trans_lt (lt_add_one _)
    | some i => simpa only [bound, c1] using b.property.2.2 i
  let w₀ := ‖a.val.2‖ / δ 0
  let w₁ := ‖b.val.2‖ / δ 1
  have w₀I : w₀ ∈ Ioo 0 1 := ⟨div_pos (norm_pos_iff.mpr a.property.2.1) (dp 0), (div_lt_one (dp 0)).mpr d0⟩
  have w₁I : w₁ ∈ Ioo 0 1 := ⟨div_pos (norm_pos_iff.mpr b.property.2.1) (dp 1), (div_lt_one (dp 1)).mpr d1⟩
  let w (t : unitInterval) := (1-(t:ℝ)) * w₀ + (t:ℝ) * w₁
  have wI (t) : w t ∈ Ioo 0 1 := (convex_Ioo (𝕜 := ℝ) 0 1) w₀I w₁I
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel (1 : ℝ) (t : ℝ))
  have pc := (countable_singleton (0 : ℂ)).isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  obtain ⟨u,hu⟩ := pc.joinedIn a.val.2 a.property.2.1 b.val.2 b.property.2.1
  have un (t) : u t ≠ 0 := hu t
  let v (t : unitInterval) := (δ t * w t / ‖u t‖) • u t
  have hv (t) : ‖v t‖ = δ t * w t := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (mul_pos (dp t) (wI t).1)
      (norm_pos_iff.mpr (un t))), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (un t))]
  have vc : Continuous v := by
    have cw : Continuous w := by dsimp only [w]; fun_prop
    exact ((dc.mul cw).div u.continuous.norm fun t => norm_ne_zero_iff.mpr (un t)).smul u.continuous
  refine ⟨⟨⟨fun t => ⟨(C t,v t), ci t, ?_, ?_⟩,
    ((continuous_subtype_val.comp centers.continuous).prodMk vc).subtype_mk _⟩, ?_, ?_⟩⟩
  · apply norm_pos_iff.mp
    rw [hv]
    exact mul_pos (dp _) (wI _).1
  · intro i
    rw [hv]
    exact (mul_lt_of_lt_one_right (dp _) (wI _).2).trans_le
      (Finset.inf'_le (fun j => bound j _) (Finset.mem_univ (some i)))
  · apply Subtype.ext
    refine Prod.ext c0 ?_
    change (δ 0 * w 0 / ‖u 0‖) • u 0 = a.val.2
    rw [u.source]
    simp only [w,Set.Icc.coe_zero,sub_zero,one_mul,zero_mul,add_zero,w₀,
      ← mul_div_assoc, mul_div_cancel_left₀ _ (dp 0).ne', div_self (norm_ne_zero_iff.mpr a.property.2.1),one_smul]
  · apply Subtype.ext
    refine Prod.ext c1 ?_
    change (δ 1 * w 1 / ‖u 1‖) • u 1 = b.val.2
    rw [u.target]
    simp only [w,Set.Icc.coe_one,sub_self,zero_mul,one_mul,zero_add,w₁,
      ← mul_div_assoc, mul_div_cancel_left₀ _ (dp 1).ne', div_self (norm_ne_zero_iff.mpr b.property.2.1),one_smul]

end Submission.Obl.Piccirillo__halfTwistOfBranchMeridian
