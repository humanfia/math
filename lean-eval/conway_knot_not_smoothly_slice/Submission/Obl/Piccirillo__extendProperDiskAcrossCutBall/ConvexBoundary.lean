-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/ConvexBoundary.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/ConvexBoundary.lean.
import Mathlib

open Set Filter Topology Function

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

/-- Cone a boundary homeomorphism over any compact convex body, with the given
interior point as apex. The formula on each ray is independent of the gauge. -/
theorem extend_convex_boundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (cv : Convex ℝ K) {c : E} (hcin : c ∈ interior K)
    (hne : (frontier K).Nonempty) (d : frontier K ≃ₜ frontier K) :
    ∃ e : K ≃ₜ K, (∀ (w : frontier K) (t : unitInterval),
      (e ⟨c + t.val • (w.val-c),cv.add_smul_sub_mem (interior_subset hcin)
        (hK.isClosed.frontier_subset w.2) t.2⟩).val = c + t.val • ((d w).val-c)) ∧
      ∀ x : K, ∃ (w : frontier K) (t : unitInterval), x.val = c + t.val • (w.val-c) := by
  classical
  let H := Homeomorph.addLeft c
  let T := H ⁻¹' K
  have ct : IsCompact T := H.isCompact_preimage.mpr hK
  have cvt : Convex ℝ T := cv.affine_preimage (AffineEquiv.constVAdd ℝ E c).toAffineMap
  have zero : T ∈ 𝓝 (0:E) := by
    apply H.continuous.continuousAt.preimage_mem_nhds
    simpa [H] using mem_interior_iff_mem_nhds.mp hcin
  have grd (x : E) : gauge T (x-c) = 1 ↔ x ∈ frontier K := by
    rw [gauge_eq_one_iff_mem_frontier cvt zero]
    change x-c ∈ frontier (H ⁻¹' K) ↔ _
    rw [← H.preimage_frontier]
    simp [H]
  let ray (w : frontier K) (t : unitInterval) : K :=
    ⟨c + t.val • (w.val-c),cv.add_smul_sub_mem (interior_subset hcin)
      (hK.isClosed.frontier_subset w.2) t.2⟩
  let D := frontier K × unitInterval
  let project : C(D,K) := ⟨fun p => ray p.1 p.2,by
    apply Continuous.subtype_mk
    change Continuous (fun p : (frontier K) × unitInterval => c + p.2.val • (p.1.val-c))
    fun_prop⟩
  have height (p : D) : gauge T ((project p).val-c) = p.2.val := by
    change gauge T (c + p.2.val • (p.1.val-c) - c) = _
    rw [add_sub_cancel_left,gauge_smul_of_nonneg p.2.2.1,(grd _).mpr p.1.2,smul_eq_mul,mul_one]
  have surj : Surjective project := by
    rintro ⟨x,hx⟩
    by_cases he : x = c
    · obtain ⟨w,hw⟩ := hne
      exact ⟨(⟨w,hw⟩,0),Subtype.ext (by change c + (0:ℝ) • (w-c) = x; simp [he])⟩
    · let t := gauge T (x-c)
      have hp : 0 < t := (gauge_pos (absorbent_nhds_zero zero)
        (NormedSpace.isVonNBounded_of_isBounded ℝ ct.isBounded)).mpr (sub_ne_zero.mpr he)
      have ht1 : t ≤ 1 := gauge_le_one_of_mem (show x-c ∈ T by change c+(x-c) ∈ K; simpa using hx)
      let w := c + t⁻¹ • (x-c)
      have hw : w ∈ frontier K := by
        apply (grd w).mp
        simp only [w,add_sub_cancel_left,gauge_smul_of_nonneg (inv_nonneg.mpr hp.le),
          smul_eq_mul,← show t = gauge T (x-c) from rfl,inv_mul_cancel₀ hp.ne']
      refine ⟨(⟨w,hw⟩,⟨t,hp.le,ht1⟩),Subtype.ext ?_⟩
      change c + t • (c + t⁻¹ • (x-c) - c) = x
      rw [add_sub_cancel_left,smul_inv_smul₀ hp.ne',add_sub_cancel]
  let : CompactSpace (frontier K) := isCompact_iff_compactSpace.mp
    (hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset)
  have quotient : Topology.IsQuotientMap project := .of_surjective_continuous surj project.continuous
  let act (b : frontier K ≃ₜ frontier K) : D ≃ₜ D := b.prodCongr (Homeomorph.refl unitInterval)
  have factors (b : frontier K ≃ₜ frontier K) : FactorsThrough (project ∘ act b) project := by
    rintro ⟨w,t⟩ ⟨z,s⟩ he
    have ht : t = s := Subtype.ext ((height (w,t)).symm.trans
      ((congrArg (fun u : K => gauge T (u.val-c)) he).trans (height (z,s))))
    subst s
    by_cases h : t.val = 0
    · apply Subtype.ext
      change c + t.val • ((b w).val-c) = c + t.val • ((b z).val-c)
      simp [h]
    · have hm : c + t.val • (w.val-c) = c + t.val • (z.val-c) := congrArg Subtype.val he
      have eq : w = z := Subtype.ext (sub_left_inj.mp (smul_right_injective _ h (add_left_cancel hm)))
      rw [eq]
  let action (b : frontier K ≃ₜ frontier K) : C(D,K) := project.comp (act b : C(D,D))
  let lift (b : frontier K ≃ₜ frontier K) := quotient.lift (action b) (factors b)
  have acts (b : frontier K ≃ₜ frontier K) (p : D) : lift b (project p) = project (act b p) :=
    DFunLike.congr_fun (quotient.lift_comp (action b) (factors b)) p
  have inv (b : frontier K ≃ₜ frontier K) : LeftInverse (lift b.symm) (lift b) := by
    intro x
    obtain ⟨p,rfl⟩ := surj x
    rw [acts b p,acts b.symm (act b p)]
    exact congrArg project ((act b).symm_apply_apply p)
  let e : K ≃ₜ K := ⟨⟨lift d,lift d.symm,inv d,inv d.symm⟩,(lift d).continuous,(lift d.symm).continuous⟩
  refine ⟨e,fun w t => congrArg Subtype.val (acts d (w,t)),?_⟩
  intro x
  obtain ⟨⟨w,t⟩,hx⟩ := surj x
  exact ⟨w,t,(congrArg Subtype.val hx).symm⟩

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
