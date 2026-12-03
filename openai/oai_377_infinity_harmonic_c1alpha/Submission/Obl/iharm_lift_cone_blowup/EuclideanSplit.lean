import Mathlib

/-! Adapted from this LOT tree, root obligation, session x0001,
branch x0001-prelude, commit 4f85918, Submission/Lib/IHarmPrelude/EuclideanSplit.lean. -/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.iharm_lift_cone_blowup

section General
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

lemma split_riesz (M : F ≃L[ℝ] E × ℝ)
    (hM : ∀ v w : F, inner ℝ v w = inner ℝ (M v).1 (M w).1 + (M v).2 * (M w).2)
    (L : F →L[ℝ] ℝ) :
    M ((InnerProductSpace.toDual ℝ F).symm L) =
      ((InnerProductSpace.toDual ℝ E).symm
        ((L.comp M.symm.toContinuousLinearMap).comp (ContinuousLinearMap.inl ℝ E ℝ)),
        (L.comp M.symm.toContinuousLinearMap) (0, 1)) := by
  let q := (InnerProductSpace.toDual ℝ F).symm L
  change M q = _
  apply Prod.ext
  · apply (InnerProductSpace.toDual ℝ E).injective
    ext y
    simp only [InnerProductSpace.toDual_apply_apply]
    have h := hM q (M.symm (y, 0))
    simp only [q, InnerProductSpace.toDual_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      mul_zero, add_zero] at h
    simpa only [q, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearEquiv.coe_coe] using h.symm
  · have h := hM q (M.symm (0, 1))
    simp only [q, InnerProductSpace.toDual_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      inner_zero_right, mul_one, zero_add] at h
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using h.symm

end General

noncomputable def splitEuclidean (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
  EuclideanSpace.finAddEquivProd.trans
    ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))).prodCongr
      (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm.toContinuousLinearEquiv)

lemma splitEuclidean_inner (d : ℕ) (v w : EuclideanSpace ℝ (Fin (d + 1))) :
    inner ℝ v w = inner ℝ (splitEuclidean d v).1 (splitEuclidean d w).1 +
      (splitEuclidean d v).2 * (splitEuclidean d w).2 := by
  let e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℝ))
  let f := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  change inner ℝ v w = inner ℝ (e v).ofLp.1 (e w).ofLp.1 +
    f (e v).ofLp.2 * f (e w).ofLp.2
  rw [← e.inner_map_map v w, WithLp.prod_inner_apply]
  congr 1
  simpa [mul_comm] using (f.inner_map_map (e v).ofLp.2 (e w).ofLp.2).symm


lemma splitEuclidean_fst (d : ℕ) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    (splitEuclidean d v).1 = (EuclideanSpace.finAddEquivProd (n := d) (m := 1) v).1 := rfl

lemma splitEuclidean_snd (d : ℕ) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    (splitEuclidean d v).2 = (EuclideanSpace.finAddEquivProd (n := d) (m := 1) v).2 0 := by
  change (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
    (EuclideanSpace.finAddEquivProd (n := d) (m := 1) v).2 = _
  have h := congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0)
    ((OrthonormalBasis.singleton (Fin 1) ℝ).repr.apply_symm_apply
      (EuclideanSpace.finAddEquivProd (n := d) (m := 1) v).2)
  simpa only [OrthonormalBasis.singleton_repr] using h

end Submission.Obl.iharm_lift_cone_blowup
