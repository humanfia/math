import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Germ

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Ricci__glue_classical_restart

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.LocAlg

section Within

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set X}

/-- Directional derivative on a set with unique derivatives. -/
noncomputable def dWithin (U : Set X) (v : X) (a : U → ℝ) : U → ℝ :=
  fun x => fderivWithin ℝ (extU U a) U x v

lemma dWithin_mem (hU : UniqueDiffOn ℝ U) (v : X) (a : smoothAlg U) :
    dWithin U v a ∈ smoothAlg U := by
  have h : ContDiffOn ℝ ∞ (fun x => fderivWithin ℝ (extU U a) U x v) U :=
    (a.2.fderivWithin hU (le_of_eq ENat.coe_top_add_one)).clm_apply contDiffOn_const
  exact h.congr (fun x hx => by simp [extU, hx, dWithin])

lemma smooth_differentiableWithinAt (a : smoothAlg U) {x : X} (hx : x ∈ U) :
    DifferentiableWithinAt ℝ (extU U a) U x :=
  a.2.differentiableOn (by simp) x hx

/-- The algebra of smooth functions on a slab is closed under differentiation,
including differentiation at its boundary. -/
noncomputable def D (hU : UniqueDiffOn ℝ U) (v : X) :
    Derivation ℝ (smoothAlg U) (smoothAlg U) :=
  Derivation.mk'
    { toFun := fun a => ⟨dWithin U v a, dWithin_mem hU v a⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext x
        change fderivWithin ℝ (extU U (a + b)) U x v = _
        rw [extU_add, fderivWithin_add (hU x x.2) (smooth_differentiableWithinAt a x.2)
          (smooth_differentiableWithinAt b x.2)]
        rfl
      map_smul' := by
        intro c a
        apply Subtype.ext
        funext x
        change fderivWithin ℝ (extU U (c • a)) U x v = _
        rw [extU_smul, fderivWithin_const_smul (hU x x.2) (smooth_differentiableWithinAt a x.2)]
        rfl }
    (by
      intro a b
      apply Subtype.ext
      funext x
      change fderivWithin ℝ (extU U (a * b)) U x v = _
      rw [extU_mul, fderivWithin_mul (hU x x.2) (smooth_differentiableWithinAt a x.2)
        (smooth_differentiableWithinAt b x.2)]
      simp [dWithin, extU_coe])

lemma D_apply (hU : UniqueDiffOn ℝ U) (v : X) (a : smoothAlg U) (x : U) :
    (D hU v a : U → ℝ) x = fderivWithin ℝ (extU U a) U x v := rfl

lemma D_add_direction (hU : UniqueDiffOn ℝ U) (v w : X) (a : smoothAlg U) :
    D hU (v + w) a = D hU v a + D hU w a := by
  apply Subtype.ext
  funext x
  exact map_add _ v w

lemma D_smul_direction (hU : UniqueDiffOn ℝ U) (r : ℝ) (v : X) (a : smoothAlg U) :
    D hU (r • v) a = r • D hU v a := by
  apply Subtype.ext
  funext x
  exact map_smul _ r v

lemma D_comm (hU : UniqueDiffOn ℝ U) (hreg : U ⊆ closure (interior U))
    (v w : X) (a : smoothAlg U) : D hU v (D hU w a) = D hU w (D hU v a) := by
  apply Subtype.ext
  funext x
  have hEq : ∀ u, EqOn (extU U (D hU u a))
      (fun y => fderivWithin ℝ (extU U a) U y u) U := by
    intro u y hy
    simp [extU, hy, D_apply]
  have hdiff : DifferentiableWithinAt ℝ (fderivWithin ℝ (extU U a) U) U x :=
    (a.2.fderivWithin hU (m := ∞) (le_of_eq ENat.coe_top_add_one)).differentiableOn
      (by simp) x x.2
  simp only [D_apply]
  rw [fderivWithin_congr' (hEq w) x.2, fderivWithin_congr' (hEq v) x.2]
  rw [fderivWithin_clm_apply (hU x x.2) hdiff (differentiableWithinAt_const _),
    fderivWithin_clm_apply (hU x x.2) hdiff (differentiableWithinAt_const _)]
  simp only [fderivWithin_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (a.2 x x.2).isSymmSndFDerivWithinAt (by simp) hU (hreg x.2) x.2 v w

end Within

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : Set ℝ} {V : Set E} {t : ℝ}

/-- Restriction of a smooth function on a slab to a time slice. -/
def evalSlice (ht : t ∈ J) : smoothAlg (J ×ˢ V) →ₐ[ℝ] (V → ℝ) where
  toFun a y := a.val ⟨(t, y), ht, y.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma evalSlice_space (hJ : UniqueDiffOn ℝ J) (hV : IsOpen V) (ht : t ∈ J)
    (v : E) (a : smoothAlg (J ×ˢ V)) :
    evalSlice ht (D (hJ.prod hV.uniqueDiffOn) ((0 : ℝ), v) a) =
      dU V v (evalSlice ht a) := by
  funext y
  have hmaps : MapsTo (fun z : E => (t, z)) V (J ×ˢ V) := fun z hz => ⟨ht, hz⟩
  have ha := (smooth_differentiableWithinAt a (x := (t, (y : E))) ⟨ht, y.2⟩).hasFDerivWithinAt
  have h := (ha.comp (y : E) (hasFDerivAt_prodMk_right t (y : E)).hasFDerivWithinAt hmaps).hasFDerivAt
    (hV.mem_nhds y.2)
  have heq : extU V (evalSlice ht a) =ᶠ[𝓝 (y : E)] fun z => extU (J ×ˢ V) a (t, z) := by
    filter_upwards [hV.mem_nhds y.2] with z hz
    simp [extU, hz, ht, evalSlice]
    rfl
  change fderivWithin ℝ (extU (J ×ˢ V) a) (J ×ˢ V) (t, y) (0, v) =
    fderiv ℝ (extU V (evalSlice ht a)) y v
  rw [heq.fderiv_eq]
  exact (congrArg (fun L : E →L[ℝ] ℝ => L v) h.fderiv).symm

end Slice

end Submission.Obl.SphereFlow__Ricci__glue_classical_restart
