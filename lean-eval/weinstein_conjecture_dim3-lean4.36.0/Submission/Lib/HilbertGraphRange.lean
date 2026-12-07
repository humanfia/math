-- Adapted from: here:o008
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Closed range and finite-dimensional perturbations of Hilbert graph operators -/

noncomputable section

namespace Submission.Lib.HilbertGraphRange

open Set Module
open scoped RealInnerProductSpace Topology

variable {X Y H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace Y] in
private theorem range_orthogonal_restriction (T : X →L[ℝ] Y) :
    Set.range (T.comp T.kerᗮ.subtypeL) = T.range := by
  let : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  · rintro _ ⟨x,rfl⟩
    refine ⟨⟨x-T.ker.starProjection x,T.ker.sub_starProjection_mem_orthogonal x⟩,?_⟩
    change T (x-T.ker.starProjection x) = T x
    rw [map_sub,show T (T.ker.starProjection x) = 0 from T.ker.starProjection_apply_mem x,sub_zero]

/-- For a graph norm induced by the two coordinates J and T, compactness of
the first coordinate gives a finite kernel and closed range for the second.
No regularity of weak solutions or self-adjoint extension is required. -/
theorem compact_graph_closed_range (J : X →L[ℝ] H) (T : X →L[ℝ] Y) (hc : IsCompactOperator J)
    (gram : ∀ x y, inner ℝ x y = inner ℝ (J x) (J y) + inner ℝ (T x) (T y)) :
    FiniteDimensional ℝ T.ker ∧ IsClosed (T.range : Set Y) := by
  let : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  let J₀ := J.comp T.ker.subtypeL
  have hJ₀ : IsCompactOperator J₀ := hc.comp_clm T.ker.subtypeL
  constructor
  · have eqn : J₀.adjoint.comp J₀ = ContinuousLinearMap.id ℝ T.ker := by
      apply ContinuousLinearMap.ext
      intro x
      apply ext_inner_right ℝ
      intro y
      change inner ℝ (J₀.adjoint (J₀ x)) y = inner ℝ x y
      rw [J₀.adjoint_inner_left]
      change inner ℝ (J x.val) (J y.val) = inner ℝ x.val y.val
      simpa only [show T x.val = 0 from x.property,inner_zero_left,add_zero] using (gram x.val y.val).symm
    have comp : IsCompactOperator (J₀.adjoint.comp J₀) := hJ₀.clm_comp J₀.adjoint
    rw [eqn] at comp
    exact FiniteDimensional.of_isCompactOperator_id comp
  · let U := T.kerᗮ
    let S := T.comp U.subtypeL
    let L := J.comp U.subtypeL
    let K := L.adjoint.comp L
    have hK : IsCompactOperator K := (hc.comp_clm U.subtypeL).clm_comp L.adjoint
    have normal (x : U) : (K - (1 : U →L[ℝ] U)) x = - S.adjoint (S x) := by
      apply ext_inner_right ℝ
      intro y
      change inner ℝ (L.adjoint (L x) - x) y = inner ℝ (-S.adjoint (S x)) y
      rw [inner_sub_left,inner_neg_left,L.adjoint_inner_left,S.adjoint_inner_left]
      change inner ℝ (J x.val) (J y.val) - inner ℝ x.val y.val = -inner ℝ (T x.val) (T y.val)
      linarith only [gram x.val y.val]
    have no_eigen : ¬ Module.End.HasEigenvalue K.toLinearMap 1 := by
      intro he
      obtain ⟨x,hx⟩ := he.exists_hasEigenvector
      have hfix := hx.apply_eq_smul
      change K x = (1:ℝ) • x at hfix
      rw [one_smul] at hfix
      have hn := normal x
      change K x-x = - S.adjoint (S x) at hn
      rw [hfix,sub_self,zero_eq_neg] at hn
      have hinner := S.adjoint_inner_left x (S x)
      rw [hn,inner_zero_left] at hinner
      have hmem : x.val ∈ T.ker := inner_self_eq_zero.mp hinner.symm
      exact hx.2 (Subtype.ext (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp x.property x.val hmem)))
    obtain ⟨C,hlower⟩ := hK.antilipschitz_of_not_hasEigenvalue (μ := (1:ℝ)) one_ne_zero no_eigen
    simp only [one_smul] at hlower
    have lower : AntilipschitzWith (C*‖S.adjoint‖₊) S := by
      apply S.antilipschitz_of_bound
      intro x
      have hx := (K-(1 : U →L[ℝ] U)).bound_of_antilipschitz hlower x
      rw [normal,norm_neg] at hx
      simpa only [NNReal.coe_mul,coe_nnNorm,mul_assoc] using hx.trans
        (mul_le_mul_of_nonneg_left (S.adjoint.le_opNorm (S x)) (NNReal.coe_nonneg C))
    rw [← range_orthogonal_restriction T]
    exact lower.isClosed_range S.uniformContinuous

/-- Green's identity identifies the graph kernel with the entire cokernel
as soon as the weak zero modes are represented in the graph domain. -/
def kernelEquivCokernel (J T : X →L[ℝ] Y) (hj : Function.Injective J) (hd : DenseRange J)
    (green : ∀ x y, inner ℝ (T x) (J y) = inner ℝ (J x) (T y))
    (regular : ∀ w ∈ T.rangeᗮ, ∃ x, J x = w) : T.ker ≃ₗ[ℝ] T.rangeᗮ := by
  let f := J.toLinearMap.comp T.ker.subtype
  have lands (x : T.ker) : f x ∈ T.rangeᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨y,rfl⟩
    change inner ℝ (T y) (J x.val) = 0
    rw [green,show T x.val = 0 from x.property,inner_zero_right]
  let F := f.codRestrict T.rangeᗮ lands
  apply LinearEquiv.ofBijective F
  constructor
  · intro x y he
    exact Subtype.ext (hj (congrArg Subtype.val he))
  · intro w
    obtain ⟨x,hx⟩ := regular w.val w.property
    have hzero (y : X) : inner ℝ (T x) (J y) = 0 := by
      rw [green,hx,real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp w.property _ ⟨y,rfl⟩
    have hzero' := isClosed_property hd (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hzero
    exact ⟨⟨x,inner_self_eq_zero.mp (hzero' (T x))⟩,Subtype.ext hx⟩

/-- A symmetric compactly embedded graph is Fredholm of index zero if its
distributional nullspace lies in the graph domain. Regularity at nonzero
eigenvalues is unnecessary. -/
theorem symmetric_graph_fredholm (J T : X →L[ℝ] Y) (hc : IsCompactOperator J)
    (gram : ∀ x y, inner ℝ x y = inner ℝ (J x) (J y) + inner ℝ (T x) (T y))
    (hj : Function.Injective J) (hd : DenseRange J)
    (green : ∀ x y, inner ℝ (T x) (J y) = inner ℝ (J x) (T y))
    (regular : ∀ w ∈ T.rangeᗮ, ∃ x, J x = w) :
    T.IsFredholm ∧ T.toLinearMap.index = 0 := by
  obtain ⟨hfin,hclosed⟩ := compact_graph_closed_range J T hc gram
  let : CompleteSpace T.range := hclosed.completeSpace_coe
  let : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  let : FiniteDimensional ℝ T.ker := hfin
  let e := kernelEquivCokernel J T hj hd green regular
  let eqv := e.trans T.range.quotientEquivOrthogonal.symm.toLinearEquiv
  have hcoker : FiniteDimensional ℝ (Y ⧸ T.range) := FiniteDimensional.of_surjective eqv.toLinearMap eqv.surjective
  have hsur : Function.Surjective T.rangeRestrict := fun y => by
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩
  constructor
  · refine ⟨?_,hclosed,hfin,hcoker,T.ker.isTopCompl_orthogonal.closedComplemented⟩
    exact T.toLinearMap.isStrictMap_iff_isOpenQuotientMap_rangeRestrict.mpr
      ⟨hsur,T.rangeRestrict.continuous,T.rangeRestrict.isOpenMap hsur⟩
  · change (finrank ℝ T.ker : ℤ) - finrank ℝ (Y ⧸ T.range) = 0
    rw [eqv.finrank_eq,sub_self]

/-- A closed-range Hilbert operator has a bounded linear solver taking values
perpendicular to its kernel. -/
theorem range_solver (T : X →L[ℝ] Y) (hc : IsClosed (T.range : Set Y)) :
    ∃ Q : T.range →L[ℝ] X, ∀ y, T (Q y) = y.val ∧ Q y ∈ T.kerᗮ := by
  let : CompleteSpace T.range := hc.completeSpace_coe
  let U := T.kerᗮ
  let S := T.rangeRestrict.comp U.subtypeL
  have hinj : S.ker = ⊥ := LinearMap.ker_eq_bot'.mpr (fun x hx => by
    have h0 : x.val ∈ T.ker := congrArg Subtype.val hx
    exact Subtype.ext (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp x.property x.val h0)))
  have hsurj : S.range = ⊤ := LinearMap.range_eq_top.mpr (fun y => by
    have hy : y.val ∈ Set.range (T.comp U.subtypeL) := (range_orthogonal_restriction T).symm ▸ y.property
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,Subtype.ext hx⟩)
  let e := ContinuousLinearEquiv.ofBijective S hinj hsurj
  exact ⟨U.subtypeL.comp e.symm.toContinuousLinearMap,fun y =>
    ⟨congrArg Subtype.val (e.apply_symm_apply y),(e.symm y).property⟩⟩

/-- If a family of perturbations detects every cokernel vector, a linear combination of
finitely many of them suffices. The coefficient space is the orthogonal cokernel.
The resulting augmented operator has a bounded right inverse in the graph norm. -/
theorem finite_perturbation_solver {P : Type*} [AddCommGroup P] [Module ℝ P] (T : X →L[ℝ] Y)
    (hclosed : IsClosed (T.range : Set Y)) [FiniteDimensional ℝ T.rangeᗮ] (p : P →ₗ[ℝ] Y)
    (detect : ∀ w ∈ T.rangeᗮ, (∀ a, inner ℝ (p a) w = 0) → w = 0) :
    ∃ (directions : T.rangeᗮ →ₗ[ℝ] P) (Q : Y →L[ℝ] X),
      ∀ y, T (Q y) + p (directions (T.rangeᗮ.orthogonalProjectionOnto y)) = y := by
  let : CompleteSpace T.range := hclosed.completeSpace_coe
  let Z := T.rangeᗮ
  let π := Z.orthogonalProjectionOnto
  let proj := π.toLinearMap.comp p
  have hsur : proj.range = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro w hw
    apply Subtype.ext
    apply detect w.val w.property
    intro a
    have he := (Submodule.mem_orthogonal _ _).mp hw (proj a) ⟨a,rfl⟩
    exact (Z.inner_orthogonalProjectionOnto_eq_of_mem_right w (p a)).symm.trans he
  obtain ⟨directions,hd⟩ := proj.exists_rightInverse_of_surjective hsur
  let lift : Z →L[ℝ] Y := ⟨p.comp directions,(p.comp directions).continuous_of_finiteDimensional⟩
  have hlift (z : Z) : π (lift z) = z := DFunLike.congr_fun hd z
  let residual := (ContinuousLinearMap.id ℝ Y) - lift.comp π
  have hres (y : Y) : residual y ∈ T.range := by
    have hz : π (residual y) = 0 := by
      change π (y-lift (π y)) = 0
      rw [map_sub,hlift,sub_self]
    have hh := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hz
    simpa only [Z,Submodule.orthogonal_orthogonal] using hh
  obtain ⟨Q,hQ⟩ := range_solver T hclosed
  refine ⟨directions,Q.comp (residual.codRestrict T.range hres),fun y => ?_⟩
  change T (Q ⟨residual y,hres y⟩) + lift (π y) = y
  rw [(hQ _).1]
  exact sub_add_cancel _ _

end Submission.Lib.HilbertGraphRange
