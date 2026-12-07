import Submission.E8Complex
import Submission.E8HighestWeight
import Mathlib.Analysis.InnerProductSpace.TensorProduct

namespace Submission.Probe

open RootPairing RootPairing.GeckConstruction
open Submission.E8Complex
open scoped TensorProduct

noncomputable section

def paritySign : Fin 8 → ℂˣ
  := ![1, -1, -1, 1, -1, 1, -1, 1]

def halfUnit : ℂˣ :=
  Units.mk0 (1 / 2 : ℂ) (by norm_num)

def metricScale (i : Fin 8) : ℂˣ :=
  halfUnit * paritySign i

noncomputable def simpleRootBasis : Module.Basis (Fin 8) ℂ E8Complex.WeightSpace :=
  basisOfLinearIndependentOfCardEqFinrank E8Complex.simpleRoot_linearIndependent (by
    simp [E8Complex.WeightSpace])

noncomputable def signedRootBasis : Module.Basis (Fin 8) ℂ E8Complex.WeightSpace :=
  Module.Basis.unitsSMul simpleRootBasis metricScale

noncomputable def cartanMetricEquiv :
    (E8Complex.simpleBase.support → ℂ) ≃ₗ[ℂ] E8Complex.WeightSpace :=
  (LinearEquiv.piCongrLeft ℂ (fun _ : E8Complex.simpleBase.support => ℂ)
      E8Complex.simpleEquiv).symm ≪≫ₗ signedRootBasis.equivFun.symm

noncomputable def adjointMetricEquiv :
    E8Complex.AdjointSpace ≃ₗ[ℂ]
      EuclideanSpace ℂ (Fin 8 ⊕ E8RootSystem.Index) :=
  LinearEquiv.sumArrowLequivProdArrow _ _ ℂ ℂ ≪≫ₗ
    LinearEquiv.prodCongr cartanMetricEquiv (LinearEquiv.refl ℂ _) ≪≫ₗ
    (LinearEquiv.sumArrowLequivProdArrow (Fin 8) E8RootSystem.Index ℂ ℂ).symm ≪≫ₗ
    (WithLp.linearEquiv 2 ℂ
      (Fin 8 ⊕ E8RootSystem.Index → ℂ)).symm

@[implicit_reducible]
noncomputable def adjointMetricSeminormedAddCommGroup :
    SeminormedAddCommGroup E8Complex.AdjointSpace :=
  SeminormedAddCommGroup.induced E8Complex.AdjointSpace
    (EuclideanSpace ℂ (Fin 8 ⊕ E8RootSystem.Index)) adjointMetricEquiv

@[implicit_reducible]
noncomputable def adjointMetricNormedAddCommGroup :
    NormedAddCommGroup E8Complex.AdjointSpace :=
  NormedAddCommGroup.induced E8Complex.AdjointSpace
    (EuclideanSpace ℂ (Fin 8 ⊕ E8RootSystem.Index))
      adjointMetricEquiv adjointMetricEquiv.injective

@[implicit_reducible]
noncomputable def adjointMetricInnerProductSpace :
    @InnerProductSpace ℂ E8Complex.AdjointSpace _
      adjointMetricSeminormedAddCommGroup := by
  exact InnerProductSpace.induced (𝕜 := ℂ) adjointMetricEquiv.toLinearMap

theorem signedRootBasis_apply (i : Fin 8) :
    signedRootBasis i = ((1 / 2 : ℂ) * paritySign i) •
      E8Complex.root (E8RootSystem.simple i) := by
  rw [signedRootBasis, Module.Basis.unitsSMul_apply]
  rw [metricScale]
  change ((halfUnit : ℂ) * (paritySign i : ℂ)) • simpleRootBasis i =
    ((1 / 2 : ℂ) * paritySign i) •
      E8Complex.root (E8RootSystem.simple i)
  rw [show (halfUnit : ℂ) = 1 / 2 by rfl]
  congr 1
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank
    E8Complex.simpleRoot_linearIndependent (by
      simp [E8Complex.WeightSpace])) i

def cartanVector (i : Fin 8) : E8Complex.AdjointSpace :=
  Pi.single (Sum.inl (E8Complex.simpleEquiv i)) 1

def rootVector (a : E8RootSystem.Index) : E8Complex.AdjointSpace :=
  Pi.single (Sum.inr a) 1

def weightEmbedding : E8Complex.WeightSpace →ₗ[ℂ]
    EuclideanSpace ℂ (Fin 8 ⊕ E8RootSystem.Index) where
  toFun x := WithLp.toLp 2 (Sum.elim x 0)
  map_add' x y := by
    ext k
    rcases k with k | a <;> simp
  map_smul' c x := by
    ext k
    rcases k with k | a <;> simp

theorem cartanMetricEquiv_single (i : Fin 8) :
    cartanMetricEquiv
        (Pi.single (E8Complex.simpleEquiv i) 1) =
      signedRootBasis i := by
  have hsingle :
      (LinearEquiv.piCongrLeft ℂ
          (fun _ : E8Complex.simpleBase.support => ℂ)
          E8Complex.simpleEquiv).symm
          (Pi.single (E8Complex.simpleEquiv i) 1) =
        Pi.single i 1 := by
    ext j
    change (Pi.single (E8Complex.simpleEquiv i) (1 : ℂ) :
          E8Complex.simpleBase.support → ℂ) (E8Complex.simpleEquiv j) =
        (Pi.single i (1 : ℂ) : Fin 8 → ℂ) j
    simp only [Pi.single_apply, E8Complex.simpleEquiv.apply_eq_iff_eq]
  rw [cartanMetricEquiv, LinearEquiv.trans_apply, hsingle]
  apply signedRootBasis.equivFun.injective
  simp

theorem split_cartanVector (i : Fin 8) :
    LinearEquiv.sumArrowLequivProdArrow
        E8Complex.simpleBase.support E8RootSystem.Index ℂ ℂ
        (cartanVector i) =
      (Pi.single (E8Complex.simpleEquiv i) 1, 0) := by
  ext j
  · change (Pi.single (Sum.inl (E8Complex.simpleEquiv i)) (1 : ℂ) :
          E8Complex.simpleBase.support ⊕ E8RootSystem.Index → ℂ)
        (Sum.inl j) =
      (Pi.single (E8Complex.simpleEquiv i) (1 : ℂ) :
        E8Complex.simpleBase.support → ℂ) j
    simp only [Pi.single_apply, Sum.inl.injEq]
  · simp [cartanVector,
      LinearEquiv.sumArrowLequivProdArrow_apply_snd]

theorem split_rootVector (a : E8RootSystem.Index) :
    LinearEquiv.sumArrowLequivProdArrow
        E8Complex.simpleBase.support E8RootSystem.Index ℂ ℂ
        (rootVector a) =
      (0, Pi.single a 1) := by
  ext j
  · simp [rootVector,
      LinearEquiv.sumArrowLequivProdArrow_apply_fst]
  · change (Pi.single (Sum.inr a) (1 : ℂ) :
          E8Complex.simpleBase.support ⊕ E8RootSystem.Index → ℂ)
        (Sum.inr j) =
      (Pi.single a (1 : ℂ) : E8RootSystem.Index → ℂ) j
    simp only [Pi.single_apply, Sum.inr.injEq]

theorem adjointMetricEquiv_cartanVector (i : Fin 8) :
    adjointMetricEquiv (cartanVector i) =
      weightEmbedding (signedRootBasis i) := by
  ext j
  rcases j with j | a
  · simp [adjointMetricEquiv, split_cartanVector,
      cartanMetricEquiv_single, weightEmbedding,
      LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl]
  · simp [adjointMetricEquiv, split_cartanVector,
      weightEmbedding,
      LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr]

theorem adjointMetricEquiv_rootVector (a : E8RootSystem.Index) :
    adjointMetricEquiv (rootVector a) =
      WithLp.toLp 2 (Pi.single (Sum.inr a) (1 : ℂ)) := by
  ext j
  rcases j with i | b
  · simp [adjointMetricEquiv, split_rootVector,
      LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl]
  · simp [adjointMetricEquiv, split_rootVector,
      LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr,
      Pi.single_apply]

def metricInner (x y : E8Complex.AdjointSpace) : ℂ :=
  inner ℂ (adjointMetricEquiv x) (adjointMetricEquiv y)

theorem inner_weightEmbedding_root (a b : E8RootSystem.Index) :
    inner ℂ (weightEmbedding (E8Complex.root a))
        (weightEmbedding (E8Complex.root b)) =
      (E8RootSystem.dotInt (E8RootSystem.latticeRoot a)
        (E8RootSystem.latticeRoot b) : ℂ) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp [weightEmbedding, RCLike.inner_apply, E8Complex.root,
    E8RootSystem.dotInt, mul_comm]

theorem dotInt_simple (i j : Fin 8) :
    E8RootSystem.dotInt
        (E8RootSystem.latticeRoot (E8RootSystem.simple i))
        (E8RootSystem.latticeRoot (E8RootSystem.simple j)) =
      4 * CartanMatrix.E₈ i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem metricScale_cartan (i j : Fin 8) :
    ((paritySign j : ℂ) * paritySign i) *
        (CartanMatrix.E₈ i j : ℂ) =
      ((|CartanMatrix.E₈ i j| : ℤ) : ℂ) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [paritySign, CartanMatrix.E₈]

theorem star_metricScale (i : Fin 8) :
    star ((1 / 2 : ℂ) * paritySign i) =
      (1 / 2 : ℂ) * paritySign i := by
  fin_cases i <;> norm_num [paritySign]

theorem metricInner_cartan_cartan (i j : Fin 8) :
    metricInner (cartanVector i) (cartanVector j) =
      ((|CartanMatrix.E₈ i j| : ℤ) : ℂ) := by
  rw [metricInner, adjointMetricEquiv_cartanVector,
    adjointMetricEquiv_cartanVector]
  rw [signedRootBasis_apply, signedRootBasis_apply]
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right,
    inner_weightEmbedding_root, dotInt_simple]
  change star ((1 / 2 : ℂ) * paritySign i) *
      ((1 / 2 : ℂ) * paritySign j *
        ((4 * CartanMatrix.E₈ i j : ℤ) : ℂ)) = _
  rw [star_metricScale]
  have hcast : ((4 * CartanMatrix.E₈ i j : ℤ) : ℂ) =
      4 * (CartanMatrix.E₈ i j : ℂ) := by
    norm_cast
  rw [hcast]
  calc
    ((1 / 2 : ℂ) * paritySign i) *
          ((1 / 2 : ℂ) * paritySign j *
            (4 * (CartanMatrix.E₈ i j : ℂ))) =
        ((paritySign j : ℂ) * paritySign i) *
          (CartanMatrix.E₈ i j : ℂ) := by ring
    _ = ((|CartanMatrix.E₈ i j| : ℤ) : ℂ) :=
      metricScale_cartan i j

theorem metricInner_root_root (a b : E8RootSystem.Index) :
    metricInner (rootVector a) (rootVector b) =
      if a = b then 1 else 0 := by
  rw [metricInner, adjointMetricEquiv_rootVector,
    adjointMetricEquiv_rootVector, PiLp.inner_apply]
  classical
  simp [Pi.single_apply, RCLike.inner_apply]

theorem metricInner_cartan_root (i : Fin 8) (a : E8RootSystem.Index) :
    metricInner (cartanVector i) (rootVector a) = 0 := by
  rw [metricInner, adjointMetricEquiv_cartanVector,
    adjointMetricEquiv_rootVector, PiLp.inner_apply,
    Fintype.sum_sum_type]
  simp [weightEmbedding, Pi.single_apply, RCLike.inner_apply]

theorem metricInner_root_cartan (a : E8RootSystem.Index) (i : Fin 8) :
    metricInner (rootVector a) (cartanVector i) = 0 := by
  rw [metricInner, adjointMetricEquiv_rootVector,
    adjointMetricEquiv_cartanVector, PiLp.inner_apply,
    Fintype.sum_sum_type]
  simp [weightEmbedding, Pi.single_apply, RCLike.inner_apply]

noncomputable def eAction (i : Fin 8) :
    Module.End ℂ E8Complex.AdjointSpace :=
  Submission.GeckE8.eEnd E8Complex.simpleBase E8Complex.simpleEquiv i

noncomputable def fAction (i : Fin 8) :
    Module.End ℂ E8Complex.AdjointSpace :=
  Submission.GeckE8.fEnd E8Complex.simpleBase E8Complex.simpleEquiv i

theorem pairingIn_comm (a b : E8RootSystem.Index) :
    E8Complex.e8Pairing.pairingIn ℤ a b =
      E8Complex.e8Pairing.pairingIn ℤ b a := by
  have hpair : E8Complex.e8Pairing.pairing a b =
      E8Complex.e8Pairing.pairing b a := by
    rw [show E8Complex.e8Pairing.pairing a b =
      ((E8RootSystem.dotInt (E8RootSystem.latticeRoot a)
        (E8RootSystem.latticeRoot b) / 4 : ℤ) : ℂ) by
        exact E8Complex.pairing_eq_cast_ediv b a]
    rw [show E8Complex.e8Pairing.pairing b a =
      ((E8RootSystem.dotInt (E8RootSystem.latticeRoot b)
        (E8RootSystem.latticeRoot a) / 4 : ℤ) : ℂ) by
        exact E8Complex.pairing_eq_cast_ediv a b]
    congr 2
    simp [E8RootSystem.dotInt, mul_comm]
  apply FaithfulSMul.algebraMap_injective ℤ ℂ
  simpa only [E8Complex.e8Pairing.algebraMap_pairingIn ℤ] using hpair

instance : E8Complex.e8Pairing.IsNotG2 := by
  rw [← E8Complex.e8Pairing.not_isG2_iff_isNotG2]
  rw [E8Complex.e8Pairing.isG2_iff]
  rintro ⟨a, b, hab⟩
  have hc := pairingIn_comm a b
  rw [hab] at hc
  have hs := RootPairing.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed
    (P := E8Complex.e8Pairing) a b
  rw [hab, ← hc] at hs
  norm_num at hs

theorem pairingIn_eq_neg_one_of_root_eq_add
    {a b c : E8RootSystem.Index}
    (h : E8Complex.e8Pairing.root c =
      E8Complex.e8Pairing.root a + E8Complex.e8Pairing.root b) :
    E8Complex.e8Pairing.pairingIn ℤ a b = -1 := by
  have ha := RootPairing.pairingIn_eq_add_of_root_eq_add
    (P := E8Complex.e8Pairing) (S := ℤ) (j := a) h
  have hb := RootPairing.pairingIn_eq_add_of_root_eq_add
    (P := E8Complex.e8Pairing) (S := ℤ) (j := b) h
  have hc := RootPairing.pairingIn_eq_add_of_root_eq_add
    (P := E8Complex.e8Pairing) (S := ℤ) (j := c) h
  rw [E8Complex.e8Pairing.pairingIn_same] at ha hb hc
  have hab := pairingIn_comm a b
  have hac := pairingIn_comm a c
  have hbc := pairingIn_comm b c
  omega

theorem chainBotCoeff_eq_chainTopCoeff_of_root_eq_add
    (i : Fin 8) {a b : E8RootSystem.Index}
    (h : E8Complex.e8Pairing.root b =
      E8Complex.e8Pairing.root (E8RootSystem.simple i) +
        E8Complex.e8Pairing.root a) :
    E8Complex.e8Pairing.chainBotCoeff (E8RootSystem.simple i) a =
      E8Complex.e8Pairing.chainTopCoeff (E8RootSystem.simple i) b := by
  let s := E8RootSystem.simple i
  letI := E8Complex.e8Pairing.indexNeg
  change E8Complex.e8Pairing.chainBotCoeff s a =
    E8Complex.e8Pairing.chainTopCoeff s b
  have hmem : E8Complex.e8Pairing.root s +
      E8Complex.e8Pairing.root a ∈ Set.range E8Complex.e8Pairing.root :=
    ⟨b, h⟩
  have hsub : E8Complex.e8Pairing.root s -
      E8Complex.e8Pairing.root b ∈ Set.range E8Complex.e8Pairing.root := by
    refine ⟨-a, ?_⟩
    rw [h]
    dsimp [s]
    simp only [root_reflectionPerm, reflection_apply_self]
    module
  have hsa : E8Complex.e8Pairing.pairingIn ℤ s a = -1 :=
    pairingIn_eq_neg_one_of_root_eq_add h
  have hbs := RootPairing.pairingIn_eq_add_of_root_eq_add
    (P := E8Complex.e8Pairing) (S := ℤ) (j := s) h
  have hsb : E8Complex.e8Pairing.pairingIn ℤ s b = 1 := by
    rw [E8Complex.e8Pairing.pairingIn_same] at hbs
    have has := pairingIn_comm a s
    have hsym := pairingIn_comm b s
    omega
  rw [E8Complex.e8Pairing.chainBotCoeff_if_one_zero hmem,
    E8Complex.e8Pairing.chainTopCoeff_if_one_zero hsub]
  simp [hsa, hsb]

theorem rootActionCoefficient_adjoint (i : Fin 8)
    (a b : E8RootSystem.Index) :
    star (if E8Complex.e8Pairing.root b =
        E8Complex.e8Pairing.root (E8RootSystem.simple i) +
          E8Complex.e8Pairing.root a then
        ((E8Complex.e8Pairing.chainBotCoeff
          (E8RootSystem.simple i) a : ℕ) : ℂ) + 1 else 0) =
      if E8Complex.e8Pairing.root a =
          E8Complex.e8Pairing.root b -
            E8Complex.e8Pairing.root (E8RootSystem.simple i) then
        ((E8Complex.e8Pairing.chainTopCoeff
          (E8RootSystem.simple i) b : ℕ) : ℂ) + 1 else 0 := by
  by_cases h : E8Complex.e8Pairing.root b =
      E8Complex.e8Pairing.root (E8RootSystem.simple i) +
        E8Complex.e8Pairing.root a
  · have h' : E8Complex.e8Pairing.root a =
        E8Complex.e8Pairing.root b -
          E8Complex.e8Pairing.root (E8RootSystem.simple i) := by
      rw [h]
      module
    rw [if_pos h, if_pos h',
      chainBotCoeff_eq_chainTopCoeff_of_root_eq_add i h]
    norm_num
  · have h' : E8Complex.e8Pairing.root a ≠
        E8Complex.e8Pairing.root b -
          E8Complex.e8Pairing.root (E8RootSystem.simple i) := by
      intro h'
      apply h
      rw [h']
      module
    rw [if_neg h, if_neg h']
    simp

theorem eAction_cartanVector (i j : Fin 8) :
    eAction i (cartanVector j) =
      ((|CartanMatrix.E₈ i j| : ℤ) : ℂ) •
        rootVector (E8RootSystem.simple i) := by
  have hsym : CartanMatrix.E₈ j i = CartanMatrix.E₈ i j := by
    fin_cases i <;> fin_cases j <;> decide
  ext k
  simpa [eAction, Submission.GeckE8.eEnd,
    Submission.GeckE8.matrixLieEquiv,
    Matrix.toLinAlgEquiv'_apply, cartanVector, rootVector,
    E8Complex.simpleBase_cartan, hsym] using
      congrFun (RootPairing.GeckConstruction.e_lie_u
        (P := E8Complex.e8Pairing)
        (E8Complex.simpleEquiv i) (E8Complex.simpleEquiv j)) k

theorem fAction_simpleRootVector (i : Fin 8) :
    fAction i (rootVector (E8RootSystem.simple i)) =
      cartanVector i := by
  simpa [fAction, Submission.GeckE8.fEnd,
    Submission.GeckE8.matrixLieEquiv,
    Matrix.toLinAlgEquiv'_apply, cartanVector, rootVector] using
      (RootPairing.GeckConstruction.f_lie_v_same
        (P := E8Complex.e8Pairing) (E8Complex.simpleEquiv i))

theorem fAction_cartanVector (i j : Fin 8) :
    letI := E8Complex.e8Pairing.indexNeg
    fAction i (cartanVector j) =
      ((|CartanMatrix.E₈ i j| : ℤ) : ℂ) •
        rootVector (-(E8RootSystem.simple i)) := by
  letI := E8Complex.e8Pairing.indexNeg
  have hsym : CartanMatrix.E₈ j i = CartanMatrix.E₈ i j := by
    fin_cases i <;> fin_cases j <;> decide
  ext k
  rcases k with k | a
  · simp [fAction, Submission.GeckE8.fEnd,
      Submission.GeckE8.matrixLieEquiv,
      Matrix.toLinAlgEquiv'_apply, cartanVector, rootVector,
      RootPairing.GeckConstruction.f, Matrix.mulVec]
  · simp [fAction, Submission.GeckE8.fEnd,
      Submission.GeckE8.matrixLieEquiv,
      Matrix.toLinAlgEquiv'_apply, cartanVector, rootVector,
      RootPairing.GeckConstruction.f, Matrix.mulVec,
      E8Complex.simpleBase_cartan, hsym, Pi.single_apply]

theorem eAction_negSimpleRootVector (i : Fin 8) :
    letI := E8Complex.e8Pairing.indexNeg
    eAction i (rootVector (-(E8RootSystem.simple i))) =
      cartanVector i := by
  letI := E8Complex.e8Pairing.indexNeg
  ext k
  rcases k with k | a
  · simp [eAction, Submission.GeckE8.eEnd,
      Submission.GeckE8.matrixLieEquiv,
      Matrix.toLinAlgEquiv'_apply, cartanVector, rootVector,
      RootPairing.GeckConstruction.e, Matrix.mulVec, Pi.single_apply]
  · simp [eAction, Submission.GeckE8.eEnd,
      Submission.GeckE8.matrixLieEquiv,
      Matrix.toLinAlgEquiv'_apply, cartanVector, rootVector,
      RootPairing.GeckConstruction.e, Matrix.mulVec,
      E8Complex.e8Pairing.ne_zero a]

theorem metricInner_eAction_root_root (i : Fin 8)
    (a b : E8RootSystem.Index) :
    metricInner (eAction i (rootVector a)) (rootVector b) =
      metricInner (rootVector a) (fAction i (rootVector b)) := by
  classical
  rcases b with b | b
  · rw [metricInner, metricInner, adjointMetricEquiv_rootVector,
      adjointMetricEquiv_rootVector,
      PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp [adjointMetricEquiv, eAction, fAction,
      Submission.GeckE8.eEnd, Submission.GeckE8.fEnd,
      Submission.GeckE8.matrixLieEquiv, Matrix.toLinAlgEquiv'_apply,
      rootVector, RootPairing.GeckConstruction.e,
      RootPairing.GeckConstruction.f, Pi.single_apply,
      RCLike.inner_apply]
    simpa using rootActionCoefficient_adjoint i a (Sum.inl b)
  · rw [metricInner, metricInner, adjointMetricEquiv_rootVector,
      adjointMetricEquiv_rootVector,
      PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp [adjointMetricEquiv, eAction, fAction,
      Submission.GeckE8.eEnd, Submission.GeckE8.fEnd,
      Submission.GeckE8.matrixLieEquiv, Matrix.toLinAlgEquiv'_apply,
      rootVector, RootPairing.GeckConstruction.e,
      RootPairing.GeckConstruction.f, Pi.single_apply,
      RCLike.inner_apply]
    simpa using rootActionCoefficient_adjoint i a (Sum.inr b)

theorem metricInner_smul_left (c : ℂ) (x y : E8Complex.AdjointSpace) :
    metricInner (c • x) y = star c * metricInner x y := by
  simp [metricInner]
  ring

theorem metricInner_smul_right (c : ℂ) (x y : E8Complex.AdjointSpace) :
    metricInner x (c • y) = c * metricInner x y := by
  simp [metricInner]

theorem metricInner_cartan_eq_zero_of_cartan_zero (i : Fin 8)
    (x : E8Complex.AdjointSpace)
    (hx : ∀ j : E8Complex.simpleBase.support, x (Sum.inl j) = 0) :
    metricInner (cartanVector i) x = 0 := by
  have hfst :
      (LinearEquiv.sumArrowLequivProdArrow
        E8Complex.simpleBase.support E8RootSystem.Index ℂ ℂ x).1 = 0 := by
    ext j
    change x (Sum.inl j) = 0
    exact hx j
  rw [metricInner, adjointMetricEquiv_cartanVector]
  simp [adjointMetricEquiv, hfst, PiLp.inner_apply,
    Fintype.sum_sum_type, weightEmbedding,
    LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl,
    LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr,
    RCLike.inner_apply]

theorem metricInner_eq_zero_cartan_of_cartan_zero (x : E8Complex.AdjointSpace)
    (i : Fin 8)
    (hx : ∀ j : E8Complex.simpleBase.support, x (Sum.inl j) = 0) :
    metricInner x (cartanVector i) = 0 := by
  have hfst :
      (LinearEquiv.sumArrowLequivProdArrow
        E8Complex.simpleBase.support E8RootSystem.Index ℂ ℂ x).1 = 0 := by
    ext j
    change x (Sum.inl j) = 0
    exact hx j
  rw [metricInner, adjointMetricEquiv_cartanVector]
  simp [adjointMetricEquiv, hfst, PiLp.inner_apply,
    Fintype.sum_sum_type, weightEmbedding,
    LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl,
    LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr,
    RCLike.inner_apply]

theorem metricInner_cartan_fAction_root_of_ne (i j : Fin 8)
    (a : E8RootSystem.Index) (ha : a ≠ E8RootSystem.simple i) :
    metricInner (cartanVector j) (fAction i (rootVector a)) = 0 := by
  apply metricInner_cartan_eq_zero_of_cartan_zero
  intro k
  simp [fAction, Submission.GeckE8.fEnd,
    Submission.GeckE8.matrixLieEquiv, Matrix.toLinAlgEquiv'_apply,
    rootVector, RootPairing.GeckConstruction.f, ha]

theorem metricInner_eAction_root_cartan_of_ne (i j : Fin 8)
    (a : E8RootSystem.Index) :
    letI := E8Complex.e8Pairing.indexNeg
    a ≠ -(E8RootSystem.simple i) →
      metricInner (eAction i (rootVector a)) (cartanVector j) = 0 := by
  letI := E8Complex.e8Pairing.indexNeg
  intro ha
  apply metricInner_eq_zero_cartan_of_cartan_zero
  intro k
  simp [eAction, Submission.GeckE8.eEnd,
    Submission.GeckE8.matrixLieEquiv, Matrix.toLinAlgEquiv'_apply,
    rootVector, RootPairing.GeckConstruction.e]
  intro hk hroot
  apply ha
  exact hroot

theorem cartanMatrix_symm (i j : Fin 8) :
    CartanMatrix.E₈ i j = CartanMatrix.E₈ j i := by
  fin_cases i <;> fin_cases j <;> decide

theorem metricInner_eAction_cartan_cartan (i j k : Fin 8) :
    metricInner (eAction i (cartanVector j)) (cartanVector k) =
      metricInner (cartanVector j) (fAction i (cartanVector k)) := by
  letI := E8Complex.e8Pairing.indexNeg
  rw [eAction_cartanVector, fAction_cartanVector,
    metricInner_smul_left, metricInner_smul_right,
    metricInner_root_cartan, metricInner_cartan_root]
  simp

theorem metricInner_eAction_cartan_root (i j : Fin 8)
    (a : E8RootSystem.Index) :
    metricInner (eAction i (cartanVector j)) (rootVector a) =
      metricInner (cartanVector j) (fAction i (rootVector a)) := by
  by_cases ha : a = E8RootSystem.simple i
  · subst a
    rw [eAction_cartanVector, fAction_simpleRootVector,
      metricInner_smul_left, metricInner_root_root,
      metricInner_cartan_cartan]
    simp [cartanMatrix_symm]
  · rw [eAction_cartanVector, metricInner_smul_left,
      metricInner_root_root,
      metricInner_cartan_fAction_root_of_ne i j a ha]
    have hia : E8RootSystem.simple i ≠ a := Ne.symm ha
    simp [hia]

theorem metricInner_eAction_root_cartan (i j : Fin 8)
    (a : E8RootSystem.Index) :
    letI := E8Complex.e8Pairing.indexNeg
    metricInner (eAction i (rootVector a)) (cartanVector j) =
      metricInner (rootVector a) (fAction i (cartanVector j)) := by
  letI := E8Complex.e8Pairing.indexNeg
  by_cases ha : a = -(E8RootSystem.simple i)
  · subst a
    rw [eAction_negSimpleRootVector, fAction_cartanVector,
      metricInner_smul_right, metricInner_root_root,
      metricInner_cartan_cartan]
    simp
  · change a ≠ E8Complex.e8Pairing.reflectionPerm
      (E8RootSystem.simple i) (E8RootSystem.simple i) at ha
    rw [metricInner_eAction_root_cartan_of_ne i j a ha,
      fAction_cartanVector, metricInner_smul_right,
      metricInner_root_root]
    simp [ha]

theorem metricInner_eAction_basis (i : Fin 8)
    (p q : E8Complex.simpleBase.support ⊕ E8RootSystem.Index) :
    metricInner (eAction i (Pi.single p 1)) (Pi.single q 1) =
      metricInner (Pi.single p 1) (fAction i (Pi.single q 1)) := by
  rcases p with p | p <;> rcases q with q | q
  · let j := E8Complex.simpleEquiv.symm p
    let k := E8Complex.simpleEquiv.symm q
    simpa [cartanVector, j, k] using
      metricInner_eAction_cartan_cartan i j k
  · let j := E8Complex.simpleEquiv.symm p
    simpa [cartanVector, rootVector, j] using
      metricInner_eAction_cartan_root i j q
  · let k := E8Complex.simpleEquiv.symm q
    simpa [cartanVector, rootVector, k] using
      metricInner_eAction_root_cartan i k p
  · simpa [rootVector] using metricInner_eAction_root_root i p q

theorem metricInner_eAction (i : Fin 8) (x y : E8Complex.AdjointSpace) :
    metricInner (eAction i x) y = metricInner x (fAction i y) := by
  let b := Pi.basisFun ℂ
    (E8Complex.simpleBase.support ⊕ E8RootSystem.Index)
  calc
    metricInner (eAction i x) y =
        ∑ q, y q * ∑ p,
          metricInner (eAction i (Pi.single p 1)) (Pi.single q 1) *
            star (x p) := by
      conv_lhs =>
        rw [← b.sum_repr x, ← b.sum_repr y]
      simp [b, metricInner, Pi.basisFun_repr]
    _ = ∑ q, y q * ∑ p,
          metricInner (Pi.single p 1) (fAction i (Pi.single q 1)) *
            star (x p) := by
      apply Finset.sum_congr rfl
      intro q _
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      rw [metricInner_eAction_basis]
    _ = metricInner x (fAction i y) := by
      conv_rhs =>
        rw [← b.sum_repr x, ← b.sum_repr y]
      simp [b, metricInner, Pi.basisFun_repr]

local instance (priority := 10000) adjointMetricSeminormed :
    SeminormedAddCommGroup E8Complex.AdjointSpace :=
  adjointMetricNormedAddCommGroup.toSeminormedAddCommGroup

local instance (priority := 10000) adjointMetricNormed :
    NormedAddCommGroup E8Complex.AdjointSpace :=
  adjointMetricNormedAddCommGroup

local instance (priority := 10000) adjointMetricInner :
    InnerProductSpace ℂ E8Complex.AdjointSpace :=
  adjointMetricInnerProductSpace

noncomputable def adjointMetricIsometry :
    E8Complex.AdjointSpace ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin 8 ⊕ E8RootSystem.Index) where
  __ := adjointMetricEquiv
  norm_map' _ := rfl

theorem inner_eq_metricInner (x y : E8Complex.AdjointSpace) :
    inner ℂ x y = metricInner x y :=
  rfl

theorem metricInner_conj_symm (x y : E8Complex.AdjointSpace) :
    star (metricInner y x) = metricInner x y := by
  exact inner_conj_symm x y

theorem metricInner_fAction (i : Fin 8) (x y : E8Complex.AdjointSpace) :
    metricInner (fAction i x) y = metricInner x (eAction i y) := by
  calc
    metricInner (fAction i x) y =
        star (metricInner y (fAction i x)) :=
      (metricInner_conj_symm (fAction i x) y).symm
    _ = star (metricInner (eAction i y) x) := by
      rw [metricInner_eAction]
    _ = metricInner x (eAction i y) :=
      metricInner_conj_symm x (eAction i y)

theorem lie_e_eq_eAction (i : Fin 8) (x : E8Complex.AdjointSpace) :
    ⁅Submission.E8HighestWeight.e8Basis.e (E8Complex.simpleEquiv i), x⁆ =
      eAction i x := by
  rfl

theorem lie_f_eq_fAction (i : Fin 8) (x : E8Complex.AdjointSpace) :
    ⁅Submission.E8HighestWeight.e8Basis.f (E8Complex.simpleEquiv i), x⁆ =
      fAction i x := by
  rfl

theorem e_lie_mem_orthogonal
    (N : LieSubmodule ℂ Submission.E8HighestWeight.E8Lie
      E8Complex.AdjointSpace)
    (i : Fin 8) {x : E8Complex.AdjointSpace}
    (hx : x ∈ (N.toSubmodule)ᗮ) :
    ⁅Submission.E8HighestWeight.e8Basis.e (E8Complex.simpleEquiv i), x⁆ ∈
      (N.toSubmodule)ᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro n hn
  rw [lie_e_eq_eAction, inner_eq_metricInner,
    ← metricInner_fAction, ← inner_eq_metricInner]
  exact hx _ (N.lie_mem (x := Submission.E8HighestWeight.e8Basis.f
    (E8Complex.simpleEquiv i)) hn)

theorem f_lie_mem_orthogonal
    (N : LieSubmodule ℂ Submission.E8HighestWeight.E8Lie
      E8Complex.AdjointSpace)
    (i : Fin 8) {x : E8Complex.AdjointSpace}
    (hx : x ∈ (N.toSubmodule)ᗮ) :
    ⁅Submission.E8HighestWeight.e8Basis.f (E8Complex.simpleEquiv i), x⁆ ∈
      (N.toSubmodule)ᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro n hn
  rw [lie_f_eq_fAction, inner_eq_metricInner,
    ← metricInner_eAction, ← inner_eq_metricInner]
  exact hx _ (N.lie_mem (x := Submission.E8HighestWeight.e8Basis.e
    (E8Complex.simpleEquiv i)) hn)

def actionStabilizer (K : Submodule ℂ E8Complex.AdjointSpace) :
    LieSubalgebra ℂ Submission.E8HighestWeight.E8Lie where
  carrier := {x | ∀ m, m ∈ K → ⁅x, m⁆ ∈ K}
  zero_mem' m hm := by simp
  add_mem' hx hy m hm := by
    rw [add_lie]
    exact K.add_mem (hx m hm) (hy m hm)
  smul_mem' c x hx m hm := by
    rw [smul_lie]
    exact K.smul_mem c (hx m hm)
  lie_mem' hx hy m hm := by
    rw [lie_lie]
    exact K.sub_mem (hx _ (hy m hm)) (hy _ (hx m hm))

theorem orthogonal_actionStabilizer_eq_top
    (N : LieSubmodule ℂ Submission.E8HighestWeight.E8Lie
      E8Complex.AdjointSpace) :
    actionStabilizer ((N.toSubmodule)ᗮ) = ⊤ := by
  apply top_unique
  rw [← Submission.E8HighestWeight.e8Basis.span_ef]
  apply LieSubalgebra.lieSpan_le.mpr
  rintro x (hx | hx)
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := E8Complex.simpleEquiv.surjective i
    exact fun _ hm ↦ e_lie_mem_orthogonal N j hm
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := E8Complex.simpleEquiv.surjective i
    exact fun _ hm ↦ f_lie_mem_orthogonal N j hm

noncomputable def orthogonalLieSubmodule
    (N : LieSubmodule ℂ Submission.E8HighestWeight.E8Lie
      E8Complex.AdjointSpace) :
    LieSubmodule ℂ Submission.E8HighestWeight.E8Lie
      E8Complex.AdjointSpace where
  __ := (N.toSubmodule)ᗮ
  lie_mem := by
    intro x m hm
    exact (show x ∈ actionStabilizer ((N.toSubmodule)ᗮ) by
      rw [orthogonal_actionStabilizer_eq_top]
      trivial) m hm

theorem adjoint_hasOrthogonalProjection
    (K : Submodule ℂ E8Complex.AdjointSpace) :
    K.HasOrthogonalProjection := by
  let S := K.map adjointMetricIsometry.toLinearMap
  letI : CompleteSpace S := FiniteDimensional.complete ℂ S
  letI : S.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace S
  letI : (S.map adjointMetricIsometry.symm.toLinearMap).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.map_linearIsometryEquiv S
      adjointMetricIsometry.symm
  have hmap : S.map adjointMetricIsometry.symm.toLinearMap = K := by
    change (K.map adjointMetricIsometry.toLinearMap).map
      adjointMetricIsometry.symm.toLinearMap = K
    ext x
    simp
  rw [← hmap]
  infer_instance

theorem isCompl_orthogonalLieSubmodule
    (N : LieSubmodule ℂ Submission.E8HighestWeight.E8Lie
      E8Complex.AdjointSpace) :
    IsCompl N.toSubmodule (orthogonalLieSubmodule N).toSubmodule := by
  change IsCompl N.toSubmodule (N.toSubmodule)ᗮ
  letI := adjoint_hasOrthogonalProjection N.toSubmodule
  exact N.toSubmodule.isCompl_orthogonal

class E8Unitary (M : Type*)
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [LieRingModule Submission.E8HighestWeight.E8Lie M]
    [LieModule ℂ Submission.E8HighestWeight.E8Lie M] : Prop where
  adjoint (i : E8Complex.simpleBase.support) (x y : M) :
    inner ℂ ⁅Submission.E8HighestWeight.e8Basis.e i, x⁆ y =
      inner ℂ x ⁅Submission.E8HighestWeight.e8Basis.f i, y⁆

theorem adjoint_E8Unitary : E8Unitary E8Complex.AdjointSpace where
  adjoint i x y := by
    obtain ⟨j, rfl⟩ := E8Complex.simpleEquiv.surjective i
    rw [lie_e_eq_eAction, lie_f_eq_fAction,
      inner_eq_metricInner, inner_eq_metricInner]
    exact metricInner_eAction j x y

theorem E8Unitary.tensorProduct
    {M N : Type*}
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [LieRingModule Submission.E8HighestWeight.E8Lie M]
    [LieModule ℂ Submission.E8HighestWeight.E8Lie M]
    [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    [LieRingModule Submission.E8HighestWeight.E8Lie N]
    [LieModule ℂ Submission.E8HighestWeight.E8Lie N]
    (hM : E8Unitary M) (hN : E8Unitary N) :
    E8Unitary (M ⊗[ℂ] N) := by
  constructor
  intro i x y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul m' n' =>
          simp only [TensorProduct.LieModule.lie_tmul_right,
            inner_add_left, inner_add_right, TensorProduct.inner_tmul]
          rw [hM.adjoint, hN.adjoint]
      | add y z hy hz =>
          simp only [lie_add, inner_add_right]
          rw [hy, hz]
  | add x z hx hz =>
      simp only [lie_add, inner_add_left]
      rw [hx, hz]

namespace E8Unitary

variable {M : Type*}
  [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  [LieRingModule Submission.E8HighestWeight.E8Lie M]
  [LieModule ℂ Submission.E8HighestWeight.E8Lie M]

theorem f_adjoint (h : E8Unitary M)
    (i : E8Complex.simpleBase.support) (x y : M) :
    inner ℂ ⁅Submission.E8HighestWeight.e8Basis.f i, x⁆ y =
      inner ℂ x ⁅Submission.E8HighestWeight.e8Basis.e i, y⁆ := by
  calc
    inner ℂ ⁅Submission.E8HighestWeight.e8Basis.f i, x⁆ y =
        star (inner ℂ y
          ⁅Submission.E8HighestWeight.e8Basis.f i, x⁆) :=
      (inner_conj_symm _ _).symm
    _ = star (inner ℂ
        ⁅Submission.E8HighestWeight.e8Basis.e i, y⁆ x) := by
      rw [h.adjoint]
    _ = inner ℂ x
        ⁅Submission.E8HighestWeight.e8Basis.e i, y⁆ :=
      inner_conj_symm _ _

def stabilizer (K : Submodule ℂ M) :
    LieSubalgebra ℂ Submission.E8HighestWeight.E8Lie where
  carrier := {x | ∀ m, m ∈ K → ⁅x, m⁆ ∈ K}
  zero_mem' m hm := by simp
  add_mem' hx hy m hm := by
    rw [add_lie]
    exact K.add_mem (hx m hm) (hy m hm)
  smul_mem' c x hx m hm := by
    rw [smul_lie]
    exact K.smul_mem c (hx m hm)
  lie_mem' hx hy m hm := by
    rw [lie_lie]
    exact K.sub_mem (hx _ (hy m hm)) (hy _ (hx m hm))

theorem e_lie_mem_orthogonal (h : E8Unitary M)
    (N : LieSubmodule ℂ Submission.E8HighestWeight.E8Lie M)
    (i : E8Complex.simpleBase.support) {x : M}
    (hx : x ∈ (N.toSubmodule)ᗮ) :
    ⁅Submission.E8HighestWeight.e8Basis.e i, x⁆ ∈
      (N.toSubmodule)ᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro n hn
  rw [← h.f_adjoint]
  exact hx _ (N.lie_mem (x := Submission.E8HighestWeight.e8Basis.f i) hn)

theorem f_lie_mem_orthogonal (h : E8Unitary M)
    (N : LieSubmodule ℂ Submission.E8HighestWeight.E8Lie M)
    (i : E8Complex.simpleBase.support) {x : M}
    (hx : x ∈ (N.toSubmodule)ᗮ) :
    ⁅Submission.E8HighestWeight.e8Basis.f i, x⁆ ∈
      (N.toSubmodule)ᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro n hn
  rw [← h.adjoint]
  exact hx _ (N.lie_mem (x := Submission.E8HighestWeight.e8Basis.e i) hn)

theorem orthogonal_stabilizer_eq_top (h : E8Unitary M)
    (N : LieSubmodule ℂ Submission.E8HighestWeight.E8Lie M) :
    stabilizer ((N.toSubmodule)ᗮ) = ⊤ := by
  apply top_unique
  rw [← Submission.E8HighestWeight.e8Basis.span_ef]
  apply LieSubalgebra.lieSpan_le.mpr
  rintro x (hx | hx)
  · obtain ⟨i, rfl⟩ := hx
    exact fun _ hm ↦ e_lie_mem_orthogonal h N i hm
  · obtain ⟨i, rfl⟩ := hx
    exact fun _ hm ↦ f_lie_mem_orthogonal h N i hm

noncomputable def orthogonalLieSubmodule (h : E8Unitary M)
    (N : LieSubmodule ℂ Submission.E8HighestWeight.E8Lie M) :
    LieSubmodule ℂ Submission.E8HighestWeight.E8Lie M where
  __ := (N.toSubmodule)ᗮ
  lie_mem := by
    intro x m hm
    exact (show x ∈ stabilizer ((N.toSubmodule)ᗮ) by
      rw [orthogonal_stabilizer_eq_top h N]
      trivial) m hm

theorem isCompl_orthogonalLieSubmodule (h : E8Unitary M)
    (N : LieSubmodule ℂ Submission.E8HighestWeight.E8Lie M)
    [(N.toSubmodule).HasOrthogonalProjection] :
    IsCompl N.toSubmodule (orthogonalLieSubmodule h N).toSubmodule := by
  change IsCompl N.toSubmodule (N.toSubmodule)ᗮ
  exact N.toSubmodule.isCompl_orthogonal

theorem complementedLieSubmodules (h : E8Unitary M)
    [FiniteDimensional ℂ M] :
    ComplementedLattice
      (LieSubmodule ℂ Submission.E8HighestWeight.E8Lie M) where
  exists_isCompl N := by
    letI : CompleteSpace N.toSubmodule :=
      FiniteDimensional.complete ℂ N.toSubmodule
    letI : N.toSubmodule.HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace N.toSubmodule
    refine ⟨orthogonalLieSubmodule h N, ?_⟩
    exact LieSubmodule.isCompl_toSubmodule.mp
      (isCompl_orthogonalLieSubmodule h N)

end E8Unitary

end

end Submission.Probe
