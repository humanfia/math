import Submission.Obl.Clifford__areaFormulas.DiskArea

/-! # Gram matrix for the full cone parametrization -/
open MeasureTheory MeasureTheory.Measure Module Filter Set
open scoped ContDiff Topology ENNReal NNReal

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__areaFormulas
open CliffordGaussianReturn ProbabilityTheory Submission.Lib.CliffordProfile
  Submission.Lib.CliffordReturn Submission.Lib.CliffordLift Submission.Lib.CliffordMean

open scoped RealInnerProductSpace

variable {k : ℕ} {H : Profile} {J : Param}

theorem inner_dot {ι : Type} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x,y⟫ = dot x.ofLp y.ofLp := by
  simp [PiLp.inner_apply, dot_def, mul_comm]

theorem inner_source (x y : Rn (k+4)) : ⟪x,y⟫ =
    dot (base k x.ofLp) (base k y.ofLp) + dot (extra k x.ofLp) (extra k y.ofLp) := by
  rw [inner_dot,dot_def,← (splitIndex k).sum_comp (fun i => x.ofLp i * y.ofLp i)]
  exact Fintype.sum_sum_type _

abbrev Axial (k : ℕ) := Option (Fin (k-1))

theorem axial_basis (hk : 2 ≤ k) (z : E (Fin k)) :
    ∃ b : Axial k → E (Fin k),
      (∀ i j, dot (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ i, dot z (b i) = if i = none then Real.sqrt (dot z z) else 0) := by
  let e : Fin k ≃ Axial k := Fintype.equivOfCardEq (by simp [Axial]; omega)
  let a := (EuclideanSpace.basisFun (Fin k) ℝ).reindex e
  let u := (forget k).symm z
  let w := ‖u‖ • a none
  let L := (ℝ ∙ (w - u))ᗮ.reflection
  let c := a.map L
  have he : ‖u‖ • c none = u := by
    rw [show c = a.map L from rfl, OrthonormalBasis.map_apply, ← map_smul]
    exact Submodule.reflection_sub (v := w) (w := u) (by simp [w,norm_smul])
  have hc := orthonormal_iff_ite.mp c.orthonormal
  refine ⟨fun i => (c i).ofLp,fun i j => (inner_dot _ _).symm.trans (hc i j),fun i => ?_⟩
  have hr : Real.sqrt (dot z z) = ‖u‖ := by
    rw [← norm_toLp_sq, Real.sqrt_sq (norm_nonneg _)]
    rfl
  rw [show dot z (c i).ofLp = ⟪u,c i⟫ from (inner_dot _ _).symm]
  rw [hr]
  conv_lhs => rw [← he,real_inner_smul_left,hc]
  simp [eq_comm]

abbrev FullIndex (k : ℕ) := Option (Fin 4) ⊕ Fin (k-1)

def blockBase : FullIndex k → Y
  | .inl (some i) => Pi.single i 1
  | .inl none => 0
  | .inr _ => 0

def blockExtra (b : Axial k → E (Fin k)) : FullIndex k → E (Fin k)
  | .inl none => b none
  | .inl (some _) => 0
  | .inr i => b (some i)

theorem block_basis (hk : 2 ≤ k) (b : Axial k → E (Fin k))
    (hb : ∀ i j, dot (b i) (b j) = if i = j then 1 else 0) :
    ∃ c : OrthonormalBasis (FullIndex k) ℝ (Rn (k+4)),
      (∀ i, base k (c i).ofLp = blockBase i) ∧
      (∀ i, extra k (c i).ofLp = blockExtra b i) := by
  choose a ha hz using fun i : FullIndex k => source_exists (blockBase i) (blockExtra b i)
  let c : FullIndex k → Rn (k+4) := fun i => (forget _).symm (a i)
  have h₁ (i) : base k (c i).ofLp = blockBase i := ha i
  have h₂ (i) : extra k (c i).ofLp = blockExtra b i := hz i
  have hzero (x : Y) : dot 0 x = 0 ∧ dot x 0 = 0 := by simp [dot_def]
  have hzero' (x : E (Fin k)) : dot 0 x = 0 ∧ dot x 0 = 0 := by simp [dot_def]
  have hsingle (y : Y) (i : Fin 4) : dot y (Pi.single i 1) = y i := dot_of_axis y i
  have hc : Orthonormal ℝ c := by
    rw [orthonormal_iff_ite]
    rintro ((_|i)|i) ((_|j)|j) <;> simp only [inner_source,h₁,h₂] <;>
      simp [blockBase,blockExtra,hb,(hzero _).1,(hzero _).2,
        (hzero' _).1,(hzero' _).2,hsingle,Pi.single_apply,eq_comm]
  have hsp := hc.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by simp [FullIndex,Rn]; omega)
  exact ⟨OrthonormalBasis.mk hc hsp.ge,by rw [OrthonormalBasis.coe_mk]; exact h₁,
    by rw [OrthonormalBasis.coe_mk]; exact h₂⟩


abbrev Target (k : ℕ) := EuclideanSpace ℝ (Fin 5 ⊕ Fin k)

def forgetT (k : ℕ) : Target k ≃L[ℝ] W k :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)

def coneMap (k : ℕ) (J : Param) : Rn (k+4) → Target k :=
  (forgetT k).symm ∘ immersion k J ∘ forget (k+4)

theorem coneMap_smooth (hk : 2 ≤ k) (hj : Parametrizes H J) {x : Rn (k+4)}
    (hx : x ≠ 0) : ContDiffAt ℝ 1 (coneMap k J) x := by
  have h := immersion_smooth hk hj ((map_ne_zero_iff (forget _) (forget _).injective).mpr hx)
  exact (forgetT k).symm.contDiff.contDiffAt.comp x
    ((h.of_le (by simp)).comp x (forget _).contDiff.contDiffAt)

theorem coneMap_rank (hk : 2 ≤ k) (hj : Parametrizes H J) {x : Rn (k+4)}
    (hx : x ≠ 0) : Function.Injective (fderiv ℝ (coneMap k J) x) := by
  have h := (map_ne_zero_iff (forget _) (forget _).injective).mpr hx
  have hd := (immersion_smooth hk hj h).differentiableAt (by simp)
  rw [coneMap, ((forgetT k).symm.hasFDerivAt.comp x
    (hd.hasFDerivAt.comp x (forget _).hasFDerivAt)).fderiv]
  exact (forgetT k).symm.injective.comp ((immersion_rank hk hj h).comp (forget _).injective)

theorem sourceOrbit_deriv (d w : Source k) :
    fderiv ℝ sourceOrbit d w = (base k w, 2 * scale k * dot (extra k d) (extra k w)) := by
  have r (i : Fin k) := hasFDerivAt_apply (𝕜 := ℝ) (splitIndex k (.inr i)) d
  have r' := (base k).hasFDerivAt (x := d) |>.prodMk
    ((HasFDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => (r j).fun_mul (r j))).const_mul (scale k))
  rw [show fderiv ℝ sourceOrbit d = _ from r'.fderiv]
  refine Prod.ext rfl ?_
  rw [dot_def]
  simp only [ContinuousLinearMap.prod_apply, smul_apply, sum_apply, add_apply,
    smul_eq_mul, ContinuousLinearMap.proj_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change scale k * (d (splitIndex k (.inr j)) * w (splitIndex k (.inr j)) +
    d (splitIndex k (.inr j)) * w (splitIndex k (.inr j))) = 2 * scale k *
    (d (splitIndex k (.inr j)) * w (splitIndex k (.inr j)))
  ring

theorem coneMap_deriv (hk : 2 ≤ k) (hj : Parametrizes H J) {x : Rn (k+4)}
    (hx : x ≠ 0) (w : Rn (k+4)) :
    let D := fderiv ℝ (coneMap k J) x
    partX (D w).ofLp = fderiv ℝ J (sourceOrbit x.ofLp)
      (base k w.ofLp, 2 * scale k * dot (extra k x.ofLp) (extra k w.ofLp)) ∧
    partZ (D w).ofLp = extra k w.ofLp := by
  have h := (map_ne_zero_iff (forget _) (forget _).injective).mpr hx
  have hd := (immersion_smooth hk hj h).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ J (sourceOrbit x.ofLp) :=
    (away hj.smooth (sourceOrbit_ne hk h)).differentiableAt (by simp)
  have hs : ContDiff ℝ ∞ (sourceOrbit (k := k)) :=
    (base k).contDiff.prodMk ((height_smooth k).comp (extra k).contDiff)
  have ht : (px k) ∘ immersion k J = J ∘ sourceOrbit := rfl
  have hz : (pz k) ∘ immersion k J = extra k := rfl
  dsimp only
  rw [coneMap, ((forgetT k).symm.hasFDerivAt.comp x
    (hd.hasFDerivAt.comp x (forget _).hasFDerivAt)).fderiv]
  have ht' := congrArg (fun f => fderiv ℝ f x.ofLp w.ofLp) ht
  have hz' := congrArg (fun f => fderiv ℝ f x.ofLp w.ofLp) hz
  dsimp only at ht' hz'
  change DifferentiableAt ℝ (immersion k J) x.ofLp at hd
  rw [fderiv_comp _ (px k).differentiableAt hd,
    fderiv_comp _ hf (hs.differentiable (by simp) _), (px k).fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,sourceOrbit_deriv] at ht'
  rw [fderiv_comp _ (pz k).differentiableAt hd,(pz k).fderiv,(extra k).fderiv] at hz'
  exact ⟨ht',hz'⟩


theorem coneMap_jac (hk : 2 ≤ k) (hj : Parametrizes H J) {x : Rn (k+4)} (hx : x ≠ 0) :
    volumeFactor (coneMap k J) x =
      jac J (scale k) (base k x.ofLp) (height (extra k x.ofLp)) := by
  let D := fderiv ℝ (coneMap k J) x
  let z := extra k x.ofLp
  let v := base k x.ofLp
  let C := column J (scale k) v (height z)
  let G : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ :=
    Matrix.of fun i j => dot (C i) (C j) + if i = none ∧ j = none then 1 else 0
  obtain ⟨b,hb,hr⟩ := axial_basis hk z
  obtain ⟨c,h₁,h₂⟩ := block_basis hk b hb
  have hd (i : FullIndex k) : partX (D (c i)).ofLp = fderiv ℝ J (v,height z)
      (blockBase i, 2 * scale k * dot z (blockExtra b i)) := by
    rw [show partX (D (c i)).ofLp = _ from (coneMap_deriv hk hj hx (c i)).1, h₁, h₂]
    rfl
  have hz (i : FullIndex k) : partZ (D (c i)).ofLp = blockExtra b i :=
    (coneMap_deriv hk hj hx (c i)).2.trans (h₂ i)
  have hl (i : Option (Fin 4)) : partX (D (c (.inl i))).ofLp = C i := by
    rw [hd]
    cases i with
    | none =>
      have hs : Real.sqrt (scale k * height z) = scale k * Real.sqrt (dot z z) := by
        delta height
        rw [← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (scale_pos hk).le]
      rw [show C none = (2 * Real.sqrt (scale k * height z)) •
        fderiv ℝ J (v,height z) (0,1) from rfl]
      simp only [blockBase,blockExtra,hr,ite_true,hs,← map_smul,
        Prod.smul_mk,smul_zero,smul_eq_mul,mul_one,mul_assoc]
    | some i =>
      rw [show C (some i) = fderiv ℝ J (v,height z) (Pi.single i 1,0) from rfl]
      simp [blockBase,blockExtra,dot_def]
  have hu (i : Fin (k-1)) : partX (D (c (.inr i))).ofLp = 0 := by
    rw [hd]
    simp only [blockBase,blockExtra,hr,reduceCtorEq,ite_false,mul_zero]
    exact map_zero _
  have za (y : X) : dot y 0 = 0 ∧ dot 0 y = 0 := by simp [dot_def]
  have zb (y : E (Fin k)) : dot y 0 = 0 ∧ dot 0 y = 0 := by simp [dot_def]
  have he : Matrix.gram ℝ (fun i => D (c i)) =
      Matrix.fromBlocks G 0 0 (1 : Matrix (Fin (k-1)) (Fin (k-1)) ℝ) := by
    ext (i|i) (j|j) <;> rw [Matrix.gram_apply, inner_dot,dot_sum,hz,hz]
    · rw [hl,hl,Matrix.fromBlocks_apply₁₁]
      cases i <;> cases j <;> simp [G,blockExtra,hb,(zb _).1,(zb _).2]
    · rw [hu, (za _).1]
      cases i <;> simp [blockExtra,hb,(zb _).2]
    · rw [hu, (za _).2]
      cases j <;> simp [blockExtra,hb,(zb _).1]
    · rw [hu,hu,(za _).1]
      simp [blockExtra,hb,Matrix.one_apply]
  have hdet : D.toLinearMap.normDet ^ 2 = G.det := by
    refine (D.toLinearMap.normDet_sq_eq_det_gram c).trans ?_
    change (Matrix.gram ℝ (fun i => D (c i))).det = G.det
    rw [he, Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one]
  change ENNReal.ofReal (D.toLinearMap.normDet) = ENNReal.ofReal (Real.sqrt G.det)
  rw [← hdet,Real.sqrt_sq D.toLinearMap.normDet_nonneg]

end Submission.Obl.Clifford__areaFormulas
