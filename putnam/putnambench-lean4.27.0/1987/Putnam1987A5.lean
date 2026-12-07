import Mathlib

open scoped Real Topology Interval unitInterval
open Set MeasureTheory

noncomputable section

set_option synthInstance.maxHeartbeats 40000
set_option maxRecDepth 2000

namespace Putnam1987A5

abbrev V3 := Fin 3 → ℝ

abbrev e3 (i : Fin 3) : V3 := Pi.single (M := fun _ : Fin 3 => ℝ) i 1

lemma origin3_eq_zero : (![0, 0, 0] : V3) = 0 := by
  ext i
  fin_cases i <;> simp

noncomputable def coeffToForm : V3 →L[ℝ] V3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap <|
    ∑ i : Fin 3,
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).smulRightₗ :
          ℝ →ₗ[ℝ] V3 →L[ℝ] ℝ).comp
        (LinearMap.proj i)

noncomputable def oneForm (F : V3 → V3) (x : V3) : V3 →L[ℝ] ℝ :=
  coeffToForm (F x)

@[simp] lemma oneForm_apply (F : V3 → V3) (x v : V3) :
    oneForm F x v = ∑ i : Fin 3, v i * F x i := by
  simp [oneForm, coeffToForm, LinearMap.toContinuousLinearMap,
    ContinuousLinearMap.smulRight_apply]

lemma fderiv_oneForm_apply (F : V3 → V3) {x : V3}
    (hFx : DifferentiableAt ℝ F x) (u v : V3) :
    fderiv ℝ (oneForm F) x u v = ∑ i : Fin 3, v i * fderiv ℝ F x u i := by
  change fderiv ℝ (coeffToForm ∘ F) x u v = _
  rw [fderiv_comp x coeffToForm.differentiableAt hFx]
  rw [coeffToForm.fderiv]
  simp [coeffToForm, LinearMap.toContinuousLinearMap, ContinuousLinearMap.smulRight_apply]

lemma linear_map_apply_eq_sum (L : V3 →L[ℝ] V3) (u : V3) (i : Fin 3) :
    L u i = ∑ j : Fin 3, u j * L (e3 j) i := by
  have hu : u = ∑ j : Fin 3, u j • e3 j := by
    ext k
    fin_cases k <;> simp [Fin.sum_univ_three]
  conv_lhs => rw [hu]
  simp [map_sum, Finset.sum_apply, map_smul]

lemma curl_zero_symm
    (curl : (V3 → V3) → V3 → V3)
    (curl_def : ∀ f x, curl f x = ![
      fderiv ℝ f x (e3 1) 2 - fderiv ℝ f x (e3 2) 1,
      fderiv ℝ f x (e3 2) 0 - fderiv ℝ f x (e3 0) 2,
      fderiv ℝ f x (e3 0) 1 - fderiv ℝ f x (e3 1) 0])
    (F : V3 → V3) {x : V3} (hFx : DifferentiableAt ℝ F x)
    (hcurlx : curl F x = 0) (u v : V3) :
    fderiv ℝ (oneForm F) x u v = fderiv ℝ (oneForm F) x v u := by
  have hcurlvec : ![
      fderiv ℝ F x (e3 1) 2 - fderiv ℝ F x (e3 2) 1,
      fderiv ℝ F x (e3 2) 0 - fderiv ℝ F x (e3 0) 2,
      fderiv ℝ F x (e3 0) 1 - fderiv ℝ F x (e3 1) 0] = (0 : V3) := by
    simpa [curl_def F x] using hcurlx
  have h12 : fderiv ℝ F x (e3 1) 2 = fderiv ℝ F x (e3 2) 1 := by
    have h0 : fderiv ℝ F x (e3 1) 2 - fderiv ℝ F x (e3 2) 1 = 0 := by
      simpa using congrArg (fun q : V3 => q 0) hcurlvec
    linarith
  have h20 : fderiv ℝ F x (e3 2) 0 = fderiv ℝ F x (e3 0) 2 := by
    have h1 : fderiv ℝ F x (e3 2) 0 - fderiv ℝ F x (e3 0) 2 = 0 := by
      simpa using congrArg (fun q : V3 => q 1) hcurlvec
    linarith
  have h01 : fderiv ℝ F x (e3 0) 1 = fderiv ℝ F x (e3 1) 0 := by
    have h2 : fderiv ℝ F x (e3 0) 1 - fderiv ℝ F x (e3 1) 0 = 0 := by
      simpa using congrArg (fun q : V3 => q 2) hcurlvec
    linarith
  rw [fderiv_oneForm_apply F hFx u v, fderiv_oneForm_apply F hFx v u]
  have hu : ∀ i, fderiv ℝ F x u i = ∑ j : Fin 3, u j * fderiv ℝ F x (e3 j) i :=
    linear_map_apply_eq_sum (fderiv ℝ F x) u
  have hv : ∀ i, fderiv ℝ F x v i = ∑ j : Fin 3, v j * fderiv ℝ F x (e3 j) i :=
    linear_map_apply_eq_sum (fderiv ℝ F x) v
  simp_rw [hu, hv]
  simp [Fin.sum_univ_three, h12, h20, h01, e3]
  ring

def theta (t : ℝ) : ℝ := 2 * Real.pi * t

def ellipseFun (t : ℝ) : V3 :=
  ![Real.cos (theta t), (1 / 2 : ℝ) * Real.sin (theta t), 0]

noncomputable def ellipsePath : Path (ellipseFun 0) (ellipseFun 1) where
  toFun t := ellipseFun t
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [ellipseFun, theta] <;> fun_prop
  source' := by
    ext i
    fin_cases i <;> simp [ellipseFun, theta]
  target' := by
    ext i
    fin_cases i <;> simp [ellipseFun, theta, Real.cos_two_pi, Real.sin_two_pi]

noncomputable def gVec (x : V3) : V3 :=
  ![-x 1 / (x 0 ^ 2 + 4 * x 1 ^ 2), x 0 / (x 0 ^ 2 + 4 * x 1 ^ 2), 0]

noncomputable def gForm (x : V3) : V3 →L[ℝ] ℝ :=
  coeffToForm (gVec x)

lemma deriv_ellipseFun (t : ℝ) :
    deriv ellipseFun t =
      ![-(2 * Real.pi * Real.sin (theta t)), Real.pi * Real.cos (theta t), 0] := by
  rw [deriv_pi (φ := ellipseFun) (x := t)]
  have hlin : deriv (fun x : ℝ => 2 * Real.pi * x) t = 2 * Real.pi := by
    simpa [mul_assoc] using ((hasDerivAt_id t).const_mul (2 * Real.pi)).deriv
  ext i
  fin_cases i
  · simp [ellipseFun, theta]
    rw [deriv_cos (by fun_prop : DifferentiableAt ℝ (fun x : ℝ => 2 * Real.pi * x) t)]
    rw [hlin]
    ring
  · simp [ellipseFun, theta]
    rw [deriv_sin (by fun_prop : DifferentiableAt ℝ (fun x : ℝ => 2 * Real.pi * x) t)]
    rw [hlin]
    ring
  · simp [ellipseFun, theta]
  · intro i
    fin_cases i <;> simp [ellipseFun, theta] <;> fun_prop

lemma gForm_ellipse_deriv (t : ℝ) :
    gForm (ellipseFun t) (deriv ellipseFun t) = Real.pi := by
  rw [deriv_ellipseFun]
  simp [gForm, gVec, ellipseFun, theta, coeffToForm, LinearMap.toContinuousLinearMap,
    ContinuousLinearMap.smulRight_apply, Fin.sum_univ_three]
  ring_nf
  have htrig : Real.sin (Real.pi * t * 2) ^ 2 + Real.cos (Real.pi * t * 2) ^ 2 = 1 := by
    rw [add_comm, Real.cos_sq_add_sin_sq]
  rw [htrig]
  norm_num
  calc
    Real.pi * Real.sin (Real.pi * t * 2) ^ 2 +
        Real.pi * Real.cos (Real.pi * t * 2) ^ 2
        = Real.pi * (Real.sin (Real.pi * t * 2) ^ 2 +
          Real.cos (Real.pi * t * 2) ^ 2) := by
          ring
    _ = Real.pi := by rw [htrig]; ring

lemma oneForm_eq_gForm_on_ellipse
    (F : V3 → V3) (G : (Fin 2 → ℝ) → V3)
    (G_def : ∀ x y, G ![x, y] =
      ![(-y / (x ^ 2 + 4 * y ^ 2)), (x / (x ^ 2 + 4 * y ^ 2)), 0])
    (hFG : ∀ x y, F ![x, y, 0] = G ![x, y]) (t : ℝ) (v : V3) :
    oneForm F (ellipseFun t) v = gForm (ellipseFun t) v := by
  have hvec : F (ellipseFun t) = gVec (ellipseFun t) := by
    rw [show ellipseFun t =
        ![Real.cos (theta t), (1 / 2 : ℝ) * Real.sin (theta t), 0] by rfl]
    rw [hFG (Real.cos (theta t)) ((1 / 2 : ℝ) * Real.sin (theta t))]
    rw [G_def (Real.cos (theta t)) ((1 / 2 : ℝ) * Real.sin (theta t))]
    ext i
    fin_cases i <;> simp [gVec]
  simp [oneForm, gForm, hvec]

lemma curveIntegral_oneForm_ellipse_eq_pi
    (F : V3 → V3) (G : (Fin 2 → ℝ) → V3)
    (G_def : ∀ x y, G ![x, y] =
      ![(-y / (x ^ 2 + 4 * y ^ 2)), (x / (x ^ 2 + 4 * y ^ 2)), 0])
    (hFG : ∀ x y, F ![x, y, 0] = G ![x, y]) :
    (∫ᶜ x in ellipsePath, oneForm F x) = Real.pi := by
  rw [curveIntegral_eq_intervalIntegral_deriv]
  have h_ae :
      (fun t : ℝ => oneForm F (ellipsePath.extend t) (deriv ellipsePath.extend t))
        =ᵐ[volume.restrict (Ι 0 1)]
      (fun _ : ℝ => Real.pi) := by
    rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hnear : ellipsePath.extend =ᶠ[𝓝 t] ellipseFun := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [Path.extend_apply]
      · rfl
      exact Ioo_subset_Icc_self hs
    rw [hnear.self_of_nhds]
    rw [hnear.deriv_eq]
    rw [oneForm_eq_gForm_on_ellipse F G G_def hFG t]
    exact gForm_ellipse_deriv t
  rw [intervalIntegral.integral_congr_ae_restrict h_ae]
  simp

def topPoint : V3 := ![1, 0, 1]

def liftHomFun (s t : ℝ) : V3 :=
  ![(1 - s) * Real.cos (theta t) + s,
    (1 - s) * ((1 / 2 : ℝ) * Real.sin (theta t)),
    s]

lemma liftHomFun_zero_left (t : ℝ) :
    liftHomFun 0 t = ellipseFun t := by
  ext i
  fin_cases i <;> simp [liftHomFun, ellipseFun, theta]

lemma liftHomFun_one_left (t : ℝ) :
    liftHomFun 1 t = topPoint := by
  ext i
  fin_cases i <;> simp [liftHomFun, topPoint]

lemma liftHomFun_ne_zero (s t : ℝ) :
    liftHomFun s t ≠ (0 : V3) := by
  intro hzero
  have hs : s = 0 := by
    simpa [liftHomFun] using congrArg (fun v : V3 => v 2) hzero
  have hcos : Real.cos (theta t) = 0 := by
    have hx := congrArg (fun v : V3 => v 0) hzero
    simpa [liftHomFun, hs] using hx
  have hsin : Real.sin (theta t) = 0 := by
    have hy := congrArg (fun v : V3 => v 1) hzero
    have hy' : (1 / 2 : ℝ) * Real.sin (theta t) = 0 := by
      simpa [liftHomFun, hs] using hy
    nlinarith
  have htrig := Real.cos_sq_add_sin_sq (theta t)
  nlinarith

noncomputable def liftedHomotopy :
    (ellipsePath : C(I, V3)).Homotopy (Path.refl topPoint) where
  toFun p := liftHomFun p.1 p.2
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [liftHomFun, theta] <;> fun_prop
  map_zero_left t := by
    simpa [ellipsePath] using liftHomFun_zero_left (t : ℝ)
  map_one_left t := by
    simpa using liftHomFun_one_left (t : ℝ)

lemma liftedHomotopy_range_ne_zero {x : V3} (hx : x ∈ Set.range liftedHomotopy) :
    x ≠ 0 := by
  rcases hx with ⟨p, rfl⟩
  exact liftHomFun_ne_zero p.1 p.2

lemma differentiableAt_of_contDiffOn_ne_zero {F : V3 → V3} {x : V3}
    (hF : ContDiffOn ℝ 1 F {v : V3 | v ≠ 0}) (hx0 : x ≠ 0) :
    DifferentiableAt ℝ F x :=
  (hF.differentiableOn (by norm_num)).differentiableAt (isOpen_ne.mem_nhds hx0)

lemma liftedHomotopy_contDiffOn :
    ContDiffOn ℝ 2
      (fun xy : ℝ × ℝ ↦ Set.IccExtend zero_le_one (liftedHomotopy.extend xy.1) xy.2)
      (Icc 0 1) := by
  have hEq : EqOn
      (fun xy : ℝ × ℝ ↦ Set.IccExtend zero_le_one (liftedHomotopy.extend xy.1) xy.2)
      (fun xy : ℝ × ℝ ↦ liftHomFun xy.1 xy.2) (Icc 0 1) := by
    rw [Icc_prod_eq]
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    lift x to I using hx
    lift y to I using hy
    change Set.IccExtend zero_le_one (liftedHomotopy.extend (x : ℝ)) (y : ℝ) =
      liftHomFun (x : ℝ) (y : ℝ)
    rw [Set.IccExtend_of_mem zero_le_one (liftedHomotopy.extend x) y.2]
    rw [ContinuousMap.Homotopy.extend_apply_coe]
    rfl
  refine .congr ?_ hEq
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i <;> simp [liftHomFun, theta] <;> fun_prop

lemma liftedHomotopy_side_curveIntegral_eq (F : V3 → V3) :
    (∫ᶜ x in liftedHomotopy.evalAt 1, oneForm F x) =
      (∫ᶜ x in liftedHomotopy.evalAt 0, oneForm F x) := by
  have hext : (liftedHomotopy.evalAt 1).extend = (liftedHomotopy.evalAt 0).extend := by
    ext r i
    change (Set.IccExtend zero_le_one (liftedHomotopy.evalAt 1) r) i =
      (Set.IccExtend zero_le_one (liftedHomotopy.evalAt 0) r) i
    rw [Set.IccExtend_apply, Set.IccExtend_apply]
    change liftHomFun (Set.projIcc 0 1 zero_le_one r : ℝ) 1 i =
      liftHomFun (Set.projIcc 0 1 zero_le_one r : ℝ) 0 i
    fin_cases i <;> simp [liftHomFun, theta, Real.cos_two_pi, Real.sin_two_pi]
  rw [curveIntegral_eq_intervalIntegral_deriv, curveIntegral_eq_intervalIntegral_deriv]
  rw [hext]

lemma curveIntegral_oneForm_ellipse_eq_zero
    (curl : (V3 → V3) → V3 → V3)
    (curl_def : ∀ f x, curl f x = ![
      fderiv ℝ f x (e3 1) 2 - fderiv ℝ f x (e3 2) 1,
      fderiv ℝ f x (e3 2) 0 - fderiv ℝ f x (e3 0) 2,
      fderiv ℝ f x (e3 0) 1 - fderiv ℝ f x (e3 1) 0])
    (F : V3 → V3)
    (hF : ContDiffOn ℝ 1 F {v : V3 | v ≠ 0})
    (hcurl : ∀ x, x ≠ 0 → curl F x = 0) :
    (∫ᶜ x in ellipsePath, oneForm F x) = 0 := by
  let tset : Set V3 := Set.range liftedHomotopy
  have hRangeSubset : tset ⊆ {v : V3 | v ≠ 0} := by
    intro x hx
    exact liftedHomotopy_range_ne_zero hx
  have hp := liftedHomotopy.curveIntegral_add_curveIntegral_eq_of_hasFDerivWithinAt
    (t := tset) (ω := oneForm F) (dω := fun x => fderiv ℝ (oneForm F) x)
    (by
      intro a _ b _
      exact Set.mem_range_self (a, b))
    (by
      intro x hx
      have hx0 : x ≠ (0 : V3) := hRangeSubset hx
      have hdiffF : DifferentiableAt ℝ F x :=
        differentiableAt_of_contDiffOn_ne_zero hF hx0
      have hdiffω : DifferentiableAt ℝ (oneForm F) x := by
        change DifferentiableAt ℝ (coeffToForm ∘ F) x
        exact coeffToForm.differentiableAt.comp x hdiffF
      exact hdiffω.hasFDerivAt.hasFDerivWithinAt)
    (by
      rw [(isCompact_range <| map_continuous liftedHomotopy).isClosed.closure_eq]
      exact coeffToForm.continuous.comp_continuousOn (hF.continuousOn.mono hRangeSubset))
    (by
      intro x hx u _ v _
      have hx0 : x ≠ (0 : V3) := hRangeSubset hx
      have hdiffF : DifferentiableAt ℝ F x :=
        differentiableAt_of_contDiffOn_ne_zero hF hx0
      exact curl_zero_symm curl curl_def F hdiffF (hcurl x hx0) u v)
    liftedHomotopy_contDiffOn
  have hside := liftedHomotopy_side_curveIntegral_eq F
  have hrefl : (∫ᶜ x in Path.refl topPoint, oneForm F x) = 0 := by simp
  linarith

end Putnam1987A5

open Putnam1987A5

abbrev putnam_1987_a5_solution : Prop := False
-- False
/--
Let $\vec{G}(x,y)=\left(\frac{-y}{x^2+4y^2},\frac{x}{x^2+4y^2},0\right)$. Prove or disprove that there is a vector-valued function $\vec{F}(x,y,z)=(M(x,y,z),N(x,y,z),P(x,y,z))$ with the following properties:
\begin{enumerate}
\item[(i)] $M$, $N$, $P$ have continuous partial derivatives for all $(x,y,z) \neq (0,0,0)$;
\item[(ii)] $\text{Curl}\,\vec{F}=\vec{0}$ for all $(x,y,z) \neq (0,0,0)$;
\item[(iii)] $\vec{F}(x,y,0)=\vec{G}(x,y)$.
\end{enumerate}
-/
theorem putnam_1987_a5
    (curl : ((Fin 3 → ℝ) → (Fin 3 → ℝ)) → ((Fin 3 → ℝ) → (Fin 3 → ℝ)))
    (curl_def : ∀ f x, curl f x = ![
      fderiv ℝ f x (Pi.single 1 1) 2 - fderiv ℝ f x (Pi.single 2 1) 1,
      fderiv ℝ f x (Pi.single 2 1) 0 - fderiv ℝ f x (Pi.single 0 1) 2,
      fderiv ℝ f x (Pi.single 0 1) 1 - fderiv ℝ f x (Pi.single 1 1) 0])
    (G : (Fin 2 → ℝ) → (Fin 3 → ℝ))
    (G_def : ∀ x y, G ![x, y] = ![(-y / (x ^ 2 + 4 * y ^ 2)), (x / (x ^ 2 + 4 * y ^ 2)), 0]) :
    (∃ F : (Fin 3 → ℝ) → (Fin 3 → ℝ),
      ContDiffOn ℝ 1 F {v | v ≠ ![0,0,0]} ∧
      (∀ x, x ≠ 0 → curl F x = 0) ∧
      ∀ x y, F ![x, y, 0] = G ![x, y]) ↔ putnam_1987_a5_solution := by
  constructor
  · rintro ⟨F, hF, hcurl, hFG⟩
    have curl_def' : ∀ f x, curl f x = ![
        fderiv ℝ f x (e3 1) 2 - fderiv ℝ f x (e3 2) 1,
        fderiv ℝ f x (e3 2) 0 - fderiv ℝ f x (e3 0) 2,
        fderiv ℝ f x (e3 0) 1 - fderiv ℝ f x (e3 1) 0] := by
      intro f x
      simpa [e3] using curl_def f x
    have hF0 : ContDiffOn ℝ 1 F {v : V3 | v ≠ 0} := by
      simpa [origin3_eq_zero] using hF
    have hzero := curveIntegral_oneForm_ellipse_eq_zero curl curl_def' F hF0 hcurl
    have hpi := curveIntegral_oneForm_ellipse_eq_pi F G G_def hFG
    have hpi0 : Real.pi = 0 := by linarith
    exact Real.pi_ne_zero hpi0
  · intro h
    exact False.elim h
