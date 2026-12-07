import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.Defs
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Germ
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.LinAlg

/-!
# Calculus in the algebra of smooth functions on an open set of `ℝ × E`

`U ⊆ ℝ × E` is open (time × chart coordinates); `LocAlg.smoothAlg U` is the algebra of smooth
functions on `U` and `LocAlg.dDer hU v` the partial derivative in direction `v`
(from `Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Germ`).

* `evAt U p`: evaluation at `p ∈ U`, an algebra homomorphism.
* The time derivative along `s ↦ (s, y)` is `dDer hU (1, 0)`.
* At a spatial local minimum (maximum) of a time slice: the spatial gradient vanishes, the spatial
  Hessian is positive (negative) semidefinite, and the Laplacian `lap` with respect to a positive
  definite inverse metric is `≥ 0` (`≤ 0`).
* `exists_quadratic_elem`: a time-independent element with prescribed value, first and second
  spatial derivatives at a point.
* `rpowElem`: real powers of a positive element, with their derivative.
-/

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__ricci_pinching

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime LocAlg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (ℝ × E)}

/-- Evaluation at a point of `U`. -/
noncomputable def evAt (U : Set (ℝ × E)) (p : U) : smoothAlg U →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ : U => ℝ) p).comp (smoothAlg U).val

theorem evAt_apply (p : U) (h : smoothAlg U) : evAt U p h = (h : U → ℝ) p := rfl

/-- Elements of `smoothAlg U` are continuous on `U` (through their extension by zero). -/
theorem continuousOn_extU (h : smoothAlg U) : ContinuousOn (extU U (h : U → ℝ)) U :=
  (mem_smoothAlg.1 h.2).continuousOn

theorem extU_apply_mem (h : smoothAlg U) {q : ℝ × E} (hq : q ∈ U) :
    extU U (h : U → ℝ) q = (h : U → ℝ) ⟨q, hq⟩ :=
  extU_coe (h : U → ℝ) ⟨q, hq⟩

/-- A partial derivative at a point is the derivative of the extension by zero. -/
theorem evAt_dDer_eq_fderiv (hU : IsOpen U) (v : ℝ × E) (h : smoothAlg U) (q : U) :
    evAt U q (dDer hU v h) = fderiv ℝ (extU U (h : U → ℝ)) q v := rfl

/-- The time derivative. -/
theorem hasDerivAt_time_evAt (hU : IsOpen U) (h : smoothAlg U) {t : ℝ} {y : E}
    (hp : (t, y) ∈ U) :
    HasDerivAt (fun s => extU U (h : U → ℝ) (s, y))
      (evAt U ⟨(t, y), hp⟩ (dDer hU ((1 : ℝ), (0 : E)) h)) t := by
  have hd : DifferentiableAt ℝ (extU U (h : U → ℝ)) (t, y) := smooth_differentiableAt hU h.2 hp
  have hι : HasDerivAt (fun s : ℝ => ((s, y) : ℝ × E)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  exact hd.hasFDerivAt.comp_hasDerivAt t hι

private lemma fderiv_slice (hU : IsOpen U) (h : smoothAlg U) {t : ℝ} {y : E}
    (hp : (t, y) ∈ U) (w : E) :
    fderiv ℝ (fun y' => extU U (h : U → ℝ) (t, y')) y w =
      evAt U ⟨(t, y), hp⟩ (dDer hU ((0 : ℝ), w) h) := by
  have hd : DifferentiableAt ℝ (extU U (h : U → ℝ)) (t, y) := smooth_differentiableAt hU h.2 hp
  have h2 : HasFDerivAt (fun y' => extU U (h : U → ℝ) (t, y'))
      ((fderiv ℝ (extU U (h : U → ℝ)) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
    hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
  rw [h2.fderiv, evAt_dDer_eq_fderiv]
  rfl

theorem evAt_dDer_eq_zero_of_isLocalMin (hU : IsOpen U) (h : smoothAlg U) {t : ℝ} {y : E}
    (hp : (t, y) ∈ U) (hmin : IsLocalMin (fun y' => extU U (h : U → ℝ) (t, y')) y) (w : E) :
    evAt U ⟨(t, y), hp⟩ (dDer hU ((0 : ℝ), w) h) = 0 := by
  rw [← fderiv_slice hU h hp w, hmin.fderiv_eq_zero]
  rfl

theorem evAt_dDer_eq_zero_of_isLocalMax (hU : IsOpen U) (h : smoothAlg U) {t : ℝ} {y : E}
    (hp : (t, y) ∈ U) (hmax : IsLocalMax (fun y' => extU U (h : U → ℝ) (t, y')) y) (w : E) :
    evAt U ⟨(t, y), hp⟩ (dDer hU ((0 : ℝ), w) h) = 0 := by
  rw [← fderiv_slice hU h hp w, hmax.fderiv_eq_zero]
  rfl

/-- Second partial derivatives at a point are second derivatives of the extension by zero. -/
theorem evAt_dDer_dDer_eq_fderiv (hU : IsOpen U) (v w : ℝ × E) (h : smoothAlg U) (q : U) :
    evAt U q (dDer hU v (dDer hU w h)) = fderiv ℝ (fderiv ℝ (extU U (h : U → ℝ))) q v w := by
  have hq : (q : ℝ × E) ∈ U := q.2
  have key : extU U (dU U w (h : U → ℝ)) =ᶠ[𝓝 (q : ℝ × E)]
      fun y => fderiv ℝ (extU U (h : U → ℝ)) y w := by
    filter_upwards [hU.mem_nhds hq] with y hy
    simp [extU, hy, dU]
  have hF : ContDiffAt ℝ ∞ (extU U (h : U → ℝ)) q :=
    (mem_smoothAlg.1 h.2).contDiffAt (hU.mem_nhds hq)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (extU U (h : U → ℝ))) q :=
    (hF.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
  have hc : HasFDerivAt (fun y => fderiv ℝ (extU U (h : U → ℝ)) y w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ (extU U (h : U → ℝ))) q)) q :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (q : ℝ × E) hdiff.hasFDerivAt
  show fderiv ℝ (extU U (dU U w (h : U → ℝ))) q v = _
  rw [key.fderiv_eq, hc.fderiv]
  rfl

/-- Second derivative test along a line (adapted from `hessian_nonneg_aux` of O039). -/
private lemma hess_nonneg_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → ℝ} {V : Set X} (hV : IsOpen V) (hF : ContDiffOn ℝ ∞ F V) {x : X} (hx : x ∈ V)
    (v : X) (hmin : IsLocalMin (fun s : ℝ => F (x + s • v)) 0) :
    0 ≤ fderiv ℝ (fderiv ℝ F) x v v := by
  have hφd : ∀ z ∈ V, DifferentiableAt ℝ F z := fun z hz =>
    (hF.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
  have hφ2 : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((hF.contDiffAt (hV.mem_nhds hx)).fderiv_right (m := ∞)
      (le_of_eq ENat.coe_top_add_one)).differentiableAt (by simp)
  have hγ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have h0V : x + (0 : ℝ) • v ∈ V := by simpa using hx
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), x + s • v ∈ V := by
    have hc : Continuous (fun s : ℝ => x + s • v) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (hV.mem_nhds h0V)
  have hd1 : deriv (fun s : ℝ => F (x + s • v)) =ᶠ[𝓝 0]
      fun s => fderiv ℝ F (x + s • v) v := by
    filter_upwards [hev] with s hs
    exact ((hφd _ hs).hasFDerivAt.comp_hasDerivAt s (hγ s)).deriv
  have hd2 : HasDerivAt (fun s : ℝ => fderiv ℝ F (x + s • v) v)
      (fderiv ℝ (fderiv ℝ F) x v v) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hφ2.hasFDerivAt (hγ 0) (by simp))
  have hdd : deriv (deriv (fun s : ℝ => F (x + s • v))) 0 = fderiv ℝ (fderiv ℝ F) x v v :=
    hd1.deriv_eq.trans hd2.deriv
  have hcont : ContinuousAt (fun s : ℝ => F (x + s • v)) 0 :=
    ((hφd _ h0V).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hγ 0)).continuousAt
  have hd0 : deriv (fun s : ℝ => F (x + s • v)) 0 = 0 := hmin.deriv_eq_zero
  by_contra hneg
  rw [not_le, ← hdd] at hneg
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hd0 hcont
  have hconst : (fun s : ℝ => F (x + s • v)) =ᶠ[𝓝 0] fun _ => F (x + (0 : ℝ) • v) := by
    filter_upwards [hmin, hmax] with s h1 h2
    exact le_antisymm h2 h1
  have h00 : deriv (deriv (fun s : ℝ => F (x + s • v))) 0 = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  linarith

theorem hess_nonneg_of_isLocalMin_evAt {n : ℕ} (hU : IsOpen U) (b : Fin n → E)
    (h : smoothAlg U) {t : ℝ} {y : E} (hp : (t, y) ∈ U)
    (hmin : IsLocalMin (fun y' => extU U (h : U → ℝ) (t, y')) y) (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j *
      evAt U ⟨(t, y), hp⟩ (dDer hU ((0 : ℝ), b i) (dDer hU ((0 : ℝ), b j) h)) := by
  simp only [evAt_dDer_dDer_eq_fderiv]
  set w : E := ∑ i, c i • b i with hw
  have hmin' : IsLocalMin
      (fun s : ℝ => extU U (h : U → ℝ) ((t, y) + s • ((0 : ℝ), w))) 0 := by
    have h1 : IsLocalMin (fun y' => extU U (h : U → ℝ) (t, y')) (y + (0 : ℝ) • w) := by
      simpa using hmin
    have h2 := IsLocalMin.comp_continuous (g := fun s : ℝ => y + s • w) (b := 0) h1
      (by fun_prop)
    convert h2 using 2 with s
    simp
  have key := hess_nonneg_aux hU (mem_smoothAlg.1 h.2) hp ((0 : ℝ), w) hmin'
  have hw' : ((0 : ℝ), w) = ∑ i, c i • ((0 : ℝ), b i) := by
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, hw]
  rw [hw'] at key
  convert key using 1
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma evAt_lap_of_grad_zero {n : ℕ} (hU : IsOpen U) (b : Fin n → E)
    (G P : Fin n → Fin n → smoothAlg U) (h : smoothAlg U) (q : U)
    (hgrad : ∀ k, evAt U q (dDer hU ((0 : ℝ), b k) h) = 0) :
    evAt U q (lap (fun k => ⇑(dDer hU ((0 : ℝ), b k))) G P h) =
      ∑ i, ∑ j, evAt U q (P i j) *
        evAt U q (dDer hU ((0 : ℝ), b i) (dDer hU ((0 : ℝ), b j) h)) := by
  simp only [lap, map_sum, map_mul, map_sub, hgrad, mul_zero, Finset.sum_const_zero, sub_zero]

/-- At a spatial local minimum the Laplacian is nonnegative. -/
theorem lap_nonneg_of_isLocalMin_evAt {n : ℕ} (hU : IsOpen U) (b : Fin n → E)
    (G P : Fin n → Fin n → smoothAlg U) (h : smoothAlg U) {t : ℝ} {y : E} (hp : (t, y) ∈ U)
    (hmin : IsLocalMin (fun y' => extU U (h : U → ℝ) (t, y')) y)
    (hP : (Matrix.of fun i j => evAt U ⟨(t, y), hp⟩ (P i j)).PosDef) :
    0 ≤ evAt U ⟨(t, y), hp⟩ (lap (fun k => ⇑(dDer hU ((0 : ℝ), b k))) G P h) := by
  rw [evAt_lap_of_grad_zero hU b G P h _
    (fun k => evAt_dDer_eq_zero_of_isLocalMin hU h hp hmin (b k))]
  exact sum_mul_nonneg_of_posDef _ (Matrix.of fun i j =>
    evAt U ⟨(t, y), hp⟩ (dDer hU ((0 : ℝ), b i) (dDer hU ((0 : ℝ), b j) h))) hP
    (fun c => hess_nonneg_of_isLocalMin_evAt hU b h hp hmin c)

private lemma extU_neg {X : Type*} {V : Set X} (h : V → ℝ) : extU V (-h) = -extU V h := by
  funext q; by_cases hq : q ∈ V <;> simp [extU, hq]

/-- At a spatial local maximum the Laplacian is nonpositive. -/
theorem lap_nonpos_of_isLocalMax_evAt {n : ℕ} (hU : IsOpen U) (b : Fin n → E)
    (G P : Fin n → Fin n → smoothAlg U) (h : smoothAlg U) {t : ℝ} {y : E} (hp : (t, y) ∈ U)
    (hmax : IsLocalMax (fun y' => extU U (h : U → ℝ) (t, y')) y)
    (hP : (Matrix.of fun i j => evAt U ⟨(t, y), hp⟩ (P i j)).PosDef) :
    evAt U ⟨(t, y), hp⟩ (lap (fun k => ⇑(dDer hU ((0 : ℝ), b k))) G P h) ≤ 0 := by
  rw [evAt_lap_of_grad_zero hU b G P h _
    (fun k => evAt_dDer_eq_zero_of_isLocalMax hU h hp hmax (b k))]
  have hmin : IsLocalMin (fun y' => extU U ((-h : smoothAlg U) : U → ℝ) (t, y')) y := by
    have h1 := hmax.neg
    convert h1 using 2 with y'
    simp [extU_neg]
  have key := sum_mul_nonneg_of_posDef _ (Matrix.of fun i j =>
    evAt U ⟨(t, y), hp⟩ (dDer hU ((0 : ℝ), b i) (dDer hU ((0 : ℝ), b j) (-h)))) hP
    (fun c => hess_nonneg_of_isLocalMin_evAt hU b (-h) hp hmin c)
  simp only [map_neg, Matrix.of_apply, mul_neg, Finset.sum_neg_distrib] at key
  linarith

/-- The affine function `q ↦ φ q + c` as an element of `smoothAlg U`. -/
private noncomputable def affElem (U : Set (ℝ × E)) (φ : ℝ × E →L[ℝ] ℝ) (c : ℝ) :
    smoothAlg U :=
  ⟨resU U (fun q => φ q + c), resU_mem_of_contDiffOn (φ.contDiff.add contDiff_const).contDiffOn⟩

private lemma evAt_affElem (φ : ℝ × E →L[ℝ] ℝ) (c : ℝ) (q : U) :
    evAt U q (affElem U φ c) = φ q + c := rfl

private lemma dDer_affElem (hU : IsOpen U) (φ : ℝ × E →L[ℝ] ℝ) (c : ℝ) (v : ℝ × E) :
    dDer hU v (affElem U φ c) = algebraMap ℝ (smoothAlg U) (φ v) := by
  apply Subtype.ext
  funext q
  have h1 : extU U (resU U (fun q => φ q + c)) =ᶠ[𝓝 (q : ℝ × E)] (fun q => φ q + c) :=
    (extU_resU _).eventuallyEq_of_mem (hU.mem_nhds q.2)
  show fderiv ℝ (extU U (resU U (fun q => φ q + c))) q v = φ v
  rw [h1.fderiv_eq, fderiv_add_const, ContinuousLinearMap.fderiv]

/-- A time-independent element with prescribed value and first and second spatial derivatives
at a point. -/
theorem exists_quadratic_elem {n : ℕ} (hU : IsOpen U) (b : Module.Basis (Fin n) ℝ E) (p : U)
    (c0 : ℝ) (c1 : Fin n → ℝ) (c2 : Fin n → Fin n → ℝ) (hc2 : ∀ k l, c2 k l = c2 l k) :
    ∃ V : smoothAlg U, evAt U p V = c0 ∧ dDer hU ((1 : ℝ), (0 : E)) V = 0 ∧
      (∀ k, evAt U p (dDer hU ((0 : ℝ), b k) V) = c1 k) ∧
      (∀ k l, evAt U p (dDer hU ((0 : ℝ), b k) (dDer hU ((0 : ℝ), b l) V)) = c2 k l) := by
  -- the coordinate functionals `(t, y) ↦ b.repr y k`
  let ℓ : Fin n → (ℝ × E →L[ℝ] ℝ) := fun k =>
    ((ContinuousLinearMap.proj k).comp (b.equivFunL : E →L[ℝ] Fin n → ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ E)
  have hℓ : ∀ k (v : ℝ × E), ℓ k v = b.repr v.2 k := fun k v => rfl
  have hℓt : ∀ k, ℓ k ((1 : ℝ), (0 : E)) = 0 := fun k => by
    rw [hℓ, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hℓs : ∀ k m, ℓ k ((0 : ℝ), b m) = if m = k then 1 else 0 := fun k m => by
    rw [hℓ, b.repr_self, Finsupp.single_apply]
  -- the coordinates centred at `p`
  let L : Fin n → smoothAlg U := fun k => affElem U (ℓ k) (-(ℓ k p))
  have hLp : ∀ k, evAt U p (L k) = 0 := fun k => by
    rw [evAt_affElem]; ring
  have hdL : ∀ k v, dDer hU v (L k) = algebraMap ℝ (smoothAlg U) (ℓ k v) :=
    fun k v => dDer_affElem hU _ _ v
  -- evaluation and derivation rules, specialised (for speed)
  have eA : ∀ a b : smoothAlg U, evAt U p (a + b) = evAt U p a + evAt U p b := map_add _
  have eM : ∀ a b : smoothAlg U, evAt U p (a * b) = evAt U p a * evAt U p b := map_mul _
  have eS : ∀ (c : ℝ) (a : smoothAlg U), evAt U p (c • a) = c * evAt U p a := fun c a => by
    rw [map_smul, smul_eq_mul]
  have eSum : ∀ f : Fin n → smoothAlg U, evAt U p (∑ k, f k) = ∑ k, evAt U p (f k) :=
    fun f => map_sum _ f _
  have eAlg : ∀ r : ℝ, evAt U p (algebraMap ℝ (smoothAlg U) r) = r := AlgHom.commutes _
  have dA : ∀ v (a b : smoothAlg U), dDer hU v (a + b) = dDer hU v a + dDer hU v b :=
    fun v a b => Derivation.map_add _ a b
  have dM : ∀ v (a b : smoothAlg U), dDer hU v (a * b) = a * dDer hU v b + b * dDer hU v a :=
    fun v a b => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have dS : ∀ v (c : ℝ) (a : smoothAlg U), dDer hU v (c • a) = c • dDer hU v a :=
    fun v c a => Derivation.map_smul _ c a
  have dSum : ∀ v (f : Fin n → smoothAlg U), dDer hU v (∑ k, f k) = ∑ k, dDer hU v (f k) :=
    fun v f => map_sum _ f _
  have dAlg : ∀ v (r : ℝ), dDer hU v (algebraMap ℝ (smoothAlg U) r) = 0 :=
    fun v r => Derivation.map_algebraMap _ r
  have alg0 : algebraMap ℝ (smoothAlg U) 0 = 0 := map_zero _
  refine ⟨algebraMap ℝ _ c0 + ∑ k, c1 k • L k + (1 / 2 : ℝ) • ∑ k, ∑ l, c2 k l • (L k * L l),
    ?_, ?_, ?_, ?_⟩
  · simp only [eA, eS, eSum, eM, eAlg, hLp, mul_zero, Finset.sum_const_zero, add_zero]
  · simp only [dA, dS, dSum, dM, dAlg, hdL, hℓt, alg0, mul_zero, smul_zero, add_zero,
      Finset.sum_const_zero]
  · intro m
    simp only [dA, dS, dSum, dM, dAlg, hdL, hℓs, eA, eS, eSum, eM, eAlg, hLp, mul_zero,
      add_zero, zero_add, Finset.sum_const_zero, mul_ite, mul_one, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ite_self]
  · intro m m'
    simp only [dA, dS, dSum, dM, dAlg, hdL, hℓs, smul_zero, mul_zero, zero_add,
      Finset.sum_const_zero, eA, eS, eSum, eM, eAlg, mul_ite, mul_one, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_add_distrib, mul_add]
    rw [hc2 m' m]
    ring

/-- Real powers of a positive element. -/
theorem rpow_mem_smoothAlg (hU : IsOpen U) (h : smoothAlg U)
    (hpos : ∀ q : U, 0 < (h : U → ℝ) q) (γ : ℝ) :
    (fun q => (h : U → ℝ) q ^ γ) ∈ smoothAlg U := by
  have h1 : ContDiffOn ℝ ∞ (fun q => extU U (h : U → ℝ) q ^ γ) U :=
    (mem_smoothAlg.1 h.2).rpow_const_of_ne (fun q hq => by
      rw [extU_apply_mem h hq]; exact (hpos ⟨q, hq⟩).ne')
  refine fun q hq => ((h1.contDiffAt (hU.mem_nhds hq)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hU.mem_nhds hq] with x hx
  simp [extU, hx]

/-- The element `h ^ γ` of `smoothAlg U`, for `h > 0`. -/
noncomputable def rpowElem (hU : IsOpen U) (h : smoothAlg U) (hpos : ∀ q : U, 0 < (h : U → ℝ) q)
    (γ : ℝ) : smoothAlg U :=
  ⟨fun q => (h : U → ℝ) q ^ γ, rpow_mem_smoothAlg hU h hpos γ⟩

theorem rpowElem_apply (hU : IsOpen U) (h : smoothAlg U) (hpos : ∀ q : U, 0 < (h : U → ℝ) q)
    (γ : ℝ) (q : U) : (rpowElem hU h hpos γ : U → ℝ) q = (h : U → ℝ) q ^ γ := rfl

theorem rpowElem_neg_one_mul (hU : IsOpen U) (h : smoothAlg U)
    (hpos : ∀ q : U, 0 < (h : U → ℝ) q) : rpowElem hU h hpos (-1) * h = 1 := by
  apply Subtype.ext
  funext q
  show (h : U → ℝ) q ^ (-1 : ℝ) * (h : U → ℝ) q = 1
  rw [Real.rpow_neg_one, inv_mul_cancel₀ (hpos q).ne']

theorem dDer_rpowElem (hU : IsOpen U) (h : smoothAlg U) (hpos : ∀ q : U, 0 < (h : U → ℝ) q)
    (γ : ℝ) (v : ℝ × E) :
    dDer hU v (rpowElem hU h hpos γ) =
      γ • (rpowElem hU h hpos γ * rpowElem hU h hpos (-1) * dDer hU v h) := by
  apply Subtype.ext
  funext q
  have hq : (q : ℝ × E) ∈ U := q.2
  have h1 : extU U (fun q => (h : U → ℝ) q ^ γ) =ᶠ[𝓝 (q : ℝ × E)]
      fun x => extU U (h : U → ℝ) x ^ γ := by
    filter_upwards [hU.mem_nhds hq] with x hx
    simp [extU, hx]
  have hd : HasFDerivAt (extU U (h : U → ℝ)) (fderiv ℝ (extU U (h : U → ℝ)) q) q :=
    (smooth_differentiableAt hU h.2 hq).hasFDerivAt
  have hne : extU U (h : U → ℝ) q ≠ 0 := by rw [extU_coe]; exact (hpos q).ne'
  have h2 := hd.rpow_const (p := γ) (Or.inl hne)
  show fderiv ℝ (extU U (fun q => (h : U → ℝ) q ^ γ)) q v =
    γ * ((h : U → ℝ) q ^ γ * (h : U → ℝ) q ^ (-1 : ℝ) * fderiv ℝ (extU U (h : U → ℝ)) q v)
  rw [h1.fderiv_eq, h2.fderiv]
  simp only [smul_apply, smul_eq_mul, extU_coe]
  rw [Real.rpow_sub_one (hpos q).ne', Real.rpow_neg_one]
  ring

end Submission.Obl.SphereFlow__ThreeD__ricci_pinching
