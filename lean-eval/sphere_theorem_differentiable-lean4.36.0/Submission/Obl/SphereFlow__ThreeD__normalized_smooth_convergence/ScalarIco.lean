import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Glue

/-!
# Scalar curvature of a Ricci flow on `[0, T)`: continuity and evolution at spatial extrema
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

/-! ### Calculus on `D × U` for a time set `D` -/

section CalcD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma dwa_of_contDiffOn {s : Set (ℝ × E)} {f : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f s) {p : ℝ × E} (hp : p ∈ s) : DifferentiableWithinAt ℝ f s p :=
  hf.differentiableOn (by simp) p hp

private lemma cdD_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {f g : X → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (f + g) s := hf.add hg

private lemma cdD_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {f g : X → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (f - g) s := hf.sub hg

private lemma cdD_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    (c : ℝ) {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (c • f) s := hf.const_smul c

theorem pd_space_eq_D {D : Set ℝ} {U : Set E} (hU : IsOpen U) {f : ℝ × E → ℝ} {t : ℝ} {y : E}
    (ht : t ∈ D) (hy : y ∈ U) (hf : DifferentiableWithinAt ℝ f (D ×ˢ U) (t, y)) (w : E) :
    pd (D ×ˢ U) ((0 : ℝ), w) f (t, y) = fderiv ℝ (fun y' => f (t, y')) y w := by
  have hι : HasFDerivAt (fun y' : E => ((t, y') : ℝ × E)) (ContinuousLinearMap.inr ℝ ℝ E) y :=
    hasFDerivAt_prodMk_right t y
  have hmaps : MapsTo (fun y' : E => ((t, y') : ℝ × E)) U (D ×ˢ U) :=
    fun y' hy' => ⟨ht, hy'⟩
  have h := hf.hasFDerivWithinAt.comp y hι.hasFDerivWithinAt hmaps
  have h2 : HasFDerivAt (fun y' => f (t, y'))
      ((fderivWithin ℝ f (D ×ˢ U) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
    h.hasFDerivAt (hU.mem_nhds hy)
  rw [h2.fderiv]
  rfl

theorem pd_time_hasDerivWithinAt_D {D : Set ℝ} {U : Set E} {f : ℝ × E → ℝ} {t : ℝ} {y : E}
    (hy : y ∈ U) (hf : DifferentiableWithinAt ℝ f (D ×ˢ U) (t, y)) :
    HasDerivWithinAt (fun t' => f (t', y)) (pd (D ×ˢ U) ((1 : ℝ), (0 : E)) f (t, y)) D t := by
  have hι : HasDerivWithinAt (fun t' : ℝ => ((t', y) : ℝ × E)) ((1 : ℝ), (0 : E)) D t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)).hasDerivWithinAt
  have hmaps : MapsTo (fun t' : ℝ => ((t', y) : ℝ × E)) D (D ×ˢ U) :=
    fun t' ht' => ⟨ht', hy⟩
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt t hι hmaps

theorem hasDerivAt_time_D {D : Set ℝ} {U : Set E} {f : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f (D ×ˢ U)) {t : ℝ} (ht : D ∈ 𝓝 t) {y : E} (hy : y ∈ U) :
    HasDerivAt (fun t' => f (t', y)) (pd (D ×ˢ U) ((1 : ℝ), (0 : E)) f (t, y)) t :=
  (pd_time_hasDerivWithinAt_D hy (dwa_of_contDiffOn hf ⟨mem_of_mem_nhds ht, hy⟩)).hasDerivAt ht

/-- The curvature formulas in time slices agree with those built from partial derivatives
within `D ×ˢ U`. -/
theorem riemLow_slice_D {n : ℕ} {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {U : Set E} (hU : IsOpen U)
    (b : Fin n → E) {g : Fin n → Fin n → ℝ × E → ℝ}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) (D ×ˢ U))
    {t : ℝ} (ht : t ∈ D) {y : E} (hy : y ∈ U) (i j k l : Fin n) :
    riemLow (fun k f y => fderiv ℝ f y (b k)) (fun i j y => g i j (t, y))
        (invMat fun i j y => g i j (t, y)) i j k l y =
      riemLow (fun k => pd (D ×ˢ U) ((0 : ℝ), b k)) g (invMat g) i j k l (t, y) := by
  have hs : UniqueDiffOn ℝ (D ×ˢ U) := hD.prod hU.uniqueDiffOn
  have hfirst : ∀ m a c, ∀ y' ∈ U, fderiv ℝ (fun y => g a c (t, y)) y' (b m) =
      pd (D ×ˢ U) ((0 : ℝ), b m) (g a c) (t, y') := by
    intro m a c y' hy'
    rw [pd_space_eq_D hU ht hy' (dwa_of_contDiffOn (hg a c) ⟨ht, hy'⟩)]
  have hK : ∀ a c e, ∀ y' ∈ U,
      chrisK (fun k f y => fderiv ℝ f y (b k)) (fun i j y => g i j (t, y)) a c e y' =
        chrisK (fun k => pd (D ×ˢ U) ((0 : ℝ), b k)) g a c e (t, y') := by
    intro a c e y' hy'
    simp only [chrisK, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, hfirst _ _ _ y' hy']
  have hKs : ∀ a c e,
      ContDiffOn ℝ ∞ (chrisK (fun k => pd (D ×ˢ U) ((0 : ℝ), b k)) g a c e) (D ×ˢ U) := by
    intro a c e
    unfold chrisK
    exact cdD_smul _ (cdD_sub (cdD_add (pd_contDiffOn hs (hg _ _) _)
      (pd_contDiffOn hs (hg _ _) _)) (pd_contDiffOn hs (hg _ _) _))
  have hdK : ∀ m a c e,
      fderiv ℝ (chrisK (fun k f y => fderiv ℝ f y (b k)) (fun i j y => g i j (t, y)) a c e) y
          (b m) =
        pd (D ×ˢ U) ((0 : ℝ), b m)
          (chrisK (fun k => pd (D ×ˢ U) ((0 : ℝ), b k)) g a c e) (t, y) := by
    intro m a c e
    rw [pd_space_eq_D hU ht hy (dwa_of_contDiffOn (hKs a c e) ⟨ht, hy⟩)]
    congr 1
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hU.mem_nhds hy] with y' hy'
    exact hK a c e y' hy'
  have hP : ∀ a c, invMat (fun i j y => g i j (t, y)) a c y = invMat g a c (t, y) :=
    fun _ _ => rfl
  simp only [riemLow, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, hdK,
    hK _ _ _ y hy, hP]

theorem pd_eq_zero_of_isLocalExtr_D {D : Set ℝ} {U : Set E} (hU : IsOpen U) {f : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f (D ×ˢ U)) {t : ℝ} (ht : t ∈ D) {y : E} (hy : y ∈ U)
    (hext : IsLocalExtr (fun y' => f (t, y')) y) (w : E) :
    pd (D ×ˢ U) ((0 : ℝ), w) f (t, y) = 0 := by
  rw [pd_space_eq_D hU ht hy (dwa_of_contDiffOn hf ⟨ht, hy⟩) w, hext.fderiv_eq_zero]
  rfl

private lemma hess_aux_min {φ : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ ∞ φ U) {y : E} (hy : y ∈ U) (hmin : IsLocalMin φ y) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ φ) y v v := by
  have hφd : ∀ z ∈ U, DifferentiableAt ℝ φ z := fun z hz =>
    (hφ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hφ2 : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    ((hφ.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := ∞)
      (le_of_eq ENat.coe_top_add_one)).differentiableAt (by simp)
  have hγ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => y + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add y
  have h0U : y + (0 : ℝ) • v ∈ U := by simpa using hy
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), y + s • v ∈ U := by
    have hc : Continuous (fun s : ℝ => y + s • v) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (hU.mem_nhds h0U)
  have hd1 : deriv (fun s : ℝ => φ (y + s • v)) =ᶠ[𝓝 0]
      fun s => fderiv ℝ φ (y + s • v) v := by
    filter_upwards [hev] with s hs
    exact ((hφd _ hs).hasFDerivAt.comp_hasDerivAt s (hγ s)).deriv
  have hd2 : HasDerivAt (fun s : ℝ => fderiv ℝ φ (y + s • v) v)
      (fderiv ℝ (fderiv ℝ φ) y v v) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hφ2.hasFDerivAt (hγ 0) (by simp))
  have hdd : deriv (deriv (fun s : ℝ => φ (y + s • v))) 0 = fderiv ℝ (fderiv ℝ φ) y v v :=
    hd1.deriv_eq.trans hd2.deriv
  have hcont : ContinuousAt (fun s : ℝ => φ (y + s • v)) 0 :=
    ((hφd _ h0U).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hγ 0)).continuousAt
  have hmin' : IsLocalMin (fun s : ℝ => φ (y + s • v)) 0 := by
    have : IsLocalMin φ (y + (0 : ℝ) • v) := by simpa using hmin
    exact IsLocalMin.comp_continuous (g := fun s : ℝ => y + s • v) (b := 0) this (by fun_prop)
  have hd0 : deriv (fun s : ℝ => φ (y + s • v)) 0 = 0 := hmin'.deriv_eq_zero
  by_contra hneg
  rw [not_le, ← hdd] at hneg
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hd0 hcont
  have hconst : (fun s : ℝ => φ (y + s • v)) =ᶠ[𝓝 0] fun _ => φ (y + (0 : ℝ) • v) := by
    filter_upwards [hmin', hmax] with s h1 h2
    exact le_antisymm h2 h1
  have h00 : deriv (deriv (fun s : ℝ => φ (y + s • v))) 0 = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  linarith

private lemma hess_aux_max {φ : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ ∞ φ U) {y : E} (hy : y ∈ U) (hmax : IsLocalMax φ y) (v : E) :
    fderiv ℝ (fderiv ℝ φ) y v v ≤ 0 := by
  have h := hess_aux_min hU hφ.neg hy hmax.neg v
  have e1 : fderiv ℝ (fun z => -φ z) = fun z => -fderiv ℝ φ z :=
    funext fun z => fderiv_fun_neg
  rw [e1, fderiv_fun_neg] at h
  simpa using h

/-- The Hessian quadratic form built from partial derivatives within `D ×ˢ U` is the second
derivative of the time slice. -/
theorem pd_hess_eq_D {n : ℕ} {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {U : Set E} (hU : IsOpen U)
    (b : Fin n → E) {f : ℝ × E → ℝ} (hf : ContDiffOn ℝ ∞ f (D ×ˢ U)) {t : ℝ} (ht : t ∈ D)
    {y : E} (hy : y ∈ U) (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j *
      pd (D ×ˢ U) ((0 : ℝ), b i) (pd (D ×ˢ U) ((0 : ℝ), b j) f) (t, y) =
      fderiv ℝ (fderiv ℝ (fun y' => f (t, y'))) y (∑ i, c i • b i) (∑ i, c i • b i) := by
  have hs : UniqueDiffOn ℝ (D ×ˢ U) := hD.prod hU.uniqueDiffOn
  have hφ : ContDiffOn ℝ ∞ (fun y' => f (t, y')) U :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y' hy' => ⟨ht, hy'⟩)
  have h1 : ∀ w, ∀ y' ∈ U,
      pd (D ×ˢ U) ((0 : ℝ), w) f (t, y') = fderiv ℝ (fun y' => f (t, y')) y' w :=
    fun w y' hy' => pd_space_eq_D hU ht hy' (dwa_of_contDiffOn hf ⟨ht, hy'⟩) w
  have hφ2 : DifferentiableAt ℝ (fderiv ℝ (fun y' => f (t, y'))) y :=
    ((hφ.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := ∞)
      (le_of_eq ENat.coe_top_add_one)).differentiableAt (by simp)
  have h2 : ∀ i j, pd (D ×ˢ U) ((0 : ℝ), b i) (pd (D ×ˢ U) ((0 : ℝ), b j) f) (t, y) =
      fderiv ℝ (fderiv ℝ (fun y' => f (t, y'))) y (b i) (b j) := by
    intro i j
    rw [pd_space_eq_D hU ht hy (dwa_of_contDiffOn (pd_contDiffOn hs hf _) ⟨ht, hy⟩)]
    have heq : (fun y' => pd (D ×ˢ U) ((0 : ℝ), b j) f (t, y')) =ᶠ[𝓝 y]
        fun y' => fderiv ℝ (fun y' => f (t, y')) y' (b j) := by
      filter_upwards [hU.mem_nhds hy] with y' hy'
      exact h1 _ y' hy'
    rw [heq.fderiv_eq]
    have hc : HasFDerivAt (fun y' => fderiv ℝ (fun y' => f (t, y')) y' (b j))
        ((ContinuousLinearMap.apply ℝ ℝ (b j)).comp
          (fderiv ℝ (fderiv ℝ (fun y' => f (t, y'))) y)) y :=
      (ContinuousLinearMap.apply ℝ ℝ (b j)).hasFDerivAt.comp y hφ2.hasFDerivAt
    rw [hc.fderiv]
    rfl
  simp only [h2]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem hessian_nonneg_of_isLocalMin_D {n : ℕ} {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {U : Set E}
    (hU : IsOpen U) (b : Fin n → E) {f : ℝ × E → ℝ} (hf : ContDiffOn ℝ ∞ f (D ×ˢ U)) {t : ℝ}
    (ht : t ∈ D) {y : E} (hy : y ∈ U) (hmin : IsLocalMin (fun y' => f (t, y')) y)
    (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j *
      pd (D ×ˢ U) ((0 : ℝ), b i) (pd (D ×ˢ U) ((0 : ℝ), b j) f) (t, y) := by
  have hφ : ContDiffOn ℝ ∞ (fun y' => f (t, y')) U :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y' hy' => ⟨ht, hy'⟩)
  rw [pd_hess_eq_D hD hU b hf ht hy c]
  exact hess_aux_min hU hφ hy hmin _

theorem hessian_nonpos_of_isLocalMax_D {n : ℕ} {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {U : Set E}
    (hU : IsOpen U) (b : Fin n → E) {f : ℝ × E → ℝ} (hf : ContDiffOn ℝ ∞ f (D ×ˢ U)) {t : ℝ}
    (ht : t ∈ D) {y : E} (hy : y ∈ U) (hmax : IsLocalMax (fun y' => f (t, y')) y)
    (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j *
      pd (D ×ˢ U) ((0 : ℝ), b i) (pd (D ×ˢ U) ((0 : ℝ), b j) f) (t, y) ≤ 0 := by
  have hφ : ContDiffOn ℝ ∞ (fun y' => f (t, y')) U :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y' hy' => ⟨ht, hy'⟩)
  rw [pd_hess_eq_D hD hU b hf ht hy c]
  exact hess_aux_max hU hφ hy hmax _

end CalcD

/-! ### Linear algebra -/

section LinAlgIco

/-- The 4-fold sum reordering `(a, c, i, j) ↦ (i, j, a, c)`. -/
private lemma sum4_comm {n : ℕ} (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ c, ∑ i, ∑ j, F i j a c = ∑ i, ∑ j, ∑ a, ∑ c, F i j a c := by
  calc ∑ a, ∑ c, ∑ i, ∑ j, F i j a c = ∑ a, ∑ i, ∑ c, ∑ j, F i j a c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ c, F i j a c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ c, F i j a c := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ a, ∑ c, F i j a c := Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- The trace of a positive definite matrix against a matrix with nonpositive quadratic form. -/
theorem sum_mul_nonpos_of_posDef {n : ℕ} (P H : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (hH : ∀ c : Fin n → ℝ, ∑ i, ∑ j, c i * c j * H i j ≤ 0) :
    ∑ i, ∑ j, P i j * H i j ≤ 0 := by
  have h := sum_mul_nonneg_of_posDef P (-H) hP (fun c => by
    have := hH c
    simp only [Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
    linarith)
  simp only [Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib] at h
  linarith

/-- `|A|²_G ≤ λ tr_G A` for `0 < A ≤ λ G` (`G` positive definite). -/
theorem ricSq_le_mul_scal_matrix {n : ℕ} (G A : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)
    (hA : A.PosDef) (lam : ℝ)
    (hle : ∀ c : Fin n → ℝ, ∑ i, ∑ j, c i * c j * A i j ≤ lam * ∑ i, ∑ j, c i * c j * G i j) :
    ∑ i, ∑ j, ∑ a, ∑ c, G⁻¹ i a * G⁻¹ j c * A i j * A a c ≤
      lam * ∑ j, ∑ k, G⁻¹ j k * A j k := by
  set P := G⁻¹ with hPdef
  have hGP : G * P = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
  have hPs : ∀ a c, P a c = P c a := fun a c => by
    have := hG.inv.isHermitian.apply c a
    simpa using this
  have hGPe : ∀ a j, ∑ c, G a c * P j c = if a = j then 1 else 0 := fun a j => by
    have := congrFun (congrFun hGP a) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun c _ => by rw [hPs j c]
  set W : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => ∑ a, ∑ c, P i a * (lam * G a c - A a c) * P j c with hW
  have hWq : ∀ d : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, d i * d j * W i j := by
    intro d
    have h1 : ∀ a c, (∑ i, d i * P i a) * (∑ j, d j * P j c) * (lam * G a c - A a c) =
        ∑ i, ∑ j, d i * d j * (P i a * (lam * G a c - A a c) * P j c) := by
      intro a c
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∀ i j, d i * d j * W i j =
        ∑ a, ∑ c, d i * d j * (P i a * (lam * G a c - A a c) * P j c) := by
      intro i j
      simp only [hW, Matrix.of_apply, Finset.mul_sum]
    have key : ∑ i, ∑ j, d i * d j * W i j = ∑ a, ∑ c,
        (∑ i, d i * P i a) * (∑ j, d j * P j c) * (lam * G a c - A a c) := by
      simp only [h1, h2]
      exact (sum4_comm _).symm
    have e : ∑ a, ∑ c, (∑ i, d i * P i a) * (∑ j, d j * P j c) * (lam * G a c - A a c) =
        lam * ∑ a, ∑ c, (∑ i, d i * P i a) * (∑ j, d j * P j c) * G a c -
          ∑ a, ∑ c, (∑ i, d i * P i a) * (∑ j, d j * P j c) * A a c := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
    rw [key, e]
    have := hle (fun a => ∑ i, d i * P i a)
    linarith
  have h := sum_mul_nonneg_of_posDef A W hA hWq
  have hstep : ∀ i j, ∑ a, ∑ c, P i a * (lam * G a c - A a c) * P j c =
      lam * P i j - ∑ a, ∑ c, P i a * A a c * P j c := by
    intro i j
    have h1 : ∀ a, ∑ c, P i a * (lam * G a c - A a c) * P j c =
        lam * P i a * (∑ c, G a c * P j c) - ∑ c, P i a * A a c * P j c := by
      intro a
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    simp only [h1, hGPe, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e1 : ∑ i, ∑ j, A i j * W i j = lam * ∑ j, ∑ k, P j k * A j k -
      ∑ i, ∑ j, ∑ a, ∑ c, P i a * P j c * A i j * A a c := by
    have h3 : ∀ i j, A i j * W i j =
        lam * (P i j * A i j) - ∑ a, ∑ c, P i a * P j c * A i j * A a c := by
      intro i j
      rw [hW, Matrix.of_apply, hstep, mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun a _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
    simp only [h3, Finset.sum_sub_distrib, Finset.mul_sum]
  linarith

end LinAlgIco

/-! ### The flow on `[0, T)` in coordinates -/

section DefsIco

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The domain `[0, T) × target` of the chart at `x₀`. -/
noncomputable def domT (I : ModelWithCorners ℝ E H) (T : ℝ) (x₀ : M) : Set (ℝ × E) :=
  Ico (0 : ℝ) T ×ˢ (extChartAt I x₀).target

/-- The spatial partial derivatives on the domain `[0, T) × target` of the chart at `x₀`. -/
noncomputable def DcoT (I : ModelWithCorners ℝ E H) {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (T : ℝ) (x₀ : M) : Fin n → (ℝ × E → ℝ) → ℝ × E → ℝ :=
  fun k => pd (domT I T x₀) ((0 : ℝ), b k)

end DefsIco

/-- A bilinear map evaluated on two linear combinations of a family. -/
private theorem bilin_sum_smul' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (e : Fin n → E) (F : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (c : Fin n → ℝ) :
    F (∑ i, c i • e i) (∑ j, c j • e j) = ∑ i, ∑ j, c i * c j * F (e i) (e j) := by
  rw [LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul₂, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

section ScalarIco

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I] [T2Space M]
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (T : ℝ)
  (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
  (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
  (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
  (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (Set.prod (Set.Ico 0 T) Set.univ))
  (hcs : ∀ t ∈ Ico 0 T, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞))
  (htor : ∀ t ∈ Ico 0 T, (c t).torsion = 0)
  (hmet : ∀ t ∈ Ico 0 T, @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk (g t)) (c t))
  (hR : ∀ t ∈ Ico 0 T, ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Z x)) →
      ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x)
  (hev : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
    HasDerivWithinAt (fun s => (g s).inner x v v)
      (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)

lemma uniqueDiffOn_domT (x₀ : M) : UniqueDiffOn ℝ (domT I T x₀) :=
  (uniqueDiffOn_Ico 0 T).prod (isOpen_target x₀).uniqueDiffOn

lemma det_ne_zero_domT (x₀ : M) :
    ∀ p ∈ domT I T x₀, (Matrix.of fun i j => gco b g x₀ i j p).det ≠ 0 :=
  fun _ hp => det_ne_zero_of_mem b g x₀ hp.2

include hsm in
lemma gco_contDiffOn_T (x₀ : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (gco b g x₀ i j) (domT I T x₀) :=
  coordMetric_contDiffOn g (Ico 0 T) hsm x₀ (b i) (b j)

include hsm in
lemma ScoT_contDiffOn (x₀ : M) :
    ContDiffOn ℝ ∞ (scal (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀))) (domT I T x₀) :=
  scal_contDiffOn (uniqueDiffOn_domT T x₀) b (gco_contDiffOn_T b T g hsm x₀)
    (det_ne_zero_domT b T g x₀)

include hsm hcs htor hmet hR in
/-- The Ricci form on the coordinate frame is the coordinate Ricci tensor. -/
lemma ricInt_frame_T (x₀ : M) {t : ℝ} (ht : t ∈ Ico 0 T) {q : M}
    (hq : q ∈ (chartAt H x₀).source) (j k : Fin n) :
    ricInt (R t) q (frameMap I x₀ q (b j)) (frameMap I x₀ q (b k)) =
      ricci (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) j k (t, extChartAt I x₀ q) := by
  set e := frameBasis (I := I) b x₀ q hq with he
  have hGs : ∀ v w, bil (E := E) ((g t).inner q) v w = bil (E := E) ((g t).inner q) w v :=
    fun v w => (g t).symm q v w
  have hgram : (Matrix.of fun a c => bil (E := E) ((g t).inner q) (e a) (e c)) =
      Matrix.of fun a c => gco b g x₀ a c (t, extChartAt I x₀ q) := by
    ext a c
    simp only [Matrix.of_apply]
    exact (gco_eq_frame b g x₀ t hq a c).symm
  have hdet : (Matrix.of fun a c => bil (E := E) ((g t).inner q) (e a) (e c)).det ≠ 0 := by
    rw [hgram]; exact (gram_frame_posDef b g x₀ t hq).det_pos.ne'
  have htr := trace_eq_sum_gram e (bil (E := E) ((g t).inner q)) hGs hdet
    (((R t q).flip (e j)).flip (e k))
  have hslice := slice_contMDiff g (Ico 0 T) hsm ht
  rw [ricci_apply_point]
  have hej : e j = frameMap I x₀ q (b j) := by rw [he, frameBasis_apply]
  have hek : e k = frameMap I x₀ q (b k) := by rw [he, frameBasis_apply]
  have hy : extChartAt I x₀ q ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by simpa using hq)
  have key : ricInt (R t) q (e j) (e k) = _ := htr
  rw [hej, hek] at key
  rw [key, hgram]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have hcoord := coord_riemLow (g t) hslice (c t) (hcs t ht) (htor t ht) (hmet t ht) (R t)
    (hR t ht) b x₀ q hq i j k l
  have hei : e i = frameMap I x₀ q (b i) := by rw [he, frameBasis_apply]
  have hel : e l = frameMap I x₀ q (b l) := by rw [he, frameBasis_apply]
  show (g t).inner q (R t q (e i) (frameMap I x₀ q (b j)) (frameMap I x₀ q (b k))) (e l) = _
  rw [hei, hel, hcoord]
  exact riemLow_slice_D (uniqueDiffOn_Ico 0 T) (isOpen_target x₀) b
    (gco_contDiffOn_T b T g hsm x₀) ht hy i j k l

include hsm hcs htor hmet hR in
/-- The scalar curvature in coordinates. -/
lemma Sint_eq_T (x₀ : M) {t : ℝ} (ht : t ∈ Ico 0 T) {q : M} (hq : q ∈ (chartAt H x₀).source) :
    Sint b g R t q =
      scal (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) (t, extChartAt I x₀ q) := by
  set e := frameBasis (I := I) b x₀ q hq with he
  have hGb : (Matrix.of fun i j => bil (E := E) ((g t).inner q) (b i) (b j)).det ≠ 0 :=
    (gram_posDef b (bil (E := E) ((g t).inner q)) (fun v w => (g t).symm q v w)
      (fun v hv => (g t).pos q v hv)).det_pos.ne'
  have h := traceForm_eq_basis b e (bil (E := E) ((g t).inner q)) (ricBil (R t) q) hGb
  have hgram : (Matrix.of fun a c => bil (E := E) ((g t).inner q) (e a) (e c)) =
      Matrix.of fun a c => gco b g x₀ a c (t, extChartAt I x₀ q) := by
    ext a c
    simp only [Matrix.of_apply]
    exact (gco_eq_frame b g x₀ t hq a c).symm
  unfold Sint
  refine h.trans ?_
  rw [scal_apply_point, hgram]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hej : e j = frameMap I x₀ q (b j) := by rw [he, frameBasis_apply]
  have hek : e k = frameMap I x₀ q (b k) := by rw [he, frameBasis_apply]
  rw [ricBil_apply, hej, hek]
  exact ricInt_frame_T b T g c R hsm hcs htor hmet hR x₀ ht hq j k

include hsm hcs htor hmet hR hev in
/-- The Ricci flow equation in coordinates. -/
lemma gco_flow_T (x₀ : M) : ∀ p ∈ domT I T x₀, ∀ i j,
    pd (domT I T x₀) ((1 : ℝ), (0 : E)) (gco b g x₀ i j) p =
      -(ricci (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) i j p
        + ricci (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) j i p) := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩ i j
  set q := (extChartAt I x₀).symm y with hqdef
  have hq : q ∈ (chartAt H x₀).source := mem_source_of_mem_target hy
  have hyq : extChartAt I x₀ q = y := (extChartAt I x₀).right_inv hy
  have h1 := pd_time_hasDerivWithinAt_D (D := Ico 0 T) (U := (extChartAt I x₀).target) hy
    ((gco_contDiffOn_T b T g hsm x₀ i j).differentiableOn (by simp) _ ⟨ht, hy⟩)
  let τ : E →L[ℝ] E := frameMap I x₀ q
  have hQ : ∀ v : E, HasDerivWithinAt (fun s => (g s).inner q (τ v) (τ v))
      (-2 * ricInt (R t) q (τ v) (τ v)) (Ico 0 T) t := fun v => hev t ht q (τ v)
  have hpol : (fun s => gco b g x₀ i j (s, y)) = fun s => (1 / 2 : ℝ) *
      ((g s).inner q (τ (b i + b j)) (τ (b i + b j)) - (g s).inner q (τ (b i)) (τ (b i))
        - (g s).inner q (τ (b j)) (τ (b j))) := by
    funext s
    have h1 : τ (b i + b j) = τ (b i) + τ (b j) := map_add τ _ _
    set B := bil (E := E) ((g s).inner q)
    have hsy : B (τ (b j)) (τ (b i)) = B (τ (b i)) (τ (b j)) := (g s).symm q _ _
    change B (τ (b i)) (τ (b j)) = 1 / 2 * (B (τ (b i + b j)) (τ (b i + b j))
      - B (τ (b i)) (τ (b i)) - B (τ (b j)) (τ (b j)))
    rw [h1]
    simp only [map_add, LinearMap.add_apply]
    rw [hsy]
    ring
  have h2 : HasDerivWithinAt (fun s => gco b g x₀ i j (s, y))
      (-(ricInt (R t) q (τ (b i)) (τ (b j)) + ricInt (R t) q (τ (b j)) (τ (b i))))
      (Ico 0 T) t := by
    rw [hpol]
    have := (((hQ (b i + b j)).sub (hQ (b i))).sub (hQ (b j))).const_mul (1 / 2 : ℝ)
    convert this using 1
    have h1 : τ (b i + b j) = τ (b i) + τ (b j) := map_add τ _ _
    rw [h1, ricInt_add_left, ricInt_add_right, ricInt_add_right]
    ring
  have huniq : pd (domT I T x₀) ((1 : ℝ), (0 : E)) (gco b g x₀ i j) (t, y) = _ :=
    (uniqueDiffOn_Ico 0 T t ht).eq_deriv _ h1 h2
  have e1 := ricInt_frame_T b T g c R hsm hcs htor hmet hR x₀ ht hq i j
  have e2 := ricInt_frame_T b T g c R hsm hcs htor hmet hR x₀ ht hq j i
  rw [huniq, ← hyq]
  change -(ricInt (R t) q (frameMap I x₀ q (b i)) (frameMap I x₀ q (b j))
    + ricInt (R t) q (frameMap I x₀ q (b j)) (frameMap I x₀ q (b i))) = _
  rw [e1, e2]

include hsm hcs htor hmet hR in
theorem Sint_continuousOn_Ico :
    ContinuousOn (fun p : ℝ × M => Sint b g R p.1 p.2) (Ico 0 T ×ˢ univ) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩
  have hW : IsOpen (univ ×ˢ (chartAt H x₀).source : Set (ℝ × M)) :=
    isOpen_univ.prod (chartAt H x₀).open_source
  have hmem : (t₀, x₀) ∈ (univ ×ˢ (chartAt H x₀).source : Set (ℝ × M)) :=
    ⟨trivial, mem_chart_source H x₀⟩
  rw [← continuousWithinAt_inter (hW.mem_nhds hmem)]
  have hF : ContinuousOn (fun p : ℝ × M => (p.1, extChartAt I x₀ p.2))
      ((Ico 0 T ×ˢ univ) ∩ (univ ×ˢ (chartAt H x₀).source)) :=
    continuousOn_fst.prodMk ((continuousOn_extChartAt x₀).comp continuousOn_snd
      (fun p hp => by simpa using hp.2.2))
  have hmaps : MapsTo (fun p : ℝ × M => (p.1, extChartAt I x₀ p.2))
      ((Ico 0 T ×ˢ univ) ∩ (univ ×ˢ (chartAt H x₀).source)) (domT I T x₀) :=
    fun p hp => ⟨hp.1.1, (extChartAt I x₀).map_source (by simpa using hp.2.2)⟩
  have hc := (ScoT_contDiffOn b T g hsm x₀).continuousOn.comp hF hmaps
  refine (hc (t₀, x₀) ⟨⟨ht₀, trivial⟩, hmem⟩).congr (fun p hp => ?_) ?_
  · exact Sint_eq_T b T g c R hsm hcs htor hmet hR x₀ hp.1.1 hp.2.2
  · exact Sint_eq_T b T g c R hsm hcs htor hmet hR x₀ ht₀ (mem_chart_source H x₀)

include hsm hcs htor hmet hR hev in
/-- At a spatial minimum of the scalar curvature, its time derivative is at least `(2/3) S²`. -/
theorem Sint_min_Ico (hn3 : n = 3) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M)
    (hmin : ∀ y, Sint b g R t x ≤ Sint b g R t y) :
    ∃ d, HasDerivAt (fun s => Sint b g R s x) d t ∧ (2 / 3 : ℝ) * Sint b g R t x ^ 2 ≤ d := by
  have ht' : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  set f := scal (DcoT I b T x) (gco b g x) (invMat (gco b g x)) with hf
  set y₀ := extChartAt I x x with hy₀def
  have hy₀ : y₀ ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hfs := ScoT_contDiffOn b T g hsm x
  have hU := isOpen_target (I := I) x
  have hxs : x ∈ (chartAt H x).source := mem_chart_source H x
  have hSx : Sint b g R t x = f (t, y₀) := Sint_eq_T b T g c R hsm hcs htor hmet hR x ht' hxs
  have hlocmin : IsLocalMin (fun y => f (t, y)) y₀ := by
    filter_upwards [hU.mem_nhds hy₀] with y hy
    have hq := mem_source_of_mem_target hy
    have h1 := Sint_eq_T b T g c R hsm hcs htor hmet hR x ht' hq
    rw [(extChartAt I x).right_inv hy] at h1
    rw [← hSx]
    change Sint b g R t x ≤ f (t, y)
    rw [hf, ← h1]
    exact hmin _
  have hTn : Ico (0 : ℝ) T ∈ 𝓝 t := Ico_mem_nhds ht.1 ht.2
  have hs : domT I T x ∈ 𝓝 (t, y₀) := prod_mem_nhds hTn (hU.mem_nhds hy₀)
  have hevo : pd (domT I T x) ((1 : ℝ), (0 : E)) f (t, y₀) =
      lap (DcoT I b T x) (gco b g x) (invMat (gco b g x)) f (t, y₀)
        + 2 * ricSq (DcoT I b T x) (gco b g x) (invMat (gco b g x)) (t, y₀) :=
    scal_evolution_at (domT I T x) (t, y₀) hs b (gco b g x) (gco_contDiffOn_T b T g hsm x)
    (fun i j p _ => gco_symm b g x i j p) (det_ne_zero_domT b T g x)
    (gco_flow_T b T g c R hsm hcs htor hmet hR hev x)
  refine ⟨pd (domT I T x) ((1 : ℝ), (0 : E)) f (t, y₀), ?_, ?_⟩
  · have h := hasDerivAt_time_D hfs hTn hy₀
    apply h.congr_of_eventuallyEq
    filter_upwards [hTn] with s hs'
    exact Sint_eq_T b T g c R hsm hcs htor hmet hR x hs' hxs
  · rw [hevo, hSx]
    have hPd : (Matrix.of fun i j => invMat (gco b g x) i j (t, y₀)).PosDef := by
      have h := (gram_posDef_of_mem b g x (p := (t, y₀)) hy₀).inv
      convert h using 1
      ext i j
      rfl
    have hgrad : ∀ k, DcoT I b T x k f (t, y₀) = 0 := fun k =>
      pd_eq_zero_of_isLocalExtr_D hU hfs ht' hy₀ (IsMinFilter.isExtrFilter hlocmin) (b k)
    have hlap : 0 ≤ lap (DcoT I b T x) (gco b g x) (invMat (gco b g x)) f (t, y₀) := by
      rw [lap_apply_point]
      simp only [hgrad, mul_zero, Finset.sum_const_zero, sub_zero]
      exact sum_mul_nonneg_of_posDef _
        (Matrix.of fun i j => DcoT I b T x i (DcoT I b T x j f) (t, y₀)) hPd
        (fun cc => hessian_nonneg_of_isLocalMin_D (uniqueDiffOn_Ico 0 T) hU b hfs ht' hy₀
          hlocmin cc)
    have hQ : (Matrix.of fun i j =>
        ricci (DcoT I b T x) (gco b g x) (invMat (gco b g x)) i j (t, y₀)).IsSymm := by
      ext i j
      exact (ricci_symm_at (domT I T x) (t, y₀) hs b (gco b g x) (gco_contDiffOn_T b T g hsm x)
        (fun i j p _ => gco_symm b g x i j p) (det_ne_zero_domT b T g x) j i)
    have hsq := sq_trace_le _ _ hPd hQ
    simp only [Matrix.of_apply] at hsq
    have hn' : (n : ℝ) = 3 := by exact_mod_cast hn3
    rw [hn'] at hsq
    have hfS : f (t, y₀) = ∑ j, ∑ k, invMat (gco b g x) j k (t, y₀) *
        ricci (DcoT I b T x) (gco b g x) (invMat (gco b g x)) j k (t, y₀) := scal_apply_point _
    rw [hfS, ricSq_apply_point]
    nlinarith [hlap, hsq]

include b hsm hcs htor hmet hR in
/-- Symmetry of the intrinsic Ricci form at an interior time. -/
theorem ricBil_symm_Ioo {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M) :
    ricBil (R t) x = (ricBil (R t) x).flip := by
  have ht' : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  have hxs : x ∈ (chartAt H x).source := mem_chart_source H x
  let e := frameBasis (I := I) b x x hxs
  have hs : domT I T x ∈ 𝓝 (t, extChartAt I x x) :=
    prod_mem_nhds (Ico_mem_nhds ht.1 ht.2)
      ((isOpen_target (I := I) x).mem_nhds (mem_extChartAt_target x))
  refine LinearMap.ext_basis e e fun i j => ?_
  change ricInt (R t) x (e i) (e j) = ricInt (R t) x (e j) (e i)
  simp only [e, frameBasis_apply]
  rw [ricInt_frame_T b T g c R hsm hcs htor hmet hR x ht' hxs,
    ricInt_frame_T b T g c R hsm hcs htor hmet hR x ht' hxs]
  exact ricci_symm_at (domT I T x) (t, extChartAt I x x) hs b (gco b g x)
    (gco_contDiffOn_T b T g hsm x) (fun i j p _ => gco_symm b g x i j p)
    (det_ne_zero_domT b T g x) i j

include hsm hcs htor hmet hR hev in
/-- At a spatial maximum of the scalar curvature, where `0 < Ric ≤ λ g`, its time derivative is
at most `2 λ S`. -/
theorem Sint_max_Ico {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M)
    (hmax : ∀ y, Sint b g R t y ≤ Sint b g R t x) (lam : ℝ)
    (hpos : ∀ v : E, v ≠ 0 → 0 < ricInt (R t) x v v)
    (hle : ∀ v : E, ricInt (R t) x v v ≤ lam * (g t).inner x v v) :
    ∃ d, HasDerivAt (fun s => Sint b g R s x) d t ∧ d ≤ 2 * lam * Sint b g R t x := by
  have ht' : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  set f := scal (DcoT I b T x) (gco b g x) (invMat (gco b g x)) with hf
  set y₀ := extChartAt I x x with hy₀def
  have hy₀ : y₀ ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hfs := ScoT_contDiffOn b T g hsm x
  have hU := isOpen_target (I := I) x
  have hxs : x ∈ (chartAt H x).source := mem_chart_source H x
  have hSx : Sint b g R t x = f (t, y₀) := Sint_eq_T b T g c R hsm hcs htor hmet hR x ht' hxs
  have hlocmax : IsLocalMax (fun y => f (t, y)) y₀ := by
    filter_upwards [hU.mem_nhds hy₀] with y hy
    have hq := mem_source_of_mem_target hy
    have h1 := Sint_eq_T b T g c R hsm hcs htor hmet hR x ht' hq
    rw [(extChartAt I x).right_inv hy] at h1
    rw [← hSx]
    change f (t, y) ≤ Sint b g R t x
    rw [hf, ← h1]
    exact hmax _
  have hTn : Ico (0 : ℝ) T ∈ 𝓝 t := Ico_mem_nhds ht.1 ht.2
  have hs : domT I T x ∈ 𝓝 (t, y₀) := prod_mem_nhds hTn (hU.mem_nhds hy₀)
  have hevo : pd (domT I T x) ((1 : ℝ), (0 : E)) f (t, y₀) =
      lap (DcoT I b T x) (gco b g x) (invMat (gco b g x)) f (t, y₀)
        + 2 * ricSq (DcoT I b T x) (gco b g x) (invMat (gco b g x)) (t, y₀) :=
    scal_evolution_at (domT I T x) (t, y₀) hs b (gco b g x) (gco_contDiffOn_T b T g hsm x)
    (fun i j p _ => gco_symm b g x i j p) (det_ne_zero_domT b T g x)
    (gco_flow_T b T g c R hsm hcs htor hmet hR hev x)
  refine ⟨pd (domT I T x) ((1 : ℝ), (0 : E)) f (t, y₀), ?_, ?_⟩
  · have h := hasDerivAt_time_D hfs hTn hy₀
    apply h.congr_of_eventuallyEq
    filter_upwards [hTn] with s hs'
    exact Sint_eq_T b T g c R hsm hcs htor hmet hR x hs' hxs
  · rw [hevo, hSx]
    have hG : (Matrix.of fun i j => gco b g x i j (t, y₀)).PosDef :=
      gram_posDef_of_mem b g x (p := (t, y₀)) hy₀
    have hPd : (Matrix.of fun i j => invMat (gco b g x) i j (t, y₀)).PosDef := by
      convert hG.inv using 1
      ext i j
      rfl
    -- the Laplacian is nonpositive at a spatial maximum
    have hgrad : ∀ k, DcoT I b T x k f (t, y₀) = 0 := fun k =>
      pd_eq_zero_of_isLocalExtr_D hU hfs ht' hy₀ (IsMaxFilter.isExtrFilter hlocmax) (b k)
    have hlap : lap (DcoT I b T x) (gco b g x) (invMat (gco b g x)) f (t, y₀) ≤ 0 := by
      rw [lap_apply_point]
      simp only [hgrad, mul_zero, Finset.sum_const_zero, sub_zero]
      exact sum_mul_nonpos_of_posDef _
        (Matrix.of fun i j => DcoT I b T x i (DcoT I b T x j f) (t, y₀)) hPd
        (fun cc => hessian_nonpos_of_isLocalMax_D (uniqueDiffOn_Ico 0 T) hU b hfs ht' hy₀
          hlocmax cc)
    -- the coordinate frame at `x`
    set e := frameBasis (I := I) b x x hxs with he
    have hGe : ∀ i j, gco b g x i j (t, y₀) = (g t).inner x (e i) (e j) := fun i j =>
      gco_eq_frame b g x t hxs i j
    have hAe : ∀ i j, ricci (DcoT I b T x) (gco b g x) (invMat (gco b g x)) i j (t, y₀) =
        ricInt (R t) x (e i) (e j) := fun i j => by
      rw [he, frameBasis_apply, frameBasis_apply]
      exact (ricInt_frame_T b T g c R hsm hcs htor hmet hR x ht' hxs i j).symm
    -- the Ricci form at `x` is symmetric and positive definite
    have hsymm := ricBil_symm_Ioo b T g c R hsm hcs htor hmet hR ht x
    have hA : (Matrix.of fun i j =>
        ricci (DcoT I b T x) (gco b g x) (invMat (gco b g x)) i j (t, y₀)).PosDef := by
      have h := gram_posDef e (ricBil (R t) x)
        (fun v w => congrArg (fun B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ => B v w) hsymm)
        (fun v hv => hpos v hv)
      convert h using 1
      ext i j
      simp only [Matrix.of_apply, hAe, ricBil_apply]
    -- `Ric ≤ λ g` in coordinates
    have hle' : ∀ cc : Fin n → ℝ,
        ∑ i, ∑ j, cc i * cc j * (Matrix.of fun i j =>
          ricci (DcoT I b T x) (gco b g x) (invMat (gco b g x)) i j (t, y₀)) i j ≤
        lam * ∑ i, ∑ j, cc i * cc j * (Matrix.of fun i j => gco b g x i j (t, y₀)) i j := by
      intro cc
      have h' : ricBil (R t) x (∑ i, cc i • e i) (∑ i, cc i • e i) ≤
          lam * bil (E := E) ((g t).inner x) (∑ i, cc i • e i) (∑ i, cc i • e i) :=
        hle (∑ i, cc i • e i)
      rw [bilin_sum_smul' e (ricBil (R t) x) cc,
        bilin_sum_smul' e (bil (E := E) ((g t).inner x)) cc] at h'
      simp only [Matrix.of_apply, hAe, hGe]
      exact h'
    have hmat := ricSq_le_mul_scal_matrix _ _ hG hA lam hle'
    have hfS : f (t, y₀) = ∑ j, ∑ k, invMat (gco b g x) j k (t, y₀) *
        ricci (DcoT I b T x) (gco b g x) (invMat (gco b g x)) j k (t, y₀) := scal_apply_point _
    have hric : ricSq (DcoT I b T x) (gco b g x) (invMat (gco b g x)) (t, y₀) ≤
        lam * f (t, y₀) := by
      rw [hfS, ricSq_apply_point]
      exact hmat
    linarith

end ScalarIco

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
