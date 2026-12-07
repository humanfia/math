import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Defs

/-!
# Calculus on `[0, ∞) × U`

Partial derivatives `pd s v f` within `s = Ici 0 ×ˢ U` (`U` open): smoothness is preserved,
spatial partial derivatives are derivatives of the time slices, the time partial derivative is
a one-sided time derivative, and at a spatial local minimum (at positive time) the gradient
vanishes and the Hessian is nonnegative.
-/

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pd_contDiffOn {s : Set (ℝ × E)} (hs : UniqueDiffOn ℝ s) {f : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f s) (v : ℝ × E) : ContDiffOn ℝ ∞ (pd s v f) s := by
  have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ f s) s :=
    hf.fderivWithin hs (le_of_eq ENat.coe_top_add_one)
  exact h1.clm_apply contDiffOn_const

section Closure

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}

private lemma cd_add {f g : X → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (f + g) s := hf.add hg

private lemma cd_sub {f g : X → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (f - g) s := hf.sub hg

private lemma cd_mul {f g : X → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (f * g) s := hf.mul hg

private lemma cd_smul (c : ℝ) {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (c • f) s := hf.const_smul c

private lemma cd_sum {ι : Type*} (t : Finset ι) {F : ι → X → ℝ}
    (h : ∀ i, ContDiffOn ℝ ∞ (F i) s) : ContDiffOn ℝ ∞ (∑ i ∈ t, F i) s := by
  have : (∑ i ∈ t, F i) = fun x => ∑ i ∈ t, F i x := by
    ext x; simp [Finset.sum_apply]
  rw [this]
  exact ContDiffOn.sum fun i _ => h i

private lemma det_contDiffOn {n : ℕ} {A : X → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) s) :
    ContDiffOn ℝ ∞ (fun x => (A x).det) s := by
  simp only [Matrix.det_apply']
  refine ContDiffOn.sum fun σ _ => ?_
  exact contDiffOn_const.mul (contDiffOn_prod fun i _ => hA (σ i) i)

end Closure

theorem invMat_contDiffOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    {s : Set X} {g : Fin n → Fin n → X → ℝ} (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) s)
    (hdet : ∀ p ∈ s, (Matrix.of fun a c => g a c p).det ≠ 0) (i j : Fin n) :
    ContDiffOn ℝ ∞ (invMat g i j) s := by
  have hA : ∀ a c, ContDiffOn ℝ ∞ (fun x => (Matrix.of fun a b => g a b x) a c) s :=
    fun a c => by simpa using hg a c
  have hdet' := det_contDiffOn hA
  have hadj : ContDiffOn ℝ ∞ (fun x => (Matrix.of fun a b => g a b x).adjugate i j) s := by
    simp only [Matrix.adjugate_apply]
    apply det_contDiffOn
    intro a c
    simp only [Matrix.updateRow_apply]
    by_cases h : a = j
    · simp only [h, ite_true]
      exact contDiffOn_const
    · simp only [h, ite_false]
      simpa using hg a c
  have : invMat g i j = fun x =>
      ((Matrix.of fun a b => g a b x).det)⁻¹ * (Matrix.of fun a b => g a b x).adjugate i j := by
    funext x
    simp [invMat, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [this]
  exact (hdet'.inv hdet).mul hadj

theorem ricci_contDiffOn {n : ℕ} {s : Set (ℝ × E)} (hs : UniqueDiffOn ℝ s) (b : Fin n → E)
    {g : Fin n → Fin n → ℝ × E → ℝ} (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) s)
    (hdet : ∀ p ∈ s, (Matrix.of fun a c => g a c p).det ≠ 0) (i j : Fin n) :
    ContDiffOn ℝ ∞ (ricci (fun k => pd s ((0 : ℝ), b k)) g (invMat g) i j) s := by
  have hP : ∀ i j, ContDiffOn ℝ ∞ (invMat g i j) s := invMat_contDiffOn hg hdet
  have hD : ∀ k (f : ℝ × E → ℝ), ContDiffOn ℝ ∞ f s →
      ContDiffOn ℝ ∞ ((fun k => pd s ((0 : ℝ), b k)) k f) s :=
    fun k f hf => pd_contDiffOn hs hf _
  have hK : ∀ i j k, ContDiffOn ℝ ∞ (chrisK (fun k => pd s ((0 : ℝ), b k)) g i j k) s := by
    intro i j k
    unfold chrisK
    exact cd_smul _ (cd_sub (cd_add (hD _ _ (hg _ _)) (hD _ _ (hg _ _))) (hD _ _ (hg _ _)))
  have hR : ∀ i j k l,
      ContDiffOn ℝ ∞ (riemLow (fun k => pd s ((0 : ℝ), b k)) g (invMat g) i j k l) s := by
    intro i j k l
    unfold riemLow
    exact cd_add (cd_sub (cd_sub (hD _ _ (hK _ _ _)) (hD _ _ (hK _ _ _)))
      (cd_sum _ fun a => cd_sum _ fun c => cd_mul (cd_mul (hP _ _) (hK _ _ _)) (hK _ _ _)))
      (cd_sum _ fun a => cd_sum _ fun c => cd_mul (cd_mul (hP _ _) (hK _ _ _)) (hK _ _ _))
  unfold ricci
  exact cd_sum _ fun a => cd_sum _ fun c => cd_mul (hP _ _) (hR _ _ _ _)

theorem scal_contDiffOn {n : ℕ} {s : Set (ℝ × E)} (hs : UniqueDiffOn ℝ s) (b : Fin n → E)
    {g : Fin n → Fin n → ℝ × E → ℝ} (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) s)
    (hdet : ∀ p ∈ s, (Matrix.of fun a c => g a c p).det ≠ 0) :
    ContDiffOn ℝ ∞ (scal (fun k => pd s ((0 : ℝ), b k)) g (invMat g)) s := by
  unfold scal
  exact cd_sum _ fun a => cd_sum _ fun c =>
    cd_mul (invMat_contDiffOn hg hdet _ _) (ricci_contDiffOn hs b hg hdet _ _)

theorem pd_space_eq {U : Set E} (hU : IsOpen U) {f : ℝ × E → ℝ} {t : ℝ} {y : E}
    (ht : 0 ≤ t) (hy : y ∈ U) (hf : DifferentiableWithinAt ℝ f (Ici 0 ×ˢ U) (t, y)) (w : E) :
    pd (Ici 0 ×ˢ U) ((0 : ℝ), w) f (t, y) = fderiv ℝ (fun y' => f (t, y')) y w := by
  have hι : HasFDerivAt (fun y' : E => ((t, y') : ℝ × E)) (ContinuousLinearMap.inr ℝ ℝ E) y :=
    hasFDerivAt_prodMk_right t y
  have hmaps : MapsTo (fun y' : E => ((t, y') : ℝ × E)) U (Ici 0 ×ˢ U) :=
    fun y' hy' => ⟨ht, hy'⟩
  have h := hf.hasFDerivWithinAt.comp y hι.hasFDerivWithinAt hmaps
  have h2 : HasFDerivAt (fun y' => f (t, y'))
      ((fderivWithin ℝ f (Ici 0 ×ˢ U) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
    h.hasFDerivAt (hU.mem_nhds hy)
  rw [h2.fderiv]
  rfl

theorem pd_time_hasDerivWithinAt {U : Set E} (hU : IsOpen U) {f : ℝ × E → ℝ} {t : ℝ} {y : E}
    (ht : 0 ≤ t) (hy : y ∈ U) (hf : DifferentiableWithinAt ℝ f (Ici 0 ×ˢ U) (t, y)) :
    HasDerivWithinAt (fun t' => f (t', y)) (pd (Ici 0 ×ˢ U) ((1 : ℝ), (0 : E)) f (t, y))
      (Ici 0) t := by
  have hι : HasDerivWithinAt (fun t' : ℝ => ((t', y) : ℝ × E)) ((1 : ℝ), (0 : E)) (Ici 0) t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)).hasDerivWithinAt
  have hmaps : MapsTo (fun t' : ℝ => ((t', y) : ℝ × E)) (Ici 0) (Ici 0 ×ˢ U) :=
    fun t' ht' => ⟨ht', hy⟩
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt t hι hmaps

private lemma differentiableWithinAt_of_contDiffOn {s : Set (ℝ × E)} {f : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f s) {p : ℝ × E} (hp : p ∈ s) : DifferentiableWithinAt ℝ f s p :=
  hf.differentiableOn (by simp) p hp

theorem hasDerivAt_time {U : Set E} (hU : IsOpen U) {f : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ici 0 ×ˢ U)) {t : ℝ} (ht : 0 < t) {y : E} (hy : y ∈ U) :
    HasDerivAt (fun t' => f (t', y)) (pd (Ici 0 ×ˢ U) ((1 : ℝ), (0 : E)) f (t, y)) t := by
  have hd : DifferentiableWithinAt ℝ f (Ici 0 ×ˢ U) (t, y) :=
    differentiableWithinAt_of_contDiffOn hf ⟨ht.le, hy⟩
  exact (pd_time_hasDerivWithinAt hU ht.le hy hd).hasDerivAt (Ici_mem_nhds ht)

/-- The curvature formulas in time slices agree with those built from partial derivatives
within `Ici 0 ×ˢ U`. -/
theorem riemLow_slice {n : ℕ} {U : Set E} (hU : IsOpen U) (b : Fin n → E)
    {g : Fin n → Fin n → ℝ × E → ℝ} (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) (Ici 0 ×ˢ U))
    (hdet : ∀ p ∈ Ici 0 ×ˢ U, (Matrix.of fun a c => g a c p).det ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) {y : E} (hy : y ∈ U) (i j k l : Fin n) :
    riemLow (fun k f y => fderiv ℝ f y (b k)) (fun i j y => g i j (t, y))
        (invMat fun i j y => g i j (t, y)) i j k l y =
      riemLow (fun k => pd (Ici 0 ×ˢ U) ((0 : ℝ), b k)) g (invMat g) i j k l (t, y) := by
  have hs : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ U) := (uniqueDiffOn_Ici 0).prod hU.uniqueDiffOn
  have hfirst : ∀ m a c, ∀ y' ∈ U, fderiv ℝ (fun y => g a c (t, y)) y' (b m) =
      pd (Ici 0 ×ˢ U) ((0 : ℝ), b m) (g a c) (t, y') := by
    intro m a c y' hy'
    rw [pd_space_eq hU ht hy' (differentiableWithinAt_of_contDiffOn (hg a c) ⟨ht, hy'⟩)]
  have hK : ∀ a c e, ∀ y' ∈ U,
      chrisK (fun k f y => fderiv ℝ f y (b k)) (fun i j y => g i j (t, y)) a c e y' =
        chrisK (fun k => pd (Ici 0 ×ˢ U) ((0 : ℝ), b k)) g a c e (t, y') := by
    intro a c e y' hy'
    simp only [chrisK, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, hfirst _ _ _ y' hy']
  have hKs : ∀ a c e,
      ContDiffOn ℝ ∞ (chrisK (fun k => pd (Ici 0 ×ˢ U) ((0 : ℝ), b k)) g a c e) (Ici 0 ×ˢ U) := by
    intro a c e
    unfold chrisK
    exact cd_smul _ (cd_sub (cd_add (pd_contDiffOn hs (hg _ _) _) (pd_contDiffOn hs (hg _ _) _))
      (pd_contDiffOn hs (hg _ _) _))
  have hdK : ∀ m a c e,
      fderiv ℝ (chrisK (fun k f y => fderiv ℝ f y (b k)) (fun i j y => g i j (t, y)) a c e) y
          (b m) =
        pd (Ici 0 ×ˢ U) ((0 : ℝ), b m)
          (chrisK (fun k => pd (Ici 0 ×ˢ U) ((0 : ℝ), b k)) g a c e) (t, y) := by
    intro m a c e
    rw [pd_space_eq hU ht hy (differentiableWithinAt_of_contDiffOn (hKs a c e) ⟨ht, hy⟩)]
    congr 1
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hU.mem_nhds hy] with y' hy'
    exact hK a c e y' hy'
  have hP : ∀ a c, invMat (fun i j y => g i j (t, y)) a c y = invMat g a c (t, y) :=
    fun _ _ => rfl
  simp only [riemLow, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, hdK,
    hK _ _ _ y hy, hP]

theorem pd_eq_zero_of_isLocalMin {U : Set E} (hU : IsOpen U) {f : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ici 0 ×ˢ U)) {t : ℝ} (ht : 0 < t) {y : E} (hy : y ∈ U)
    (hmin : IsLocalMin (fun y' => f (t, y')) y) (w : E) :
    pd (Ici 0 ×ˢ U) ((0 : ℝ), w) f (t, y) = 0 := by
  rw [pd_space_eq hU ht.le hy (differentiableWithinAt_of_contDiffOn hf ⟨ht.le, hy⟩) w,
    hmin.fderiv_eq_zero]
  rfl

private lemma hessian_nonneg_aux {φ : E → ℝ} {U : Set E} (hU : IsOpen U)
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

theorem hessian_nonneg_of_isLocalMin {n : ℕ} {U : Set E} (hU : IsOpen U) (b : Fin n → E)
    {f : ℝ × E → ℝ} (hf : ContDiffOn ℝ ∞ f (Ici 0 ×ˢ U)) {t : ℝ} (ht : 0 < t) {y : E}
    (hy : y ∈ U) (hmin : IsLocalMin (fun y' => f (t, y')) y) (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j *
      pd (Ici 0 ×ˢ U) ((0 : ℝ), b i) (pd (Ici 0 ×ˢ U) ((0 : ℝ), b j) f) (t, y) := by
  have hs : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ U) := (uniqueDiffOn_Ici 0).prod hU.uniqueDiffOn
  have hφ : ContDiffOn ℝ ∞ (fun y' => f (t, y')) U :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y' hy' => ⟨ht.le, hy'⟩)
  have h1 : ∀ w, ∀ y' ∈ U,
      pd (Ici 0 ×ˢ U) ((0 : ℝ), w) f (t, y') = fderiv ℝ (fun y' => f (t, y')) y' w :=
    fun w y' hy' =>
      pd_space_eq hU ht.le hy' (differentiableWithinAt_of_contDiffOn hf ⟨ht.le, hy'⟩) w
  have hφ2 : DifferentiableAt ℝ (fderiv ℝ (fun y' => f (t, y'))) y :=
    ((hφ.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := ∞)
      (le_of_eq ENat.coe_top_add_one)).differentiableAt (by simp)
  have h2 : ∀ i j, pd (Ici 0 ×ˢ U) ((0 : ℝ), b i) (pd (Ici 0 ×ˢ U) ((0 : ℝ), b j) f) (t, y) =
      fderiv ℝ (fderiv ℝ (fun y' => f (t, y'))) y (b i) (b j) := by
    intro i j
    rw [pd_space_eq hU ht.le hy
      (differentiableWithinAt_of_contDiffOn (pd_contDiffOn hs hf _) ⟨ht.le, hy⟩)]
    have heq : (fun y' => pd (Ici 0 ×ˢ U) ((0 : ℝ), b j) f (t, y')) =ᶠ[𝓝 y]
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
  have key := hessian_nonneg_aux hU hφ hy hmin (∑ i, c i • b i)
  convert key using 1
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
