import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Defs

/-!
# The curvature of a Levi-Civita connection in coordinates

For a smooth metric `g` and a smooth torsion-free `g`-compatible covariant derivative, the
curvature tensor paired with the metric, evaluated on the coordinate frame of the chart at `x₀`
at any point `q` of the chart domain, is given by the classical formula `riemLow` in terms of
the metric coefficients `coordMetric1 g x₀` and their partial derivatives.

Coordinate frame fields have vanishing Lie brackets (naturality of the bracket), so Koszul's
formula gives `⟪∇_{∂ᵢ} ∂ⱼ, ∂ₖ⟫ = Kᵢⱼₖ`, and metric compatibility gives the curvature.
-/

open Bundle Set Filter VectorField
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I] [T2Space M]

/-! ### Coordinate frames, their brackets and directional derivatives -/

/-- A constant vector field on the model space. -/
def crlConst (u : E) : (z : E) → TangentSpace 𝓘(ℝ, E) z := fun _ => u

theorem crl_mfderiv_frame {x₀ y : M} (hy : y ∈ (chartAt H x₀).source) (u : E) :
    mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y (frameMap I x₀ y u) = u := by
  have hb := mem_baseSet_of_mem_chart (I := I) hy
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy]
  exact (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt_symmL hb u

/-- The pullback of a constant field by the chart is the coordinate frame. -/
theorem crl_mpullback_const {x₀ y : M} (hy : y ∈ (chartAt H x₀).source) (u : E) :
    mpullback I 𝓘(ℝ, E) (extChartAt I x₀) (crlConst u) y = frameMap I x₀ y u := by
  have hy' : y ∈ (extChartAt I x₀).source := by simpa using hy
  rw [mpullback_apply, (isInvertible_mfderiv_extChartAt hy').inverse_apply_eq]
  exact (crl_mfderiv_frame hy u).symm

theorem crl_exists_field (x₀ q : M) (hq : q ∈ (chartAt H x₀).source) (u : E) :
    ∃ X : (y : M) → TangentSpace I y,
      ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y)) ∧
      ∀ᶠ y in 𝓝 q, X y = frameMap I x₀ y u := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hx : q ∈ e.baseSet := mem_baseSet_of_mem_chart hq
  have hu := e.open_baseSet.mem_nhds hx
  obtain ⟨ρ, hρ, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) hu).mem_iff.mp hu
  have hs : ContMDiffOn I I.tangent ∞
      (fun y => TotalSpace.mk' E y (e.symm y u)) e.baseSet := by
    have hc : ContMDiffOn I 𝓘(ℝ, E) ∞ (fun _ : M => u) e.baseSet := contMDiffOn_const
    have hc' : ContMDiffOn I 𝓘(ℝ, E) ∞
        (fun y => (e ⟨y, e.symm y u⟩).2) e.baseSet :=
      hc.congr (fun y hy => by simp [hy])
    intro y hy
    exact (e.contMDiffWithinAt_section e.baseSet hy).mpr (hc' y hy)
  refine ⟨fun y => ρ y • e.symm y u,
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hρ hs, ?_⟩
  filter_upwards [ρ.eventuallyEq_one, e.open_baseSet.mem_nhds hx] with y hy hyb
  simp only [Pi.one_apply] at hy
  simp [hy, e, frameMap, Trivialization.symmL_apply _ hyb]

theorem crl_bracket_pullback {x₀ y : M} (hy : y ∈ (chartAt H x₀).source) (u v : E) :
    mlieBracket I (mpullback I 𝓘(ℝ, E) (extChartAt I x₀) (crlConst u))
      (mpullback I 𝓘(ℝ, E) (extChartAt I x₀) (crlConst v)) y = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hc : ∀ w : E, MDiffAt (T% (crlConst w)) (extChartAt I x₀ y) := fun w =>
    ((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).mpr contDiffAt_const).mdifferentiableAt
      one_ne_zero
  rw [← mpullback_mlieBracket (hc u) (hc v) (contMDiffAt_extChartAt' (n := 2) hy) (by simp)]
  have : mlieBracket 𝓘(ℝ, E) (crlConst u) (crlConst v) = 0 := by
    ext z
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    show fderivWithin ℝ (fun _ : E => v) univ z u - fderivWithin ℝ (fun _ : E => u) univ z v = 0
    simp
  rw [this]
  simp [mpullback_apply]

theorem crl_mvfderiv_frame {x₀ y : M} (hy : y ∈ (chartAt H x₀).source) {f : E → ℝ}
    (hf : DifferentiableAt ℝ f (extChartAt I x₀ y)) {F : M → ℝ}
    (hF : F =ᶠ[𝓝 y] f ∘ extChartAt I x₀) (u : E) :
    mvfderiv I F y (frameMap I x₀ y u) = fderiv ℝ f (extChartAt I x₀ y) u := by
  have h1 : mvfderiv I F y = mvfderiv I (f ∘ extChartAt I x₀) y := by
    simp only [mvfderiv]
    rw [hF.mfderiv_eq]
    rfl
  rw [h1, mvfderiv_comp_apply y hf.mdifferentiableAt (mdifferentiableAt_extChartAt hy),
    crl_mfderiv_frame hy u, mvfderiv_eq_fderiv]
  rfl

theorem crl_inner_eq_sum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
    (e : Module.Basis (Fin n) ℝ V) (v w : V) :
    inner ℝ v w = ∑ a, ∑ c, (Matrix.of fun a c => inner ℝ (e a) (e c))⁻¹ a c *
      inner ℝ v (e a) * inner ℝ w (e c) := by
  set G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a c => inner ℝ (e a) (e c) with hGdef
  have hG : IsUnit G.det := by
    have h := (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ) (v := ⇑e)).mpr
      e.linearIndependent
    exact isUnit_iff_ne_zero.mpr h
  have hGP : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG
  set c := e.repr v
  have hv : ∑ m, c m • e m = v := e.sum_repr v
  have hα : (fun a => inner ℝ v (e a)) = Matrix.vecMul c G := by
    ext a
    rw [← hv, sum_inner]
    simp [inner_smul_left, G, Matrix.vecMul, dotProduct]
  have hc : Matrix.vecMul (fun a => inner ℝ v (e a)) G⁻¹ = c := by
    rw [hα, Matrix.vecMul_vecMul, hGP, Matrix.vecMul_one]
  calc inner ℝ v w = ∑ m, c m * inner ℝ w (e m) := by
        conv_lhs => rw [← hv]
        rw [sum_inner]
        simp [inner_smul_left, real_inner_comm]
    _ = ∑ m, (∑ a, inner ℝ v (e a) * G⁻¹ a m) * inner ℝ w (e m) := by
        rw [← hc]; rfl
    _ = _ := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => by ring

section Metric

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (I) in
/-- The metric coefficients in the chart at `x₀`. -/
noncomputable def crlG (x₀ : M) (u v : E) : E → ℝ := fun z =>
  inner ℝ (frameMap I x₀ ((extChartAt I x₀).symm z) u) (frameMap I x₀ ((extChartAt I x₀).symm z) v)

theorem crl_contMDiffAt_frame {x₀ y : M} (hy : y ∈ (chartAt H x₀).source) (u : E) :
    ContMDiffAt I I.tangent ∞ (fun y' => TotalSpace.mk' E y' (frameMap I x₀ y' u)) y := by
  have hb := mem_baseSet_of_mem_chart (I := I) hy
  apply ((trivializationAt E (TangentSpace I) x₀).contMDiffAt_symmL (IB := I) (n := ∞)
    hb).clm_bundle_apply
  rw [contMDiffAt_section]
  exact contMDiffAt_const

theorem crlG_contDiffAt (x₀ : M) (u v : E) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    ContDiffAt ℝ ∞ (crlG I x₀ u v) z := by
  have hy : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    have := (extChartAt I x₀).map_target hz
    simpa using this
  have hF : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y => inner ℝ (frameMap I x₀ y u) (frameMap I x₀ y v)) ((extChartAt I x₀).symm z) :=
    ContMDiffAt.inner_bundle (crl_contMDiffAt_frame hy u) (crl_contMDiffAt_frame hy v)
  have hψ : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x₀).symm z :=
    (contMDiffWithinAt_extChartAt_symm_target x₀ hz).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)
  exact contMDiffAt_iff_contDiffAt.mp (hF.comp z hψ)

theorem crlG_extChartAt {x₀ y : M} (hy : y ∈ (chartAt H x₀).source) (u v : E) :
    crlG I x₀ u v (extChartAt I x₀ y) = inner ℝ (frameMap I x₀ y u) (frameMap I x₀ y v) := by
  have hy' : y ∈ (extChartAt I x₀).source := by simpa using hy
  simp only [crlG]
  rw [(extChartAt I x₀).left_inv hy']

end Metric

section Koszul

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) {x₀ : M}
  {X : Fin n → (y : M) → TangentSpace I y}

/-- The fields `X` agree with the coordinate frame of the chart at `x₀` near `y`. -/
def CrlGood (x₀ : M) (X : Fin n → (y : M) → TangentSpace I y) (y : M) : Prop :=
  ∀ᶠ y' in 𝓝 y, y' ∈ (chartAt H x₀).source ∧ ∀ a, X a y' = frameMap I x₀ y' (b a)

theorem CrlGood.mem {y : M} (h : CrlGood b x₀ X y) : y ∈ (chartAt H x₀).source :=
  h.self_of_nhds.1

theorem CrlGood.eq {y : M} (h : CrlGood b x₀ X y) (a : Fin n) : X a y = frameMap I x₀ y (b a) :=
  h.self_of_nhds.2 a

theorem CrlGood.inner_eventuallyEq {y : M} (h : CrlGood b x₀ X y) (a c : Fin n) :
    (fun y' => inner ℝ (X a y') (X c y')) =ᶠ[𝓝 y]
      crlG I x₀ (b a) (b c) ∘ extChartAt I x₀ := by
  filter_upwards [h] with y' hy'
  rw [Function.comp_apply, crlG_extChartAt hy'.1, hy'.2 a, hy'.2 c]

theorem CrlGood.mvfderiv_inner {y : M} (h : CrlGood b x₀ X y) (a c k : Fin n) :
    mvfderiv I (fun y' => inner ℝ (X a y') (X c y')) y (X k y) =
      fderiv ℝ (crlG I x₀ (b a) (b c)) (extChartAt I x₀ y) (b k) := by
  have hy := h.mem
  have hz : extChartAt I x₀ y ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by simpa using hy)
  rw [h.eq b k]
  exact crl_mvfderiv_frame hy
    ((crlG_contDiffAt x₀ (b a) (b c) hz).differentiableAt (by simp))
    (h.inner_eventuallyEq b a c) (b k)

theorem CrlGood.bracket {y : M} (h : CrlGood b x₀ X y) (a c : Fin n) :
    mlieBracket I (X a) (X c) y = 0 := by
  have hp : ∀ a, X a =ᶠ[𝓝 y] mpullback I 𝓘(ℝ, E) (extChartAt I x₀) (crlConst (b a)) := by
    intro a
    filter_upwards [h] with y' hy'
    rw [hy'.2 a, crl_mpullback_const hy'.1]
  rw [(hp a).mlieBracket_vectorField_eq (hp c)]
  exact crl_bracket_pullback h.mem (b a) (b c)

theorem CrlGood.koszul (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (hX : ∀ a, ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X a y)))
    {y : M} (h : CrlGood b x₀ X y) (u v w : Fin n) :
    inner ℝ (cov (X v) y (X u y)) (X w y) =
      chrisK (fun k f z => fderiv ℝ f z (b k)) (fun a c => crlG I x₀ (b a) (b c)) u v w
        (extChartAt I x₀ y) := by
  have hd : ∀ a, MDiffAt (T% (X a)) y := fun a => (hX a y).mdifferentiableAt (by simp)
  have ht : ∀ a c, cov (X c) y (X a y) - cov (X a) y (X c y) = mlieBracket I (X a) (X c) y :=
    fun a c => (cov.torsion_eq_zero_iff.mp htor) (hd a) (hd c)
  have huv := ht u v
  have huw := ht u w
  have hvw := ht v w
  rw [h.bracket b, sub_eq_zero] at huv huw hvw
  have e1 := hmet (X v) (X w) (hX v) (hX w) y (X u y)
  have e2 := hmet (X u) (X w) (hX u) (hX w) y (X v y)
  have e3 := hmet (X u) (X v) (hX u) (hX v) y (X w y)
  rw [h.mvfderiv_inner b] at e1 e2 e3
  simp only [chrisK, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  rw [e1, e2, e3, ← huv, ← huw, ← hvw]
  have c1 := real_inner_comm (X v y) (cov (X w) y (X u y))
  linarith

theorem crl_chrisK_differentiableAt {z : E} (hz : z ∈ (extChartAt I x₀).target) (i j k : Fin n) :
    DifferentiableAt ℝ
      (chrisK (fun k f z => fderiv ℝ f z (b k)) (fun a c => crlG I x₀ (b a) (b c)) i j k) z := by
  have hd : ∀ a c c', DifferentiableAt ℝ
      (fun z => fderiv ℝ (crlG I x₀ (b c) (b c')) z (b a)) z := fun a c c' =>
    (((crlG_contDiffAt x₀ (b c) (b c') hz).fderiv_right (m := 1) (by simp)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  exact (((hd i j k).add (hd j i k)).sub (hd k i j)).const_smul (1 / 2 : ℝ)

theorem crl_cov_smooth (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {Y Z : (y : M) → TangentSpace I y}
    (hY : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (Y y)))
    (hZ : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (Z y))) :
    ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (cov Y y (Z y))) := by
  have h := hcov.contMDiff.contMDiff (σ := Y) (by simpa using hY.contMDiffOn)
  exact (contMDiffOn_univ.mp h).clm_bundle_apply hZ

theorem CrlGood.inner_frame {y : M} (h : CrlGood b x₀ X y) (a c : Fin n) :
    inner ℝ (X a y) (X c y) = crlG I x₀ (b a) (b c) (extChartAt I x₀ y) := by
  rw [h.eq b a, h.eq b c, crlG_extChartAt h.mem]

theorem crl_half (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (hX : ∀ a, ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X a y)))
    {q : M} (hq : ∀ᶠ y in 𝓝 q, CrlGood b x₀ X y) (i j k l : Fin n) :
    inner ℝ (cov (fun y => cov (X k) y (X j y)) q (X i q)) (X l q) =
      fderiv ℝ (chrisK (fun k f z => fderiv ℝ f z (b k)) (fun a c => crlG I x₀ (b a) (b c)) j k l)
          (extChartAt I x₀ q) (b i)
        - ∑ a, ∑ c, invMat (fun a c => crlG I x₀ (b a) (b c)) a c (extChartAt I x₀ q) *
          chrisK (fun k f z => fderiv ℝ f z (b k)) (fun a c => crlG I x₀ (b a) (b c)) j k a
            (extChartAt I x₀ q) *
          chrisK (fun k f z => fderiv ℝ f z (b k)) (fun a c => crlG I x₀ (b a) (b c)) i l c
            (extChartAt I x₀ q) := by
  have h0 : CrlGood b x₀ X q := hq.self_of_nhds
  have hmem := h0.mem
  have hz : extChartAt I x₀ q ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by simpa using hmem)
  have hW := crl_cov_smooth cov hcov (hX k) (hX j)
  have e := hmet (fun y => cov (X k) y (X j y)) (X l) hW (hX l) q (X i q)
  have hF : (fun y => inner ℝ (cov (X k) y (X j y)) (X l y)) =ᶠ[𝓝 q]
      chrisK (fun k f z => fderiv ℝ f z (b k)) (fun a c => crlG I x₀ (b a) (b c)) j k l ∘
        extChartAt I x₀ := by
    filter_upwards [hq] with y hy
    exact hy.koszul b cov htor hmet hX j k l
  have hD : mvfderiv I (fun y => inner ℝ (cov (X k) y (X j y)) (X l y)) q (X i q) =
      fderiv ℝ (chrisK (fun k f z => fderiv ℝ f z (b k)) (fun a c => crlG I x₀ (b a) (b c)) j k l)
        (extChartAt I x₀ q) (b i) := by
    rw [h0.eq b i]
    exact crl_mvfderiv_frame hmem (crl_chrisK_differentiableAt b hz j k l) hF (b i)
  have hb := mem_baseSet_of_mem_chart (I := I) hmem
  let eB : Module.Basis (Fin n) ℝ (TangentSpace I q) :=
    b.map ((trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearEquivAt ℝ q
      hb).symm.toLinearEquiv
  have heB : ∀ a, eB a = X a q := by
    intro a
    rw [h0.eq b a]
    simp only [eB, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
    exact congrFun (Trivialization.symm_continuousLinearEquivAt_eq _ hb) (b a)
  have hsum := crl_inner_eq_sum eB (cov (X k) q (X j q)) (cov (X l) q (X i q))
  simp only [heB, h0.inner_frame b, h0.koszul b cov htor hmet hX] at hsum
  rw [hD] at e
  rw [hsum] at e
  simp only [invMat]
  linarith

end Koszul

/-! ### The curvature in coordinates -/

theorem coord_riemLow (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ)))
      (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov (⊤ : ℕ∞))
    (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g) cov)
    (Rt : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hR : ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) →
      ∀ x, Rt x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv cov X Y Z x)
    {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (x₀ q : M) (hq : q ∈ (chartAt H x₀).source)
    (i j k l : Fin n) :
    g.inner q (Rt q (frameMap I x₀ q (b i)) (frameMap I x₀ q (b j)) (frameMap I x₀ q (b k)))
        (frameMap I x₀ q (b l)) =
      riemLow (fun k f y => fderiv ℝ f y (b k)) (fun i j y => coordMetric1 g x₀ y (b i) (b j))
        (invMat fun i j y => coordMetric1 g x₀ y (b i) (b j)) i j k l (extChartAt I x₀ q) := by
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ ↦ rfl⟩
  choose X hX hXe using fun a : Fin n => crl_exists_field (I := I) x₀ q hq (b a)
  have hgood : ∀ᶠ y in 𝓝 q, CrlGood b x₀ X y := by
    have h1 : ∀ᶠ y in 𝓝 q, y ∈ (chartAt H x₀).source ∧ ∀ a, X a y = frameMap I x₀ y (b a) := by
      filter_upwards [(chartAt H x₀).open_source.mem_nhds hq, eventually_all.mpr hXe]
        with y h1 h2 using ⟨h1, h2⟩
    exact h1.eventually_nhds
  have h0 : CrlGood b x₀ X q := hgood.self_of_nhds
  have key : inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov (X i) (X j) (X k) q) (X l q) =
      riemLow (fun k f y => fderiv ℝ f y (b k)) (fun a c => crlG I x₀ (b a) (b c))
        (invMat fun a c => crlG I x₀ (b a) (b c)) i j k l (extChartAt I x₀ q) := by
    simp only [LeanEval.Geometry.SphereTheorem.curv, h0.bracket b, map_zero, inner_sub_left,
      sub_zero]
    rw [crl_half b cov hcov htor hmet hX hgood i j k l,
      crl_half b cov hcov htor hmet hX hgood j i k l]
    simp only [riemLow, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.mul_apply]
    ring
  rw [← h0.eq b i, ← h0.eq b j, ← h0.eq b k, ← h0.eq b l,
    hR (X i) (X j) (X k) (hX i) (hX j) (hX k) q]
  exact key


end Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
