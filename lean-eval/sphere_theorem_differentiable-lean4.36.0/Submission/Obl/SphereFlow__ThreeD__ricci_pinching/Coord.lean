import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.LocCalc
import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.MinRay
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Glue

/-!
# The flow on `[0, T)` in coordinates

The hypotheses of `ricci_pinching` are bundled in `FlowHyp`. With a basis `b` of `E` (a model
fibre, `TangentSpace I x = E`), the intrinsic quantities at `(t, x)` are computed from the Gram
matrix `gMat` of `g t` and the matrix `rMat` of the Ricci form in the basis `b`: the scalar
curvature `scalB`, `|Ric|²` (`ricSqB`) and the minimal eigenvalue `coneB ε` of `Ric - ε S g`.
They do not depend on the basis (`*_eq_basis`); in the coordinate frame of the chart at `x₀`
they are given by the coordinate formulas of `positive_ricci_finite_lifetime` on
`[0, T) × target` (`ricInt_frame_T`), and on the open set `(0, T) × target` by the
elements `gRing`, `pRing` of the differential ring `smoothAlg` (`local ring data`).

This generalizes the time domain `[0, ∞)` of `positive_ricci_finite_lifetime.Glue` to `[0, T)`.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__ThreeD__ricci_pinching

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime LocAlg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I] [T2Space M]

/-- The hypotheses of `ricci_pinching` on the flow `(g, c, R)` on `[0, T)`. -/
structure FlowHyp (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) : Prop where
  pos : 0 < T
  smooth : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
    (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
    (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
      (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
      ((g p.1).inner p.2)) (Set.prod (Set.Ico 0 T) Set.univ)
  flow : ∀ t ∈ Set.Ico 0 T, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧
    (c t).torsion = 0 ∧
    @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk (g t)) (c t) ∧
    (∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Z x)) →
      ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧
    (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v)
      (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Set.Ico 0 T) t)

section Intrinsic

variable {n : ℕ} (b : Module.Basis (Fin n) ℝ E)

/-- The Gram matrix of `g t` at `x` in the basis `b` of `E = T_x M`. -/
noncomputable def gMat (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (t : ℝ) (x : M) :
    Fin n → Fin n → ℝ :=
  fun i j => (g t).inner x (b i) (b j)

/-- The inverse of the Gram matrix. -/
noncomputable def pMat (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (t : ℝ)
    (x : M) : Fin n → Fin n → ℝ :=
  fun i j => (Matrix.of (gMat b g t x))⁻¹ i j

/-- The matrix of the Ricci form `ricInt (R t) x` in the basis `b`. -/
noncomputable def rMat (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (t : ℝ) (x : M) :
    Fin n → Fin n → ℝ :=
  fun i j => ricInt (R t) x (b i) (b j)

/-- The scalar curvature. -/
noncomputable def scalB (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (t : ℝ) (x : M) : ℝ :=
  trOf (pMat b g t x) (rMat b R t x)

/-- The squared norm of the Ricci form. -/
noncomputable def ricSqB (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (t : ℝ) (x : M) : ℝ :=
  sqOf (pMat b g t x) (rMat b R t x)

/-- The minimal eigenvalue of `Ric - ε S g` with respect to `g`. -/
noncomputable def coneB (ε : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (t : ℝ) (x : M) : ℝ :=
  minRay (fun i j => rMat b R t x i j - ε * scalB b g R t x * gMat b g t x i j) (gMat b g t x)

variable (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
  (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)

theorem gMat_posDef (t : ℝ) (x : M) : (Matrix.of (gMat b g t x)).PosDef :=
  gram_posDef b (bil (E := E) ((g t).inner x)) (fun v w => (g t).symm x v w)
    (fun v hv => (g t).pos x v hv)

/-- `quadF` of the matrices in the basis `b` evaluates the forms. -/
theorem quadF_gMat (t : ℝ) (x : M) (v w : Fin n → ℝ) :
    quadF (gMat b g t x) v w = (g t).inner x (∑ i, v i • b i) (∑ j, w j • b j) :=
  quadF_basis b (bil (E := E) ((g t).inner x)) v w

theorem quadF_rMat (t : ℝ) (x : M) (v w : Fin n → ℝ) :
    quadF (rMat b R t x) v w = ricInt (R t) x (∑ i, v i • b i) (∑ j, w j • b j) :=
  quadF_basis b (ricBil (R t) x) v w

/-! ### Independence of the basis -/

theorem scalB_eq_basis (t : ℝ) (x : M) (e : Module.Basis (Fin n) ℝ E) :
    scalB b g R t x = trOf (fun i j => (Matrix.of fun a c => (g t).inner x (e a) (e c))⁻¹ i j)
      (fun i j => ricInt (R t) x (e i) (e j)) :=
  trOf_basis b e (bil (E := E) ((g t).inner x)) (ricBil (R t) x)
    (gMat_posDef b g t x).det_pos.ne'

theorem ricSqB_eq_basis (t : ℝ) (x : M) (e : Module.Basis (Fin n) ℝ E) :
    ricSqB b g R t x = sqOf (fun i j => (Matrix.of fun a c => (g t).inner x (e a) (e c))⁻¹ i j)
      (fun i j => ricInt (R t) x (e i) (e j)) :=
  sqOf_basis b e (bil (E := E) ((g t).inner x)) (ricBil (R t) x)
    (gMat_posDef b g t x).det_pos.ne'

theorem coneB_eq_basis (ε : ℝ) (t : ℝ) (x : M) (e : Module.Basis (Fin n) ℝ E) :
    coneB b ε g R t x = minRay (fun i j => ricInt (R t) x (e i) (e j)
        - ε * scalB b g R t x * (g t).inner x (e i) (e j))
      (fun i j => (g t).inner x (e i) (e j)) := by
  set A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    ricBil (R t) x - (ε * scalB b g R t x) • bil (E := E) ((g t).inner x) with hAdef
  have hA : ∀ v w : E, A v w = ricInt (R t) x v w - ε * scalB b g R t x * (g t).inner x v w := by
    intro v w
    simp only [hAdef, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ricBil_apply]
    rfl
  have h1 := minRay_basis b A (bil (E := E) ((g t).inner x))
  have h2 := minRay_basis e A (bil (E := E) ((g t).inner x))
  simp only [hA] at h1 h2
  exact h1.trans h2.symm

end Intrinsic

section CalcT

/-! ### Calculus on `D × U` for a general time set `D` -/

private lemma cdT_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {f g : X → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (f + g) s := hf.add hg

private lemma cdT_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {f g : X → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (f - g) s := hf.sub hg

private lemma cdT_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    (c : ℝ) {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (c • f) s := hf.const_smul c

/-- Spatial partial derivatives within `D × U` are derivatives of the time slices. -/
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

/-- The time partial derivative within `D × U` is a derivative within `D`. -/
theorem pd_time_hasDerivWithinAt_D {D : Set ℝ} {U : Set E} {f : ℝ × E → ℝ} {t : ℝ} {y : E}
    (hy : y ∈ U) (hf : DifferentiableWithinAt ℝ f (D ×ˢ U) (t, y)) :
    HasDerivWithinAt (fun t' => f (t', y)) (pd (D ×ˢ U) ((1 : ℝ), (0 : E)) f (t, y)) D t := by
  have hι : HasDerivWithinAt (fun t' : ℝ => ((t', y) : ℝ × E)) ((1 : ℝ), (0 : E)) D t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)).hasDerivWithinAt
  have hmaps : MapsTo (fun t' : ℝ => ((t', y) : ℝ × E)) D (D ×ˢ U) :=
    fun t' ht' => ⟨ht', hy⟩
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt t hι hmaps

/-- The curvature formulas in time slices agree with those built from partial derivatives
within `D ×ˢ U`. -/
theorem riemLow_slice_D {n : ℕ} {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {U : Set E} (hU : IsOpen U)
    (v : Fin n → E) {G : Fin n → Fin n → ℝ × E → ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) (D ×ˢ U))
    {t : ℝ} (ht : t ∈ D) {y : E} (hy : y ∈ U) (i j k l : Fin n) :
    riemLow (fun k f y => fderiv ℝ f y (v k)) (fun i j y => G i j (t, y))
        (invMat fun i j y => G i j (t, y)) i j k l y =
      riemLow (fun k => pd (D ×ˢ U) ((0 : ℝ), v k)) G (invMat G) i j k l (t, y) := by
  have hs : UniqueDiffOn ℝ (D ×ˢ U) := hD.prod hU.uniqueDiffOn
  have hdw : ∀ {f : ℝ × E → ℝ}, ContDiffOn ℝ ∞ f (D ×ˢ U) → ∀ {p : ℝ × E}, p ∈ D ×ˢ U →
      DifferentiableWithinAt ℝ f (D ×ˢ U) p :=
    fun hf _ hp => hf.differentiableOn (by simp) _ hp
  have hfirst : ∀ m a c, ∀ y' ∈ U, fderiv ℝ (fun y => G a c (t, y)) y' (v m) =
      pd (D ×ˢ U) ((0 : ℝ), v m) (G a c) (t, y') := by
    intro m a c y' hy'
    rw [pd_space_eq_D hU ht hy' (hdw (hG a c) ⟨ht, hy'⟩)]
  have hK : ∀ a c e, ∀ y' ∈ U,
      chrisK (fun k f y => fderiv ℝ f y (v k)) (fun i j y => G i j (t, y)) a c e y' =
        chrisK (fun k => pd (D ×ˢ U) ((0 : ℝ), v k)) G a c e (t, y') := by
    intro a c e y' hy'
    simp only [chrisK, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, hfirst _ _ _ y' hy']
  have hKs : ∀ a c e,
      ContDiffOn ℝ ∞ (chrisK (fun k => pd (D ×ˢ U) ((0 : ℝ), v k)) G a c e) (D ×ˢ U) := by
    intro a c e
    unfold chrisK
    exact cdT_smul _ (cdT_sub (cdT_add (pd_contDiffOn hs (hG _ _) _)
      (pd_contDiffOn hs (hG _ _) _)) (pd_contDiffOn hs (hG _ _) _))
  have hdK : ∀ m a c e,
      fderiv ℝ (chrisK (fun k f y => fderiv ℝ f y (v k)) (fun i j y => G i j (t, y)) a c e) y
          (v m) =
        pd (D ×ˢ U) ((0 : ℝ), v m)
          (chrisK (fun k => pd (D ×ˢ U) ((0 : ℝ), v k)) G a c e) (t, y) := by
    intro m a c e
    rw [pd_space_eq_D hU ht hy (hdw (hKs a c e) ⟨ht, hy⟩)]
    congr 1
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hU.mem_nhds hy] with y' hy'
    exact hK a c e y' hy'
  have hP : ∀ a c, invMat (fun i j y => G i j (t, y)) a c y = invMat G a c (t, y) :=
    fun _ _ => rfl
  simp only [riemLow, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, hdK,
    hK _ _ _ y hy, hP]

/-- The Ricci tensor built from partial derivatives within `D ×ˢ U` is symmetric, also at
boundary times (through the time-independent extension of the time slice). -/
theorem ricci_symm_D {n : ℕ} {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {U : Set E} (hU : IsOpen U)
    (v : Fin n → E) {G : Fin n → Fin n → ℝ × E → ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) (D ×ˢ U))
    (hsymm : ∀ i j, ∀ p ∈ D ×ˢ U, G i j p = G j i p)
    (hdet : ∀ p ∈ D ×ˢ U, (Matrix.of fun a c => G a c p).det ≠ 0)
    {t : ℝ} (ht : t ∈ D) {y : E} (hy : y ∈ U) (j k : Fin n) :
    ricci (fun k => pd (D ×ˢ U) ((0 : ℝ), v k)) G (invMat G) j k (t, y) =
      ricci (fun k => pd (D ×ˢ U) ((0 : ℝ), v k)) G (invMat G) k j (t, y) := by
  let G' : Fin n → Fin n → ℝ × E → ℝ := fun i j p => G i j (t, p.2)
  have hmaps : MapsTo (fun p : ℝ × E => (t, p.2)) (univ ×ˢ U) (D ×ˢ U) :=
    fun p hp => ⟨ht, hp.2⟩
  have hG' : ∀ i j, ContDiffOn ℝ ∞ (G' i j) (univ ×ˢ U) := fun i j =>
    (hG i j).comp (contDiffOn_const.prodMk contDiffOn_snd) hmaps
  have hG's : ∀ i j, ∀ p ∈ (univ ×ˢ U : Set (ℝ × E)), G' i j p = G' j i p :=
    fun i j p hp => hsymm i j _ (hmaps hp)
  have hG'det : ∀ p ∈ (univ ×ˢ U : Set (ℝ × E)), (Matrix.of fun a c => G' a c p).det ≠ 0 :=
    fun p hp => hdet _ (hmaps hp)
  have hnhds : (univ ×ˢ U : Set (ℝ × E)) ∈ 𝓝 (t, y) :=
    prod_mem_nhds univ_mem (hU.mem_nhds hy)
  have key := ricci_symm_at (univ ×ˢ U) (t, y) hnhds v G' hG' hG's hG'det j k
  have hslice : ∀ j k, ricci (fun k => pd (D ×ˢ U) ((0 : ℝ), v k)) G (invMat G) j k (t, y) =
      ricci (fun k => pd (univ ×ˢ U) ((0 : ℝ), v k)) G' (invMat G') j k (t, y) := by
    intro j k
    rw [ricci_apply_point, ricci_apply_point]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← riemLow_slice_D hD hU v hG ht hy,
      ← riemLow_slice_D uniqueDiffOn_univ hU v hG' (mem_univ t) hy]
    rfl
  rw [hslice, hslice, key]

end CalcT

section Coordinates

variable {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
  {T : ℝ} {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

variable (I T) in
/-- The domain `[0, T) × target` of the chart at `x₀`. -/
noncomputable def domT (x₀ : M) : Set (ℝ × E) := Ico 0 T ×ˢ (extChartAt I x₀).target

variable (I T) in
/-- The open domain `(0, T) × target` of the chart at `x₀`. -/
noncomputable def domO (x₀ : M) : Set (ℝ × E) := Ioo 0 T ×ˢ (extChartAt I x₀).target

theorem isOpen_domO (x₀ : M) : IsOpen (domO I T x₀) :=
  isOpen_Ioo.prod (isOpen_extChartAt_target x₀)

theorem domO_subset (x₀ : M) : domO I T x₀ ⊆ domT I T x₀ :=
  prod_mono Ioo_subset_Ico_self subset_rfl

theorem uniqueDiffOn_domT (hT : 0 < T) (x₀ : M) : UniqueDiffOn ℝ (domT I T x₀) :=
  have _ := hT
  (uniqueDiffOn_Ico 0 T).prod (isOpen_extChartAt_target x₀).uniqueDiffOn

variable (I T) in
/-- The spatial partial derivatives within `[0, T) × target`. -/
noncomputable def DcoT (x₀ : M) : Fin n → (ℝ × E → ℝ) → ℝ × E → ℝ :=
  fun k => pd (domT I T x₀) ((0 : ℝ), b k)

theorem gco_contDiffOn_T (hF : FlowHyp T g c R) (x₀ : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (gco b g x₀ i j) (domT I T x₀) :=
  coordMetric_contDiffOn g (Ico 0 T) hF.smooth x₀ (b i) (b j)

theorem det_ne_zero_domT (x₀ : M) :
    ∀ p ∈ domT I T x₀, (Matrix.of fun i j => gco b g x₀ i j p).det ≠ 0 :=
  fun _ hp => det_ne_zero_of_mem b g x₀ hp.2

/-- The Gram matrix of the coordinate frame. -/
theorem gram_frame_eq (x₀ : M) (t : ℝ) {q : M} (hq : q ∈ (chartAt H x₀).source) :
    (Matrix.of fun a c => (g t).inner q (frameBasis (I := I) b x₀ q hq a)
        (frameBasis (I := I) b x₀ q hq c)) =
      Matrix.of fun a c => gco b g x₀ a c (t, extChartAt I x₀ q) := by
  ext a c
  simp only [Matrix.of_apply]
  exact (gco_eq_frame b g x₀ t hq a c).symm

/-- The Ricci form on the coordinate frame is the coordinate Ricci tensor. -/
theorem ricInt_frame_T (hF : FlowHyp T g c R) (x₀ : M) {t : ℝ} (ht : t ∈ Ico 0 T) {q : M}
    (hq : q ∈ (chartAt H x₀).source) (j k : Fin n) :
    ricInt (R t) q (frameMap I x₀ q (b j)) (frameMap I x₀ q (b k)) =
      ricci (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) j k (t, extChartAt I x₀ q) := by
  obtain ⟨hcs, htor, hmet, hR, -⟩ := hF.flow t ht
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
  have hslice := slice_contMDiff g (Ico 0 T) hF.smooth ht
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
  have hcoord := coord_riemLow (g t) hslice (c t) hcs htor hmet (R t) hR b x₀ q hq i j k l
  have hei : e i = frameMap I x₀ q (b i) := by rw [he, frameBasis_apply]
  have hel : e l = frameMap I x₀ q (b l) := by rw [he, frameBasis_apply]
  show (g t).inner q (R t q (e i) (frameMap I x₀ q (b j)) (frameMap I x₀ q (b k))) (e l) = _
  rw [hei, hel, hcoord]
  exact riemLow_slice_D (uniqueDiffOn_Ico 0 T) (isOpen_extChartAt_target x₀) b
    (gco_contDiffOn_T b hF x₀) ht hy i j k l

theorem ricci_coord_contDiffOn (hF : FlowHyp T g c R) (x₀ : M) (j k : Fin n) :
    ContDiffOn ℝ ∞ (ricci (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) j k)
      (domT I T x₀) :=
  ricci_contDiffOn (uniqueDiffOn_domT hF.pos x₀) b (gco_contDiffOn_T b hF x₀)
    (det_ne_zero_domT b x₀) j k

theorem scal_coord_contDiffOn (hF : FlowHyp T g c R) (x₀ : M) :
    ContDiffOn ℝ ∞ (scal (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀))) (domT I T x₀) :=
  scal_contDiffOn (uniqueDiffOn_domT hF.pos x₀) b (gco_contDiffOn_T b hF x₀)
    (det_ne_zero_domT b x₀)

/-- The Ricci flow equation in coordinates. -/
theorem gco_flow_T (hF : FlowHyp T g c R) (x₀ : M) : ∀ p ∈ domT I T x₀, ∀ i j,
    pd (domT I T x₀) ((1 : ℝ), (0 : E)) (gco b g x₀ i j) p =
      -(ricci (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) i j p
        + ricci (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) j i p) := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩ i j
  set q := (extChartAt I x₀).symm y with hqdef
  have hq : q ∈ (chartAt H x₀).source := mem_source_of_mem_target hy
  have hyq : extChartAt I x₀ q = y := (extChartAt I x₀).right_inv hy
  have h1 := pd_time_hasDerivWithinAt_D (D := Ico 0 T) hy
    ((gco_contDiffOn_T b hF x₀ i j).differentiableOn (by simp) _ ⟨ht, hy⟩)
  let τ : E →L[ℝ] E := frameMap I x₀ q
  have hQ : ∀ v : E, HasDerivWithinAt (fun s => (g s).inner q (τ v) (τ v))
      (-2 * ricInt (R t) q (τ v) (τ v)) (Ico 0 T) t := fun v => (hF.flow t ht).2.2.2.2 q (τ v)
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
  have e1 := ricInt_frame_T b hF x₀ ht hq i j
  have e2 := ricInt_frame_T b hF x₀ ht hq j i
  rw [huniq, ← hyq]
  change -(ricInt (R t) q (frameMap I x₀ q (b i)) (frameMap I x₀ q (b j))
    + ricInt (R t) q (frameMap I x₀ q (b j)) (frameMap I x₀ q (b i))) = _
  rw [e1, e2]

/-- The time derivative of a function smooth on `[0, T) × target`, at an interior time. -/
theorem hasDerivAt_time_T (x₀ : M) {f : ℝ × E → ℝ} (hf : ContDiffOn ℝ ∞ f (domT I T x₀))
    {t : ℝ} (ht : t ∈ Ioo 0 T) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    HasDerivAt (fun s => f (s, y)) (pd (domT I T x₀) ((1 : ℝ), (0 : E)) f (t, y)) t := by
  have hd : DifferentiableWithinAt ℝ f (domT I T x₀) (t, y) :=
    hf.differentiableOn (by simp) _ ⟨Ioo_subset_Ico_self ht, hy⟩
  exact (pd_time_hasDerivWithinAt_D (D := Ico 0 T) hy hd).hasDerivAt (Ico_mem_nhds ht.1 ht.2)

/-- The intrinsic quantities at a point of the chart, in coordinates (in terms of `q`). -/
theorem scalB_eq_frame (hF : FlowHyp T g c R) (x₀ : M) {t : ℝ} (ht : t ∈ Ico 0 T) {q : M}
    (hq : q ∈ (chartAt H x₀).source) :
    scalB b g R t q =
      scal (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) (t, extChartAt I x₀ q) := by
  rw [scalB_eq_basis b g R t q (frameBasis (I := I) b x₀ q hq), gram_frame_eq b x₀ t hq,
    scal_apply_point]
  unfold trOf
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [frameBasis_apply, frameBasis_apply, ricInt_frame_T b hF x₀ ht hq j k]
  rfl

theorem ricSqB_eq_frame (hF : FlowHyp T g c R) (x₀ : M) {t : ℝ} (ht : t ∈ Ico 0 T) {q : M}
    (hq : q ∈ (chartAt H x₀).source) :
    ricSqB b g R t q =
      ricSq (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) (t, extChartAt I x₀ q) := by
  rw [ricSqB_eq_basis b g R t q (frameBasis (I := I) b x₀ q hq), gram_frame_eq b x₀ t hq,
    ricSq_apply_point]
  unfold sqOf
  simp only [frameBasis_apply, ricInt_frame_T b hF x₀ ht hq]
  rfl

theorem coneB_eq_frame (hF : FlowHyp T g c R) (x₀ : M) (ε : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T)
    {q : M} (hq : q ∈ (chartAt H x₀).source) :
    coneB b ε g R t q =
      minRay (fun i j => ricci (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) i j
            (t, extChartAt I x₀ q)
          - ε * scal (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) (t, extChartAt I x₀ q)
            * gco b g x₀ i j (t, extChartAt I x₀ q))
        (fun i j => gco b g x₀ i j (t, extChartAt I x₀ q)) := by
  rw [coneB_eq_basis b g R ε t q (frameBasis (I := I) b x₀ q hq), scalB_eq_frame b hF x₀ ht hq]
  congr 1
  · funext i j
    rw [← gco_eq_frame b g x₀ t hq, frameBasis_apply, frameBasis_apply,
      ricInt_frame_T b hF x₀ ht hq]
  · funext i j
    rw [← gco_eq_frame b g x₀ t hq]

/-- The intrinsic quantities at a point of the chart, in coordinates. -/
theorem scalB_eq_coord (hF : FlowHyp T g c R) (x₀ : M) {t : ℝ} (ht : t ∈ Ico 0 T) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) :
    scalB b g R t ((extChartAt I x₀).symm y) =
      scal (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) (t, y) := by
  rw [scalB_eq_frame b hF x₀ ht (mem_source_of_mem_target hy), (extChartAt I x₀).right_inv hy]

theorem ricSqB_eq_coord (hF : FlowHyp T g c R) (x₀ : M) {t : ℝ} (ht : t ∈ Ico 0 T) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) :
    ricSqB b g R t ((extChartAt I x₀).symm y) =
      ricSq (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) (t, y) := by
  rw [ricSqB_eq_frame b hF x₀ ht (mem_source_of_mem_target hy), (extChartAt I x₀).right_inv hy]

theorem coneB_eq_coord (hF : FlowHyp T g c R) (x₀ : M) (ε : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T)
    {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    coneB b ε g R t ((extChartAt I x₀).symm y) =
      minRay (fun i j => ricci (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) i j (t, y)
          - ε * scal (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) (t, y)
            * gco b g x₀ i j (t, y))
        (fun i j => gco b g x₀ i j (t, y)) := by
  rw [coneB_eq_frame b hF x₀ ε ht (mem_source_of_mem_target hy), (extChartAt I x₀).right_inv hy]

/-! ### Continuity of the intrinsic quantities -/

theorem rMat_symm (hF : FlowHyp T g c R) {t : ℝ} (ht : t ∈ Ico 0 T) (x : M) (i j : Fin n) :
    rMat b R t x i j = rMat b R t x j i := by
  have hx : x ∈ (chartAt H x).source := mem_chart_source H x
  have hy : extChartAt I x x ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hsymm_e : ∀ a c, ricInt (R t) x (frameBasis (I := I) b x x hx a)
      (frameBasis (I := I) b x x hx c) =
      ricInt (R t) x (frameBasis (I := I) b x x hx c) (frameBasis (I := I) b x x hx a) := by
    intro a c
    rw [frameBasis_apply, frameBasis_apply, ricInt_frame_T b hF x ht hx a c,
      ricInt_frame_T b hF x ht hx c a]
    exact ricci_symm_D (uniqueDiffOn_Ico 0 T) (isOpen_extChartAt_target x) b
      (gco_contDiffOn_T b hF x) (fun i j p _ => gco_symm b g x i j p)
      (det_ne_zero_domT b x) ht hy a c
  have hflip : ricBil (R t) x = (ricBil (R t) x).flip :=
    (frameBasis (I := I) b x x hx).ext fun a => (frameBasis (I := I) b x x hx).ext fun c => by
      rw [LinearMap.flip_apply]
      exact hsymm_e a c
  have := LinearMap.congr_fun₂ hflip (b i) (b j)
  simpa [rMat] using this

/-- A function on `[0, T) × M` that is, in each chart, given by a continuous function of the
coordinates is continuous. -/
theorem continuousOn_of_coord {Q : ℝ → M → ℝ}
    (h : ∀ x₀ : M, ∃ F : ℝ × E → ℝ, ContinuousOn F (domT I T x₀) ∧
      ∀ t ∈ Ico 0 T, ∀ q ∈ (chartAt H x₀).source, Q t q = F (t, extChartAt I x₀ q)) :
    ContinuousOn (fun p : ℝ × M => Q p.1 p.2) (Ico 0 T ×ˢ univ) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩
  obtain ⟨F, hFc, hFQ⟩ := h x₀
  have hW : IsOpen (univ ×ˢ (chartAt H x₀).source : Set (ℝ × M)) :=
    isOpen_univ.prod (chartAt H x₀).open_source
  have hmem : (t₀, x₀) ∈ (univ ×ˢ (chartAt H x₀).source : Set (ℝ × M)) :=
    ⟨trivial, mem_chart_source H x₀⟩
  rw [← continuousWithinAt_inter (hW.mem_nhds hmem)]
  have hφ : ContinuousOn (fun p : ℝ × M => (p.1, extChartAt I x₀ p.2))
      ((Ico 0 T ×ˢ univ) ∩ (univ ×ˢ (chartAt H x₀).source)) :=
    continuousOn_fst.prodMk ((continuousOn_extChartAt x₀).comp continuousOn_snd
      (fun p hp => by simpa using hp.2.2))
  have hmaps : MapsTo (fun p : ℝ × M => (p.1, extChartAt I x₀ p.2))
      ((Ico 0 T ×ˢ univ) ∩ (univ ×ˢ (chartAt H x₀).source)) (domT I T x₀) :=
    fun p hp => ⟨hp.1.1, (extChartAt I x₀).map_source (by simpa using hp.2.2)⟩
  have hc := hFc.comp hφ hmaps
  refine (hc (t₀, x₀) ⟨⟨ht₀, trivial⟩, hmem⟩).congr (fun p hp => ?_) ?_
  · exact hFQ p.1 hp.1.1 p.2 hp.2.2
  · exact hFQ t₀ ht₀ x₀ (mem_chart_source H x₀)

theorem continuousOn_scalB (hF : FlowHyp T g c R) :
    ContinuousOn (fun p : ℝ × M => scalB b g R p.1 p.2) (Ico 0 T ×ˢ univ) :=
  continuousOn_of_coord fun x₀ => ⟨_, (scal_coord_contDiffOn b hF x₀).continuousOn,
    fun _ ht _ hq => scalB_eq_frame b hF x₀ ht hq⟩

theorem continuousOn_ricSqB (hF : FlowHyp T g c R) :
    ContinuousOn (fun p : ℝ × M => ricSqB b g R p.1 p.2) (Ico 0 T ×ˢ univ) := by
  refine continuousOn_of_coord fun x₀ => ⟨_, ?_, fun _ ht _ hq => ricSqB_eq_frame b hF x₀ ht hq⟩
  have hP : ∀ i j, ContDiffOn ℝ ∞ (invMat (gco b g x₀) i j) (domT I T x₀) :=
    invMat_contDiffOn (gco_contDiffOn_T b hF x₀) (det_ne_zero_domT b x₀)
  have hRc := ricci_coord_contDiffOn b hF x₀
  have hc : ContDiffOn ℝ ∞ (ricSq (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)))
      (domT I T x₀) := by
    have : ricSq (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) = fun p =>
        ∑ i, ∑ j, ∑ a, ∑ c, invMat (gco b g x₀) i a p * invMat (gco b g x₀) j c p *
          ricci (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) i j p *
          ricci (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) a c p := by
      funext p
      exact ricSq_apply_point p
    rw [this]
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ContDiffOn.sum fun a _ =>
      ContDiffOn.sum fun c _ => (((hP i a).mul (hP j c)).mul (hRc i j)).mul (hRc a c)
  exact hc.continuousOn

theorem continuousOn_coneB (hF : FlowHyp T g c R) (ε : ℝ) :
    ContinuousOn (fun p : ℝ × M => coneB b ε g R p.1 p.2) (Ico 0 T ×ˢ univ) := by
  refine continuousOn_of_coord fun x₀ => ⟨fun p => minRay
      (fun i j => ricci (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) i j p
        - ε * scal (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) p * gco b g x₀ i j p)
      (fun i j => gco b g x₀ i j p), ?_, fun _ ht _ hq => coneB_eq_frame b hF x₀ ε ht hq⟩
  have hRc := fun i j => (ricci_coord_contDiffOn b hF x₀ i j).continuousOn
  have hSc := (scal_coord_contDiffOn b hF x₀).continuousOn
  have hgc := fun i j => (gco_contDiffOn_T b hF x₀ i j).continuousOn
  exact continuousOn_minRay
    (fun p i j => ricci (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) i j p
        - ε * scal (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) p * gco b g x₀ i j p)
    (fun p i j => gco b g x₀ i j p)
    (fun i j => (hRc i j).sub ((continuousOn_const.mul hSc).mul (hgc i j)))
    (fun i j => hgc i j) (fun p hp => gram_posDef_of_mem b g x₀ hp.2)

/-! ### The local ring on `(0, T) × target` -/

/-- The metric coefficients in the chart at `x₀`, as elements of `smoothAlg (domO I T x₀)`. -/
noncomputable def gRing (hF : FlowHyp T g c R) (x₀ : M) (i j : Fin n) :
    smoothAlg (domO I T x₀) :=
  gLoc (fun i j => (gco_contDiffOn_T b hF x₀ i j).mono (domO_subset x₀)) i j

/-- The inverse metric coefficients. -/
noncomputable def pRing (hF : FlowHyp T g c R) (x₀ : M) (i j : Fin n) :
    smoothAlg (domO I T x₀) :=
  PLoc (fun i j => (gco_contDiffOn_T b hF x₀ i j).mono (domO_subset x₀))
    (fun _ hp => det_ne_zero_of_mem b g x₀ hp.2) i j

/-- The spatial derivations of `smoothAlg (domO I T x₀)`. -/
noncomputable def dS (x₀ : M) (k : Fin n) :
    Derivation ℝ (smoothAlg (domO I T x₀)) (smoothAlg (domO I T x₀)) :=
  dDer (isOpen_domO x₀) ((0 : ℝ), b k)

/-- The time derivation of `smoothAlg (domO I T x₀)`. -/
noncomputable def dTm (x₀ : M) :
    Derivation ℝ (smoothAlg (domO I T x₀)) (smoothAlg (domO I T x₀)) :=
  dDer (isOpen_domO x₀) ((1 : ℝ), (0 : E))

theorem gRing_symm (hF : FlowHyp T g c R) (x₀ : M) (i j : Fin n) :
    gRing b hF x₀ i j = gRing b hF x₀ j i :=
  gLoc_symm _ (fun i j p _ => gco_symm b g x₀ i j p) i j

theorem pRing_symm (hF : FlowHyp T g c R) (x₀ : M) (i j : Fin n) :
    pRing b hF x₀ i j = pRing b hF x₀ j i :=
  PLoc_symm _ _ (fun i j p _ => gco_symm b g x₀ i j p) i j

theorem gRing_mul_pRing (hF : FlowHyp T g c R) (x₀ : M) (i k : Fin n) :
    ∑ j, gRing b hF x₀ i j * pRing b hF x₀ j k = if i = k then 1 else 0 :=
  gLoc_mul_PLoc _ _ i k

theorem pRing_mul_gRing (hF : FlowHyp T g c R) (x₀ : M) (i k : Fin n) :
    ∑ j, pRing b hF x₀ i j * gRing b hF x₀ j k = if i = k then 1 else 0 :=
  PLoc_mul_gLoc _ _ i k

theorem dS_comm (x₀ : M) (i j : Fin n) (f : smoothAlg (domO I T x₀)) :
    dS (T := T) b x₀ i (dS b x₀ j f) = dS b x₀ j (dS b x₀ i f) :=
  dDer_comm (isOpen_domO x₀) _ _ f

theorem dTm_dS_comm (x₀ : M) (i : Fin n) (f : smoothAlg (domO I T x₀)) :
    dTm (T := T) x₀ (dS b x₀ i f) = dS b x₀ i (dTm x₀ f) :=
  dDer_comm (isOpen_domO x₀) _ _ f

/-- The Ricci flow in the local ring. -/
theorem gRing_flow (hF : FlowHyp T g c R) (x₀ : M) (i j : Fin n) :
    dTm x₀ (gRing b hF x₀ i j) =
      -(ricci (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) i j
        + ricci (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) j i) := by
  have hG : ∀ i j, ContDiffOn ℝ ∞ (gco b g x₀ i j) (domO I T x₀) :=
    fun i j => (gco_contDiffOn_T b hF x₀ i j).mono (domO_subset x₀)
  have hdet : ∀ p ∈ domO I T x₀, (Matrix.of fun a c => gco b g x₀ a c p).det ≠ 0 :=
    fun _ hp => det_ne_zero_of_mem b g x₀ hp.2
  show dDer (isOpen_domO x₀) ((1 : ℝ), (0 : E)) (gLoc hG i j) =
      -(ricci (fun k => ⇑(dDer (isOpen_domO x₀) ((0 : ℝ), b k))) (gLoc hG) (PLoc hG hdet) i j
        + ricci (fun k => ⇑(dDer (isOpen_domO x₀) ((0 : ℝ), b k))) (gLoc hG) (PLoc hG hdet) j i)
  apply eq_of_val_eq
  rw [map_neg, map_add, val_ricci_loc (isOpen_domO x₀) (domO_subset x₀),
    val_ricci_loc (isOpen_domO x₀) (domO_subset x₀), val_dDer, val_gLoc,
    ← resU_pd (isOpen_domO x₀) (domO_subset x₀)]
  funext q
  exact gco_flow_T b hF x₀ q (domO_subset x₀ q.2) i j

/-- Values of the ring elements: the metric on the coordinate frame. -/
theorem gRing_apply (hF : FlowHyp T g c R) (x₀ : M) (p : domO I T x₀) (i j : Fin n) :
    (gRing b hF x₀ i j : domO I T x₀ → ℝ) p = gco b g x₀ i j p := rfl

theorem pRing_apply (hF : FlowHyp T g c R) (x₀ : M) (p : domO I T x₀) (i j : Fin n) :
    (pRing b hF x₀ i j : domO I T x₀ → ℝ) p = invMat (gco b g x₀) i j p := rfl

/-- Values of the ring elements: the Ricci tensor in coordinates. -/
theorem ricRing_apply (hF : FlowHyp T g c R) (x₀ : M) (p : domO I T x₀) (j k : Fin n) :
    ((ricci (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) j k :
        smoothAlg (domO I T x₀)) : domO I T x₀ → ℝ) p =
      ricci (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) j k p := by
  have hG : ∀ i j, ContDiffOn ℝ ∞ (gco b g x₀ i j) (domO I T x₀) :=
    fun i j => (gco_contDiffOn_T b hF x₀ i j).mono (domO_subset x₀)
  have hdet : ∀ p ∈ domO I T x₀, (Matrix.of fun a c => gco b g x₀ a c p).det ≠ 0 :=
    fun _ hp => det_ne_zero_of_mem b g x₀ hp.2
  exact congrFun (val_ricci_loc (isOpen_domO x₀) (domO_subset x₀) hG hdet b j k) p

/-- Values of the ring scalar curvature and `|Ric|²`: the intrinsic quantities. -/
theorem scalRing_apply (hF : FlowHyp T g c R) (x₀ : M) (p : domO I T x₀) :
    ((scal (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) :
        smoothAlg (domO I T x₀)) : domO I T x₀ → ℝ) p =
      scalB b g R p.1.1 ((extChartAt I x₀).symm p.1.2) := by
  have hG : ∀ i j, ContDiffOn ℝ ∞ (gco b g x₀ i j) (domO I T x₀) :=
    fun i j => (gco_contDiffOn_T b hF x₀ i j).mono (domO_subset x₀)
  have hdet : ∀ p ∈ domO I T x₀, (Matrix.of fun a c => gco b g x₀ a c p).det ≠ 0 :=
    fun _ hp => det_ne_zero_of_mem b g x₀ hp.2
  have hp : p.1 ∈ Ioo 0 T ×ˢ (extChartAt I x₀).target := p.2
  rw [scalB_eq_coord b hF x₀ (Ioo_subset_Ico_self hp.1) hp.2]
  exact congrFun (val_scal_loc (isOpen_domO x₀) (domO_subset x₀) hG hdet b) p

theorem ricSqRing_apply (hF : FlowHyp T g c R) (x₀ : M) (p : domO I T x₀) :
    ((ricSq (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) :
        smoothAlg (domO I T x₀)) : domO I T x₀ → ℝ) p =
      ricSqB b g R p.1.1 ((extChartAt I x₀).symm p.1.2) := by
  have hG : ∀ i j, ContDiffOn ℝ ∞ (gco b g x₀ i j) (domO I T x₀) :=
    fun i j => (gco_contDiffOn_T b hF x₀ i j).mono (domO_subset x₀)
  have hdet : ∀ p ∈ domO I T x₀, (Matrix.of fun a c => gco b g x₀ a c p).det ≠ 0 :=
    fun _ hp => det_ne_zero_of_mem b g x₀ hp.2
  have hp : p.1 ∈ Ioo 0 T ×ˢ (extChartAt I x₀).target := p.2
  rw [ricSqB_eq_coord b hF x₀ (Ioo_subset_Ico_self hp.1) hp.2]
  exact congrFun (val_ricSq_loc (isOpen_domO x₀) (domO_subset x₀) hG hdet b) p

end Coordinates

end Submission.Obl.SphereFlow__ThreeD__ricci_pinching
