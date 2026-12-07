import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Ring
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Glue
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Germ

/-!
# The flow in a chart, as differential-ring data

For a chart at `x₀`, the smooth functions on `Vc = (0, T) × target` form a commutative
`ℝ`-algebra; the partial derivatives in the directions `(0, b k)` and `(1, 0)` are commuting
derivations. The metric coefficients in the chart and their inverse satisfy the Ricci flow
equation there, so they form an `RFData`.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
namespace Shi

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open LocAlg

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- The classical Ricci flow hypotheses on `[0, T)`, unpacked. -/
structure Flow (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) : Prop where
  sm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (Set.prod (Ico 0 T) Set.univ)
  cs : ∀ t ∈ Ico (0 : ℝ) T, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞)
  tor : ∀ t ∈ Ico (0 : ℝ) T, (c t).torsion = 0
  met : ∀ t ∈ Ico (0 : ℝ) T, @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M
    _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t)
  curv : ∀ t ∈ Ico (0 : ℝ) T, ∀ X Y Z : (x : M) → TangentSpace I x,
    ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) →
    ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
    ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) →
    ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x
  ev : ∀ t ∈ Ico (0 : ℝ) T, ∀ x (v : TangentSpace I x),
    HasDerivWithinAt (fun s => (g s).inner x v v)
      (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t

end Flow

/-! ### Calculus helpers on open sets -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On an open set, `pd` is the full derivative. -/
private theorem cr_pd_open {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {V : Set X}
    (hV : IsOpen V) {p : X} (hp : p ∈ V) (v : X) (f : X → ℝ) :
    pd V v f p = fderiv ℝ f p v := by
  show fderivWithin ℝ f V p v = _
  rw [fderivWithin_of_isOpen hV hp]

private theorem cr_diff_of_contDiffOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : Set X} (hV : IsOpen V) {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f V) {p : X} (hp : p ∈ V) :
    DifferentiableAt ℝ f p :=
  (hf.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)

/-- Spatial partial derivatives on an open set are derivatives of the time slices. -/
private theorem cr_pd_space_eq {V : Set (ℝ × E)} (hV : IsOpen V) {f : ℝ × E → ℝ} {t : ℝ}
    {y : E} (hy : (t, y) ∈ V) (hf : DifferentiableAt ℝ f (t, y)) (w : E) :
    pd V ((0 : ℝ), w) f (t, y) = fderiv ℝ (fun y' => f (t, y')) y w := by
  have h2 : HasFDerivAt (fun y' => f (t, y'))
      ((fderiv ℝ f (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
    hf.hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
  rw [h2.fderiv, cr_pd_open hV hy]
  rfl

/-- The curvature formulas in time slices agree with those built from partial derivatives
within an open set. -/
private theorem cr_riemLow_slice {n : ℕ} {V : Set (ℝ × E)} (hV : IsOpen V) (b : Fin n → E)
    {g : Fin n → Fin n → ℝ × E → ℝ} (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) V)
    {t : ℝ} {y : E} (hy : (t, y) ∈ V) (i j k l : Fin n) :
    riemLow (fun k f y => fderiv ℝ f y (b k)) (fun i j y => g i j (t, y))
        (invMat fun i j y => g i j (t, y)) i j k l y =
      riemLow (fun k => pd V ((0 : ℝ), b k)) g (invMat g) i j k l (t, y) := by
  have hs : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  have hfirst : ∀ m a c (y' : E), (t, y') ∈ V → fderiv ℝ (fun y => g a c (t, y)) y' (b m) =
      pd V ((0 : ℝ), b m) (g a c) (t, y') := by
    intro m a c y' hy'
    rw [cr_pd_space_eq hV hy' (cr_diff_of_contDiffOn hV (hg a c) hy')]
  have hK : ∀ a c e (y' : E), (t, y') ∈ V →
      chrisK (fun k f y => fderiv ℝ f y (b k)) (fun i j y => g i j (t, y)) a c e y' =
        chrisK (fun k => pd V ((0 : ℝ), b k)) g a c e (t, y') := by
    intro a c e y' hy'
    simp only [chrisK, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, hfirst _ _ _ y' hy']
  have hKs : ∀ a c e, ContDiffOn ℝ ∞ (chrisK (fun k => pd V ((0 : ℝ), b k)) g a c e) V := by
    intro a c e
    unfold chrisK
    exact (((pd_contDiffOn hs (hg _ _) _).add (pd_contDiffOn hs (hg _ _) _)).sub
      (pd_contDiffOn hs (hg _ _) _)).const_smul (1 / 2 : ℝ)
  have hopen : IsOpen ((fun y' : E => ((t, y') : ℝ × E)) ⁻¹' V) := hV.preimage (by fun_prop)
  have hdK : ∀ m a c e,
      fderiv ℝ (chrisK (fun k f y => fderiv ℝ f y (b k)) (fun i j y => g i j (t, y)) a c e) y
          (b m) =
        pd V ((0 : ℝ), b m) (chrisK (fun k => pd V ((0 : ℝ), b k)) g a c e) (t, y) := by
    intro m a c e
    rw [cr_pd_space_eq hV hy (cr_diff_of_contDiffOn hV (hKs a c e) hy)]
    congr 1
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hopen.mem_nhds hy] with y' hy'
    exact hK a c e y' hy'
  have hP : ∀ a c, invMat (fun i j y => g i j (t, y)) a c y = invMat g a c (t, y) :=
    fun _ _ => rfl
  simp only [riemLow, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, hdK,
    hK _ _ _ y hy, hP]

/-- Transfer of `riemLow` from the algebra `smoothAlg V` to functions. -/
private theorem cr_val_riemLow_loc {n : ℕ} {V s : Set (ℝ × E)}
    {G : Fin n → Fin n → ℝ × E → ℝ} (hV : IsOpen V) (hVs : V ⊆ s)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) V)
    (hdet : ∀ p ∈ V, (Matrix.of fun a c => G a c p).det ≠ 0) (b : Fin n → E) (i j k l : Fin n) :
    (smoothAlg V).val
        (riemLow (fun k => ⇑(dDer hV ((0 : ℝ), b k))) (gLoc hG) (PLoc hG hdet) i j k l) =
      resU V (riemLow (fun k => pd s ((0 : ℝ), b k)) G (invMat G) i j k l) := by
  rw [riemLow_map _ _ (fun k => dU V ((0 : ℝ), b k)) (fun _ _ => val_dDer hV _ _),
    riemLow_map _ _ (fun k => dU V ((0 : ℝ), b k)) (fun _ x => resU_pd hV hVs _ x)]
  rfl

/-- Second derivative test along a line, maximum version. -/
private theorem cr_hessian_nonpos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → ℝ} {U : Set X} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {p : X} (hp : p ∈ U)
    (w : X) (hmax : IsLocalMax (fun s : ℝ => F (p + s • w)) 0) :
    fderiv ℝ (fderiv ℝ F) p w w ≤ 0 := by
  have hFd : ∀ z ∈ U, DifferentiableAt ℝ F z := fun z hz => cr_diff_of_contDiffOn hU hF hz
  have hF2 : DifferentiableAt ℝ (fderiv ℝ F) p :=
    ((hF.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := ∞)
      (le_of_eq ENat.coe_top_add_one)).differentiableAt (by simp)
  have hγ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => p + s • w) w s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const w).const_add p
  have h0U : p + (0 : ℝ) • w ∈ U := by simpa using hp
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), p + s • w ∈ U := by
    have hc : Continuous (fun s : ℝ => p + s • w) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (hU.mem_nhds h0U)
  have hd1 : deriv (fun s : ℝ => F (p + s • w)) =ᶠ[𝓝 0]
      fun s => fderiv ℝ F (p + s • w) w := by
    filter_upwards [hev] with s hs
    exact ((hFd _ hs).hasFDerivAt.comp_hasDerivAt s (hγ s)).deriv
  have hd2 : HasDerivAt (fun s : ℝ => fderiv ℝ F (p + s • w) w)
      (fderiv ℝ (fderiv ℝ F) p w w) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hF2.hasFDerivAt (hγ 0) (by simp))
  have hdd : deriv (deriv (fun s : ℝ => F (p + s • w))) 0 = fderiv ℝ (fderiv ℝ F) p w w :=
    hd1.deriv_eq.trans hd2.deriv
  have hcont : ContinuousAt (fun s : ℝ => F (p + s • w)) 0 :=
    ((hFd _ h0U).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hγ 0)).continuousAt
  have hd0 : deriv (fun s : ℝ => F (p + s • w)) 0 = 0 := hmax.deriv_eq_zero
  by_contra hpos
  rw [not_le, ← hdd] at hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hd0 hcont
  have hconst : (fun s : ℝ => F (p + s • w)) =ᶠ[𝓝 0] fun _ => F (p + (0 : ℝ) • w) := by
    filter_upwards [hmin, hmax] with s h1 h2
    exact le_antisymm h2 h1
  have h00 : deriv (deriv (fun s : ℝ => F (p + s • w))) 0 = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  linarith

end Helpers

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [I.Boundaryless] [T2Space M]
  {T : ℝ} {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E)

variable (I T) in
/-- The open set `(0, T) × target` of the chart at `x₀`. -/
noncomputable def Vc (x₀ : M) : Set (ℝ × E) := Ioo 0 T ×ˢ (extChartAt I x₀).target

theorem isOpen_Vc (x₀ : M) : IsOpen (Vc I T x₀) :=
  isOpen_Ioo.prod (isOpen_extChartAt_target x₀)

/-- The point `(t, φ q)` of `Vc`. -/
noncomputable def cpt (x₀ : M) {t : ℝ} (ht : t ∈ Ioo 0 T) {q : M} (hq : q ∈ (chartAt H x₀).source) :
    Vc I T x₀ :=
  ⟨(t, extChartAt I x₀ q), ht, (extChartAt I x₀).map_source (by simpa using hq)⟩

/-! ### The metric coefficients on `Vc` -/

private theorem cr_gco_contDiffOn (hF : Flow T g c R) (x₀ : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (gco b g x₀ i j) (Vc I T x₀) :=
  (coordMetric_contDiffOn g (Ico 0 T) hF.sm x₀ (b i) (b j)).mono
    (prod_mono Ioo_subset_Ico_self subset_rfl)

variable (g) in
private theorem cr_gco_det (x₀ : M) :
    ∀ p ∈ Vc I T x₀, (Matrix.of fun a c => gco b g x₀ a c p).det ≠ 0 :=
  fun _ hp => det_ne_zero_of_mem b g x₀ hp.2

/-- The Ricci form on the coordinate frame is the coordinate Ricci tensor on `Vc`. -/
private theorem cr_ricInt_frame (hF : Flow T g c R) (x₀ : M) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {q : M} (hq : q ∈ (chartAt H x₀).source) (j k : Fin n) :
    ricInt (R t) q (frameMap I x₀ q (b j)) (frameMap I x₀ q (b k)) =
      ricci (fun k => pd (Vc I T x₀) ((0 : ℝ), b k)) (gco b g x₀) (invMat (gco b g x₀)) j k
        (t, extChartAt I x₀ q) := by
  have ht' : t ∈ Ico (0 : ℝ) T := Ioo_subset_Ico_self ht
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
  have hslice := slice_contMDiff g (Ico 0 T) hF.sm ht'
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
  have hcoord := coord_riemLow (g t) hslice (c t) (hF.cs t ht') (hF.tor t ht') (hF.met t ht')
    (R t) (hF.curv t ht') b x₀ q hq i j k l
  have hei : e i = frameMap I x₀ q (b i) := by rw [he, frameBasis_apply]
  have hel : e l = frameMap I x₀ q (b l) := by rw [he, frameBasis_apply]
  show (g t).inner q (R t q (e i) (frameMap I x₀ q (b j)) (frameMap I x₀ q (b k))) (e l) = _
  rw [hei, hel, hcoord]
  exact cr_riemLow_slice (isOpen_Vc x₀) b (cr_gco_contDiffOn b hF x₀) ⟨ht, hy⟩ i j k l

/-- The Ricci flow equation in coordinates on `Vc`. -/
private theorem cr_gco_flow (hF : Flow T g c R) (x₀ : M) (p : ℝ × E) (hp : p ∈ Vc I T x₀)
    (i j : Fin n) :
    pd (Vc I T x₀) ((1 : ℝ), (0 : E)) (gco b g x₀ i j) p =
      -(ricci (fun k => pd (Vc I T x₀) ((0 : ℝ), b k)) (gco b g x₀) (invMat (gco b g x₀)) i j p
        + ricci (fun k => pd (Vc I T x₀) ((0 : ℝ), b k)) (gco b g x₀) (invMat (gco b g x₀))
          j i p) := by
  obtain ⟨t, y⟩ := p
  obtain ⟨ht, hy⟩ := hp
  have ht' : t ∈ Ico (0 : ℝ) T := Ioo_subset_Ico_self ht
  set q := (extChartAt I x₀).symm y with hqdef
  have hq : q ∈ (chartAt H x₀).source := mem_source_of_mem_target hy
  have hyq : extChartAt I x₀ q = y := (extChartAt I x₀).right_inv hy
  have hVo := isOpen_Vc (I := I) (T := T) x₀
  have hmem : ((t, y) : ℝ × E) ∈ Vc I T x₀ := ⟨ht, hy⟩
  have hdiff : DifferentiableAt ℝ (gco b g x₀ i j) (t, y) :=
    cr_diff_of_contDiffOn hVo (cr_gco_contDiffOn b hF x₀ i j) hmem
  have h1 : HasDerivAt (fun s => gco b g x₀ i j (s, y))
      (pd (Vc I T x₀) ((1 : ℝ), (0 : E)) (gco b g x₀ i j) (t, y)) t := by
    rw [cr_pd_open hVo hmem]
    exact hdiff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  let τ : E →L[ℝ] E := frameMap I x₀ q
  have hQ : ∀ v : E, HasDerivAt (fun s => (g s).inner q (τ v) (τ v))
      (-2 * ricInt (R t) q (τ v) (τ v)) t := fun v =>
    (hF.ev t ht' q (τ v)).hasDerivAt (Ico_mem_nhds ht.1 ht.2)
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
  have h2 : HasDerivAt (fun s => gco b g x₀ i j (s, y))
      (-(ricInt (R t) q (τ (b i)) (τ (b j)) + ricInt (R t) q (τ (b j)) (τ (b i)))) t := by
    rw [hpol]
    have := (((hQ (b i + b j)).sub (hQ (b i))).sub (hQ (b j))).const_mul (1 / 2 : ℝ)
    convert this using 1
    have h1 : τ (b i + b j) = τ (b i) + τ (b j) := map_add τ _ _
    rw [h1, ricInt_add_left, ricInt_add_right, ricInt_add_right]
    ring
  have e1 := cr_ricInt_frame b hF x₀ ht hq i j
  have e2 := cr_ricInt_frame b hF x₀ ht hq j i
  rw [h1.unique h2, ← hyq]
  change -(ricInt (R t) q (frameMap I x₀ q (b i)) (frameMap I x₀ q (b j))
    + ricInt (R t) q (frameMap I x₀ q (b j)) (frameMap I x₀ q (b i))) = _
  rw [e1, e2]

/-- The Ricci flow equation in the algebra `smoothAlg Vc`. -/
private theorem cr_hflow (hF : Flow T g c R) (x₀ : M) (i j : Fin n) :
    dDer (isOpen_Vc x₀) ((1 : ℝ), (0 : E)) (gLoc (cr_gco_contDiffOn b hF x₀) i j) =
      -(ricci (fun k => ⇑(dDer (isOpen_Vc (I := I) (T := T) x₀) ((0 : ℝ), b k)))
          (gLoc (cr_gco_contDiffOn b hF x₀))
          (PLoc (cr_gco_contDiffOn b hF x₀) (cr_gco_det g b x₀)) i j
        + ricci (fun k => ⇑(dDer (isOpen_Vc (I := I) (T := T) x₀) ((0 : ℝ), b k)))
          (gLoc (cr_gco_contDiffOn b hF x₀))
          (PLoc (cr_gco_contDiffOn b hF x₀) (cr_gco_det g b x₀)) j i) := by
  apply eq_of_val_eq
  rw [map_neg, map_add, val_ricci_loc (isOpen_Vc x₀) subset_rfl,
    val_ricci_loc (isOpen_Vc x₀) subset_rfl, val_dDer, val_gLoc,
    ← resU_pd (isOpen_Vc x₀) subset_rfl]
  funext q
  simpa [resU_apply] using cr_gco_flow b hF x₀ q q.2 i j

/-- The flow in the chart at `x₀`, as differential-ring data on `Vc`. -/
noncomputable def chartData (b : Module.Basis (Fin n) ℝ E) (hF : Flow T g c R) (x₀ : M) :
    RFData (smoothAlg (Vc I T x₀)) n where
  d k := dDer (isOpen_Vc x₀) ((0 : ℝ), b k)
  dt := dDer (isOpen_Vc x₀) ((1 : ℝ), (0 : E))
  g := gLoc (cr_gco_contDiffOn b hF x₀)
  P := PLoc (cr_gco_contDiffOn b hF x₀) (cr_gco_det g b x₀)
  hd _ _ f := dDer_comm _ _ _ f
  hdt _ f := dDer_comm _ _ _ f
  hg := gLoc_symm _ (fun i j p _ => gco_symm b g x₀ i j p)
  hP := PLoc_symm _ _ (fun i j p _ => gco_symm b g x₀ i j p)
  hgP := gLoc_mul_PLoc _ _
  hPg := PLoc_mul_gLoc _ _
  hflow := cr_hflow b hF x₀

variable (hF : Flow T g c R)

theorem chartData_g_val (x₀ : M) (i j : Fin n) (q : Vc I T x₀) :
    ((chartData b hF x₀).g i j).1 q = gco b g x₀ i j q := by
  rfl

theorem chartData_P_val (x₀ : M) (i j : Fin n) (q : Vc I T x₀) :
    ((chartData b hF x₀).P i j).1 q = invMat (gco b g x₀) i j q := by
  rfl

theorem chartData_d_val (x₀ : M) (k : Fin n) (h : smoothAlg (Vc I T x₀)) (q : Vc I T x₀) :
    ((chartData b hF x₀).d k h).1 q = fderiv ℝ (extU (Vc I T x₀) h.1) q ((0 : ℝ), b k) := by
  rfl

theorem chartData_dt_val (x₀ : M) (h : smoothAlg (Vc I T x₀)) (q : Vc I T x₀) :
    ((chartData b hF x₀).dt h).1 q = fderiv ℝ (extU (Vc I T x₀) h.1) q ((1 : ℝ), (0 : E)) := by
  rfl

/-- `Rm` in the chart is the given curvature evaluated on the coordinate frame. -/
theorem chartData_N0_val (x₀ : M) (J : Fin 4 → Fin n) (q : Vc I T x₀) :
    ((chartData b hF x₀).N 0 J).1 q =
      (g q.1.1).inner ((extChartAt I x₀).symm q.1.2)
        (R q.1.1 ((extChartAt I x₀).symm q.1.2)
          (frameMap I x₀ ((extChartAt I x₀).symm q.1.2) (b (J 0)))
          (frameMap I x₀ ((extChartAt I x₀).symm q.1.2) (b (J 1)))
          (frameMap I x₀ ((extChartAt I x₀).symm q.1.2) (b (J 2))))
        (frameMap I x₀ ((extChartAt I x₀).symm q.1.2) (b (J 3))) := by
  obtain ⟨⟨t, y⟩, ht, hy⟩ := q
  have hV := isOpen_Vc (I := I) (T := T) x₀
  have hG := cr_gco_contDiffOn b hF x₀
  have hN := congrFun (cr_val_riemLow_loc hV subset_rfl hG (cr_gco_det g b x₀) b
    (J 0) (J 1) (J 2) (J 3)) ⟨(t, y), ht, hy⟩
  rw [resU_apply] at hN
  have ht' : t ∈ Ico (0 : ℝ) T := Ioo_subset_Ico_self ht
  have hq := mem_source_of_mem_target hy
  have hcoord := coord_riemLow (g t) (slice_contMDiff g (Ico 0 T) hF.sm ht') (c t)
    (hF.cs t ht') (hF.tor t ht') (hF.met t ht') (R t) (hF.curv t ht') b x₀ _ hq
    (J 0) (J 1) (J 2) (J 3)
  rw [(extChartAt I x₀).right_inv hy] at hcoord
  have hsl := cr_riemLow_slice hV b hG (t := t) (y := y) ⟨ht, hy⟩ (J 0) (J 1) (J 2) (J 3)
  exact hN.trans (hsl.symm.trans hcoord.symm)

/-- The time derivative along a time line. -/
theorem hasDerivAt_time (x₀ : M) (h : smoothAlg (Vc I T x₀)) (q : Vc I T x₀) :
    HasDerivAt (fun s => extU (Vc I T x₀) h.1 (s, q.1.2)) (((chartData b hF x₀).dt h).1 q)
      q.1.1 := by
  rw [chartData_dt_val]
  have hd : DifferentiableAt ℝ (extU (Vc I T x₀) h.1) q.1 :=
    smooth_differentiableAt (isOpen_Vc x₀) h.2 q.2
  have hγ : HasDerivAt (fun s : ℝ => ((s, q.1.2) : ℝ × E)) ((1 : ℝ), (0 : E)) q.1.1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq q.1.1 hγ rfl

/-- At a spatial local maximum the Laplacian is nonpositive. -/
theorem lap0_nonpos_of_isLocalMax (x₀ : M) (h : smoothAlg (Vc I T x₀)) (q : Vc I T x₀)
    (hmax : IsLocalMax (fun y => extU (Vc I T x₀) h.1 (q.1.1, y)) q.1.2) :
    ((chartData b hF x₀).lap0 h).1 q ≤ 0 := by
  have hV : IsOpen (Vc I T x₀) := isOpen_Vc x₀
  set D := chartData b hF x₀ with hD
  set F := extU (Vc I T x₀) h.1 with hFdef
  have hFs : ContDiffOn ℝ ∞ F (Vc I T x₀) := h.2
  have hFd : DifferentiableAt ℝ F q.1 := smooth_differentiableAt hV h.2 q.2
  have hF2 : DifferentiableAt ℝ (fderiv ℝ F) q.1 :=
    ((hFs.contDiffAt (hV.mem_nhds q.2)).fderiv_right (m := 1) (by norm_cast)).differentiableAt
      (by simp)
  -- the spatial gradient vanishes
  have hgrad : ∀ k, (D.d k h).1 q = 0 := by
    intro k
    rw [hD, chartData_d_val]
    have hFd' : HasFDerivAt F (fderiv ℝ F q.1) ((q.1.1, q.1.2) : ℝ × E) := hFd.hasFDerivAt
    have h2 : HasFDerivAt (fun y => F (q.1.1, y))
        ((fderiv ℝ F q.1).comp (ContinuousLinearMap.inr ℝ ℝ E)) q.1.2 :=
      hFd'.comp q.1.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1.1 q.1.2)
    have h3 := h2.fderiv
    rw [hmax.fderiv_eq_zero] at h3
    have h4 := congrArg (fun L : E →L[ℝ] ℝ => L (b k)) h3
    simpa using h4.symm
  -- the spatial Hessian
  have hhess : ∀ i j, (D.d i (D.d j h)).1 q =
      fderiv ℝ (fderiv ℝ F) q.1 ((0 : ℝ), b i) ((0 : ℝ), b j) := by
    intro i j
    rw [hD, chartData_d_val]
    have key : extU (Vc I T x₀) ((chartData b hF x₀).d j h).1 =ᶠ[𝓝 q.1]
        fun p => fderiv ℝ F p ((0 : ℝ), b j) := by
      filter_upwards [hV.mem_nhds q.2] with p hp
      simp only [extU, hp, ↓reduceDIte]
      exact chartData_d_val b hF x₀ j h ⟨p, hp⟩
    rw [key.fderiv_eq, fderiv_clm_apply hF2 (differentiableAt_const _)]
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
  -- the Laplacian at `q`
  have hlap : (D.lap0 h).1 q = ∑ i, ∑ j, (D.P i j).1 q * ((D.d i (D.d j h)).1 q -
      ∑ k, (christ D.D' D.g D.P k i j).1 q * (D.d k h).1 q) := by
    show ((smoothAlg (Vc I T x₀)).val (lap D.D' D.g D.P h)) q = _
    simp only [lap, map_sum, map_mul, map_sub, Finset.sum_apply, Pi.mul_apply, Pi.sub_apply]
    rfl
  rw [hlap]
  simp only [hgrad, mul_zero, Finset.sum_const_zero, sub_zero]
  have hPd : (Matrix.of fun i j => (D.P i j).1 q).PosDef := by
    have hpd := (gram_posDef_of_mem b g x₀ (p := q.1) q.2.2).inv
    convert hpd using 1
    ext i j
    rfl
  have hquad : ∀ cc : Fin n → ℝ,
      0 ≤ ∑ i, ∑ j, cc i * cc j * (Matrix.of fun i j => -(D.d i (D.d j h)).1 q) i j := by
    intro cc
    set v : E := ∑ i, cc i • b i with hv
    have hw : ((0 : ℝ), v) = ∑ i, cc i • ((0 : ℝ), b i) := by
      ext <;> simp [hv, Prod.fst_sum, Prod.snd_sum]
    have hloc : IsLocalMax (fun s : ℝ => F (q.1 + s • ((0 : ℝ), v))) 0 := by
      have heq : (fun s : ℝ => F (q.1 + s • ((0 : ℝ), v))) =
          (fun y => F (q.1.1, y)) ∘ (fun s : ℝ => q.1.2 + s • v) := by
        funext s
        simp only [Function.comp_apply]
        congr 1
        ext <;> simp
      rw [heq]
      apply IsLocalMax.comp_continuous
      · simpa using hmax
      · fun_prop
    have hneg := cr_hessian_nonpos hV hFs q.2 ((0 : ℝ), v) hloc
    have hexp : fderiv ℝ (fderiv ℝ F) q.1 ((0 : ℝ), v) ((0 : ℝ), v) =
        ∑ i, ∑ j, cc i * cc j * fderiv ℝ (fderiv ℝ F) q.1 ((0 : ℝ), b i) ((0 : ℝ), b j) := by
      rw [hw]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [Matrix.of_apply, hhess, mul_neg, Finset.sum_neg_distrib]
    linarith
  have key := sum_mul_nonneg_of_posDef _ _ hPd hquad
  simp only [Matrix.of_apply, mul_neg, Finset.sum_neg_distrib] at key
  linarith

end Chart

end Shi
end Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
