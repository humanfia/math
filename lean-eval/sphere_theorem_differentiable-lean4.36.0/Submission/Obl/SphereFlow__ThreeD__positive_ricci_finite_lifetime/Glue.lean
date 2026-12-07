import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Germ
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.LinAlg
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Calc
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Smooth
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Bridge
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.MaxPrinciple

/-!
# Assembly: the scalar curvature of the flow in coordinates
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

section Bilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous bilinear form on a fibre `E` as a bilinear map. -/
def bil (G : E →L[ℝ] E →L[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => G v w) (fun v v' w => by simp) (fun c v w => by simp)
    (fun v w w' => by simp) (fun c v w => by simp)

@[simp] lemma bil_apply (G : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) : bil G v w = G v w := rfl

variable {M : Type*}

/-- The Ricci form of a curvature tensor as a bilinear map. -/
noncomputable def ricBil (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => ricInt R x v w)
    (fun v v' w => by
      simp only [ricInt, ← map_add]; congr 1; ext u; simp)
    (fun c v w => by
      simp only [ricInt, smul_eq_mul]; rw [← smul_eq_mul, ← LinearMap.map_smul]; congr 1
      ext u; simp)
    (fun v w w' => by
      simp only [ricInt, ← map_add])
    (fun c v w => by
      simp only [ricInt, smul_eq_mul]; rw [← smul_eq_mul, ← LinearMap.map_smul]; congr 1
      ext u; simp)

@[simp] lemma ricBil_apply (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M) (v w : E) :
    ricBil R x v w = ricInt R x v w := rfl

lemma ricInt_add_left (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M) (v v' w : E) :
    ricInt R x (v + v') w = ricInt R x v w + ricInt R x v' w :=
  LinearMap.map_add₂ (ricBil R x) v v' w

lemma ricInt_add_right (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M) (v w w' : E) :
    ricInt R x v (w + w') = ricInt R x v w + ricInt R x v w' :=
  (ricBil R x v).map_add w w'

end Bilinear

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I] [T2Space M]
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
  (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))

variable (I) in
/-- The domain `[0, ∞) × target` of the chart at `x₀`. -/
noncomputable def dom (x₀ : M) : Set (ℝ × E) := Ici (0 : ℝ) ×ˢ (extChartAt I x₀).target

/-- The metric coefficients in the chart at `x₀`. -/
noncomputable def gco (x₀ : M) : Fin n → Fin n → ℝ × E → ℝ :=
  fun i j p => coordMetric g x₀ p (b i) (b j)

variable (I) in
/-- The spatial partial derivatives on the domain of the chart at `x₀`. -/
noncomputable def Dco (x₀ : M) : Fin n → (ℝ × E → ℝ) → ℝ × E → ℝ :=
  fun k => pd (dom I x₀) ((0 : ℝ), b k)

/-- The scalar curvature of the flow at `x` and time `t`. -/
noncomputable def Sint (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (t : ℝ) (x : M) : ℝ :=
  traceForm b (fun v w => (g t).inner x v w) (fun v w => ricInt (R t) x v w)

lemma isOpen_target (x₀ : M) : IsOpen (extChartAt I x₀).target :=
  isOpen_extChartAt_target x₀

lemma uniqueDiffOn_dom (x₀ : M) : UniqueDiffOn ℝ (dom I x₀) :=
  (uniqueDiffOn_Ici 0).prod (isOpen_target x₀).uniqueDiffOn

lemma mem_source_of_mem_target {x₀ : M} {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := by
  have := (extChartAt I x₀).map_target hy
  simpa using this

lemma gco_symm (x₀ : M) (i j : Fin n) (p : ℝ × E) : gco b g x₀ i j p = gco b g x₀ j i p :=
  (g p.1).symm _ _ _

lemma gco_eq_frame (x₀ : M) (t : ℝ) {q : M} (hq : q ∈ (chartAt H x₀).source) (i j : Fin n) :
    gco b g x₀ i j (t, extChartAt I x₀ q) =
      (g t).inner q (frameBasis (I := I) b x₀ q hq i) (frameBasis (I := I) b x₀ q hq j) := by
  have hq' : q ∈ (extChartAt I x₀).source := by simpa using hq
  simp only [gco, coordMetric, coordMetric1, frameBasis_apply]
  rw [(extChartAt I x₀).left_inv hq']

lemma gram_frame_posDef (x₀ : M) (t : ℝ) {q : M} (hq : q ∈ (chartAt H x₀).source) :
    (Matrix.of fun i j => gco b g x₀ i j (t, extChartAt I x₀ q)).PosDef := by
  have h := gram_posDef (frameBasis (I := I) b x₀ q hq) (bil (E := E) ((g t).inner q)) (fun v w => (g t).symm q v w)
    (fun v hv => (g t).pos q v hv)
  convert h using 1
  ext i j
  simp only [Matrix.of_apply]
  exact gco_eq_frame b g x₀ t hq i j

lemma gram_posDef_of_mem (x₀ : M) {p : ℝ × E} (hp : p.2 ∈ (extChartAt I x₀).target) :
    (Matrix.of fun i j => gco b g x₀ i j p).PosDef := by
  obtain ⟨t, y⟩ := p
  have hq := mem_source_of_mem_target hp
  have h := gram_frame_posDef b g x₀ t hq
  rwa [(extChartAt I x₀).right_inv hp] at h

lemma det_ne_zero_of_mem (x₀ : M) {p : ℝ × E} (hp : p.2 ∈ (extChartAt I x₀).target) :
    (Matrix.of fun i j => gco b g x₀ i j p).det ≠ 0 :=
  (gram_posDef_of_mem b g x₀ hp).det_pos.ne'

lemma det_ne_zero_dom (x₀ : M) : ∀ p ∈ dom I x₀, (Matrix.of fun i j => gco b g x₀ i j p).det ≠ 0 :=
  fun _ hp => det_ne_zero_of_mem b g x₀ hp.2

variable (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (Set.prod (Ici (0 : ℝ)) Set.univ))

include hsm in
lemma gco_contDiffOn (x₀ : M) (i j : Fin n) : ContDiffOn ℝ ∞ (gco b g x₀ i j) (dom I x₀) :=
  coordMetric_contDiffOn g (Ici 0) hsm x₀ (b i) (b j)

include hsm in
lemma Sco_contDiffOn (x₀ : M) :
    ContDiffOn ℝ ∞ (scal (Dco I b x₀) (gco b g x₀) (invMat (gco b g x₀))) (dom I x₀) :=
  scal_contDiffOn (uniqueDiffOn_dom x₀) b (gco_contDiffOn b g hsm x₀) (det_ne_zero_dom b g x₀)

variable (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
  (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
  (hcs : ∀ t, 0 ≤ t → CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞))
  (htor : ∀ t, 0 ≤ t → (c t).torsion = 0)
  (hmet : ∀ t, 0 ≤ t → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk (g t)) (c t))
  (hR : ∀ t, 0 ≤ t → ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) →
      ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x)

omit [T2Space M] in
lemma ricci_apply_point {d : Fin n → (ℝ × E → ℝ) → ℝ × E → ℝ}
    {G P : Fin n → Fin n → ℝ × E → ℝ} (j k : Fin n) (p : ℝ × E) :
    ricci d G P j k p = ∑ i, ∑ l, P i l p * riemLow d G P i j k l p := by
  simp [ricci, Finset.sum_apply]

omit [T2Space M] in
lemma scal_apply_point {d : Fin n → (ℝ × E → ℝ) → ℝ × E → ℝ}
    {G P : Fin n → Fin n → ℝ × E → ℝ} (p : ℝ × E) :
    scal d G P p = ∑ j, ∑ k, P j k p * ricci d G P j k p := by
  simp [scal, Finset.sum_apply]

include hsm hcs htor hmet hR in
/-- The Ricci form on the coordinate frame is the coordinate Ricci tensor. -/
lemma ricInt_frame (x₀ : M) {t : ℝ} (ht : 0 ≤ t) {q : M} (hq : q ∈ (chartAt H x₀).source)
    (j k : Fin n) :
    ricInt (R t) q (frameMap I x₀ q (b j)) (frameMap I x₀ q (b k)) =
      ricci (Dco I b x₀) (gco b g x₀) (invMat (gco b g x₀)) j k (t, extChartAt I x₀ q) := by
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
  have hslice := slice_contMDiff g (Ici 0) hsm (show t ∈ Ici (0 : ℝ) from ht)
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
  exact riemLow_slice (isOpen_target x₀) b (gco_contDiffOn b g hsm x₀) (det_ne_zero_dom b g x₀)
    ht hy i j k l

include hsm hcs htor hmet hR in
/-- The scalar curvature in coordinates. -/
lemma Sint_eq (x₀ : M) {t : ℝ} (ht : 0 ≤ t) {q : M} (hq : q ∈ (chartAt H x₀).source) :
    Sint b g R t q =
      scal (Dco I b x₀) (gco b g x₀) (invMat (gco b g x₀)) (t, extChartAt I x₀ q) := by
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
  exact ricInt_frame b g hsm c R hcs htor hmet hR x₀ ht hq j k

variable (hev : ∀ t, 0 ≤ t → ∀ x (v : TangentSpace I x),
    HasDerivWithinAt (fun s => (g s).inner x v v)
      (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ici 0) t)

include hsm hcs htor hmet hR hev in
/-- The Ricci flow equation in coordinates. -/
lemma gco_flow (x₀ : M) : ∀ p ∈ dom I x₀, ∀ i j,
    pd (dom I x₀) ((1 : ℝ), (0 : E)) (gco b g x₀ i j) p =
      -(ricci (Dco I b x₀) (gco b g x₀) (invMat (gco b g x₀)) i j p
        + ricci (Dco I b x₀) (gco b g x₀) (invMat (gco b g x₀)) j i p) := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩ i j
  have ht' : (0 : ℝ) ≤ t := ht
  set q := (extChartAt I x₀).symm y with hqdef
  have hq : q ∈ (chartAt H x₀).source := mem_source_of_mem_target hy
  have hyq : extChartAt I x₀ q = y := (extChartAt I x₀).right_inv hy
  have h1 := pd_time_hasDerivWithinAt (isOpen_target x₀) ht' hy
    ((gco_contDiffOn b g hsm x₀ i j).differentiableOn (by simp) _ ⟨ht, hy⟩)
  let τ : E →L[ℝ] E := frameMap I x₀ q
  have hQ : ∀ v : E, HasDerivWithinAt (fun s => (g s).inner q (τ v) (τ v))
      (-2 * ricInt (R t) q (τ v) (τ v)) (Ici 0) t := fun v => hev t ht' q (τ v)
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
      (-(ricInt (R t) q (τ (b i)) (τ (b j)) + ricInt (R t) q (τ (b j)) (τ (b i)))) (Ici 0) t := by
    rw [hpol]
    have := (((hQ (b i + b j)).sub (hQ (b i))).sub (hQ (b j))).const_mul (1 / 2 : ℝ)
    convert this using 1
    have h1 : τ (b i + b j) = τ (b i) + τ (b j) := map_add τ _ _
    rw [h1, ricInt_add_left, ricInt_add_right, ricInt_add_right]
    ring
  have huniq : pd (dom I x₀) ((1 : ℝ), (0 : E)) (gco b g x₀ i j) (t, y) = _ :=
    (uniqueDiffOn_Ici (0 : ℝ) t ht').eq_deriv _ h1 h2
  have e1 := ricInt_frame b g hsm c R hcs htor hmet hR x₀ ht' hq i j
  have e2 := ricInt_frame b g hsm c R hcs htor hmet hR x₀ ht' hq j i
  rw [huniq, ← hyq]
  change -(ricInt (R t) q (frameMap I x₀ q (b i)) (frameMap I x₀ q (b j))
    + ricInt (R t) q (frameMap I x₀ q (b j)) (frameMap I x₀ q (b i))) = _
  rw [e1, e2]

omit [T2Space M] in
lemma lap_apply_point {d : Fin n → (ℝ × E → ℝ) → ℝ × E → ℝ}
    {G P : Fin n → Fin n → ℝ × E → ℝ} (f : ℝ × E → ℝ) (p : ℝ × E) :
    lap d G P f p = ∑ i, ∑ j, P i j p * (d i (d j f) p - ∑ k, christ d G P k i j p * d k f p) := by
  simp [lap, Finset.sum_apply]

omit [T2Space M] in
lemma ricSq_apply_point {d : Fin n → (ℝ × E → ℝ) → ℝ × E → ℝ}
    {G P : Fin n → Fin n → ℝ × E → ℝ} (p : ℝ × E) :
    ricSq d G P p = ∑ i, ∑ j, ∑ a, ∑ c, P i a p * P j c p * ricci d G P i j p * ricci d G P a c p := by
  simp [ricSq, Finset.sum_apply]

include hsm hcs htor hmet hR in
lemma Sint_continuousOn :
    ContinuousOn (fun p : ℝ × M => Sint b g R p.1 p.2) (Ici 0 ×ˢ univ) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩
  have hW : IsOpen (univ ×ˢ (chartAt H x₀).source : Set (ℝ × M)) :=
    isOpen_univ.prod (chartAt H x₀).open_source
  have hmem : (t₀, x₀) ∈ (univ ×ˢ (chartAt H x₀).source : Set (ℝ × M)) :=
    ⟨trivial, mem_chart_source H x₀⟩
  rw [← continuousWithinAt_inter (hW.mem_nhds hmem)]
  have hF : ContinuousOn (fun p : ℝ × M => (p.1, extChartAt I x₀ p.2))
      ((Ici 0 ×ˢ univ) ∩ (univ ×ˢ (chartAt H x₀).source)) :=
    continuousOn_fst.prodMk ((continuousOn_extChartAt x₀).comp continuousOn_snd
      (fun p hp => by simpa using hp.2.2))
  have hmaps : MapsTo (fun p : ℝ × M => (p.1, extChartAt I x₀ p.2))
      ((Ici 0 ×ˢ univ) ∩ (univ ×ˢ (chartAt H x₀).source)) (dom I x₀) :=
    fun p hp => ⟨hp.1.1, (extChartAt I x₀).map_source (by simpa using hp.2.2)⟩
  have hc := (Sco_contDiffOn b g hsm x₀).continuousOn.comp hF hmaps
  refine (hc (t₀, x₀) ⟨⟨ht₀, trivial⟩, hmem⟩).congr (fun p hp => ?_) ?_
  · exact Sint_eq b g hsm c R hcs htor hmet hR x₀ hp.1.1 hp.2.2
  · exact Sint_eq b g hsm c R hcs htor hmet hR x₀ ht₀ (mem_chart_source H x₀)

omit [T2Space M] in
lemma Sint_pos_zero (hn : 0 < n)
    (hpos : ∀ x (v : TangentSpace I x), v ≠ 0 → 0 < LinearMap.trace ℝ E (((R 0 x).flip v).flip v))
    (x : M) : 0 < Sint b g R 0 x :=
  traceForm_pos hn b (bil (E := E) ((g 0).inner x)) (fun v w => (g 0).symm x v w)
    (fun v hv => (g 0).pos x v hv) (ricBil (R 0) x) (fun v hv => hpos x v hv)

include hsm hcs htor hmet hR hev in
/-- At a spatial minimum of the scalar curvature, its time derivative is at least `(2/3) S²`. -/
lemma Sint_min (hn3 : n = 3) {t : ℝ} (ht : 0 < t) (x : M)
    (hmin : ∀ y, Sint b g R t x ≤ Sint b g R t y) :
    ∃ d, HasDerivAt (fun s => Sint b g R s x) d t ∧ (2 / 3 : ℝ) * Sint b g R t x ^ 2 ≤ d := by
  set f := scal (Dco I b x) (gco b g x) (invMat (gco b g x)) with hf
  set y₀ := extChartAt I x x with hy₀def
  have hy₀ : y₀ ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hfs := Sco_contDiffOn b g hsm x
  have hU := isOpen_target (I := I) x
  have hxs : x ∈ (chartAt H x).source := mem_chart_source H x
  have hSx : Sint b g R t x = f (t, y₀) := Sint_eq b g hsm c R hcs htor hmet hR x ht.le hxs
  have hlocmin : IsLocalMin (fun y => f (t, y)) y₀ := by
    filter_upwards [hU.mem_nhds hy₀] with y hy
    have hq := mem_source_of_mem_target hy
    have h1 := Sint_eq b g hsm c R hcs htor hmet hR x ht.le hq
    rw [(extChartAt I x).right_inv hy] at h1
    rw [← hSx]
    change Sint b g R t x ≤ f (t, y)
    rw [hf, ← h1]
    exact hmin _
  have hs : dom I x ∈ 𝓝 (t, y₀) := prod_mem_nhds (Ici_mem_nhds ht) (hU.mem_nhds hy₀)
  have hevo : pd (dom I x) ((1 : ℝ), (0 : E)) f (t, y₀) =
      lap (Dco I b x) (gco b g x) (invMat (gco b g x)) f (t, y₀)
        + 2 * ricSq (Dco I b x) (gco b g x) (invMat (gco b g x)) (t, y₀) :=
    scal_evolution_at (dom I x) (t, y₀) hs b (gco b g x) (gco_contDiffOn b g hsm x)
    (fun i j p _ => gco_symm b g x i j p) (det_ne_zero_dom b g x)
    (gco_flow b g hsm c R hcs htor hmet hR hev x)
  refine ⟨pd (dom I x) ((1 : ℝ), (0 : E)) f (t, y₀), ?_, ?_⟩
  · have h := hasDerivAt_time hU hfs ht hy₀
    apply h.congr_of_eventuallyEq
    filter_upwards [Ici_mem_nhds ht] with s hs'
    exact Sint_eq b g hsm c R hcs htor hmet hR x hs' hxs
  · rw [hevo, hSx]
    have hPd : (Matrix.of fun i j => invMat (gco b g x) i j (t, y₀)).PosDef := by
      have h := (gram_posDef_of_mem b g x (p := (t, y₀)) hy₀).inv
      convert h using 1
      ext i j
      rfl
    have hgrad : ∀ k, Dco I b x k f (t, y₀) = 0 := fun k =>
      pd_eq_zero_of_isLocalMin hU hfs ht hy₀ hlocmin (b k)
    have hlap : 0 ≤ lap (Dco I b x) (gco b g x) (invMat (gco b g x)) f (t, y₀) := by
      rw [lap_apply_point]
      simp only [hgrad, mul_zero, Finset.sum_const_zero, sub_zero]
      exact sum_mul_nonneg_of_posDef _ (Matrix.of fun i j => Dco I b x i (Dco I b x j f) (t, y₀))
        hPd (fun cc => hessian_nonneg_of_isLocalMin hU b hfs ht hy₀ hlocmin cc)
    have hQ : (Matrix.of fun i j =>
        ricci (Dco I b x) (gco b g x) (invMat (gco b g x)) i j (t, y₀)).IsSymm := by
      ext i j
      exact (ricci_symm_at (dom I x) (t, y₀) hs b (gco b g x) (gco_contDiffOn b g hsm x)
        (fun i j p _ => gco_symm b g x i j p) (det_ne_zero_dom b g x) j i)
    have hsq := sq_trace_le _ _ hPd hQ
    simp only [Matrix.of_apply] at hsq
    have hn' : (n : ℝ) = 3 := by exact_mod_cast hn3
    rw [hn'] at hsq
    have hfS : f (t, y₀) = ∑ j, ∑ k, invMat (gco b g x) j k (t, y₀) *
        ricci (Dco I b x) (gco b g x) (invMat (gco b g x)) j k (t, y₀) := scal_apply_point _
    rw [hfS, ricSq_apply_point]
    nlinarith [hlap, hsq]

end Flow

end Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
