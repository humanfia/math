import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Fixed Clifford disk and its return to round spheres. Functions on ambient
coordinate spaces describe embedded level sets, including the collapsed face. -/
set_option autoImplicit false

namespace CliffordGaussianReturn
open Set MeasureTheory Filter
open scoped Topology ENNReal
open scoped ContDiff
noncomputable section
abbrev E (ι : Type) := ι → ℝ
abbrev X := E (Fin 5)
abbrev W (k : ℕ) := E (Fin 5 ⊕ Fin k)

section Coordinates
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def dot (x y : E ι) := ∑ i, x i * y i
def axis (i : ι) : E ι := Pi.single i 1
def grad (f : E ι → ℝ) (x : E ι) : E ι := fun i => fderiv ℝ f x (axis i)
-- |Df|² Δf - Hess f(Df,Df) = |Df|³ div(Df/|Df|).
def curvature (f : E ι → ℝ) (x : E ι) : ℝ :=
  let g := grad f x
  dot g g * (∑ i, fderiv ℝ (grad f) x (axis i) i) - dot g (fderiv ℝ (grad f) x g)
end Coordinates

def sameBlocks (x y : X) : Prop :=
  x 0 ^ 2 + x 1 ^ 2 = y 0 ^ 2 + y 1 ^ 2 ∧
  x 2 ^ 2 + x 3 ^ 2 = y 2 ^ 2 + y 3 ^ 2 ∧ x 4 = y 4
def swap (x : X) : X := ![x 2, x 3, x 0, x 1, -x 4]
def collar (f : X → ℝ) : Prop :=
  ∃ (δ : ℝ) (h : ℝ × X → ℝ), 0 < δ ∧ ContDiff ℝ ∞ h ∧
    (∃ y, dot y y = 1 ∧ h (0, y) = 0) ∧
    (∀ y, dot y y = 1 → h (0, y) = 0 →
      ∃ v, dot y v = 0 ∧ fderiv ℝ (fun u => h (0, u)) y v ≠ 0) ∧
    ∀ r : ℝ, 0 < r → r⁻¹ ^ 2 < δ → ∀ y, dot y y = 1 →
      (h (r⁻¹ ^ 2, y) = 0 ↔ f (r • y) = 0)
def disk (f : X → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ (∀ x y, sameBlocks x y → f x = f y) ∧
  (∀ x, f (swap x) = -f x) ∧ (∃ x, f x = 0 ∧ x 4 ≠ 0) ∧
  (∀ x, f x = 0 →
    let g := grad f x
    0 < dot g g ∧ curvature f x = dot g g * dot x g) ∧
  (∃ F : E (Fin 4) → X, ContDiff ℝ ∞ F ∧ Topology.IsEmbedding F ∧
    (∀ x, Function.Injective (fderiv ℝ F x)) ∧ range F = {x | f x = 0}) ∧ collar f

def partX {k : ℕ} (u : W k) : X := fun i => u (.inl i)
def partZ {k : ℕ} (u : W k) : E (Fin k) := fun i => u (.inr i)
def cone (k : ℕ) (B : W k → ℝ) : Prop :=
  ContDiffOn ℝ ∞ B {0}ᶜ ∧ (∀ u (a : ℝ), 0 < a → B (a • u) = a * B u) ∧
  (∀ u v, sameBlocks (partX u) (partX v) → dot (partZ u) (partZ u) = dot (partZ v) (partZ v) →
    B u = B v) ∧ (∀ u, B (Sum.elim (swap (partX u)) (partZ u)) = -B u) ∧
  (∀ u, u ≠ 0 → B u = 0 → 0 < dot (grad B u) (grad B u) ∧ curvature B u = 0) ∧
  (∃ u, u ≠ 0 ∧ B u = 0 ∧ partX u 4 ≠ 0) ∧
  ∃ F : E (Fin (k+4)) → W k, ContDiffOn ℝ ∞ F {0}ᶜ ∧ Function.Injective F ∧
    (∀ x, dot (F x) (F x) = dot x x) ∧
    (∀ x, x ≠ 0 → Function.Injective (fderiv ℝ F x)) ∧ range F = {u | B u = 0}

def chart (k : ℕ) (x : X) : W k :=
  Sum.elim x (fun i => if i.val = 0 then Real.sqrt ((k : ℝ) - 1) else 0)

-- Use the Euclidean metric for Hausdorff area. Within each dimension the
-- Hausdorff normalization cancels against the equator or the Gaussian plane.
def linkMass (k : ℕ) (B : W k → ℝ) : ℝ≥0∞ :=
  let μ : Measure (EuclideanSpace ℝ (Fin 5 ⊕ Fin k)) := Measure.hausdorffMeasure (k + 3 : ℕ)
  μ {u | ‖u‖ = 1 ∧ B u.ofLp = 0}
def sphereArea (k : ℕ) (B : W k → ℝ) : ℝ≥0∞ :=
  linkMass k B / linkMass k (fun u => partX u 4)
def gaussianMass (f : X → ℝ) : ℝ≥0∞ :=
  let μ : Measure (EuclideanSpace ℝ (Fin 5)) := Measure.hausdorffMeasure 4
  ∫⁻ x in {x | f x.ofLp = 0}, ENNReal.ofReal (Real.exp (-‖x‖^2 / 2)) ∂μ
def gaussianArea (f : X → ℝ) : ℝ≥0∞ := gaussianMass f / gaussianMass (fun x => x 4)

/-- Once the disk, the whole signed tail and the mass test pass, a refutation
must exhibit one compact derivative test that fails arbitrarily far out. -/
theorem refutation_iff :
    (¬ ∃ (f : X → ℝ) (k₀ : ℕ) (B : (k : ℕ) → W k → ℝ)
      (g : ℕ → X → ℝ), disk f ∧ 2 ≤ k₀ ∧
      (∀ k ≥ k₀, cone k (B k) ∧ ContDiff ℝ ∞ (g k) ∧
        (∀ x, (g k x = 0 ↔ B k (chart k x) = 0) ∧ (g k x < 0 ↔ B k (chart k x) < 0))) ∧
      (gaussianArea f < ⊤ ∧ Tendsto (fun k => sphereArea k (B k)) atTop (𝓝 (gaussianArea f))) ∧
      ∀ C : Set X, IsCompact C → ∀ j : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ C, ‖iteratedFDeriv ℝ j (g k) x - iteratedFDeriv ℝ j f x‖ < ε) ↔
    ∀ (f : X → ℝ) (k₀ : ℕ) (B : (k : ℕ) → W k → ℝ) (g : ℕ → X → ℝ),
      disk f → 2 ≤ k₀ →
      (∀ k ≥ k₀, cone k (B k) ∧ ContDiff ℝ ∞ (g k) ∧
        (∀ x, (g k x = 0 ↔ B k (chart k x) = 0) ∧ (g k x < 0 ↔ B k (chart k x) < 0))) →
      (gaussianArea f < ⊤ ∧ Tendsto (fun k => sphereArea k (B k)) atTop (𝓝 (gaussianArea f))) →
      ∃ C : Set X, IsCompact C ∧ ∃ (j : ℕ) (ε : ℝ), 0 < ε ∧
        ∀ K : ℕ, ∃ k ≥ K, ∃ x ∈ C, ε ≤ ‖iteratedFDeriv ℝ j (g k) x - iteratedFDeriv ℝ j f x‖ := by
  simp only [not_exists, not_and, not_forall, exists_prop, not_lt]

/-! ## Scale and sign check

The coordinate space `X` uses the Pi norm; `dot x x`, not `‖x‖ ^ 2` in that
space, is the Euclidean squared radius. -/

private theorem grad_quad :
    grad (fun x : X => dot x x - 4) = fun x => (2 : ℝ) • x := by
  funext x i
  have h (j : Fin 5) := hasFDerivAt_apply (𝕜 := ℝ) j x
  have d := (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (h j).fun_mul (h j))).sub_const 4
  unfold grad dot
  rw [d.fderiv]
  simp [axis, Pi.single_apply, two_mul, Finset.sum_add_distrib]

/-- For the weight `exp (-|x|²/2)`, the radius-two sphere is regular and
both sides of the exact shrinker equation are 128. -/
theorem sanity_sphere2_shrinker (x : X) (hx : dot x x = 4) :
    let f := fun y : X => dot y y - 4
    let g := grad f x
    0 < dot g g ∧ curvature f x = 128 ∧ curvature f x = dot g g * dot x g := by
  have d : HasFDerivAt (fun y : X => (2 : ℝ) • y)
      ((2 : ℝ) • ContinuousLinearMap.id ℝ X) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_smul (2 : ℝ)
  have h (y z : X) (a : ℝ) : dot y (a • z) = a * dot y z := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h' (y z : X) (a : ℝ) : dot (a • y) z = a * dot y z := by
    simp [dot, Finset.mul_sum, mul_assoc]
  dsimp only
  unfold curvature
  rw [grad_quad, d.fderiv]
  norm_num [smul_apply, axis, h, h', hx]

/-- The flat model has a regular equatorial link even at inverse radius zero. -/
theorem sanity_plane_collar : collar (fun x : X => x 4) := by
  refine ⟨1, fun p => p.2 4, zero_lt_one, by fun_prop, ⟨axis 0, ?_⟩, ?_, ?_⟩
  · simp [dot, axis, Pi.single_apply]
  · intro y _ hy
    refine ⟨axis 4, by simpa [dot, axis, Pi.single_apply] using hy, ?_⟩
    rw [(hasFDerivAt_apply (𝕜 := ℝ) 4 y).fderiv]
    simp [axis]
  · intro r hr _ y _
    simp [hr.ne']

/-- The equator passes every `cone` test except the off-equator witness. -/
theorem sanity_equator (k : ℕ) :
    let B : W k → ℝ := fun u => partX u 4
    ContDiffOn ℝ ∞ B {0}ᶜ ∧ (∀ u (a : ℝ), 0 < a → B (a • u) = a * B u) ∧
    (∀ u v, sameBlocks (partX u) (partX v) → dot (partZ u) (partZ u) = dot (partZ v) (partZ v) →
      B u = B v) ∧ (∀ u, B (Sum.elim (swap (partX u)) (partZ u)) = -B u) ∧
    (∀ u, u ≠ 0 → B u = 0 → 0 < dot (grad B u) (grad B u) ∧ curvature B u = 0) ∧
    (¬ ∃ u, u ≠ 0 ∧ B u = 0 ∧ partX u 4 ≠ 0) ∧
    ∃ F : E (Fin (k+4)) → W k, ContDiffOn ℝ ∞ F {0}ᶜ ∧ Function.Injective F ∧
      (∀ x, dot (F x) (F x) = dot x x) ∧
      (∀ x, x ≠ 0 → Function.Injective (fderiv ℝ F x)) ∧ range F = {u | B u = 0} := by
  intro B
  let i : Fin 5 ⊕ Fin k := .inl 4
  refine ⟨by unfold B partX; fun_prop, fun _ _ _ => rfl, fun _ _ h _ => h.2.2,
    fun _ => rfl, ?_, fun ⟨_, _, h, hn⟩ => hn h, ?_⟩
  · have hg : grad B = fun _ => axis i := by
      funext x j
      change fderiv ℝ (fun u : W k => u i) x (axis j) = _
      rw [(hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv]
      simp [axis, Pi.single_apply, eq_comm]
    intro u _ _
    simp [curvature, hg, dot, axis, Pi.single_apply]
  · -- Insert a zero in coordinate `i`, preserving every other coordinate.
    let e : Fin (k+4) ≃ {j // j ≠ i} := Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl (fun j => j = i)]
      simp
      omega)
    let F : E (Fin (k+4)) →L[ℝ] W k := ContinuousLinearMap.pi fun j =>
      if h : j ≠ i then ContinuousLinearMap.proj (e.symm ⟨j, h⟩) else 0
    have val (x : E (Fin (k+4))) (j : Fin (k+4)) : F x (e j) = x j := by
      simp [F, (e j).property]
    have inj : Function.Injective F := by
      intro x y h
      funext j
      rw [← val x j, ← val y j, h]
    refine ⟨F, F.contDiff.contDiffOn, inj, ?_, fun x _ => by rw [F.fderiv]; exact inj, ?_⟩
    · intro x
      symm
      apply Fintype.sum_of_injective (fun j => (e j).val) (Subtype.val_injective.comp e.injective)
      · intro j hj
        by_cases h : j = i
        · simp [h, F]
        · exact (hj ⟨e.symm ⟨j, h⟩, by simp⟩).elim
      · intro j
        rw [val]
    · ext u
      change (∃ x, F x = u) ↔ u i = 0
      constructor
      · rintro ⟨x, rfl⟩
        simp [F]
      · intro hu
        refine ⟨fun j => u (e j), ?_⟩
        funext j
        by_cases h : j = i
        · simp [h, F, hu]
        · simp [F, h]

private theorem curvature_diagonal {ι : Type} [Fintype ι] [DecidableEq ι]
    (a u : E ι) :
    curvature (fun x => ∑ i, a i * (x i * x i)) u =
      (∑ i, (2 * a i) ^ 2 * (u i * u i)) * (∑ i, 2 * a i) -
        ∑ i, (2 * a i) ^ 3 * (u i * u i) := by
  let D : E ι →L[ℝ] E ι := ContinuousLinearMap.pi fun i =>
    (2 * a i) • ContinuousLinearMap.proj i
  have hg : grad (fun x : E ι => ∑ i, a i * (x i * x i)) = D := by
    funext x i
    have h (j : ι) := hasFDerivAt_apply (𝕜 := ℝ) j x
    have d := HasFDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => ((h j).fun_mul (h j)).const_mul (a j))
    unfold grad
    rw [d.fderiv]
    simp [D, axis, Pi.single_apply, mul_ite, ← two_mul, mul_assoc]
  unfold curvature
  rw [hg, D.fderiv]
  simp only [dot, D, ContinuousLinearMap.pi_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, axis, Pi.single_eq_same, mul_one]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- The Clifford product cone is minimal and its chart section is precisely
the radius-two sphere. This tests the scale, not the signed disk topology. -/
theorem sanity_clifford_cone (k : ℕ) (hk : 2 ≤ k) :
    let Q : W k → ℝ := fun u =>
      ((k : ℝ) - 1) * dot (partX u) (partX u) - 4 * dot (partZ u) (partZ u)
    (∀ u, Q u = 0 → curvature Q u = 0) ∧ ∀ x : X, Q (chart k x) = 0 ↔ dot x x = 4 := by
  intro Q
  let q := (k : ℝ) - 1
  have hq : 0 < q := sub_pos.mpr (by exact_mod_cast show 1 < k by omega)
  constructor
  · let a : W k := Sum.elim (fun _ => q) (fun _ => -4)
    have eq : Q = fun u => ∑ i, a i * (u i * u i) := by
      funext u
      simp [Q, dot, partX, partZ, Fintype.sum_sum_type, a, q, ← Finset.mul_sum, sub_eq_add_neg]
    intro u hu
    rw [eq, curvature_diagonal]
    simp only [a, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, q]
    unfold Q dot partX partZ at hu
    linear_combination -32 * ((k : ℝ) - 1) * hu
  · intro x
    let i : Fin k := ⟨0, by omega⟩
    have hz : dot (partZ (chart k x)) (partZ (chart k x)) = q := by
      unfold dot
      rw [Finset.sum_eq_single i]
      · exact Real.mul_self_sqrt hq.le
      · intro j _ hj
        have h : j.val ≠ 0 := fun e => hj (Fin.ext e)
        simp [partZ, chart, h]
      · simp
    unfold Q
    rw [hz]
    change q * dot x x - 4 * q = 0 ↔ _
    rw [mul_comm 4, ← mul_sub, mul_eq_zero, or_iff_right hq.ne', sub_eq_zero]

/-! ## Reference masses

Identify each coordinate plane with a Euclidean subspace. Its intrinsic
top-dimensional Hausdorff measure is Haar, and the inclusion is isometric. -/

open Module Metric
open scoped RealInnerProductSpace

private theorem coordinate_plane {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (n : ℕ) (hn : Fintype.card ι = n + 1) :
    ∃ P : Submodule ℝ (EuclideanSpace ℝ ι), finrank ℝ P = n ∧
      ∀ x : EuclideanSpace ℝ ι, x ∈ P ↔ x i = 0 := by
  let v : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  have hv : v ≠ 0 := by simp [v]
  have : Fact (finrank ℝ (EuclideanSpace ℝ ι) = n + 1) := ⟨by simpa using hn⟩
  refine ⟨(ℝ ∙ v)ᗮ, Submodule.finrank_orthogonal_span_singleton hv, fun x => ?_⟩
  simp [Submodule.mem_orthogonal_singleton_iff_inner_left, v, EuclideanSpace.inner_single_right]

private theorem gaussian_integral {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (hd : finrank ℝ V = 4) :
    let μ : Measure V := Measure.hausdorffMeasure 4
    let m := ∫⁻ x : V, ENNReal.ofReal (Real.exp (-‖x‖^2 / 2)) ∂μ
    0 < m ∧ m < ⊤ := by
  intro μ m
  have : μ.IsAddHaarMeasure := by
    have : μ = Measure.hausdorffMeasure (finrank ℝ V) := by simp [μ, hd]
    rw [this]
    infer_instance
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  constructor
  · unfold m
    rw [lintegral_pos_iff_support (by fun_prop)]
    apply Measure.measure_pos_of_mem_nhds μ (x := 0)
    exact Filter.Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  · apply Integrable.lintegral_lt_top
    apply (integrable_fun_norm_addHaar μ (f := fun y => Real.exp (-y^2 / 2))).2
    simp only [hd, Nat.reduceSub, smul_eq_mul]
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
      (s := (3 : ℕ)) (by norm_num)
    simp only [Real.rpow_natCast] at h
    convert h using 2
    ring_nf

/-- The reference plane has strictly positive, finite weighted four-area. -/
theorem gaussianMass_plane :
    0 < gaussianMass (fun x => x 4) ∧ gaussianMass (fun x => x 4) < ⊤ := by
  obtain ⟨P, hP, hp⟩ := coordinate_plane (4 : Fin 5) 4 (by simp)
  have hr : {x : EuclideanSpace ℝ (Fin 5) | x.ofLp 4 = 0} = range P.subtype := by
    ext x
    simp [← hp]
  have hi : Isometry P.subtype := isometry_subtype_coe
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 5) =>
      ENNReal.ofReal (Real.exp (-‖x‖^2 / 2))) := by fun_prop
  simp only [gaussianMass, hr, ← hi.map_hausdorffMeasure (.inl (by norm_num : (0 : ℝ) ≤ 4)),
    lintegral_map hm hi.continuous.measurable]
  exact gaussian_integral hP

theorem gaussianArea_plane : gaussianArea (fun x => x 4) = 1 :=
  ENNReal.div_self gaussianMass_plane.1.ne' gaussianMass_plane.2.ne

section SphereMeasure

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}

private def hemi (v : V) : Set V := sphere 0 1 ∩ {x | innerSL ℝ v x ≤ 0}

-- Project away from the opposite pole. Both the projection on the closed
-- hemisphere and its inverse on the compact image are Lipschitz.
private theorem hemi_measure (hd : finrank ℝ V = n + 1) {v : V} (hv : ‖v‖ = 1) :
    0 < Measure.hausdorffMeasure n (hemi v) ∧ Measure.hausdorffMeasure n (hemi v) < ⊤ := by
  have : Fact (finrank ℝ V = n + 1) := ⟨hd⟩
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  let P := (ℝ ∙ v)ᗮ
  have hp : finrank ℝ P = n := Submodule.finrank_orthogonal_span_singleton hv0
  let A := hemi v
  let D := closedBall (0 : V) 1 ∩ {x | innerSL ℝ v x ≤ 0}
  have hc := isClosed_le (innerSL ℝ v).continuous (continuous_const (y := (0 : ℝ)))
  have ha : IsCompact A := (isCompact_sphere _ _).inter_right hc
  have hD : IsCompact D := (isCompact_closedBall _ _).inter_right hc
  have hconv : Convex ℝ D :=
    (convex_closedBall _ _).inter (convex_halfSpace_le (innerSL ℝ v).isLinear 0)
  have sub : A ⊆ D := inter_subset_inter_left _ sphere_subset_closedBall
  have diff : ContDiffOn ℝ 1 (stereoToFun v) D :=
    contDiffOn_stereoToFun.mono fun _ hx => ne_of_lt (lt_of_le_of_lt hx.2 zero_lt_one)
  obtain ⟨K, hK⟩ := diff.exists_lipschitzOnWith one_ne_zero hconv hD
  let T : Set P := stereoToFun v '' A
  have ht : IsCompact T := ha.image_of_continuousOn (diff.continuousOn.mono sub)
  let F : P → V := stereoInvFunAux v ∘ P.subtypeL
  have hF : ContDiff ℝ 1 F := contDiff_stereoInvFunAux.comp P.subtypeL.contDiff
  have hn : (0 : ℝ) ≤ n := by positivity
  constructor
  · have hT : T ∈ 𝓝 (0 : P) := by
      have hlt : innerSL ℝ v (F 0) < 0 := by
        have h0 : F 0 = -v := by
          simp [F, stereoInvFunAux, smul_smul]
        rw [h0]
        simp [hv]
      filter_upwards [((innerSL ℝ v).continuous.comp hF.continuous).continuousAt
        (gt_mem_nhds hlt)] with w hw
      have hw' : innerSL ℝ v (F w) < 0 := hw
      exact ⟨F w, ⟨stereoInvFunAux_mem hv w.property, hw'.le⟩, stereo_right_inv hv w⟩
    have hpos : 0 < Measure.hausdorffMeasure n T := by
      rw [← hp]
      exact Measure.measure_pos_of_mem_nhds _ hT
    have h := hpos.trans_le ((hK.mono sub).hausdorffMeasure_image_le hn)
    exact pos_iff_ne_zero.mpr fun hz => by rw [hz, mul_zero] at h; exact lt_irrefl _ h
  · have hsub : A ⊆ F '' T := by
      intro x hx
      have hne : x ≠ v := by
        rintro rfl
        have h : innerSL ℝ x x ≤ 0 := hx.2
        norm_num [hv] at h
      exact ⟨stereoToFun v x, mem_image_of_mem _ hx,
        congrArg Subtype.val (stereo_left_inv hv (x := ⟨x, hx.1⟩) hne)⟩
    obtain ⟨L, hL⟩ := hF.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact ht
    refine (measure_mono hsub).trans_lt ((hL.hausdorffMeasure_image_le hn).trans_lt ?_)
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hn ENNReal.coe_ne_top)
      (by rw [← hp]; exact ht.measure_lt_top)

private theorem unit_sphere_measure (hd : finrank ℝ V = n + 1) :
    0 < Measure.hausdorffMeasure n (sphere (0 : V) 1) ∧
    Measure.hausdorffMeasure n (sphere (0 : V) 1) < ⊤ := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv⟩ := exists_norm_eq V zero_le_one
  have h := hemi_measure hd hv
  have h' := hemi_measure hd (show ‖-v‖ = 1 by rw [norm_neg, hv])
  have cover : sphere (0 : V) 1 ⊆ hemi v ∪ hemi (-v) := by
    intro x hx
    rcases le_total (innerSL ℝ v x) 0 with hh | hh
    · exact Or.inl ⟨hx, hh⟩
    · exact Or.inr ⟨hx, by simpa using hh⟩
  exact ⟨h.1.trans_le (measure_mono inter_subset_left),
    (measure_mono cover).trans_lt ((measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨h.2, h'.2⟩))⟩

end SphereMeasure

/-- The reference equator has strictly positive, finite `(k+3)`-area for every `k`. -/
theorem linkMass_equator (k : ℕ) :
    0 < linkMass k (fun u => partX u 4) ∧ linkMass k (fun u => partX u 4) < ⊤ := by
  obtain ⟨P, hP, hp⟩ := coordinate_plane (Sum.inl 4 : Fin 5 ⊕ Fin k) (k + 3 + 1)
    (by simp; omega)
  have hr : {x : EuclideanSpace ℝ (Fin 5 ⊕ Fin k) | ‖x‖ = 1 ∧ partX x.ofLp 4 = 0} =
      P.subtype '' sphere (0 : P) 1 := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨x, (hp x).2 hx'⟩, by simpa using hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by simpa using hy, (hp y).1 y.property⟩
  have hi : Isometry P.subtype := isometry_subtype_coe
  unfold linkMass
  simp only [hr, hi.hausdorffMeasure_image (.inl (by positivity : (0 : ℝ) ≤ ↑(k + 3)))]
  exact unit_sphere_measure hP

theorem sphereArea_equator (k : ℕ) : sphereArea k (fun u => partX u 4) = 1 :=
  ENNReal.div_self (linkMass_equator k).1.ne' (linkMass_equator k).2.ne

end
end CliffordGaussianReturn
