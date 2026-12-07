import Submission.Obl.SphereFlow__surface_rounding.Complex.FlatChart

/-!
# Euclidean charts of a locally flat surface metric

From the local Euclidean frame of `FlatFrame.lean` at a point of the flat region, choose the two
parallel sections whose vector parts start at an orthonormal basis. Their scalar parts `a₁, a₂`
satisfy `daᵢ = ⟨·, Vᵢ⟩` with `V₁, V₂` parallel; where `V₁, V₂` stay orthonormal, the map
`z = a₁ + i a₂` has an isometric differential, and by the inverse function theorem it is a chart.
-/

open Bundle CovariantDerivative VectorField LeanEval.Geometry.SphereTheorem Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

open Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- A Euclidean chart of a locally flat metric, with its parallel orthonormal frame. -/
structure EuclidChart (x₀ : M) where
  chart : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞
  mem_source : x₀ ∈ chart.source
  frame₁ : (y : M) → TangentSpace I y
  frame₂ : (y : M) → TangentSpace I y
  smooth₁ : ContMDiffOn I I.tangent ∞ (T% frame₁) chart.source
  smooth₂ : ContMDiffOn I I.tangent ∞ (T% frame₂) chart.source
  parallel₁ : ∀ y ∈ chart.source, ∀ w : TangentSpace I y, cov frame₁ y w = 0
  parallel₂ : ∀ y ∈ chart.source, ∀ w : TangentSpace I y, cov frame₂ y w = 0
  orthonormal : ∀ y ∈ chart.source, inner ℝ (frame₁ y) (frame₁ y) = (1 : ℝ) ∧
    inner ℝ (frame₂ y) (frame₂ y) = (1 : ℝ) ∧ inner ℝ (frame₁ y) (frame₂ y) = (0 : ℝ)
  mvfderiv_eq : ∀ y ∈ chart.source, ∀ w : TangentSpace I y,
    mvfderiv I chart y w = ((inner ℝ w (frame₁ y) : ℝ) : ℂ) + ((inner ℝ w (frame₂ y) : ℝ) : ℂ) *
      Complex.I

variable [ContMDiffCovariantDerivative cov ∞]

/-- The smooth map `y ↦ a₁ y + a₂ y i`. -/
theorem contMDiffOn_complex_pair {a₁ a₂ : M → ℝ} {W : Set M}
    (h₁ : ContMDiffOn I 𝓘(ℝ) ∞ a₁ W) (h₂ : ContMDiffOn I 𝓘(ℝ) ∞ a₂ W) :
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun y ↦ (a₁ y : ℂ) + (a₂ y : ℂ) * Complex.I) W := by
  let L : ℝ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (Complex.ofRealCLM.smulRight Complex.I).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL (p : ℝ × ℝ) : L p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    simp [L]
  have hp : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ (fun y ↦ (a₁ y, a₂ y)) W := h₁.prodMk_space h₂
  have h := L.contMDiff.comp_contMDiffOn hp
  refine h.congr (fun y _ ↦ ?_)
  simp only [Function.comp_apply, hL]

/-- The derivative of `y ↦ a₁ y + a₂ y i`. -/
theorem mvfderiv_complex_pair {a₁ a₂ : M → ℝ} {y : M}
    (h₁ : MDifferentiableAt I 𝓘(ℝ) a₁ y) (h₂ : MDifferentiableAt I 𝓘(ℝ) a₂ y)
    (w : TangentSpace I y) :
    mvfderiv I (fun y ↦ (a₁ y : ℂ) + (a₂ y : ℂ) * Complex.I) y w =
      (mvfderiv I a₁ y w : ℂ) + (mvfderiv I a₂ y w : ℂ) * Complex.I := by
  have e1 : (fun y ↦ (a₁ y : ℂ)) = Complex.ofRealCLM ∘ a₁ := rfl
  have e2 : (fun y ↦ (a₂ y : ℂ) * Complex.I) = (Complex.ofRealCLM.smulRight Complex.I) ∘ a₂ := by
    funext y; simp
  have d1 : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ (a₁ y : ℂ)) y := by
    rw [e1]; exact Complex.ofRealCLM.mdifferentiableAt.comp y h₁
  have d2 : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ (a₂ y : ℂ) * Complex.I) y := by
    rw [e2]; exact (Complex.ofRealCLM.smulRight Complex.I).mdifferentiableAt.comp y h₂
  rw [mvfderiv_fun_add d1 d2]
  simp only [add_apply]
  rw [e1, e2, mvfderiv_comp_apply y Complex.ofRealCLM.mdifferentiableAt h₁,
    mvfderiv_comp_apply y (Complex.ofRealCLM.smulRight Complex.I).mdifferentiableAt h₂]
  rw [mvfderiv_eq_fderiv, mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rfl

/-- Parseval in a two-dimensional fiber, polarized. -/
theorem inner_eq_of_orthonormal_pair (hdim : Module.finrank ℝ E = 2) {y : M}
    {e₁ e₂ : TangentSpace I y} (h11 : inner ℝ e₁ e₁ = (1 : ℝ)) (h22 : inner ℝ e₂ e₂ = (1 : ℝ))
    (h12 : inner ℝ e₁ e₂ = (0 : ℝ)) (v w : TangentSpace I y) :
    inner ℝ v w = inner ℝ v e₁ * inner ℝ w e₁ + inner ℝ v e₂ * inner ℝ w e₂ := by
  have hon : Orthonormal ℝ ![e₁, e₂] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using h11
    · simpa using h12
    · simpa [real_inner_comm e₂ e₁] using h12
    · simpa using h22
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace I y) := by
    simp only [Fintype.card_fin]
    exact hdim.symm
  let b := (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis (by simpa using hon)
  have hb := b.sum_inner_mul_inner v w
  simp only [Fin.sum_univ_two, b, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfOrthonormalOfCardEqFinrank, Matrix.cons_val_zero, Matrix.cons_val_one] at hb
  rw [← hb, real_inner_comm e₁ w, real_inner_comm e₂ w]

/-- Local flatness gives a Euclidean chart at every point of the flat region. -/
theorem exists_euclidChart (hdim : Module.finrank ℝ E = 2) (htor : cov.torsion = 0)
    (hmet : IsMetricCompatible cov) {U : Set M} (hU : IsOpen U) (hR : FlatOn cov U)
    {x₀ : M} (hx₀ : x₀ ∈ U) : Nonempty (EuclidChart cov x₀) := by
  classical
  obtain ⟨F⟩ := exists_local_euclidFrame cov htor hmet hU hR hx₀
  have hfin : Module.finrank ℝ (TangentSpace I x₀) = 2 := hdim
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x₀) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x₀)).reindex (finCongr hfin)
  let p (i : Fin 2) : ℝ × E := (F.value x₀).symm (0, b i)
  have hp (i : Fin 2) : F.value x₀ (p i) = (0, b i) := (F.value x₀).apply_symm_apply _
  let a (i : Fin 2) (y : M) : ℝ := (F.value y (p i)).1
  let V (i : Fin 2) (y : M) : TangentSpace I y := (F.value y (p i)).2
  have ha (i : Fin 2) : ContMDiffOn I 𝓘(ℝ) ∞ (a i) F.baseSet := F.scalar_smooth (p i)
  have hV (i : Fin 2) : ContMDiffOn I I.tangent ∞ (T% (V i)) F.baseSet := F.vector_smooth (p i)
  have hda (i : Fin 2) {y : M} (hy : y ∈ F.baseSet) (w : TangentSpace I y) :
      mvfderiv I (a i) y w = inner ℝ w (V i y) := F.scalar_deriv (p i) y hy w
  have hdV (i : Fin 2) {y : M} (hy : y ∈ F.baseSet) (w : TangentSpace I y) :
      cov (V i) y w = 0 := F.vector_deriv (p i) y hy w
  have hV₀ (i : Fin 2) : V i x₀ = b i := congrArg Prod.snd (hp i)
  -- orthonormality persists on an open set
  let q (i j : Fin 2) (y : M) : ℝ := inner ℝ (V i y) (V j y)
  have hq (i j : Fin 2) : ContMDiffOn I 𝓘(ℝ) ∞ (q i j) F.baseSet :=
    contMDiffOn_inner_fields F.open_baseSet (hV i) (hV j)
  have hq' (i j : Fin 2) : ∀ y ∈ F.baseSet, mvfderiv I (q i j) y = 0 := by
    intro y hy
    ext w
    rw [metricCompatible_on cov hmet F.open_baseSet (hV i) (hV j) hy w, hdV i hy, hdV j hy,
      inner_zero_left, inner_zero_right, add_zero]
    rfl
  let S := (F.baseSet ∩ q 0 0 ⁻¹' {1}) ∩ (F.baseSet ∩ q 1 1 ⁻¹' {1}) ∩
    (F.baseSet ∩ q 0 1 ⁻¹' {0})
  have hS : IsOpen S :=
    ((isOpen_inter_preimage_of_mvfderiv_eq_zero F.open_baseSet (hq 0 0) (hq' 0 0) 1).inter
      (isOpen_inter_preimage_of_mvfderiv_eq_zero F.open_baseSet (hq 1 1) (hq' 1 1) 1)).inter
      (isOpen_inter_preimage_of_mvfderiv_eq_zero F.open_baseSet (hq 0 1) (hq' 0 1) 0)
  have hbon := b.orthonormal
  have hb00 : inner ℝ (b 0) (b 0) = (1 : ℝ) := by
    simpa using (orthonormal_iff_ite.mp hbon 0 0)
  have hb11 : inner ℝ (b 1) (b 1) = (1 : ℝ) := by
    simpa using (orthonormal_iff_ite.mp hbon 1 1)
  have hb01 : inner ℝ (b 0) (b 1) = (0 : ℝ) := by
    simpa using (orthonormal_iff_ite.mp hbon 0 1)
  have hxS : x₀ ∈ S := by
    refine ⟨⟨⟨F.mem_baseSet, ?_⟩, ⟨F.mem_baseSet, ?_⟩⟩, ⟨F.mem_baseSet, ?_⟩⟩
    · show q 0 0 x₀ = 1
      simp only [q, hV₀, hb00]
    · show q 1 1 x₀ = 1
      simp only [q, hV₀, hb11]
    · show q 0 1 x₀ = 0
      simp only [q, hV₀, hb01]
  -- the complex coordinate
  let z : M → ℂ := fun y ↦ (a 0 y : ℂ) + (a 1 y : ℂ) * Complex.I
  have hz : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ z F.baseSet := contMDiffOn_complex_pair (ha 0) (ha 1)
  have hmd (i : Fin 2) {y : M} (hy : y ∈ F.baseSet) : MDifferentiableAt I 𝓘(ℝ) (a i) y :=
    ((ha i y hy).contMDiffAt (F.open_baseSet.mem_nhds hy)).mdifferentiableAt (by simp)
  have hdz {y : M} (hy : y ∈ F.baseSet) (w : TangentSpace I y) :
      mvfderiv I z y w = ((inner ℝ w (V 0 y) : ℝ) : ℂ) + ((inner ℝ w (V 1 y) : ℝ) : ℂ) *
        Complex.I := by
    rw [mvfderiv_complex_pair (hmd 0 hy) (hmd 1 hy) w, hda 0 hy, hda 1 hy]
  -- the differential at `x₀` is invertible
  have hinj : Function.Injective (mfderiv I 𝓘(ℝ, ℂ) z x₀) := by
    refine (injective_iff_map_eq_zero (mfderiv I 𝓘(ℝ, ℂ) z x₀)).mpr ?_
    intro w hw
    have hw' : mvfderiv I z x₀ w = 0 := by
      change (NormedSpace.fromTangentSpace (z x₀)) (mfderiv I 𝓘(ℝ, ℂ) z x₀ w) = 0
      rw [show mfderiv I 𝓘(ℝ, ℂ) z x₀ w = 0 from hw, map_zero]
    rw [hdz F.mem_baseSet w, hV₀, hV₀] at hw'
    have h0 : inner ℝ w (b 0) = (0 : ℝ) := by
      have := congrArg Complex.re hw'
      simpa using this
    have h1 : inner ℝ w (b 1) = (0 : ℝ) := by
      have := congrArg Complex.im hw'
      simpa using this
    have hww := inner_eq_of_orthonormal_pair hdim hb00 hb11 hb01 w w
    rw [h0, h1] at hww
    simpa using hww
  have hdimT : Module.finrank ℝ (TangentSpace I x₀) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℂ) (z x₀)) := by
    change Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ ℂ
    rw [hfin, Complex.finrank_real_complex]
  have hbij : Function.Bijective (mfderiv I 𝓘(ℝ, ℂ) z x₀) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimT).mp hinj⟩
  have hinv : (mfderiv I 𝓘(ℝ, ℂ) z x₀).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (mfderiv I 𝓘(ℝ, ℂ) z x₀).toLinearMap hbij).toContinuousLinearEquiv,
      rfl⟩
  obtain ⟨Φ, hxΦ, hzΦ⟩ := isLocalDiffeomorphAt_of_contMDiffOn F.open_baseSet hz F.mem_baseSet hinv
  let Ψ := restrictPartialDiffeomorph Φ S
  have hsub : ∀ y ∈ Ψ.source, y ∈ S := fun y hy ↦ interior_subset hy.2
  have hbase : ∀ y ∈ Ψ.source, y ∈ F.baseSet := fun y hy ↦ ((hsub y hy).1.1).1
  have hxΨ : x₀ ∈ Ψ.source := ⟨hxΦ, by rw [hS.interior_eq]; exact hxS⟩
  have hΨz : ∀ y ∈ Ψ.source, (Ψ : M → ℂ) =ᶠ[𝓝 y] z := by
    intro y hy
    have hopen : IsOpen Ψ.source := Ψ.open_source
    filter_upwards [hopen.mem_nhds hy] with y' hy'
    exact (hzΦ hy'.1).symm
  refine ⟨⟨Ψ, hxΨ, V 0, V 1, (hV 0).mono hbase, (hV 1).mono hbase,
    fun y hy w ↦ hdV 0 (hbase y hy) w, fun y hy w ↦ hdV 1 (hbase y hy) w, ?_, ?_⟩⟩
  · intro y hy
    obtain ⟨⟨⟨_, h00⟩, ⟨_, h11⟩⟩, ⟨_, h01⟩⟩ := hsub y hy
    exact ⟨h00, h11, h01⟩
  · intro y hy w
    rw [mvfderiv_congr_germ (hΨz y hy), hdz (hbase y hy) w]

end Submission.Obl.SphereFlow__surface_rounding.Complex
