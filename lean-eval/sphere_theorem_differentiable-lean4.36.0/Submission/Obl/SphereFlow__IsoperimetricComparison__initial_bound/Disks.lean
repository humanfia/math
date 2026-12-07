import Mathlib

open MeasureTheory Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The closed parameter disk used in the frozen comparison. -/
def parameterDisk : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- The open neighborhood on which disk parametrizations are smooth. -/
def parameterNeighborhood : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 2}

/-- Exactly the admissibility conditions in the frozen comparison. -/
def IsEmbeddedDisk (F : ℝ × ℝ → M) : Prop :=
  ContMDiffOn (modelWithCornersSelf ℝ (ℝ × ℝ)) I ∞ F parameterNeighborhood ∧
  Set.InjOn F parameterDisk ∧
  ∀ p ∈ parameterDisk,
    Function.Injective (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p)

/-- The metric pulled back to the parameter disk. -/
noncomputable def diskGram (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (F : ℝ × ℝ → M) (p a b : ℝ × ℝ) : ℝ :=
  g.inner (F p) (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p a)
    (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p b)

/-- The area appearing in the comparison at the zero conformal factor. -/
noncomputable def diskArea (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (F : ℝ × ℝ → M) : ℝ :=
  ∫ p in parameterDisk, Real.sqrt
    (diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
      diskGram g F p (1, 0) (0, 1) ^ 2)

/-- The boundary length appearing in the comparison at the zero conformal factor. -/
noncomputable def diskLength (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (F : ℝ × ℝ → M) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt
    (diskGram g F (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ)
      (-Real.sin θ, Real.cos θ))

lemma diskArea_nonneg (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (F : ℝ × ℝ → M) : 0 ≤ diskArea g F := by
  exact integral_nonneg (fun _ => Real.sqrt_nonneg _)

lemma diskLength_nonneg (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (F : ℝ × ℝ → M) : 0 ≤ diskLength g F := by
  exact intervalIntegral.integral_nonneg_of_forall
    (by positivity) (fun _ => Real.sqrt_nonneg _)

lemma parameterDisk_subset_neighborhood : parameterDisk ⊆ parameterNeighborhood := by
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
  change p.1 ^ 2 + p.2 ^ 2 < 2
  linarith

lemma isOpen_parameterNeighborhood : IsOpen parameterNeighborhood := by
  exact isOpen_lt (by fun_prop) continuous_const

lemma isCompact_parameterDisk : IsCompact parameterDisk := by
  have hclosed : IsClosed parameterDisk := isClosed_le (by fun_prop) continuous_const
  apply IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact (Icc (-1, -1) (1, 1) : Set (ℝ × ℝ))) hclosed
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
  constructor <;> constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

lemma diskGram_self_pos
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    {F : ℝ × ℝ → M} {p a : ℝ × ℝ}
    (hinj : Function.Injective (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p))
    (ha : a ≠ 0) : 0 < diskGram g F p a a := by
  apply g.pos
  intro h
  exact ha (hinj (h.trans (map_zero _).symm))

lemma diskGram_det_pos
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    {F : ℝ × ℝ → M} {p : ℝ × ℝ}
    (hinj : Function.Injective (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p)) :
    0 < diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
      diskGram g F p (1, 0) (0, 1) ^ 2 := by
  let A : (ℝ × ℝ) →L[ℝ] TangentSpace I (F p) :=
    mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p
  let u := A (1, 0)
  let v := A (0, 1)
  let b := g.inner (F p)
  have hv : 0 < b v v := diskGram_self_pos g hinj (by simp)
  have hvec : A (b v v, -b u v) = (b v v) • u - (b u v) • v := by
    have hpair : (b v v, -b u v) =
        (b v v) • ((1 : ℝ), 0) - (b u v) • ((0 : ℝ), 1) := by
      ext <;> simp
    rw [hpair, map_sub, map_smul, map_smul]
  have hn : A (b v v, -b u v) ≠ 0 := by
    intro h
    have hh := hinj (h.trans (map_zero _).symm)
    have hz := congrArg Prod.fst hh
    exact (ne_of_gt hv) hz
  have hh := g.pos (F p) (A (b v v, -b u v)) hn
  rw [hvec] at hh
  change 0 < b ((b v v) • u - (b u v) • v) ((b v v) • u - (b u v) • v) at hh
  have hsym : b v u = b u v := g.symm (F p) v u
  simp only [map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul, hsym] at hh
  change 0 < b u u * b v v - b u v ^ 2
  nlinarith

variable [IsManifold I ∞ M]

lemma continuousOn_diskDerivative {F : ℝ × ℝ → M}
    (hF : ContMDiffOn (modelWithCornersSelf ℝ (ℝ × ℝ)) I ∞ F parameterNeighborhood)
    {a : (ℝ × ℝ) → ℝ × ℝ} (ha : ContinuousOn a parameterNeighborhood) :
    ContinuousOn (fun p => Bundle.TotalSpace.mk' E (F p)
      (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p (a p))) parameterNeighborhood := by
  have hD := hF.continuousOn_tangentMapWithin (by simp)
    (isOpen_parameterNeighborhood.uniqueMDiffOn (I := modelWithCornersSelf ℝ (ℝ × ℝ)))
  have ha' : ContinuousOn (fun p : ℝ × ℝ =>
      Bundle.TotalSpace.mk' (ℝ × ℝ)
        (E := TangentSpace (modelWithCornersSelf ℝ (ℝ × ℝ))) p (a p)) parameterNeighborhood := by
    exact (tangentBundleModelSpaceHomeomorph (modelWithCornersSelf ℝ (ℝ × ℝ))).symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk ha)
  have hcomp := hD.comp ha' (fun p hp => hp)
  apply hcomp.congr
  intro p hp
  change Bundle.TotalSpace.mk' E (F p) (mfderiv _ I F p (a p)) =
    Bundle.TotalSpace.mk' E (F p) (mfderivWithin _ I F parameterNeighborhood p (a p))
  rw [mfderivWithin_of_isOpen isOpen_parameterNeighborhood hp]

open Bundle in
lemma continuousOn_diskGram
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk (I := I) F)
    {a b : (ℝ × ℝ) → ℝ × ℝ}
    (ha : ContinuousOn a parameterNeighborhood) (hb : ContinuousOn b parameterNeighborhood) :
    ContinuousOn (fun p => diskGram g F p (a p) (b p)) parameterNeighborhood := by
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg.continuous, fun _ _ _ => rfl⟩
  exact (continuousOn_diskDerivative hF.1 ha).inner_bundle
    (continuousOn_diskDerivative hF.1 hb)

lemma continuousOn_diskAreaDensity
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk (I := I) F) :
    ContinuousOn (fun p => Real.sqrt
      (diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
        diskGram g F p (1, 0) (0, 1) ^ 2)) parameterNeighborhood := by
  exact (((continuousOn_diskGram g hg hF continuousOn_const continuousOn_const).mul
    (continuousOn_diskGram g hg hF continuousOn_const continuousOn_const)).sub
    ((continuousOn_diskGram g hg hF continuousOn_const continuousOn_const).pow 2)).sqrt

lemma continuous_diskLengthDensity
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk (I := I) F) :
    Continuous (fun θ => Real.sqrt
      (diskGram g F (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ)
        (-Real.sin θ, Real.cos θ))) := by
  have hg' := continuousOn_diskGram g hg hF
    (show ContinuousOn (fun p : ℝ × ℝ => (-p.2, p.1)) parameterNeighborhood by fun_prop)
    (show ContinuousOn (fun p : ℝ × ℝ => (-p.2, p.1)) parameterNeighborhood by fun_prop)
  have hc : Continuous (fun θ : ℝ => (Real.cos θ, Real.sin θ)) := by fun_prop
  apply (hg'.comp_continuous hc ?_).sqrt
  intro θ
  change Real.cos θ ^ 2 + Real.sin θ ^ 2 < 2
  nlinarith [Real.sin_sq_add_cos_sq θ]

omit [IsManifold I ∞ M] in
lemma diskLengthDensity_pos
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk (I := I) F) (θ : ℝ) :
    0 < Real.sqrt (diskGram g F (Real.cos θ, Real.sin θ)
      (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ)) := by
  apply Real.sqrt_pos.mpr
  apply diskGram_self_pos g
  · apply hF.2.2
    change Real.cos θ ^ 2 + Real.sin θ ^ 2 ≤ 1
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · intro h
    have hs : Real.sin θ = 0 := by simpa using congrArg Prod.fst h
    have hc : Real.cos θ = 0 := by simpa using congrArg Prod.snd h
    have hh := Real.sin_sq_add_cos_sq θ
    simp [hs, hc] at hh

lemma diskLength_pos
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk (I := I) F) : 0 < diskLength g F := by
  exact intervalIntegral.intervalIntegral_pos_of_pos
    ((continuous_diskLengthDensity g hg hF).intervalIntegrable _ _)
    (diskLengthDensity_pos g hF) (by positivity)

lemma parameterDisk_volume_pos : 0 < volume parameterDisk := by
  let U : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hne : U.Nonempty := ⟨0, by norm_num [U]⟩
  apply (hU.measure_pos volume hne).trans_le
  apply measure_mono
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 < 1 at hp
  exact hp.le

lemma integrableOn_diskAreaDensity
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk (I := I) F) :
    IntegrableOn (fun p => Real.sqrt
      (diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
        diskGram g F p (1, 0) (0, 1) ^ 2)) parameterDisk := by
  exact ((continuousOn_diskAreaDensity g hg hF).mono parameterDisk_subset_neighborhood).integrableOn_compact
    isCompact_parameterDisk

lemma diskArea_pos
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk (I := I) F) : 0 < diskArea g F := by
  unfold diskArea
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun _ => Real.sqrt_nonneg _))
    (integrableOn_diskAreaDensity g hg hF)).mpr
  apply parameterDisk_volume_pos.trans_le
  apply measure_mono
  intro p hp
  refine ⟨?_, hp⟩
  exact ne_of_gt (Real.sqrt_pos.mpr (diskGram_det_pos g (hF.2.2 p hp)))

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
