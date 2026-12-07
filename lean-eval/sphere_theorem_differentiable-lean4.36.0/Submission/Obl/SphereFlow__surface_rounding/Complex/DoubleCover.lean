import Submission.Obl.SphereFlow__surface_rounding.Complex.Cover

/-!
# The orientation double cover

Let `c` be a choice of isothermal charts on a smooth surface `M` (`c x` is centered at `x`). The
orientation double cover `X` of `M` has two points `⟨y, false⟩`, `⟨y, true⟩` over every `y ∈ M`,
standing for the orientation at `y` of the chart `c y` and the opposite one. The chart of `X` at
`⟨x, b⟩` is `c x` (or its complex conjugate if `b = true`) read through the projection, on the
sheet of the points over the source of `c x` whose orientation agrees with that chart.

The topology and the charted space structure come from `ChartedSpaceCore`: the transitions are
transitions between isothermal charts of the same orientation, hence holomorphic, so `X` is a
Riemann surface; it is compact and Hausdorff, the projection is a local homeomorphism, and the
deck involution `⟨y, t⟩ ↦ ⟨y, !t⟩` is complex conjugation in charts. If `M` is not orientable,
`X` is connected: a proper nonempty clopen subset of `X` meets every fiber exactly once (its image
and the image of its complement are clopen in `M`), so it chooses an orientation of `M`.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

open Submission.Obl.constant_curvature_sphere

universe uE uH u

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- `M` is orientable: some choice of isothermal charts has pairwise positive orientation
determinants. -/
def IsoOrientable (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  ∃ c : ∀ x : M, IsothermalChart g₀ cov x, ∀ x y p, p ∈ (c x).chart.source →
    p ∈ (c y).chart.source → 0 < orientDet (c x) (c y) p

variable {g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-! ### Restricting an isothermal chart -/

namespace IsothermalChart

variable {x₀ : M}

/-- The restriction of an isothermal chart to an open neighbourhood of its base point. -/
noncomputable def restrictOpen (C : IsothermalChart g₀ cov x₀) (U : Set M) (hU : IsOpen U)
    (hx : x₀ ∈ U) : IsothermalChart g₀ cov x₀ where
  chart := restrictPartialDiffeomorph C.chart U
  mem_source := ⟨C.mem_source, by rwa [hU.interior_eq]⟩
  conf := C.conf
  conf_smooth := C.conf_smooth
  conf_laplacian := fun x hx ↦ C.conf_laplacian x hx.1
  frame₁ := C.frame₁
  frame₂ := C.frame₂
  smooth₁ := C.smooth₁.mono fun _ hy ↦ hy.1
  smooth₂ := C.smooth₂.mono fun _ hy ↦ hy.1
  parallel₁ := fun y hy w ↦ C.parallel₁ y hy.1 w
  parallel₂ := fun y hy w ↦ C.parallel₂ y hy.1 w
  orthonormal := fun y hy ↦ C.orthonormal y hy.1
  mvfderiv_eq := fun y hy w ↦ C.mvfderiv_eq y hy.1 w

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem mem_restrictOpen_source (C : IsothermalChart g₀ cov x₀) {U : Set M} {hU : IsOpen U}
    {hx : x₀ ∈ U} {y : M} (hy : y ∈ (C.restrictOpen U hU hx).chart.source) :
    y ∈ C.chart.source ∧ y ∈ U :=
  ⟨hy.1, interior_subset hy.2⟩

end IsothermalChart

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Restricting the charts does not change the orientation determinant. -/
theorem orientDet_restrictOpen {x₁ x₂ : M} (C₁ : IsothermalChart g₀ cov x₁)
    (C₂ : IsothermalChart g₀ cov x₂) {U₁ U₂ : Set M} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hx₁ : x₁ ∈ U₁) (hx₂ : x₂ ∈ U₂) (y : M) :
    orientDet (C₁.restrictOpen U₁ hU₁ hx₁) (C₂.restrictOpen U₂ hU₂ hx₂) y = orientDet C₁ C₂ y :=
  rfl

/-! ### The orientation double cover -/

/-- The data of the orientation double cover: a choice of isothermal charts on a smooth surface
with a smooth metric. -/
structure OrData (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) where
  /-- The isothermal chart at each point. -/
  c : ∀ x : M, IsothermalChart g₀ cov x
  /-- `M` is a surface. -/
  hdim : Module.finrank ℝ E = 2
  /-- The metric is smooth. -/
  hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x))

/-- Points of the orientation double cover: a point of `M` and an orientation label. -/
structure OrPt (D : OrData g₀ cov) where
  /-- The base point. -/
  base : M
  /-- The orientation label: `false` for the orientation of the chart `D.c base` at `base`,
  `true` for the opposite one. -/
  ori : Bool

namespace OrData

variable (D : OrData g₀ cov)

/-- The chart at `x` (`b = false`) or its conjugate (`b = true`). -/
noncomputable def C (x : M) (b : Bool) : IsothermalChart g₀ cov x :=
  cond b (D.c x).conj (D.c x)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem C_source (x : M) (b : Bool) : (D.C x b).chart.source = (D.c x).chart.source := by
  cases b <;> rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem C_not_apply (x : M) (b : Bool) (y : M) :
    (D.C x (!b)).chart y = conj ((D.C x b).chart y) := by
  cases b
  · rfl
  · show (D.c x).chart y = conj ((D.c x).conj.chart y)
    rw [IsothermalChart.conj_chart_apply, Complex.conj_conj]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem C_not_conf (x : M) (b : Bool) : (D.C x (!b)).conf = (D.C x b).conf := by
  cases b <;> rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem orientDet_C (x x' : M) (b b' : Bool) (y : M) :
    orientDet (D.C x b) (D.C x' b') y =
      cond b (-1) 1 * cond b' (-1) 1 * orientDet (D.c x) (D.c x') y := by
  cases b <;> cases b' <;> simp [C, orientDet_conj_left, orientDet_conj_right]

/-- Whether the charts `c x` and `c y` have opposite orientations at `y`. -/
noncomputable def rev (x y : M) : Bool :=
  decide (orientDet (D.c x) (D.c y) y < 0)

theorem rev_self (x : M) : D.rev x x = false := by
  simp [rev, orientDet_self (D.c x) (D.c x).mem_source]

/-- The sheet over the source of `c x` on which the chart `C x b` is used: the points whose
orientation agrees with that of `C x b`. -/
def sheet (x : M) (b : Bool) : Set (OrPt D) :=
  {q | q.base ∈ (D.c x).chart.source ∧ q.ori = (b ^^ D.rev x q.base)}

/-- The section of the double cover through the sheet `sheet x b`. -/
noncomputable def sec (x : M) (b : Bool) (y : M) : OrPt D :=
  ⟨y, b ^^ D.rev x y⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem sec_mem_sheet {x y : M} (hy : y ∈ (D.c x).chart.source) (b : Bool) :
    D.sec x b y ∈ D.sheet x b :=
  ⟨hy, rfl⟩

theorem mem_sheet_self (x : M) (b : Bool) : (⟨x, b⟩ : OrPt D) ∈ D.sheet x b := by
  refine ⟨(D.c x).mem_source, ?_⟩
  show b = (b ^^ D.rev x x)
  rw [D.rev_self, Bool.xor_false]

/-- A point over the source of `c x` lies in the sheet `sheet x b` iff its orientation agrees
with that of `C x b`. -/
theorem mem_sheet_iff {x y : M} (hy : y ∈ (D.c x).chart.source) (b t : Bool) :
    (⟨y, t⟩ : OrPt D) ∈ D.sheet x b ↔ 0 < orientDet (D.C x b) (D.C y t) y := by
  have hd := orientDet_eq_one_or_eq_neg_one D.hdim (D.c x) (D.c y) hy (D.c y).mem_source
  rw [D.orientDet_C]
  show (y ∈ (D.c x).chart.source ∧ t = (b ^^ D.rev x y)) ↔ _
  rcases hd with hd | hd
  · have hr : D.rev x y = false := decide_eq_false (by rw [hd]; norm_num)
    rw [hr, hd]
    cases b <;> cases t <;> simp [hy]
  · have hr : D.rev x y = true := decide_eq_true (by rw [hd]; norm_num)
    rw [hr, hd]
    cases b <;> cases t <;> simp [hy]

/-- Two sheets meet over the points where the orientations of their charts agree. -/
theorem sec_mem_sheet_iff {x x' y : M} (hx : y ∈ (D.c x).chart.source)
    (hx' : y ∈ (D.c x').chart.source) (b b' : Bool) :
    D.sec x b y ∈ D.sheet x' b' ↔ 0 < orientDet (D.C x b) (D.C x' b') y := by
  have h1 : 0 < orientDet (D.C x b) (D.C y (b ^^ D.rev x y)) y :=
    (D.mem_sheet_iff hx b _).mp (D.sec_mem_sheet hx b)
  rw [show D.sec x b y = ⟨y, b ^^ D.rev x y⟩ from rfl, D.mem_sheet_iff hx' b' _,
    orientDet_mul D.hdim (D.C x' b') (D.C x b) (D.C y (b ^^ D.rev x y))
      (by rw [D.C_source]; exact hx), mul_pos_iff_of_pos_right h1, orientDet_comm]

/-- The chart of the double cover at `⟨x, b⟩`, as a partial equivalence. -/
noncomputable def chartPE (x : M) (b : Bool) : PartialEquiv (OrPt D) ℂ where
  toFun q := (D.C x b).chart q.base
  invFun ζ := D.sec x b ((D.C x b).chart.symm ζ)
  source := D.sheet x b
  target := (D.C x b).chart.target
  map_source' q hq := (D.C x b).chart.map_source (by rw [D.C_source]; exact hq.1)
  map_target' ζ hζ := D.sec_mem_sheet
    (by rw [← D.C_source x b]; exact (D.C x b).chart.map_target hζ) b
  left_inv' q hq := by
    have h : (D.C x b).chart.symm ((D.C x b).chart q.base) = q.base :=
      (D.C x b).chart.left_inv (by rw [D.C_source]; exact hq.1)
    show D.sec x b ((D.C x b).chart.symm ((D.C x b).chart q.base)) = q
    rw [h]
    show (⟨q.base, b ^^ D.rev x q.base⟩ : OrPt D) = q
    rw [← hq.2]
  right_inv' ζ hζ := (D.C x b).chart.right_inv hζ

/-- The points of `M` over which the sheets `sheet x b` and `sheet x' b'` meet. -/
noncomputable def overlap (x x' : M) (b b' : Bool) : Set M :=
  ((D.c x).chart.source ∩ (D.c x').chart.source) ∩ orientDet (D.C x b) (D.C x' b') ⁻¹' Ioi 0

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem isOpen_overlap (x x' : M) (b b' : Bool) : IsOpen (D.overlap x x' b b') := by
  have h := continuousOn_orientDet D.hg (D.C x b) (D.C x' b')
  rw [D.C_source, D.C_source] at h
  exact h.isOpen_inter_preimage ((D.c x).chart.open_source.inter (D.c x').chart.open_source)
    isOpen_Ioi

theorem trans_source (x x' : M) (b b' : Bool) :
    ((D.chartPE x b).symm.trans (D.chartPE x' b')).source =
      (D.C x b).chart.target ∩ (D.C x b).chart.symm ⁻¹' D.overlap x x' b b' := by
  ext ζ
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
  constructor
  · rintro ⟨hζ, hs⟩
    have hy : (D.C x b).chart.symm ζ ∈ (D.c x).chart.source := by
      rw [← D.C_source x b]; exact (D.C x b).chart.map_target hζ
    have hy' : (D.C x b).chart.symm ζ ∈ (D.c x').chart.source := hs.1
    exact ⟨hζ, ⟨hy, hy'⟩, (D.sec_mem_sheet_iff hy hy' b b').mp hs⟩
  · rintro ⟨hζ, ⟨hy, hy'⟩, hpos⟩
    exact ⟨hζ, (D.sec_mem_sheet_iff hy hy' b b').mpr hpos⟩

theorem isOpen_trans_source (x x' : M) (b b' : Bool) :
    IsOpen ((D.chartPE x b).symm.trans (D.chartPE x' b')).source := by
  rw [D.trans_source]
  exact (D.C x b).chart.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage
    (D.C x b).chart.open_target (D.isOpen_overlap x x' b b')

theorem continuousOn_trans (x x' : M) (b b' : Bool) :
    ContinuousOn ((D.chartPE x b).symm.trans (D.chartPE x' b'))
      ((D.chartPE x b).symm.trans (D.chartPE x' b')).source := by
  rw [D.trans_source]
  have h1 : ContinuousOn (D.C x b).chart.symm (D.C x b).chart.target :=
    (D.C x b).chart.contMDiffOn_invFun.continuousOn
  have h2 : ContinuousOn (D.C x' b').chart (D.C x' b').chart.source :=
    (D.C x' b').chart.contMDiffOn_toFun.continuousOn
  show ContinuousOn (fun ζ ↦ (D.C x' b').chart ((D.C x b).chart.symm ζ)) _
  refine h2.comp (h1.mono inter_subset_left) ?_
  intro ζ hζ
  rw [D.C_source]
  exact hζ.2.1.2

/-- The charted-space core of the orientation double cover. -/
noncomputable def core : ChartedSpaceCore ℂ (OrPt D) where
  atlas := range fun p : OrPt D ↦ D.chartPE p.base p.ori
  chartAt p := D.chartPE p.base p.ori
  mem_chart_source p := D.mem_sheet_self p.base p.ori
  chart_mem_atlas p := ⟨p, rfl⟩
  open_source := by
    rintro _ _ ⟨p, rfl⟩ ⟨p', rfl⟩
    exact D.isOpen_trans_source p.base p'.base p.ori p'.ori
  continuousOn_toFun := by
    rintro _ _ ⟨p, rfl⟩ ⟨p', rfl⟩
    exact D.continuousOn_trans p.base p'.base p.ori p'.ori

/-- The topology of the orientation double cover. -/
noncomputable abbrev topology : TopologicalSpace (OrPt D) := D.core.toTopologicalSpace

attribute [local instance] topology

/-- The charted space structure of the orientation double cover. -/
noncomputable abbrev chartedSpace : ChartedSpace ℂ (OrPt D) := D.core.toChartedSpace

attribute [local instance] chartedSpace

theorem chartAt_source (p : OrPt D) : (chartAt ℂ p).source = D.sheet p.base p.ori := rfl

theorem chartAt_target (p : OrPt D) :
    (chartAt ℂ p).target = (D.C p.base p.ori).chart.target := rfl

theorem chartAt_apply (p q : OrPt D) : chartAt ℂ p q = (D.C p.base p.ori).chart q.base := rfl

theorem chartAt_symm_apply (p : OrPt D) (ζ : ℂ) :
    (chartAt ℂ p).symm ζ = D.sec p.base p.ori ((D.C p.base p.ori).chart.symm ζ) := rfl

theorem isOpen_sheet (x : M) (b : Bool) : IsOpen (D.sheet x b) :=
  (chartAt ℂ (⟨x, b⟩ : OrPt D)).open_source

theorem mem_atlas {e : OpenPartialHomeomorph (OrPt D) ℂ} (he : e ∈ atlas ℂ (OrPt D)) :
    ∃ p : OrPt D, e = chartAt ℂ p := by
  have he' : e ∈ ⋃ (e₀ : PartialEquiv (OrPt D) ℂ) (h : e₀ ∈ D.core.atlas),
      {D.core.openPartialHomeomorph e₀ h} := he
  rw [mem_iUnion₂] at he'
  obtain ⟨e₀, ⟨p, rfl⟩, rfl⟩ := he'
  exact ⟨p, rfl⟩

/-- The double cover is a Riemann surface. -/
theorem isManifold : IsManifold 𝓘(ℂ) ω (OrPt D) := by
  refine isManifold_of_contDiffOn 𝓘(ℂ) ω (OrPt D) ?_
  intro e e' he he'
  obtain ⟨p, rfl⟩ := D.mem_atlas he
  obtain ⟨p', rfl⟩ := D.mem_atlas he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    preimage_id_eq, id_eq, inter_univ, Function.id_comp, Function.comp_id]
  refine DifferentiableOn.contDiffOn ?_ ((chartAt ℂ p).symm ≫ₕ chartAt ℂ p').open_source
  intro ζ hζ
  have hζ' : ζ ∈ (D.C p.base p.ori).chart.target ∩
      (D.C p.base p.ori).chart.symm ⁻¹' D.overlap p.base p'.base p.ori p'.ori := by
    rw [← D.trans_source]; exact hζ
  obtain ⟨hζt, ⟨hy, hy'⟩, hpos⟩ := hζ'
  have hd := transition_differentiableAt D.hdim (D.C p.base p.ori) (D.C p'.base p'.ori)
    (y := (D.C p.base p.ori).chart.symm ζ) (by rw [D.C_source]; exact hy)
    (by rw [D.C_source]; exact hy') hpos
  rw [show (D.C p.base p.ori).chart ((D.C p.base p.ori).chart.symm ζ) = ζ from
    (D.C p.base p.ori).chart.right_inv hζt] at hd
  exact hd.differentiableWithinAt

/-- The projection of the double cover is a local homeomorphism. -/
theorem isLocalHomeomorph_base : IsLocalHomeomorph (OrPt.base : OrPt D → M) := by
  refine IsLocalHomeomorph.mk _ fun p ↦ ?_
  refine ⟨(chartAt ℂ p).trans (D.C p.base p.ori).chart.toOpenPartialHomeomorph.symm, ?_, ?_⟩
  · refine ⟨mem_chart_source ℂ p, ?_⟩
    show (D.C p.base p.ori).chart p.base ∈ (D.C p.base p.ori).chart.target
    exact (D.C p.base p.ori).chart.map_source
      (by rw [D.C_source]; exact (D.c p.base).mem_source)
  · intro r hr
    have hr' : r.base ∈ (D.C p.base p.ori).chart.source := by
      rw [D.C_source]; exact hr.1.1
    show r.base = (D.C p.base p.ori).chart.symm ((D.C p.base p.ori).chart r.base)
    exact ((D.C p.base p.ori).chart.left_inv hr').symm

theorem continuous_base : Continuous (OrPt.base : OrPt D → M) :=
  D.isLocalHomeomorph_base.continuous

theorem isOpenMap_base : IsOpenMap (OrPt.base : OrPt D → M) :=
  D.isLocalHomeomorph_base.isOpenMap

/-- The section through a sheet is continuous. -/
theorem continuousOn_sec (x : M) (b : Bool) :
    ContinuousOn (D.sec x b) (D.c x).chart.source := by
  let p : OrPt D := ⟨x, b⟩
  have h1 : ContinuousOn (chartAt ℂ p).symm (chartAt ℂ p).target :=
    (chartAt ℂ p).continuousOn_symm
  have h2 : ContinuousOn (D.C x b).chart (D.c x).chart.source := by
    rw [← D.C_source x b]; exact (D.C x b).chart.contMDiffOn_toFun.continuousOn
  refine (h1.comp h2 ?_).congr ?_
  · intro y hy
    exact (D.C x b).chart.map_source (by rw [D.C_source]; exact hy)
  · intro y hy
    exact congrArg (D.sec x b) ((D.C x b).chart.left_inv (by rw [D.C_source]; exact hy)).symm

/-- The double cover is Hausdorff. -/
theorem t2Space : T2Space (OrPt D) := by
  refine ⟨fun p q hpq ↦ ?_⟩
  by_cases h : p.base = q.base
  · have hori : p.ori ≠ q.ori := by
      intro h'
      apply hpq
      cases p
      cases q
      simp only at h h'
      rw [h, h']
    refine ⟨D.sheet p.base p.ori, D.sheet p.base q.ori, D.isOpen_sheet _ _, D.isOpen_sheet _ _,
      D.mem_sheet_self _ _, ?_, ?_⟩
    · show q.base ∈ (D.c p.base).chart.source ∧ q.ori = (q.ori ^^ D.rev p.base q.base)
      rw [← h, D.rev_self, Bool.xor_false]
      exact ⟨(D.c p.base).mem_source, rfl⟩
    · rw [Set.disjoint_left]
      rintro r ⟨-, hr⟩ ⟨-, hr'⟩
      exact hori (Bool.xor_left_inj.mp (hr.symm.trans hr'))
  · obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation h
    exact ⟨OrPt.base ⁻¹' U, OrPt.base ⁻¹' V, hU.preimage D.continuous_base,
      hV.preimage D.continuous_base, hpU, hqV, hUV.preimage _⟩

/-- The double cover of a compact surface is compact. -/
theorem compactSpace [CompactSpace M] : CompactSpace (OrPt D) := by
  have hK : ∀ x : M, ∃ K ∈ 𝓝 x, K ⊆ (D.c x).chart.source ∧ IsCompact K := fun x ↦
    local_compact_nhds ((D.c x).chart.open_source.mem_nhds (D.c x).mem_source)
  choose K hKn hKs hKc using hK
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover K (fun x _ ↦ hKn x)
  rw [← isCompact_univ_iff]
  have hcover : (univ : Set (OrPt D)) ⊆
      ⋃ x ∈ t, (D.sec x false '' K x ∪ D.sec x true '' K x) := by
    intro q _
    obtain ⟨x, hx, hqx⟩ : ∃ x ∈ t, q.base ∈ K x := by
      simpa only [mem_iUnion, exists_prop] using ht (mem_univ q.base)
    simp only [mem_iUnion, exists_prop]
    refine ⟨x, hx, ?_⟩
    have hq : D.sec x (q.ori ^^ D.rev x q.base) q.base = q := by
      show (⟨q.base, (q.ori ^^ D.rev x q.base) ^^ D.rev x q.base⟩ : OrPt D) = q
      rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    cases hb : (q.ori ^^ D.rev x q.base)
    · rw [hb] at hq
      exact Or.inl ⟨q.base, hqx, hq⟩
    · rw [hb] at hq
      exact Or.inr ⟨q.base, hqx, hq⟩
  refine (t.isCompact_biUnion fun x _ ↦ ?_).of_isClosed_subset isClosed_univ hcover
  exact ((hKc x).image_of_continuousOn ((D.continuousOn_sec x false).mono (hKs x))).union
    ((hKc x).image_of_continuousOn ((D.continuousOn_sec x true).mono (hKs x)))

/-- The deck involution of the double cover. -/
def flip (q : OrPt D) : OrPt D := ⟨q.base, !q.ori⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem flip_mem_sheet {x : M} {b : Bool} {q : OrPt D} (hq : q ∈ D.sheet x b) :
    D.flip q ∈ D.sheet x (!b) := by
  refine ⟨hq.1, ?_⟩
  show (!q.ori) = ((!b) ^^ D.rev x q.base)
  rw [hq.2, Bool.not_xor]

theorem continuous_flip : Continuous D.flip := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  have hc : ContinuousOn (D.sec p.base (!p.ori) ∘ OrPt.base) (D.sheet p.base p.ori) :=
    (D.continuousOn_sec p.base (!p.ori)).comp D.continuous_base.continuousOn fun r hr ↦ hr.1
  have he : EqOn D.flip (D.sec p.base (!p.ori) ∘ OrPt.base) (D.sheet p.base p.ori) := by
    intro r hr
    show (⟨r.base, !r.ori⟩ : OrPt D) = ⟨r.base, (!p.ori) ^^ D.rev p.base r.base⟩
    rw [hr.2, Bool.not_xor]
  exact (hc.congr he).continuousAt ((D.isOpen_sheet _ _).mem_nhds (D.mem_sheet_self _ _))

/-- The deck involution of the double cover: complex conjugation in charts. -/
noncomputable def antiInvolution : AntiInvolution (OrPt D) where
  toFun := D.flip
  continuous_toFun := D.continuous_flip
  invol p := by
    show (⟨p.base, !!p.ori⟩ : OrPt D) = p
    rw [Bool.not_not]
  ne_self p h := by
    have h' : (!p.ori) = p.ori := congrArg OrPt.ori h
    cases hp : p.ori <;> rw [hp] at h' <;> exact Bool.noConfusion h'
  mem_source _ _ hq := D.flip_mem_sheet hq
  chart_apply p q _ := D.C_not_apply p.base p.ori q.base

/-- The double cover is charted by isothermal charts of `M` read through the projection. -/
noncomputable def isoCover : IsoCover g₀ cov (OrPt D) where
  proj := OrPt.base
  iso q := D.C q.base q.ori
  chart_apply _ _ _ := rfl
  proj_mem q r hr := by rw [D.C_source]; exact hr.1

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The fibers of the projection are the orbits of the deck involution. -/
theorem eq_or_eq_flip {p q : OrPt D} (h : q.base = p.base) : q = p ∨ q = D.flip p := by
  cases p with
  | mk x b =>
    cases q with
    | mk y t =>
      simp only at h
      subst h
      cases b <;> cases t <;> simp [flip]

/-- If `M` is not orientable, the double cover is connected. -/
theorem connectedSpace [CompactSpace M] [ConnectedSpace M] (hno : ¬ IsoOrientable g₀ cov) :
    ConnectedSpace (OrPt D) := by
  have hcpt : CompactSpace (OrPt D) := D.compactSpace
  rw [connectedSpace_iff_clopen]
  refine ⟨⟨⟨Classical.arbitrary M, false⟩⟩, fun A hA ↦ ?_⟩
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hA0, hA1⟩ := hne
  -- the images of `A` and of its complement are clopen and nonempty, hence all of `M`
  have himg : ∀ B : Set (OrPt D), IsClopen B → B.Nonempty → OrPt.base '' B = univ := by
    intro B hB hBn
    exact IsClopen.eq_univ ⟨(hB.isClosed.isCompact.image D.continuous_base).isClosed,
      D.isOpenMap_base _ hB.isOpen⟩ (hBn.image _)
  have h1 := himg A hA (nonempty_iff_ne_empty.mpr hA0)
  have h2 := himg Aᶜ hA.compl (nonempty_compl.mpr hA1)
  have hex : ∀ x : M, (∃ t, (⟨x, t⟩ : OrPt D) ∈ A) ∧ ∃ t, (⟨x, t⟩ : OrPt D) ∉ A := by
    intro x
    obtain ⟨a, ha, hax⟩ : x ∈ OrPt.base '' A := by rw [h1]; exact mem_univ x
    obtain ⟨a', ha', hax'⟩ : x ∈ OrPt.base '' Aᶜ := by rw [h2]; exact mem_univ x
    subst hax
    refine ⟨⟨a.ori, ha⟩, ⟨a'.ori, ?_⟩⟩
    rw [← hax']
    exact ha'
  -- so `A` meets every fiber exactly once
  obtain ⟨bsel, hmem⟩ : ∃ bsel : M → Bool, ∀ x t, (⟨x, t⟩ : OrPt D) ∈ A ↔ t = bsel x := by
    classical
    refine ⟨fun x ↦ decide ((⟨x, true⟩ : OrPt D) ∈ A), fun x t ↦ ?_⟩
    obtain ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩⟩ := hex x
    cases t₁ <;> cases t₂ <;> cases t <;> simp_all
  -- the charts `C x (bsel x)`, restricted to where their sheet lies in `A`, orient `M`
  let W : M → Set M := fun x ↦ (D.c x).chart.source ∩ D.sec x (bsel x) ⁻¹' A
  have hWo : ∀ x, IsOpen (W x) := fun x ↦
    (D.continuousOn_sec x (bsel x)).isOpen_inter_preimage (D.c x).chart.open_source hA.isOpen
  have hxW : ∀ x, x ∈ W x := by
    intro x
    refine ⟨(D.c x).mem_source, ?_⟩
    show (⟨x, bsel x ^^ D.rev x x⟩ : OrPt D) ∈ A
    rw [D.rev_self, Bool.xor_false, hmem]
  have hkey : ∀ x p, p ∈ W x → 0 < orientDet (D.C x (bsel x)) (D.C p (bsel p)) p := by
    intro x p hp
    have h3 : (bsel x ^^ D.rev x p) = bsel p := (hmem p _).mp hp.2
    rw [← D.mem_sheet_iff hp.1]
    exact ⟨hp.1, h3.symm⟩
  apply hno
  refine ⟨fun x ↦ (D.C x (bsel x)).restrictOpen (W x) (hWo x) (hxW x), fun x y p hpx hpy ↦ ?_⟩
  have hpx' := IsothermalChart.mem_restrictOpen_source _ hpx
  have hpy' := IsothermalChart.mem_restrictOpen_source _ hpy
  rw [orientDet_restrictOpen, orientDet_mul D.hdim _ (D.C p (bsel p)) _
    (by rw [D.C_source]; exact (D.c p).mem_source), orientDet_comm (D.C p (bsel p))]
  exact mul_pos (hkey x p hpx'.2) (hkey y p hpy'.2)

end OrData

/-- The orientation double cover of a non-orientable compact connected surface is a compact
connected Riemann surface whose charts are isothermal charts read through the projection, with
a fixed-point-free antiholomorphic involution whose orbits are the fibers. -/
theorem exists_orientation_cover (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    [CompactSpace M] [ConnectedSpace M]
    (c₀ : ∀ x : M, IsothermalChart g₀ cov x) (hno : ¬ IsoOrientable g₀ cov) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X),
      IsManifold 𝓘(ℂ) ω X ∧ CompactSpace X ∧ T2Space X ∧ ConnectedSpace X ∧
      ∃ (P : IsoCover g₀ cov X) (σ : AntiInvolution X),
        (∀ p, P.proj (σ.toFun p) = P.proj p) ∧
        (∀ p q, P.proj q = P.proj p → q = p ∨ q = σ.toFun p) ∧
        Function.Surjective P.proj ∧ IsOpenMap P.proj ∧ Continuous P.proj ∧
        (∀ p, (P.iso (σ.toFun p)).conf = (P.iso p).conf) := by
  let D : OrData g₀ cov := ⟨c₀, hdim, hg⟩
  exact ⟨OrPt D, D.topology, D.chartedSpace, D.isManifold, D.compactSpace, D.t2Space,
    D.connectedSpace hno, D.isoCover, D.antiInvolution, fun _ ↦ rfl,
    fun _ _ h ↦ D.eq_or_eq_flip h, fun x ↦ ⟨⟨x, false⟩, rfl⟩, D.isOpenMap_base,
    D.continuous_base, fun p ↦ D.C_not_conf p.base p.ori⟩

end Submission.Obl.SphereFlow__surface_rounding.Complex
