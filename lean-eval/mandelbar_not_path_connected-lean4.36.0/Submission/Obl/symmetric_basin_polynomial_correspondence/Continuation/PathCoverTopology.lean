import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.PathCover

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Function Topology Metric
open unitInterval

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

def PathCoverChart.chart {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {a : X} (C : PathCoverChart a) :
    OpenPartialHomeomorph (PathCover a) X :=
  (C.isOpenEmbedding_insert.toOpenPartialHomeomorph C.insert).symm.trans
    (C.domain.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)

theorem PathCoverChart.chart_source {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {a : X} (C : PathCoverChart a) :
    C.chart.source = range C.insert := by
  simp [chart]

theorem PathCoverChart.chart_apply {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {a : X} (C : PathCoverChart a) (t : C.domain.carrier) :
    C.chart (C.insert t) = (t : X) := by
  simp only [chart, OpenPartialHomeomorph.trans_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

theorem PathCoverChart.chart_symm_apply {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {a : X} (C : PathCoverChart a)
    {t : X} (ht : t ∈ C.domain.carrier) : C.chart.symm t = C.insert ⟨t, ht⟩ := by
  have hs : C.insert ⟨t, ht⟩ ∈ C.chart.source := by
    rw [C.chart_source]
    exact mem_range_self _
  simpa only [C.chart_apply] using C.chart.left_inv hs

theorem PathCoverChart.chart_target {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {a : X} (C : PathCoverChart a) :
    C.chart.target = C.domain.carrier := by
  apply Subset.antisymm
  · intro t ht
    have hs := C.chart.map_target ht
    rw [C.chart_source] at hs
    obtain ⟨s, hs⟩ := hs
    have he : C.chart (C.insert s) = t := by rw [hs, C.chart.right_inv ht]
    rw [C.chart_apply] at he
    exact he ▸ s.property
  · intro t ht
    have hs : C.insert ⟨t, ht⟩ ∈ C.chart.source := by
      rw [C.chart_source]
      exact mem_range_self _
    simpa only [C.chart_apply] using C.chart.map_source hs

theorem PathCoverChart.chart_eq_proj {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {a : X} (C : PathCoverChart a) :
    EqOn C.chart PathCover.proj C.chart.source := by
  intro p hp
  rw [C.chart_source] at hp
  obtain ⟨t, rfl⟩ := hp
  exact C.chart_apply t

/-- Short subpaths stay in any prescribed neighborhood of their common endpoint. -/
theorem eventually_subpath_mem {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) (t : I) {U : Set X} (hU : U ∈ 𝓝 (p t)) :
    ∀ᶠ s in 𝓝 t, ∀ r : I, p.subpath t s r ∈ U := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (p.continuous.continuousAt.preimage_mem_nhds hU)
  filter_upwards [Metric.ball_mem_nhds t hε] with s hs
  intro r
  apply hb
  change dist (Icc.convexComb t s r) t < ε
  change |(1 - (r : ℝ)) * (t : ℝ) + (r : ℝ) * (s : ℝ) - (t : ℝ)| < ε
  rw [show (1 - (r : ℝ)) * (t : ℝ) + (r : ℝ) * (s : ℝ) - (t : ℝ) =
    (r : ℝ) * ((s : ℝ) - (t : ℝ)) by ring, abs_mul, abs_of_nonneg r.property.1]
  change |(s : ℝ) - (t : ℝ)| < ε at hs
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) r.property.2) hs

abbrev pathOfContinuousMap {X : Type*} [TopologicalSpace X] (γ : C(I, X)) :
    Path (γ 0) (γ 1) := ⟨γ, rfl, rfl⟩

def PathCover.liftFunction {X : Type*} [TopologicalSpace X] {a : X}
    (γ : C(I, X)) (q : PathClass a (γ 0)) (t : I) : PathCover a :=
  ⟨γ t, q.trans (Path.Homotopic.Quotient.mk ((pathOfContinuousMap γ).subpath 0 t))⟩

theorem PathCover.liftFunction_zero {X : Type*} [TopologicalSpace X] {a : X}
    (γ : C(I, X)) (q : PathClass a (γ 0)) :
    liftFunction γ q 0 = ⟨γ 0, q⟩ := by
  simp [liftFunction]
  rfl

theorem PathCover.liftFunction_one {X : Type*} [TopologicalSpace X] {a : X}
    (γ : C(I, X)) (q : PathClass a (γ 0)) :
    liftFunction γ q 1 = ⟨γ 1, q.trans (Path.Homotopic.Quotient.mk (pathOfContinuousMap γ))⟩ := by
  simp [liftFunction, pathOfContinuousMap]
  rfl

theorem PathCover.continuous_liftFunction {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {a : X}
    (hb : ∀ x : X, ∃ U : PathCoverDomain X, x ∈ U.carrier)
    (γ : C(I, X)) (q : PathClass a (γ 0)) : Continuous (liftFunction γ q) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨U, htU⟩ := hb (γ t)
  let C := U.sheet ⟨γ t, htU⟩ ((liftFunction γ q t).2)
  have ht : γ t ∈ C.chart.target := by
    rw [C.chart_target]
    exact htU
  have hcont : ContinuousAt (fun s => C.chart.symm (γ s)) t :=
    (C.chart.continuousAt_symm ht).comp γ.continuous.continuousAt
  apply hcont.congr
  have hnear := eventually_subpath_mem (pathOfContinuousMap γ) t (U.isOpen.mem_nhds htU)
  filter_upwards [hnear] with s hs
  have hsU : γ s ∈ U.carrier := by simpa using hs 1
  rw [C.chart_symm_apply hsU]
  apply @Sigma.ext X (fun x => PathClass a x) (C.insert ⟨γ s, hsU⟩)
    (liftFunction γ q s) rfl
  apply heq_of_eq
  change (q.trans (Path.Homotopic.Quotient.mk ((pathOfContinuousMap γ).subpath 0 t))).trans
    (U.path ⟨γ t, htU⟩ ⟨γ s, hsU⟩) =
    q.trans (Path.Homotopic.Quotient.mk ((pathOfContinuousMap γ).subpath 0 s))
  rw [U.path_eq_of_range (a := ⟨γ t, htU⟩) (b := ⟨γ s, hsU⟩)
    ((pathOfContinuousMap γ).subpath t s) hs,
    Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.mk_subpath_trans_mk_subpath]

private theorem pathCover_mk_cast {X : Type*} [TopologicalSpace X] {a x y : X}
    (p : PathClass a x) (h : y = x) :
    (⟨y, p.cast rfl h⟩ : PathCover a) = ⟨x, p⟩ := by
  subst y
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

private theorem pathClass_trans_cast {X : Type*} [TopologicalSpace X]
    {a x y x' y' : X} (p : PathClass a x) (q : PathClass x y)
    (hx : x' = x) (hy : y' = y) :
    (p.cast rfl hx).trans (q.cast hx hy) = (p.trans q).cast rfl hy := by
  subst x'
  subst y'
  simp

/-- Lift a path by concatenating its successive prefixes to the initial class. -/
def PathCover.liftPathOfClass {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {a x y : X}
    (hb : ∀ x : X, ∃ U : PathCoverDomain X, x ∈ U.carrier)
    (p : PathClass a x) (γ : Path x y) :
    Path (X := PathCover a) ⟨x, p⟩ ⟨y, p.trans (Path.Homotopic.Quotient.mk γ)⟩ where
  toFun := liftFunction γ.toContinuousMap (p.cast rfl γ.source)
  continuous_toFun := continuous_liftFunction hb _ _
  source' := by
    rw [liftFunction_zero]
    exact pathCover_mk_cast p γ.source
  target' := by
    rw [liftFunction_one]
    have he : pathOfContinuousMap γ.toContinuousMap = γ.cast γ.source γ.target := rfl
    rw [he, Path.Homotopic.Quotient.mk_cast, pathClass_trans_cast]
    exact pathCover_mk_cast _ γ.target

theorem PathCover.proj_liftPathOfClass {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {a x y : X}
    (hb : ∀ x : X, ∃ U : PathCoverDomain X, x ∈ U.carrier)
    (p : PathClass a x) (γ : Path x y) (t : I) :
    ((liftPathOfClass hb p γ).toContinuousMap t).proj = γ t := rfl

theorem PathCover.pathConnectedSpace {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] (a : X)
    (hb : ∀ x : X, ∃ U : PathCoverDomain X, x ∈ U.carrier) :
    PathConnectedSpace (PathCover a) := by
  have hj : ∀ p : PathCover a, Joined (PathCover.base a) p := by
    rintro ⟨x, p⟩
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    have h := liftPathOfClass hb (Path.Homotopic.Quotient.refl a) γ
    have he : (⟨x, (Path.Homotopic.Quotient.refl a).trans
        (Path.Homotopic.Quotient.mk γ)⟩ : PathCover a) =
        ⟨x, Path.Homotopic.Quotient.mk γ⟩ := by
      rw [Path.Homotopic.Quotient.refl_trans]
    exact ⟨h.cast rfl he.symm⟩
  exact ⟨⟨PathCover.base a⟩, fun p q => (hj p).symm.trans (hj q)⟩

/-- Closed lifted loops have trivial projected path class, by cancellation
of their initial class. The covering injection then contracts every loop. -/
theorem PathCover.simplyConnectedSpace {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] [PathConnectedSpace X] (a : X)
    (hb : ∀ x : X, ∃ U : PathCoverDomain X, x ∈ U.carrier) :
    SimplyConnectedSpace (PathCover a) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨pathConnectedSpace a hb, ?_⟩
  intro p γ
  let cov := isCoveringMap a hb
  let β : Path p.proj p.proj := γ.map cov.continuous
  let η : Path (X := PathCover a) p ⟨p.proj, p.2.trans (Path.Homotopic.Quotient.mk β)⟩ :=
    liftPathOfClass hb p.2 β
  have hcomp : (PathCover.proj : PathCover a → X) ∘ γ = PathCover.proj ∘ η.toContinuousMap := by
    funext t
    rfl
  have hsame : (γ : I → PathCover a) = η.toContinuousMap :=
    cov.eq_of_comp_eq γ.continuous η.continuous hcomp 0 (γ.source.trans η.source.symm)
  have hend : (⟨p.proj, p.2.trans (Path.Homotopic.Quotient.mk β)⟩ : PathCover a) = p := by
    exact η.target.symm.trans ((congrFun hsame 1).symm.trans γ.target)
  have hclass : p.2.trans (Path.Homotopic.Quotient.mk β) = p.2 := by
    exact eq_of_heq (Sigma.mk.inj hend).2
  have hcancel := congrArg (fun r : PathClass a p.proj => p.2.symm.trans r) hclass
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at hcancel
  apply Path.Homotopic.Quotient.eq.mp
  apply cov.injective_path_homotopic_map p p
  change Path.Homotopic.Quotient.mk β = Path.Homotopic.Quotient.refl p.proj
  exact hcancel.trans (Path.Homotopic.Quotient.symm_trans p.2)

theorem PathCover.t2Space {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyPathConnectedSpace X] (a : X)
    (hb : ∀ x : X, ∃ U : PathCoverDomain X, x ∈ U.carrier) : T2Space (PathCover a) := by
  constructor
  rintro ⟨x, p⟩ ⟨y, q⟩ hne
  by_cases hxy : x = y
  · subst y
    obtain ⟨U, hx⟩ := hb x
    let t : U.carrier := ⟨x, hx⟩
    have hpq : p ≠ q := by
      intro he
      exact hne (congrArg (fun r : PathClass a x => (⟨x, r⟩ : PathCover a)) he)
    refine ⟨range (U.sheet t p).insert, range (U.sheet t q).insert,
      (U.sheet t p).isOpenEmbedding_insert.isOpen_range,
      (U.sheet t q).isOpenEmbedding_insert.isOpen_range,
      ⟨t, U.sheet_center t p⟩, ⟨t, U.sheet_center t q⟩, U.sheets_disjoint t hpq⟩
  · obtain ⟨A, B, hAo, hBo, hxA, hyB, hAB⟩ := t2_separation hxy
    refine ⟨PathCover.proj ⁻¹' A, PathCover.proj ⁻¹' B,
      hAo.preimage (continuous_proj a), hBo.preimage (continuous_proj a), hxA, hyB, ?_⟩
    exact hAB.preimage PathCover.proj

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
