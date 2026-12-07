import Mathlib

/-! # Lifting smooth structures through local homeomorphisms -/

open Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
  {p : N → M}

noncomputable def liftChart (hp : IsLocalHomeomorph p) (y : N) :
    OpenPartialHomeomorph N H :=
  (hp.localInverseAt y).symm.trans (chartAt H (p y))

@[simp] theorem liftChart_apply (hp : IsLocalHomeomorph p) (y x : N) :
    liftChart (H := H) hp y x = chartAt H (p y) (p x) := by
  simp [liftChart]

theorem liftChart_mem_source (hp : IsLocalHomeomorph p) (y : N) :
    y ∈ (liftChart (H := H) hp y).source := by
  constructor
  · exact hp.self_mem_localInverseAt_target
  · simpa using mem_chart_source H (p y)

theorem liftChart_source_image (hp : IsLocalHomeomorph p) (y : N) {x : N}
    (hx : x ∈ (liftChart (H := H) hp y).source) : p x ∈ (chartAt H (p y)).source := by
  simpa using hx.2

theorem liftChart_symm_base (hp : IsLocalHomeomorph p) (y : N) {z : H}
    (hz : z ∈ (liftChart (H := H) hp y).target) :
    p ((liftChart (H := H) hp y).symm z) = (chartAt H (p y)).symm z :=
  hp.apply_localInverseAt_of_mem hz.2

noncomputable def liftedChartedSpace (hp : IsLocalHomeomorph p) : ChartedSpace H N where
  atlas := range (liftChart (H := H) hp)
  chartAt := liftChart (H := H) hp
  mem_chart_source := liftChart_mem_source (H := H) hp
  chart_mem_atlas y := mem_range_self y

theorem lifted_isManifold [IsManifold I ∞ M] (hp : IsLocalHomeomorph p) :
    letI := liftedChartedSpace (H := H) hp
    IsManifold I ∞ N := by
  letI := liftedChartedSpace (H := H) hp
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  have hbase := (contDiffGroupoid ∞ I).compatible
    (chart_mem_atlas H (p a)) (chart_mem_atlas H (p b))
  have hd : ContDiffOn ℝ ∞
      (I ∘ ((chartAt H (p a)).symm.trans (chartAt H (p b))) ∘ I.symm)
      (I.symm ⁻¹' ((chartAt H (p a)).symm.trans (chartAt H (p b))).source ∩ range I) :=
    hbase.1
  have hsub : ((liftChart (H := H) hp a).symm.trans (liftChart (H := H) hp b)).source ⊆
      ((chartAt H (p a)).symm.trans (chartAt H (p b))).source := by
    intro z hz
    refine ⟨hz.1.1, ?_⟩
    have hb := liftChart_source_image (H := H) hp b hz.2
    change p ((liftChart (H := H) hp a).symm z) ∈ (chartAt H (p b)).source at hb
    change (chartAt H (p a)).symm z ∈ (chartAt H (p b)).source
    rwa [liftChart_symm_base (H := H) hp a hz.1] at hb
  apply (hd.mono fun z (hz : z ∈ I.symm ⁻¹'
      ((liftChart (H := H) hp a).symm.trans (liftChart (H := H) hp b)).source ∩ range I) =>
        ⟨hsub hz.1, hz.2⟩).congr
  intro z hz
  dsimp only [Function.comp_apply, OpenPartialHomeomorph.trans_apply]
  rw [liftChart_apply, liftChart_symm_base (H := H) hp a hz.1.1]

noncomputable def smoothChart [IsManifold I ∞ M] (x : M) :
    PartialDiffeomorph I I M H ∞ where
  toPartialEquiv := (chartAt H x).toPartialEquiv
  open_source := (chartAt H x).open_source
  open_target := (chartAt H x).open_target
  contMDiffOn_toFun := contMDiffOn_chart
  contMDiffOn_invFun := contMDiffOn_chart_symm

/-- A local homeomorphism becomes a local diffeomorphism for the lifted smooth atlas. -/
theorem lifted_isLocalDiffeomorph [IsManifold I ∞ M] (hp : IsLocalHomeomorph p) :
    letI := liftedChartedSpace (H := H) hp
    IsLocalDiffeomorph I I ∞ p := by
  letI := liftedChartedSpace (H := H) hp
  letI : IsManifold I ∞ N := lifted_isManifold hp
  intro y
  refine ⟨(smoothChart (I := I) y).trans (smoothChart (I := I) (p y)).symm, ?_, ?_⟩
  · change y ∈ (liftChart (H := H) hp y).source ∧
      liftChart (H := H) hp y y ∈ (chartAt H (p y)).target
    exact ⟨liftChart_mem_source (H := H) hp y, by simp⟩
  · intro z hz
    change p z = (chartAt H (p y)).symm (liftChart (H := H) hp y z)
    rw [liftChart_apply, (chartAt H (p y)).left_inv (liftChart_source_image (H := H) hp y hz.1)]

end Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay
