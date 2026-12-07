-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/PartialAtlas.lean, DifferentialGeometry/Topology/PiecewiseLinear/Approximation.lean, DifferentialGeometry/Topology/PiecewiseLinear/ChartGluing.lean, DifferentialGeometry/Topology/PiecewiseLinear/Smoothing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.HasGroupoid
import Submission.DG.Topology.PiecewiseLinear.Groupoid
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Geometry.Manifold.Instances.Real
import Submission.DG.Topology.Manifold.Homeomorph.Transport

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/PartialAtlas.lean ======
section


open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.Manifold

variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X]

theorem ofSet_mem_of_closedUnderRestriction (G : StructureGroupoid H) [ClosedUnderRestriction G]
    {s : Set H} (hs : IsOpen s) : OpenPartialHomeomorph.ofSet s hs ∈ G :=
  StructureGroupoid.le_iff.mp ((closedUnderRestriction_iff_id_le G).mp inferInstance) _
    (idRestrGroupoid_mem hs)

structure AtlasOn (G : StructureGroupoid H) (U : Set X) where
  charts : Set (OpenPartialHomeomorph X H)
  source_subset : ∀ e ∈ charts, e.source ⊆ U
  exists_mem_source : ∀ x ∈ U, ∃ e ∈ charts, x ∈ e.source
  compatible : ∀ e ∈ charts, ∀ e' ∈ charts, e.symm ≫ₕ e' ∈ G

namespace AtlasOn

variable {G : StructureGroupoid H} {U V : Set X}

def congr (A : AtlasOn G U) (h : U = V) : AtlasOn G V where
  charts := A.charts
  source_subset e he := h ▸ A.source_subset e he
  exists_mem_source x hx := A.exists_mem_source x (h ▸ hx)
  compatible := A.compatible

def empty (G : StructureGroupoid H) : AtlasOn G (∅ : Set X) where
  charts := ∅
  source_subset _ he := absurd he (notMem_empty _)
  exists_mem_source _ hx := absurd hx (notMem_empty _)
  compatible _ he := absurd he (notMem_empty _)

def ofOpenPartialHomeomorph [ClosedUnderRestriction G] (e : OpenPartialHomeomorph X H) :
    AtlasOn G e.source where
  charts := {e}
  source_subset e' he' := by
    rw [mem_singleton_iff] at he'
    rw [he']
  exists_mem_source x hx := ⟨e, rfl, hx⟩
  compatible e₁ he₁ e₂ he₂ := by
    rw [mem_singleton_iff] at he₁ he₂
    rw [he₁, he₂]
    exact G.mem_of_eqOnSource (ofSet_mem_of_closedUnderRestriction G e.open_target)
      e.symm_trans_self

theorem restrOpen_target (e : OpenPartialHomeomorph X H) (hV : IsOpen V) :
    (e.restrOpen V hV).target = e.target ∩ e.symm ⁻¹' V := rfl

def restrict [ClosedUnderRestriction G] (A : AtlasOn G U) (hV : IsOpen V) :
    AtlasOn G (U ∩ V) where
  charts := (fun e => e.restrOpen V hV) '' A.charts
  source_subset := by
    rintro _ ⟨e, he, rfl⟩
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_subset_inter_left _ (A.source_subset e he)
  exists_mem_source x hx := by
    obtain ⟨e, he, hxe⟩ := A.exists_mem_source x hx.1
    refine ⟨_, ⟨e, he, rfl⟩, ?_⟩
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hxe, hx.2⟩
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hV
    refine G.mem_of_eqOnSource (closedUnderRestriction' (A.compatible e he e' he') hopen) ?_
    change (e.restrOpen V hV).symm ≫ₕ e'.restrOpen V hV ≈
      (e.symm ≫ₕ e').restr (e.target ∩ e.symm ⁻¹' V)
    refine ⟨?_, fun _ _ => rfl⟩
    rw [OpenPartialHomeomorph.restr_source' _ _ hopen, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.symm_source, restrOpen_target, OpenPartialHomeomorph.restrOpen_source,
      OpenPartialHomeomorph.coe_restrOpen_symm]
    ext y
    simp only [mem_inter_iff, mem_preimage]
    tauto

private theorem trans_cancel (F : X ≃ₜ X) (e e' : OpenPartialHomeomorph X H) :
    (F.toOpenPartialHomeomorph.trans e).symm.trans (F.toOpenPartialHomeomorph.trans e') =
      e.symm.trans e' := by
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
    ← OpenPartialHomeomorph.trans_assoc F.toOpenPartialHomeomorph.symm,
    ← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph,
    Homeomorph.symm_trans_self]
  simp

def transport (A : AtlasOn G U) (F : X ≃ₜ X) : AtlasOn G (F '' U) where
  charts := (fun e => F.symm.toOpenPartialHomeomorph.trans e) '' A.charts
  source_subset := by
    rintro _ ⟨e, he, rfl⟩ x hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    exact ⟨F.symm x, A.source_subset e he hx.2, F.apply_symm_apply x⟩
  exists_mem_source := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, he, hxe⟩ := A.exists_mem_source x hx
    refine ⟨_, ⟨e, he, rfl⟩, ?_⟩
    simp [hxe]
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
    rw [trans_cancel]
    exact A.compatible e he e' he'

theorem mem_charts_transport_iff {A : AtlasOn G U} {F : X ≃ₜ X}
    {e₀ : OpenPartialHomeomorph X H} :
    e₀ ∈ (A.transport F).charts ↔
      ∃ e ∈ A.charts, F.symm.toOpenPartialHomeomorph.trans e = e₀ :=
  Iff.rfl

def union (A : AtlasOn G U) (B : AtlasOn G V)
    (h : ∀ e ∈ A.charts, ∀ e' ∈ B.charts, e.symm ≫ₕ e' ∈ G) : AtlasOn G (U ∪ V) where
  charts := A.charts ∪ B.charts
  source_subset e he := he.elim (fun he => (A.source_subset e he).trans subset_union_left)
    fun he => (B.source_subset e he).trans subset_union_right
  exists_mem_source x hx := hx.elim
    (fun hx => let ⟨e, he, hxe⟩ := A.exists_mem_source x hx; ⟨e, Or.inl he, hxe⟩)
    fun hx => let ⟨e, he, hxe⟩ := B.exists_mem_source x hx; ⟨e, Or.inr he, hxe⟩
  compatible e he e' he' := by
    rcases he with he | he <;> rcases he' with he' | he'
    · exact A.compatible e he e' he'
    · exact h e he e' he'
    · have hG := G.symm (h e' he' e he)
      rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm] at hG
    · exact B.compatible e he e' he'

@[instance_reducible] noncomputable def chartedSpace (A : AtlasOn G (univ : Set X)) :
    ChartedSpace H X where
  atlas := A.charts
  chartAt x := (A.exists_mem_source x (mem_univ x)).choose
  mem_chart_source x := (A.exists_mem_source x (mem_univ x)).choose_spec.2
  chart_mem_atlas x := (A.exists_mem_source x (mem_univ x)).choose_spec.1

theorem hasGroupoid (A : AtlasOn G (univ : Set X)) :
    letI := A.chartedSpace
    HasGroupoid X G := by
  let _ := A.chartedSpace
  exact ⟨fun he he' => A.compatible _ he _ he'⟩

def ofChartedSpace (G : StructureGroupoid H) [ChartedSpace H X] [HasGroupoid X G] :
    AtlasOn G (univ : Set X) where
  charts := atlas H X
  source_subset _ _ := subset_univ _
  exists_mem_source x _ := ⟨chartAt H x, chart_mem_atlas H x, mem_chart_source H x⟩
  compatible _ he _ he' := HasGroupoid.compatible he he'

end AtlasOn

end DifferentialGeometry.Topology.Manifold
end
-- ====== end DifferentialGeometry/Topology/Manifold/PartialAtlas.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Approximation.lean ======
section


open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Topology.Manifold (AtlasOn)

universe u

def PLApproximation (n : ℕ) : Prop :=
  ∀ {X₁ X₂ : Type u} [TopologicalSpace X₁] [T2Space X₁] [SecondCountableTopology X₁]
    [MetricSpace X₂] [SecondCountableTopology X₂] {O₁ : Set X₁} {O₂ : Set X₂}
    (A : AtlasOn (plGroupoid n) O₁) (B : AtlasOn (plGroupoid n) O₂)
    (h : OpenPartialHomeomorph X₁ X₂), h.source = O₁ → h.target = O₂ →
    ∀ φ : X₁ → ℝ, ContinuousOn φ O₁ → (∀ x ∈ O₁, 0 < φ x) →
    ∃ f : OpenPartialHomeomorph X₁ X₂, f.source = O₁ ∧ f.target = O₂ ∧
      (∀ x ∈ O₁, dist (f x) (h x) < φ x) ∧
      ∀ e ∈ A.charts, ∀ e' ∈ B.charts, e.symm ≫ₕ f ≫ₕ e' ∈ plGroupoid n

theorem plApproximation_zero : PLApproximation.{u} 0 := by
  intro X₁ X₂ _ _ _ _ _ O₁ O₂ A B h hs ht φ _ hpos
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    (WithLp.equiv 2 (Fin 0 → ℝ)).subsingleton
  exact ⟨h, hs, ht, fun x hx => by simpa using hpos x hx, fun e _ e' _ =>
    mem_plGroupoid_of_isPiecewiseAffineOn (isPiecewiseAffineOn_of_subsingleton _ _)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Approximation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ChartGluing.lean ======
section


open Set Topology Filter
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Topology.Manifold (AtlasOn)

universe u

variable {n : ℕ}

section Bridge

variable {X : Type u} [MetricSpace X] [SecondCountableTopology X]

theorem exists_atlasOn_union_of_plApproximation (hA : PLApproximation.{u} n) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (A : AtlasOn (plGroupoid n) U)
    (B : AtlasOn (plGroupoid n) V) : Nonempty (AtlasOn (plGroupoid n) (U ∪ V)) := by
  classical
  set O := U ∩ V with hO_def
  have hO : IsOpen O := hU.inter hV
  let φ : X → ℝ := fun x => if Oᶜ.Nonempty then Metric.infDist x Oᶜ / 2 else 1
  have hφcont : ContinuousOn φ O := by
    by_cases hne : Oᶜ.Nonempty
    · have hrepr : φ = fun x => Metric.infDist x Oᶜ / 2 := by
        ext x
        simp [φ, hne]
      rw [hrepr]
      exact ((Metric.continuous_infDist_pt _).div_const 2).continuousOn
    · have hrepr : φ = fun _ => 1 := by
        ext x
        simp [φ, hne]
      rw [hrepr]
      exact continuousOn_const
  have hφpos : ∀ x ∈ O, 0 < φ x := by
    intro x hx
    by_cases hne : Oᶜ.Nonempty
    · have hpos : 0 < Metric.infDist x Oᶜ :=
        (hO.isClosed_compl.notMem_iff_infDist_pos hne).mp (notMem_compl_iff.mpr hx)
      change 0 < (if Oᶜ.Nonempty then Metric.infDist x Oᶜ / 2 else 1)
      rw [ite_eq_left hne]
      positivity
    · change 0 < (if Oᶜ.Nonempty then Metric.infDist x Oᶜ / 2 else 1)
      rw [ite_eq_right hne]
      exact one_pos
  obtain ⟨f, hfs, hft, hfφ, hfPL⟩ := hA (A.restrict hV) (B.restrict hU)
    (OpenPartialHomeomorph.ofSet O hO) rfl (inter_comm U V) φ hφcont hφpos
  have hfO : ∀ x ∈ O, f x ∈ O := by
    intro x hx
    have hx' : x ∈ f.source := by rw [hfs]; exact hx
    have := f.map_source hx'
    rw [hft] at this
    exact ⟨this.2, this.1⟩
  have hfsO : ∀ y ∈ O, f.symm y ∈ O := by
    intro y hy
    have hy' : y ∈ f.target := by rw [hft]; exact ⟨hy.2, hy.1⟩
    have := f.map_target hy'
    rwa [hfs] at this
  have hfl : ∀ x ∈ O, f.symm (f x) = x := fun x hx => f.left_inv (by rw [hfs]; exact hx)
  have hfr : ∀ y ∈ O, f (f.symm y) = y :=
    fun y hy => f.right_inv (by rw [hft]; exact ⟨hy.2, hy.1⟩)
  have hclose : ∀ x ∈ O, Oᶜ.Nonempty → dist x (f x) < Metric.infDist x Oᶜ / 2 := by
    intro x hx hne
    have h := hfφ x hx
    change dist (f x) x < (if Oᶜ.Nonempty then Metric.infDist x Oᶜ / 2 else 1) at h
    rw [ite_eq_left hne, dist_comm] at h
    exact h
  let Ff : X → X := fun x => if x ∈ O then f x else x
  let Fi : X → X := fun x => if x ∈ O then f.symm x else x
  have hFf_mem : ∀ x ∈ O, Ff x = f x := fun x hx => ite_eq_left hx
  have hFf_not : ∀ x, x ∉ O → Ff x = x := fun x hx => ite_eq_right hx
  have hFi_mem : ∀ x ∈ O, Fi x = f.symm x := fun x hx => ite_eq_left hx
  have hFi_not : ∀ x, x ∉ O → Fi x = x := fun x hx => ite_eq_right hx
  have hleft : ∀ x, Fi (Ff x) = x := by
    intro x
    by_cases hx : x ∈ O
    · rw [hFf_mem x hx, hFi_mem _ (hfO x hx), hfl x hx]
    · rw [hFf_not x hx, hFi_not x hx]
  have hright : ∀ y, Ff (Fi y) = y := by
    intro y
    by_cases hy : y ∈ O
    · rw [hFi_mem y hy, hFf_mem _ (hfsO y hy), hfr y hy]
    · rw [hFi_not y hy, hFf_not y hy]
  have hcontF : Continuous Ff := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx₀ : x₀ ∈ O
    · have hev : f =ᶠ[𝓝 x₀] Ff := by
        filter_upwards [hO.mem_nhds hx₀] with x hx using (hFf_mem x hx).symm
      exact (f.continuousAt (by rw [hfs]; exact hx₀)).congr hev
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / 2, by positivity, ?_⟩
      intro x hx
      rw [hFf_not x₀ hx₀]
      by_cases hxO : x ∈ O
      · rw [hFf_mem x hxO]
        have hne : Oᶜ.Nonempty := ⟨x₀, hx₀⟩
        have h1 := hclose x hxO hne
        have h2 : Metric.infDist x Oᶜ ≤ dist x x₀ := Metric.infDist_le_dist_of_mem hx₀
        calc dist (f x) x₀ ≤ dist (f x) x + dist x x₀ := dist_triangle _ _ _
          _ < ε := by rw [dist_comm (f x) x]; linarith
      · rw [hFf_not x hxO]
        linarith
  have hcontFi : Continuous Fi := by
    rw [continuous_iff_continuousAt]
    intro y₀
    by_cases hy₀ : y₀ ∈ O
    · have hev : f.symm =ᶠ[𝓝 y₀] Fi := by
        filter_upwards [hO.mem_nhds hy₀] with y hy using (hFi_mem y hy).symm
      exact (f.symm.continuousAt
        (by rw [OpenPartialHomeomorph.symm_source, hft]; exact ⟨hy₀.2, hy₀.1⟩)).congr hev
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / 2, by positivity, ?_⟩
      intro y hy
      rw [hFi_not y₀ hy₀]
      by_cases hyO : y ∈ O
      · rw [hFi_mem y hyO]
        have hxO : f.symm y ∈ O := hfsO y hyO
        have hne : Oᶜ.Nonempty := ⟨y₀, hy₀⟩
        have h1 := hclose _ hxO hne
        rw [hfr y hyO] at h1
        have h2 : Metric.infDist (f.symm y) Oᶜ ≤ dist (f.symm y) y₀ :=
          Metric.infDist_le_dist_of_mem hy₀
        have h3 : dist (f.symm y) y₀ ≤ dist (f.symm y) y + dist y y₀ := dist_triangle _ _ _
        linarith
      · rw [hFi_not y hyO]
        linarith
  let F : X ≃ₜ X :=
    { toFun := Ff, invFun := Fi, left_inv := hleft, right_inv := hright,
      continuous_toFun := hcontF, continuous_invFun := hcontFi }
  have hF : ∀ x, F x = Ff x := fun _ => rfl
  have hFU : F '' U = U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxO : x ∈ O
      · rw [hF, hFf_mem x hxO]
        exact (hfO x hxO).1
      · rw [hF, hFf_not x hxO]
        exact hx
    · intro hy
      by_cases hyO : y ∈ O
      · refine ⟨f.symm y, (hfsO y hyO).1, ?_⟩
        rw [hF, hFf_mem _ (hfsO y hyO), hfr y hyO]
      · exact ⟨y, hy, by rw [hF, hFf_not y hyO]⟩
  refine ⟨((A.transport F).congr hFU).union B ?_⟩
  rintro _ ⟨e, he, rfl⟩ e' he'
  have hG := hfPL (e.restrOpen V hV) ⟨e, he, rfl⟩ (e'.restrOpen U hU) ⟨e', he', rfl⟩
  refine (plGroupoid n).mem_of_eqOnSource hG ?_
  have hkey : ∀ x ∈ e.source, F x ∈ e'.source → x ∈ O := by
    intro x hx hFx
    by_contra hxO
    rw [hF, hFf_not x hxO] at hFx
    exact hxO ⟨A.source_subset e he hx, B.source_subset e' he' hFx⟩
  have hL : ∀ y, y ∈ ((F.symm.toOpenPartialHomeomorph ≫ₕ e).symm ≫ₕ e').source ↔
      y ∈ e.target ∧ F (e.symm y) ∈ e'.source := by
    intro y
    constructor
    · rintro ⟨⟨hy, -⟩, hFy⟩
      exact ⟨hy, hFy⟩
    · rintro ⟨hy, hFy⟩
      exact ⟨⟨hy, trivial⟩, hFy⟩
  have hR : ∀ y, y ∈ ((e.restrOpen V hV).symm ≫ₕ f ≫ₕ e'.restrOpen U hU).source ↔
      y ∈ e.target ∧ e.symm y ∈ V ∧ e.symm y ∈ O ∧ f (e.symm y) ∈ e'.source ∧
        f (e.symm y) ∈ U := by
    intro y
    constructor
    · rintro ⟨⟨hy, hyV⟩, hyf, hfe, hfU⟩
      refine ⟨hy, hyV, ?_, hfe, hfU⟩
      have hyf' : e.symm y ∈ f.source := hyf
      rw [hfs] at hyf'
      exact hyf'
    · rintro ⟨hy, hyV, hyO, hfe, hfU⟩
      refine ⟨⟨hy, hyV⟩, ?_, hfe, hfU⟩
      change e.symm y ∈ f.source
      rw [hfs]
      exact hyO
  refine ⟨?_, ?_⟩
  · ext y
    rw [hL, hR]
    constructor
    · rintro ⟨hy, hFy⟩
      have hxO : e.symm y ∈ O := hkey _ (e.map_target hy) hFy
      rw [hF, hFf_mem _ hxO] at hFy
      exact ⟨hy, hxO.2, hxO, hFy, (hfO _ hxO).1⟩
    · rintro ⟨hy, -, hxO, hfy, -⟩
      refine ⟨hy, ?_⟩
      rw [hF, hFf_mem _ hxO]
      exact hfy
  · intro y hy
    obtain ⟨hy, hFy⟩ := (hL y).mp hy
    have hxO : e.symm y ∈ O := hkey _ (e.map_target hy) hFy
    change e' (F (e.symm y)) = e' (f (e.symm y))
    rw [hF, hFf_mem _ hxO]

theorem exists_atlasOn_union_of_plApproximation_of_metrizable (hA : PLApproximation.{u} n)
    {Y : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    (A : AtlasOn (plGroupoid n) U) (B : AtlasOn (plGroupoid n) V) :
    Nonempty (AtlasOn (plGroupoid n) (U ∪ V)) := by
  have hsc : SecondCountableTopology Y := inferInstance
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  have hsc' : SecondCountableTopology Y := hsc
  exact exists_atlasOn_union_of_plApproximation hA hU hV A B

end Bridge

section Induction

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

theorem exists_atlasOn_univ_of_plApproximation (hA : PLApproximation.{u} n) :
    Nonempty (AtlasOn (plGroupoid n) (univ : Set X)) := by
  classical
  have hsc : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (H := EuclideanSpace ℝ (Fin n)) (M := X)
  have hlc : LocallyCompactSpace X :=
    ChartedSpace.locallyCompactSpace (H := EuclideanSpace ℝ (Fin n)) (M := X)
  have key : ∀ s : Finset X,
      Nonempty (AtlasOn (plGroupoid n)
        (⋃ x ∈ s, (chartAt (EuclideanSpace ℝ (Fin n)) x).source)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨(AtlasOn.empty _).congr (by simp)⟩
    | insert a s _ ih =>
      obtain ⟨A⟩ := ih
      have hUopen : IsOpen (⋃ x ∈ s, (chartAt (EuclideanSpace ℝ (Fin n)) x).source) :=
        isOpen_biUnion fun x _ => (chartAt _ x).open_source
      set e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)) :=
        chartAt (EuclideanSpace ℝ (Fin n)) a with he
      obtain ⟨C⟩ := exists_atlasOn_union_of_plApproximation_of_metrizable hA hUopen
        e.open_source A (AtlasOn.ofOpenPartialHomeomorph e)
      exact ⟨C.congr (by rw [Finset.set_biUnion_insert, union_comm])⟩
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := X)).elim_nhds_subcover
    (fun x : X => (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    fun x _ => chart_source_mem_nhds (EuclideanSpace ℝ (Fin n)) x
  obtain ⟨A⟩ := key t
  exact ⟨A.congr (univ_subset_iff.mp ht)⟩

theorem exists_chartedSpace_hasGroupoid_plGroupoid_of_plApproximation
    (hA : PLApproximation.{u} n) :
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin n)) X,
      letI := C
      HasGroupoid X (plGroupoid n) := by
  obtain ⟨A⟩ := exists_atlasOn_univ_of_plApproximation (X := X) hA
  exact ⟨A.chartedSpace, A.hasGroupoid⟩

end Induction

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ChartGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Smoothing.lean ======
section


open Set Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

def PLSmoothing (n : ℕ) : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    (C : ChartedSpace (EuclideanSpace ℝ (Fin n)) X),
    (letI := C; HasGroupoid X (plGroupoid n)) →
    ∃ C' : ChartedSpace (EuclideanSpace ℝ (Fin n)) X,
      letI := C'
      IsManifold (𝓡 n) ∞ X

def PLSmoothingModel (n : ℕ) : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    (C : ChartedSpace (EuclideanSpace ℝ (Fin n)) X),
    (letI := C; HasGroupoid X (plGroupoid n)) →
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N),
      IsManifold (𝓡 n) ∞ N ∧ Nonempty (X ≃ₜ N)

theorem plSmoothing_of_plSmoothingModel {n : ℕ} (h : PLSmoothingModel.{u} n) :
    PLSmoothing.{u} n := by
  intro X _ _ _ C hC
  obtain ⟨N, _, _, hN, ⟨e⟩⟩ := h C hC
  exact ⟨DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace e,
    DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback (I := 𝓡 n) (n := ∞) e⟩

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

theorem exists_isManifold_of_plApproximation_of_plSmoothing (hA : PLApproximation.{u} n)
    (hB : PLSmoothing.{u} n) :
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin n)) X,
      letI := C
      IsManifold (𝓡 n) ∞ X := by
  have hsc : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (H := EuclideanSpace ℝ (Fin n)) (M := X)
  obtain ⟨C, hC⟩ := exists_chartedSpace_hasGroupoid_plGroupoid_of_plApproximation (X := X) hA
  exact hB C hC

theorem plSmoothing_zero : PLSmoothing.{u} 0 := by
  intro Y _ _ _ C _
  refine ⟨C, ?_⟩
  let _ := C
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    (WithLp.equiv 2 (Fin 0 → ℝ)).subsingleton
  exact { compatible := fun _ _ =>
    mem_groupoid_of_pregroupoid.mpr ⟨contDiffOn_of_subsingleton, contDiffOn_of_subsingleton⟩ }

theorem exists_isManifold_zero {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] :
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin 0)) M,
      letI := C
      IsManifold (𝓡 0) ∞ M :=
  exists_isManifold_of_plApproximation_of_plSmoothing plApproximation_zero plSmoothing_zero

theorem exists_isManifold_three_of_plApproximation_of_plSmoothing {M : Type u}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (hA : PLApproximation.{u} 3)
    (hB : PLSmoothing.{u} 3) :
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M,
      letI := C
      IsManifold (𝓡 3) ∞ M :=
  exists_isManifold_of_plApproximation_of_plSmoothing hA hB

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Smoothing.lean ======
