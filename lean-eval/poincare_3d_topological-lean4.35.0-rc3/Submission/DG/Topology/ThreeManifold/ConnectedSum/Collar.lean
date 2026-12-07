-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/Quotient.lean, DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/Collar.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Attachment.Basic
import Submission.DG.Topology.Manifold.Attachment.AdjunctionSeparation
import Submission.DG.Topology.Manifold.BallChart.Defs
import Mathlib.Geometry.Manifold.Instances.Sphere

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/Quotient.lean ======
section


open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K]
  {n : ℕ} {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]

abbrev ConnectedSumQuotient (c : BallChart n I M) (d : BallChart n J N)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  AdjunctionSpace c.boundaryMap (d.boundaryMap ∘ a)

namespace ConnectedSumQuotient

variable (c : BallChart n I M) (d : BallChart n J N)
  (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

def mk : c.Punctured ⊕ d.Punctured → ConnectedSumQuotient c d a :=
  adjunctionMk c.boundaryMap (d.boundaryMap ∘ a)

def inl : c.Punctured → ConnectedSumQuotient c d a :=
  adjunctionCell c.boundaryMap (d.boundaryMap ∘ a)

def inr : d.Punctured → ConnectedSumQuotient c d a :=
  adjunctionLower (d.boundaryMap ∘ a)

@[simp]
theorem mk_inl (x : c.Punctured) : mk c d a (Sum.inl x) = inl c d a x := rfl

@[simp]
theorem mk_inr (x : d.Punctured) : mk c d a (Sum.inr x) = inr c d a x := rfl

theorem boundary_eq (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    inl c d a (c.boundaryMap z) = inr c d a (d.boundaryMap (a z)) :=
  adjunction_coherence c.boundaryMap (d.boundaryMap ∘ a) z

theorem continuous_inl : Continuous (inl c d a) :=
  continuous_adjunctionCell c.boundaryMap (d.boundaryMap ∘ a)

theorem continuous_inr : Continuous (inr c d a) :=
  continuous_adjunctionLower c.boundaryMap (d.boundaryMap ∘ a)

theorem inl_injective : Function.Injective (inl c d a) :=
  Manifold.Attachment.adjunctionCell_injective c.boundaryMap (d.boundaryMap ∘ a)
    (d.boundaryMap_injective.comp a.injective)

theorem inr_injective : Function.Injective (inr c d a) :=
  Manifold.Attachment.adjunctionLower_injective c.boundaryMap (d.boundaryMap ∘ a)
    c.boundaryMap_injective

theorem isQuotientMap_mk : _root_.Topology.IsQuotientMap (mk c d a) :=
  isQuotientMap_adjunctionMk c.boundaryMap (d.boundaryMap ∘ a)

theorem jointly_surjective (z : ConnectedSumQuotient c d a) :
    (∃ x, inl c d a x = z) ∨ (∃ y, inr c d a y = z) := by
  have h := Manifold.Attachment.adjunction_inclusions_cover c.boundaryMap (d.boundaryMap ∘ a)
  change z ∈ Set.range (inl c d a) ∪ Set.range (inr c d a)
  rw [show Set.range (inl c d a) ∪ Set.range (inr c d a) = Set.univ from h]
  exact Set.mem_univ z

theorem inl_eq_inr_iff (p : c.Punctured) (q : d.Punctured) :
    inl c d a p = inr c d a q ↔
      ∃ z, c.boundaryMap z = p ∧ d.boundaryMap (a z) = q :=
  adjunction_cell_eq_lower_iff c.boundaryMap (d.boundaryMap ∘ a)
    (d.boundaryMap_injective.comp a.injective) p q

theorem inl_ne_inr_of_forall (p : c.Punctured) (q : d.Punctured)
    (h : ∀ z, c.boundaryMap z = p → d.boundaryMap (a z) ≠ q) :
    inl c d a p ≠ inr c d a q := by
  intro hpq
  obtain ⟨z, hz, hz'⟩ := (inl_eq_inr_iff c d a p q).mp hpq
  exact h z hz hz'

theorem nonempty_sphere_of_neZero [NeZero n] :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  let ⟨z, hz⟩ := NormedSpace.sphere_nonempty.mpr (by norm_num : (0:ℝ) ≤ 1)
  ⟨⟨z, hz⟩⟩

instance instT2Space [T2Space M] [T2Space N] : T2Space (ConnectedSumQuotient c d a) :=
  DifferentialGeometry.Topology.Manifold.Attachment.adjunction_t2Space c.boundaryMap
    (d.boundaryMap ∘ a)
    c.boundaryMap_injective (d.boundaryMap_injective.comp a.injective)
    c.continuous_boundaryMap (d.continuous_boundaryMap.comp a.continuous)

instance instCompactSpace [CompactSpace c.Punctured] [CompactSpace d.Punctured] :
    CompactSpace (ConnectedSumQuotient c d a) :=
  Quot.compactSpace

instance instConnectedSpace [ConnectedSpace c.Punctured] [ConnectedSpace d.Punctured]
    [Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)] :
    ConnectedSpace (ConnectedSumQuotient c d a) :=
  DifferentialGeometry.Topology.connectedSpace_adjunctionSpace c.boundaryMap
    (d.boundaryMap ∘ a)

instance instPathConnectedSpace [PathConnectedSpace c.Punctured]
    [PathConnectedSpace d.Punctured]
    [Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)] :
    PathConnectedSpace (ConnectedSumQuotient c d a) :=
  DifferentialGeometry.Topology.pathConnectedSpace_adjunctionSpace c.boundaryMap
    (d.boundaryMap ∘ a)

theorem isOpen_image_inl {U : Set c.Punctured} (hU : IsOpen U)
    (hdisj : ∀ z, c.boundaryMap z ∉ U) :
    IsOpen (inl c d a '' U) := by
  have hcoe : (adjunctionMk c.boundaryMap (d.boundaryMap ∘ a)) ⁻¹'
      (inl c d a '' U) = Sum.inl '' U := by
    ext s
    constructor
    · rintro ⟨p, hpU, hp⟩
      cases s with
      | inl x =>
          refine ⟨x, ?_, rfl⟩
          rwa [← (inl_injective c d a hp)]
      | inr y =>
          obtain ⟨z, hz, -⟩ := (inl_eq_inr_iff c d a p y).mp hp
          exact absurd (hz.symm ▸ hpU) (hdisj z)
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  change IsOpen[TopologicalSpace.coinduced
    (adjunctionMk c.boundaryMap (d.boundaryMap ∘ a)) inferInstance] (inl c d a '' U)
  rw [isOpen_coinduced, hcoe]
  exact isOpenMap_inl U hU

theorem isOpen_image_inr {V : Set d.Punctured} (hV : IsOpen V)
    (hdisj : ∀ z, d.boundaryMap z ∉ V) :
    IsOpen (inr c d a '' V) := by
  have hcoe : (adjunctionMk c.boundaryMap (d.boundaryMap ∘ a)) ⁻¹'
      (inr c d a '' V) = Sum.inr '' V := by
    ext s
    constructor
    · rintro ⟨q, hqV, hq⟩
      cases s with
      | inr y =>
          refine ⟨y, ?_, rfl⟩
          rwa [← (inr_injective c d a hq)]
      | inl x =>
          obtain ⟨z, -, hz⟩ := (inl_eq_inr_iff c d a x q).mp hq.symm
          exact absurd (hz.symm ▸ hqV) (hdisj (a z))
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  change IsOpen[TopologicalSpace.coinduced
    (adjunctionMk c.boundaryMap (d.boundaryMap ∘ a)) inferInstance] (inr c d a '' V)
  rw [isOpen_coinduced, hcoe]
  exact isOpenMap_inr V hV

theorem isOpen_image_union {U : Set c.Punctured} {V : Set d.Punctured} (hU : IsOpen U)
    (hV : IsOpen V) (hdisjU : ∀ z, c.boundaryMap z ∉ U)
    (hdisjV : ∀ z, d.boundaryMap z ∉ V) :
    IsOpen (inl c d a '' U ∪ inr c d a '' V) :=
  (isOpen_image_inl c d a hU hdisjU).union (isOpen_image_inr c d a hV hdisjV)

end ConnectedSumQuotient

theorem frontier_half_le_subset_eq_zero {α : Type*} [TopologicalSpace α] (f : α → ℝ)
    (hf : Continuous f) : frontier {p : α | 0 ≤ f p} ⊆ {p | f p = 0} := by
  intro p hp
  have hcl : p ∈ closure {q : α | 0 ≤ f q} := frontier_subset_closure hp
  have hcl' : p ∈ closure ({q : α | 0 ≤ f q}ᶜ) := by
    have h : p ∈ frontier ({q : α | 0 ≤ f q}ᶜ) := by
      rwa [frontier_compl]
    exact frontier_subset_closure h
  have hge : 0 ≤ f p :=
    closure_minimal (fun q hq => hq) (isClosed_le continuous_const hf) hcl
  have hle : f p ≤ 0 := by
    refine closure_minimal (fun q hq => ?_) (isClosed_le hf continuous_const) hcl'
    have hq' : ¬ (0 ≤ f q) := hq
    exact le_of_lt (not_le.mp hq')
  exact le_antisymm hle hge

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/Quotient.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/Collar.lean ======
section


open scoped Manifold ContDiff

noncomputable section

namespace DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace BallChart

variable {n : ℕ} (c : BallChart n I M)

theorem closedBall_one_subset_source : Metric.closedBall 0 1 ⊆ c.chart.source := by
  intro x hx
  apply c.closedBall_subset_source
  change dist x 0 ≤ 2
  exact le_trans (Metric.mem_closedBall.mp hx) (by norm_num)

theorem norm_radial (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {r : ℝ} (hr : 0 ≤ r) : ‖r • (z : EuclideanSpace ℝ (Fin n))‖ = r := by
  have hz : ‖(z : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using z.2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hz, mul_one]

def radialMap (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (r : ℝ) (hr : r ∈ Set.Icc 1 2) : c.Punctured :=
  ⟨c.chart (r • (z : EuclideanSpace ℝ (Fin n))), by
    rintro ⟨x, hx, h⟩
    have hr0 : 0 ≤ r := le_trans (by norm_num) hr.1
    have hs : r • (z : EuclideanSpace ℝ (Fin n)) ∈ c.chart.source := by
      apply c.closedBall_subset_source
      change dist (r • (z : EuclideanSpace ℝ (Fin n))) 0 ≤ 2
      rw [dist_zero_right, norm_radial z hr0]
      exact hr.2
    have heq : x = r • (z : EuclideanSpace ℝ (Fin n)) :=
      c.chart.toPartialEquiv.injOn (c.ball_subset_source hx) hs h
    have hxnorm : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    rw [heq, norm_radial z hr0] at hxnorm
    exact (not_lt_of_ge hr.1) hxnorm⟩

@[simp]
theorem radialMap_val (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (r : ℝ) (hr : r ∈ Set.Icc 1 2) :
    (c.radialMap z r hr : M) = c.chart (r • (z : EuclideanSpace ℝ (Fin n))) := rfl

@[simp]
theorem radialMap_one (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hr : (1 : ℝ) ∈ Set.Icc 1 2) : c.radialMap z 1 hr = c.boundaryMap z := by
  apply Subtype.ext
  simp only [radialMap_val, boundaryMap_val, one_smul]

theorem isCompact_closedBall_image : IsCompact (c.chart '' Metric.closedBall 0 1) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).image_of_continuousOn
    (c.chart.contMDiffOn_toFun.continuousOn.mono c.closedBall_one_subset_source)

def interior [T2Space M] : TopologicalSpace.Opens M :=
  ⟨(c.chart '' Metric.closedBall 0 1)ᶜ, c.isCompact_closedBall_image.isClosed.isOpen_compl⟩

@[simp]
theorem mem_interior [T2Space M] {x : M} :
    x ∈ c.interior ↔ x ∉ c.chart '' Metric.closedBall 0 1 := Iff.rfl

def interiorToPunctured [T2Space M] (x : c.interior) : c.Punctured :=
  ⟨x, by
    rintro ⟨y, hy, h⟩
    exact x.2 ⟨y, le_of_lt (Metric.mem_ball.mp hy), h⟩⟩

@[simp]
theorem interiorToPunctured_val [T2Space M] (x : c.interior) :
    (c.interiorToPunctured x : M) = x := rfl

theorem continuous_interiorToPunctured [T2Space M] : Continuous c.interiorToPunctured :=
  continuous_subtype_val.subtype_mk _

theorem interiorToPunctured_injective [T2Space M] :
    Function.Injective c.interiorToPunctured := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : c.Punctured => (z : M)) h)

theorem interior_boundary_cover [T2Space M] (x : c.Punctured) :
    (∃ y, c.interiorToPunctured y = x) ∨ (∃ z, c.boundaryMap z = x) := by
  classical
  by_cases hx : (x : M) ∈ c.chart '' Metric.closedBall 0 1
  · obtain ⟨y, hy, heq⟩ := hx
    have hynot : ¬dist y 0 < 1 := by
      intro hylt
      exact x.2 ⟨y, hylt, heq⟩
    have hyone : dist y 0 = 1 :=
      le_antisymm (Metric.mem_closedBall.mp hy) (le_of_not_gt hynot)
    exact Or.inr ⟨⟨y, hyone⟩, Subtype.ext heq⟩
  · exact Or.inl ⟨⟨x, hx⟩, rfl⟩

end BallChart

namespace ConnectedSumQuotient

def collarInterval : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), isOpen_Ioo⟩

abbrev CollarDomain :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × collarInterval

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
  (c : BallChart 3 I M) (d : BallChart 3 J N)
  (a : Diffeomorph (𝓡 2) (𝓡 2)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)

theorem collar_left_radius (t : collarInterval) (ht : 0 ≤ (t : ℝ)) :
    1 + (t : ℝ) ∈ Set.Ico 1 (3 / 2 : ℝ) := by
  have htupper := t.2.2
  constructor <;> linarith

theorem collar_right_radius (t : collarInterval) (ht : (t : ℝ) ≤ 0) :
    1 - (t : ℝ) ∈ Set.Ico 1 (3 / 2 : ℝ) := by
  have htlower := t.2.1
  constructor <;> linarith

def collarMap (p : CollarDomain) : ConnectedSumQuotient c d a.toHomeomorph :=
  if ht : 0 ≤ (p.2 : ℝ) then
    inl c d a.toHomeomorph (c.radialMap p.1 (1 + (p.2 : ℝ)) (by
      have hr := collar_left_radius p.2 ht
      exact ⟨hr.1, le_trans (le_of_lt hr.2) (by norm_num)⟩))
  else
    inr c d a.toHomeomorph (d.radialMap (a p.1) (1 - (p.2 : ℝ)) (by
      have hr := collar_right_radius p.2 (le_of_lt (lt_of_not_ge ht))
      exact ⟨hr.1, le_trans (le_of_lt hr.2) (by norm_num)⟩))

theorem collarMap_of_nonneg (p : CollarDomain) (ht : 0 ≤ (p.2 : ℝ)) :
    collarMap c d a p = inl c d a.toHomeomorph
      (c.radialMap p.1 (1 + (p.2 : ℝ)) (by
        have hr := collar_left_radius p.2 ht
        exact ⟨hr.1, le_trans (le_of_lt hr.2) (by norm_num)⟩)) := by
  simp only [collarMap, dite_eq_left ht]

theorem collarMap_of_neg (p : CollarDomain) (ht : (p.2 : ℝ) < 0) :
    collarMap c d a p = inr c d a.toHomeomorph
      (d.radialMap (a p.1) (1 - (p.2 : ℝ)) (by
        have hr := collar_right_radius p.2 ht.le
        exact ⟨hr.1, le_trans (le_of_lt hr.2) (by norm_num)⟩)) := by
  simp only [collarMap, dite_eq_right (not_le.mpr ht)]

theorem collarMap_zero_left (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    collarMap c d a (z, ⟨0, by constructor <;> norm_num [collarInterval]⟩) =
      inl c d a.toHomeomorph (c.boundaryMap z) := by
  simp [collarMap]

theorem collarMap_zero_right (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    collarMap c d a (z, ⟨0, by constructor <;> norm_num [collarInterval]⟩) =
      inr c d a.toHomeomorph (d.boundaryMap (a z)) := by
  rw [collarMap_zero_left]
  exact boundary_eq c d a.toHomeomorph z

def interiorLeft [T2Space M] : c.interior → ConnectedSumQuotient c d a.toHomeomorph :=
  inl c d a.toHomeomorph ∘ c.interiorToPunctured

def interiorRight [T2Space N] : d.interior → ConnectedSumQuotient c d a.toHomeomorph :=
  inr c d a.toHomeomorph ∘ d.interiorToPunctured

theorem continuous_interiorLeft [T2Space M] : Continuous (interiorLeft c d a) :=
  (continuous_inl c d a.toHomeomorph).comp c.continuous_interiorToPunctured

theorem continuous_interiorRight [T2Space N] : Continuous (interiorRight c d a) :=
  (continuous_inr c d a.toHomeomorph).comp d.continuous_interiorToPunctured

theorem interiorLeft_injective [T2Space M] : Function.Injective (interiorLeft c d a) :=
  (inl_injective c d a.toHomeomorph).comp c.interiorToPunctured_injective

theorem interiorRight_injective [T2Space N] : Function.Injective (interiorRight c d a) :=
  (inr_injective c d a.toHomeomorph).comp d.interiorToPunctured_injective

theorem interior_collar_cover [T2Space M] [T2Space N]
    (x : ConnectedSumQuotient c d a.toHomeomorph) :
    (∃ y, interiorLeft c d a y = x) ∨
      (∃ y, interiorRight c d a y = x) ∨ (∃ p, collarMap c d a p = x) := by
  obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := jointly_surjective c d a.toHomeomorph x
  · obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := c.interior_boundary_cover y
    · exact Or.inl ⟨z, rfl⟩
    · exact Or.inr (Or.inr ⟨(z, ⟨0, by constructor <;> norm_num [collarInterval]⟩),
        collarMap_zero_left c d a z⟩)
  · obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := d.interior_boundary_cover y
    · exact Or.inr (Or.inl ⟨z, rfl⟩)
    · refine Or.inr (Or.inr ⟨(a.symm z, ⟨0, by constructor <;> norm_num [collarInterval]⟩), ?_⟩)
      simpa only [a.apply_symm_apply] using collarMap_zero_right c d a (a.symm z)

theorem mem_chart_source_of_norm_le_two {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 2) :
    x ∈ c.chart.source :=
  c.closedBall_subset_source (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)

theorem continuous_radialFamily
    (z : CollarDomain → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (r : CollarDomain → ℝ) (hz : Continuous z) (hr : Continuous r)
    (h1 : ∀ p, 1 ≤ r p) (h2 : ∀ p, r p ≤ 2) :
    Continuous fun p => c.radialMap (z p) (r p) ⟨h1 p, h2 p⟩ := by
  have hsmul : Continuous fun p : CollarDomain =>
      r p • ((z p : EuclideanSpace ℝ (Fin 3))) :=
    hr.smul (continuous_subtype_val.comp hz)
  have hsrc : ∀ p : CollarDomain,
      r p • ((z p : EuclideanSpace ℝ (Fin 3))) ∈ c.chart.source := by
    intro p
    refine mem_chart_source_of_norm_le_two c ?_
    have hz1 : ‖(z p : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using (z p).2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one (h1 p)), hz1, mul_one]
    exact h2 p
  have hchart : Continuous fun p : CollarDomain =>
      (⟨c.chart (r p • ((z p : EuclideanSpace ℝ (Fin 3)))),
        (c.radialMap (z p) (r p) ⟨h1 p, h2 p⟩).2⟩ : c.Punctured) :=
    ((c.chart.contMDiffOn_toFun.continuousOn.comp_continuous hsmul hsrc)).subtype_mk _
  convert hchart using 1
  funext p
  exact Subtype.ext rfl

def radialLeftClamp : CollarDomain → c.Punctured :=
  fun p => c.radialMap p.1 (max 1 (1 + (p.2 : ℝ))) (by
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    have h := p.2.2.2
    linarith)

theorem continuous_radialLeftClamp : Continuous (radialLeftClamp c) := by
  have hr : Continuous fun p : CollarDomain => max 1 (1 + (p.2 : ℝ)) :=
    continuous_const.max (continuous_const.add (continuous_subtype_val.comp continuous_snd))
  refine continuous_radialFamily c (fun p => p.1) (fun p => max 1 (1 + (p.2 : ℝ)))
    continuous_fst hr ?_ ?_
  · intro p; exact le_max_left _ _
  · intro p
    refine max_le (by norm_num) ?_
    have h := p.2.2.2
    linarith

theorem radialLeftClamp_of_nonneg (p : CollarDomain) (ht : 0 ≤ (p.2 : ℝ)) :
    radialLeftClamp c p = c.radialMap p.1 (1 + (p.2 : ℝ))
      (by
        have h := collar_left_radius p.2 ht
        exact ⟨h.1, le_trans (le_of_lt h.2) (by norm_num)⟩) := by
  apply Subtype.ext
  change c.chart ((max 1 (1 + (p.2 : ℝ))) • ((p.1 : EuclideanSpace ℝ (Fin 3)))) =
    c.chart ((1 + (p.2 : ℝ)) • ((p.1 : EuclideanSpace ℝ (Fin 3))))
  rw [max_eq_right (by linarith : (1 : ℝ) ≤ 1 + (p.2 : ℝ))]

def radialRightClamp (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    CollarDomain → c.Punctured :=
  fun p => c.radialMap z (max 1 (1 - (p.2 : ℝ))) (by
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    have h := p.2.2.1
    linarith)

theorem continuous_radialRightClamp
    (z : CollarDomain → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hz : Continuous z) :
    Continuous fun p => radialRightClamp c (z p) p := by
  have hr : Continuous fun p : CollarDomain => max 1 (1 - (p.2 : ℝ)) :=
    continuous_const.max (continuous_const.sub (continuous_subtype_val.comp continuous_snd))
  refine continuous_radialFamily c z (fun p => max 1 (1 - (p.2 : ℝ))) hz hr ?_ ?_
  · intro p; exact le_max_left _ _
  · intro p
    refine max_le (by norm_num) ?_
    have h := p.2.2.1
    linarith

theorem radialRightClamp_of_neg (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (p : CollarDomain) (ht : (p.2 : ℝ) < 0) :
    radialRightClamp c z p = c.radialMap z (1 - (p.2 : ℝ))
      (by
        have h := collar_right_radius p.2 ht.le
        exact ⟨h.1, le_trans (le_of_lt h.2) (by norm_num)⟩) := by
  apply Subtype.ext
  change c.chart ((max 1 (1 - (p.2 : ℝ))) • ((z : EuclideanSpace ℝ (Fin 3)))) =
    c.chart ((1 - (p.2 : ℝ)) • ((z : EuclideanSpace ℝ (Fin 3))))
  rw [max_eq_right (by linarith : (1 : ℝ) ≤ 1 - (p.2 : ℝ))]

def collarLeft : CollarDomain → ConnectedSumQuotient c d a.toHomeomorph :=
  fun p => inl c d a.toHomeomorph (radialLeftClamp c p)

def collarRight : CollarDomain → ConnectedSumQuotient c d a.toHomeomorph :=
  fun p => inr c d a.toHomeomorph (radialRightClamp d (a p.1) p)

theorem continuous_collarLeft : Continuous (collarLeft c d a) :=
  (continuous_inl c d a.toHomeomorph).comp (continuous_radialLeftClamp c)

theorem continuous_collarRight : Continuous (collarRight c d a) := by
  have hz : Continuous fun p : CollarDomain => a p.1 :=
    Continuous.comp a.toHomeomorph.continuous_toFun continuous_fst
  exact (continuous_inr c d a.toHomeomorph).comp (continuous_radialRightClamp d _ hz)

theorem collarLeft_of_nonneg (p : CollarDomain) (ht : 0 ≤ (p.2 : ℝ)) :
    collarLeft c d a p = collarMap c d a p := by
  rw [collarMap_of_nonneg c d a p ht]
  exact congrArg (inl c d a.toHomeomorph) (radialLeftClamp_of_nonneg c p ht)

theorem collarRight_of_neg (p : CollarDomain) (ht : (p.2 : ℝ) < 0) :
    collarRight c d a p = collarMap c d a p := by
  rw [collarMap_of_neg c d a p ht]
  exact congrArg (inr c d a.toHomeomorph) (radialRightClamp_of_neg d (a p.1) p ht)

theorem collarLeft_eq_collarRight_of_eq_zero (p : CollarDomain) (ht : (p.2 : ℝ) = 0) :
    collarLeft c d a p = collarRight c d a p := by
  have hleft : radialLeftClamp c p = c.boundaryMap p.1 := by
    apply Subtype.ext
    change c.chart ((max 1 (1 + (p.2 : ℝ))) • ((p.1 : EuclideanSpace ℝ (Fin 3)))) =
      c.chart ((p.1 : EuclideanSpace ℝ (Fin 3)))
    rw [ht]
    norm_num
  have hright : radialRightClamp d (a p.1) p = d.boundaryMap (a p.1) := by
    apply Subtype.ext
    change d.chart ((max 1 (1 - (p.2 : ℝ))) •
        (((a p.1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)))) =
      d.chart (((a p.1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)))
    rw [ht]
    norm_num
  rw [collarLeft, collarRight, hleft, hright]
  exact boundary_eq c d a.toHomeomorph p.1

theorem collarMap_eq_if :
    collarMap c d a = fun p : CollarDomain =>
      if 0 ≤ (p.2 : ℝ) then collarLeft c d a p else collarRight c d a p := by
  funext p
  by_cases ht : 0 ≤ (p.2 : ℝ)
  · rw [ite_eq_left ht, ← collarLeft_of_nonneg c d a p ht]
  · rw [ite_eq_right ht, ← collarRight_of_neg c d a p (lt_of_not_ge ht)]

theorem continuous_collarMap : Continuous (collarMap c d a) := by
  rw [collarMap_eq_if]
  refine continuous_if ?_ (continuous_collarLeft c d a).continuousOn
    (continuous_collarRight c d a).continuousOn
  intro p hp
  exact collarLeft_eq_collarRight_of_eq_zero c d a p
    (frontier_half_le_subset_eq_zero (fun q : CollarDomain => (q.2 : ℝ))
      (continuous_subtype_val.comp continuous_snd) hp)

end ConnectedSumQuotient

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/Collar.lean ======
