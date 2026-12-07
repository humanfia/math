-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/RegularZero/Atlas.lean, DifferentialGeometry/Topology/Manifold/RegularZero/Tangent.lean, DifferentialGeometry/Topology/Morse/RegularZeroCoordinates.lean, DifferentialGeometry/Topology/Morse/RegularZeroAtlas.lean, DifferentialGeometry/Topology/Morse/RegularZeroTangent.lean, DifferentialGeometry/Topology/Morse/CriticalImageNull.lean, DifferentialGeometry/Topology/Morse/RelativePerturbationDifferential.lean, DifferentialGeometry/Topology/Morse/RelativePerturbationZeroLocus.lean, DifferentialGeometry/Topology/Morse/RelativePerturbationHessian.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.RegularZero.Coordinates
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Submission.DG.Topology.Morse.RelativePerturbationFamily

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/RegularZero/Atlas.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Manifold.RegularZero
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {g : A → B} {S : Set A} {n : ℕ∞ω}

private def coordinates (hn : n ≠ 0) (hs : IsOpen S) (hg : ContDiffOn ℝ n g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) (x : {y : A // y ∈ S ∧ g y = 0}) :=
  (exists_coordinates_finrank hn hs hg x.property.1 (hr x x.property.1 x.property.2)).choose

private theorem coordinates_spec (hn : n ≠ 0) (hs : IsOpen S) (hg : ContDiffOn ℝ n g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) (x : {y : A // y ∈ S ∧ g y = 0}) :
    x.val ∈ (coordinates hn hs hg hr x).source ∧
      (coordinates hn hs hg hr x).source ⊆ S ∧
      (∀ y, (coordinates hn hs hg hr x y).1 = g y) ∧
      (coordinates hn hs hg hr x x.val).2 = 0 :=
  (exists_coordinates_finrank hn hs hg x.property.1 (hr x x.property.1 x.property.2)).choose_spec


def chart (hn : n ≠ 0) (hs : IsOpen S) (hg : ContDiffOn ℝ n g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) (x : {y : A // y ∈ S ∧ g y = 0}) :
    OpenPartialHomeomorph {y : A // y ∈ S ∧ g y = 0}
      (Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) :=
  fiberChart g (coordinates hn hs hg hr x)
    (coordinates_spec hn hs hg hr x).2.2.1 (coordinates_spec hn hs hg hr x).2.1 x


theorem mem_chart_source (hn : n ≠ 0) (hs : IsOpen S) (hg : ContDiffOn ℝ n g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) (x : {y : A // y ∈ S ∧ g y = 0}) :
    x ∈ (chart hn hs hg hr x).source := (coordinates_spec hn hs hg hr x).1


theorem chart_center (hn : n ≠ 0) (hs : IsOpen S) (hg : ContDiffOn ℝ n g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) (x : {y : A // y ∈ S ∧ g y = 0}) :
    chart hn hs hg hr x x = 0 := (coordinates_spec hn hs hg hr x).2.2.2


theorem contDiffOn_chart_symm (hn : n ≠ 0) (hs : IsOpen S) (hg : ContDiffOn ℝ n g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) (x : {y : A // y ∈ S ∧ g y = 0}) :
    ContDiffOn ℝ n (fun z => ((chart hn hs hg hr x).symm z).val)
      (chart hn hs hg hr x).target := by
  apply contDiffOn_fiberChart_symm


theorem contDiffOn_chart_transition (hn : n ≠ 0) (hs : IsOpen S) (hg : ContDiffOn ℝ n g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x))
    (x y : {z : A // z ∈ S ∧ g z = 0}) :
    ContDiffOn ℝ n ((chart hn hs hg hr y) ∘ (chart hn hs hg hr x).symm)
      ((chart hn hs hg hr x).target ∩
        (chart hn hs hg hr x).symm ⁻¹' (chart hn hs hg hr y).source) :=
  by apply contDiffOn_fiberChart_transition


@[reducible]
def chartedSpace (hn : n ≠ 0) (hs : IsOpen S) (hg : ContDiffOn ℝ n g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) :
    ChartedSpace (Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ)
      {y : A // y ∈ S ∧ g y = 0} where
  atlas := range (chart hn hs hg hr)
  chartAt := chart hn hs hg hr
  mem_chart_source := mem_chart_source hn hs hg hr
  chart_mem_atlas x := ⟨x,rfl⟩


theorem isManifold (hn : n ≠ 0) (hs : IsOpen S) (hg : ContDiffOn ℝ n g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) :
    let _ := chartedSpace hn hs hg hr
    IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) n
      {y : A // y ∈ S ∧ g y = 0} := by
  let _ := chartedSpace hn hs hg hr
  apply isManifold_of_contDiffOn
  rintro e e' ⟨x,rfl⟩ ⟨y,rfl⟩
  simpa using contDiffOn_chart_transition hn hs hg hr x y


theorem contMDiff_inclusion (hn : n ≠ 0) (hs : IsOpen S) (hg : ContDiffOn ℝ n g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) :
    let _ := chartedSpace hn hs hg hr
    ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) 𝓘(ℝ, A) n
      (Subtype.val : {y : A // y ∈ S ∧ g y = 0} → A) := by
  let _ := chartedSpace hn hs hg hr
  let _ := isManifold hn hs hg hr
  change ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) 𝓘(ℝ, A) n
    (Subtype.val : {y : A // y ∈ S ∧ g y = 0} → A)
  intro x
  let C := Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ
  let c := chart hn hs hg hr x
  have hx : x ∈ c.source := mem_chart_source hn hs hg hr x
  have hc : ContDiffAt ℝ n (fun z => (c.symm z).val) (c x) :=
    (contDiffOn_chart_symm hn hs hg hr x).contDiffAt
      (c.open_target.mem_nhds (c.map_source hx))
  have hh := hc.contMDiffAt.comp x (contMDiffAt_extChartAt (I := 𝓘(ℝ, C)) (n := n) (x := x))
  apply hh.congr_of_eventuallyEq
  filter_upwards [chart_source_mem_nhds C x] with y hy
  change y.val = (c.symm (c y)).val
  exact (congrArg Subtype.val (c.left_inv hy)).symm

end DifferentialGeometry.Manifold.RegularZero
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/RegularZero/Atlas.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/RegularZero/Tangent.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Manifold.RegularZero
variable {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  {S : Set A} {n : ℕ∞ω}


theorem injective_fderiv_fiberChart_symm (hn : n ≠ 0) (g : A → B)
    (Φ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B × C) A (B × C) n)
    (hΦ : ∀ y, (Φ y).1 = g y) (hΦS : Φ.source ⊆ S)
    (a : {y : A // y ∈ S ∧ g y = 0}) {z : C}
    (hz : z ∈ (fiberChart g Φ hΦ hΦS a).target) :
    Injective (fderiv ℝ (fun u => ((fiberChart g Φ hΦ hΦS a).symm u).val) z) := by
  let c := fiberChart g Φ hΦ hΦS a
  let h : C → A := fun u => (c.symm u).val
  have hh : DifferentiableAt ℝ h z :=
    ((contDiffOn_fiberChart_symm g Φ hΦ hΦS a).contDiffAt
      (c.open_target.mem_nhds hz)).differentiableAt hn
  have hs : h z ∈ Φ.source := c.map_target hz
  have hF : DifferentiableAt ℝ (fun y => (Φ y).2) (h z) :=
    (((contMDiffOn_iff_contDiffOn.mp Φ.contMDiffOn).contDiffAt
      (Φ.open_source.mem_nhds hs)).snd).differentiableAt hn
  have heq : (fun u => (Φ (h u)).2) =ᶠ[𝓝 z] id := by
    filter_upwards [c.open_target.mem_nhds hz] with u hu
    rw [show h u = Φ.symm (0,u) from fiberChart_symm_apply g Φ hΦ hΦS a hu]
    exact congrArg Prod.snd (Φ.right_inv hu)
  have hid : (fderiv ℝ (fun y => (Φ y).2) (h z)).comp (fderiv ℝ h z) = ContinuousLinearMap.id ℝ C := by
    exact (hF.hasFDerivAt.comp z hh.hasFDerivAt).unique
      ((hasFDerivAt_id z).congr_of_eventuallyEq heq)
  intro v w hvw
  have hh := congrArg (fderiv ℝ (fun y => (Φ y).2) (h z)) hvw
  change ((fderiv ℝ (fun y => (Φ y).2) (h z)).comp (fderiv ℝ h z)) v =
    ((fderiv ℝ (fun y => (Φ y).2) (h z)).comp (fderiv ℝ h z)) w at hh
  simpa only [hid, ContinuousLinearMap.id_apply] using hh

section FiniteDimension
variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] {g : A → B}


theorem mfderiv_inclusion (hn : n ≠ 0) (hs : IsOpen S) (hg : ContDiffOn ℝ n g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) (x : {y : A // y ∈ S ∧ g y = 0}) :
    let _ := chartedSpace hn hs hg hr
    (show (Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) →L[ℝ] A from
      mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) 𝓘(ℝ, A)
        (Subtype.val : {y : A // y ∈ S ∧ g y = 0} → A) x) =
      fderiv ℝ (fun u => ((chart hn hs hg hr x).symm u).val)
        (chart hn hs hg hr x x) := by
  let _ := chartedSpace hn hs hg hr
  let c := chart hn hs hg hr x
  have hh := (contDiffOn_chart_symm hn hs hg hr x).contDiffAt
    (c.open_target.mem_nhds (c.map_source (mem_chart_source hn hs hg hr x)))
  have hd : HasMFDerivAt 𝓘(ℝ, Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) 𝓘(ℝ, A)
      (Subtype.val : {y : A // y ∈ S ∧ g y = 0} → A) x
      (fderiv ℝ (fun u => (c.symm u).val) (c x)) := by
    refine ⟨continuous_subtype_val.continuousAt,?_⟩
    simp only [mfld_simps]
    exact hh.differentiableAt hn |>.hasFDerivAt.hasFDerivWithinAt
  exact hd.mfderiv


theorem injective_mfderiv_inclusion (hn : n ≠ 0) (hs : IsOpen S) (hg : ContDiffOn ℝ n g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) (x : {y : A // y ∈ S ∧ g y = 0}) :
    let _ := chartedSpace hn hs hg hr
    Injective (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) 𝓘(ℝ, A)
      (Subtype.val : {y : A // y ∈ S ∧ g y = 0} → A) x) := by
  let _ := chartedSpace hn hs hg hr
  let L : (Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) →L[ℝ] A :=
    mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) 𝓘(ℝ, A)
      (Subtype.val : {y : A // y ∈ S ∧ g y = 0} → A) x
  change Injective L
  have he : L = fderiv ℝ (fun u => ((chart hn hs hg hr x).symm u).val)
      (chart hn hs hg hr x x) := mfderiv_inclusion hn hs hg hr x
  rw [he]
  unfold chart
  apply injective_fderiv_fiberChart_symm hn
  exact (chart hn hs hg hr x).map_source (mem_chart_source hn hs hg hr x)


theorem range_mfderiv_inclusion (hn : n ≠ 0) (hs : IsOpen S) (hg : ContDiffOn ℝ n g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) (x : {y : A // y ∈ S ∧ g y = 0}) :
    let _ := chartedSpace hn hs hg hr
    LinearMap.range (show (Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) →ₗ[ℝ] A from
      (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) 𝓘(ℝ, A)
        (Subtype.val : {y : A // y ∈ S ∧ g y = 0} → A) x).toLinearMap) =
      (fderiv ℝ g x.val).ker := by
  let _ := chartedSpace hn hs hg hr
  let P := Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ
  let L : P →L[ℝ] A := mfderiv 𝓘(ℝ, P) 𝓘(ℝ, A)
    (Subtype.val : {y : A // y ∈ S ∧ g y = 0} → A) x
  let c := chart hn hs hg hr x
  let h : P → A := fun u => (c.symm u).val
  have hx : x ∈ c.source := mem_chart_source hn hs hg hr x
  have hhx : h (c x) = x.val := congrArg Subtype.val (c.left_inv hx)
  have hh : DifferentiableAt ℝ h (c x) :=
    ((contDiffOn_chart_symm hn hs hg hr x).contDiffAt
      (c.open_target.mem_nhds (c.map_source hx))).differentiableAt hn
  have he : L = fderiv ℝ h (c x) := mfderiv_inclusion hn hs hg hr x
  have hg' : DifferentiableAt ℝ g (h (c x)) := by
    rw [hhx]
    exact (hg.contDiffAt (hs.mem_nhds x.property.1)).differentiableAt hn
  have hzero : (fun u : P => g (h u)) = fun _ => 0 := funext fun u => (c.symm u).property.2
  have hcomp : (fderiv ℝ g x.val).comp L = 0 := by
    rw [he, ← hhx]
    exact (hg'.hasFDerivAt.comp (c x) hh.hasFDerivAt).unique
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : B) (c x)).congr_of_eventuallyEq (Eventually.of_forall fun u => congrFun hzero u))
  have hle : L.toLinearMap.range ≤ (fderiv ℝ g x.val).ker := by
    rintro v ⟨u,rfl⟩
    exact congrArg (fun T : P →L[ℝ] B => T u) hcomp
  change L.toLinearMap.range = (fderiv ℝ g x.val).ker
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [LinearMap.finrank_range_of_inj (show Injective L from injective_mfderiv_inclusion hn hs hg hr x)]
  have hk := (fderiv ℝ g x.val).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (hr x x.property.1 x.property.2), finrank_top] at hk
  rw [Module.finrank_fin_fun]
  omega

end FiniteDimension
end DifferentialGeometry.Manifold.RegularZero
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/RegularZero/Tangent.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/RegularZeroCoordinates.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Morse
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]


theorem exists_regular_coordinates [FiniteDimensional ℝ B]
    {g : A → B} {a : A} (hg : ContDiffAt ℝ 1 g a)
    (hreg : Surjective (fderiv ℝ g a)) {s : Set A} (hs : IsOpen s) (ha : a ∈ s) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B × (fderiv ℝ g a).ker)
        A (B × (fderiv ℝ g a).ker) 1,
      a ∈ Φ.source ∧ Φ.source ⊆ s ∧
      (∀ y, (Φ y).1 = g y) ∧ (Φ a).2 = 0 := by
  obtain ⟨U,hUsub,hU,haU⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hg.eventually (by norm_num)) (hs.mem_nhds ha))
  have hgU : ContDiffOn ℝ 1 g U := by
    intro y hy
    have hh : ContDiffAt ℝ 1 g y := (hUsub hy).1
    exact hh.contDiffWithinAt
  obtain ⟨Φ,haΦ,hΦU,hΦ,ha0⟩ :=
    DifferentialGeometry.Manifold.RegularZero.exists_coordinates one_ne_zero hU hgU haU hreg
  exact ⟨Φ,haΦ,fun y hy => (hUsub (hΦU hy)).2,hΦ,ha0⟩

omit [CompleteSpace A] in
theorem exists_regular_coordinates_finrank [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    {g : A → B} {a : A} (hg : ContDiffAt ℝ 1 g a)
    (hreg : Surjective (fderiv ℝ g a)) {s : Set A} (hs : IsOpen s) (ha : a ∈ s) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, A)
        𝓘(ℝ, B × (Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ))
        A (B × (Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ)) 1,
      a ∈ Φ.source ∧ Φ.source ⊆ s ∧
      (∀ y, (Φ y).1 = g y) ∧ (Φ a).2 = 0 := by
  obtain ⟨U,hUsub,hU,haU⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hg.eventually (by norm_num)) (hs.mem_nhds ha))
  have hgU : ContDiffOn ℝ 1 g U := by
    intro y hy
    have hh : ContDiffAt ℝ 1 g y := (hUsub hy).1
    exact hh.contDiffWithinAt
  obtain ⟨Φ,haΦ,hΦU,hΦ,ha0⟩ :=
    DifferentialGeometry.Manifold.RegularZero.exists_coordinates_finrank one_ne_zero hU hgU haU hreg
  exact ⟨Φ,haΦ,fun y hy => (hUsub (hΦU hy)).2,hΦ,ha0⟩

section FiberChart
variable {S : Set A} {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]


def zeroFiberChart (g : A → B)
    (Φ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B × C) A (B × C) 1)
    (hΦ : ∀ y, (Φ y).1 = g y) (hΦS : Φ.source ⊆ S) (a : {y : A // y ∈ S ∧ g y = 0}) :
    OpenPartialHomeomorph {y : A // y ∈ S ∧ g y = 0} C :=
  DifferentialGeometry.Manifold.RegularZero.fiberChart g Φ hΦ hΦS a

omit [CompleteSpace A] in
theorem zeroFiberChart_source (g : A → B)
    (Φ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B × C) A (B × C) 1)
    (hΦ : ∀ y, (Φ y).1 = g y) (hΦS : Φ.source ⊆ S) (a : {y : A // y ∈ S ∧ g y = 0}) :
    (zeroFiberChart g Φ hΦ hΦS a).source = Subtype.val ⁻¹' Φ.source :=
  DifferentialGeometry.Manifold.RegularZero.fiberChart_source g Φ hΦ hΦS a

omit [CompleteSpace A] in
theorem zeroFiberChart_target (g : A → B)
    (Φ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B × C) A (B × C) 1)
    (hΦ : ∀ y, (Φ y).1 = g y) (hΦS : Φ.source ⊆ S) (a : {y : A // y ∈ S ∧ g y = 0}) :
    (zeroFiberChart g Φ hΦ hΦS a).target = (fun z => (0, z)) ⁻¹' Φ.target :=
  DifferentialGeometry.Manifold.RegularZero.fiberChart_target g Φ hΦ hΦS a

omit [CompleteSpace A] in
theorem zeroFiberChart_symm_apply (g : A → B)
    (Φ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B × C) A (B × C) 1)
    (hΦ : ∀ y, (Φ y).1 = g y) (hΦS : Φ.source ⊆ S) (a : {y : A // y ∈ S ∧ g y = 0})
    {z : C} (hz : z ∈ (zeroFiberChart g Φ hΦ hΦS a).target) :
    ((zeroFiberChart g Φ hΦ hΦS a).symm z).val = Φ.symm (0, z) :=
  DifferentialGeometry.Manifold.RegularZero.fiberChart_symm_apply g Φ hΦ hΦS a hz

omit [CompleteSpace A] in
theorem contDiffOn_zeroFiberChart_symm (g : A → B)
    (Φ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B × C) A (B × C) 1)
    (hΦ : ∀ y, (Φ y).1 = g y) (hΦS : Φ.source ⊆ S) (a : {y : A // y ∈ S ∧ g y = 0}) :
    ContDiffOn ℝ 1 (fun z => ((zeroFiberChart g Φ hΦ hΦS a).symm z).val)
      (zeroFiberChart g Φ hΦ hΦS a).target :=
  DifferentialGeometry.Manifold.RegularZero.contDiffOn_fiberChart_symm g Φ hΦ hΦS a

omit [CompleteSpace A] in
theorem contDiffOn_zeroFiberChart_transition
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (g : A → B)
    (Φ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B × C) A (B × C) 1)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B × D) A (B × D) 1)
    (hΦ : ∀ y, (Φ y).1 = g y) (hΨ : ∀ y, (Ψ y).1 = g y)
    (hΦS : Φ.source ⊆ S) (hΨS : Ψ.source ⊆ S) (a b : {y : A // y ∈ S ∧ g y = 0}) :
    ContDiffOn ℝ 1 ((zeroFiberChart g Ψ hΨ hΨS b) ∘ (zeroFiberChart g Φ hΦ hΦS a).symm)
      ((zeroFiberChart g Φ hΦ hΦS a).target ∩
        (zeroFiberChart g Φ hΦ hΦS a).symm ⁻¹' (zeroFiberChart g Ψ hΨ hΨS b).source) :=
  DifferentialGeometry.Manifold.RegularZero.contDiffOn_fiberChart_transition g Φ Ψ hΦ hΨ hΦS hΨS a b

end FiberChart
end DifferentialGeometry.Morse
end
end
-- ====== end DifferentialGeometry/Topology/Morse/RegularZeroCoordinates.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/RegularZeroAtlas.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Morse
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {g : A → B} {S : Set A}


def regularZeroChart (hs : IsOpen S) (hg : ContDiffOn ℝ 1 g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) (x : {y : A // y ∈ S ∧ g y = 0}) :
    OpenPartialHomeomorph {y : A // y ∈ S ∧ g y = 0}
      (Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) :=
  DifferentialGeometry.Manifold.RegularZero.chart one_ne_zero hs hg hr x


theorem mem_regularZeroChart_source (hs : IsOpen S) (hg : ContDiffOn ℝ 1 g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) (x : {y : A // y ∈ S ∧ g y = 0}) :
    x ∈ (regularZeroChart hs hg hr x).source :=
  DifferentialGeometry.Manifold.RegularZero.mem_chart_source one_ne_zero hs hg hr x


theorem regularZeroChart_center (hs : IsOpen S) (hg : ContDiffOn ℝ 1 g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) (x : {y : A // y ∈ S ∧ g y = 0}) :
    regularZeroChart hs hg hr x x = 0 :=
  DifferentialGeometry.Manifold.RegularZero.chart_center one_ne_zero hs hg hr x


theorem contDiffOn_regularZeroChart_symm (hs : IsOpen S) (hg : ContDiffOn ℝ 1 g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) (x : {y : A // y ∈ S ∧ g y = 0}) :
    ContDiffOn ℝ 1 (fun z => ((regularZeroChart hs hg hr x).symm z).val)
      (regularZeroChart hs hg hr x).target :=
  DifferentialGeometry.Manifold.RegularZero.contDiffOn_chart_symm one_ne_zero hs hg hr x


theorem contDiffOn_regularZeroChart_transition (hs : IsOpen S) (hg : ContDiffOn ℝ 1 g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x))
    (x y : {z : A // z ∈ S ∧ g z = 0}) :
    ContDiffOn ℝ 1 ((regularZeroChart hs hg hr y) ∘ (regularZeroChart hs hg hr x).symm)
      ((regularZeroChart hs hg hr x).target ∩
        (regularZeroChart hs hg hr x).symm ⁻¹' (regularZeroChart hs hg hr y).source) :=
  DifferentialGeometry.Manifold.RegularZero.contDiffOn_chart_transition one_ne_zero hs hg hr x y


@[reducible]
def regularZeroChartedSpace (hs : IsOpen S) (hg : ContDiffOn ℝ 1 g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) :
    ChartedSpace (Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ)
      {y : A // y ∈ S ∧ g y = 0} :=
  DifferentialGeometry.Manifold.RegularZero.chartedSpace one_ne_zero hs hg hr


theorem regularZeroIsManifold (hs : IsOpen S) (hg : ContDiffOn ℝ 1 g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) :
    let _ := regularZeroChartedSpace hs hg hr
    IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) 1
      {y : A // y ∈ S ∧ g y = 0} :=
  DifferentialGeometry.Manifold.RegularZero.isManifold one_ne_zero hs hg hr


theorem contMDiff_regularZero_inclusion (hs : IsOpen S) (hg : ContDiffOn ℝ 1 g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) :
    let _ := regularZeroChartedSpace hs hg hr
    ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) 𝓘(ℝ, A) 1
      (Subtype.val : {y : A // y ∈ S ∧ g y = 0} → A) :=
  DifferentialGeometry.Manifold.RegularZero.contMDiff_inclusion one_ne_zero hs hg hr

end DifferentialGeometry.Morse
end
end
-- ====== end DifferentialGeometry/Topology/Morse/RegularZeroAtlas.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/RegularZeroTangent.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Morse
variable {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  {S : Set A}


theorem injective_fderiv_zeroFiberChart_symm (g : A → B)
    (Φ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B × C) A (B × C) 1)
    (hΦ : ∀ y, (Φ y).1 = g y) (hΦS : Φ.source ⊆ S)
    (a : {y : A // y ∈ S ∧ g y = 0}) {z : C}
    (hz : z ∈ (zeroFiberChart g Φ hΦ hΦS a).target) :
    Injective (fderiv ℝ (fun u => ((zeroFiberChart g Φ hΦ hΦS a).symm u).val) z) :=
  DifferentialGeometry.Manifold.RegularZero.injective_fderiv_fiberChart_symm one_ne_zero g Φ hΦ hΦS a hz

section FiniteDimension
variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] {g : A → B}


theorem mfderiv_regularZero_inclusion (hs : IsOpen S) (hg : ContDiffOn ℝ 1 g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) (x : {y : A // y ∈ S ∧ g y = 0}) :
    let _ := regularZeroChartedSpace hs hg hr
    (show (Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) →L[ℝ] A from
      mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) 𝓘(ℝ, A)
        (Subtype.val : {y : A // y ∈ S ∧ g y = 0} → A) x) =
      fderiv ℝ (fun u => ((regularZeroChart hs hg hr x).symm u).val)
        (regularZeroChart hs hg hr x x) :=
  DifferentialGeometry.Manifold.RegularZero.mfderiv_inclusion one_ne_zero hs hg hr x


theorem injective_mfderiv_regularZero_inclusion (hs : IsOpen S) (hg : ContDiffOn ℝ 1 g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) (x : {y : A // y ∈ S ∧ g y = 0}) :
    let _ := regularZeroChartedSpace hs hg hr
    Injective (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) 𝓘(ℝ, A)
      (Subtype.val : {y : A // y ∈ S ∧ g y = 0} → A) x) :=
  DifferentialGeometry.Manifold.RegularZero.injective_mfderiv_inclusion one_ne_zero hs hg hr x


theorem range_mfderiv_regularZero_inclusion (hs : IsOpen S) (hg : ContDiffOn ℝ 1 g S)
    (hr : ∀ x ∈ S, g x = 0 → Surjective (fderiv ℝ g x)) (x : {y : A // y ∈ S ∧ g y = 0}) :
    let _ := regularZeroChartedSpace hs hg hr
    LinearMap.range (show (Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) →ₗ[ℝ] A from
      (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) 𝓘(ℝ, A)
        (Subtype.val : {y : A // y ∈ S ∧ g y = 0} → A) x).toLinearMap) =
      (fderiv ℝ g x.val).ker :=
  DifferentialGeometry.Manifold.RegularZero.range_mfderiv_inclusion one_ne_zero hs hg hr x

end FiniteDimension
end DifferentialGeometry.Morse
end
end
-- ====== end DifferentialGeometry/Topology/Morse/RegularZeroTangent.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/CriticalImageNull.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Function MeasureTheory MeasureTheory.Measure
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Morse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I 1 M]
  {f : M → E}


theorem addHaar_critical_image_chart_eq_zero (μ : Measure E) [IsAddHaarMeasure μ]
    (hf : MDifferentiable I 𝓘(ℝ, E) f) (x : M) :
    μ (f '' {y : M | y ∈ (extChartAt I x).source ∧
      ¬ Surjective (mfderiv I 𝓘(ℝ, E) f y)}) = 0 := by
  let c := extChartAt I x
  let s := {z : E | z ∈ c.target ∧ ¬ Surjective (mfderiv I 𝓘(ℝ, E) f (c.symm z))}
  let d : E → E →L[ℝ] E := fun z : E => (mfderiv I 𝓘(ℝ, E) f (c.symm z)).comp
    (mfderiv 𝓘(ℝ, E) I c.symm z)
  have hd (z : E) (hz : z ∈ s) : HasFDerivAt (f ∘ c.symm) (d z) z := by
    have hc : MDifferentiableAt 𝓘(ℝ, E) I c.symm z :=
      ((contMDiffOn_extChartAt_symm (I := I) (n := 1) x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hz.1)).mdifferentiableAt one_ne_zero
    exact hasMFDerivAt_iff_hasFDerivAt.mp ((hf _).hasMFDerivAt.comp z hc.hasMFDerivAt)
  have hz (z : E) (hz : z ∈ s) : (d z).det = 0 := by
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hk
    have hi : Injective (d z) := LinearMap.ker_eq_bot.mp hk
    have hh : Surjective (d z) := (d z).toLinearMap.injective_iff_surjective.mp hi
    apply hz.2
    exact Surjective.of_comp (show Surjective ((mfderiv I 𝓘(ℝ, E) f (c.symm z)) ∘
      (mfderiv 𝓘(ℝ, E) I c.symm z)) from hh)
  have hnull := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := μ)
    (fun z hz => (hd z hz).hasFDerivWithinAt) hz
  have himage : (f ∘ c.symm) '' s = f '' {y : M | y ∈ c.source ∧
      ¬ Surjective (mfderiv I 𝓘(ℝ, E) f y)} := by
    ext v
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨c.symm z, ⟨c.map_target hz.1,hz.2⟩,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      refine ⟨c y, ⟨c.map_source hy.1, ?_⟩, ?_⟩
      · change ¬ Surjective (show E →L[ℝ] E from mfderiv I 𝓘(ℝ, E) f (c.symm (c y)))
        rw [c.left_inv hy.1]
        exact hy.2
      · simp only [comp_apply,c.left_inv hy.1]
  rwa [himage] at hnull


theorem addHaar_critical_image_eq_zero [SecondCountableTopology M]
    (μ : Measure E) [IsAddHaarMeasure μ] (hf : MDifferentiable I 𝓘(ℝ, E) f) :
    μ (f '' {y : M | ¬ Surjective (mfderiv I 𝓘(ℝ, E) f y)}) = 0 := by
  obtain ⟨t,ht,hcover⟩ := TopologicalSpace.countable_cover_nhds
    (fun x : M => extChartAt_source_mem_nhds (I := I) x)
  have hnull : ∀ x ∈ t, μ (f '' {y : M | y ∈ (extChartAt I x).source ∧
      ¬ Surjective (mfderiv I 𝓘(ℝ, E) f y)}) = 0 :=
    fun x _ => addHaar_critical_image_chart_eq_zero μ hf x
  apply measure_mono_null (t := ⋃ x ∈ t, f '' {y : M | y ∈ (extChartAt I x).source ∧
    ¬ Surjective (mfderiv I 𝓘(ℝ, E) f y)}) _ ((measure_biUnion_null_iff ht).mpr hnull)
  rintro z ⟨y,hy,rfl⟩
  have hycover : y ∈ ⋃ x ∈ t, (extChartAt I x).source := hcover ▸ mem_univ y
  rcases mem_iUnion₂.mp hycover with ⟨x,hxt,hyx⟩
  exact mem_iUnion₂.mpr ⟨x,hxt,⟨y,⟨hyx,hy⟩,rfl⟩⟩


theorem ae_regular_values [SecondCountableTopology M]
    (μ : Measure E) [IsAddHaarMeasure μ] (hf : MDifferentiable I 𝓘(ℝ, E) f) :
    ∀ᵐ z ∂μ, ∀ x : M, f x = z → Surjective (mfderiv I 𝓘(ℝ, E) f x) := by
  have h := (measure_eq_zero_iff_ae_notMem).mp (addHaar_critical_image_eq_zero μ hf)
  filter_upwards [h] with z hz x hx
  by_contra hc
  exact hz ⟨x,hc,hx⟩

end DifferentialGeometry.Morse
end
end
-- ====== end DifferentialGeometry/Topology/Morse/CriticalImageNull.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/RelativePerturbationDifferential.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Morse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ}

private theorem isOpen_surjective_clm
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] : IsOpen {L : A →L[ℝ] B | Surjective L} := by
  let : CompleteSpace B := FiniteDimensional.complete ℝ B
  apply isOpen_iff_mem_nhds.mpr
  intro L hL
  obtain ⟨r,hr⟩ := L.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
  let R : B →L[ℝ] A := r.toContinuousLinearMap
  have hLR : L.comp R = ContinuousLinearMap.id ℝ B := by
    ext x
    exact DFunLike.congr_fun hr x
  have ho : IsOpen {T : A →L[ℝ] B | IsUnit (T.comp R)} :=
    Units.isOpen.preimage (show Continuous (fun T : A →L[ℝ] B => T.comp R) from
      continuous_id.clm_comp continuous_const)
  have hh : {T : A →L[ℝ] B | IsUnit (T.comp R)} ∈ nhds L :=
    ho.mem_nhds (by change IsUnit (L.comp R); rw [hLR]; exact isUnit_one)
  apply Filter.mem_of_superset hh
  intro T hT
  exact Surjective.of_comp (show Surjective (T ∘ R) from
    (ContinuousLinearMap.isUnit_iff_bijective.mp hT).2)


def perturbationDifferential (f : E → ℝ) (φ : Fin n → E → ℝ)
    (q : (Fin n → ℝ) × E) : E →L[ℝ] ℝ := fderiv ℝ (finitePerturbation f φ q.1) q.2


theorem perturbationDifferential_eq {f : E → ℝ} {φ : Fin n → E → ℝ} {q : (Fin n → ℝ) × E}
    (hf : DifferentiableAt ℝ f q.2) (hφ : ∀ i, DifferentiableAt ℝ (φ i) q.2) :
    perturbationDifferential f φ q = fderiv ℝ f q.2 + ∑ i, q.1 i • fderiv ℝ (φ i) q.2 := by
  have hd := hf.hasFDerivAt.add (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hφ i).hasFDerivAt.const_mul (q.1 i)))
  exact hd.fderiv


theorem contDiff_perturbationDifferential {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) :
    ContDiff ℝ ∞ (perturbationDifferential f φ) := by
  have heq : perturbationDifferential f φ = fun q : (Fin n → ℝ) × E =>
      fderiv ℝ f q.2 + ∑ i, q.1 i • fderiv ℝ (φ i) q.2 := by
    funext q
    exact perturbationDifferential_eq (hf.differentiable (by simp) q.2)
      (fun i => (hφ i).differentiable (by simp) q.2)
  rw [heq]
  apply ((contDiff_infty_iff_fderiv.mp hf).2.comp contDiff_snd).add
  apply ContDiff.sum
  intro i _
  exact ((contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_fst).smul
    ((contDiff_infty_iff_fderiv.mp (hφ i)).2.comp contDiff_snd)


theorem hasFDerivAt_perturbationDifferential_parameter {f : E → ℝ} {φ : Fin n → E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hφ : ∀ i, DifferentiableAt ℝ (φ i) x) (a : Fin n → ℝ) :
    HasFDerivAt (fun p => perturbationDifferential f φ (p,x))
      (parameterDifferential (I := 𝓘(ℝ, E)) φ x) a := by
  let A : (Fin n → ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (Fintype.linearCombination ℝ (fun i => fderiv ℝ (φ i) x)).toContinuousLinearMap
  have hA : A = parameterDifferential (I := 𝓘(ℝ, E)) φ x := by
    ext p v
    simp only [parameterDifferential_apply]
    change (∑ i, p i • fderiv ℝ (φ i) x) v =
      (∑ i, p i • (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (φ i) x)) v
    simp only [mfderiv_eq_fderiv]
    rfl
  have hd := (A.hasFDerivAt (x := a)).const_add (fderiv ℝ f x)
  rw [hA] at hd
  apply hd.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun p => by
    change perturbationDifferential f φ (p, x) =
      fderiv ℝ f x + parameterDifferential (I := 𝓘(ℝ, E)) φ x p
    rw [perturbationDifferential_eq hf hφ]
    exact congrArg (fun L => fderiv ℝ f x + L p) hA


theorem surjective_fderiv_perturbationDifferential {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (q : (Fin n → ℝ) × E)
    (hreg : Surjective (parameterDifferential (I := 𝓘(ℝ, E)) φ q.2)) :
    Surjective (fderiv ℝ (perturbationDifferential f φ) q) := by
  have hd := ((contDiff_perturbationDifferential hf hφ).differentiable (by simp) q).hasFDerivAt
  have hh := hd.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)
  have heq := hh.unique (hasFDerivAt_perturbationDifferential_parameter
    (hf.differentiable (by simp) q.2) (fun i => (hφ i).differentiable (by simp) q.2) q.1)
  rw [← heq] at hreg
  exact Surjective.of_comp (show Surjective ((fderiv ℝ (perturbationDifferential f φ) q) ∘
    (ContinuousLinearMap.inl ℝ (Fin n → ℝ) E)) from hreg)


theorem continuous_parameterDifferential {φ : Fin n → E → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) :
    Continuous (parameterDifferential (I := 𝓘(ℝ, E)) φ) := by
  apply continuous_clm_apply.mpr
  intro a
  simp only [parameterDifferential_apply, mfderiv_eq_fderiv]
  exact continuous_finsetSum _ fun i _ => ((hφ i).continuous_fderiv (by simp)).const_smul (a i)


theorem isOpen_regularPerturbationBase [FiniteDimensional ℝ E] {φ : Fin n → E → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) :
    IsOpen {x : E | Surjective (parameterDifferential (I := 𝓘(ℝ, E)) φ x)} :=
  isOpen_surjective_clm.preimage (continuous_parameterDifferential hφ)

section FiniteDimension
variable [FiniteDimensional ℝ E]


theorem perturbationZero_finrank :
    Module.finrank ℝ ((Fin n → ℝ) × E) - Module.finrank ℝ (E →L[ℝ] ℝ) = n := by
  rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq]
  simp [Module.finrank_prod, Subspace.dual_finrank_eq]


def regularPerturbationDomain (φ : Fin n → E → ℝ) : Set ((Fin n → ℝ) × E) :=
  univ ×ˢ {x : E | Surjective (parameterDifferential (I := 𝓘(ℝ, E)) φ x)}


theorem isOpen_regularPerturbationDomain {φ : Fin n → E → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) : IsOpen (regularPerturbationDomain φ) :=
  isOpen_univ.prod (isOpen_regularPerturbationBase hφ)


theorem exists_supported_regularPerturbationDomain {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (n : ℕ) (φ : Fin n → E → ℝ),
      (∀ i, ContDiff ℝ ∞ (φ i) ∧ HasCompactSupport (φ i) ∧ tsupport (φ i) ⊆ U) ∧
      IsOpen (regularPerturbationDomain φ) ∧
      (univ ×ˢ K : Set ((Fin n → ℝ) × E)) ⊆ regularPerturbationDomain φ := by
  obtain ⟨n, φ, hφ,hspan⟩ := exists_supported_differentials_span_of_isCompact
    (I := 𝓘(ℝ, E)) hK hU hKU
  have hφ' : ∀ i, ContDiff ℝ ∞ (φ i) := fun i => contMDiff_iff_contDiff.mp (hφ i).1
  refine ⟨n, φ, fun i => ⟨hφ' i, (hφ i).2⟩,isOpen_regularPerturbationDomain hφ',?_⟩
  intro q hq
  exact ⟨mem_univ _,surjective_parameterDifferential (hspan q.2 hq.2)⟩

end FiniteDimension
end DifferentialGeometry.Morse
end
end
-- ====== end DifferentialGeometry/Topology/Morse/RelativePerturbationDifferential.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/RelativePerturbationZeroLocus.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Morse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

omit [FiniteDimensional ℝ E] in
private theorem regularPerturbationDomain_regular {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) :
    ∀ q ∈ regularPerturbationDomain φ, perturbationDifferential f φ q = 0 →
      Surjective (fderiv ℝ (perturbationDifferential f φ) q) :=
  fun q hq _ => surjective_fderiv_perturbationDifferential hf hφ q hq.2

@[reducible]
private def reindexZeroAtlas {Z : Type*} [TopologicalSpace Z] {k l : ℕ} (h : k = l)
    (C : ChartedSpace (Fin k → ℝ) Z) : ChartedSpace (Fin l → ℝ) Z := h ▸ C


@[reducible]
def perturbationZeroChartedSpace {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) :
    ChartedSpace (Fin n → ℝ)
      {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧ perturbationDifferential f φ q = 0} :=
  reindexZeroAtlas (perturbationZero_finrank (E := E) (n := n)) (
    regularZeroChartedSpace (isOpen_regularPerturbationDomain hφ)
      ((contDiff_perturbationDifferential hf hφ).of_le (by simp)).contDiffOn
      (regularPerturbationDomain_regular hf hφ))


theorem perturbationZeroIsManifold {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) :
    let _ := perturbationZeroChartedSpace hf hφ
    IsManifold 𝓘(ℝ, Fin n → ℝ) 1
      {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧ perturbationDifferential f φ q = 0} := by
  let C := regularZeroChartedSpace (isOpen_regularPerturbationDomain hφ)
    ((contDiff_perturbationDifferential hf hφ).of_le (by simp)).contDiffOn
    (regularPerturbationDomain_regular hf hφ)
  have hh : ∀ (d : ℕ) (hd : Module.finrank ℝ ((Fin n → ℝ) × E) -
      Module.finrank ℝ (E →L[ℝ] ℝ) = d),
      let _ : ChartedSpace (Fin d → ℝ)
        {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧ perturbationDifferential f φ q = 0} := reindexZeroAtlas hd C
      IsManifold 𝓘(ℝ, Fin d → ℝ) 1
        {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧ perturbationDifferential f φ q = 0} := by
    intro d hd
    cases hd
    exact regularZeroIsManifold _ _ _
  exact hh n (perturbationZero_finrank (E := E) (n := n))


theorem contMDiff_perturbationZero_inclusion {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) :
    let _ := perturbationZeroChartedSpace hf hφ
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, (Fin n → ℝ) × E) 1
      (Subtype.val : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
        perturbationDifferential f φ q = 0} → (Fin n → ℝ) × E) := by
  let C := regularZeroChartedSpace (isOpen_regularPerturbationDomain hφ)
    ((contDiff_perturbationDifferential hf hφ).of_le (by simp)).contDiffOn
    (regularPerturbationDomain_regular hf hφ)
  have hh : ∀ (d : ℕ) (hd : Module.finrank ℝ ((Fin n → ℝ) × E) -
      Module.finrank ℝ (E →L[ℝ] ℝ) = d),
      let _ : ChartedSpace (Fin d → ℝ)
        {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧ perturbationDifferential f φ q = 0} := reindexZeroAtlas hd C
      ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, (Fin n → ℝ) × E) 1
        (Subtype.val : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
          perturbationDifferential f φ q = 0} → (Fin n → ℝ) × E) := by
    intro d hd
    cases hd
    exact contMDiff_regularZero_inclusion _ _ _
  exact hh n (perturbationZero_finrank (E := E) (n := n))


theorem contMDiff_perturbationZero_projection {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) :
    let _ := perturbationZeroChartedSpace hf hφ
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) 1
      (fun q : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
        perturbationDifferential f φ q = 0} => q.val.1) := by
  let _ := perturbationZeroChartedSpace hf hφ
  exact (ContinuousLinearMap.fst ℝ (Fin n → ℝ) E).contDiff.contMDiff.comp
    (contMDiff_perturbationZero_inclusion hf hφ)


theorem ae_regular_perturbationZero_projection {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    [MeasurableSpace (Fin n → ℝ)] [BorelSpace (Fin n → ℝ)]
    (μ : MeasureTheory.Measure (Fin n → ℝ)) [MeasureTheory.Measure.IsAddHaarMeasure μ] :
    let _ := perturbationZeroChartedSpace hf hφ
    ∀ᵐ p ∂μ, ∀ q : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
        perturbationDifferential f φ q = 0}, q.val.1 = p →
      Surjective (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
        (fun y : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
          perturbationDifferential f φ q = 0} => y.val.1) q) := by
  let _ := perturbationZeroChartedSpace hf hφ
  let _ := perturbationZeroIsManifold hf hφ
  exact ae_regular_values μ ((contMDiff_perturbationZero_projection hf hφ).mdifferentiable one_ne_zero)

end DifferentialGeometry.Morse
end
end
-- ====== end DifferentialGeometry/Topology/Morse/RelativePerturbationZeroLocus.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/RelativePerturbationHessian.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Morse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

omit [FiniteDimensional ℝ E] in
private theorem surjective_kernel_projection_iff
    {P B T : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup T] [NormedSpace ℝ T] (D : (P × E) →L[ℝ] B) (L : T →L[ℝ] (P × E))
    (hL : L.toLinearMap.range = D.ker) (hP : Surjective (D.comp (ContinuousLinearMap.inl ℝ P E))) :
    Surjective ((ContinuousLinearMap.fst ℝ P E).comp L) ↔
      Surjective (D.comp (ContinuousLinearMap.inr ℝ P E)) := by
  have hsplit (p : P) (e : E) : D (p,e) = D (p,0) + D (0,e) := by
    rw [← map_add]
    simp
  constructor
  · intro hπ b
    obtain ⟨p,hp⟩ := hP b
    obtain ⟨t,ht⟩ := hπ p
    have hz : D (L t) = 0 := by
      apply (LinearMap.mem_ker).mp
      rw [← hL]
      exact ⟨t,rfl⟩
    refine ⟨-(L t).2,?_⟩
    change D (0,-(L t).2) = b
    have hh : D (p,(L t).2) = 0 := by simpa only [show p = (L t).1 from ht.symm] using hz
    rw [hsplit] at hh
    change D (p,0) = b at hp
    have hn : D (0,-(L t).2) = -(D (0,(L t).2)) := by rw [← map_neg]; simp only [Prod.neg_mk, neg_zero]
    rw [hn]
    exact neg_eq_iff_add_eq_zero.mpr (by simpa only [hp, add_comm] using hh)
  · intro he p
    obtain ⟨e,he⟩ := he (-D (p,0))
    have hmem : (p,e) ∈ L.toLinearMap.range := by
      rw [hL]
      change D (p,e) = 0
      change D (0,e) = -D (p,0) at he
      rw [hsplit,he,add_neg_cancel]
    obtain ⟨t,ht⟩ := hmem
    exact ⟨t,congrArg Prod.fst ht⟩


theorem range_mfderiv_perturbationZero_inclusion {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (q : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧ perturbationDifferential f φ q = 0}) :
    let _ := perturbationZeroChartedSpace hf hφ
    LinearMap.range (show (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) × E) from
      mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, (Fin n → ℝ) × E)
        (Subtype.val : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
          perturbationDifferential f φ q = 0} → (Fin n → ℝ) × E) q).toLinearMap =
      (fderiv ℝ (perturbationDifferential f φ) q.val).ker := by
  let hr := fun q (hq : q ∈ regularPerturbationDomain φ) (_ : perturbationDifferential f φ q = 0) =>
    surjective_fderiv_perturbationDifferential hf hφ q hq.2
  let C := regularZeroChartedSpace (isOpen_regularPerturbationDomain hφ)
    ((contDiff_perturbationDifferential hf hφ).of_le (by simp)).contDiffOn hr
  have hh : ∀ (d : ℕ) (hd : Module.finrank ℝ ((Fin n → ℝ) × E) -
      Module.finrank ℝ (E →L[ℝ] ℝ) = d),
      let _ : ChartedSpace (Fin d → ℝ)
        {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧ perturbationDifferential f φ q = 0} := hd ▸ C
      LinearMap.range (show (Fin d → ℝ) →L[ℝ] ((Fin n → ℝ) × E) from
        mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, (Fin n → ℝ) × E)
          (Subtype.val : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
            perturbationDifferential f φ q = 0} → (Fin n → ℝ) × E) q).toLinearMap =
        (fderiv ℝ (perturbationDifferential f φ) q.val).ker := by
    intro d hd
    cases hd
    exact range_mfderiv_regularZero_inclusion _ _ _ q
  exact hh n (perturbationZero_finrank (E := E) (n := n))

omit [FiniteDimensional ℝ E] in
theorem fderiv_fderiv_finitePerturbation {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (q : (Fin n → ℝ) × E) :
    fderiv ℝ (fderiv ℝ (finitePerturbation f φ q.1)) q.2 =
      (fderiv ℝ (perturbationDifferential f φ) q).comp
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) E) := by
  exact (((contDiff_perturbationDifferential hf hφ).differentiable (by simp) q).hasFDerivAt.comp
    q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).fderiv

omit [FiniteDimensional ℝ E] in
theorem fderiv_perturbationDifferential_comp_inl {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (q : (Fin n → ℝ) × E) :
    (fderiv ℝ (perturbationDifferential f φ) q).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) E) =
      parameterDifferential (I := 𝓘(ℝ, E)) φ q.2 := by
  have hd := ((contDiff_perturbationDifferential hf hφ).differentiable (by simp) q).hasFDerivAt
  have hh := hd.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)
  exact hh.unique
    (hasFDerivAt_perturbationDifferential_parameter (hf.differentiable (by simp) q.2)
      (fun i => (hφ i).differentiable (by simp) q.2) q.1)


theorem regular_perturbationZero_projection_iff {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (q : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧ perturbationDifferential f φ q = 0}) :
    let _ := perturbationZeroChartedSpace hf hφ
    Surjective (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
      (fun y : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
        perturbationDifferential f φ q = 0} => y.val.1) q) ↔
      Bijective (fderiv ℝ (fderiv ℝ (finitePerturbation f φ q.val.1)) q.val.2) := by
  let _ := perturbationZeroChartedSpace hf hφ
  let P := Fin n → ℝ
  let Z := {q : P × E // q ∈ regularPerturbationDomain φ ∧ perturbationDifferential f φ q = 0}
  let L : P →L[ℝ] (P × E) := mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P × E) (Subtype.val : Z → P × E) q
  let D := fderiv ℝ (perturbationDifferential f φ) q.val
  let H := fderiv ℝ (fderiv ℝ (finitePerturbation f φ q.val.1)) q.val.2
  let DP : P →L[ℝ] P := mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) (fun y : Z => y.val.1) q
  have hL : L.toLinearMap.range = D.ker := range_mfderiv_perturbationZero_inclusion hf hφ q
  have hDP : DP = (ContinuousLinearMap.fst ℝ P E).comp L :=
    ((ContinuousLinearMap.fst ℝ P E).hasMFDerivAt.comp q
      ((contMDiff_perturbationZero_inclusion hf hφ).mdifferentiableAt one_ne_zero).hasMFDerivAt).mfderiv
  have hH : H = D.comp (ContinuousLinearMap.inr ℝ P E) := fderiv_fderiv_finitePerturbation hf hφ q.val
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq).symm
  have hbij : Bijective H ↔ Surjective H :=
    ⟨fun h => h.2, fun h => ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr h,h⟩⟩
  change Surjective DP ↔ Bijective H
  rw [hDP,hbij,hH]
  apply surjective_kernel_projection_iff D L hL
  change Surjective ((fderiv ℝ (perturbationDifferential f φ) q.val).comp
    (ContinuousLinearMap.inl ℝ (Fin n → ℝ) E))
  rw [fderiv_perturbationDifferential_comp_inl hf hφ q.val]
  exact q.property.1.2


theorem ae_nondegenerate_finitePerturbation {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    [MeasurableSpace (Fin n → ℝ)] [BorelSpace (Fin n → ℝ)]
    (μ : MeasureTheory.Measure (Fin n → ℝ)) [MeasureTheory.Measure.IsAddHaarMeasure μ] :
    ∀ᵐ p ∂μ, ∀ x : E, Surjective (parameterDifferential (I := 𝓘(ℝ, E)) φ x) →
      fderiv ℝ (finitePerturbation f φ p) x = 0 →
      Bijective (fderiv ℝ (fderiv ℝ (finitePerturbation f φ p)) x) := by
  let _ := perturbationZeroChartedSpace hf hφ
  have hh := ae_regular_perturbationZero_projection hf hφ μ
  filter_upwards [hh] with p hp x hx hcrit
  let q : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧ perturbationDifferential f φ q = 0} :=
    ⟨(p,x),⟨mem_univ _,hx⟩,hcrit⟩
  exact (regular_perturbationZero_projection_iff hf hφ q).mp (hp q rfl)


theorem exists_relative_nondegenerate_finitePerturbation {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (n : ℕ) (φ : Fin n → E → ℝ),
      (∀ i, ContDiff ℝ ∞ (φ i) ∧ HasCompactSupport (φ i) ∧ tsupport (φ i) ⊆ U) ∧
      (∃ N : Set E, IsOpen N ∧ Uᶜ ⊆ N ∧ ∀ p, EqOn (finitePerturbation f φ p) f N) ∧
      ∀ᵐ p ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)), ∀ x ∈ K,
        fderiv ℝ (finitePerturbation f φ p) x = 0 →
        Bijective (fderiv ℝ (fderiv ℝ (finitePerturbation f φ p)) x) := by
  obtain ⟨n,φ,hφ,_,hreg⟩ := exists_supported_regularPerturbationDomain hK hU hKU
  have hfix := exists_open_finitePerturbation_eq (f := f) (φ := φ) (fun i => (hφ i).2.2)
  refine ⟨n,φ,hφ,hfix,?_⟩
  filter_upwards [ae_nondegenerate_finitePerturbation (φ := φ) hf (fun i => (hφ i).1)
    (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))]
    with p hp x hx hc
  have hxreg : (p,x) ∈ regularPerturbationDomain φ :=
    hreg (show (p,x) ∈ (univ ×ˢ K : Set ((Fin n → ℝ) × E)) from ⟨mem_univ p,hx⟩)
  exact hp x hxreg.2 hc


theorem exists_arbitrarily_small_relative_nondegenerate_finitePerturbation
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (n : ℕ) (φ : Fin n → E → ℝ),
      (∀ i, ContDiff ℝ ∞ (φ i) ∧ HasCompactSupport (φ i) ∧ tsupport (φ i) ⊆ U) ∧
      (∃ N : Set E, IsOpen N ∧ Uᶜ ⊆ N ∧ ∀ p, EqOn (finitePerturbation f φ p) f N) ∧
      ∀ ε : ℝ, 0 < ε → ∃ p : Fin n → ℝ, ‖p‖ < ε ∧ ∀ x ∈ K,
        fderiv ℝ (finitePerturbation f φ p) x = 0 →
        Bijective (fderiv ℝ (fderiv ℝ (finitePerturbation f φ p)) x) := by
  obtain ⟨n,φ,hφ,hfix,hae⟩ := exists_relative_nondegenerate_finitePerturbation hf hK hU hKU
  refine ⟨n,φ,hφ,hfix,fun ε hε => ?_⟩
  obtain ⟨p,hp,hreg⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.measure_ball_pos (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) 0 hε).ne'
    (MeasureTheory.ae_restrict_of_ae hae)
  exact ⟨p,by simpa only [Metric.mem_ball, dist_zero_right] using hp,hreg⟩

end DifferentialGeometry.Morse
end
end
-- ====== end DifferentialGeometry/Topology/Morse/RelativePerturbationHessian.lean ======
