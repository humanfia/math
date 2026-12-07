-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/RegularMaximum.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.NativeMaximum
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.NativeFields

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push

open Set Filter Topology Manifold
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundedMax_diagonal_derivative, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:112-116, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
/-- The derivative in the diagonal direction is always one. No estimate on
the derivatives of the cutoff is needed. -/
theorem roundedMax_diagonal_derivative (δ a b : ℝ) :
    HasDerivAt (fun t : ℝ => roundedMax δ (a + t) (b + t)) 1 0 := by
  simpa only [roundedMax_add, id_eq] using (hasDerivAt_id (0 : ℝ)).const_add (roundedMax δ a b)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.fderiv_roundedMax_diagonal, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:118-125, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
/-- The diagonal derivative is nonzero as a two-variable differential. -/
theorem fderiv_roundedMax_diagonal {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => roundedMax δ p.1 p.2) (a, b) (1, 1) = 1 := by
  have hline : HasDerivAt (fun t : ℝ => (a + t, b + t)) (1, 1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add a).prodMk ((hasDerivAt_id (0 : ℝ)).const_add b)
  have hdiff := (((contDiff_roundedMax hδ).differentiable (by simp)).differentiableAt (x := (a + 0, b + 0))).hasFDerivAt
  have hd := hdiff.comp_hasDerivAt 0 hline
  simpa only [Function.comp_def, add_zero] using hd.unique (roundedMax_diagonal_derivative δ a b)

variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
  [ChartedSpace F M] {a b : M → ℝ} {δ : ℝ}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.mvfderiv_eq_of_eventuallyEq, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeMaximum.lean:17-22, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M] {a b : M → ℝ} {δ : ℝ}
/-- Scalar differentials depend only on a neighborhood germ. -/
theorem mvfderiv_eq_of_eventuallyEq {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    mvfderiv (𝓘(ℝ, F)) f x = mvfderiv (𝓘(ℝ, F)) g x := by
  unfold mvfderiv
  rw [h.mfderiv_eq]
  rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.mvfderiv_roundedMax_apply, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeMaximum.lean:31-56, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M] {a b : M → ℝ} {δ : ℝ}
/-- A tangent vector raising both heights at unit speed raises their rounded
maximum at unit speed. -/
theorem mvfderiv_roundedMax_apply (hδ : 0 < δ)
    (ha : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ a)
    (hb : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ b)
    {x : M} {v : TangentSpace (𝓘(ℝ, F)) x}
    (hav : mvfderiv (𝓘(ℝ, F)) a x v = 1)
    (hbv : mvfderiv (𝓘(ℝ, F)) b x v = 1) :
    mvfderiv (𝓘(ℝ, F)) (fun y => roundedMax δ (a y) (b y)) x v = 1 := by
  have hda := ha.mdifferentiableAt (x := x) (by simp)
  have hdb := hb.mdifferentiableAt (x := x) (by simp)
  change mvfderiv (𝓘(ℝ, F))
    ((fun p : ℝ × ℝ => roundedMax δ p.1 p.2) ∘ fun y => (a y, b y)) x v = 1
  rw [mvfderiv_comp_apply x ((contDiff_roundedMax hδ).contMDiff.mdifferentiableAt (by simp))
    (hda.prodMk_space hdb), mvfderiv_eq_fderiv]
  have hpair : mfderiv (𝓘(ℝ, F)) (𝓘(ℝ, ℝ × ℝ)) (fun y => (a y, b y)) x =
      (mfderiv (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) a x).prod (mfderiv (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) b x) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact mfderiv_prodMk hda hdb

  rw [hpair]
  change fderiv ℝ (fun p : ℝ × ℝ => roundedMax δ p.1 p.2) (a x, b x)
    (mvfderiv (𝓘(ℝ, F)) a x v, mvfderiv (𝓘(ℝ, F)) b x v) = 1
  rw [hav, hbv, fderiv_roundedMax_diagonal hδ]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.mvfderiv_roundedMax_ne_zero_of_pair_chart, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeMaximum.lean:58-71, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M] {a b : M → ℝ} {δ : ℝ}
/-- Pair coordinates imply regularity of the rounded maximum. -/
theorem mvfderiv_roundedMax_ne_zero_of_pair_chart
    [CompleteSpace F] [IsManifold (𝓘(ℝ, F)) ∞ M]
    (hδ : 0 < δ)
    (ha : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ a)
    (hb : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ b)
    (e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, (ℝ × ℝ) × ℝ)) M ((ℝ × ℝ) × ℝ) ∞)
    (he : ∀ x ∈ e.source, (e x).1 = (a x, b x)) {x : M} (hx : x ∈ e.source) :
    mvfderiv (𝓘(ℝ, F)) (fun y => roundedMax δ (a y) (b y)) x ≠ 0 := by
  obtain ⟨V, -, hV⟩ := exists_pair_coordinate_field ha hb e he (1, 1)
  have h := mvfderiv_roundedMax_apply hδ ha hb (hV x hx).1 (hV x hx).2
  intro hz
  rw [hz, zero_apply] at h
  exact zero_ne_one h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.regular_roundedMax_level, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeMaximum.lean:73-115, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M] {a b : M → ℝ} {δ : ℝ}
/-- The rounded level is regular when its narrow strip has independent
height coordinates and each original face is regular. -/
theorem regular_roundedMax_level
    [CompleteSpace F] [IsManifold (𝓘(ℝ, F)) ∞ M]
    (hδ : 0 < δ)
    (ha : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ a)
    (hb : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ b)
    (hrega : ∀ x, a x = 0 → b x ≤ 0 → mvfderiv (𝓘(ℝ, F)) a x ≠ 0)
    (hregb : ∀ x, b x = 0 → a x ≤ 0 → mvfderiv (𝓘(ℝ, F)) b x ≠ 0)
    (hcharts : ∀ x, roundedMax δ (a x) (b x) = 0 → |a x - b x| ≤ δ →
      ∃ e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, (ℝ × ℝ) × ℝ)) M ((ℝ × ℝ) × ℝ) ∞,
        x ∈ e.source ∧ ∀ y ∈ e.source, (e y).1 = (a y, b y)) :
    ∀ x, roundedMax δ (a x) (b x) = 0 →
      mvfderiv (𝓘(ℝ, F)) (fun y => roundedMax δ (a y) (b y)) x ≠ 0 := by
  intro x hx
  by_cases hgap : |a x - b x| ≤ δ
  · obtain ⟨e, hxe, he⟩ := hcharts x hx hgap
    exact mvfderiv_roundedMax_ne_zero_of_pair_chart hδ ha hb e he hxe
  · have hgap : δ < |a x - b x| := lt_of_not_ge hgap
    have hab := roundedMax_nonpos hx.le
    rcases le_total (a x) (b x) with hle | hle
    · have hlt : δ < b x - a x := by
        simpa only [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] using hgap
      have heq : (fun y => roundedMax δ (a y) (b y)) =ᶠ[𝓝 x] b := by
        filter_upwards [(isOpen_lt continuous_const (hb.continuous.sub ha.continuous)).mem_nhds hlt]
          with y hy
        change δ < b y - a y at hy
        have hle' : a y ≤ b y := by linarith
        rw [roundedMax_eq_max hδ (by rw [abs_of_nonpos (sub_nonpos.mpr hle'), neg_sub]; exact hy.le),
          max_eq_right hle']
      rw [mvfderiv_eq_of_eventuallyEq heq]
      exact hregb x (heq.eq_of_nhds.symm.trans hx) hab.1
    · have hlt : δ < a x - b x := by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hle)] using hgap
      have heq : (fun y => roundedMax δ (a y) (b y)) =ᶠ[𝓝 x] a := by
        filter_upwards [(isOpen_lt continuous_const (ha.continuous.sub hb.continuous)).mem_nhds hlt]
          with y hy
        change δ < a y - b y at hy
        have hle' : b y ≤ a y := by linarith
        rw [roundedMax_eq_max hδ (by rw [abs_of_nonneg (sub_nonneg.mpr hle')]; exact hy.le),
          max_eq_left hle']
      rw [mvfderiv_eq_of_eventuallyEq heq]
      exact hrega x (heq.eq_of_nhds.symm.trans hx) hab.2

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
