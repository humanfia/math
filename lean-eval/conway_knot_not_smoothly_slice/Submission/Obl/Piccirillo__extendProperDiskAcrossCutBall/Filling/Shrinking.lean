-- Adapted from this LOT tree, o093/x0192 at 34cb04e, Submission/Obl/Piccirillo__boundaryProductOfIncompressibleTorus/Shrinking.lean.
import Mathlib

/-! Relative shrinking of a compact set by a convergent sequence of homeomorphisms. -/

noncomputable section

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.Shrinking

section
open Set Filter Topology Metric

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.radius, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Construction.lean:14-14, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric
def radius (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

end

section
open Set Filter Topology Metric

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.radius_pos, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Construction.lean:16-18, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric
theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

end

section
open Set Filter Topology Metric

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.radius_tendsto, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Construction.lean:20-21, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric
theorem radius_tendsto : Tendsto radius atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

end

section
open Set Filter Topology Metric
variable {X : Type*} [MetricSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.Stage, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Construction.lean:25-35, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X]
/-- The data at a single stage of compression. -/
structure Stage (K : Set X) (a : X) (U : Set X) (n : ℕ) where
  homeo : X ≃ₜ X
  window : Set X
  isOpen_window : IsOpen window
  subset_window : K ⊆ window
  window_subset : window ⊆ U
  window_small : window ⊆ thickening (radius n) K
  image_small : homeo '' window ⊆ ball a (radius n)
  anchor : homeo a = a
  fixed : ∀ x, x ∉ U → homeo x = x

end

section
open Set Filter Topology Metric
variable {X : Type*} [MetricSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.Tower, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Construction.lean:37-42, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X]
/-- A sequence whose changes are supported in decreasing neighborhoods of `K`. -/
structure Tower (K : Set X) (a : X) (U : Set X) where
  stage : ∀ n, Stage K a U n
  nested : ∀ n, (stage (n + 1)).window ⊆ (stage n).window
  stationary : ∀ n x, x ∉ (stage n).window →
    (stage (n + 1)).homeo x = (stage n).homeo x

end

section
open Set Filter Topology Metric
variable {X : Type*} [MetricSpace X]
variable {K U : Set X} {a : X}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.exists_initial_stage, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Construction.lean:46-68, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X] | variable {K U : Set X} {a : X}
/-- Compress first, then take a small neighborhood of the compactum in the source. -/
theorem exists_initial_stage (D : Set X)
    (hcompress : ∀ W V : Set X, IsOpen W → K ⊆ W → IsOpen V → a ∈ V →
      ∃ h : X ≃ₜ X, h a = a ∧ (∀ x, x ∉ W → h x = x) ∧ h '' K ⊆ V ∧ ∀ x, h x ∈ D ↔ x ∈ D)
    (hU : IsOpen U) (hKU : K ⊆ U) : ∃ s : Stage K a U 0, ∀ x, s.homeo x ∈ D ↔ x ∈ D := by
  obtain ⟨h, ha, hfix, hsmall, hD⟩ :=
    hcompress U (ball a (radius 0)) hU hKU isOpen_ball (mem_ball_self (radius_pos 0))
  refine ⟨{
    homeo := h
    window := U ∩ thickening (radius 0) K ∩ h ⁻¹' ball a (radius 0)
    isOpen_window := (hU.inter isOpen_thickening).inter
      (isOpen_ball.preimage h.continuous)
    subset_window := ?_
    window_subset := fun _ hx => hx.1.1
    window_small := fun _ hx => hx.1.2
    image_small := ?_
    anchor := ha
    fixed := hfix },hD⟩
  · intro x hx
    exact ⟨⟨hKU hx, self_subset_thickening (radius_pos 0) K hx⟩,
      hsmall (mem_image_of_mem h hx)⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2

end

section
open Set Filter Topology Metric
variable {X : Type*} [MetricSpace X]
variable {K U : Set X} {a : X}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.exists_next_stage, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Construction.lean:70-107, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X] | variable {K U : Set X} {a : X}
/-- A new compression has support in the previous window. -/
theorem exists_next_stage (D : Set X)
    (hcompress : ∀ W V : Set X, IsOpen W → K ⊆ W → IsOpen V → a ∈ V →
      ∃ h : X ≃ₜ X, h a = a ∧ (∀ x, x ∉ W → h x = x) ∧ h '' K ⊆ V ∧ ∀ x, h x ∈ D ↔ x ∈ D)
    (n : ℕ) (s : Stage K a U n) (hsD : ∀ x, s.homeo x ∈ D ↔ x ∈ D) :
    ∃ t : Stage K a U (n + 1), (∀ x, t.homeo x ∈ D ↔ x ∈ D) ∧ t.window ⊆ s.window ∧
      ∀ x, x ∉ s.window → t.homeo x = s.homeo x := by
  obtain ⟨k, ka, kfix, ksmall, hkD⟩ := hcompress s.window
    (s.homeo ⁻¹' ball a (radius (n + 1))) s.isOpen_window s.subset_window
    (isOpen_ball.preimage s.homeo.continuous)
    (by simpa only [mem_preimage, s.anchor] using mem_ball_self (radius_pos (n + 1)))
  let h := k.trans s.homeo
  have ha : h a = a := by simp only [h, Homeomorph.trans_apply, ka, s.anchor]
  have hsmall : h '' K ⊆ ball a (radius (n + 1)) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ksmall (mem_image_of_mem k hx)
  let t : Stage K a U (n + 1) := {
    homeo := h
    window := s.window ∩ thickening (radius (n + 1)) K ∩ h ⁻¹' ball a (radius (n + 1))
    isOpen_window := (s.isOpen_window.inter isOpen_thickening).inter
      (isOpen_ball.preimage h.continuous)
    subset_window := fun x hx =>
      ⟨⟨s.subset_window hx, self_subset_thickening (radius_pos (n + 1)) K hx⟩,
        hsmall (mem_image_of_mem h hx)⟩
    window_subset := fun _ hx => s.window_subset hx.1.1
    window_small := fun _ hx => hx.1.2
    image_small := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    anchor := ha
    fixed := by
      intro x hx
      change s.homeo (k x) = x
      rw [kfix x (fun hw => hx (s.window_subset hw)), s.fixed x hx] }
  refine ⟨t, fun x => (hsD (k x)).trans (hkD x), fun _ hx => hx.1.1, ?_⟩
  intro x hx
  change s.homeo (k x) = s.homeo x
  rw [kfix x hx]

end

section
open Set Filter Topology Metric
variable {X : Type*} [MetricSpace X]
variable {K U : Set X} {a : X}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.exists_tower, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Construction.lean:109-122, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X] | variable {K U : Set X} {a : X}
/-- Iterate the local compression hypothesis. -/
theorem exists_marked_tower (D : Set X)
    (hcompress : ∀ W V : Set X, IsOpen W → K ⊆ W → IsOpen V → a ∈ V →
      ∃ h : X ≃ₜ X, h a = a ∧ (∀ x, x ∉ W → h x = x) ∧ h '' K ⊆ V ∧ ∀ x, h x ∈ D ↔ x ∈ D)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ T : Tower K a U, ∀ n x, (T.stage n).homeo x ∈ D ↔ x ∈ D := by
  classical
  let S (n : ℕ) := {s : Stage K a U n // ∀ x, s.homeo x ∈ D ↔ x ∈ D}
  obtain ⟨s₀,h₀⟩ := exists_initial_stage D hcompress hU hKU
  let next (n : ℕ) (s : S n) : S (n+1) :=
    ⟨(exists_next_stage D hcompress n s.val s.property).choose,
      (exists_next_stage D hcompress n s.val s.property).choose_spec.1⟩
  let seq : ∀ n, S n := fun n => Nat.rec (motive := S) ⟨s₀,h₀⟩ next n
  have hnext (n : ℕ) : (seq (n + 1)).val.window ⊆ (seq n).val.window ∧
      ∀ x, x ∉ (seq n).val.window → (seq (n + 1)).val.homeo x = (seq n).val.homeo x :=
    (exists_next_stage D hcompress n (seq n).val (seq n).property).choose_spec.2
  exact ⟨⟨fun n => (seq n).val, fun n => (hnext n).1, fun n => (hnext n).2⟩,
    fun n => (seq n).property⟩

end

section
open Set Filter Topology Metric
namespace Tower
variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X}
variable (T : Tower K a U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.Tower.antitone_window, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Limit.lean:21-22, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X} | namespace Tower | variable (T : Tower K a U)
theorem antitone_window : Antitone (fun n => (T.stage n).window) :=
  antitone_nat_of_succ_le T.nested

end Tower
end

section
open Set Filter Topology Metric
namespace Tower
variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X}
variable (T : Tower K a U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.Tower.stable, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Limit.lean:24-29, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X} | namespace Tower | variable (T : Tower K a U)
theorem stable {n m : ℕ} (hnm : n ≤ m) {x : X}
    (hx : x ∉ (T.stage n).window) : (T.stage m).homeo x = (T.stage n).homeo x := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [T.stationary m x (fun hm => hx (T.antitone_window hnm hm)), ih]

end Tower
end

section
open Set Filter Topology Metric
namespace Tower
variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X}
variable (T : Tower K a U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.Tower.collapse, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Limit.lean:31-36, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X} | namespace Tower | variable (T : Tower K a U)
/-- Once a point leaves the windows, all later homeomorphisms take the same value. -/
def collapse (x : X) : X := by
  classical
  exact if hx : ∃ n, x ∉ (T.stage n).window then
    (T.stage (Classical.choose hx)).homeo x
  else a

end Tower
end

section
open Set Filter Topology Metric
namespace Tower
variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X}
variable (T : Tower K a U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.Tower.collapse_eq, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Limit.lean:38-46, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X} | namespace Tower | variable (T : Tower K a U)
theorem collapse_eq {n : ℕ} {x : X} (hx : x ∉ (T.stage n).window) :
    T.collapse x = (T.stage n).homeo x := by
  classical
  have hex : ∃ m, x ∉ (T.stage m).window := ⟨n, hx⟩
  rw [collapse, dite_eq_left hex]
  let m := Classical.choose hex
  have hm : x ∉ (T.stage m).window := Classical.choose_spec hex
  exact (T.stable (Nat.le_max_left m n) hm).symm.trans
    (T.stable (Nat.le_max_right m n) hx)

end Tower
end

section
open Set Filter Topology Metric
namespace Tower
variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X}
variable (T : Tower K a U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.Tower.collapse_on, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Limit.lean:48-52, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X} | namespace Tower | variable (T : Tower K a U)
theorem collapse_on {x : X} (hx : x ∈ K) : T.collapse x = a := by
  classical
  apply dite_eq_right
  rintro ⟨n, hn⟩
  exact hn ((T.stage n).subset_window hx)

end Tower
end

section
open Set Filter Topology Metric
namespace Tower
variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X}
variable (T : Tower K a U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.Tower.image_mem, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Limit.lean:54-65, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X} | namespace Tower | variable (T : Tower K a U)
/-- Agreement outside a set forces the images of that set to agree as well. -/
theorem image_mem {n m : ℕ} (hnm : n ≤ m) {x : X} (hx : x ∈ (T.stage n).window) :
    (T.stage m).homeo x ∈ (T.stage n).homeo '' (T.stage n).window := by
  let z := (T.stage n).homeo.symm ((T.stage m).homeo x)
  have hz : z ∈ (T.stage n).window := by
    by_contra hz
    have heq : (T.stage m).homeo z = (T.stage m).homeo x := by
      rw [T.stable hnm hz]
      exact (T.stage n).homeo.apply_symm_apply _
    have hzx : z = x := (T.stage m).homeo.injective heq
    exact hz (hzx.symm ▸ hx)
  exact ⟨z, hz, (T.stage n).homeo.apply_symm_apply _⟩

end Tower
end

section
open Set Filter Topology Metric
namespace Tower
variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X}
variable (T : Tower K a U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.Tower.collapse_small, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Limit.lean:67-77, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X} | namespace Tower | variable (T : Tower K a U)
theorem collapse_small {n : ℕ} {x : X} (hx : x ∈ (T.stage n).window) :
    T.collapse x ∈ ball a (radius n) := by
  classical
  by_cases hex : ∃ m, x ∉ (T.stage m).window
  · obtain ⟨m, hm⟩ := hex
    have hmax : x ∉ (T.stage (max m n)).window :=
      fun h => hm (T.antitone_window (Nat.le_max_left m n) h)
    rw [T.collapse_eq hmax]
    exact (T.stage n).image_small (T.image_mem (Nat.le_max_right m n) hx)
  · rw [collapse, dite_eq_right hex]
    exact mem_ball_self (radius_pos n)

end Tower
end

section
open Set Filter Topology Metric
namespace Tower
variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X}
variable (T : Tower K a U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.Tower.tendstoUniformly_collapse, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Limit.lean:79-95, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X} | namespace Tower | variable (T : Tower K a U)
theorem tendstoUniformly_collapse :
    TendstoUniformly (fun n x => (T.stage n).homeo x) T.collapse atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [radius_tendsto.eventually (gt_mem_nhds (half_pos hε))] with n hn
  intro x
  by_cases hx : x ∈ (T.stage n).window
  · have hq : dist (T.collapse x) a < radius n := T.collapse_small hx
    have hh : dist ((T.stage n).homeo x) a < radius n :=
      (T.stage n).image_small (mem_image_of_mem _ hx)
    calc
      dist (T.collapse x) ((T.stage n).homeo x) ≤
          dist (T.collapse x) a + dist a ((T.stage n).homeo x) := dist_triangle _ _ _
      _ < radius n + radius n := add_lt_add hq (by simpa only [dist_comm] using hh)
      _ < ε := by linarith
  · rw [T.collapse_eq hx, dist_self]
    exact hε

end Tower
end

section
open Set Filter Topology Metric
namespace Tower
variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X}
variable (T : Tower K a U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.Tower.continuous_collapse, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Limit.lean:97-99, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X} | namespace Tower | variable (T : Tower K a U)
theorem continuous_collapse : Continuous T.collapse :=
  T.tendstoUniformly_collapse.continuous
    (Frequently.of_forall (fun n => (T.stage n).homeo.continuous))

end Tower
end

section
open Set Filter Topology Metric
namespace Tower
variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X}
variable (T : Tower K a U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.Tower.exists_exit, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Limit.lean:101-107, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X} | namespace Tower | variable (T : Tower K a U)
theorem exists_exit (hK : IsClosed K) (ha : a ∈ K) {x : X} (hx : x ∉ K) :
    ∃ n, x ∉ (T.stage n).window := by
  have hd : 0 < infDist x K := (hK.notMem_iff_infDist_pos ⟨a, ha⟩).mp hx
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, fun hw => ?_⟩
  have hw' := (mem_thickening_iff_infDist_lt ⟨a, ha⟩).mp ((T.stage n).window_small hw)
  exact (not_lt_of_ge hn.le) hw'

end Tower
end

section
open Set Filter Topology Metric
namespace Tower
variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X}
variable (T : Tower K a U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.Tower.collapse_ne_anchor, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Limit.lean:109-115, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X} | namespace Tower | variable (T : Tower K a U)
theorem collapse_ne_anchor (hK : IsClosed K) (ha : a ∈ K) {x : X} (hx : x ∉ K) :
    T.collapse x ≠ a := by
  obtain ⟨n, hn⟩ := T.exists_exit hK ha hx
  rw [T.collapse_eq hn]
  intro heq
  have hxa : x = a := (T.stage n).homeo.injective (heq.trans (T.stage n).anchor.symm)
  exact hx (hxa.symm ▸ ha)

end Tower
end

section
open Set Filter Topology Metric
namespace Tower
variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X}
variable (T : Tower K a U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.Tower.collapse_injOn, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Limit.lean:117-126, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X} | namespace Tower | variable (T : Tower K a U)
theorem collapse_injOn (hK : IsClosed K) (ha : a ∈ K) : Set.InjOn T.collapse Kᶜ := by
  intro x hx y hy heq
  obtain ⟨n, hn⟩ := T.exists_exit hK ha hx
  obtain ⟨m, hm⟩ := T.exists_exit hK ha hy
  have hnx : x ∉ (T.stage (max n m)).window :=
    fun h => hn (T.antitone_window (Nat.le_max_left n m) h)
  have hmy : y ∉ (T.stage (max n m)).window :=
    fun h => hm (T.antitone_window (Nat.le_max_right n m) h)
  rw [T.collapse_eq hnx, T.collapse_eq hmy] at heq
  exact (T.stage (max n m)).homeo.injective heq

end Tower
end

section
open Set Filter Topology Metric
namespace Tower
variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X}
variable (T : Tower K a U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.Tower.collapse_fibers, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Limit.lean:128-144, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X} | namespace Tower | variable (T : Tower K a U)
theorem collapse_fibers (hK : IsClosed K) (ha : a ∈ K) (x y : X) :
    T.collapse x = T.collapse y ↔ x = y ∨ (x ∈ K ∧ y ∈ K) := by
  constructor
  · intro heq
    by_cases hx : x ∈ K
    · right
      refine ⟨hx, ?_⟩
      by_contra hy
      exact T.collapse_ne_anchor hK ha hy (heq.symm.trans (T.collapse_on hx))
    · left
      have hy : y ∉ K := by
        intro hy
        exact T.collapse_ne_anchor hK ha hx (heq.trans (T.collapse_on hy))
      exact T.collapse_injOn hK ha hx hy heq
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · rw [T.collapse_on hx, T.collapse_on hy]

end Tower
end

section
open Set Filter Topology Metric
namespace Tower
variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X}
variable (T : Tower K a U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.Tower.surjective_collapse, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Limit.lean:146-159, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X} | namespace Tower | variable (T : Tower K a U)
/-- A target outside a sufficiently small image window already has its final preimage. -/
theorem surjective_collapse (ha : a ∈ K) : Function.Surjective T.collapse := by
  intro y
  by_cases hy : y = a
  · exact ⟨a, (T.collapse_on ha).trans hy.symm⟩
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (dist_pos.mpr hy)
      (by norm_num : (1 / 2 : ℝ) < 1)
    let x := (T.stage n).homeo.symm y
    have hx : x ∉ (T.stage n).window := by
      intro hx
      have hh : y ∈ ball a (radius n) := (T.stage n).image_small
        ⟨x, hx, (T.stage n).homeo.apply_symm_apply y⟩
      exact (not_lt_of_ge hn.le) hh
    exact ⟨x, (T.collapse_eq hx).trans ((T.stage n).homeo.apply_symm_apply y)⟩

end Tower
end

section
open Set Filter Topology Metric
namespace Tower
variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X}
variable (T : Tower K a U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.Tower.collapse_fixed, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Limit.lean:161-163, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X} | namespace Tower | variable (T : Tower K a U)
theorem collapse_fixed {x : X} (hx : x ∉ U) : T.collapse x = x := by
  rw [T.collapse_eq (fun hw => hx ((T.stage 0).window_subset hw))]
  exact (T.stage 0).fixed x hx

end Tower
end

section
open Set Filter Topology Metric
namespace Tower
variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X}
variable (T : Tower K a U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_shrinkable_compactum_relative_collapse.Tower.collapse_preimage, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse/Limit.lean:165-178, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse | section | open Set Filter Topology Metric | variable {X : Type*} [MetricSpace X] {K U : Set X} {a : X} | namespace Tower | variable (T : Tower K a U)
theorem collapse_preimage (hK : IsClosed K) (ha : a ∈ K) (hKU : K ⊆ U) :
    T.collapse ⁻¹' U = U := by
  ext x
  change T.collapse x ∈ U ↔ x ∈ U
  constructor
  · intro hqx
    by_contra hx
    exact hx (T.collapse_fixed hx ▸ hqx)
  · intro hx
    by_contra hqx
    have heq : T.collapse x = T.collapse (T.collapse x) := (T.collapse_fixed hqx).symm
    rcases (T.collapse_fibers hK ha x (T.collapse x)).mp heq with h | h
    · exact hqx (h ▸ hx)
    · exact hqx (hKU h.2)

end Tower
end

section

/-- A compactum shrinkable by homeomorphisms preserving a marked set admits
a quotient map preserving membership away from its exceptional fiber. -/
theorem collapse_marked_compactum {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace.MetrizableSpace X] (K D : Set X) (a : X) (hK : IsCompact K) (ha : a ∈ K)
    (hcompress : ∀ W V : Set X, IsOpen W → K ⊆ W → IsOpen V → a ∈ V →
      ∃ h : X ≃ₜ X, h a = a ∧ (∀ x, x ∉ W → h x = x) ∧ h '' K ⊆ V ∧
        ∀ x, h x ∈ D ↔ x ∈ D) {U : Set X} (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ q : ContinuousMap X X, Function.Surjective q ∧ q a = a ∧
      (∀ x ∉ U, q x = x) ∧ q ⁻¹' U = U ∧
      (∀ x y, q x = q y ↔ x = y ∨ (x ∈ K ∧ y ∈ K)) ∧
      ∀ x ∉ K, q x ∈ D ↔ x ∈ D := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨T,hT⟩ := exists_marked_tower D hcompress hU hKU
  refine ⟨⟨T.collapse,T.continuous_collapse⟩,T.surjective_collapse ha,T.collapse_on ha,
    fun x hx => T.collapse_fixed hx,T.collapse_preimage hK.isClosed ha hKU,
    T.collapse_fibers hK.isClosed ha,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := T.exists_exit hK.isClosed ha hx
  change T.collapse x ∈ D ↔ x ∈ D
  rw [T.collapse_eq hn]
  exact hT n x

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.hs_shrinkable_compactum_relative_collapse, obligation o257, Submission/Obl/hs_shrinkable_compactum_relative_collapse.lean:14-22, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_shrinkable_compactum_relative_collapse
theorem collapse_compactum : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace.MetrizableSpace X] (K : Set X) (a : X), IsCompact K → a ∈ K → (∀ W V : Set X, IsOpen W → K ⊆ W → IsOpen V → a ∈ V → ∃ h : X ≃ₜ X, h a = a ∧ (∀ x : X, x ∉ W → h x = x) ∧ h '' K ⊆ V) → ∀ U : Set X, IsOpen U → K ⊆ U → ∃ q : ContinuousMap X X, Function.Surjective q ∧ q a = a ∧ (∀ x : X, x ∉ U → q x = x) ∧ q ⁻¹' U = U ∧ (∀ x y : X, q x = q y ↔ x = y ∨ (x ∈ K ∧ y ∈ K)) := by
  intro X _ _ _ _ K a hK ha hcompress U hU hKU
  obtain ⟨q,hs,hqa,hf,hu,he,_⟩ := collapse_marked_compactum K Set.univ a hK ha (by
    intro W V hW hKW hV haV
    obtain ⟨h,h1,h2,h3⟩ := hcompress W V hW hKW hV haV
    exact ⟨h,h1,h2,h3,by simp⟩) hU hKU
  exact ⟨q,hs,hqa,hf,hu,he⟩

end

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.Shrinking
