-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/DegreeAxioms.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Mathlib

/-!
# Elementary consequences of the degree axioms

Adapted from this tree’s o013/x0028 commit b191389 (superseded obligation),
with its namespace changed to the current obligation.

These results use only disjoint additivity and homotopy invariance with a moving
target. They apply to arbitrary topological domains and real normed target spaces.
-/

public section

namespace Submission.Seed.HSPort.hs_newman

open Set Filter Topology

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- Disjoint additivity for admissible degree data. -/
@[expose] def Additivity (d : (X → E) → Set X → E → ℤ) : Prop :=
  ∀ (f : X → E), Continuous f → ∀ (W : Set X), IsOpen W →
    IsCompact (closure W) → ∀ y, y ∉ f '' frontier W →
    ∀ (U V : Set X), IsOpen U → IsOpen V → U ⊆ W → V ⊆ W →
      Disjoint U V → (∀ x ∈ W, f x = y → x ∈ U ∪ V) →
      d f W y = d f U y + d f V y

/-- Homotopy invariance when both the map and the target vary. -/
@[expose] def HomotopyInvariance (d : (X → E) → Set X → E → ℤ) : Prop :=
  ∀ (W : Set X), IsOpen W → IsCompact (closure W) →
    ∀ (H : unitInterval × X → E), Continuous H →
    ∀ (q : unitInterval → E), Continuous q →
      (∀ t, q t ∉ (fun x => H (t, x)) '' frontier W) →
      d (fun x => H (0, x)) W (q 0) = d (fun x => H (1, x)) W (q 1)

/-- Additivity forces the degree of the empty domain to vanish. -/
theorem degree_empty {d : (X → E) → Set X → E → ℤ} (ha : Additivity d)
    {f : X → E} (hf : Continuous f) (y : E) : d f ∅ y = 0 := by
  have h := ha f hf ∅ isOpen_empty (by simp)
    y (by simp) ∅ ∅ isOpen_empty isOpen_empty (by simp) (by simp)
    (by simp) (by simp)
  omega

/-- An open subdomain containing the whole fiber has the same degree. -/
theorem degree_excision {d : (X → E) → Set X → E → ℤ} (ha : Additivity d)
    {f : X → E} (hf : Continuous f) {W : Set X} (hW : IsOpen W)
    (hWc : IsCompact (closure W)) {y : E} (hy : y ∉ f '' frontier W)
    {U : Set X} (hU : IsOpen U) (hUW : U ⊆ W)
    (hcover : ∀ x ∈ W, f x = y → x ∈ U) : d f W y = d f U y := by
  have h := ha f hf W hW hWc y hy U ∅ hU isOpen_empty hUW
    (empty_subset W) (by simp) (fun x hx hxy => Or.inl (hcover x hx hxy))
  simpa only [degree_empty ha hf y, add_zero] using h

/-- The degree is constant along any target path avoiding the frontier image. -/
theorem degree_eq_of_path {d : (X → E) → Set X → E → ℤ}
    (hh : HomotopyInvariance d) {f : X → E} (hf : Continuous f)
    {W : Set X} (hW : IsOpen W) (hWc : IsCompact (closure W))
    {y₀ y₁ : E} (q : Path y₀ y₁) (hq : ∀ t, q t ∉ f '' frontier W) :
    d f W y₀ = d f W y₁ := by
  simpa using hh W hW hWc (fun tx => f tx.2) (hf.comp continuous_snd)
    q q.continuous hq

end Submission.Seed.HSPort.hs_newman

namespace Submission.Seed.HSPort.hs_newman

open Set Filter Topology

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Maps agreeing on the frontier have the same degree, by a straight homotopy. -/
theorem degree_eq_of_eqOn_frontier {d : (X → E) → Set X → E → ℤ}
    (hh : HomotopyInvariance d) {f g : X → E} (hf : Continuous f)
    (hg : Continuous g) {W : Set X} (hW : IsOpen W)
    (hWc : IsCompact (closure W)) (hfg : EqOn f g (frontier W))
    {y : E} (hy : y ∉ f '' frontier W) : d f W y = d g W y := by
  let H : unitInterval × X → E :=
    fun tx => (1 - (tx.1 : ℝ)) • f tx.2 + (tx.1 : ℝ) • g tx.2
  have hH : Continuous H := by
    dsimp [H]
    fun_prop
  have hHfront (t : unitInterval) (x : X) (hx : x ∈ frontier W) : H (t, x) = f x := by
    dsimp [H]
    rw [← hfg hx, ← add_smul, sub_add_cancel, one_smul]
  have h := hh W hW hWc H hH (fun _ => y) continuous_const (by
    intro t
    rintro ⟨x, hx, hxy⟩
    exact hy ⟨x, hx, (hHfront t x hx).symm.trans hxy⟩)
  simpa [H] using h

/-- At every admissible target, the degree is locally constant and hence continuous. -/
theorem degree_continuousAt {d : (X → E) → Set X → E → ℤ}
    (hh : HomotopyInvariance d) {f : X → E} (hf : Continuous f)
    {W : Set X} (hW : IsOpen W) (hWc : IsCompact (closure W))
    {y : E} (hy : y ∉ f '' frontier W) : ContinuousAt (d f W) y := by
  have hc : IsClosed (f '' frontier W) :=
    ((hWc.of_isClosed_subset isClosed_frontier frontier_subset_closure).image hf).isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl y hy
  apply continuousAt_const.congr
  filter_upwards [Metric.ball_mem_nhds y hr] with y' hy'
  apply degree_eq_of_path hh hf hW hWc (Path.segment y y')
  intro t
  exact hball ((convex_ball y r).lineMap_mem (Metric.mem_ball_self hr) hy' t.property)

/-- The degree is constant on a preconnected set avoiding the frontier image. -/
theorem degree_eq_on_preconnected {d : (X → E) → Set X → E → ℤ}
    (hh : HomotopyInvariance d) {f : X → E} (hf : Continuous f)
    {W : Set X} (hW : IsOpen W) (hWc : IsCompact (closure W))
    {D : Set E} (hD : IsPreconnected D) (havoid : Disjoint D (f '' frontier W))
    {y₀ y₁ : E} (hy₀ : y₀ ∈ D) (hy₁ : y₁ ∈ D) : d f W y₀ = d f W y₁ := by
  apply hD.constant (f := d f W) ?_ hy₀ hy₁
  intro y hy
  exact (degree_continuousAt hh hf hW hWc (disjoint_left.mp havoid hy)).continuousWithinAt

end Submission.Seed.HSPort.hs_newman
