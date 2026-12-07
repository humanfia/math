-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/Topology.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s o008 branch, commit ced747d, Topology.lean.
   Namespace/import paths are changed; legacy files use public module exports. -/

public import Mathlib

public section

set_option linter.unusedSectionVars false

open Set Function Topology

namespace Submission.Seed.HSPort.hs_newman.Cyclic

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A fiber that avoids the image of the frontier cannot acquire points when the
source domain is replaced by its closure. -/
theorem fiber_eq_closure_fiber (W : Set X) (f : X → Y) (y : Y)
    (hy : y ∉ f '' frontier W) :
    W ∩ f ⁻¹' {y} = closure W ∩ f ⁻¹' {y} := by
  apply Subset.antisymm (inter_subset_inter_left _ subset_closure)
  rintro x ⟨hx, hfx⟩
  refine ⟨?_, hfx⟩
  by_contra hn
  apply hy
  refine ⟨x, ⟨hx, ?_⟩, hfx⟩
  exact fun hi => hn (interior_subset hi)

/-- Compactness of the closure and frontier avoidance give compact fibers. -/
theorem isCompact_fiber [T1Space Y] {W : Set X} (hW : IsCompact (closure W))
    {f : X → Y} (hf : Continuous f) (y : Y) (hy : y ∉ f '' frontier W) :
    IsCompact (W ∩ f ⁻¹' {y}) := by
  rw [fiber_eq_closure_fiber W f y hy]
  exact hW.inter_right (isClosed_singleton.preimage hf)

/-- The unique point of an invariant fiber in an invariant set is fixed. -/
theorem fixed_of_singleton_fiber (g : X → X) {f : X → Y}
    (hf : ∀ x, f (g x) = f x) {W : Set X} (hW : MapsTo g W W)
    {z : X} (hz : z ∈ W) (hunique : ∀ x ∈ W, f x = f z → x = z) :
    g z = z :=
  hunique (g z) (hW hz) (hf z)

/-- Where an invariant map agrees with an injective coordinate map, the symmetry
is locally the identity at each fixed point. -/
theorem identity_patch_of_invariant {g : X → X} (hg : Continuous g)
    {f c : X → Y} (hc : Injective c) (hf : ∀ x, f (g x) = f x)
    {z : X} (hz : g z = z) {U : Set X} (hU : IsOpen U) (hzU : z ∈ U)
    (hidentity : ∀ x ∈ U, f x = c x) :
    ∃ V : Set X, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ ∀ x ∈ V, g x = x := by
  refine ⟨U ∩ g ⁻¹' U, hU.inter (hU.preimage hg), ⟨hzU, ?_⟩,
    inter_subset_left, ?_⟩
  · simpa [hz] using hzU
  · rintro x ⟨hx, hgx⟩
    apply hc
    rw [← hidentity (g x) hgx, hf, hidentity x hx]

/-- The invariance equation persists under every forward iterate. -/
theorem invariant_iterate {g : X → X} {f : X → Y}
    (hf : ∀ x, f (g x) = f x) (n : ℕ) (x : X) : f (g^[n] x) = f x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', hf, ih]

/-- Away from fixed points a prime-period transformation has full-length orbits. -/
theorem minimalPeriod_eq_prime {g : X → X} {p : ℕ} (hp : Nat.Prime p)
    (hg : g^[p] = id) {x : X} (hx : g x ≠ x) : minimalPeriod g x = p := by
  have hperiod : IsPeriodicPt g p x := congrFun hg x
  rcases hp.eq_one_or_self_of_dvd _ hperiod.minimalPeriod_dvd with h | h
  · exact (hx (minimalPeriod_eq_one_iff_isFixedPt.mp h)).elim
  · exact h

/-- The first `p` orbit points of a moved point are pairwise different. -/
theorem prime_orbit_injective {g : X → X} {p : ℕ} (hp : Nat.Prime p)
    (hg : g^[p] = id) {x : X} (hx : g x ≠ x) :
    Injective (fun i : Fin p => g^[i.val] x) := by
  intro i j hij
  apply Fin.ext
  apply iterate_injOn_Iio_minimalPeriod (f := g) (x := x) _ _ hij
  · simp [minimalPeriod_eq_prime hp hg hx]
  · simp [minimalPeriod_eq_prime hp hg hx]

/-- Moving a point is invariant under a homeomorphism. -/
theorem moved_apply_iff (g : X ≃ₜ X) (x : X) : g (g x) ≠ g x ↔ g x ≠ x :=
  not_congr g.injective.eq_iff

/-- Finite-period invariant sets are also invariant under inverse images. -/
theorem preimage_eq_of_image_eq (g : X ≃ₜ X) {W : Set X}
    (hW : g '' W = W) : g ⁻¹' W = W := by
  calc
    g ⁻¹' W = g ⁻¹' (g '' W) := congrArg (fun S => g ⁻¹' S) hW.symm
    _ = W := g.injective.preimage_image W

/-- Intersecting the first `n` inverse images makes a set invariant. -/
theorem invariant_core_image (g : X ≃ₜ X) {n : ℕ} (hn : 0 < n)
    (hg : (g : X → X)^[n] = id) (V : Set X) :
    g '' (⋂ i : Fin n, (g : X → X)^[i.val] ⁻¹' V) =
      ⋂ i : Fin n, (g : X → X)^[i.val] ⁻¹' V := by
  let N := ⋂ i : Fin n, (g : X → X)^[i.val] ⁻¹' V
  have hstep : ∀ x, x ∈ N → g x ∈ N := by
    intro x hx
    simp only [N, mem_iInter, mem_preimage] at hx ⊢
    intro i
    rw [← iterate_succ_apply]
    by_cases hi : i.val + 1 < n
    · exact hx ⟨i.val + 1, hi⟩
    · have heq : i.val + 1 = n := by omega
      rw [Nat.succ_eq_add_one, heq, hg]
      exact hx ⟨0, hn⟩
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hstep x hx
  · intro x hx
    refine ⟨(g : X → X)^[n - 1] x, ?_, ?_⟩
    · exact (show MapsTo g N N from fun {_} hx => hstep _ hx).iterate (n - 1) hx
    · rw [← iterate_succ_apply' (g : X → X), Nat.succ_eq_add_one, Nat.sub_add_cancel hn, hg]
      rfl

/-- A compact invariant set inside a relatively compact open set has invariant
open neighborhoods with compact closure still inside that open set. -/
theorem invariant_compact_neighborhood [RegularSpace X]
    (g : X ≃ₜ X) {n : ℕ} (hn : 0 < n) (hg : (g : X → X)^[n] = id)
    {K W : Set X} (hK : IsCompact K) (hKW : K ⊆ W)
    (hKg : MapsTo g K K) (hW : IsOpen W) (hcW : IsCompact (closure W)) :
    ∃ N : Set X, IsOpen N ∧ K ⊆ N ∧ closure N ⊆ W ∧
      IsCompact (closure N) ∧ g '' N = N := by
  obtain ⟨V, hV, hKV, hVW⟩ := hK.exists_isOpen_closure_subset (hW.mem_nhdsSet.mpr hKW)
  let N := ⋂ i : Fin n, (g : X → X)^[i.val] ⁻¹' V
  have hNV : N ⊆ V := fun x hx => mem_iInter.mp hx ⟨0, hn⟩
  have hcNW : closure N ⊆ W := (closure_mono hNV).trans hVW
  refine ⟨N, isOpen_iInter_of_finite (fun i => hV.preimage (g.continuous.iterate i.val)), ?_,
    hcNW, hcW.of_isClosed_subset isClosed_closure (hcNW.trans subset_closure),
    invariant_core_image g hn hg V⟩
  intro x hx
  exact mem_iInter.mpr fun i => hKV (hKg.iterate i.val hx)

/-- Every compact fiber with no fixed points has a free invariant neighborhood. -/
theorem free_neighborhood_of_fiber [T2Space X] [RegularSpace X] [T1Space Y]
    (g : X ≃ₜ X) {p : ℕ} (hp : Nat.Prime p) (hg : (g : X → X)^[p] = id)
    {f : X → Y} (hf : Continuous f) (hfg : ∀ x, f (g x) = f x)
    {W : Set X} (hW : IsOpen W) (hcW : IsCompact (closure W))
    (hgW : g '' W = W) (y : Y) (hy : y ∉ f '' frontier W)
    (hfree : ∀ x ∈ W, f x = y → g x ≠ x) :
    ∃ N : Set X, IsOpen N ∧ W ∩ f ⁻¹' {y} ⊆ N ∧ closure N ⊆ W ∧
      IsCompact (closure N) ∧ g '' N = N ∧
      ∀ x ∈ closure N, Injective (fun i : Fin p => (g : X → X)^[i.val] x) := by
  let K := W ∩ f ⁻¹' {y}
  let O := W ∩ {x | g x ≠ x}
  have hKO : K ⊆ O := fun x hx => ⟨hx.1, hfree x hx.1 hx.2⟩
  have hKg : MapsTo g K K := by
    intro x hx
    refine ⟨?_, (hfg x).trans hx.2⟩
    rw [← hgW]
    exact mem_image_of_mem g hx.1
  have hO : IsOpen O := hW.inter (isOpen_ne_fun g.continuous continuous_id)
  have hcO : IsCompact (closure O) :=
    hcW.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  obtain ⟨N, hN, hKN, hcNO, hcN, hgN⟩ := invariant_compact_neighborhood g hp.pos hg
    (isCompact_fiber hcW hf y hy) hKO hKg hO hcO
  exact ⟨N, hN, hKN, hcNO.trans inter_subset_left, hcN, hgN,
    fun x hx => prime_orbit_injective hp hg (hcNO hx).2⟩

end Submission.Seed.HSPort.hs_newman.Cyclic
