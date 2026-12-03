-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/CompactBridge.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s root/x0003-cyclic commit b89cee2, CompactBridge.lean. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.CompactLocal
public import Submission.Seed.HSPort.hs_newman.Cyclic.Localization

/-!
# Bridge: compact fundamental classes in the `localize` vocabulary

Restates Hatcher's Lemma 3.27 (`CompactLocal`) with x0017's `localize` / `localizePoint`, in the
form consumed by `coverPushforward_eq_card_smul` (`hdetect` and the downstairs class `ν`).

(Root session x0003, for o008.)
-/

public section

set_option autoImplicit false

open Set Function Topology

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

variable {X : Type} [TopologicalSpace X]

theorem localize_eq_res {K L : Set X} (h : L ⊆ K) (n : ℕ) :
    localize h n = res (compl_subset_compl.mpr h) n := rfl

theorem localizePoint_eq_toPoint {K : Set X} (x : X) (hx : x ∈ K) (n : ℕ) :
    localizePoint x hx n = toPoint hx n := rfl

/-- Detection at points (Lemma 3.27(a)) in the form of `hdetect`. -/
theorem localizePoint_detect [T2Space X] (hX : LocallyEuclidean3 X) {L : Set X}
    (hL : IsCompact L) (a b : homology Lᶜ 3)
    (h : ∀ y (hy : y ∈ L), localizePoint y hy 3 a = localizePoint y hy 3 b) : a = b :=
  fundamental_class_unique hX hL h

/-- Compact fundamental classes (Lemma 3.27(b)) with `localizePoint`. -/
theorem exists_class_localizePoint [T2Space X] (hX : LocallyEuclidean3 X)
    {o : ∀ x : X, homology ({x}ᶜ : Set X) 3} (ho : IsLocalOrientation o) {L : Set X}
    (hL : IsCompact L) : ∃ ν : homology Lᶜ 3, ∀ y (hy : y ∈ L), localizePoint y hy 3 ν = o y :=
  exists_fundamental_class hX ho hL

/-- A local orientation in the `localizePoint` vocabulary. -/
theorem isLocalOrientation_iff (o : ∀ x : X, homology ({x}ᶜ : Set X) 3) :
    IsLocalOrientation o ↔ ∀ x, ∃ B : Set X, IsCompact B ∧ B ∈ 𝓝 x ∧
      ∃ μ : homology Bᶜ 3, ∀ y (hy : y ∈ B), localizePoint y hy 3 μ = o y := Iff.rfl

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
