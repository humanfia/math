module

/- Adapted from the seed's `Submission/Seed/HSPort/hs_newman/Cyclic/CompactBridge.lean`
   (three-space): the top degree is generalized from `3` to `k + 2`. -/

public import Submission.Obl.hs304_newman_cyclic_rigidity.Cyclic.CompactLocal
public import Submission.Seed.HSPort.hs_newman.Cyclic.Localization

/-!
# Bridge: compact fundamental classes in the `localize` vocabulary

Restates Hatcher's Lemma 3.27 (`CompactLocal`) with `localize` / `localizePoint`, in the
form consumed by `coverPushforward_eq_card_smul` (`hdetect` and the downstairs class `ν`).
-/

public section

set_option autoImplicit false

open Set Function Topology
open Submission.Seed.HSPort.hs_newman.Cyclic.Relative

noncomputable section

namespace Submission.Obl.hs304_newman_cyclic_rigidity.Cyclic.Relative

variable {X : Type} [TopologicalSpace X]

theorem localize_eq_res {K L : Set X} (h : L ⊆ K) (n : ℕ) :
    localize h n = res (compl_subset_compl.mpr h) n := rfl

theorem localizePoint_eq_toPoint {K : Set X} (x : X) (hx : x ∈ K) (n : ℕ) :
    localizePoint x hx n = toPoint hx n := rfl

/-- Detection at points (Lemma 3.27(a)) in the form of `hdetect`. -/
theorem localizePoint_detect {k : ℕ} [T2Space X] (hX : LocallyEuclidean k X) {L : Set X}
    (hL : IsCompact L) (a b : homology Lᶜ (k + 2))
    (h : ∀ y (hy : y ∈ L), localizePoint y hy (k + 2) a = localizePoint y hy (k + 2) b) :
    a = b :=
  fundamental_class_unique hX hL h

/-- Compact fundamental classes (Lemma 3.27(b)) with `localizePoint`. -/
theorem exists_class_localizePoint {k : ℕ} [T2Space X] (hX : LocallyEuclidean k X)
    {o : ∀ x : X, homology ({x}ᶜ : Set X) (k + 2)} (ho : IsLocalOrientation k o) {L : Set X}
    (hL : IsCompact L) :
    ∃ ν : homology Lᶜ (k + 2), ∀ y (hy : y ∈ L), localizePoint y hy (k + 2) ν = o y :=
  exists_fundamental_class hX ho hL

/-- A local orientation in the `localizePoint` vocabulary. -/
theorem isLocalOrientation_iff (k : ℕ) (o : ∀ x : X, homology ({x}ᶜ : Set X) (k + 2)) :
    IsLocalOrientation k o ↔ ∀ x, ∃ B : Set X, IsCompact B ∧ B ∈ 𝓝 x ∧
      ∃ μ : homology Bᶜ (k + 2), ∀ y (hy : y ∈ B), localizePoint y hy (k + 2) μ = o y :=
  Iff.rfl

end Submission.Obl.hs304_newman_cyclic_rigidity.Cyclic.Relative
