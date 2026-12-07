import Submission.Lib.ModTwoRectangleHomology.BoxShell

-- Adapted from: here:o017
-- x0074, commit 01ce592, RelativeBox.lean

/-! # Relative cycles of a rectangular neighborhood in a Euclidean three-space -/

namespace Submission.Lib.ModTwoRectangleHomology.BoxShell

open Set Submission.Lib.ModTwoSingularChains
open Submission.Lib.ModTwoRectangleHomology.ReducedChains
attribute [local instance] ReducedChains.chainGroup ReducedChains.chainModule

noncomputable section
variable {X : Type*} [TopologicalSpace X]

/-- Ordinary degree n chains relative to a subset A inside U, represented in the ambient space. -/
def pairCycles (U A : Set X) (n : ℕ) : Submodule F (C X (n+1)) :=
  carrier U (n+1) ⊓ (carrier A n).comap (d X n)

def pairBounds (U A : Set X) (n : ℕ) : Submodule F (C X (n+1)) :=
  boundaries U (n+1) ⊔ carrier A (n+1)

private theorem d_cycle {U A : Set X} (n : ℕ) {z : C X (n+1)} (hz : z ∈ pairCycles U A n) :
    d X n z ∈ cycles A n := by
  cases n with
  | zero => trivial
  | succ n => exact ⟨hz.2, d_d n z⟩

/-- The connecting map for the pair (U,A) detects relative boundaries when U contracts. -/
theorem pairBounds_iff {U A : Set X} [ContractibleSpace U] (hA : A ⊆ U) (n : ℕ)
    {z : C X (n+1)} (hz : z ∈ carrier U (n+1)) :
    z ∈ pairBounds U A n ↔ d X n z ∈ boundaries A n := by
  constructor
  · rintro h
    obtain ⟨_, ⟨b, _, rfl⟩, a, ha, rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨a, ha, by rw [map_add, d_d, zero_add]⟩
  · rintro ⟨a, ha, he⟩
    have hc : z - a ∈ cycles U (n+1) := ⟨(carrier U _).sub_mem hz (carrier_mono hA _ ha),
      by change d X n (z-a) = 0; rw [map_sub, he, sub_self]⟩
    exact Submodule.mem_sup.mpr ⟨_, exact_contractible U _ hc, a, ha, sub_add_cancel _ _⟩

def PairClassifies {T : Type*} (U A : Set X) (n : ℕ) (r : T → C X (n+1)) : Prop :=
  (∀ i, r i ∈ pairCycles U A n) ∧ ∀ z ∈ pairCycles U A n, ∃! i, z-r i ∈ pairBounds U A n

private theorem pair_classifies_of_fills {U A : Set X} [ContractibleSpace U] (hA : A ⊆ U)
    {T : Type*} {n : ℕ} {r : T → C X n} {R : T → C X (n+1)} (hr : Classifies A n r)
    (hc : ∀ i, R i ∈ carrier U (n+1)) (hR : ∀ i, d X n (R i) = r i) :
    PairClassifies U A n R := by
  refine ⟨fun i => ⟨hc i, by change d X n (R i) ∈ carrier A n; rw [hR]; exact cycles_carrier _ _ (hr.1 i)⟩, ?_⟩
  intro z hz
  obtain ⟨i, hi, hu⟩ := hr.2 _ (d_cycle _ hz)
  have test (j : T) : (z - R j ∈ pairBounds U A n) ↔ d X n z - r j ∈ boundaries A n := by
    rw [pairBounds_iff hA n ((carrier U _).sub_mem hz.1 (hc j)), map_sub, hR]
  exact ⟨i, (test i).mpr hi, fun j hj => hu j ((test j).mp hj)⟩

namespace Box

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Box ι)

omit [Fintype ι] [DecidableEq ι] in
theorem domain_contractible : ContractibleSpace B.domain := by
  choose p hp _ using B.below
  exact B.convex_domain.contractibleSpace ⟨p, fun i _ => hp i⟩

/-- Each degree other than the dimension has zero relative homology. -/
theorem relative_exact (n : ℕ) (hn : n ≠ Fintype.card ι) :
    pairCycles B.domain (B.shell Finset.univ) n ≤ pairBounds B.domain (B.shell Finset.univ) n := by
  let := B.domain_contractible
  intro z hz
  apply (pairBounds_iff (A := B.shell _) inter_subset_left n hz.1).mpr
  exact B.fill_except_top _ n (by simpa only [Finset.card_univ] using hn) (d_cycle n hz)

/-- Common relative fundamental representatives for nested rectangles, including rectangles
of lower dimension and single points. -/
theorem relative_nested {D : Box ι} (h : B.Nested D) :
    ∃ R : F → Chains (ι → ℝ) (Fintype.card ι),
      PairClassifies B.domain (B.shell Finset.univ) (Fintype.card ι) R ∧
      PairClassifies D.domain (D.shell Finset.univ) (Fintype.card ι) R := by
  obtain ⟨r, hr, hr'⟩ := B.classify_nested h Finset.univ
  simp only [Finset.card_univ] at r hr hr'
  let := B.domain_contractible
  let := D.domain_contractible
  choose R hR hd using fun i => exact_contractible B.domain _ (cycles_mono (t := B.domain) inter_subset_left _ (hr.1 i))
  refine ⟨R, pair_classifies_of_fills inter_subset_left hr hR hd, pair_classifies_of_fills inter_subset_left hr' ?_ hd⟩
  exact fun i => carrier_mono (s := B.domain) (t := D.domain) (fun x hx j hj => h.1 j (hx j hj)) _ (hR i)

end Box

abbrev Space := Fin 3 → ℝ

private def unboundedBox {l h : Space} (hle : l ≤ h) : Box (Fin 3) where
  window _ := univ
  isOpen_window _ := isOpen_univ
  convex_window _ := convex_univ
  lo := l
  hi := h
  le := hle
  below j := ⟨l j - 1, mem_univ _, by linarith⟩
  above j := ⟨h j + 1, mem_univ _, by linarith⟩

private theorem whole_domain {l h : Space} (hle : l ≤ h) : (unboundedBox hle).domain = univ := by
  ext x; simp [unboundedBox, Box.domain]

private theorem whole_shell {l h : Space} (hle : l ≤ h) : (unboundedBox hle).shell Finset.univ = (Icc l h)ᶜ := by
  ext x
  rw [Box.shell, whole_domain, univ_inter]
  change (∃ j ∈ Finset.univ, x j < l j ∨ h j < x j) ↔ ¬(l ≤ x ∧ x ≤ h)
  simp only [Pi.le_def, Finset.mem_univ, true_and]
  push Not
  grind

private theorem carrier_univ {n : ℕ} : carried (univ : Set X) n = ⊤ := by
  apply top_unique
  exact fun z _ σ _ a => mem_univ _

private theorem pairBounds_univ (K : Set X) (n : ℕ) :
    pairBounds univ Kᶜ n = Lib.RelativeModTwoChains.relBoundaries K n := by
  change (carried (univ : Set X) (n+1)).map (bd X n) ⊔ _ = (bd X n).range ⊔ _
  rw [carrier_univ, Submodule.map_top]
  rfl

private theorem pairCycles_univ (K : Set X) (n : ℕ) (z : Chains X (n+1)) :
    z ∈ pairCycles univ Kᶜ (n+1) ↔ bd X n z ∈ carried Kᶜ n := by
  change (z ∈ carried univ (n+1) ∧ bd X n z ∈ carried Kᶜ n) ↔ _
  simp only [carrier_univ, Submodule.mem_top, true_and]

/-- All relative cycles in positive degree other than three bound modulo the complement
of a nonempty closed coordinate rectangle. -/
theorem relBoundary_box {l h : Space} (hle : l ≤ h) (n : ℕ) (hn : n+1 ≠ 3) {z : Chains Space (n+1)}
    (hz : bd Space n z ∈ carried (Icc l h)ᶜ n) :
    z ∈ Lib.RelativeModTwoChains.relBoundaries (Icc l h) (n+1) := by
  have H := (unboundedBox hle).relative_exact (n+1) (by simpa using hn)
  rw [whole_domain, whole_shell, pairBounds_univ] at H
  exact H ((pairCycles_univ _ n _).mpr hz)

/-- Two relative three-chains classify all relative cycles modulo boundaries, both for a
closed rectangle and any nonempty closed rectangle it contains. -/
theorem relClasses_nested_box {l h l' h' : Space} (hl : l ≤ l') (hm : l' ≤ h') (hh : h' ≤ h) :
    ∃ R : F → Chains Space 3, ∀ K ∈ ({Icc l h, Icc l' h'} : Set (Set Space)),
      (∀ i, bd Space 2 (R i) ∈ carried Kᶜ 2) ∧
      ∀ z : Chains Space 3, bd Space 2 z ∈ carried Kᶜ 2 →
        ∃! i, z - R i ∈ Lib.RelativeModTwoChains.relBoundaries K 3 := by
  have h := hl.trans (hm.trans hh)
  obtain ⟨R, hr, hr'⟩ := (unboundedBox h).relative_nested (D := unboundedBox hm)
    ⟨fun _ => Subset.rfl, hl, hh⟩
  rw [whole_domain, whole_shell] at hr hr'
  change F → Chains Space 3 at R
  have conv (K : Set Space) (H : PairClassifies univ Kᶜ 3 R) :
      (∀ i, bd Space 2 (R i) ∈ carried Kᶜ 2) ∧ ∀ z : Chains Space 3, bd Space 2 z ∈ carried Kᶜ 2 →
        ∃! i, z-R i ∈ Lib.RelativeModTwoChains.relBoundaries K 3 := by
    refine ⟨fun i => (pairCycles_univ K 2 _).mp (H.1 i), fun z hz => ?_⟩
    rw [← pairBounds_univ]
    exact H.2 z ((pairCycles_univ K 2 z).mpr hz)
  refine ⟨R, fun K hK => ?_⟩
  rcases hK with rfl | hK
  · exact conv _ hr
  · obtain rfl := mem_singleton_iff.mp hK
    exact conv _ hr'

end
end Submission.Lib.ModTwoRectangleHomology.BoxShell
