import Submission.Lib.ModTwoRectangleHomology
import Submission.Lib.ModTwoCompactSupports

/-! # The local mod-two fundamental class in positive dimension -/

namespace Submission.Obl.Weinstein__evenRegularFiberOnSurfaceSquare.LocalDegree

open Set Submission.Lib.ModTwoSingularChains
open Submission.Lib.ModTwoRectangleHomology.ReducedChains Submission.Lib.ModTwoRectangleHomology.BoxShell
attribute [local instance] Submission.Lib.ModTwoRectangleHomology.ReducedChains.chainGroup
  Submission.Lib.ModTwoRectangleHomology.ReducedChains.chainModule

noncomputable section

abbrev ModelSpace (k : ℕ) := Fin (k + 1) → ℝ

variable {k : ℕ} {X : Type*} [TopologicalSpace X]

private def unboundedBox {l h : ModelSpace k} (hle : l ≤ h) : Box (Fin (k+1)) where
  window _ := univ
  isOpen_window _ := isOpen_univ
  convex_window _ := convex_univ
  lo := l
  hi := h
  le := hle
  below j := ⟨l j - 1, mem_univ _, by linarith⟩
  above j := ⟨h j + 1, mem_univ _, by linarith⟩

private theorem whole_domain {l h : ModelSpace k} (hle : l ≤ h) : (unboundedBox hle).domain = univ := by
  ext x; simp [unboundedBox, Box.domain]

private theorem whole_shell {l h : ModelSpace k} (hle : l ≤ h) : (unboundedBox hle).shell Finset.univ = (Icc l h)ᶜ := by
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

/-- All relative cycles in positive degree other than the dimension bound modulo the complement
of a nonempty closed coordinate rectangle. -/
theorem relBoundary_box {l h : ModelSpace k} (hle : l ≤ h) (n : ℕ) (hn : n+1 ≠ k+1) {z : Chains (ModelSpace k) (n+1)}
    (hz : bd (ModelSpace k) n z ∈ carried (Icc l h)ᶜ n) :
    z ∈ Lib.RelativeModTwoChains.relBoundaries (Icc l h) (n+1) := by
  have H := (unboundedBox hle).relative_exact (n+1) (by simpa using hn)
  rw [whole_domain, whole_shell, pairBounds_univ] at H
  exact H ((pairCycles_univ _ n _).mpr hz)

/-- Two top relative chains classify all relative cycles modulo boundaries, both for a
closed rectangle and any nonempty closed rectangle it contains. -/
theorem relClasses_nested_box {l h l' h' : ModelSpace k} (hl : l ≤ l') (hm : l' ≤ h') (hh : h' ≤ h) :
    ∃ R : F → Chains (ModelSpace k) (k+1), ∀ K ∈ ({Icc l h, Icc l' h'} : Set (Set (ModelSpace k))),
      (∀ i, bd (ModelSpace k) k (R i) ∈ carried Kᶜ k) ∧
      ∀ z : Chains (ModelSpace k) (k+1), bd (ModelSpace k) k z ∈ carried Kᶜ k →
        ∃! i, z - R i ∈ Lib.RelativeModTwoChains.relBoundaries K (k+1) := by
  have h := hl.trans (hm.trans hh)
  have hR := (unboundedBox h).relative_nested (D := unboundedBox hm)
    ⟨fun _ => Subset.rfl, hl, hh⟩
  rw [Fintype.card_fin] at hR
  obtain ⟨R, hr, hr'⟩ := hR
  rw [whole_domain, whole_shell] at hr hr'
  have conv (K : Set (ModelSpace k)) (H : PairClassifies univ Kᶜ (k+1) R) :
      (∀ i, bd (ModelSpace k) k (R i) ∈ carried Kᶜ k) ∧ ∀ z : Chains (ModelSpace k) (k+1), bd (ModelSpace k) k z ∈ carried Kᶜ k →
        ∃! i, z-R i ∈ Lib.RelativeModTwoChains.relBoundaries K (k+1) := by
    refine ⟨fun i => (pairCycles_univ K k _).mp (H.1 i), fun z hz => ?_⟩
    rw [← pairBounds_univ]
    exact H.2 z ((pairCycles_univ K k z).mpr hz)
  refine ⟨R, fun K hK => ?_⟩
  rcases hK with rfl | hK
  · exact conv _ hr
  · obtain rfl := mem_singleton_iff.mp hK
    exact conv _ hr'

private theorem same_class_iff_zero_restrict {K L : Set (ModelSpace k)} (hLK : L ⊆ K)
    (R : F → Chains (ModelSpace k) (k+1))
    (hR : ∀ A ∈ ({K, L} : Set (Set (ModelSpace k))), ∀ z : Chains (ModelSpace k) (k+1), bd (ModelSpace k) k z ∈ carried Aᶜ k →
      ∃! i, z-R i ∈ Lib.RelativeModTwoChains.relBoundaries A (k+1))
    {z : Chains (ModelSpace k) (k+1)} (hz : bd (ModelSpace k) k z ∈ carried Kᶜ k) :
    z ∈ Lib.RelativeModTwoChains.relBoundaries K (k+1) ↔ z ∈ Lib.RelativeModTwoChains.relBoundaries L (k+1) := by
  let B (A : Set (ModelSpace k)) := Lib.RelativeModTwoChains.relBoundaries A (k+1)
  have hm : B K ≤ B L := Lib.RelativeModTwoChains.relBoundaries_anti hLK _
  refine ⟨fun h => hm h, fun h => ?_⟩
  obtain ⟨i, hi, _⟩ := hR K (by simp) z hz
  obtain ⟨j, hj, _⟩ := hR K (by simp) 0 (by simp)
  have h₀ : R j ∈ B K := by simpa only [zero_sub, Submodule.neg_mem_iff] using hj
  obtain ⟨k, _, hu⟩ := hR L (by simp) z ((carried_mono (compl_subset_compl.mpr hLK) _) hz)
  have he : i = j := (hu i (hm hi)).trans (hu j ((B L).sub_mem h (hm h₀))).symm
  subst j
  exact (Submodule.sub_mem_iff_left (B K) h₀).mp hi

private theorem binary_classes {V : Type*} [AddCommGroup V] [Module F V] {B : Submodule F V} {P : V → Prop}
    (r : F → V) (hr : ∀ i, P (r i)) (h₀ : P 0) (hc : ∀ z, P z → ∃! i, z - r i ∈ B) :
    (∃ g, P g ∧ g ∉ B) ∧ ∀ g, P g → g ∉ B → ∀ z, P z → z ∈ B ∨ z - g ∈ B := by
  obtain ⟨i, hi, hu⟩ := hc 0 h₀
  have hi' : r i ∈ B := by simpa only [zero_sub, Submodule.neg_mem_iff] using hi
  constructor
  · have hd (a : F) : a+1 ≠ a := by simp
    refine ⟨r (i+1), hr _, fun h => hd i (hu (i+1) ?_)⟩
    simpa only [zero_sub, Submodule.neg_mem_iff] using h
  · intro g hg hn z hz
    obtain ⟨j, hj, _⟩ := hc g hg
    have hij : i ≠ j := by rintro rfl; exact hn ((Submodule.sub_mem_iff_left B hi').mp hj)
    obtain ⟨k, hk, _⟩ := hc z hz
    have two (i j k : F) : i ≠ j → k = i ∨ k = j := by decide +revert
    rcases two i j k hij with rfl | rfl
    · exact Or.inl ((Submodule.sub_mem_iff_left B hi').mp hk)
    · exact Or.inr (by simpa only [sub_sub_sub_cancel_right] using B.sub_mem hk hj)

/-- One top-dimensional chain furnishes the nonzero local class at every point of the entire closed
rectangle. Each point has exactly one other relative class, represented by zero. -/
theorem fundamental_box {l h : ModelSpace k} (hle : l ≤ h) :
    ∃ g : Chains (ModelSpace k) (k+1), bd (ModelSpace k) k g ∈ carried (Icc l h)ᶜ k ∧
      ∀ p ∈ Icc l h, g ∉ Lib.RelativeModTwoChains.relBoundaries {p} (k+1) ∧
        ∀ z : Chains (ModelSpace k) (k+1), bd (ModelSpace k) k z ∈ carried ({p} : Set (ModelSpace k))ᶜ k →
          z ∈ Lib.RelativeModTwoChains.relBoundaries {p} (k+1) ∨
          z-g ∈ Lib.RelativeModTwoChains.relBoundaries {p} (k+1) := by
  obtain ⟨R, hR⟩ := relClasses_nested_box (l := l) (h := h) le_rfl hle le_rfl
  obtain ⟨hg, _⟩ := binary_classes R (hR _ (mem_insert _ _)).1 (by simp) (hR _ (mem_insert _ _)).2
  obtain ⟨g, hbd, hn⟩ := hg
  refine ⟨g, hbd, fun p hp => ?_⟩
  have hLK : {p} ⊆ Icc l h := singleton_subset_iff.mpr hp
  obtain ⟨R', hR'⟩ := relClasses_nested_box hp.1 (le_rfl (a := p)) hp.2
  rw [Icc_self] at hR'
  have hnp : g ∉ Lib.RelativeModTwoChains.relBoundaries {p} (k+1) :=
    fun hc => hn ((same_class_iff_zero_restrict hLK R' (fun A hA => (hR' A hA).2) hbd).mpr hc)
  have hpoint := hR' {p} (by simp)
  exact ⟨hnp, (binary_classes R' hpoint.1 (by simp) hpoint.2).2 g
    (carried_mono (compl_subset_compl.mpr hLK) _ hbd) hnp⟩

/-- The vanishing statement includes empty coordinate rectangles. -/
theorem vanishes_above (l h : ModelSpace k) {n : ℕ} (hn : k+1 ≤ n) {z : Chains (ModelSpace k) (n+1)}
    (hz : bd (ModelSpace k) n z ∈ carried (Icc l h)ᶜ n) :
    z ∈ Lib.RelativeModTwoChains.relBoundaries (Icc l h) (n+1) := by
  by_cases hle : l ≤ h
  · exact relBoundary_box hle n (by omega) hz
  · rw [Icc_eq_empty hle, Lib.RelativeModTwoChains.relBoundaries, compl_empty]
    apply (le_sup_right : carried (univ : Set (ModelSpace k)) (n+1) ≤ _)
    rw [carrier_univ]
    trivial


end
end Submission.Obl.Weinstein__evenRegularFiberOnSurfaceSquare.LocalDegree
