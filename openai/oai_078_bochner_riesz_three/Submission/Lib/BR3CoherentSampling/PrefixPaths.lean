/-
Adapted from: here:o191
Own finite coherent sampling proof, session x0712, commits c9b2f43 through
3691e05. Original file: Submission/Obl/br3_rw_lower_edge_fine_collision/PrefixPaths.lean.
Only module and namespace paths changed for this shared library.
-/
import Submission.Lib.BR3CoherentSampling.TreeSampling

namespace Submission.Lib.BR3CoherentSampling.PrefixPaths

open Finset
open Submission.Lib.BR3AffineGain.SamplingCore

variable {Y I : Type*} [DecidableEq I]

/-- The first n nodes of a nested labelled path, starting at level one. -/
def path (q : ℕ → Y → I) (n : ℕ) (y : Y) : Finset (ℕ × I) :=
  (range n).image (fun k => (k, q (k + 1) y))

theorem path_card (q : ℕ → Y → I) (n : ℕ) (y : Y) :
    (path q n y).card = n := by
  unfold path
  rw [card_image_of_injective _ (fun i j h => congrArg Prod.fst h), card_range]

theorem path_mono (q : ℕ → Y → I) {k n : ℕ} (hkn : k ≤ n) (y : Y) :
    path q k y ⊆ path q n y := image_subset_image (range_mono hkn)

theorem inter_path (q : ℕ → Y → I) (n : ℕ) (y z : Y) :
    path q n y ∩ path q n z =
      ((range n).filter (fun k => q (k + 1) y = q (k + 1) z)).image
        (fun k => (k, q (k + 1) y)) := by
  ext v
  constructor
  · intro hv
    obtain ⟨hy, hz⟩ := mem_inter.mp hv
    obtain ⟨k, hk, hkv⟩ := mem_image.mp hy
    obtain ⟨j, hj, hjv⟩ := mem_image.mp hz
    have hkj : k = j := congrArg Prod.fst (hkv.trans hjv.symm)
    subst j
    have heq : q (k + 1) y = q (k + 1) z :=
      congrArg Prod.snd (hkv.trans hjv.symm)
    exact mem_image.mpr ⟨k, mem_filter.mpr ⟨hk, heq⟩, hkv⟩
  · intro hv
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    obtain ⟨hkn, heq⟩ := mem_filter.mp hk
    exact mem_inter.mpr ⟨mem_image.mpr ⟨k, hkn, rfl⟩,
      mem_image.mpr ⟨k, hkn, by rw [heq]⟩⟩

theorem inter_path_card (q : ℕ → Y → I) (n : ℕ) (y z : Y) :
    (path q n y ∩ path q n z).card =
      ((range n).filter (fun k => q (k + 1) y = q (k + 1) z)).card := by
  rw [inter_path, card_image_of_injective _ (fun i j h => congrArg Prod.fst h)]

theorem path_eq_of_tag_eq (q : ℕ → Y → I)
    (hnest : ∀ k l, k ≤ l → ∀ y z, q l y = q l z → q k y = q k z)
    {k : ℕ} {y z : Y} (heq : q k y = q k z) :
    path q k y = path q k z := by
  unfold path
  apply image_congr
  intro j hj
  have hjk : j + 1 ≤ k := by have := mem_range.mp hj; omega
  exact congrArg (fun i => (j, i)) (hnest (j + 1) k hjk y z heq)

/-- Shared nodes of nested paths form a prefix. Positive prefix length k
is equivalent to equality of the level-k labels. -/
theorem le_inter_path_card_iff (q : ℕ → Y → I)
    (hnest : ∀ k l, k ≤ l → ∀ y z, q l y = q l z → q k y = q k z)
    {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) (y z : Y) :
    k ≤ (path q n y ∩ path q n z).card ↔ q k y = q k z := by
  rw [inter_path_card]
  constructor
  · intro hcard
    by_contra hne
    have hsub : (range n).filter (fun j => q (j + 1) y = q (j + 1) z) ⊆
        range (k - 1) := by
      intro j hj
      obtain ⟨_, heq⟩ := mem_filter.mp hj
      have hjk : j + 1 < k := by
        by_contra hh
        exact hne (hnest k (j + 1) (le_of_not_gt hh) y z heq)
      exact mem_range.mpr (by omega)
    have hh := card_le_card hsub
    rw [card_range] at hh
    omega
  · intro heq
    have hsub : range k ⊆
        (range n).filter (fun j => q (j + 1) y = q (j + 1) z) := by
      intro j hj
      have hjk := mem_range.mp hj
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      exact hnest (j + 1) k (by omega) y z heq
    simpa only [card_range] using card_le_card hsub

/-- A sample of the first k nodes retains each occupied level-k label with
exact probability p^k. An occupied sampled final label must lie in this set. -/
theorem expected_prefix_cover (U : Finset Y) (q : ℕ → Y → I)
    (hnest : ∀ k l, k ≤ l → ∀ y z, q l y = q l z → q k y = q k z)
    (G : Finset (ℕ × I)) (k : ℕ) (hG : ∀ y ∈ U, path q k y ⊆ G) (p : ℝ) :
    (∑ W ∈ G.powerset, weight G p W *
      (((U.filter (fun y => path q k y ⊆ W)).image (q k)).card : ℝ)) =
      p ^ k * (U.image (q k)).card := by
  classical
  obtain ⟨R, hRU, hRinj, hRimage⟩ :=
    exists_subset_injOn_image_eq_of_surjOn (U : Set Y) (U.image (q k))
      (by intro i hi; exact mem_image.mp hi)
  have himage (W : Finset (ℕ × I)) :
      (U.filter (fun y => path q k y ⊆ W)).image (q k) =
        (R.filter (fun y => path q k y ⊆ W)).image (q k) := by
    ext i
    constructor
    · intro hi
      obtain ⟨y, hy, hyi⟩ := mem_image.mp hi
      obtain ⟨hyU, hyW⟩ := mem_filter.mp hy
      have hiR : i ∈ R.image (q k) := by
        rw [hRimage]
        exact mem_image.mpr ⟨y, hyU, hyi⟩
      obtain ⟨z, hzR, hzi⟩ := mem_image.mp hiR
      have heq : path q k z = path q k y :=
        path_eq_of_tag_eq q hnest (hzi.trans hyi.symm)
      exact mem_image.mpr ⟨z, mem_filter.mpr ⟨hzR, heq ▸ hyW⟩, hzi⟩
    · intro hi
      obtain ⟨y, hy, hyi⟩ := mem_image.mp hi
      obtain ⟨hyR, hyW⟩ := mem_filter.mp hy
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hRU hyR, hyW⟩, hyi⟩
  have hmass (W : Finset (ℕ × I)) :
      (((U.filter (fun y => path q k y ⊆ W)).image (q k)).card : ℝ) =
        TreeSampling.mass R (fun _ => 1) (path q k) W := by
    rw [himage, card_image_of_injOn (hRinj.mono (filter_subset _ _))]
    simp only [TreeSampling.mass, one_mul, sum_boole]
  simp_rw [hmass]
  rw [TreeSampling.expected_mass_of_length G R (fun _ => 1) (path q k)
    (fun y hy => hG y (hRU hy)) k (fun y _ => path_card q k y) p]
  have hRcard : R.card = (U.image (q k)).card := by
    rw [← hRimage, card_image_of_injOn hRinj]
  simp only [sum_const, nsmul_eq_mul, mul_one, hRcard]

end Submission.Lib.BR3CoherentSampling.PrefixPaths
