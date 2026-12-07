import Submission.KlainCylinders

open LeanEval.ConvexGeometry
open scoped Classical

namespace Submission

inductive ConvexCutTree {n : ℕ} : ConvexBody (E n) → Type
  | leaf (root : ConvexBody (E n)) : ConvexCutTree root
  | split (root interface left right : ConvexBody (E n))
      (union_eq : (root : Set (E n)) = (left : Set (E n)) ∪ (right : Set (E n)))
      (inter_eq : (interface : Set (E n)) =
        (left : Set (E n)) ∩ (right : Set (E n)))
      (interface_proper : affineSpan ℝ (interface : Set (E n)) ≠ ⊤)
      (leftTree : ConvexCutTree left) (rightTree : ConvexCutTree right) :
      ConvexCutTree root

def ConvexCutTree.leaves {n : ℕ} {root : ConvexBody (E n)}
    (tree : ConvexCutTree root) : List (ConvexBody (E n)) :=
  match tree with
  | .leaf root => [root]
  | .split _ _ _ _ _ _ _ leftTree rightTree => leftTree.leaves ++ rightTree.leaves

@[simp] theorem ConvexCutTree.leaves_leaf {n : ℕ} (root : ConvexBody (E n)) :
    (ConvexCutTree.leaf root).leaves = [root] := rfl

@[simp] theorem ConvexCutTree.leaves_split {n : ℕ}
    (root interface left right : ConvexBody (E n))
    (union_eq : (root : Set (E n)) = (left : Set (E n)) ∪ (right : Set (E n)))
    (inter_eq : (interface : Set (E n)) =
      (left : Set (E n)) ∩ (right : Set (E n)))
    (interface_proper : affineSpan ℝ (interface : Set (E n)) ≠ ⊤)
    (leftTree : ConvexCutTree left) (rightTree : ConvexCutTree right) :
    (ConvexCutTree.split root interface left right union_eq inter_eq interface_proper
      leftTree rightTree).leaves = leftTree.leaves ++ rightTree.leaves := rfl

theorem ConvexCutTree.simpleValuation_eq_sum {n : ℕ} (f : valuations n)
    (hsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ))
    {root : ConvexBody (E n)} (tree : ConvexCutTree root) :
    (f : ConvexBody (E n) → ℝ) root =
      (tree.leaves.map (f : ConvexBody (E n) → ℝ)).sum := by
  induction tree with
  | leaf => simp
  | split root interface left right union_eq inter_eq interface_proper
      leftTree rightTree ihleft ihright =>
      have hadd := f.2.2.1 root interface left right union_eq inter_eq
      have hinterface : (f : ConvexBody (E n) → ℝ) interface = 0 :=
        hsimple interface interface_proper
      rw [hinterface, add_zero] at hadd
      rw [hadd, ihleft, ihright]
      simp

theorem ConvexCutTree.volume_eq_sum {n : ℕ} {root : ConvexBody (E n)}
    (tree : ConvexCutTree root) :
    Helpers.convexBodyVolume root =
      (tree.leaves.map Helpers.convexBodyVolume).sum := by
  calc
    Helpers.convexBodyVolume root =
        (volumeValuation n : ConvexBody (E n) → ℝ) root :=
      (volumeValuation_apply root).symm
    _ = (tree.leaves.map (volumeValuation n : ConvexBody (E n) → ℝ)).sum :=
      tree.simpleValuation_eq_sum (volumeValuation n) (volumeValuation_isSimple n)
    _ = (tree.leaves.map Helpers.convexBodyVolume).sum := by
      congr 1
      apply List.map_congr_left
      intro leaf _
      exact volumeValuation_apply leaf

theorem ConvexCutTree.leaf_subset {n : ℕ} {root leaf : ConvexBody (E n)}
    (tree : ConvexCutTree root) (hleaf : leaf ∈ tree.leaves) :
    (leaf : Set (E n)) ⊆ (root : Set (E n)) := by
  induction tree with
  | leaf root =>
      simp only [ConvexCutTree.leaves_leaf, List.mem_singleton] at hleaf
      subst leaf
      exact Set.Subset.rfl
  | split root interface left right union_eq inter_eq interface_proper
      leftTree rightTree ihleft ihright =>
      simp only [ConvexCutTree.leaves_split, List.mem_append] at hleaf
      rcases hleaf with hleaf | hleaf
      · intro x hx
        rw [union_eq]
        exact Set.mem_union_left _ (ihleft hleaf hx)
      · intro x hx
        rw [union_eq]
        exact Set.mem_union_right _ (ihright hleaf hx)

theorem ConvexCutTree.simpleValuation_eq_of_leafwise {n : ℕ}
    (f g : valuations n)
    (hfsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ))
    (hgsimple : IsSimpleValuation (g : ConvexBody (E n) → ℝ))
    {root : ConvexBody (E n)} (tree : ConvexCutTree root)
    (hleaves : ∀ leaf ∈ tree.leaves,
      (f : ConvexBody (E n) → ℝ) leaf = (g : ConvexBody (E n) → ℝ) leaf) :
    (f : ConvexBody (E n) → ℝ) root = (g : ConvexBody (E n) → ℝ) root := by
  rw [tree.simpleValuation_eq_sum f hfsimple, tree.simpleValuation_eq_sum g hgsimple]
  congr 1
  exact List.map_congr_left hleaves

structure TranslationEquidecomposition {n : ℕ}
    {sourceRoot targetRoot : ConvexBody (E n)}
    (sourceTree : ConvexCutTree sourceRoot) (targetTree : ConvexCutTree targetRoot) where
  pairs : List (ConvexBody (E n) × ConvexBody (E n))
  source_perm : (pairs.map Prod.fst).Perm sourceTree.leaves
  target_perm : (pairs.map Prod.snd).Perm targetTree.leaves
  translated : ∀ pair ∈ pairs, ∃ t : E n,
    (pair.2 : Set (E n)) = (fun x => x + t) '' (pair.1 : Set (E n))

theorem TranslationEquidecomposition.valuation_eq {n : ℕ}
    {sourceRoot targetRoot : ConvexBody (E n)}
    {sourceTree : ConvexCutTree sourceRoot} {targetTree : ConvexCutTree targetRoot}
    (certificate : TranslationEquidecomposition sourceTree targetTree)
    (f : valuations n)
    (hsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ)) :
    (f : ConvexBody (E n) → ℝ) sourceRoot =
      (f : ConvexBody (E n) → ℝ) targetRoot := by
  rw [sourceTree.simpleValuation_eq_sum f hsimple,
    targetTree.simpleValuation_eq_sum f hsimple]
  calc
    (sourceTree.leaves.map (f : ConvexBody (E n) → ℝ)).sum =
        ((certificate.pairs.map Prod.fst).map
          (f : ConvexBody (E n) → ℝ)).sum :=
      (certificate.source_perm.map (f : ConvexBody (E n) → ℝ)).sum_eq.symm
    _ = ((certificate.pairs.map Prod.snd).map
          (f : ConvexBody (E n) → ℝ)).sum := by
      congr 1
      simp only [List.map_map]
      apply List.map_congr_left
      intro pair hpair
      obtain ⟨t, ht⟩ := certificate.translated pair hpair
      exact f.2.2.2.2 pair.1 pair.2 t ht
    _ = (targetTree.leaves.map (f : ConvexBody (E n) → ℝ)).sum :=
      (certificate.target_perm.map (f : ConvexBody (E n) → ℝ)).sum_eq

end Submission
