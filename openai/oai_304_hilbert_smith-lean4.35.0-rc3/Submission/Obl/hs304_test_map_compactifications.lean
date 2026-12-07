import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_test_map_compactifications.Existence
import Submission.Obl.hs304_test_map_compactifications.Refine
import Submission.Obl.hs304_test_map_compactifications.Exchange
set_option linter.unusedVariables false

/-!
# `Submission.hs304_test_map_compactifications`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_test_map_compactifications`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_test_map_compactifications/`
belong to this obligation.
-/

theorem Submission.hs304_test_map_compactifications : match Submission.Lib.HS304SheafWitt.TestSpace with|T=>((∀(X Y:T) (f:C(X.top,Y.top)),∃(W:T) (a:C(X.top,W.top)) (p:C(W.top,Y.top)),Topology.IsOpenEmbedding a ∧ IsProperMap p ∧ p.comp a=f) ∧ (∀(X Y W₁ W₂:T) (a₁:C(X.top,W₁.top)) (p₁:C(W₁.top,Y.top)) (a₂:C(X.top,W₂.top)) (p₂:C(W₂.top,Y.top)),Topology.IsOpenEmbedding a₁→IsProperMap p₁→Topology.IsOpenEmbedding a₂→IsProperMap p₂→p₁.comp a₁=p₂.comp a₂→∃(W:T) (a:C(X.top,W.top)) (r:C(W.top,W₁.top)) (s:C(W.top,W₂.top)),Topology.IsOpenEmbedding a ∧ IsProperMap r ∧ IsProperMap s ∧ p₁.comp r=p₂.comp s ∧ CategoryTheory.IsPullback (TopCat.ofHom a) (TopCat.ofHom (ContinuousMap.id X.top)) (TopCat.ofHom r) (TopCat.ofHom a₁) ∧ CategoryTheory.IsPullback (TopCat.ofHom a) (TopCat.ofHom (ContinuousMap.id X.top)) (TopCat.ofHom s) (TopCat.ofHom a₂)) ∧ (∀(X Y Z:T) (p:C(X.top,Y.top)) (i:C(Y.top,Z.top)),IsProperMap p→Topology.IsOpenEmbedding i→∃(W:T) (a:C(X.top,W.top)) (q:C(W.top,Z.top)),Topology.IsOpenEmbedding a ∧ IsProperMap q ∧ CategoryTheory.IsPullback (TopCat.ofHom a) (TopCat.ofHom p) (TopCat.ofHom q) (TopCat.ofHom i))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y f
    obtain ⟨W, a, p, ha, hp, hpa, -⟩ :=
      Submission.Obl.hs304_test_map_compactifications.exists_factorization X Y f
    exact ⟨W, a, p, ha, hp, hpa⟩
  · exact Submission.Obl.hs304_test_map_compactifications.exists_refinement
  · exact Submission.Obl.hs304_test_map_compactifications.exchange_of_denseFactorizations
      Submission.Obl.hs304_test_map_compactifications.exists_factorization
