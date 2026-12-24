module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Defs

@[expose] public section


open CategoryTheory SimplexCategory

namespace SimplexCategory

lemma δ_zero_mkOfLe {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) :
    δ 0 ≫ mkOfLe i j h = (mk 0).const (mk n) j := by
  ext x; fin_cases x; rfl

lemma δ_one_mkOfLe {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) :
    δ 1 ≫ mkOfLe i j h = (mk 0).const (mk n) i := by
  ext x; fin_cases x; rfl

end SimplexCategory
