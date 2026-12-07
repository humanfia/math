import Mathlib
import ChallengeDeps
import Submission.Seed.SphereBridge

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__RicciFlow__scalar_minimum_evolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth space-time scalar has smooth fixed-time spatial slices. -/
lemma smooth_slice {T t : ℝ} {f : ℝ → M → ℝ}
    (hf : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ)
      (⊤ : ℕ∞) (fun p : ℝ × M => f p.1 p.2) (Set.Ico (0 : ℝ) T ×ˢ Set.univ))
    (ht : t ∈ Set.Ico (0 : ℝ) T) :
    ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (f t) := by
  apply contMDiffOn_univ.mp
  exact hf.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    (fun x _ => ⟨ht, Set.mem_univ x⟩)

/-- Smooth global fields realizing an orthonormal basis at just one point. -/
lemma exists_frame [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (x : M) :
    ∃ e : Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y,
      (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞)
        (fun y : M => Bundle.TotalSpace.mk' E y (e i y))) ∧
      ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0 := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hex (i : Fin (Module.finrank ℝ E)) :=
    Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (x := x) (b i)
  choose e he hval using hex
  refine ⟨e, he, fun i j => ?_⟩
  rw [hval i, hval j]
  exact b.inner_eq_ite i j

/-- The scalar trace controls the sum of squares of all matrix entries. -/
lemma trace_square_le {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℝ) :
    (2 / (n : ℝ)) * (∑ i, A i i) ^ 2 ≤ 2 * ∑ i, ∑ j, (A i j) ^ 2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcs : (∑ i, A i i) ^ 2 ≤ (n : ℝ) * ∑ i, (A i i) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => A i i)
  have hdiag : (∑ i, (A i i) ^ 2) ≤ ∑ i, ∑ j, (A i j) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum (fun j _ => sq_nonneg (A i j)) (Finset.mem_univ i)
  have hbound := hcs.trans (mul_le_mul_of_nonneg_left hdiag hn'.le)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hn').mpr
  nlinarith [hbound]

end Submission.Obl.SphereFlow__RicciFlow__scalar_minimum_evolution
