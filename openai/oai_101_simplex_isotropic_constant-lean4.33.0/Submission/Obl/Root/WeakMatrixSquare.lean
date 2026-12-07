import Submission.Obl.Root.GaussianWeakProduct
import Submission.Obl.Entropy__transport_integrated_multiplier.MatrixLp

/-! The square of a bounded weak H1 matrix field. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianH1Duality

open Submission.Obl.Entropy__transport_integrated_multiplier

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

lemma weak_gradient_sum {ι : Type*} [Fintype ι]
    {f : ι → E → ℝ} {D : ι → Fin m → E → ℝ}
    (hf : ∀ i, MemLp (f i) 2 γ) (hD : ∀ i r, MemLp (D i r) 2 γ)
    (hw : ∀ i, HasWeakGradient (f i) (D i)) :
    HasWeakGradient (fun x => ∑ i, f i x) (fun r x => ∑ i, D i r x) := by
  intro r z hz hzK
  have hzL : MemLp z 2 γ := hz.continuous.memLp_of_hasCompactSupport hzK
  have haL : MemLp (adjointTest r z) 2 γ :=
    (contDiff_adjointTest hz r).continuous.memLp_of_hasCompactSupport (hasCompactSupport_adjointTest hzK r)
  change (∫ x, (∑ i, D i r x)*z x ∂γ) = ∫ x, (∑ i, f i x)*adjointTest r z x ∂γ
  simp only [Finset.sum_mul]
  erw [integral_finsetSum _ (fun i _ => (hD i r).integrable_mul hzL),
    integral_finsetSum _ (fun i _ => (hf i).integrable_mul haL)]
  exact Finset.sum_congr rfl (fun i _ => hw i r z hz hzK)

lemma weak_gradient_matrix_square {Q : E → Mat} {K : Fin m → E → Mat}
    (hQ : EntryLp ⊤ Q γ) (hK : ∀ r, EntryLp 2 (K r) γ)
    (hw : ∀ i j, HasWeakGradient (fun x => Q x i j) (fun r x => K r x i j)) (i j : Fin m) :
    HasWeakGradient (fun x => (Q x*Q x) i j)
      (fun r x => (K r x*Q x+Q x*K r x) i j) := by
  have hp (k : Fin m) := weak_gradient_mul (hQ i k) (fun r => hK r i k) (hw i k)
    ((hQ k j).mono_exponent (p := 2) le_top) (fun r => hK r k j) (hw k j)
  have hfs (k : Fin m) : MemLp (fun x => Q x i k*Q x k j) 2 γ :=
    (hQ k j).mul ((hQ i k).mono_exponent (p := 2) le_top)
  have hds (k r : Fin m) : MemLp (fun x => K r x i k*Q x k j+Q x i k*K r x k j) 2 γ :=
    ((hQ k j).mul (hK r i k)).add ((hK r k j).mul (hQ i k))
  simpa only [Matrix.mul_apply,Matrix.add_apply,Finset.sum_add_distrib] using weak_gradient_sum hfs hds hp

end Submission.Obl.Root.GaussianH1Duality
