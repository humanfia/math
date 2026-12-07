import Submission.Obl.Root.GaussianWeakCurl

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianH1Duality

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

lemma weak_gradient_unique {f g : E → ℝ} {D G : Fin m → E → ℝ}
    (hfg : f =ᵐ[γ] g) (hf : HasWeakGradient f D) (hg : HasWeakGradient g G)
    (hD : ∀ r, MemLp (D r) 2 γ) (hG : ∀ r, MemLp (G r) 2 γ) (r : Fin m) :
    D r =ᵐ[γ] G r := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((hD r).integrable (by norm_num)).locallyIntegrable
    ((hG r).integrable (by norm_num)).locallyIntegrable
  intro z hz hzc
  simp only [smul_eq_mul,mul_comm (z _)]
  rw [hf r z hz hzc,hg r z hz hzc]
  apply integral_congr_ae
  filter_upwards [hfg] with x hx
  rw [hx]

lemma weak_second_derivative_symmetry {f : E → ℝ} {D : Fin m → E → ℝ}
    {H : Fin m → Fin m → E → ℝ}
    (hf : HasWeakGradient f D)
    (hD : ∀ i, HasWeakGradient (D i) (fun r => H r i))
    (hH : ∀ r i, MemLp (H r i) 2 γ) (a b : Fin m) :
    H a b =ᵐ[γ] H b a := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((hH a b).integrable (by norm_num)).locallyIntegrable
    ((hH b a).integrable (by norm_num)).locallyIntegrable
  intro z hz hzc
  simp only [smul_eq_mul,mul_comm (z _)]
  rw [hD b a z hz hzc,hD a b z hz hzc]
  exact weak_gradient_curl hf b a hz hzc

/-- Third weak derivatives of a convex-gradient transport have the same full
index symmetry used in the pointwise spectral surplus calculation. -/
theorem weak_hessian_symmetries {F : E → E} {J : E → Mat} {H : Fin m → E → Mat}
    (hJs : ∀ᵐ x ∂γ, (J x).IsHermitian)
    (hF : ∀ i, HasWeakGradient (fun x => F x i) (fun r x => J x i r))
    (hJ : ∀ i j, HasWeakGradient (fun x => J x i j) (fun r x => H r x i j))
    (hH : ∀ r i j, MemLp (fun x => H r x i j) 2 γ) :
    ∀ᵐ x ∂γ,
      (∀ r i j, H r x i j = H r x j i) ∧
      (∀ r i j, H r x i j = H i x r j) := by
  have hs1 (r i j : Fin m) : (fun x => H r x i j) =ᵐ[γ] (fun x => H r x j i) := by
    apply weak_gradient_unique _ (hJ i j) (hJ j i) (fun r => hH r i j) (fun r => hH r j i) r
    filter_upwards [hJs] with x hx
    simpa using hx.apply j i
  have hs2 (r i j : Fin m) : (fun x => H r x i j) =ᵐ[γ] (fun x => H j x i r) :=
    weak_second_derivative_symmetry (hF i) (fun k => hJ i k) (fun r k => hH r i k) r j
  have he1 : ∀ᵐ x ∂γ, ∀ r i j, H r x i j = H r x j i :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hs1 r i j
  have he2 : ∀ᵐ x ∂γ, ∀ r i j, H r x i j = H j x i r :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hs2 r i j
  filter_upwards [he1,he2] with x hx1 hx2
  exact ⟨hx1,fun r i j => (hx2 r i j).trans ((hx1 j i r).trans (hx2 j r i))⟩

end Submission.Obl.Root.GaussianH1Duality
