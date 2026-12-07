import Mathlib
import ChallengeDeps

open LeanEval.KnotTheory Set Function

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- The value on each point of a set is given by one of finitely many affine maps. -/
def AffineFormulasOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : R3 → E) (S : Set R3) : Prop :=
  ∃ F : Finset (R3 →ᵃ[ℝ] E), ∀ x ∈ S, ∃ A ∈ F, f x = A x

namespace AffineFormulasOn

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S T : Set R3}

protected theorem single (A : R3 →ᵃ[ℝ] E) (S : Set R3) : AffineFormulasOn A S :=
  ⟨{A},fun _ _ => ⟨A,Finset.mem_singleton_self _,rfl⟩⟩

protected theorem comp {f : R3 → E} {g : R3 → R3} (hf : AffineFormulasOn f T)
    (hg : AffineFormulasOn g S) (hm : MapsTo g S T) : AffineFormulasOn (f ∘ g) S := by
  classical
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG⟩ := hg
  refine ⟨(F ×ˢ G).image (fun p => p.1.comp p.2),fun x hx => ?_⟩
  obtain ⟨A,hA,ha⟩ := hF _ (hm hx)
  obtain ⟨B,hB,hb⟩ := hG _ hx
  exact ⟨_,Finset.mem_image_of_mem _ (Finset.mk_mem_product hA hB),ha.trans (congrArg A hb)⟩

protected theorem add {f g : R3 → E} (hf : AffineFormulasOn f S) (hg : AffineFormulasOn g S) :
    AffineFormulasOn (fun x => f x + g x) S := by
  classical
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG⟩ := hg
  refine ⟨(F ×ˢ G).image (fun p => p.1+p.2),fun x hx => ?_⟩
  obtain ⟨A,hA,ha⟩ := hF _ hx
  obtain ⟨B,hB,hb⟩ := hG _ hx
  exact ⟨_,Finset.mem_image_of_mem _ (Finset.mk_mem_product hA hB),congrArg₂ (· + ·) ha hb⟩

protected theorem smul {f : R3 → E} (hf : AffineFormulasOn f S) (r : ℝ) :
    AffineFormulasOn (fun x => r • f x) S := by
  classical
  obtain ⟨F,hF⟩ := hf
  refine ⟨F.image (r • ·),fun x hx => ?_⟩
  obtain ⟨A,hA,ha⟩ := hF _ hx
  exact ⟨_,Finset.mem_image_of_mem _ hA,congrArg (r • ·) ha⟩

protected theorem sub {f g : R3 → E} (hf : AffineFormulasOn f S) (hg : AffineFormulasOn g S) :
    AffineFormulasOn (fun x => f x - g x) S := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hf.add (hg.smul (-1))

protected theorem vector {g : Fin 3 → R3 → ℝ} (h : ∀ i, AffineFormulasOn (g i) S) :
    AffineFormulasOn (fun x => WithLp.toLp 2 (fun i => g i x) : R3 → R3) S := by
  classical
  choose F hF using h
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearEquiv.toLinearMap.toAffineMap
  let A (u : (i : Fin 3) → F i) := e.comp (AffineMap.pi (fun i => (u i).val))
  refine ⟨Finset.univ.image A,fun x hx => ?_⟩
  choose B hB he using fun i => hF i x hx
  let b (i : Fin 3) : F i := ⟨B i,hB i⟩
  exact ⟨A b,Finset.mem_image_of_mem _ (Finset.mem_univ _),PiLp.ext (he ·)⟩

end AffineFormulasOn

/-- The sum of the absolute coordinates is a polyhedral norm on three-space. -/
private def polyNorm (x : R3) := ∑ i : Fin 3, |x i|

theorem norm_le_sum_coordinates (x : R3) : ‖x‖ ≤ ∑ i : Fin 3, |x i| := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have he : ∑ i, (x i) • b i = x := b.sum_repr x
  calc
    ‖x‖ = ‖∑ i, (x i) • b i‖ := congrArg norm he.symm
    _ ≤ _ := (norm_sum_le _ _).trans_eq (by simp [norm_smul,b.orthonormal.norm_eq_one,Real.norm_eq_abs])

private theorem polyNorm_lipschitz : LipschitzWith 3 polyNorm := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  have h (i : Fin 3) : |x i| ≤ |y i| + dist x y := by
    have hh : |x i-y i| ≤ dist x y := PiLp.norm_apply_le (x-y) i
    linarith [abs_abs_sub_abs_le_abs_sub (x i) (y i),le_abs_self (|x i| - |y i|)]
  calc
    polyNorm x ≤ ∑ i : Fin 3, (|y i| + dist x y) := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp [polyNorm,Finset.sum_add_distrib]

private theorem polyNorm_formulas : AffineFormulasOn polyNorm univ := by
  classical
  let A (i : Fin 3) := (EuclideanSpace.proj i (𝕜 := ℝ)).toLinearMap.toAffineMap
  let F (s : Fin 3 → Bool) : R3 →ᵃ[ℝ] ℝ := ∑ i, if s i then A i else -A i
  refine ⟨Finset.univ.image F,fun x _ => ?_⟩
  let s (i : Fin 3) : Bool := decide (0 ≤ x i)
  refine ⟨_,Finset.mem_image_of_mem F (Finset.mem_univ s),?_⟩
  have hs (i : Fin 3) : |x i| = (if s i then A i else -A i) x := by
    by_cases hi : 0 ≤ x i
    · simp [s,hi,abs_of_nonneg hi,A]
    · simp [s,hi,abs_of_neg (lt_of_not_ge hi),A]
  simp only [F,polyNorm,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
    hs]
  rfl

/-- A finite polyhedral norm, dominating the Euclidean norm and with a
fixed global Lipschitz constant. -/
theorem exists_polyhedral_norm : ∃ N : R3 → ℝ, N 0 = 0 ∧ (∀ x, ‖x‖ ≤ N x) ∧
    LipschitzWith 3 N ∧ AffineFormulasOn N univ :=
  ⟨polyNorm,by simp [polyNorm],norm_le_sum_coordinates,polyNorm_lipschitz,polyNorm_formulas⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
