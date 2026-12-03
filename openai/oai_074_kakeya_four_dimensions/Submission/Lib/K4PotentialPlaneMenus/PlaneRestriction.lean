/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/PlaneRestriction.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PotentialPlaneMenus.PencilPlaneNorming

namespace Submission.Lib.K4PotentialPlaneMenus

open MvPolynomial Set

noncomputable section

def affinePlaneSubstitution {σ : Type*} (x a b : σ → ℝ) (i : σ) :
    MvPolynomial (Fin 2) ℝ :=
  C (x i) + X 0 * C (a i) + X 1 * C (b i)

def affinePlaneRestriction {σ : Type*} (G : MvPolynomial σ ℝ)
    (x a b : σ → ℝ) : MvPolynomial (Fin 2) ℝ :=
  bind₁ (affinePlaneSubstitution x a b) G

theorem affinePlaneRestriction_degree {σ : Type*} (G : MvPolynomial σ ℝ)
    (x a b : σ → ℝ) :
    (affinePlaneRestriction G x a b).totalDegree ≤ G.totalDegree := by
  apply Submission.Lib.K4PotentialPlaneMenus.totalDegree_bind_affine
  intro i
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    apply max_le (by simp)
    exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)

theorem eval_affinePlaneRestriction {σ : Type*} (G : MvPolynomial σ ℝ)
    (x a b : σ → ℝ) (t y : ℝ) :
    eval ![t, y] (affinePlaneRestriction G x a b) =
      eval (fun i => x i + t * a i + y * b i) G := by
  change eval₂Hom (RingHom.id ℝ) ![t, y] (bind₁ _ G) = _
  rw [eval₂Hom_bind₁]
  apply congrArg (fun f : σ → ℝ => eval₂Hom (RingHom.id ℝ) f G)
  funext i
  simp [affinePlaneSubstitution]

/-- Actual whole-row fits through a common point, even with different own
intercepts, give a quantitative fit on the whole plane spanned by the pencil.
No coefficient-height bound enters the estimate. -/
theorem own_intercept_plane_fit (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ : Type*} (G : MvPolynomial σ ℝ),
      G.totalDegree ≤ q → ∀ (x a b : σ → ℝ)
      (v c : Fin (q + 1) → ℝ) (K E : ℝ), 1 ≤ K → 0 ≤ E →
      (∀ i, |v i| ≤ K) →
      (∀ i j, i ≠ j → K⁻¹ ≤ |v i - v j|) →
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
        |eval (fun j => x j + t * (a j + v i * b j)) G - c i| ≤ E) →
      ∀ t y : ℝ, |t| ≤ 1 → |y| ≤ 1 →
        |eval (fun i => x i + t * a i + y * b i) G - eval x G| ≤
          C * K ^ (2 * q) * E := by
  obtain ⟨C, hC, hplane⟩ := polynomial_plane_bound_of_pencil q
  refine ⟨2 * C, by positivity, ?_⟩
  intro σ G hG x a b v c K E hK hE hv hsep hfit t y ht hy
  let P := affinePlaneRestriction G x a b - MvPolynomial.C (eval x G)
  have hP : P.totalDegree ≤ q :=
    (totalDegree_sub _ _).trans
      (max_le ((affinePlaneRestriction_degree G x a b).trans hG) (by simp))
  have hPeval (s z : ℝ) : eval ![s, z] P =
      eval (fun i => x i + s * a i + z * b i) G - eval x G := by
    simp only [P, map_sub, eval_C, eval_affinePlaneRestriction]
  have hrow (i : Fin (q + 1)) (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
      |eval ![s, s * v i] P| ≤ 2 * E := by
    rw [hPeval]
    have hzero : |eval x G - c i| ≤ E := by
      simpa using hfit i 0 (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)
    have hline : |eval (fun j => x j + s * a j + (s * v i) * b j) G - c i| ≤ E := by
      convert hfit i s hs using 2
      congr 1
      apply congrArg (fun z : σ → ℝ => eval z G)
      funext j
      ring
    calc
      _ = |(eval (fun j => x j + s * a j + (s * v i) * b j) G - c i) -
          (eval x G - c i)| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  have hb := hplane P hP v K (2 * E) hK (by positivity) hv hsep hrow t y ht hy
  rw [hPeval] at hb
  nlinarith

end

end Submission.Lib.K4PotentialPlaneMenus
