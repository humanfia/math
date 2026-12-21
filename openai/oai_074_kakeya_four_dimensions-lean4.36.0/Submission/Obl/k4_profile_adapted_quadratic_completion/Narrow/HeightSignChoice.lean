import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ParametricCurveFibers
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.NullLineSlice
import Submission.Obl.k4_bounded_sign_choice
import Submission.Obl.k4_sign_graph_generic_c1
import Submission.Obl.k4_clean_cover_graph_atlas.Tests

/-!
Reverse selection by an ACTUAL polynomial height. The parameter is then
eliminated from the selector graph by substituting that height, giving a
bounded sign description of the curve in the ORIGINAL three coordinates.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set MvPolynomial

noncomputable section

def heightGraphSubst (v : Fin 2 → ℝ) (F : MvPolynomial (Fin 3) ℝ) :
    Fin 3 ⊕ Fin 3 → MvPolynomial (Fin 3) ℝ :=
  Sum.elim ![F, C (v 0), C (v 1)] X

def heightGraphImage (v : Fin 2 → ℝ) (F : MvPolynomial (Fin 3) ℝ)
    (G : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  eval₂ C (heightGraphSubst v F) G

theorem heightGraphImage_degree (v : Fin 2 → ℝ) (F : MvPolynomial (Fin 3) ℝ)
    {D : ℕ} (hF : F.totalDegree ≤ D) (G : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) :
    (heightGraphImage v F G).totalDegree ≤ max D 1 * G.totalDegree := by
  apply Submission.Obl.k4_clean_cover_graph_atlas.totalDegree_eval₂C_le
  rintro (i | i)
  · fin_cases i
    · exact hF.trans (le_max_left _ _)
    · simp [heightGraphSubst]
    · simp [heightGraphSubst]
  · simp only [heightGraphSubst, Sum.elim_inr, totalDegree_X]
    exact le_max_right _ _

theorem eval_heightGraphImage (v : Fin 2 → ℝ) (F : MvPolynomial (Fin 3) ℝ)
    (G : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) (z : ThreeSpace) :
    eval (fun i => z i) (heightGraphImage v F G) =
      eval (Sum.elim (fun i => lineBase v (eval (fun j => z j) F) i) (fun i => z i)) G := by
  rw [heightGraphImage, eval_eval₂,
    show (eval (fun i => z i)).comp C = RingHom.id ℝ by ext r; simp,
    eval₂_id]
  apply congrArg (fun a : Fin 3 ⊕ Fin 3 → ℝ => eval a G)
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [heightGraphSubst, lineBase] <;> rfl
  · simp [heightGraphSubst]

/-- A C1 selector on a full-measure open subset of the ACTUAL height image,
with a uniform sign description of its image in R3. Its inverse parameter is
the original polynomial height itself. -/
theorem bounded_height_sign_choice (m d D : ℕ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (P : Fin m → MvPolynomial (Fin 3) ℝ) (B : Set (Fin m → SignType))
        (F : MvPolynomial (Fin 3) ℝ),
      (∀ i, (P i).totalDegree ≤ d) → F.totalDegree ≤ D →
      ∃ (ψ : ℝ → ThreeSpace) (U : Set ℝ) (G : Fin C → MvPolynomial (Fin 3) ℝ)
        (A : Set (Fin C → SignType)),
      let domain := {x : ℝ | ∃ z : ThreeSpace,
        (fun i => SignType.sign (eval (fun j => z j) (P i))) ∈ B ∧ eval (fun j => z j) F = x}
      (∀ i, (G i).totalDegree ≤ max D 1 * C) ∧ IsOpen U ∧ U ⊆ domain ∧
      volume (domain \ U) = 0 ∧ (∀ x ∈ U, ContDiffAt ℝ 1 ψ x) ∧
      (∀ x ∈ domain, curveHeight F ψ x = x) ∧
      (∀ x ∈ domain, (fun i => SignType.sign (eval (fun j => ψ x j) (P i))) ∈ B) ∧
      ∀ z : ThreeSpace,
        (fun i => SignType.sign (eval (fun j => z j) (G i))) ∈ A ↔
          eval (fun j => z j) F ∈ domain ∧ ψ (eval (fun j => z j) F) = z := by
  classical
  obtain ⟨C, hC, hchoice⟩ := Submission.k4_bounded_sign_choice (m + 1) (max d (max D 1))
  refine ⟨C, hC, ?_⟩
  intro P B F hP hF
  let tests : Fin (m + 1) → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ :=
    Fin.lastCases (rename Sum.inr F - X (Sum.inl 0)) (fun i => rename Sum.inr (P i))
  let signs : Set (Fin (m + 1) → SignType) :=
    {σ | (fun i : Fin m => σ i.castSucc) ∈ B ∧ σ (Fin.last m) = 0}
  have htests (i : Fin (m + 1)) : (tests i).totalDegree ≤ max d (max D 1) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [tests, Fin.lastCases_last]
      apply (totalDegree_sub _ _).trans
      exact max_le ((totalDegree_rename_le _ _).trans
        (hF.trans ((le_max_left D 1).trans (le_max_right _ _))))
        (by simpa using (le_max_right D 1).trans (le_max_right d (max D 1)))
    · simp only [tests, Fin.lastCases_castSucc]
      exact (totalDegree_rename_le _ _).trans ((hP j).trans (le_max_left _ _))
  have heval (Q : MvPolynomial (Fin 3) ℝ) (s y : ThreeSpace) :
      eval (Sum.elim (fun j => s j) (fun j => y j)) (rename Sum.inr Q) =
        eval (fun j => y j) Q := by
    rw [eval_rename]
    rfl
  have hrel (s y : ThreeSpace) :
      (fun i => SignType.sign
        (eval (Sum.elim (fun j => s j) (fun j => y j)) (tests i))) ∈ signs ↔
        (fun i => SignType.sign (eval (fun j => y j) (P i))) ∈ B ∧
          eval (fun j => y j) F = s 0 := by
    change ((fun i : Fin m => SignType.sign
      (eval (Sum.elim (fun j => s j) (fun j => y j)) (tests i.castSucc))) ∈ B ∧
      SignType.sign (eval (Sum.elim (fun j => s j) (fun j => y j))
        (tests (Fin.last m))) = 0) ↔ _
    simp only [tests, Fin.lastCases_castSucc, Fin.lastCases_last, heval,
      eval_sub, eval_X, Sum.elim_inl, sign_eq_zero_iff, sub_eq_zero]
  let domain : Set ℝ := {x | ∃ z : ThreeSpace,
    (fun i => SignType.sign (eval (fun j => z j) (P i))) ∈ B ∧ eval (fun j => z j) F = x}
  let Sigma : Set ThreeSpace := {s | s 0 ∈ domain}
  have hex (s : ThreeSpace) :
      (∃ y : ThreeSpace, (fun i => SignType.sign
        (eval (Sum.elim (fun j => s j) (fun j => y j)) (tests i))) ∈ signs) ↔ s ∈ Sigma := by
    exact exists_congr fun y => hrel s y
  obtain ⟨b, g, A, hgdeg, hg0, hb⟩ := hchoice tests signs htests
  have hg (s y : ThreeSpace) :
      (fun i => SignType.sign (eval (Sum.elim (fun j => s j) (fun j => y j)) (g i))) ∈ A ↔
        s ∈ Sigma ∧ b s = y := by rw [hg0, hex]
  have hbinfo (s : ThreeSpace) (hs : s ∈ Sigma) :
      (fun i => SignType.sign (eval (fun j => b s j) (P i))) ∈ B ∧
        eval (fun j => b s j) F = s 0 :=
    (hrel s (b s)).mp (hb s ((hex s).mpr hs))
  obtain ⟨V, hV, hbV, hVS, hnull⟩ :=
    Submission.k4_sign_graph_generic_c1 C g A Sigma b hg
  obtain ⟨v, hU, hsub, hnullU⟩ := exists_full_open_line_slice domain V hV hVS hnull
  let ψ : ℝ → ThreeSpace := fun x => b (lineBase v x)
  let U : Set ℝ := lineBase v ⁻¹' V
  refine ⟨ψ, U, fun i => heightGraphImage v F (g i), A,
    fun i => (heightGraphImage_degree _ _ hF _).trans (Nat.mul_le_mul_left _ (hgdeg i)),
    hU, hsub, hnullU, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hbV.contDiffAt (hV.mem_nhds hx)).comp x (contDiff_lineBase v 1).contDiffAt
  · intro x hx
    exact (hbinfo (lineBase v x) hx).2
  · intro x hx
    exact (hbinfo (lineBase v x) hx).1
  · intro z
    simp only [eval_heightGraphImage]
    exact hg (lineBase v (eval (fun j => z j) F)) z

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
