import Submission.Obl.k4_bounded_sign_choice
import Submission.Obl.k4_sign_graph_generic_c1
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.SignGraphFibers
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.NullLineSlice

/-!
Bounded-complexity scalar choice on a plane, with a full-measure open C1
domain. This follows from the accepted three-dimensional choice and C1
theorems by extruding the first coordinate and taking one full-measure
dummy-coordinate slice. No one-dimensional regularity oracle is added.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set MvPolynomial

noncomputable section

def planeSignRelation {m : ℕ} (P : Fin m → MvPolynomial (Fin 3) ℝ)
    (B : Set (Fin m → SignType)) (x w : ℝ) : Prop :=
  (fun i => SignType.sign (eval ![x, w, 0] (P i))) ∈ B

def planeChoiceSubst : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ :=
  ![X (Sum.inl 0), X (Sum.inr 0), 0]

def planeChoiceLift (P : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial (Fin 3 ⊕ Fin 3) ℝ := eval₂ C planeChoiceSubst P

theorem eval_planeChoiceLift (P : MvPolynomial (Fin 3) ℝ) (s y : ThreeSpace) :
    eval (Sum.elim (fun i => s i) (fun i => y i)) (planeChoiceLift P) =
      eval ![s 0, y 0, 0] P := by
  rw [planeChoiceLift, eval_eval₂,
    show (eval (Sum.elim (fun i => s i) (fun i => y i))).comp C = RingHom.id ℝ by
      ext r
      simp,
    eval₂_id]
  apply congrArg (fun a : Fin 3 → ℝ => eval a P)
  funext i
  fin_cases i <;> simp [planeChoiceSubst]

theorem planeChoiceLift_degree (P : MvPolynomial (Fin 3) ℝ) :
    (planeChoiceLift P).totalDegree ≤ P.totalDegree := by
  apply Submission.Obl.k4_bounded_sign_choice.totalDegree_eval₂_le
  intro i
  fin_cases i <;> simp [planeChoiceSubst]

def planeGraphSubst (v : Fin 2 → ℝ) :
    Fin 3 ⊕ Fin 3 → MvPolynomial (Fin 3) ℝ :=
  Sum.elim ![X 0, C (v 0), C (v 1)] ![X 1, X 2, 0]

def planeGraphSlice (v : Fin 2 → ℝ) (G : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) :
    MvPolynomial (Fin 3) ℝ := eval₂ C (planeGraphSubst v) G

theorem eval_planeGraphSlice (v : Fin 2 → ℝ)
    (G : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) (z : ThreeSpace) :
    eval (fun i => z i) (planeGraphSlice v G) =
      eval (Sum.elim (fun i => lineBase v (z 0) i)
        (fun i : Fin 3 => (![z 1, z 2, 0] : Fin 3 → ℝ) i)) G := by
  rw [planeGraphSlice, eval_eval₂,
    show (eval (fun i => z i)).comp C = RingHom.id ℝ by ext r; simp,
    eval₂_id]
  apply congrArg (fun a : Fin 3 ⊕ Fin 3 → ℝ => eval a G)
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [planeGraphSubst, lineBase] <;> rfl

theorem planeGraphSlice_degree (v : Fin 2 → ℝ)
    (G : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) :
    (planeGraphSlice v G).totalDegree ≤ G.totalDegree := by
  apply Submission.Obl.k4_bounded_sign_choice.totalDegree_eval₂_le
  rintro (i | i) <;> fin_cases i <;> simp [planeGraphSubst]

def planeDummyTest : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ :=
  X (Sum.inr 1) ^ 2 + X (Sum.inr 2) ^ 2

/-- A scalar selector for an ACTUAL planar sign region. Its graph complexity
is uniform, it obeys the input relation everywhere on the projection, and it
is C1 on an open subset whose complement in the projection is null. -/
theorem bounded_plane_sign_choice (m d : ℕ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (P : Fin m → MvPolynomial (Fin 3) ℝ) (B : Set (Fin m → SignType)),
      (∀ i, (P i).totalDegree ≤ d) →
      ∃ (ψ : ℝ → ℝ) (U : Set ℝ) (G : Fin C → MvPolynomial (Fin 3) ℝ)
        (A : Set (Fin C → SignType)),
      (∀ i, (G i).totalDegree ≤ C) ∧ IsOpen U ∧
      U ⊆ {x | ∃ w, planeSignRelation P B x w} ∧
      volume ({x | ∃ w, planeSignRelation P B x w} \ U) = 0 ∧
      (∀ x ∈ U, ContDiffAt ℝ 1 ψ x) ∧
      (∀ x, (∃ w, planeSignRelation P B x w) → planeSignRelation P B x (ψ x)) ∧
      ∀ z : ThreeSpace,
        (fun i => SignType.sign (eval (fun j => z j) (G i))) ∈ A ↔
          z 2 = 0 ∧ (∃ w, planeSignRelation P B (z 0) w) ∧ z 1 = ψ (z 0) := by
  classical
  obtain ⟨C, hC, hchoice⟩ := Submission.k4_bounded_sign_choice (m + 1) (max d 2)
  refine ⟨C, hC, ?_⟩
  intro P B hP
  let tests : Fin (m + 1) → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ :=
    Fin.lastCases planeDummyTest (fun i => planeChoiceLift (P i))
  let signs : Set (Fin (m + 1) → SignType) :=
    {σ | (fun i : Fin m => σ i.castSucc) ∈ B ∧ σ (Fin.last m) = 0}
  have htests (i : Fin (m + 1)) : (tests i).totalDegree ≤ max d 2 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [tests, Fin.lastCases_last, planeDummyTest]
      apply (totalDegree_add _ _).trans
      apply max_le
      all_goals exact ((totalDegree_pow _ _).trans (by simp)).trans (le_max_right d 2)
    · simp only [tests, Fin.lastCases_castSucc]
      exact (planeChoiceLift_degree _).trans ((hP j).trans (le_max_left d 2))
  have hrel (s y : ThreeSpace) :
      (fun i => SignType.sign
        (eval (Sum.elim (fun j => s j) (fun j => y j)) (tests i))) ∈ signs ↔
        planeSignRelation P B (s 0) (y 0) ∧ y 1 = 0 ∧ y 2 = 0 := by
    change ((fun i : Fin m => SignType.sign
      (eval (Sum.elim (fun j => s j) (fun j => y j)) (tests i.castSucc))) ∈ B ∧
      SignType.sign (eval (Sum.elim (fun j => s j) (fun j => y j))
        (tests (Fin.last m))) = 0) ↔ _
    simp only [tests, Fin.lastCases_castSucc, Fin.lastCases_last, eval_planeChoiceLift,
      planeDummyTest, eval_add, eval_pow, eval_X, Sum.elim_inr, sign_eq_zero_iff]
    change (planeSignRelation P B (s 0) (y 0) ∧ (y 1) ^ 2 + (y 2) ^ 2 = 0) ↔ _
    constructor
    · rintro ⟨h, hz⟩
      exact ⟨h, by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)],
        by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]⟩
    · rintro ⟨h, h1, h2⟩
      exact ⟨h, by rw [h1, h2]; norm_num⟩
  let domain : Set ℝ := {x | ∃ w, planeSignRelation P B x w}
  let Sigma : Set ThreeSpace := {s | s 0 ∈ domain}
  have hex (s : ThreeSpace) :
      (∃ y : ThreeSpace, (fun i => SignType.sign
        (eval (Sum.elim (fun j => s j) (fun j => y j)) (tests i))) ∈ signs) ↔ s ∈ Sigma := by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y 0, ((hrel s y).mp hy).1⟩
    · rintro ⟨w, hw⟩
      exact ⟨WithLp.toLp 2 ![w, 0, 0], (hrel _ _).mpr ⟨hw, rfl, rfl⟩⟩
  obtain ⟨b, g, A, hgdeg, hg0, hb⟩ := hchoice tests signs htests
  have hg (s y : ThreeSpace) :
      (fun i => SignType.sign (eval (Sum.elim (fun j => s j) (fun j => y j)) (g i))) ∈ A ↔
        s ∈ Sigma ∧ b s = y := by rw [hg0, hex]
  have hbinfo (s : ThreeSpace) (hs : s ∈ Sigma) :
      planeSignRelation P B (s 0) ((b s) 0) ∧ (b s) 1 = 0 ∧ (b s) 2 = 0 :=
    (hrel s (b s)).mp (hb s ((hex s).mpr hs))
  obtain ⟨V, hV, hbV, hVS, hnull⟩ :=
    Submission.k4_sign_graph_generic_c1 C g A Sigma b hg
  obtain ⟨v, hU, hsub, hnullU⟩ := exists_full_open_line_slice domain V hV hVS hnull
  let ψ : ℝ → ℝ := fun x => b (lineBase v x) 0
  let U : Set ℝ := lineBase v ⁻¹' V
  refine ⟨ψ, U, fun i => planeGraphSlice v (g i), A,
    fun i => (planeGraphSlice_degree _ _).trans (hgdeg i), hU, hsub, hnullU, ?_, ?_, ?_⟩
  · intro x hx
    have hc : ContDiffAt ℝ 1 (fun x => b (lineBase v x)) x :=
      (hbV.contDiffAt (hV.mem_nhds hx)).comp x (contDiff_lineBase v 1).contDiffAt
    exact (EuclideanSpace.proj 0).contDiff.contDiffAt.comp x hc
  · intro x hx
    exact (hbinfo (lineBase v x) hx).1
  · intro z
    simp only [eval_planeGraphSlice]
    rw [hg (lineBase v (z 0)) (WithLp.toLp 2 ![z 1, z 2, 0])]
    constructor
    · rintro ⟨hzD, hbz⟩
      have hbi := hbinfo _ hzD
      have h1 := congrArg (fun y : ThreeSpace => y 1) hbz
      have h0 := congrArg (fun y : ThreeSpace => y 0) hbz
      exact ⟨h1.symm.trans hbi.2.1, hzD, h0.symm⟩
    · rintro ⟨hz2, hzD, hz1⟩
      refine ⟨hzD, ?_⟩
      have hbi := hbinfo (lineBase v (z 0)) hzD
      ext i
      fin_cases i
      · exact hz1.symm
      · exact hbi.2.1.trans hz2.symm
      · exact hbi.2.2

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
