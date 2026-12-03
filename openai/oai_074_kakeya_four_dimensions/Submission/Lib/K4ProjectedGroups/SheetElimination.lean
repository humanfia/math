import Mathlib

/-!
# Elimination of the hidden variable between two sheet polynomials

Along a line of the base, a hidden test of total degree at most two reads
`F(λ, W) = A(λ) + B(λ) W + C W²` with `deg A ≤ 2`, `deg B ≤ 1`, `C` constant; so does a native
signal level `G = P - c`. At a common root, `γ F - C G = N + D W = 0` with
`N = γ A - C α`, `D = γ B - C β`, and `E = A D² - B N D + C N²` vanishes. `E` has degree at
most four. For a test linear in the hidden variable (`C = 0`), `E` vanishes identically and the
linear eliminant `α B² - β A B + γ A²` (degree at most four) is used instead. This bounds how often the native signal on a hidden sheet takes one value along
a line, which is the algebraic input of the support count of a projected group
(paper Section 8.2, "the stable graph lists").

Adapted from: here:o200 (session x0701, Submission/Obl/k4_finite_projected_horizontal_candidates/SheetElimination.lean).
-/

namespace Submission.Lib.K4ProjectedGroups

open Polynomial

noncomputable section

/-- A polynomial of degree at most two in `(λ, W)`, written in the hidden variable `W`. -/
structure SheetPoly where
  A : Polynomial ℝ
  B : Polynomial ℝ
  C : ℝ
  hA : A.natDegree ≤ 2
  hB : B.natDegree ≤ 1

namespace SheetPoly

/-- Value at `(λ, W)`. -/
def val (F : SheetPoly) (l W : ℝ) : ℝ := F.A.eval l + F.B.eval l * W + F.C * W ^ 2

/-- The linear combination `γ F - C G` cancels `W²`: its constant part. -/
def elimN (F G : SheetPoly) : Polynomial ℝ := Polynomial.C G.C * F.A - Polynomial.C F.C * G.A

/-- The linear combination `γ F - C G`: its `W`-coefficient. -/
def elimD (F G : SheetPoly) : Polynomial ℝ := Polynomial.C G.C * F.B - Polynomial.C F.C * G.B

/-- The eliminant `A D² - B N D + C N²`. -/
def elimE (F G : SheetPoly) : Polynomial ℝ :=
  F.A * (elimD F G) ^ 2 - F.B * elimN F G * elimD F G + Polynomial.C F.C * (elimN F G) ^ 2

theorem natDegree_elimN_le (F G : SheetPoly) : (elimN F G).natDegree ≤ 2 := by
  unfold elimN
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact (natDegree_C_mul_le _ _).trans F.hA
  · exact (natDegree_C_mul_le _ _).trans G.hA

theorem natDegree_elimD_le (F G : SheetPoly) : (elimD F G).natDegree ≤ 1 := by
  unfold elimD
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact (natDegree_C_mul_le _ _).trans F.hB
  · exact (natDegree_C_mul_le _ _).trans G.hB

theorem natDegree_elimE_le (F G : SheetPoly) : (elimE F G).natDegree ≤ 4 := by
  have hN := natDegree_elimN_le F G
  have hD := natDegree_elimD_le F G
  unfold elimE
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      have := natDegree_pow_le (p := elimD F G) (n := 2)
      have := F.hA
      omega
    · apply natDegree_mul_le.trans
      have := natDegree_mul_le (p := F.B) (q := elimN F G)
      have := F.hB
      omega
  · apply natDegree_mul_le.trans
    have := natDegree_pow_le (p := elimN F G) (n := 2)
    have := natDegree_C F.C
    omega

/-- At a common root the combination `γ F - C G` gives `N + D W = 0`. -/
theorem elim_linear {F G : SheetPoly} {l W : ℝ} (hF : F.val l W = 0) (hG : G.val l W = 0) :
    (elimN F G).eval l + (elimD F G).eval l * W = 0 := by
  have h : G.C * F.val l W - F.C * G.val l W = 0 := by rw [hF, hG]; ring
  unfold val at h
  simp only [elimN, elimD, eval_sub, eval_mul, eval_C]
  linear_combination h

/-- At a common root the eliminant vanishes. -/
theorem elimE_eval_eq_zero {F G : SheetPoly} {l W : ℝ} (hF : F.val l W = 0)
    (hG : G.val l W = 0) : (elimE F G).eval l = 0 := by
  have hlin := elim_linear hF hG
  set n := (elimN F G).eval l
  set d := (elimD F G).eval l
  have hFv : F.A.eval l + F.B.eval l * W + F.C * W ^ 2 = 0 := hF
  have hE : (elimE F G).eval l = F.A.eval l * d ^ 2 - F.B.eval l * n * d + F.C * n ^ 2 := by
    simp only [elimE, eval_add, eval_sub, eval_mul, eval_pow, eval_C, n, d]
  rw [hE]
  have hn : n = -(d * W) := by linarith
  rw [hn]
  have : F.A.eval l * d ^ 2 - F.B.eval l * -(d * W) * d + F.C * (-(d * W)) ^ 2 =
      d ^ 2 * (F.A.eval l + F.B.eval l * W + F.C * W ^ 2) := by ring
  rw [this, hFv, mul_zero]

/-- The common roots lie among the roots of the eliminant, when it does not vanish. -/
theorem common_root_set_subset {F G : SheetPoly} :
    {l : ℝ | ∃ W, F.val l W = 0 ∧ G.val l W = 0} ⊆ {l | (elimE F G).eval l = 0} := by
  rintro l ⟨W, hF, hG⟩
  exact elimE_eval_eq_zero hF hG

/-- If the eliminant is a nonzero polynomial, the common roots are at most four. -/
theorem ncard_common_roots_le {F G : SheetPoly} (hE : elimE F G ≠ 0) :
    {l : ℝ | ∃ W, F.val l W = 0 ∧ G.val l W = 0}.Finite ∧
      {l : ℝ | ∃ W, F.val l W = 0 ∧ G.val l W = 0}.ncard ≤ 4 := by
  classical
  have hsub := common_root_set_subset (F := F) (G := G)
  have hroots : {l : ℝ | (elimE F G).eval l = 0} = ((elimE F G).roots.toFinset : Set ℝ) := by
    ext l
    simp [Multiset.mem_toFinset, mem_roots hE, IsRoot.def]
  rw [hroots] at hsub
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  calc {l : ℝ | ∃ W, F.val l W = 0 ∧ G.val l W = 0}.ncard
      ≤ ((elimE F G).roots.toFinset : Set ℝ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (elimE F G).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card (elimE F G).roots := Multiset.toFinset_card_le _
    _ ≤ (elimE F G).natDegree := card_roots' _
    _ ≤ 4 := natDegree_elimE_le F G

/-- For a test linear in the hidden variable (`C = 0`) the eliminant above vanishes
identically; use instead `G(λ, -A/B) B² = α B² - β A B + γ A²`. -/
def elimLin (F G : SheetPoly) : Polynomial ℝ :=
  G.A * F.B ^ 2 - G.B * F.A * F.B + Polynomial.C G.C * F.A ^ 2

theorem natDegree_elimLin_le (F G : SheetPoly) : (elimLin F G).natDegree ≤ 4 := by
  have hA := F.hA
  have hB := F.hB
  have hGA := G.hA
  have hGB := G.hB
  unfold elimLin
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      have := natDegree_pow_le (p := F.B) (n := 2)
      omega
    · apply natDegree_mul_le.trans
      have := natDegree_mul_le (p := G.B) (q := F.A)
      omega
  · apply natDegree_mul_le.trans
    have := natDegree_pow_le (p := F.A) (n := 2)
    have := natDegree_C G.C
    omega

/-- At a common root of a hidden-linear test, the linear eliminant vanishes. -/
theorem elimLin_eval_eq_zero {F G : SheetPoly} (hC : F.C = 0) {l W : ℝ} (hF : F.val l W = 0)
    (hG : G.val l W = 0) : (elimLin F G).eval l = 0 := by
  have hFv : F.A.eval l + F.B.eval l * W = 0 := by
    have := hF; unfold val at this; rw [hC] at this; linarith
  have hGv : G.A.eval l + G.B.eval l * W + G.C * W ^ 2 = 0 := hG
  have hA : F.A.eval l = -(F.B.eval l * W) := by linarith
  simp only [elimLin, eval_add, eval_sub, eval_mul, eval_pow, eval_C]
  rw [hA]
  have : G.A.eval l * F.B.eval l ^ 2 - G.B.eval l * -(F.B.eval l * W) * F.B.eval l +
      G.C * (-(F.B.eval l * W)) ^ 2 =
      F.B.eval l ^ 2 * (G.A.eval l + G.B.eval l * W + G.C * W ^ 2) := by ring
  rw [this, hGv, mul_zero]

/-- For a hidden-linear test, common roots lie among the roots of the linear eliminant;
at most four when it does not vanish. -/
theorem ncard_common_roots_le_of_linear {F G : SheetPoly} (hC : F.C = 0)
    (hE : elimLin F G ≠ 0) :
    {l : ℝ | ∃ W, F.val l W = 0 ∧ G.val l W = 0}.Finite ∧
      {l : ℝ | ∃ W, F.val l W = 0 ∧ G.val l W = 0}.ncard ≤ 4 := by
  classical
  have hsub : {l : ℝ | ∃ W, F.val l W = 0 ∧ G.val l W = 0} ⊆
      ((elimLin F G).roots.toFinset : Set ℝ) := by
    rintro l ⟨W, hF, hG⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hE, IsRoot.def]
    exact elimLin_eval_eq_zero hC hF hG
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  calc {l : ℝ | ∃ W, F.val l W = 0 ∧ G.val l W = 0}.ncard
      ≤ ((elimLin F G).roots.toFinset : Set ℝ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (elimLin F G).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card (elimLin F G).roots := Multiset.toFinset_card_le _
    _ ≤ (elimLin F G).natDegree := card_roots' _
    _ ≤ 4 := natDegree_elimLin_le F G

end SheetPoly

end

end Submission.Lib.K4ProjectedGroups
