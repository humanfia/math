import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-
# `Submission.IMO2026P2.akl_pairwise_ne`

Under the position hypotheses (A, B, C non-collinear; M, N the midpoints of AB, AC;
K strictly inside triangle BMC; L strictly inside triangle BNC; K inside the angle at B
spanned by the rays BL, BA), the points A, K, L are pairwise distinct.

Strategy: the non-collinearity of A, B, C makes them affinely independent, so any affine
relation `cA • A + cB • B + cC • C = 0` with `cA + cB + cC = 0` is trivial (`affRelTrivial`).
We use it to rule out A = K and A = L (each would force a positive barycentric coordinate
to be 0), and for K ≠ L we combine the angle hypothesis with the same fact: assuming K = L
forces L onto the line AB, contradicting L's positive C-barycentric coordinate.
-/

namespace Submission.Obl.IMO2026P2__akl_pairwise_ne

open IMO2026P2

/-- Trivial affine relations among three non-collinear points are zero: if
`cA • A + cB • B + cC • C = 0` with `cA + cB + cC = 0`, then `cA = cB = cC = 0`. -/
private theorem affRelTrivial (A B C : Plane)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (cA cB cC : ℝ) (hsum : cA + cB + cC = 0)
    (hvec : cA • A + cB • B + cC • C = 0) :
    cA = 0 ∧ cB = 0 ∧ cC = 0 := by
  have hAI : AffineIndependent ℝ ![A, B, C] :=
    (affineIndependent_iff_not_collinear_set).mpr hABC
  set w : Fin 3 → ℝ := ![cA, cB, cC] with hw
  have hsumw : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 0 := by
    have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [huniv]
    simp [hw]
    linarith [hsum]
  have hvecw : (Finset.univ : Finset (Fin 3)).weightedVSub ![A, B, C] w = 0 := by
    have hbase : (Finset.univ : Finset (Fin 3)).weightedVSub ![A, B, C] w =
        (Finset.univ : Finset (Fin 3)).weightedVSubOfPoint ![A, B, C] A w :=
      Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero (Finset.univ : Finset (Fin 3)) w ![A, B, C] hsumw A
    rw [hbase, Finset.weightedVSubOfPoint_apply]
    have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [huniv]
    simp [hw]
    -- goal: cA • (A - A) + cB • (B - A) + cC • (C - A) = 0
    ext j
    simp [smul_eq_mul]
    have hvecj : cA * A.ofLp j + cB * B.ofLp j + cC * C.ofLp j = 0 := by
      have := congr_arg (fun X => X j) hvec
      simpa [smul_eq_mul] using this
    -- goal: cB * (Bj - Aj) + cC * (Cj - Aj) = 0
    have hexp : cB * (B.ofLp j - A.ofLp j) + cC * (C.ofLp j - A.ofLp j) =
        cB * B.ofLp j + cC * C.ofLp j - (cB + cC) * A.ofLp j := by ring
    rw [hexp]
    have h1 : cB * B.ofLp j + cC * C.ofLp j = -cA * A.ofLp j := by
      linarith [hvecj]
    have h2 : (cB + cC) * A.ofLp j = (-cA) * A.ofLp j := by
      have : cB + cC = -cA := by linarith [hsum]
      rw [this]
    rw [h1, h2]
    ring
  have hw0 := hAI Finset.univ w hsumw hvecw 0 (Finset.mem_univ 0)
  have hw1 := hAI Finset.univ w hsumw hvecw 1 (Finset.mem_univ 1)
  have hw2 := hAI Finset.univ w hsumw hvecw 2 (Finset.mem_univ 2)
  simpa only [hw] using ⟨hw0, hw1, hw2⟩

end Submission.Obl.IMO2026P2__akl_pairwise_ne

theorem Submission.IMO2026P2.akl_pairwise_ne : ∀ (A B C K L M N : IMO2026P2.Plane) (hABC : ¬ Collinear ℝ ({A, B, C} : Set IMO2026P2.Plane)) (hM : M = midpoint ℝ A B) (hN : N = midpoint ℝ A C) (hK : IMO2026P2.InsideTriangle B M C K) (hL : IMO2026P2.InsideTriangle B N C L) (hKangle : IMO2026P2.InsideAngle L B A K), A ≠ K ∧ A ≠ L ∧ K ≠ L := by
  intro A B C K L M N hABC hM hN hK hL hKangle
  obtain ⟨aK, bK, cK, haK, hbK, hcK, hsumK, hKexpr⟩ := hK
  obtain ⟨aL, bL, cL, haL, hbL, hcL, hsumL, hLexpr⟩ := hL
  obtain ⟨s, t, hs, ht, hKang⟩ := hKangle

  -- Midpoint expansions.
  have hMexp : M = (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B := by
    rw [hM, midpoint_eq_smul_add, smul_add]
    norm_num
  have hNexp : N = (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • C := by
    rw [hN, midpoint_eq_smul_add, smul_add]
    norm_num

  -- K and L in barycentric form on A, B, C.
  have hKexp : K = (bK / 2) • A + (aK + bK / 2) • B + cK • C := by
    rw [hKexpr, hMexp]
    ext i
    simp [smul_eq_mul]
    ring
  have hLexp : L = (bL / 2) • A + aL • B + (bL / 2 + cL) • C := by
    rw [hLexpr, hNexp]
    ext i
    simp [smul_eq_mul]
    ring

  -- A ≠ B.
  have hAneB : A ≠ B := by
    by_contra h
    have hvec : (1 : ℝ) • A + (-1 : ℝ) • B + (0 : ℝ) • C = 0 := by
      subst h
      simp
    have hsum : (1 : ℝ) + (-1 : ℝ) + (0 : ℝ) = 0 := by norm_num
    have hne := Submission.Obl.IMO2026P2__akl_pairwise_ne.affRelTrivial A B C hABC 1 (-1) 0 hsum hvec
    have h1 : (1 : ℝ) = 0 := hne.1
    linarith

  -- A ≠ K.
  have hAneK : A ≠ K := by
    by_contra h
    have hLHS : (1 - bK / 2) • A + (-(aK + bK / 2)) • B + (-cK) • C = A - K := by
      rw [hKexp]
      ext i
      simp [smul_eq_mul]
      ring
    have hvec : (1 - bK / 2) • A + (-(aK + bK / 2)) • B + (-cK) • C = 0 := by
      rw [hLHS]
      exact sub_eq_zero.mpr h
    have hsum : (1 - bK / 2) + (-(aK + bK / 2)) + (-cK) = 0 := by
      linarith [hsumK]
    have h := Submission.Obl.IMO2026P2__akl_pairwise_ne.affRelTrivial A B C hABC
        (1 - bK / 2) (-(aK + bK / 2)) (-cK) hsum hvec
    have hcK0 : cK = 0 := by
      have := h.2.2
      linarith
    linarith [hcK, hcK0]

  -- A ≠ L.
  have hAneL : A ≠ L := by
    by_contra h
    have hLHS : (1 - bL / 2) • A + (-aL) • B + (-(bL / 2 + cL)) • C = A - L := by
      rw [hLexp]
      ext i
      simp [smul_eq_mul]
      ring
    have hvec : (1 - bL / 2) • A + (-aL) • B + (-(bL / 2 + cL)) • C = 0 := by
      rw [hLHS]
      exact sub_eq_zero.mpr h
    have hsum : (1 - bL / 2) + (-aL) + (-(bL / 2 + cL)) = 0 := by
      linarith [hsumL]
    have h := Submission.Obl.IMO2026P2__akl_pairwise_ne.affRelTrivial A B C hABC
        (1 - bL / 2) (-aL) (-(bL / 2 + cL)) hsum hvec
    have haL0 : aL = 0 := by
      have := h.2.1
      linarith
    linarith [haL, haL0]

  -- K ≠ L.
  have hKneL : K ≠ L := by
    by_contra h
    -- hKang with K = L: L - B = s • (L - B) + t • (A - B).
    have hKL : L - B = s • (L - B) + t • (A - B) := by
      have := hKang
      rw [h] at this
      exact this
    have hL1 : (1 - s) • (L - B) = t • (A - B) := by
      have htmp : (L - B) - s • (L - B) = t • (A - B) := by
        have := congr_arg (fun x => x - s • (L - B)) hKL
        rw [this, add_sub_cancel_left]
      rw [sub_smul, one_smul]
      exact htmp
    by_cases h1s : s = 1
    · -- s = 1: t • (A - B) = 0, t > 0, so A = B, contradiction.
      have htA : t • (A - B) = 0 := by
        rw [h1s] at hL1
        simpa [zero_smul] using hL1.symm
      have ht0 : t ≠ 0 := ne_of_gt ht
      have hAB : A - B = 0 := by
        have hdis : t = 0 ∨ A - B = 0 := by simpa using (smul_eq_zero.mp htA)
        rcases hdis with h2 | h2
        · exfalso
          exact ht0 h2
        · exact h2
      exact hAneB (sub_eq_zero.mp hAB)
    · -- s ≠ 1: L is on the line AB, contradicting L's positive C-barycentric coordinate.
      have h1s0 : 1 - s ≠ 0 := by
        intro h
        exact h1s (sub_eq_zero.mp h).symm
      have hinv : (1 - s)⁻¹ * (1 - s) = 1 := by field_simp [h1s0]
      have hdiv : (1 - s)⁻¹ * t = t / (1 - s) := by
        rw [div_eq_mul_inv]
        ring
      have hL2 : L - B = (t / (1 - s)) • (A - B) := by
        calc L - B
            = (1 - s)⁻¹ • ((1 - s) • (L - B)) := by
              rw [smul_smul, hinv, one_smul]
            _ = (1 - s)⁻¹ • (t • (A - B)) := by rw [hL1]
            _ = ((1 - s)⁻¹ * t) • (A - B) := by rw [smul_smul]
            _ = (t / (1 - s)) • (A - B) := by rw [hdiv]
      set r : ℝ := t / (1 - s) with hr
      have hLline : L - B = r • (A - B) := by rw [hr, hL2]
      have hLexpr2 : L = r • A + (1 - r) • B := by
        calc L
            = B + (L - B) := by abel
            _ = B + r • (A - B) := by rw [hLline]
            _ = r • A + (1 - r) • B := by
              ext i
              simp [smul_eq_mul]
              ring
      -- L has two barycentric forms on A, B, C: one with 0 C-coordinate, one with
      -- C-coordinate bL/2 + cL > 0. Their difference is a trivial affine relation.
      have hLsame : r • A + (1 - r) • B = (bL / 2) • A + aL • B + (bL / 2 + cL) • C := by
        rw [← hLexpr2, hLexp]
      have hvec : (r - bL / 2) • A + ((1 - r) - aL) • B + (-(bL / 2 + cL)) • C = 0 := by
        have hdiff : (r - bL / 2) • A + ((1 - r) - aL) • B + (-(bL / 2 + cL)) • C =
            (r • A + (1 - r) • B) - ((bL / 2) • A + aL • B + (bL / 2 + cL) • C) := by
          ext i
          simp [smul_eq_mul]
          ring
        rw [hdiff, hLsame, sub_self]
      have hsum : (r - bL / 2) + ((1 - r) - aL) + (-(bL / 2 + cL)) = 0 := by
        linarith [hsumL]
      have h := Submission.Obl.IMO2026P2__akl_pairwise_ne.affRelTrivial A B C hABC
          (r - bL / 2) ((1 - r) - aL) (-(bL / 2 + cL)) hsum hvec
      have hc0 : bL / 2 + cL = 0 := by
        have := h.2.2
        linarith
      have hcpos : 0 < bL / 2 + cL := by
        have hbL2 : 0 < bL / 2 := half_pos hbL
        linarith [hcL]
      linarith [hcpos, hc0]

  exact ⟨hAneK, hAneL, hKneL⟩
