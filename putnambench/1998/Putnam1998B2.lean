import Mathlib

open Set

noncomputable abbrev putnam_1998_b2_solution : ℝ → ℝ → ℝ :=
  fun a b => if a > b then Real.sqrt (2 * a^2 + 2 * b^2) else 0

private lemma putnam_1998_b2_lower (a b c x : ℝ) :
    Real.sqrt ((a - c)^2 + (b - 0)^2) +
        Real.sqrt ((c - x)^2 + (0 - x)^2) +
        Real.sqrt ((a - x)^2 + (b - x)^2) ≥
      Real.sqrt (2 * a^2 + 2 * b^2) := by
  let z1 : ℂ := ((c - a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I
  let z2 : ℂ := ((x - c : ℝ) : ℂ) + ((x : ℝ) : ℂ) * Complex.I
  let z3 : ℂ := ((b - x : ℝ) : ℂ) + ((a - x : ℝ) : ℂ) * Complex.I
  let z0 : ℂ := ((b - a : ℝ) : ℂ) + ((a + b : ℝ) : ℂ) * Complex.I
  have htri : ‖z1 + z2 + z3‖ ≤ ‖z1‖ + ‖z2‖ + ‖z3‖ := by
    calc
      ‖z1 + z2 + z3‖ = ‖(z1 + z2) + z3‖ := by ring_nf
      _ ≤ ‖z1 + z2‖ + ‖z3‖ := norm_add_le _ _
      _ ≤ (‖z1‖ + ‖z2‖) + ‖z3‖ := by
        simpa [add_comm, add_left_comm, add_assoc] using
          add_le_add_right (norm_add_le (z1 : ℂ) z2) ‖z3‖
      _ = ‖z1‖ + ‖z2‖ + ‖z3‖ := by ring
  have hsum : z1 + z2 + z3 = z0 := by
    apply Complex.ext <;> dsimp [z0, z1, z2, z3] <;> ring_nf
  have hz0 : ‖z0‖ = Real.sqrt (2 * a^2 + 2 * b^2) := by
    dsimp [z0]
    rw [Complex.norm_add_mul_I]
    congr 1
    ring
  have hz1 : ‖z1‖ = Real.sqrt ((a - c)^2 + (b - 0)^2) := by
    dsimp [z1]
    rw [Complex.norm_add_mul_I]
    congr 1
    ring
  have hz2 : ‖z2‖ = Real.sqrt ((c - x)^2 + (0 - x)^2) := by
    dsimp [z2]
    rw [Complex.norm_add_mul_I]
    congr 1
    ring
  have hz3 : ‖z3‖ = Real.sqrt ((a - x)^2 + (b - x)^2) := by
    dsimp [z3]
    rw [Complex.norm_add_mul_I]
    congr 1
    ring
  calc
    Real.sqrt (2 * a^2 + 2 * b^2) = ‖z0‖ := hz0.symm
    _ = ‖z1 + z2 + z3‖ := by rw [hsum]
    _ ≤ ‖z1‖ + ‖z2‖ + ‖z3‖ := htri
    _ = Real.sqrt ((a - c)^2 + (b - 0)^2) +
        Real.sqrt ((c - x)^2 + (0 - x)^2) +
        Real.sqrt ((a - x)^2 + (b - x)^2) := by rw [hz1, hz2, hz3]

private lemma putnam_1998_b2_witness (a b : ℝ) (hab : 0 < b ∧ b < a) :
    ∃ (c : ℝ) (x : ℝ),
      Real.sqrt (2 * a^2 + 2 * b^2) =
        Real.sqrt ((a - c)^2 + (b - 0)^2) +
          Real.sqrt ((c - x)^2 + (0 - x)^2) +
          Real.sqrt ((a - x)^2 + (b - x)^2) ∧
      Real.sqrt ((a - c)^2 + (b - 0)^2) +
          Real.sqrt ((c - x)^2 + (0 - x)^2) >
          Real.sqrt ((a - x)^2 + (b - x)^2) ∧
      Real.sqrt ((a - c)^2 + (b - 0)^2) +
          Real.sqrt ((a - x)^2 + (b - x)^2) >
          Real.sqrt ((c - x)^2 + (0 - x)^2) ∧
      Real.sqrt ((c - x)^2 + (0 - x)^2) +
          Real.sqrt ((a - x)^2 + (b - x)^2) >
          Real.sqrt ((a - c)^2 + (b - 0)^2) := by
  have hbpos : 0 < b := hab.1
  have hba : b < a := hab.2
  have hapos : 0 < a := lt_trans hbpos hba
  have habsum_pos : 0 < a + b := add_pos hapos hbpos
  let c : ℝ := (a^2 + b^2) / (a + b)
  let x : ℝ := (a^2 + b^2) / (2 * a)
  let T : ℝ := Real.sqrt (2 * a^2 + 2 * b^2)
  let μ1 : ℝ := b / (a + b)
  let μ2 : ℝ := (a^2 + b^2) / (2 * a * (a + b))
  let μ3 : ℝ := (a - b) / (2 * a)
  let z0 : ℂ := ((b - a : ℝ) : ℂ) + ((a + b : ℝ) : ℂ) * Complex.I
  let z1 : ℂ := ((c - a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I
  let z2 : ℂ := ((x - c : ℝ) : ℂ) + ((x : ℝ) : ℂ) * Complex.I
  let z3 : ℂ := ((b - x : ℝ) : ℂ) + ((a - x : ℝ) : ℂ) * Complex.I
  have hTnorm : ‖z0‖ = T := by
    dsimp [z0, T]
    rw [Complex.norm_add_mul_I]
    congr 1
    ring
  have hTpos : 0 < T := by
    dsimp [T]
    apply Real.sqrt_pos.2
    nlinarith [sq_pos_of_ne_zero (ne_of_gt hapos), sq_nonneg b]
  have hμ1pos : 0 < μ1 := by
    dsimp [μ1]
    exact div_pos hbpos habsum_pos
  have hμ2pos : 0 < μ2 := by
    dsimp [μ2]
    have hnum : 0 < a^2 + b^2 := by
      nlinarith [sq_pos_of_ne_zero (ne_of_gt hapos), sq_nonneg b]
    have hden : 0 < 2 * a * (a + b) := by positivity
    exact div_pos hnum hden
  have hμ3pos : 0 < μ3 := by
    dsimp [μ3]
    exact div_pos (sub_pos.mpr hba) (by positivity)
  have hz1 : z1 = μ1 • z0 := by
    have hc1 : c - a = μ1 * (b - a) := by
      dsimp [c, μ1]
      field_simp [ne_of_gt habsum_pos]
      ring
    have hb1 : b = μ1 * (a + b) := by
      dsimp [μ1]
      field_simp [ne_of_gt habsum_pos]
    apply Complex.ext
    · dsimp [z0, z1]
      simpa using hc1
    · dsimp [z0, z1]
      simpa using hb1
  have hz2 : z2 = μ2 • z0 := by
    have hxre : x - c = μ2 * (b - a) := by
      dsimp [x, c, μ2]
      field_simp [ne_of_gt hapos, ne_of_gt habsum_pos]
      ring
    have hxim : x = μ2 * (a + b) := by
      dsimp [x, μ2]
      field_simp [ne_of_gt hapos, ne_of_gt habsum_pos]
    apply Complex.ext
    · dsimp [z0, z2]
      simpa using hxre
    · dsimp [z0, z2]
      simpa using hxim
  have hz3 : z3 = μ3 • z0 := by
    have hxre : b - x = μ3 * (b - a) := by
      dsimp [x, μ3]
      field_simp [ne_of_gt hapos]
      ring
    have hxim : a - x = μ3 * (a + b) := by
      dsimp [x, μ3]
      field_simp [ne_of_gt hapos]
      ring
    apply Complex.ext
    · dsimp [z0, z3]
      simpa using hxre
    · dsimp [z0, z3]
      simpa using hxim
  have hL1 : Real.sqrt ((a - c)^2 + (b - 0)^2) = μ1 * T := by
    calc
      Real.sqrt ((a - c)^2 + (b - 0)^2) = ‖z1‖ := by
        dsimp [z1]
        rw [Complex.norm_add_mul_I]
        congr 1
        ring
      _ = μ1 * T := by
        rw [hz1, norm_smul, Real.norm_of_nonneg (le_of_lt hμ1pos), hTnorm]
  have hL2 : Real.sqrt ((c - x)^2 + (0 - x)^2) = μ2 * T := by
    calc
      Real.sqrt ((c - x)^2 + (0 - x)^2) = ‖z2‖ := by
        dsimp [z2]
        rw [Complex.norm_add_mul_I]
        congr 1
        ring
      _ = μ2 * T := by
        rw [hz2, norm_smul, Real.norm_of_nonneg (le_of_lt hμ2pos), hTnorm]
  have hL3 : Real.sqrt ((a - x)^2 + (b - x)^2) = μ3 * T := by
    calc
      Real.sqrt ((a - x)^2 + (b - x)^2) = ‖z3‖ := by
        dsimp [z3]
        rw [Complex.norm_add_mul_I]
        congr 1
        ring
      _ = μ3 * T := by
        rw [hz3, norm_smul, Real.norm_of_nonneg (le_of_lt hμ3pos), hTnorm]
  have hμsum : μ1 + μ2 + μ3 = 1 := by
    dsimp [μ1, μ2, μ3]
    field_simp [ne_of_gt hapos, ne_of_gt habsum_pos]
    ring
  have hμ12 : μ1 + μ2 > μ3 := by
    have hdiff : 0 < μ1 + μ2 - μ3 := by
      dsimp [μ1, μ2, μ3]
      field_simp [ne_of_gt hapos, ne_of_gt habsum_pos]
      nlinarith [mul_pos hbpos habsum_pos]
    linarith
  have hμ13 : μ1 + μ3 > μ2 := by
    have hdiff : 0 < μ1 + μ3 - μ2 := by
      dsimp [μ1, μ2, μ3]
      field_simp [ne_of_gt hapos, ne_of_gt habsum_pos]
      nlinarith [mul_pos hbpos (sub_pos.mpr hba)]
    linarith
  have hμ23 : μ2 + μ3 > μ1 := by
    have hdiff : 0 < μ2 + μ3 - μ1 := by
      dsimp [μ1, μ2, μ3]
      field_simp [ne_of_gt hapos, ne_of_gt habsum_pos]
      nlinarith [mul_pos hapos (sub_pos.mpr hba)]
    linarith
  refine ⟨c, x, ?_, ?_, ?_, ?_⟩
  · rw [hL1, hL2, hL3]
    calc
      T = (μ1 + μ2 + μ3) * T := by rw [hμsum]; ring
      _ = μ1 * T + μ2 * T + μ3 * T := by ring
  · rw [hL1, hL2, hL3]
    calc
      μ1 * T + μ2 * T = (μ1 + μ2) * T := by ring
      _ > μ3 * T := mul_lt_mul_of_pos_right hμ12 hTpos
  · rw [hL1, hL2, hL3]
    calc
      μ1 * T + μ3 * T = (μ1 + μ3) * T := by ring
      _ > μ2 * T := mul_lt_mul_of_pos_right hμ13 hTpos
  · rw [hL1, hL2, hL3]
    calc
      μ2 * T + μ3 * T = (μ2 + μ3) * T := by ring
      _ > μ1 * T := mul_lt_mul_of_pos_right hμ23 hTpos
/--
Given a point $(a,b)$ with $0< b< a$, determine the minimum perimeter of a triangle with one vertex at $(a,b)$, one on the $x$-axis, and one on the line $y=x$.  You may assume that a triangle of minimum perimeter exists.
-/
theorem putnam_1998_b2
(a b : ℝ)
(hab : 0 < b ∧ b < a)
: sInf {d : ℝ | ∃ (c : ℝ) (x : ℝ), d = Real.sqrt ((a - c)^2 + (b - 0)^2) +  Real.sqrt ((c - x)^2 + (0 - x)^2) + Real.sqrt ((a - x)^2 + (b - x)^2) ∧
  Real.sqrt ((a - c)^2 + (b - 0)^2) + Real.sqrt ((c - x)^2 + (0 - x)^2) > Real.sqrt ((a - x)^2 + (b - x)^2) ∧
  Real.sqrt ((a - c)^2 + (b - 0)^2) + Real.sqrt ((a - x)^2 + (b - x)^2) > Real.sqrt ((c - x)^2 + (0 - x)^2) ∧
  Real.sqrt ((c - x)^2 + (0 - x)^2) + Real.sqrt ((a - x)^2 + (b - x)^2) > Real.sqrt ((a - c)^2 + (b - 0)^2)}
 = putnam_1998_b2_solution a b :=
by
  let T : ℝ := Real.sqrt (2 * a^2 + 2 * b^2)
  let S : Set ℝ := {d : ℝ | ∃ (c : ℝ) (x : ℝ), d = Real.sqrt ((a - c)^2 + (b - 0)^2) +  Real.sqrt ((c - x)^2 + (0 - x)^2) + Real.sqrt ((a - x)^2 + (b - x)^2) ∧
    Real.sqrt ((a - c)^2 + (b - 0)^2) + Real.sqrt ((c - x)^2 + (0 - x)^2) > Real.sqrt ((a - x)^2 + (b - x)^2) ∧
    Real.sqrt ((a - c)^2 + (b - 0)^2) + Real.sqrt ((a - x)^2 + (b - x)^2) > Real.sqrt ((c - x)^2 + (0 - x)^2) ∧
    Real.sqrt ((c - x)^2 + (0 - x)^2) + Real.sqrt ((a - x)^2 + (b - x)^2) > Real.sqrt ((a - c)^2 + (b - 0)^2)}
  have hsol : putnam_1998_b2_solution a b = T := by
    dsimp [putnam_1998_b2_solution, T]
    simp [hab.2]
  have hTmem : T ∈ S := by
    rcases putnam_1998_b2_witness a b hab with ⟨c, x, hsum, htri1, htri2, htri3⟩
    exact ⟨c, x, hsum, htri1, htri2, htri3⟩
  have hSne : S.Nonempty := ⟨_, hTmem⟩
  have hlower : ∀ d ∈ S, T ≤ d := by
    intro d hd
    rcases hd with ⟨c, x, hd, -⟩
    rw [hd]
    exact putnam_1998_b2_lower a b c x
  have hbdd : BddBelow S := ⟨T, hlower⟩
  have hmain : sInf S = T :=
    le_antisymm (csInf_le hbdd hTmem) (le_csInf hSne hlower)
  change sInf S = putnam_1998_b2_solution a b
  rw [hmain, hsol]
