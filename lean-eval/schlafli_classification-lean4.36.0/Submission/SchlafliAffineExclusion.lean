import Submission.SchlafliHighRank

noncomputable section

namespace Submission.SchlafliAffineExclusion

open LeanEval.Geometry.SchlafliClassification
open Submission.CoxeterRelations
open Submission.PanelNormals
open Submission.SchlafliHighRank
open Submission.SchlafliInvariant
open Submission.SchlafliLongGram

/-- Coefficients of the null vector of the affine string with a four at
both ends. -/
private noncomputable def affineStringCoeff (d : ℕ) (i : Fin d) : ℝ :=
  if i.val = 0 ∨ i.val + 1 = d then 1 else Real.sqrt 2

/-- A positive-definite panel Gram matrix excludes the affine string
`[4, 3, ..., 3, 4]`. -/
theorem schlafliSymbol_endpoints_not_both_four {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular) (hd : 5 ≤ d) :
    ¬
      (schlafliSymbol P hP ⟨0, by omega⟩ = 4 ∧
        schlafliSymbol P hP ⟨d - 2, by omega⟩ = 4) := by
  rintro ⟨hleft, hright⟩
  let hdiamond := regularDiamond P hP
  let F := regularBaseFlag P hP
  let u : Fin d → E d :=
    unitPanelNormal P hP hdiamond F
  let c : Fin d → ℝ := affineStringCoeff d
  let w : E d := ∑ i, c i • u i
  have hsymbol (q : Fin (d - 1)) :
      schlafliSymbol P hP q =
        if q.val = 0 ∨ q.val + 2 = d then 4 else 3 := by
    by_cases hqLeft : q.val = 0
    · have hq :
          q = (⟨0, by omega⟩ : Fin (d - 1)) := by
        apply Fin.ext
        exact hqLeft
      rw [if_pos (Or.inl hqLeft)]
      simpa only [hq] using hleft
    · by_cases hqRight : q.val + 2 = d
      · have hq :
            q = (⟨d - 2, by omega⟩ : Fin (d - 1)) := by
          apply Fin.ext
          change q.val = d - 2
          omega
        rw [if_pos (Or.inr hqRight)]
        simpa only [hq] using hright
      · rw [if_neg (not_or_intro hqLeft hqRight)]
        apply schlafliSymbol_eq_three_of_internal P hP hd
        · omega
        · have hqBound : q.val < d - 1 := q.isLt
          omega
  have horder {i j : Fin d} (hij : i.val + 1 = j.val) :
      panelProductOrder P hP hdiamond F i j =
        if i.val = 0 ∨ j.val + 1 = d then 4 else 3 := by
    let q : Fin (d - 1) := ⟨i.val, by omega⟩
    have hs := hsymbol q
    rw [schlafliSymbol_apply] at hs
    have hi : leftRank q = i := by
      apply Fin.ext
      rfl
    have hj : rightRank q = j := by
      apply Fin.ext
      dsimp only [q, rightRank]
      omega
    rw [hi, hj] at hs
    have hend :
        (q.val = 0 ∨ q.val + 2 = d) ↔
          (i.val = 0 ∨ j.val + 1 = d) := by
      dsimp only [q]
      omega
    rw [if_congr hend rfl rfl] at hs
    simpa only [hdiamond, F] using hs
  have hadj {i j : Fin d} (hij : i.val + 1 = j.val) :
      inner ℝ (u i) (u j) =
        if i.val = 0 ∨ j.val + 1 = d
        then -(Real.sqrt 2) / 2
        else -(1 : ℝ) / 2 := by
    have ho := horder hij
    by_cases hend : i.val = 0 ∨ j.val + 1 = d
    · rw [if_pos hend]
      apply
        inner_unitPanelNormals_eq_neg_sqrt_two_div_two_of_order_eq_four
          P hP hdiamond F hij
      simpa [hend] using ho
    · rw [if_neg hend]
      apply
        inner_unitPanelNormals_eq_neg_half_of_order_eq_three
          P hP hdiamond F hij
      simpa [hend] using ho
  have hsum_support (j : Fin d) (s : Finset (Fin d))
      (hzero : ∀ i, i ∉ s → inner ℝ (u j) (u i) = 0) :
      inner ℝ (u j) w =
        ∑ i ∈ s, c i * inner ℝ (u j) (u i) := by
    dsimp only [w]
    rw [inner_sum]
    simp only [real_inner_smul_right]
    symm
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _hi hi
    rw [hzero i hi, mul_zero]
  have horth (j : Fin d) :
      inner ℝ (u j) w = 0 := by
    by_cases hjZero : j.val = 0
    · let z : Fin d := ⟨0, by omega⟩
      let o : Fin d := ⟨1, by omega⟩
      have hj : j = z := by
        apply Fin.ext
        exact hjZero
      rw [hj]
      have hzo : z ≠ o := by
        intro h
        have := congrArg Fin.val h
        simp [z, o] at this
      have hsum :=
        hsum_support z {z, o} (by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton,
            not_or] at hi
          apply inner_unitPanelNormals_eq_zero_of_separated
            P hP hdiamond F z i
          have hiBound : i.val < d := i.isLt
          have hiZero : i.val ≠ 0 := by
            intro hiv
            apply hi.1
            apply Fin.ext
            dsimp only [z]
            exact hiv
          have hiOne : i.val ≠ 1 := by
            intro hiv
            apply hi.2
            apply Fin.ext
            dsimp only [o]
            exact hiv
          dsimp only [z]
          omega)
      rw [hsum, Finset.sum_pair hzo,
        inner_unitPanelNormal_self P hP hdiamond F z,
        hadj (i := z) (j := o) (by simp [z, o])]
      have hzEnd : z.val = 0 ∨ z.val + 1 = d :=
        Or.inl rfl
      have hoEnd : ¬(o.val = 0 ∨ o.val + 1 = d) := by
        dsimp only [o]
        omega
      rw [show c z = 1 by
          simp only [c, affineStringCoeff, if_pos hzEnd],
        show c o = Real.sqrt 2 by
          simp only [c, affineStringCoeff, if_neg hoEnd],
        if_pos (Or.inl rfl)]
      have hsqrt : Real.sqrt 2 ^ 2 = 2 := by
        norm_num
      nlinarith
    · by_cases hjLast : j.val + 1 = d
      · let p : Fin d := ⟨d - 2, by omega⟩
        let z : Fin d := ⟨d - 1, by omega⟩
        have hj : j = z := by
          apply Fin.ext
          change j.val = d - 1
          omega
        rw [hj]
        have hpz : p ≠ z := by
          intro h
          have := congrArg Fin.val h
          dsimp only [p, z] at this
          omega
        have hsum :=
          hsum_support z {p, z} (by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton,
              not_or] at hi
            rw [real_inner_comm]
            apply inner_unitPanelNormals_eq_zero_of_separated
              P hP hdiamond F i z
            have hiBound : i.val < d := i.isLt
            have hiP : i.val ≠ d - 2 := by
              intro hiv
              apply hi.1
              apply Fin.ext
              dsimp only [p]
              exact hiv
            have hiZ : i.val ≠ d - 1 := by
              intro hiv
              apply hi.2
              apply Fin.ext
              dsimp only [z]
              exact hiv
            dsimp only [z]
            omega)
        rw [hsum, Finset.sum_pair hpz,
          real_inner_comm (u p) (u z),
          hadj (i := p) (j := z) (by
            dsimp only [p, z]
            omega),
          inner_unitPanelNormal_self P hP hdiamond F z]
        have hpEnd : ¬(p.val = 0 ∨ p.val + 1 = d) := by
          dsimp only [p]
          omega
        have hzEnd : z.val = 0 ∨ z.val + 1 = d :=
          Or.inr (by
            dsimp only [z]
            omega)
        rw [show c p = Real.sqrt 2 by
            simp only [c, affineStringCoeff, if_neg hpEnd],
          show c z = 1 by
            simp only [c, affineStringCoeff, if_pos hzEnd],
          if_pos (Or.inr (by
            dsimp only [z]
            omega))]
        have hsqrt : Real.sqrt 2 ^ 2 = 2 := by
          norm_num
        nlinarith
      · let jm : Fin d := ⟨j.val - 1, by omega⟩
        let jp : Fin d := ⟨j.val + 1, by omega⟩
        have hjm : jm.val + 1 = j.val := by
          dsimp only [jm]
          omega
        have hjp : j.val + 1 = jp.val := by
          rfl
        have hjmNe : jm ≠ j := by
          intro h
          have := congrArg Fin.val h
          omega
        have hjpNe : j ≠ jp := by
          intro h
          have := congrArg Fin.val h
          omega
        have hjmNeJp : jm ≠ jp := by
          intro h
          have := congrArg Fin.val h
          omega
        have hsum :=
          hsum_support j {jm, j, jp} (by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton,
              not_or] at hi
            by_cases hij : i.val < j.val
            · rw [real_inner_comm]
              apply
                inner_unitPanelNormals_eq_zero_of_separated
                  P hP hdiamond F i j
              dsimp only [jm, jp] at hi
              omega
            · apply
                inner_unitPanelNormals_eq_zero_of_separated
                  P hP hdiamond F j i
              dsimp only [jm, jp] at hi
              omega)
        rw [hsum,
          Finset.sum_insert (by
            simp only [Finset.mem_insert, Finset.mem_singleton,
              not_or]
            exact ⟨hjmNe, hjmNeJp⟩),
          Finset.sum_pair hjpNe,
          real_inner_comm (u jm) (u j),
          hadj hjm,
          inner_unitPanelNormal_self P hP hdiamond F j,
          hadj hjp]
        have hcj : c j = Real.sqrt 2 := by
          simp only [c, affineStringCoeff,
            if_neg (not_or_intro hjZero hjLast)]
        by_cases hjOne : j.val = 1
        · have hcjm : c jm = 1 := by
            rw [show c jm = affineStringCoeff d jm by rfl]
            simp [affineStringCoeff, jm, hjOne]
          have hcjp : c jp = Real.sqrt 2 := by
            rw [show c jp = affineStringCoeff d jp by rfl]
            have hjpEnd :
                ¬(jp.val = 0 ∨ jp.val + 1 = d) := by
              change
                ¬(j.val + 1 = 0 ∨
                  (j.val + 1) + 1 = d)
              omega
            simp only [affineStringCoeff, if_neg hjpEnd]
          rw [hcjm, hcj, hcjp,
            if_pos (Or.inl (by
              dsimp only [jm]
              omega)),
            if_neg (by
              dsimp only [jp]
              omega)]
          have hsqrt : Real.sqrt 2 ^ 2 = 2 := by
            norm_num
          nlinarith
        · by_cases hjPenultimate : j.val + 2 = d
          · have hcjm : c jm = Real.sqrt 2 := by
              rw [show c jm = affineStringCoeff d jm by rfl]
              have hjmEnd :
                  ¬(jm.val = 0 ∨ jm.val + 1 = d) := by
                change
                  ¬(j.val - 1 = 0 ∨
                    (j.val - 1) + 1 = d)
                omega
              simp only [affineStringCoeff, if_neg hjmEnd]
            have hcjp : c jp = 1 := by
              rw [show c jp = affineStringCoeff d jp by rfl]
              simp [affineStringCoeff, jp, hjPenultimate]
            rw [hcjm, hcj, hcjp,
              if_neg (by
                dsimp only [jm]
                omega),
              if_pos (Or.inr (by
                dsimp only [jp]
                omega))]
            have hsqrt : Real.sqrt 2 ^ 2 = 2 := by
              norm_num
            nlinarith
          · have hcjm : c jm = Real.sqrt 2 := by
              rw [show c jm = affineStringCoeff d jm by rfl]
              have hjmEnd :
                  ¬(jm.val = 0 ∨ jm.val + 1 = d) := by
                change
                  ¬(j.val - 1 = 0 ∨
                    (j.val - 1) + 1 = d)
                omega
              simp only [affineStringCoeff, if_neg hjmEnd]
            have hcjp : c jp = Real.sqrt 2 := by
              rw [show c jp = affineStringCoeff d jp by rfl]
              have hjpEnd :
                  ¬(jp.val = 0 ∨ jp.val + 1 = d) := by
                change
                  ¬(j.val + 1 = 0 ∨
                    (j.val + 1) + 1 = d)
                omega
              simp only [affineStringCoeff, if_neg hjpEnd]
            rw [hcjm, hcj, hcjp,
              if_neg (by
                dsimp only [jm]
                omega),
              if_neg (by
                dsimp only [jp]
                omega)]
            nlinarith
  have hraw (j : Fin d) :
      inner ℝ
          (panelNormal P hP hdiamond F j) w =
        0 := by
    have hj := horth j
    simp only [u, unitPanelNormal, real_inner_smul_left] at hj
    exact
      (mul_eq_zero.mp hj).resolve_left
        (inv_ne_zero
          (norm_ne_zero_iff.mpr
            (panelNormal_ne_zero P hP hdiamond F j)))
  let B := panelNormalBasis P hP hdiamond F
  have hwzero : w = 0 := by
    have hself : inner ℝ w w = 0 := by
      calc
        inner ℝ w w =
            inner ℝ
              (∑ j, (B.repr w j) • B j) w := by
          rw [B.sum_repr]
        _ = 0 := by
          simp only [sum_inner, real_inner_smul_left,
            B, panelNormalBasis_apply, hraw, mul_zero,
            Finset.sum_const_zero]
    exact inner_self_eq_zero.mp hself
  let z : Fin d := ⟨0, by omega⟩
  have hcoord :=
    congrArg
      (fun x : E d =>
        (panelNormalBasis P hP hdiamond F).repr x z)
      hwzero
  simp only [w, map_sum, map_smul, map_zero] at hcoord
  dsimp only [u] at hcoord
  simp only [Finset.sum_apply', Finsupp.smul_apply,
    smul_eq_mul, Finsupp.zero_apply] at hcoord
  simp_rw [panelNormalBasis_repr_unitPanelNormal] at hcoord
  have hzEnd : z.val = 0 ∨ z.val + 1 = d :=
    Or.inl rfl
  have hnorm :
      ‖panelNormal P hP hdiamond F z‖⁻¹ ≠ 0 :=
    inv_ne_zero
      (norm_ne_zero_iff.mpr
        (panelNormal_ne_zero P hP hdiamond F z))
  apply hnorm
  simpa only [c, affineStringCoeff, if_pos hzEnd,
    mul_ite, mul_zero, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ,
    if_true] using hcoord

/-- The complete high-dimensional numerical classification: all entries
are three, or exactly one endpoint is four. -/
theorem schlafliSymbol_high_classification {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular) (hd : 5 ≤ d) :
    (∀ q : Fin (d - 1), schlafliSymbol P hP q = 3) ∨
      (schlafliSymbol P hP ⟨0, by omega⟩ = 4 ∧
        ∀ q : Fin (d - 1), q.val ≠ 0 →
          schlafliSymbol P hP q = 3) ∨
      (schlafliSymbol P hP ⟨d - 2, by omega⟩ = 4 ∧
        ∀ q : Fin (d - 1), q.val + 2 ≠ d →
          schlafliSymbol P hP q = 3) := by
  let q₀ : Fin (d - 1) := ⟨0, by omega⟩
  let qₙ : Fin (d - 1) := ⟨d - 2, by omega⟩
  have h₀ :=
    schlafliSymbol_high_entry_classification P hP hd q₀
  have hₙ :=
    schlafliSymbol_high_entry_classification P hP hd qₙ
  have hq₀Endpoint : q₀.val = 0 := rfl
  have hqₙEndpoint : qₙ.val + 2 = d := by
    dsimp only [qₙ]
    omega
  rcases h₀ with h₀Three | ⟨h₀Four, _h₀Endpoint⟩
  · rcases hₙ with hₙThree | ⟨hₙFour, _hₙEndpoint⟩
    · left
      intro q
      rcases
          schlafliSymbol_high_entry_classification P hP hd q with
        hqThree | ⟨hqFour, hqEndpoint⟩
      · exact hqThree
      · rcases hqEndpoint with hqLeft | hqRight
        · have hq : q = q₀ := by
            apply Fin.ext
            simpa only [q₀] using hqLeft
          subst q
          omega
        · have hq : q = qₙ := by
            apply Fin.ext
            dsimp only [qₙ]
            omega
          subst q
          omega
    · right
      right
      refine ⟨by simpa only [qₙ] using hₙFour, ?_⟩
      intro q hqNotRight
      rcases
          schlafliSymbol_high_entry_classification P hP hd q with
        hqThree | ⟨hqFour, hqEndpoint⟩
      · exact hqThree
      · rcases hqEndpoint with hqLeft | hqRight
        · have hq : q = q₀ := by
            apply Fin.ext
            simpa only [q₀] using hqLeft
          subst q
          omega
        · exact False.elim (hqNotRight hqRight)
  · have hnotBoth :=
      schlafliSymbol_endpoints_not_both_four P hP hd
    have hₙThree : schlafliSymbol P hP qₙ = 3 := by
      rcases hₙ with hₙThree | ⟨hₙFour, _hₙEndpoint⟩
      · exact hₙThree
      · exfalso
        apply hnotBoth
        exact
          ⟨by simpa only [q₀] using h₀Four,
            by simpa only [qₙ] using hₙFour⟩
    right
    left
    refine ⟨by simpa only [q₀] using h₀Four, ?_⟩
    intro q hqNotLeft
    rcases
        schlafliSymbol_high_entry_classification P hP hd q with
      hqThree | ⟨hqFour, hqEndpoint⟩
    · exact hqThree
    · rcases hqEndpoint with hqLeft | hqRight
      · exact False.elim (hqNotLeft hqLeft)
      · have hq : q = qₙ := by
          apply Fin.ext
          dsimp only [qₙ]
          omega
        subst q
        omega

end Submission.SchlafliAffineExclusion
