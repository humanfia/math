import Mathlib

open Matrix Function Real Topology Filter
open Set

private noncomputable def putnam_2012_b5_realProdEquiv : ℝ ≃ ℝ × ℝ :=
  Classical.choice <| Cardinal.lift_mk_eq'.1 <| by
    simp [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.continuum_mul_self]

private lemma putnam_2012_b5_exp_tangent_le (u q : ℝ) :
    Real.exp q * (u - q + 1) ≤ Real.exp u := by
  have h : u - q + 1 ≤ Real.exp (u - q) := by
    simpa [add_comm, add_left_comm, add_assoc] using Real.add_one_le_exp (u - q)
  calc
    Real.exp q * (u - q + 1) ≤ Real.exp q * Real.exp (u - q) :=
      mul_le_mul_of_nonneg_left h (Real.exp_nonneg q)
    _ = Real.exp u := by
      rw [← Real.exp_add]
      ring_nf

private lemma putnam_2012_b5_product_eq_exp
    (g1 g2 : ℝ → ℝ)
    (hgim : ∀ x : ℝ, g1 x ≥ 1 ∧ g2 x ≥ 1)
    (x s : ℝ) :
    (g1 s)^x * (g2 s) =
      Real.exp (x * Real.log (g1 s) + Real.log (g2 s)) := by
  have hg1pos : 0 < g1 s := lt_of_lt_of_le zero_lt_one (hgim s).1
  have hg2pos : 0 < g2 s := lt_of_lt_of_le zero_lt_one (hgim s).2
  calc
    (g1 s)^x * (g2 s) = Real.exp (Real.log (g1 s) * x) * (g2 s) := by
      rw [Real.rpow_def_of_pos hg1pos]
    _ = Real.exp (Real.log (g1 s) * x) * Real.exp (Real.log (g2 s)) := by
      rw [Real.exp_log hg2pos]
    _ = Real.exp (x * Real.log (g1 s) + Real.log (g2 s)) := by
      rw [← Real.exp_add]
      congr 1
      ring

private lemma putnam_2012_b5_left_bdd
    (g1 g2 : ℝ → ℝ)
    (hgim : ∀ x : ℝ, g1 x ≥ 1 ∧ g2 x ≥ 1)
    (hgbd : ∃ B1 B2 : ℝ, ∀ x : ℝ, g1 x ≤ B1 ∧ g2 x ≤ B2)
    (x : ℝ) :
    BddAbove {((g1 s)^x * (g2 s)) | s : ℝ} := by
  rcases hgbd with ⟨B1, B2, hB⟩
  have hB1 : 1 ≤ B1 := le_trans (hgim 0).1 (hB 0).1
  by_cases hx : 0 ≤ x
  · refine ⟨B1 ^ x * B2, ?_⟩
    rintro y ⟨s, rfl⟩
    have hg1nonneg : 0 ≤ g1 s := le_trans zero_le_one (hgim s).1
    have hg2nonneg : 0 ≤ g2 s := le_trans zero_le_one (hgim s).2
    have hpowle : (g1 s)^x ≤ B1^x := Real.rpow_le_rpow hg1nonneg (hB s).1 hx
    have hpowBnonneg : 0 ≤ B1^x := Real.rpow_nonneg (le_trans zero_le_one hB1) x
    exact mul_le_mul hpowle (hB s).2 hg2nonneg hpowBnonneg
  · refine ⟨B2, ?_⟩
    rintro y ⟨s, rfl⟩
    have hxnonpos : x ≤ 0 := le_of_not_ge hx
    have hg2nonneg : 0 ≤ g2 s := le_trans zero_le_one (hgim s).2
    have hpowle : (g1 s)^x ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hgim s).1 hxnonpos
    calc
      (g1 s)^x * g2 s ≤ 1 * g2 s := mul_le_mul_of_nonneg_right hpowle hg2nonneg
      _ = g2 s := one_mul _
      _ ≤ B2 := (hB s).2

/--
Prove that, for any two bounded functions $g_1, g_2: \RR \to [1, \infty)$, there exist functions $h_1, h_2: \RR \to \RR$ such that, for every $x \in \RR$, \[ \sup_{s \in \RR} (g_1(s)^x g_2(s))  = \max_{t \in \RR} (x h_1(t) + h_2(t)).\]
-/
theorem putnam_2012_b5
(g1 g2 : ℝ → ℝ)
(hgim : ∀ x : ℝ, g1 x ≥ 1 ∧ g2 x ≥ 1)
(hgbd : ∃ B1 B2 : ℝ, ∀ x : ℝ, g1 x ≤ B1 ∧ g2 x ≤ B2)
: ∃ h1 h2 : ℝ → ℝ, ∀ x : ℝ, sSup {((g1 s)^x * (g2 s)) | s : ℝ} = sSup {(x * (h1 t) + h2 t) | t : ℝ} :=
by
  classical
  let e := putnam_2012_b5_realProdEquiv
  let h1 : ℝ → ℝ := fun t ↦ Real.exp ((e t).2) * Real.log (g1 ((e t).1))
  let h2 : ℝ → ℝ := fun t ↦ Real.exp ((e t).2) *
    (Real.log (g2 ((e t).1)) - (e t).2 + 1)
  refine ⟨h1, h2, ?_⟩
  intro x
  let L : Set ℝ := {((g1 s)^x * (g2 s)) | s : ℝ}
  let R : Set ℝ := {(x * (h1 t) + h2 t) | t : ℝ}
  have hLbdd : BddAbove L := by
    dsimp [L]
    exact putnam_2012_b5_left_bdd g1 g2 hgim hgbd x
  have hLne : L.Nonempty := ⟨(g1 0)^x * g2 0, 0, rfl⟩
  have hRne : R.Nonempty := ⟨x * h1 0 + h2 0, 0, rfl⟩
  have hR_le_Lsup : ∀ y ∈ R, y ≤ sSup L := by
    rintro y ⟨t, rfl⟩
    let s := (e t).1
    let q := (e t).2
    have hline :
        x * h1 t + h2 t =
          Real.exp q * (x * Real.log (g1 s) + Real.log (g2 s) - q + 1) := by
      dsimp [h1, h2, s, q]
      ring
    have htangent :
        x * h1 t + h2 t ≤ (g1 s)^x * g2 s := by
      rw [hline, putnam_2012_b5_product_eq_exp g1 g2 hgim x s]
      exact putnam_2012_b5_exp_tangent_le
        (x * Real.log (g1 s) + Real.log (g2 s)) q
    exact htangent.trans (le_csSup hLbdd ⟨s, rfl⟩)
  have hRbdd : BddAbove R := ⟨sSup L, hR_le_Lsup⟩
  apply le_antisymm
  · refine csSup_le hLne ?_
    rintro y ⟨s, rfl⟩
    have hmemR : (g1 s)^x * g2 s ∈ R := by
      let u := x * Real.log (g1 s) + Real.log (g2 s)
      refine ⟨e.symm (s, u), ?_⟩
      calc
        x * h1 (e.symm (s, u)) + h2 (e.symm (s, u))
            = Real.exp u * (x * Real.log (g1 s) + Real.log (g2 s) - u + 1) := by
              dsimp [h1, h2, u]
              simp
              ring
        _ = Real.exp u := by
              dsimp [u]
              ring
        _ = (g1 s)^x * g2 s :=
              (putnam_2012_b5_product_eq_exp g1 g2 hgim x s).symm
    exact le_csSup hRbdd hmemR
  · exact csSup_le hRne hR_le_Lsup
