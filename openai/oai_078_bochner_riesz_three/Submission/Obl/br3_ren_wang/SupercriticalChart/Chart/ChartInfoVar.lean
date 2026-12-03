-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Chart/ChartInfoVar.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Mathlib
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.GoodVar
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.WeightedRobust
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Incidence

/-!
# The chart term on a law with zeros and with tube-dependent thresholds

Own code of session x0827. It generalizes `ChartInfo.chart_information_ge` (session x0782,
ported in `P157.ChartInfo`) in two ways that a pruned (retained) law needs:

* the table `p` may vanish (pruned incidences), so the conditional configurations of a tube
  are taken over the support of `p` only;
* the threshold `L z` and the bad-mass bound `β z` may depend on the tube `z`.

The conclusion is
`∑ z, mZ z * L z * (1 - β z) - 1 ≤ I(lab(Z,Pt); lab(Z,Ln) | Z)`.
The proof follows x0782's, with o207's good-set bound replaced by its variable-threshold
form `information_ge_good_var`.
-/

open MeasureTheory ProbabilityTheory Real
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.Chart

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (fm lab lab_eq_iff lab_key)
open Submission.Obl.br3_ren_wang.SupercriticalChart.P157.WeightedRobust
  (νbarW)
open scoped Classical

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

section Masses

variable (p : Ω → ℝ) (Z : Ω → Ω) (Pt Ln : Ω → Plane)

/-- The mass of a tube. -/
noncomputable def sZ (z : Ω) : ℝ := ∑ ω, if Z ω = z then p ω else 0

/-- The mass of a chart point in a tube. -/
noncomputable def sZY (z : Ω) (y : Plane) : ℝ := ∑ ω, if Z ω = z ∧ Pt ω = y then p ω else 0

/-- The mass of a chart line in a tube. -/
noncomputable def sZL (z : Ω) (L : Plane) : ℝ := ∑ ω, if Z ω = z ∧ Ln ω = L then p ω else 0

/-- The mass of a chart incidence in a tube. -/
noncomputable def sZYL (z : Ω) (y L : Plane) : ℝ :=
  ∑ ω, if Z ω = z ∧ Pt ω = y ∧ Ln ω = L then p ω else 0

/-- The chart points of a tube carrying positive mass. -/
noncomputable def sY (z : Ω) : Finset Plane :=
  (Finset.univ.filter (fun ω => Z ω = z ∧ 0 < p ω)).image Pt

/-- The chart lines at a chart point of a tube, over the support. -/
noncomputable def sSp (z : Ω) (y : Plane) : Finset Plane :=
  (Finset.univ.filter (fun ω => Z ω = z ∧ Pt ω = y ∧ 0 < p ω)).image Ln

/-- The conditional point weights of a tube. -/
noncomputable def sw (z : Ω) (y : Plane) : ℝ := sZY p Z Pt z y / sZ p Z z

/-- The conditional line law at a chart point of a tube. -/
noncomputable def sν (z : Ω) (y L : Plane) : ℝ := sZYL p Z Pt Ln z y L / sZY p Z Pt z y

end Masses

variable {p : Ω → ℝ} {Z : Ω → Ω} {Pt Ln : Ω → Plane}

theorem sZ_pos (hp : ∀ ω, 0 ≤ p ω) {ω : Ω} (hω : 0 < p ω) : 0 < sZ p Z (Z ω) := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun ω' => if Z ω' = Z ω then p ω' else 0)
    (fun ω' _ => by split_ifs; exact hp ω'; exact le_rfl) (Finset.mem_univ ω)
  simp only [ite_true] at h
  exact hω.trans_le h

theorem sZY_pos (hp : ∀ ω, 0 ≤ p ω) {ω : Ω} (hω : 0 < p ω) :
    0 < sZY p Z Pt (Z ω) (Pt ω) := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun ω' => if Z ω' = Z ω ∧ Pt ω' = Pt ω then p ω' else 0)
    (fun ω' _ => by split_ifs; exact hp ω'; exact le_rfl) (Finset.mem_univ ω)
  simp only [and_self, ite_true] at h
  exact hω.trans_le h

theorem sZYL_nonneg (hp : ∀ ω, 0 ≤ p ω) (z : Ω) (y L : Plane) : 0 ≤ sZYL p Z Pt Ln z y L :=
  Finset.sum_nonneg fun ω _ => by split_ifs; exact hp ω; exact le_rfl

/-- A chart incidence outside the support of a tube carries no mass. -/
theorem sZYL_eq_zero_of_not_mem (hp : ∀ ω, 0 ≤ p ω) {z : Ω} {y L : Plane}
    (hL : L ∉ sSp p Z Pt Ln z y) : sZYL p Z Pt Ln z y L = 0 := by
  unfold sZYL
  apply Finset.sum_eq_zero
  intro ω _
  split_ifs with h
  · rcases (hp ω).eq_or_lt with h0 | hpos
    · exact h0.symm
    · exfalso
      apply hL
      exact Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1,
        hpos⟩, h.2.2⟩
  · rfl

/-- The mean line law of a tube is the conditional line marginal. -/
theorem νbarW_sY (hp : ∀ ω, 0 ≤ p ω) {z : Ω} (hz : 0 < sZ p Z z) (L : Plane) :
    νbarW (sY p Z Pt z) (sw p Z Pt z) (sSp p Z Pt Ln z) (sν p Z Pt Ln z) L =
      sZL p Z Ln z L / sZ p Z z := by
  unfold νbarW
  have hterm : ∀ y ∈ sY p Z Pt z, sw p Z Pt z y *
      (if L ∈ sSp p Z Pt Ln z y then sν p Z Pt Ln z y L else 0) =
        sZYL p Z Pt Ln z y L / sZ p Z z := by
    intro y hy
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hωz, hωp⟩ := (Finset.mem_filter.mp hω).2
    have hY : 0 < sZY p Z Pt z (Pt ω) := hωz ▸ sZY_pos hp hωp
    unfold sw sν
    split_ifs with hL
    · field_simp
    · rw [sZYL_eq_zero_of_not_mem hp hL, zero_div, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  congr 1
  -- every incidence of the tube with positive mass has its chart point in `sY`
  unfold sZYL sZL
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : Z ω = z ∧ Ln ω = L
  · rw [if_pos h]
    rcases (hp ω).eq_or_lt with h0 | hpos
    · rw [← h0]
      apply Finset.sum_eq_zero
      intro y _
      split_ifs <;> simp [← h0]
    · have hmem : Pt ω ∈ sY p Z Pt z :=
        Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, hpos⟩, rfl⟩
      rw [Finset.sum_eq_single (Pt ω)]
      · simp [h.1, h.2]
      · intro y _ hy
        rw [if_neg]
        rintro ⟨-, h2, -⟩
        exact hy h2.symm
      · intro h'
        exact absurd hmem h'
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg]
    rintro ⟨h1, -, h3⟩
    exact h ⟨h1, h3⟩

/-- The chart term with tube-dependent thresholds on a law with zeros. -/
theorem chart_information_ge_var [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
    (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (L β : Ω → ℝ) (hL : ∀ z, 0 ≤ L z)
    (hβ : ∀ z ∈ Finset.univ.image Z, 0 < sZ p Z z →
      ∑ y ∈ sY p Z Pt z, sw p Z Pt z y * ∑ L' ∈ (sSp p Z Pt Ln z y).filter (fun L' =>
        Real.exp (-L z) * sν p Z Pt Ln z y L' <
          νbarW (sY p Z Pt z) (sw p Z Pt z) (sSp p Z Pt Ln z) (sν p Z Pt Ln z) L'),
        sν p Z Pt Ln z y L' ≤ β z) :
    (∑ z ∈ Finset.univ.image Z, sZ p Z z * L z * (1 - β z)) - 1 ≤
      information (tableMeasure p) (lab (fun ω => (Z ω, Pt ω)))
        (lab (fun ω => (Z ω, Ln ω))) Z := by
  set A := lab (fun ω => (Z ω, Pt ω)) with hA
  set B := lab (fun ω => (Z ω, Ln ω)) with hB
  have hgood := information_ge_good_var p hp hsum A B Z (fun ω => L (Z ω))
  -- the four fibre masses
  have hAC : ∀ ω, fm p (fun v => (A v, Z v)) ω = sZY p Z Pt (Z ω) (Pt ω) := by
    intro ω
    unfold fm Submission.Lib.BR3PacketFinite.Information.fiberMass sZY
    apply Finset.sum_congr rfl
    intro ω' _
    have : (A ω', Z ω') = (A ω, Z ω) ↔ Z ω' = Z ω ∧ Pt ω' = Pt ω := by
      rw [Prod.mk.injEq, hA, lab_eq_iff, Prod.mk.injEq]
      tauto
    simp only [this]
  have hBC : ∀ ω, fm p (fun v => (B v, Z v)) ω = sZL p Z Ln (Z ω) (Ln ω) := by
    intro ω
    unfold fm Submission.Lib.BR3PacketFinite.Information.fiberMass sZL
    apply Finset.sum_congr rfl
    intro ω' _
    have : (B ω', Z ω') = (B ω, Z ω) ↔ Z ω' = Z ω ∧ Ln ω' = Ln ω := by
      rw [Prod.mk.injEq, hB, lab_eq_iff, Prod.mk.injEq]
      tauto
    simp only [this]
  have hABC : ∀ ω, fm p (fun v => (A v, B v, Z v)) ω =
      sZYL p Z Pt Ln (Z ω) (Pt ω) (Ln ω) := by
    intro ω
    unfold fm Submission.Lib.BR3PacketFinite.Information.fiberMass sZYL
    apply Finset.sum_congr rfl
    intro ω' _
    have : (A ω', B ω', Z ω') = (A ω, B ω, Z ω) ↔
        Z ω' = Z ω ∧ Pt ω' = Pt ω ∧ Ln ω' = Ln ω := by
      rw [Prod.mk.injEq, Prod.mk.injEq, hA, hB, lab_eq_iff, lab_eq_iff, Prod.mk.injEq,
        Prod.mk.injEq]
      tauto
    simp only [this]
  have hC : ∀ ω, fm p Z ω = sZ p Z (Z ω) := by
    intro ω
    unfold fm Submission.Lib.BR3PacketFinite.Information.fiberMass sZ
    apply Finset.sum_congr rfl
    intro ω' _
    split_ifs <;> simp_all
  -- the bad event, on the support
  set bad : Ω → Prop := fun ω => ¬ (Real.exp (L (Z ω)) * (fm p (fun v => (A v, Z v)) ω *
      fm p (fun v => (B v, Z v)) ω) ≤ fm p (fun v => (A v, B v, Z v)) ω * fm p Z ω) with hbad
  have hbad_iff : ∀ ω, 0 < p ω → (bad ω ↔
      Real.exp (-L (Z ω)) * sν p Z Pt Ln (Z ω) (Pt ω) (Ln ω) <
        νbarW (sY p Z Pt (Z ω)) (sw p Z Pt (Z ω)) (sSp p Z Pt Ln (Z ω))
          (sν p Z Pt Ln (Z ω)) (Ln ω)) := by
    intro ω hω
    have hmZ := sZ_pos (Z := Z) hp hω
    have hmZY := sZY_pos (Z := Z) (Pt := Pt) hp hω
    rw [hbad]
    simp only
    rw [hAC, hBC, hABC, hC, νbarW_sY hp hmZ]
    unfold sν
    have hexp := Real.exp_pos (L (Z ω))
    rw [not_le, Real.exp_neg, inv_mul_eq_div, div_div, div_lt_div_iff₀ (by positivity) hmZ]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  -- the bad mass of one tube
  have htube : ∀ z ∈ Finset.univ.image Z,
      (∑ ω, if Z ω = z ∧ bad ω then p ω else 0) ≤ β z * sZ p Z z := by
    intro z hz
    rcases (show (0 : ℝ) ≤ sZ p Z z from Finset.sum_nonneg fun ω _ => by
        split_ifs; exact hp ω; exact le_rfl).eq_or_lt with h0 | hmZ
    · -- an empty tube carries no bad mass
      have hle : (∑ ω, if Z ω = z ∧ bad ω then p ω else 0) ≤ sZ p Z z := by
        unfold sZ
        apply Finset.sum_le_sum
        intro ω _
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd h1.1 h2
        · exact hp ω
        · exact le_rfl
      have hnn : 0 ≤ (∑ ω, if Z ω = z ∧ bad ω then p ω else 0) :=
        Finset.sum_nonneg fun ω _ => by split_ifs; exact hp ω; exact le_rfl
      rw [← h0] at hle ⊢
      linarith
    -- regroup by chart point and chart line
    have hregroup : (∑ ω, if Z ω = z ∧ bad ω then p ω else 0) =
        ∑ y ∈ sY p Z Pt z, ∑ L' ∈ (sSp p Z Pt Ln z y).filter (fun L' =>
          Real.exp (-L z) * sν p Z Pt Ln z y L' <
            νbarW (sY p Z Pt z) (sw p Z Pt z) (sSp p Z Pt Ln z) (sν p Z Pt Ln z) L'),
          sZYL p Z Pt Ln z y L' := by
      unfold sZYL
      simp_rw [Finset.sum_comm (s := (sSp p Z Pt Ln z _).filter _) (t := Finset.univ)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hzω : Z ω = z
      · subst hzω
        rcases (hp ω).eq_or_lt with hp0 | hpos
        · -- a sample of zero mass contributes nothing on either side
          rw [← hp0]
          simp only [ite_self]
          symm
          apply Finset.sum_eq_zero
          intro y _
          apply Finset.sum_eq_zero
          intro L' _
          (try split_ifs) <;> simp [← hp0]
        have hmemY : Pt ω ∈ sY p Z Pt (Z ω) :=
          Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hpos⟩, rfl⟩
        rw [Finset.sum_eq_single (Pt ω)]
        · have hmemL : Ln ω ∈ sSp p Z Pt Ln (Z ω) (Pt ω) :=
            Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl,
              hpos⟩, rfl⟩
          by_cases hb : Real.exp (-L (Z ω)) * sν p Z Pt Ln (Z ω) (Pt ω) (Ln ω) <
              νbarW (sY p Z Pt (Z ω)) (sw p Z Pt (Z ω)) (sSp p Z Pt Ln (Z ω))
                (sν p Z Pt Ln (Z ω)) (Ln ω)
          · rw [if_pos ⟨rfl, (hbad_iff ω hpos).mpr hb⟩, Finset.sum_eq_single (Ln ω)]
            · simp
            · intro L' _ hne
              rw [if_neg]
              rintro ⟨-, -, h3⟩
              exact hne h3.symm
            · intro h'
              exact absurd (Finset.mem_filter.mpr ⟨hmemL, hb⟩) h'
          · rw [if_neg (fun h => hb ((hbad_iff ω hpos).mp h.2))]
            symm
            apply Finset.sum_eq_zero
            intro L' hL'
            rw [if_neg]
            rintro ⟨-, -, h3⟩
            subst h3
            exact hb (Finset.mem_filter.mp hL').2
        · intro y _ hy
          apply Finset.sum_eq_zero
          intro L' _
          rw [if_neg]
          rintro ⟨-, h2, -⟩
          exact hy h2.symm
        · intro h'
          exact absurd hmemY h'
      · rw [if_neg (fun h => hzω h.1)]
        symm
        apply Finset.sum_eq_zero
        intro y _
        apply Finset.sum_eq_zero
        intro L' _
        rw [if_neg]
        rintro ⟨h1, -, -⟩
        exact hzω h1
    rw [hregroup]
    have hmass : ∀ y ∈ sY p Z Pt z, ∀ L', sZYL p Z Pt Ln z y L' =
        sZ p Z z * (sw p Z Pt z y * sν p Z Pt Ln z y L') := by
      intro y hy L'
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hωz, hωp⟩ := (Finset.mem_filter.mp hω).2
      have hY : 0 < sZY p Z Pt z (Pt ω) := hωz ▸ sZY_pos hp hωp
      unfold sw sν
      field_simp
    have h1 : ∑ y ∈ sY p Z Pt z, ∑ L' ∈ (sSp p Z Pt Ln z y).filter (fun L' =>
          Real.exp (-L z) * sν p Z Pt Ln z y L' <
            νbarW (sY p Z Pt z) (sw p Z Pt z) (sSp p Z Pt Ln z) (sν p Z Pt Ln z) L'),
          sZYL p Z Pt Ln z y L' =
        sZ p Z z * ∑ y ∈ sY p Z Pt z, sw p Z Pt z y * ∑ L' ∈ (sSp p Z Pt Ln z y).filter
          (fun L' => Real.exp (-L z) * sν p Z Pt Ln z y L' <
            νbarW (sY p Z Pt z) (sw p Z Pt z) (sSp p Z Pt Ln z) (sν p Z Pt Ln z) L'),
          sν p Z Pt Ln z y L' := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro L' _
      rw [hmass y hy L']
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_right (hβ z hz hmZ) hmZ.le
  -- the good mass, tube by tube
  have hsplit : ∀ F : Ω → ℝ, (∑ ω, F ω) =
      ∑ z ∈ Finset.univ.image Z, ∑ ω, if Z ω = z then F ω else 0 := by
    intro F
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    rw [Finset.sum_eq_single (Z ω)]
    · simp
    · intro z _ hz
      rw [if_neg (fun h => hz h.symm)]
    · intro h'
      exact absurd (Finset.mem_image_of_mem Z (Finset.mem_univ ω)) h'
  have hgoodsum : (∑ z ∈ Finset.univ.image Z, sZ p Z z * L z * (1 - β z)) ≤
      ∑ ω, if Real.exp (L (Z ω)) * (fm p (fun v => (A v, Z v)) ω *
        fm p (fun v => (B v, Z v)) ω) ≤ fm p (fun v => (A v, B v, Z v)) ω * fm p Z ω
      then L (Z ω) * p ω else 0 := by
    rw [hsplit]
    apply Finset.sum_le_sum
    intro z hz
    -- inside one tube the good mass is the tube mass minus the bad mass
    have hcompl : (∑ ω, if Z ω = z then (if Real.exp (L (Z ω)) * (fm p (fun v => (A v, Z v)) ω *
        fm p (fun v => (B v, Z v)) ω) ≤ fm p (fun v => (A v, B v, Z v)) ω * fm p Z ω
        then L (Z ω) * p ω else 0) else 0) =
        L z * (sZ p Z z - ∑ ω, if Z ω = z ∧ bad ω then p ω else 0) := by
      unfold sZ
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hzω : Z ω = z
      · subst hzω
        by_cases hb : bad ω
        · rw [if_pos rfl, if_neg hb, if_pos rfl, if_pos ⟨rfl, hb⟩]
          ring
        · have hg : Real.exp (L (Z ω)) * (fm p (fun v => (A v, Z v)) ω *
              fm p (fun v => (B v, Z v)) ω) ≤ fm p (fun v => (A v, B v, Z v)) ω * fm p Z ω :=
            not_not.mp hb
          rw [if_pos rfl, if_pos hg, if_pos rfl, if_neg (fun h => hb h.2)]
          ring
      · rw [if_neg hzω, if_neg hzω, if_neg (fun h => hzω h.1)]
        ring
    rw [hcompl]
    have hb := htube z hz
    have hLz := hL z
    nlinarith
  linarith

end Submission.Obl.br3_ren_wang.SupercriticalChart.Chart
