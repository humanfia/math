-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Chart/TubeCfg.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.ChartInfoVar

/-!
# The conditional chart configuration of one tube is a weighted configuration

Own code of session x0827. For a finite table `p` (zeros allowed) with a tube label `Z` and
plane-valued chart labels `Pt`, `Ln`, the conditional configuration of a tube `z`
(`sY`, `sw`, `sSp`, `sν` of `ChartInfoVar`) is a `WWCfg` (x0782's weighted configuration)
as soon as the chart labels satisfy the box, separation and incidence conditions on the
support, and the conditional point and line laws are nonconcentrated. The two
nonconcentration conditions are the genuine geometric input; everything else is
bookkeeping.
-/

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.Chart

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_ren_wang.SupercriticalChart.P157.WeightedRobust
  (WWCfg)
open scoped Classical

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable {p : Ω → ℝ} {Z : Ω → Ω} {Pt Ln : Ω → Plane}

theorem sZY_nonneg (hp : ∀ ω, 0 ≤ p ω) (z : Ω) (y : Plane) : 0 ≤ sZY p Z Pt z y :=
  Finset.sum_nonneg fun ω _ => by split_ifs; exact hp ω; exact le_rfl

theorem sZ_nonneg (hp : ∀ ω, 0 ≤ p ω) (z : Ω) : 0 ≤ sZ p Z z :=
  Finset.sum_nonneg fun ω _ => by split_ifs; exact hp ω; exact le_rfl

/-- The chart point masses of a tube add up to the tube mass. -/
theorem sum_sZY_eq (hp : ∀ ω, 0 ≤ p ω) (z : Ω) :
    ∑ y ∈ sY p Z Pt z, sZY p Z Pt z y = sZ p Z z := by
  unfold sZY sZ
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hz : Z ω = z
  · rcases (hp ω).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hmem : Pt ω ∈ sY p Z Pt z :=
        Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, hpos⟩, rfl⟩
      rw [Finset.sum_eq_single (Pt ω)]
      · simp [hz]
      · intro y _ hy
        rw [if_neg]
        rintro ⟨-, h2⟩
        exact hy h2.symm
      · intro h'
        exact absurd hmem h'
  · rw [if_neg hz]
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg]
    rintro ⟨h1, -⟩
    exact hz h1

/-- The incidence masses at a chart point add up to the chart point mass. -/
theorem sum_sZYL_eq (hp : ∀ ω, 0 ≤ p ω) (z : Ω) (y : Plane) :
    ∑ L ∈ sSp p Z Pt Ln z y, sZYL p Z Pt Ln z y L = sZY p Z Pt z y := by
  unfold sZYL sZY
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : Z ω = z ∧ Pt ω = y
  · rcases (hp ω).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hmem : Ln ω ∈ sSp p Z Pt Ln z y :=
        Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2, hpos⟩, rfl⟩
      rw [Finset.sum_eq_single (Ln ω)]
      · simp [h.1, h.2]
      · intro L _ hL
        rw [if_neg]
        rintro ⟨-, -, h3⟩
        exact hL h3.symm
      · intro h'
        exact absurd hmem h'
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro L _
    rw [if_neg]
    rintro ⟨h1, h2, -⟩
    exact h ⟨h1, h2⟩

/-- The conditional configuration of a tube with positive mass is a weighted configuration,
given the chart conditions on the support and the two nonconcentration laws. -/
theorem tube_wwcfg (hp : ∀ ω, 0 ≤ p ω) {σ A K s d : ℝ} (hA : 0 ≤ A) {z : Ω}
    (hz : 0 < sZ p Z z)
    (hbox : ∀ ω, Z ω = z → 0 < p ω → |Pt ω 0| ≤ 1 ∧ |Pt ω 1| ≤ 1)
    (hsep : ∀ ω ω', Z ω = z → Z ω' = z → 0 < p ω → 0 < p ω' → Pt ω ≠ Pt ω' →
      σ ≤ dist (Pt ω) (Pt ω'))
    (hlbox : ∀ ω, Z ω = z → 0 < p ω → |Ln ω 0| ≤ 1 ∧ |Ln ω 1| ≤ 1)
    (hlsep : ∀ ω ω', Z ω = z → Z ω' = z → 0 < p ω → 0 < p ω' → Pt ω = Pt ω' →
      Ln ω ≠ Ln ω' → σ ≤ dist (Ln ω) (Ln ω'))
    (hinc : ∀ ω, Z ω = z → 0 < p ω → |Pt ω 1 - Ln ω 0 * Pt ω 0 - Ln ω 1| ≤ K * σ)
    (hwnc : ∀ (ζ : Plane) (r : ℝ), σ ≤ r → r ≤ 1 →
      ∑ y ∈ (sY p Z Pt z).filter (fun y => dist y ζ ≤ r), sw p Z Pt z y ≤ A * r ^ d)
    (hlnc : ∀ y ∈ sY p Z Pt z, ∀ (ζ : Plane) (r : ℝ), σ ≤ r → r ≤ 1 →
      ∑ L ∈ (sSp p Z Pt Ln z y).filter (fun L => dist L ζ ≤ r), sν p Z Pt Ln z y L ≤
        A * r ^ s) :
    WWCfg σ A K s d (sY p Z Pt z) (sw p Z Pt z) (sSp p Z Pt Ln z) (sν p Z Pt Ln z) := by
  -- a sample of the tube with positive mass
  have hne : (sY p Z Pt z).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 := sum_sZY_eq (Z := Z) (Pt := Pt) hp z
    rw [hempty, Finset.sum_empty] at h0
    linarith
  have hmemY : ∀ y ∈ sY p Z Pt z, ∃ ω, Z ω = z ∧ 0 < p ω ∧ Pt ω = y := by
    intro y hy
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨ω, (Finset.mem_filter.mp hω).2.1, (Finset.mem_filter.mp hω).2.2, rfl⟩
  have hmemL : ∀ y L, L ∈ sSp p Z Pt Ln z y → ∃ ω, Z ω = z ∧ Pt ω = y ∧ 0 < p ω ∧ Ln ω = L := by
    intro y L hL
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hω).2
    exact ⟨ω, h1, h2, h3, rfl⟩
  have hYpos : ∀ y ∈ sY p Z Pt z, 0 < sZY p Z Pt z y := by
    intro y hy
    obtain ⟨ω, hz', hpos, rfl⟩ := hmemY y hy
    exact hz' ▸ sZY_pos hp hpos
  refine
    { A_nonneg := hA
      ne := hne
      box := ?_
      sep := ?_
      wnonneg := ?_
      wtotal := ?_
      wnc := hwnc
      nonneg := ?_
      total := ?_
      lbox := ?_
      lsep := ?_
      inc := ?_
      lnc := hlnc }
  · intro y hy
    obtain ⟨ω, hz', hpos, rfl⟩ := hmemY y hy
    exact hbox ω hz' hpos
  · intro y hy y' hy' hne'
    obtain ⟨ω, hz1, hp1, rfl⟩ := hmemY y hy
    obtain ⟨ω', hz2, hp2, rfl⟩ := hmemY y' hy'
    exact hsep ω ω' hz1 hz2 hp1 hp2 hne'
  · intro y _
    unfold sw
    exact div_nonneg (sZY_nonneg hp z y) hz.le
  · unfold sw
    rw [← Finset.sum_div, sum_sZY_eq hp z, div_self hz.ne']
  · intro y hy L
    unfold sν
    exact div_nonneg (sZYL_nonneg hp z y L) (sZY_nonneg hp z y)
  · intro y hy
    unfold sν
    rw [← Finset.sum_div, sum_sZYL_eq hp z y, div_self (hYpos y hy).ne']
  · intro y _ L hL
    obtain ⟨ω, hz', -, hpos, rfl⟩ := hmemL y L hL
    exact hlbox ω hz' hpos
  · intro y _ L hL L' hL' hne'
    obtain ⟨ω, hz1, hy1, hp1, rfl⟩ := hmemL y L hL
    obtain ⟨ω', hz2, hy2, hp2, rfl⟩ := hmemL y L' hL'
    exact hlsep ω ω' hz1 hz2 hp1 hp2 (hy1.trans hy2.symm) hne'
  · intro y _ L hL
    obtain ⟨ω, hz', rfl, hpos, rfl⟩ := hmemL y L hL
    exact hinc ω hz' hpos

/-- The weight of a set of chart points of a tube is the mass of the samples hitting it. -/
theorem sum_sZY_filter (hp : ∀ ω, 0 ≤ p ω) (z : Ω) (S : Plane → Prop) :
    ∑ y ∈ (sY p Z Pt z).filter S, sZY p Z Pt z y =
      ∑ ω, if Z ω = z ∧ S (Pt ω) then p ω else 0 := by
  unfold sZY
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : Z ω = z ∧ S (Pt ω)
  · rcases (hp ω).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hmem : Pt ω ∈ (sY p Z Pt z).filter S :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h.1, hpos⟩, rfl⟩, h.2⟩
      rw [Finset.sum_eq_single (Pt ω)]
      · simp [h.1, h.2]
      · intro y _ hy
        rw [if_neg]
        rintro ⟨-, h2⟩
        exact hy h2.symm
      · intro h'
        exact absurd hmem h'
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro y hy
    rw [if_neg]
    rintro ⟨h1, h2⟩
    subst h2
    exact h ⟨h1, (Finset.mem_filter.mp hy).2⟩

/-- The line weight of a set of chart lines at a chart point is the mass of the samples
hitting it. -/
theorem sum_sZYL_filter (hp : ∀ ω, 0 ≤ p ω) (z : Ω) (y : Plane) (S : Plane → Prop) :
    ∑ L ∈ (sSp p Z Pt Ln z y).filter S, sZYL p Z Pt Ln z y L =
      ∑ ω, if Z ω = z ∧ Pt ω = y ∧ S (Ln ω) then p ω else 0 := by
  unfold sZYL
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : Z ω = z ∧ Pt ω = y ∧ S (Ln ω)
  · rcases (hp ω).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hmem : Ln ω ∈ (sSp p Z Pt Ln z y).filter S :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h.1, h.2.1, hpos⟩, rfl⟩, h.2.2⟩
      rw [Finset.sum_eq_single (Ln ω)]
      · simp [h.1, h.2.1, h.2.2]
      · intro L _ hL
        rw [if_neg]
        rintro ⟨-, -, h3⟩
        exact hL h3.symm
      · intro h'
        exact absurd hmem h'
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro L hL
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    subst h3
    exact h ⟨h1, h2, (Finset.mem_filter.mp hL).2⟩

/-- The weight of a set of chart points of a tube, as a ratio of sample masses. -/
theorem sum_sw_filter (hp : ∀ ω, 0 ≤ p ω) (z : Ω) (S : Plane → Prop) :
    ∑ y ∈ (sY p Z Pt z).filter S, sw p Z Pt z y =
      (∑ ω, if Z ω = z ∧ S (Pt ω) then p ω else 0) / sZ p Z z := by
  unfold sw
  rw [← Finset.sum_div, sum_sZY_filter hp z S]

/-- The line weight of a set of chart lines at a chart point, as a ratio of sample masses. -/
theorem sum_sν_filter (hp : ∀ ω, 0 ≤ p ω) (z : Ω) (y : Plane) (S : Plane → Prop) :
    ∑ L ∈ (sSp p Z Pt Ln z y).filter S, sν p Z Pt Ln z y L =
      (∑ ω, if Z ω = z ∧ Pt ω = y ∧ S (Ln ω) then p ω else 0) / sZY p Z Pt z y := by
  unfold sν
  rw [← Finset.sum_div, sum_sZYL_filter hp z y S]

/-- The mass of the samples of a tube whose chart point and chart line satisfy a relation.
All conditional masses of a tube are of this form. -/
noncomputable def sMass (p : Ω → ℝ) (Z : Ω → Ω) (Pt Ln : Ω → Plane) (z : Ω)
    (F : Plane → Plane → Prop) : ℝ :=
  ∑ ω, if Z ω = z ∧ F (Pt ω) (Ln ω) then p ω else 0

theorem sZ_eq_sMass (z : Ω) : sZ p Z z = sMass p Z Pt Ln z (fun _ _ => True) := by
  unfold sZ sMass
  apply Finset.sum_congr rfl
  intro ω _
  split_ifs <;> simp_all

theorem sZY_eq_sMass (z : Ω) (y : Plane) :
    sZY p Z Pt z y = sMass p Z Pt Ln z (fun y' _ => y' = y) := by
  unfold sZY sMass
  apply Finset.sum_congr rfl
  intro ω _
  split_ifs <;> simp_all

/-- The weight of a set of chart points of a tube, as a ratio of sample masses. -/
theorem sum_sw_filter' (hp : ∀ ω, 0 ≤ p ω) (z : Ω) (S : Plane → Prop) :
    ∑ y ∈ (sY p Z Pt z).filter S, sw p Z Pt z y =
      sMass p Z Pt Ln z (fun y _ => S y) / sMass p Z Pt Ln z (fun _ _ => True) := by
  rw [sum_sw_filter hp z S, sZ_eq_sMass (Pt := Pt) (Ln := Ln)]
  unfold sMass
  congr 1

/-- The line weight of a set of chart lines at a chart point, as a ratio of sample masses. -/
theorem sum_sν_filter' (hp : ∀ ω, 0 ≤ p ω) (z : Ω) (y : Plane) (S : Plane → Prop) :
    ∑ L ∈ (sSp p Z Pt Ln z y).filter S, sν p Z Pt Ln z y L =
      sMass p Z Pt Ln z (fun y' L => y' = y ∧ S L) / sMass p Z Pt Ln z (fun y' _ => y' = y) := by
  rw [sum_sν_filter hp z y S, sZY_eq_sMass (Ln := Ln)]
  unfold sMass
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  split_ifs <;> simp_all

end Submission.Obl.br3_ren_wang.SupercriticalChart.Chart
