
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Arc
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Chain
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Chart
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.GlueDef
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.GlueSmooth
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Interface
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Transition

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d} {Gα Gβ : Set Disk}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.GlueLocalProps, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Glue.lean:24-39, lib 73afa41051ce.
/-- The sheet, side and level properties of a function `F : Y → ℝ × ℝ × ℝ` on an open set
`O ⊆ Y` (those required of a tube function near a point of the arc). -/
def GlueLocalProps (q : Y → E) (ρ : E → ℝ) (d : C(Disk, Y)) (ad : ArcData d)
    (Gα Gβ : Set Disk) (F : Y → ℝ × ℝ × ℝ) (L : ℝ) (O : Set Y) : Prop :=
  d ⁻¹' O ⊆ Gα ∪ Gβ ∧
    (∀ y ∈ O, (F y).2.2 = 0 → 0 ≤ (F y).1 → (F y).1 ≤ L → ∃ z ∈ Gα, d z = y) ∧
    (∀ y ∈ O, (F y).2.1 = 0 → 0 ≤ (F y).1 → (F y).1 ≤ L → ∃ z ∈ Gβ, d z = y) ∧
    (∀ y ∈ O, ρ (q y) = 0 ↔ ((F y).1 = 0 ∨ (F y).1 = L)) ∧
    (∀ z ∈ Gα, d z ∈ O → (F (d z)).2.2 = 0 ∧
      (0 < (F (d z)).2.1 ↔ (ad.eα.symm z : ℂ).im < 0) ∧
      ((F (d z)).2.1 = 0 ↔ (ad.eα.symm z : ℂ).im = 0) ∧
      0 ≤ (F (d z)).1 ∧ (F (d z)).1 ≤ L) ∧
    (∀ z ∈ Gβ, d z ∈ O → (F (d z)).2.1 = 0 ∧
      (0 < (F (d z)).2.2 ↔ 0 < (ad.eβ.symm z : ℂ).im) ∧
      ((F (d z)).2.2 = 0 ↔ (ad.eβ.symm z : ℂ).im = 0) ∧
      0 ≤ (F (d z)).1 ∧ (F (d z)).1 ≤ L)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.GlueLocalProps.mono, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Glue.lean:42-49, lib 73afa41051ce.
omit [T2Space Y] in
/-- The local properties pass to smaller sets. -/
theorem GlueLocalProps.mono {F : Y → ℝ × ℝ × ℝ} {L : ℝ} {O O' : Set Y}
    (h : GlueLocalProps q ρ d ad Gα Gβ F L O) (hsub : O' ⊆ O) :
    GlueLocalProps q ρ d ad Gα Gβ F L O' := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact ⟨fun z hz => h0 (hsub hz), fun y hy => h1 y (hsub hy), fun y hy => h2 y (hsub hy),
    fun y hy => h3 y (hsub hy), fun z hz hdz => h4 z hz (hsub hdz),
    fun z hz hdz => h5 z hz (hsub hdz)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.glueLocalProps_of_tubeChart, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Glue.lean:52-93, lib 73afa41051ce.
omit [T2Space Y] in
/-- **Local properties from one tube chart**: if, on `O ⊆ C.O`, the `b`- and `c`-coordinates of
`F` have the signs of those of the tube chart `C`, the sheet side of `C` is where
`0 ≤ F.1 ≤ L`, and the level is where `F.1 ∈ {0, L}`, then `F` has the local properties
on `O`. -/
theorem glueLocalProps_of_tubeChart (hG : ArcNbhds ad Gα Gβ) (C : TubeChart q ρ d ad Gα Gβ)
    {F : Y → ℝ × ℝ × ℝ} {L : ℝ} {O : Set Y} (hOC : O ⊆ C.O)
    (hsign : ∀ y ∈ O, (0 < (F y).2.1 ↔ 0 < (C.Φ (q y)).2.1) ∧
      ((F y).2.1 = 0 ↔ (C.Φ (q y)).2.1 = 0) ∧
      (0 < (F y).2.2 ↔ 0 < (C.Φ (q y)).2.2) ∧ ((F y).2.2 = 0 ↔ (C.Φ (q y)).2.2 = 0))
    (hside : ∀ y ∈ O, 0 ≤ (F y).1 → (F y).1 ≤ L → C.kind.side C.w (C.Φ (q y)).1)
    (hside' : ∀ y ∈ O, C.kind.side C.w (C.Φ (q y)).1 → 0 ≤ (F y).1 ∧ (F y).1 ≤ L)
    (hlevel : ∀ y ∈ O, ρ (q y) = 0 ↔ ((F y).1 = 0 ∨ (F y).1 = L)) :
    GlueLocalProps q ρ d ad Gα Gβ F L O := by
  refine ⟨?_, ?_, ?_, hlevel, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ d ⁻¹' C.O := hOC hz
    rw [C.preimage_eq] at hz'
    rcases hz' with h | h
    · exact Or.inl (C.U_sub h)
    · exact Or.inr (C.V_sub h)
  · intro y hy hc h0 hL
    obtain ⟨z, hz, rfl⟩ :=
      (C.sheet_α y (hOC hy)).mpr ⟨((hsign y hy).2.2.2).mp hc, hside y hy h0 hL⟩
    exact ⟨z, C.U_sub hz, rfl⟩
  · intro y hy hb h0 hL
    obtain ⟨z, hz, rfl⟩ :=
      (C.sheet_β y (hOC hy)).mpr ⟨((hsign y hy).2.1).mp hb, hside y hy h0 hL⟩
    exact ⟨z, C.V_sub hz, rfl⟩
  · intro z hz hdz
    have hzU : z ∈ C.U := TubeChart.mem_U_of_mem hG hz (hOC hdz)
    have hs := (C.sheet_α (d z) (hOC hdz)).mp ⟨z, hzU, rfl⟩
    obtain ⟨hsg1, hsg2, -, hsg4⟩ := hsign (d z) hdz
    obtain ⟨hα1, hα2⟩ := C.side_α z hzU
    exact ⟨hsg4.mpr hs.1, hsg1.trans hα1, hsg2.trans hα2, (hside' _ hdz hs.2).1,
      (hside' _ hdz hs.2).2⟩
  · intro z hz hdz
    have hzV : z ∈ C.V := TubeChart.mem_V_of_mem hG hz (hOC hdz)
    have hs := (C.sheet_β (d z) (hOC hdz)).mp ⟨z, hzV, rfl⟩
    obtain ⟨-, hsg2, hsg3, hsg4⟩ := hsign (d z) hdz
    obtain ⟨hβ1, hβ2⟩ := C.side_β z hzV
    exact ⟨hsg2.mpr hs.1, hsg3.trans hβ1, hsg4.trans hβ2, (hside' _ hdz hs.2).1,
      (hside' _ hdz hs.2).2⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.glue_weighted_pos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Glue.lean:95-105, lib 73afa41051ce.
/-- A nonnegative weighted sum, with positive total weight, of positive numbers is positive. -/
theorem glue_weighted_pos {ι : Type*} {S : Finset ι} {w f : ι → ℝ}
    (hw : ∀ k ∈ S, 0 ≤ w k) (hW : 0 < ∑ k ∈ S, w k) (hf : ∀ k ∈ S, 0 < f k) :
    0 < ∑ k ∈ S, w k * f k := by
  obtain ⟨i, hi, hwi⟩ : ∃ i ∈ S, 0 < w i := by
    by_contra h
    have h' : ∀ k ∈ S, w k ≤ 0 := fun k hk => not_lt.mp fun hk' => h ⟨k, hk, hk'⟩
    have : ∑ k ∈ S, w k ≤ 0 := Finset.sum_nonpos h'
    linarith
  exact Finset.sum_pos' (fun k hk => mul_nonneg (hw k hk) (hf k hk).le)
    ⟨i, hi, mul_pos hwi (hf i hi)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.glue_weighted_sign, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Glue.lean:107-139, lib 73afa41051ce.
/-- **Signs of weighted averages**: a weighted average (nonnegative weights with positive sum)
of numbers having all the same sign as `f k₀` has the sign of `f k₀`. -/
theorem glue_weighted_sign {ι : Type*} {S : Finset ι} {w f : ι → ℝ} {k₀ : ι}
    (hw : ∀ k ∈ S, 0 ≤ w k) (hW : 0 < ∑ k ∈ S, w k)
    (hf : ∀ k ∈ S, (0 < f k ↔ 0 < f k₀) ∧ (f k = 0 ↔ f k₀ = 0)) :
    (0 < (∑ k ∈ S, w k)⁻¹ * ∑ k ∈ S, w k * f k ↔ 0 < f k₀) ∧
    ((∑ k ∈ S, w k)⁻¹ * ∑ k ∈ S, w k * f k = 0 ↔ f k₀ = 0) := by
  have hWi : 0 < (∑ k ∈ S, w k)⁻¹ := inv_pos.mpr hW
  rw [mul_pos_iff_of_pos_left hWi, mul_eq_zero, or_iff_right hWi.ne']
  rcases lt_trichotomy (f k₀) 0 with h | h | h
  · have hneg : ∀ k ∈ S, 0 < -f k := by
      intro k hk
      have h1 := hf k hk
      have h2 : ¬ 0 < f k := fun h' => absurd (h1.1.mp h') (not_lt.mpr h.le)
      have h3 : f k ≠ 0 := fun h' => h.ne (h1.2.mp h')
      have h4 : f k < 0 := lt_of_le_of_ne (not_lt.mp h2) h3
      linarith
    have hv := glue_weighted_pos hw hW hneg
    simp only [mul_neg, Finset.sum_neg_distrib] at hv
    constructor
    · constructor
      · intro h'; linarith
      · intro h'; linarith
    · constructor
      · intro h'; linarith
      · intro h'; linarith
  · have hz : ∑ k ∈ S, w k * f k = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [(hf k hk).2.mpr h, mul_zero]
    rw [hz, h]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have hpos : ∀ k ∈ S, 0 < f k := fun k hk => (hf k hk).1.mpr h
    have hv := glue_weighted_pos hw hW hpos
    exact ⟨⟨fun _ => h, fun _ => hv⟩, ⟨fun h' => by linarith, fun h' => by linarith⟩⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d} {Gα Gβ : Set Disk}
namespace ChainData
variable (c : ChainData q ρ d ad Gα Gβ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.glue_snd_fst, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Glue.lean:146-150, lib 73afa41051ce.
omit [T2Space Y] in
/-- The `b`-coordinate of a weighted average of reparametrized chart maps. -/
theorem glue_snd_fst (S : Finset ℕ) (x : E) :
    ((∑ k ∈ S, c.χ k x)⁻¹ • ∑ k ∈ S, c.χ k x • c.chartMap k x).2.1 =
      (∑ k ∈ S, c.χ k x)⁻¹ * ∑ k ∈ S, c.χ k x * ((c.D k).Φ x).2.1 := by
  simp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_sum, Prod.fst_sum, smul_eq_mul, chartMap]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.glue_snd_snd, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Glue.lean:153-157, lib 73afa41051ce.
omit [T2Space Y] in
/-- The `c`-coordinate of a weighted average of reparametrized chart maps. -/
theorem glue_snd_snd (S : Finset ℕ) (x : E) :
    ((∑ k ∈ S, c.χ k x)⁻¹ • ∑ k ∈ S, c.χ k x • c.chartMap k x).2.2 =
      (∑ k ∈ S, c.χ k x)⁻¹ * ∑ k ∈ S, c.χ k x * ((c.D k).Φ x).2.2 := by
  simp only [Prod.smul_snd, Prod.snd_sum, smul_eq_mul, chartMap]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.eventually_F_fst_mem_Ioo, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Glue.lean:159-172, lib 73afa41051ce.
/-- Near an interior point `γ s` of the arc, the `a`-coordinate of the glued function lies in
`(0, L)`. -/
theorem eventually_F_fst_mem_Ioo (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hG : ArcNbhds ad Gα Gβ) {s : unitInterval} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    ∀ᶠ y in 𝓝 (ad.γ s), 0 < (c.F y).1 ∧ (c.F y).1 < c.L := by
  have hγ0 : (c.F (ad.γ 0)).1 < (c.F (ad.γ s)).1 :=
    c.γ_mono hG (unitInterval.pos_iff_ne_zero.mpr hs0)
  have hγ1 : (c.F (ad.γ s)).1 < (c.F (ad.γ 1)).1 :=
    c.γ_mono hG (unitInterval.lt_one_iff_ne_one.mpr hs1)
  rw [c.F_γ_zero hd hG] at hγ0
  rw [c.F_γ_one hd hG] at hγ1
  have hcont : ContinuousAt (fun y => (c.F y).1) (ad.γ s) :=
    continuous_fst.continuousAt.comp (c.continuousAt_F hq.continuous s)
  exact hcont.eventually_mem (Ioo_mem_nhds hγ0 hγ1)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.glueLocalProps_interior, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Glue.lean:174-209, lib 73afa41051ce.
/-- **Local properties near an interior point of the arc.** -/
theorem glueLocalProps_interior (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hG : ArcNbhds ad Gα Gβ) {s : unitInterval} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    ∃ O : Set Y, IsOpen O ∧ ad.γ s ∈ O ∧ GlueLocalProps q ρ d ad Gα Gβ c.F c.L O := by
  obtain ⟨k₀, hk₀, -⟩ := c.exists_pos s
  have hk₀O : ad.γ s ∈ (c.D k₀).O := (c.mem_active.mp hk₀).2
  have h1 := c.eventually_F_eq hq.continuous s
  have h2 : ∀ᶠ y in 𝓝 (ad.γ s), ∀ k ∈ c.active s,
      (0 < ((c.D k).Φ (q y)).2.1 ↔ 0 < ((c.D k₀).Φ (q y)).2.1) ∧
      (((c.D k).Φ (q y)).2.1 = 0 ↔ ((c.D k₀).Φ (q y)).2.1 = 0) ∧
      (0 < ((c.D k).Φ (q y)).2.2 ↔ 0 < ((c.D k₀).Φ (q y)).2.2) ∧
      (((c.D k).Φ (q y)).2.2 = 0 ↔ ((c.D k₀).Φ (q y)).2.2 = 0) :=
    (eventually_all_finset _).mpr fun k hk =>
      TubeChart.eventually_sign hq hd hG hs0 hs1 (c.mem_active.mp hk).2 hk₀O
  have h3 := (c.D k₀).eventually_side hq.continuous hd hG hs0 hs1 hk₀O
  have h4 := c.eventually_F_fst_mem_Ioo hq hd hG hs0 hs1
  obtain ⟨O, hO, hOo, hsO⟩ := eventually_nhds_iff.mp (h1.and (h2.and (h3.and h4)))
  refine ⟨O, hOo, hsO, ?_⟩
  refine glueLocalProps_of_tubeChart hG (c.D k₀) (fun y hy => (hO y hy).2.2.1.1) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨⟨-, hW, hF⟩, hsg, -, -⟩ := hO y hy
    rw [hF, c.glue_snd_fst, c.glue_snd_snd]
    have hw : ∀ k ∈ c.active s, 0 ≤ c.χ k (q y) := fun k _ => c.χ_nonneg k _
    obtain ⟨hb1, hb2⟩ := glue_weighted_sign (f := fun k => ((c.D k).Φ (q y)).2.1) (k₀ := k₀)
      hw hW (fun k hk => ⟨(hsg k hk).1, (hsg k hk).2.1⟩)
    obtain ⟨hc1, hc2⟩ := glue_weighted_sign (f := fun k => ((c.D k).Φ (q y)).2.2) (k₀ := k₀)
      hw hW (fun k hk => ⟨(hsg k hk).2.2.1, (hsg k hk).2.2.2⟩)
    exact ⟨hb1, hb2, hc1, hc2⟩
  · intro y hy _ _
    exact (hO y hy).2.2.1.2.1
  · intro y hy _
    exact ⟨(hO y hy).2.2.2.1.le, (hO y hy).2.2.2.2.le⟩
  · intro y hy
    obtain ⟨-, -, ⟨-, -, hρ⟩, hpos, hlt⟩ := hO y hy
    exact ⟨fun h => absurd h hρ,
      fun h => h.elim (fun h' => absurd h' hpos.ne') (fun h' => absurd h' hlt.ne)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.eventually_F_eq_single, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Glue.lean:211-222, lib 73afa41051ce.
/-- Near a point `γ s` with a single active chart `D k`, the glued function is the
reparametrized chart map of `D k`. -/
theorem eventually_F_eq_single (hq : IsLocalHomeomorph q) {s : unitInterval} {k : ℕ}
    (hs : c.active s = {k}) :
    ∀ᶠ y in 𝓝 (ad.γ s), y ∈ (c.D k).O ∧ c.F y = c.chartMap k (q y) := by
  have h1 := c.eventually_F_eq hq.continuous s
  rw [hs] at h1
  filter_upwards [h1] with y hy
  obtain ⟨hmem, hW, hFy⟩ := hy
  simp only [Finset.sum_singleton] at hW hFy
  refine ⟨hmem k (Finset.mem_singleton_self k), ?_⟩
  rw [hFy, smul_smul, inv_mul_cancel₀ hW.ne', one_smul]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.glueLocalProps_zero, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Glue.lean:224-268, lib 73afa41051ce.
/-- **Local properties near the start `γ 0` of the arc.** -/
theorem glueLocalProps_zero (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hG : ArcNbhds ad Gα Gβ) :
    ∃ O : Set Y, IsOpen O ∧ ad.γ 0 ∈ O ∧ GlueLocalProps q ρ d ad Gα Gβ c.F c.L O := by
  have h1 := c.eventually_F_eq_single hq c.active_zero
  have h4 : ∀ᶠ y in 𝓝 (ad.γ 0), (c.F y).1 < c.L := by
    have hcont : ContinuousAt (fun y => (c.F y).1) (ad.γ 0) :=
      continuous_fst.continuousAt.comp (c.continuousAt_F hq.continuous 0)
    have h0 : (c.F (ad.γ 0)).1 < c.L := by rw [c.F_γ_zero hd hG]; exact c.L_pos hd hG
    exact hcont.eventually_mem (Iio_mem_nhds h0)
  obtain ⟨O, hO, hOo, hsO⟩ := eventually_nhds_iff.mp (h1.and h4)
  refine ⟨O, hOo, hsO, ?_⟩
  obtain ⟨hkind, -⟩ := TubeChart.kind_of_γ_zero hd hG c.start_mem
  have hmono : StrictMono (c.G 0) := strictMono_of_deriv_pos (c.G_deriv_pos 0)
  have hw0 : c.G 0 (c.D 0).w = 0 := c.G_start
  have hF1 : ∀ y ∈ O, (c.F y).1 = c.G 0 ((c.D 0).Φ (q y)).1 := fun y hy =>
    congrArg Prod.fst (hO y hy).1.2
  refine glueLocalProps_of_tubeChart hG (c.D 0) (fun y hy => (hO y hy).1.1) ?_ ?_ ?_ ?_
  · intro y hy
    rw [(hO y hy).1.2]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
  · intro y hy h0 _
    rw [hkind]
    change (c.D 0).w ≤ _
    rw [hF1 y hy, ← hw0] at h0
    exact hmono.le_iff_le.mp h0
  · intro y hy hside
    rw [hkind] at hside
    change (c.D 0).w ≤ _ at hside
    refine ⟨?_, (hO y hy).2.le⟩
    rw [hF1 y hy, ← hw0]
    exact hmono.monotone hside
  · intro y hy
    have hlt : c.G 0 ((c.D 0).Φ (q y)).1 < c.L := hF1 y hy ▸ (hO y hy).2
    rw [(c.D 0).level y (hO y hy).1.1, hkind]
    change _ = (c.D 0).w ↔ _
    rw [hF1 y hy]
    constructor
    · intro h
      left
      rw [h, hw0]
    · rintro (h | h)
      · rw [← hw0] at h
        exact hmono.injective h
      · exact absurd h hlt.ne

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.glueLocalProps_one, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Glue.lean:270-313, lib 73afa41051ce.
/-- **Local properties near the end `γ 1` of the arc.** -/
theorem glueLocalProps_one (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hG : ArcNbhds ad Gα Gβ) :
    ∃ O : Set Y, IsOpen O ∧ ad.γ 1 ∈ O ∧ GlueLocalProps q ρ d ad Gα Gβ c.F c.L O := by
  have h1 := c.eventually_F_eq_single hq c.active_one
  have h4 : ∀ᶠ y in 𝓝 (ad.γ 1), 0 < (c.F y).1 := by
    have hcont : ContinuousAt (fun y => (c.F y).1) (ad.γ 1) :=
      continuous_fst.continuousAt.comp (c.continuousAt_F hq.continuous 1)
    have h0 : 0 < (c.F (ad.γ 1)).1 := by rw [c.F_γ_one hd hG]; exact c.L_pos hd hG
    exact hcont.eventually_mem (Ioi_mem_nhds h0)
  obtain ⟨O, hO, hOo, hsO⟩ := eventually_nhds_iff.mp (h1.and h4)
  refine ⟨O, hOo, hsO, ?_⟩
  obtain ⟨hkind, -⟩ := TubeChart.kind_of_γ_one hd hG c.finish_mem
  have hmono : StrictMono (c.G c.n) := strictMono_of_deriv_pos (c.G_deriv_pos c.n)
  have hwL : c.G c.n (c.D c.n).w = c.L := rfl
  have hF1 : ∀ y ∈ O, (c.F y).1 = c.G c.n ((c.D c.n).Φ (q y)).1 := fun y hy =>
    congrArg Prod.fst (hO y hy).1.2
  refine glueLocalProps_of_tubeChart hG (c.D c.n) (fun y hy => (hO y hy).1.1) ?_ ?_ ?_ ?_
  · intro y hy
    rw [(hO y hy).1.2]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
  · intro y hy _ hL
    rw [hkind]
    change _ ≤ (c.D c.n).w
    rw [hF1 y hy, ← hwL] at hL
    exact hmono.le_iff_le.mp hL
  · intro y hy hside
    rw [hkind] at hside
    change _ ≤ (c.D c.n).w at hside
    refine ⟨(hO y hy).2.le, ?_⟩
    rw [hF1 y hy, ← hwL]
    exact hmono.monotone hside
  · intro y hy
    have hpos : 0 < c.G c.n ((c.D c.n).Φ (q y)).1 := hF1 y hy ▸ (hO y hy).2
    rw [(c.D c.n).level y (hO y hy).1.1, hkind]
    change _ = (c.D c.n).w ↔ _
    rw [hF1 y hy, ← hwL]
    constructor
    · intro h
      right
      rw [h]
    · rintro (h | h)
      · exact absurd h hpos.ne'
      · exact hmono.injective h

end ChainData
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d} {Gα Gβ : Set Disk}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.exists_local_props, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Glue.lean:317-338, lib 73afa41051ce.
/-- **Sheets, sides and level of the glued function near the arc.** -/
theorem ChainData.exists_local_props (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hG : ArcNbhds ad Gα Gβ) (c : ChainData q ρ d ad Gα Gβ) (s : unitInterval) :
    ∃ O : Set Y, IsOpen O ∧ ad.γ s ∈ O ∧ d ⁻¹' O ⊆ Gα ∪ Gβ ∧
      (∀ y ∈ O, (c.F y).2.2 = 0 → 0 ≤ (c.F y).1 → (c.F y).1 ≤ c.L → ∃ z ∈ Gα, d z = y) ∧
      (∀ y ∈ O, (c.F y).2.1 = 0 → 0 ≤ (c.F y).1 → (c.F y).1 ≤ c.L → ∃ z ∈ Gβ, d z = y) ∧
      (∀ y ∈ O, ρ (q y) = 0 ↔ ((c.F y).1 = 0 ∨ (c.F y).1 = c.L)) ∧
      (∀ z ∈ Gα, d z ∈ O → (c.F (d z)).2.2 = 0 ∧
        (0 < (c.F (d z)).2.1 ↔ (ad.eα.symm z : ℂ).im < 0) ∧
        ((c.F (d z)).2.1 = 0 ↔ (ad.eα.symm z : ℂ).im = 0) ∧
        0 ≤ (c.F (d z)).1 ∧ (c.F (d z)).1 ≤ c.L) ∧
      (∀ z ∈ Gβ, d z ∈ O → (c.F (d z)).2.1 = 0 ∧
        (0 < (c.F (d z)).2.2 ↔ 0 < (ad.eβ.symm z : ℂ).im) ∧
        ((c.F (d z)).2.2 = 0 ↔ (ad.eβ.symm z : ℂ).im = 0) ∧
        0 ≤ (c.F (d z)).1 ∧ (c.F (d z)).1 ≤ c.L) := by
  by_cases hs0 : s = 0
  · subst hs0
    exact c.glueLocalProps_zero hq hd hG
  by_cases hs1 : s = 1
  · subst hs1
    exact c.glueLocalProps_one hq hd hG
  exact c.glueLocalProps_interior hq hd hG hs0 hs1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.exists_tubeFunction, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Glue.lean:340-354, lib 73afa41051ce.
/-- **Gluing**: a chain of tube charts gives a tube function. -/
theorem ChainData.exists_tubeFunction (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hG : ArcNbhds ad Gα Gβ) (c : ChainData q ρ d ad Gα Gβ) :
    ∃ (F : Y → ℝ × ℝ × ℝ) (L : ℝ), TubeFunction q ρ d ad Gα Gβ F L := by
  refine ⟨c.F, c.L, ⟨c.L_pos hd hG, fun s => ?_, c.γ_mono hG, c.F_γ_zero hd hG,
    c.F_γ_one hd hG, fun s => ?_⟩⟩
  · obtain ⟨k, hk, hpos⟩ := c.exists_pos s
    rw [c.F_γ hG s (c.mem_active.mp hk).1 hpos]
    rfl
  · obtain ⟨O₁, hO₁, hs₁, hsm⟩ := c.exists_smoothChartOn hq hd hG s
    obtain ⟨O₂, hO₂, hs₂, hlp⟩ := c.exists_local_props hq hd hG s
    obtain ⟨hinj, θ, hθ⟩ := hsm.mono hq (hO₁.inter hO₂) inter_subset_left
    have hlp' : GlueLocalProps q ρ d ad Gα Gβ c.F c.L (O₁ ∩ O₂) :=
      GlueLocalProps.mono hlp inter_subset_right
    exact ⟨O₁ ∩ O₂, hO₁.inter hO₂, ⟨hs₁, hs₂⟩, hinj, ⟨θ, hθ⟩, hlp'⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

end
