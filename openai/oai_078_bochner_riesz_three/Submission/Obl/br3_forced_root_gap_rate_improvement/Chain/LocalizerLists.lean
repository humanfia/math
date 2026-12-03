import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.Resampled
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricFamily
import Submission.Obl.br3_forced_root_gap_rate_improvement.TimeRefinement

/-!
# The localizer of a site from its incoming key

The incoming key of a site is its buffered grid label at its own time `t` and velocity depth
`u - h`; the geometric localizer of a cut at `r ≤ t` with smaller depth `b* ≤ u - h` is the
coarse label (time box at depth `r`, velocity cell at `ε^b*`, transported position cell at
`ε^(r+b*)`).  The fine key determines the coarse label up to a list of size depending only
on `C` (`localizerLabel_mem_keyList`, `card_localizerKeyList_le`): the time box exactly
(dyadic refinement), each velocity coordinate within `64 C` fine meshes, each position
coordinate within `224 C` (the anchor of the coarse box is within `(3/2) ε^r` of the key's time).
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open Submission.Lib.BR3PacketAssembly
open Submission.Lib.BR3PacketCut (complexColumnGrid complexColumns transportBufferWidth)

/-- A translated floor index locates its point within half a mesh of the cell midpoint. -/
theorem abs_sub_floor_cell_mid {x w o : ℝ} (hw : 0 < w) :
    |x - (((⌊x / w - o⌋ : ℤ) : ℝ) + o + 1 / 2) * w| ≤ w / 2 := by
  have h1 := Int.floor_le (x / w - o)
  have h2 := Int.lt_floor_add_one (x / w - o)
  have h3 : x = (x / w) * w := by field_simp
  rw [abs_le]
  constructor <;> nlinarith

/-- The coarse index of a point known within `E` of a reference. -/
noncomputable def coarseRange (W m E : ℝ) : Finset ℤ := Finset.Icc ⌊(m - E) / W⌋ ⌊(m + E) / W⌋

theorem floor_mem_coarseRange {x m E W : ℝ} (hW : 0 < W) (h : |x - m| ≤ E) :
    ⌊x / W⌋ ∈ coarseRange W m E := floor_div_mem_Icc hW h

theorem card_coarseRange_le {m E W : ℝ} (hW : 0 < W) (hE : 0 ≤ E) :
    (coarseRange W m E).card ≤ ⌊2 * E / W⌋₊ + 2 := card_Icc_floor_le hW hE

/-- The midpoint reference of a translated grid index. -/
noncomputable def cellMid (w : ℝ) (j : Fin 16) (i : ℤ) : ℝ := ((i : ℝ) + (j : ℕ) / 16 + 1 / 2) * w

/-- The key's velocity and position meshes. -/
noncomputable def keyVelMesh (ε C u : ℝ) : ℝ := 64 * (C * ε ^ u)
noncomputable def keyPosMesh (ε C t u : ℝ) : ℝ := 64 * (2 * C * ε ^ (t + u))

/-- The depth-`r` time box recovered from a key time (a depth-`t` box center). -/
noncomputable def keyCoarseBox (ε r t : ℝ) (τ : ℝ) : ℤ :=
  ⌊τ * (2 : ℝ) ^ TimeBoxes.exponent ε t⌋ /
    (2 : ℤ) ^ (TimeBoxes.exponent ε t - TimeBoxes.exponent ε r)

/-- **The localizer list of a key.** -/
noncomputable def localizerKeyList (ε C r t u b : ℝ) (j : Fin 16) (κ : ℝ × (Fin 4 → ℤ)) :
    Finset Cut.LocalizerGridLabel :=
  let wv := keyVelMesh ε C u
  let wx := keyPosMesh ε C t u
  let anchor := Cut.nominalGridAnchor ε r (keyCoarseBox ε r t κ.1)
  let mv0 := cellMid wv j (κ.2 0)
  let mv1 := cellMid wv j (κ.2 1)
  let mx0 := cellMid wx j (κ.2 2) + (anchor - κ.1) * mv0
  let mx1 := cellMid wx j (κ.2 3) + (anchor - κ.1) * mv1
  let Ex := wx / 2 + (3 / 4) * ε ^ r * wv
  ({keyCoarseBox ε r t κ.1} : Finset ℤ) ×ˢ
    ((coarseRange (ε ^ b) mv0 (wv / 2) ×ˢ coarseRange (ε ^ b) mv1 (wv / 2)) ×ˢ
      (coarseRange (ε ^ r * ε ^ b) mx0 Ex ×ˢ coarseRange (ε ^ r * ε ^ b) mx1 Ex))

theorem center_box_floor (n : ℕ) (k : ℤ) :
    ⌊TimeBoxes.center n k * (2 : ℝ) ^ n⌋ = k := by
  unfold TimeBoxes.center
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_mul_cancel₀ _ h2.ne', Int.floor_eq_iff]
  constructor <;> push_cast <;> linarith

/-- The anchor of the coarse box is within `(3/2) ε^r` of the key time. -/
theorem abs_anchor_sub_keyTime_le {ε r t c : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hr : 0 ≤ r)
    (hrt : r ≤ t) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    |Cut.nominalGridAnchor ε r (TimeBoxes.box (TimeBoxes.exponent ε r) c) -
      TimeBoxes.center (TimeBoxes.exponent ε t) (TimeBoxes.box (TimeBoxes.exponent ε t) c)| ≤
        (3 / 2) * ε ^ r := by
  set nr := TimeBoxes.exponent ε r
  set nt := TimeBoxes.exponent ε t
  set cr := TimeBoxes.center nr (TimeBoxes.box nr c)
  set ct := TimeBoxes.center nt (TimeBoxes.box nt c)
  have hwr : 1 / (2 : ℝ) ^ nr ≤ ε ^ r := TimeBoxes.width_le hε r
  have hwt : 1 / (2 : ℝ) ^ nt ≤ ε ^ t := TimeBoxes.width_le hε t
  have hεtr : ε ^ t ≤ ε ^ r := Real.rpow_le_rpow_of_exponent_ge hε hε1.le hrt
  have hr1 := TimeBoxes.dist_center_le nr hc
  have ht1 := TimeBoxes.dist_center_le nt hc
  have hcr : |c - cr| ≤ ε ^ r / 2 := by
    refine hr1.trans ?_
    have : (1 / 2 : ℝ) / (2 : ℝ) ^ nr = (1 / 2) * (1 / (2 : ℝ) ^ nr) := by ring
    rw [this]; linarith
  have hct : |c - ct| ≤ ε ^ r / 2 := by
    refine ht1.trans ?_
    have : (1 / 2 : ℝ) / (2 : ℝ) ^ nt = (1 / 2) * (1 / (2 : ℝ) ^ nt) := by ring
    rw [this]; linarith
  have hcrmem : cr ∈ Set.Icc (0 : ℝ) 1 := TimeBoxes.center_mem nr hc
  have hanchor : |Cut.nominalGridAnchor ε r (TimeBoxes.box nr c) - cr| ≤ ε ^ r / 2 := by
    unfold Cut.nominalGridAnchor
    change |Cut.NominalAnchor.containedAnchor (ε ^ r) cr - cr| ≤ ε ^ r / 2
    unfold Cut.NominalAnchor.containedAnchor
    have hεr : 0 < ε ^ r := Real.rpow_pos_of_pos hε r
    have hεr1 : ε ^ r ≤ 1 := Real.rpow_le_one hε.le hε1.le hr
    have hcr0 := hcrmem.1
    have hcr1 := hcrmem.2
    rcases le_total cr (ε ^ r / 2) with h1 | h1
    · rw [min_eq_left (by linarith), max_eq_left h1, abs_le]
      constructor <;> linarith
    · rcases le_total cr (1 - ε ^ r / 2) with h2 | h2
      · rw [min_eq_left h2, max_eq_right h1, sub_self, abs_zero]; positivity
      · rw [min_eq_right h2, max_eq_right (by linarith), abs_le]
        constructor <;> linarith
  rw [abs_le] at hcr hct hanchor ⊢
  constructor <;> linarith [hcr.1, hcr.2, hct.1, hct.2, hanchor.1, hanchor.2]

/-- **The localizer label of a site lies in the list of its key.** -/
theorem localizerLabel_mem_keyList (S : PacketSystem) {C r u b : ℝ} (hε : 0 < S.ε)
    (hε1 : S.ε < 1) (hC : 0 < C) (hr : 0 ≤ r) (hrt : r ≤ S.t) (hb : 0 ≤ b) (j : Fin 16)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (W Y : E2) :
    Cut.nominalGridLocalizerLabel S.ε r (S.ε ^ b) c W Y ∈
      localizerKeyList S.ε C r S.t u b j (PacketSystem.bufferedKey S C S.t u j c W Y) := by
  set nr := TimeBoxes.exponent S.ε r
  set nt := TimeBoxes.exponent S.ε S.t
  set wv := keyVelMesh S.ε C u with hwv
  set wx := keyPosMesh S.ε C S.t u with hwx
  have hwv0 : 0 < wv := by rw [hwv]; unfold keyVelMesh; positivity
  have hwx0 : 0 < wx := by rw [hwx]; unfold keyPosMesh; positivity
  set ct := TimeBoxes.center nt (TimeBoxes.box nt c) with hct
  have hκ1 : (PacketSystem.bufferedKey S C S.t u j c W Y).1 = ct := rfl
  -- the coarse time box
  have hbox : keyCoarseBox S.ε r S.t ct = TimeBoxes.box nr c := by
    unfold keyCoarseBox
    rw [hct, center_box_floor, timeBox_at_earlier_depth hε hε1 hrt c]
  set A := Cut.nominalGridAnchor S.ε r (TimeBoxes.box nr c) with hA
  have hAct : |A - ct| ≤ (3 / 2) * S.ε ^ r :=
    abs_anchor_sub_keyTime_le hε hε1 hr hrt hc
  -- the key columns
  set Ytr := PacketSystem.earlierPosition S S.t c W Y with hYtr
  have hk0 : (PacketSystem.bufferedKey S C S.t u j c W Y).2 0 =
      ⌊(planeComplex W).re / wv - ((j : ℕ) : ℝ) / 16⌋ := rfl
  have hk1 : (PacketSystem.bufferedKey S C S.t u j c W Y).2 1 =
      ⌊(planeComplex W).im / wv - ((j : ℕ) : ℝ) / 16⌋ := rfl
  have hk2 : (PacketSystem.bufferedKey S C S.t u j c W Y).2 2 =
      ⌊(planeComplex Ytr).re / wx - ((j : ℕ) : ℝ) / 16⌋ := rfl
  have hk3 : (PacketSystem.bufferedKey S C S.t u j c W Y).2 3 =
      ⌊(planeComplex Ytr).im / wx - ((j : ℕ) : ℝ) / 16⌋ := rfl
  have hv0 : |(planeComplex W).re - cellMid wv j ((PacketSystem.bufferedKey S C S.t u j c W Y).2 0)|
      ≤ wv / 2 := by rw [hk0]; exact abs_sub_floor_cell_mid hwv0
  have hv1 : |(planeComplex W).im - cellMid wv j ((PacketSystem.bufferedKey S C S.t u j c W Y).2 1)|
      ≤ wv / 2 := by rw [hk1]; exact abs_sub_floor_cell_mid hwv0
  have hx0 : |(planeComplex Ytr).re - cellMid wx j ((PacketSystem.bufferedKey S C S.t u j c W Y).2 2)|
      ≤ wx / 2 := by rw [hk2]; exact abs_sub_floor_cell_mid hwx0
  have hx1 : |(planeComplex Ytr).im - cellMid wx j ((PacketSystem.bufferedKey S C S.t u j c W Y).2 3)|
      ≤ wx / 2 := by rw [hk3]; exact abs_sub_floor_cell_mid hwx0
  -- the transported coarse position
  have hYtr : Y + (A - c) • W = Ytr + (A - ct) • W := by
    have hec : PacketSystem.earlierCenter S S.t c = ct := rfl
    rw [hYtr]; unfold PacketSystem.earlierPosition; rw [hec]
    module
  have hpos : ∀ (f : ℂ → ℝ) (hf : ∀ z w : ℂ, f (z + w) = f z + f w)
      (hfs : ∀ (a : ℝ) (z : ℂ), f (a • z) = a * f z),
      f (planeComplex (Y + (A - c) • W)) = f (planeComplex Ytr) + (A - ct) * f (planeComplex W) := by
    intro f hf hfs
    rw [hYtr, map_add, map_smul, hf, hfs]
  have hpre := hpos Complex.re (fun z w => Complex.add_re z w)
    (fun a z => by simp)
  have hpim := hpos Complex.im (fun z w => Complex.add_im z w)
    (fun a z => by simp)
  have hεr : 0 < S.ε ^ r := Real.rpow_pos_of_pos hε r
  have herr : ∀ {p v mp mv : ℝ}, |p - mp| ≤ wx / 2 → |v - mv| ≤ wv / 2 →
      |(p + (A - ct) * v) - (mp + (A - ct) * mv)| ≤ wx / 2 + (3 / 4) * S.ε ^ r * wv := by
    intro p v mp mv hp hv
    have h1 : (p + (A - ct) * v) - (mp + (A - ct) * mv) = (p - mp) + (A - ct) * (v - mv) := by ring
    rw [h1]
    calc |(p - mp) + (A - ct) * (v - mv)| ≤ |p - mp| + |A - ct| * |v - mv| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ wx / 2 + (3 / 2 * S.ε ^ r) * (wv / 2) := by
          apply add_le_add hp
          exact mul_le_mul hAct hv (abs_nonneg _) (by positivity)
      _ = wx / 2 + (3 / 4) * S.ε ^ r * wv := by ring
  -- membership
  unfold localizerKeyList Cut.nominalGridLocalizerLabel
  simp only [hκ1, hbox]
  rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_product, Finset.mem_product,
    Finset.mem_product]
  refine ⟨rfl, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact floor_mem_coarseRange (Real.rpow_pos_of_pos hε b) hv0
  · exact floor_mem_coarseRange (Real.rpow_pos_of_pos hε b) hv1
  · show ⌊(planeComplex (Y + (A - c) • W)).re / (S.ε ^ r * S.ε ^ b)⌋ ∈ _
    rw [hpre]
    exact floor_mem_coarseRange (by positivity) (herr hx0 hv0)
  · show ⌊(planeComplex (Y + (A - c) • W)).im / (S.ε ^ r * S.ε ^ b)⌋ ∈ _
    rw [hpim]
    exact floor_mem_coarseRange (by positivity) (herr hx1 hv1)

/-- **The size of the localizer list.** -/
theorem card_localizerKeyList_le {ε C r t u b : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 < C)
    (hrt : r ≤ t) (hbu : b ≤ u) (j : Fin 16) (κ : ℝ × (Fin 4 → ℤ)) :
    (localizerKeyList ε C r t u b j κ).card ≤
      ((⌊64 * C⌋₊ + 2) * (⌊64 * C⌋₊ + 2)) * ((⌊224 * C⌋₊ + 2) * (⌊224 * C⌋₊ + 2)) := by
  have hεb : 0 < ε ^ b := Real.rpow_pos_of_pos hε b
  have hεr : 0 < ε ^ r := Real.rpow_pos_of_pos hε r
  have hwv : 0 ≤ keyVelMesh ε C u := by unfold keyVelMesh; positivity
  have hwx : 0 ≤ keyPosMesh ε C t u := by unfold keyPosMesh; positivity
  have hub : ε ^ u ≤ ε ^ b := Real.rpow_le_rpow_of_exponent_ge hε hε1 hbu
  have hvel : ⌊2 * (keyVelMesh ε C u / 2) / ε ^ b⌋₊ ≤ ⌊64 * C⌋₊ := by
    apply Nat.floor_mono
    rw [div_le_iff₀ hεb]
    unfold keyVelMesh
    nlinarith
  have htu : ε ^ (t + u) ≤ ε ^ r * ε ^ b := by
    rw [← Real.rpow_add hε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  have hpos : ⌊2 * (keyPosMesh ε C t u / 2 + (3 / 4) * ε ^ r * keyVelMesh ε C u) /
      (ε ^ r * ε ^ b)⌋₊ ≤ ⌊224 * C⌋₊ := by
    apply Nat.floor_mono
    rw [div_le_iff₀ (by positivity)]
    unfold keyPosMesh keyVelMesh
    have h1 : C * ε ^ u * ε ^ r ≤ C * (ε ^ r * ε ^ b) := by
      rw [mul_assoc, mul_comm (ε ^ u)]; exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hub hεr.le) hC.le
    nlinarith
  unfold localizerKeyList
  simp only
  rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_product,
    Finset.card_product, Finset.card_product]
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul
    · exact (card_coarseRange_le hεb (by positivity)).trans (by omega)
    · exact (card_coarseRange_le hεb (by positivity)).trans (by omega)
  · apply Nat.mul_le_mul
    · exact (card_coarseRange_le (by positivity) (by positivity)).trans (by omega)
    · exact (card_coarseRange_le (by positivity) (by positivity)).trans (by omega)

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
