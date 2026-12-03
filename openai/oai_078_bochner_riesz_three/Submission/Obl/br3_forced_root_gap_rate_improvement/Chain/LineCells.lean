import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.LocalizerLists
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.LineGridCoarsening

/-!
# Local and global line cells of a candidate atom

Inside a geometric localizer with nominal anchor `Cr`, velocity `VJ` and position `XJ`, a local
atom `(Vi, Xi)` is the global line with velocity `VA = VJ + ε^b Vi` through `XJ + ε^(r+b) Xi` at
time `Cr`.  Its local line cell (the parent's `sourceKey` at the site's local time box, meshes
`ε^a`, `ε^(a+t-r)/2`, arbitrary offsets) and its global line cell on the incoming grid
(`lineCell`, meshes `64 C ε^(a+b)`, `128 C ε^(t+a+b)`, shift `j`) determine each other up to
lists of size depending only on `C` (`globalCell_mem_list`, `localCell_mem_list`).

First the dyadic time boxes: a time known within `E` of a reference lies in a box range of size
`⌊2 E 2^n⌋ + 2`, and `ε^s / 2 ≤ 2^-(exponent ε s)` (`half_le_width`).
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open Submission.Lib.BR3PacketAssembly
open Submission.Obl.br3_packet_preliminary_rate (cellIdx)

/-- The width of a dyadic time box is at least half the natural one. -/
theorem half_le_width {e s : ℝ} (he : 0 < e) (he1 : e < 1) (hs : 0 ≤ s) :
    e ^ s / 2 ≤ 1 / (2 : ℝ) ^ TimeBoxes.exponent e s := by
  set x := s * Real.logb 2 (1 / e) with hx
  have hlog : 0 ≤ Real.logb 2 (1 / e) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ he]; linarith)
  have hx0 : 0 ≤ x := mul_nonneg hs hlog
  have hceil : (TimeBoxes.exponent e s : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have h2x : (2 : ℝ) ^ x = (1 / e) ^ s := by
    rw [hx, mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr he)]
  have hpow : (2 : ℝ) ^ TimeBoxes.exponent e s ≤ 2 * (1 / e) ^ s := by
    rw [← Real.rpow_natCast, ← h2x]
    calc (2 : ℝ) ^ (TimeBoxes.exponent e s : ℝ) ≤ (2 : ℝ) ^ (x + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil.le
      _ = 2 * (2 : ℝ) ^ x := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have hes : 0 < e ^ s := Real.rpow_pos_of_pos he s
  have hinv : (1 / e) ^ s = 1 / e ^ s := by rw [one_div, Real.inv_rpow he.le, one_div]
  rw [hinv] at hpow
  have h2 : (0 : ℝ) < 2 ^ TimeBoxes.exponent e s := by positivity
  rw [le_div_iff₀ h2]
  calc e ^ s / 2 * 2 ^ TimeBoxes.exponent e s ≤ e ^ s / 2 * (2 * (1 / e ^ s)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 1 := by field_simp

/-- The box range of a time known within `E` of `m`. -/
noncomputable def boxRange (n : ℕ) (m E : ℝ) : Finset ℤ :=
  Finset.Icc (min ⌊(m - E) * (2 : ℝ) ^ n⌋ ((2 : ℤ) ^ n - 1))
    (min ⌊(m + E) * (2 : ℝ) ^ n⌋ ((2 : ℤ) ^ n - 1))

theorem box_mem_boxRange (n : ℕ) {x m E : ℝ} (h : |x - m| ≤ E) :
    TimeBoxes.box n x ∈ boxRange n m E := by
  have h' := abs_le.mp h
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  unfold TimeBoxes.box boxRange
  rw [Finset.mem_Icc]
  constructor
  · exact min_le_min (Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) h2.le)) le_rfl
  · exact min_le_min (Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) h2.le)) le_rfl

theorem card_boxRange_le (n : ℕ) {m E : ℝ} (hE : 0 ≤ E) :
    (boxRange n m E).card ≤ ⌊2 * E * (2 : ℝ) ^ n⌋₊ + 2 := by
  unfold boxRange
  rw [Int.card_Icc]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := Int.floor_le ((m + E) * (2 : ℝ) ^ n)
  have h3 := Int.lt_floor_add_one ((m - E) * (2 : ℝ) ^ n)
  have h4 : ((⌊(m + E) * (2 : ℝ) ^ n⌋ - ⌊(m - E) * (2 : ℝ) ^ n⌋ - 1 : ℤ) : ℝ) ≤
      2 * E * (2 : ℝ) ^ n := by push_cast; nlinarith
  have h5 : ⌊(m + E) * (2 : ℝ) ^ n⌋ - ⌊(m - E) * (2 : ℝ) ^ n⌋ - 1 ≤ ⌊2 * E * (2 : ℝ) ^ n⌋ :=
    Int.le_floor.mpr h4
  have h6 : (⌊2 * E * (2 : ℝ) ^ n⌋₊ : ℤ) = ⌊2 * E * (2 : ℝ) ^ n⌋ :=
    Int.natCast_floor_eq_floor (by positivity)
  have hmono : ⌊(m - E) * (2 : ℝ) ^ n⌋ ≤ ⌊(m + E) * (2 : ℝ) ^ n⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) h2.le)
  -- `min · (2^n - 1)` shrinks the interval
  have hmin : min ⌊(m + E) * (2 : ℝ) ^ n⌋ ((2 : ℤ) ^ n - 1) -
      min ⌊(m - E) * (2 : ℝ) ^ n⌋ ((2 : ℤ) ^ n - 1) ≤
      ⌊(m + E) * (2 : ℝ) ^ n⌋ - ⌊(m - E) * (2 : ℝ) ^ n⌋ := by
    rcases le_total ⌊(m - E) * (2 : ℝ) ^ n⌋ ((2 : ℤ) ^ n - 1) with ha | ha <;>
      rcases le_total ⌊(m + E) * (2 : ℝ) ^ n⌋ ((2 : ℤ) ^ n - 1) with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb] <;> omega
  omega

theorem shifted_floor_mem {x m E w o : ℝ} (hw : 0 < w) (h : |x - m| ≤ E) :
    ⌊x / w - o⌋ ∈ coarseRange w (m - o * w) E := by
  have h1 : x / w - o = (x - o * w) / w := by field_simp
  rw [h1]
  apply floor_mem_coarseRange hw
  have h2 : x - o * w - (m - o * w) = x - m := by ring
  rw [h2]; exact h

/-- The local time box of a site (local time `(c - Cr)/ε^r + 1/2`, depth `t - r`). -/
noncomputable def localBox (ε t r Cr c : ℝ) : ℤ :=
  TimeBoxes.box (TimeBoxes.exponent ε (t - r)) ((c - Cr) / ε ^ r + 1 / 2)

/-- The decoded local line cell (the parent's `(box, sourceKey)`). -/
noncomputable def localCellOf (ε t r Cr a : ℝ) (ov ox : ℤ → E2) (Vi Xi : E2) (c : ℝ) :
    ℤ × ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (localBox ε t r Cr c, Cut.lineGridKey (ε ^ a) (ε ^ (a + (t - r)) / 2)
    (ov (localBox ε t r Cr c)) (ox (localBox ε t r Cr c)) Vi
    (Xi + (TimeBoxes.center (TimeBoxes.exponent ε (t - r)) (localBox ε t r Cr c) - 1 / 2) • Vi))

/-- The global velocity and root-time position of a local atom. -/
noncomputable def globalVel (ε b : ℝ) (VJ Vi : E2) : E2 := VJ + ε ^ b • Vi
noncomputable def globalPos (ε r b Cr : ℝ) (VJ XJ Vi Xi : E2) : E2 :=
  XJ + ε ^ (r + b) • Xi + (1 / 2 - Cr) • globalVel ε b VJ Vi

/-- **The global line cells compatible with a local line cell.** -/
noncomputable def globalCellList (S : PacketSystem) (C r b a Cr : ℝ) (j : Fin 16) (VJ XJ : E2)
    (ov ox : ℤ → E2) (F : ℤ × ((ℤ × ℤ) × (ℤ × ℤ))) : Finset (ℝ × (Fin 4 → ℤ)) :=
  let ε := S.ε
  let t := S.t
  let nl := TimeBoxes.exponent ε (t - r)
  let nt := TimeBoxes.exponent ε t
  let bl := TimeBoxes.center nl F.1
  let wv := keyVelMesh ε C (a + b)
  let wx := keyPosMesh ε C t (a + b)
  let Vref := VJ + ε ^ b • (ov F.1 + Cut.rootGridMidpoint (ε ^ a) F.2.1)
  let Viref := ov F.1 + Cut.rootGridMidpoint (ε ^ a) F.2.1
  let Qref := ox F.1 + Cut.rootGridMidpoint (ε ^ (a + (t - r)) / 2) F.2.2
  let Pref := fun τ : ℝ => XJ + ε ^ (r + b) • Qref + (τ - Cr) • VJ +
    ((τ - Cr) - ε ^ r * (bl - 1 / 2)) • (ε ^ b • Viref)
  let o : ℝ := ((j : ℕ) : ℝ) / 16
  ((boxRange nt (Cr + ε ^ r * (bl - 1 / 2)) (ε ^ t / 2)).image (TimeBoxes.center nt)).biUnion
    fun τ => ({τ} : Finset ℝ) ×ˢ Fintype.piFinset fun i : Fin 4 =>
      if i = 0 then coarseRange wv (Vref 0 - o * wv) (ε ^ (a + b) / 2)
      else if i = 1 then coarseRange wv (Vref 1 - o * wv) (ε ^ (a + b) / 2)
      else if i = 2 then coarseRange wx (Pref τ 0 - o * wx) ((3 / 4) * ε ^ (t + (a + b)))
      else coarseRange wx (Pref τ 1 - o * wx) ((3 / 4) * ε ^ (t + (a + b)))

theorem abs_sub_floor_mid {x w : ℝ} (hw : 0 < w) : |x - w * ((⌊x / w⌋ : ℝ) + 1 / 2)| ≤ w / 2 := by
  have h := abs_sub_floor_cell_mid (x := x) (w := w) (o := 0) hw
  simp only [sub_zero, add_zero] at h
  rwa [mul_comm] at h

/-- Each coordinate of a vector lies within half a mesh of its cell midpoint. -/
theorem abs_sub_cellMid_coord {h : ℝ} (hh : 0 < h) (x o : E2) (i : Fin 2) :
    |(x - (o + Cut.rootGridMidpoint h (cellIdx h (x - o)))) i| ≤ h / 2 := by
  have e : (x - (o + Cut.rootGridMidpoint h (cellIdx h (x - o)))) i =
      (x - o) i - Cut.rootGridMidpoint h (cellIdx h (x - o)) i := by
    simp only [PiLp.sub_apply, PiLp.add_apply]; ring
  rw [e]
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [Cut.rootGridMidpoint_zero]
    exact abs_sub_floor_mid hh
  · simp only [Fin.mk_one]
    rw [Cut.rootGridMidpoint_one]
    exact abs_sub_floor_mid hh

/-- The site's local time is within `ε^t / 2` of the centre of its local box, in global time. -/
theorem abs_sub_localCenter_le {ε t r Cr c : ℝ} (hε : 0 < ε) (hcl : (c - Cr) / ε ^ r + 1 / 2 ∈
    Set.Icc (0 : ℝ) 1) :
    |c - (Cr + ε ^ r * (TimeBoxes.center (TimeBoxes.exponent ε (t - r))
      (localBox ε t r Cr c) - 1 / 2))| ≤ ε ^ t / 2 := by
  set nl := TimeBoxes.exponent ε (t - r)
  have hεr : 0 < ε ^ r := Real.rpow_pos_of_pos hε r
  have h1 := TimeBoxes.dist_center_le nl hcl
  have hw := TimeBoxes.width_le hε (t - r)
  set cl := (c - Cr) / ε ^ r + 1 / 2 with hcldef
  have hid : c - (Cr + ε ^ r * (TimeBoxes.center nl (localBox ε t r Cr c) - 1 / 2)) =
      ε ^ r * (cl - TimeBoxes.center nl (TimeBoxes.box nl cl)) := by
    have : localBox ε t r Cr c = TimeBoxes.box nl cl := rfl
    rw [this, hcldef]
    field_simp
    ring
  rw [hid, abs_mul, abs_of_pos hεr]
  have hεt : ε ^ r * ε ^ (t - r) = ε ^ t := by rw [← Real.rpow_add hε]; congr 1; ring
  calc ε ^ r * |cl - TimeBoxes.center nl (TimeBoxes.box nl cl)| ≤ ε ^ r * ((1 / 2) / 2 ^ nl) :=
        mul_le_mul_of_nonneg_left h1 hεr.le
    _ = ε ^ r * (1 / 2 ^ nl) / 2 := by ring
    _ ≤ ε ^ r * ε ^ (t - r) / 2 := by gcongr
    _ = ε ^ t / 2 := by rw [hεt]

/-- **The global line cell lies in the list of the local line cell.** -/
theorem globalCell_mem_list (S : PacketSystem) {C r b a Cr : ℝ} (hε : 0 < S.ε)
    (hε1 : S.ε < 1) (hC : 0 < C) (j : Fin 16) (VJ XJ : E2) (ov ox : ℤ → E2) (Vi Xi : E2)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hcl : (c - Cr) / S.ε ^ r + 1 / 2 ∈ Set.Icc (0 : ℝ) 1) :
    lineCell S C (a + b) j c (globalVel S.ε b VJ Vi) (globalPos S.ε r b Cr VJ XJ Vi Xi) ∈
      globalCellList S C r b a Cr j VJ XJ ov ox (localCellOf S.ε S.t r Cr a ov ox Vi Xi c) := by
  set ε := S.ε with hεdef
  set t := S.t with htdef
  set nl := TimeBoxes.exponent ε (t - r)
  set nt := TimeBoxes.exponent ε t
  set kl := localBox ε t r Cr c with hkl
  set bl := TimeBoxes.center nl kl with hbl
  set τ := PacketSystem.earlierCenter S S.t c with hτ
  have hτdef : τ = TimeBoxes.center nt (TimeBoxes.box nt c) := rfl
  set VA := globalVel ε b VJ Vi with hVA
  set XA := globalPos ε r b Cr VJ XJ Vi Xi with hXA
  have hεr : 0 < ε ^ r := Real.rpow_pos_of_pos hε r
  have hεb : 0 < ε ^ b := Real.rpow_pos_of_pos hε b
  have hεa : 0 < ε ^ a := Real.rpow_pos_of_pos hε a
  have hwv : 0 < keyVelMesh ε C (a + b) := by unfold keyVelMesh; positivity
  have hwx : 0 < keyPosMesh ε C t (a + b) := by unfold keyPosMesh; positivity
  -- the time
  have hcτ : |c - τ| ≤ ε ^ t / 2 := by
    rw [hτdef]
    refine (TimeBoxes.dist_center_le nt hc).trans ?_
    have hw := TimeBoxes.width_le hε t
    have : (1 / 2 : ℝ) / 2 ^ nt = (1 / 2 ^ nt) / 2 := by ring
    rw [this]; linarith
  have hcm := abs_sub_localCenter_le (t := t) hε hcl
  have hbr : |(τ - Cr) - ε ^ r * (bl - 1 / 2)| ≤ ε ^ t := by
    have h1 : (τ - Cr) - ε ^ r * (bl - 1 / 2) = (τ - c) + (c - (Cr + ε ^ r * (bl - 1 / 2))) := by
      ring
    rw [h1]
    calc |(τ - c) + (c - (Cr + ε ^ r * (bl - 1 / 2)))| ≤ |τ - c| + |c - (Cr + ε ^ r * (bl - 1 / 2))| :=
          abs_add_le _ _
      _ ≤ ε ^ t / 2 + ε ^ t / 2 := by rw [abs_sub_comm]; exact add_le_add hcτ hcm
      _ = ε ^ t := by ring
  -- the cell decompositions
  set Viref := ov kl + Cut.rootGridMidpoint (ε ^ a) (cellIdx (ε ^ a) (Vi - ov kl)) with hViref
  set Q := Xi + (bl - 1 / 2) • Vi with hQ
  have hmesh : 0 < ε ^ (a + (t - r)) / 2 := by positivity
  set Qref := ox kl + Cut.rootGridMidpoint (ε ^ (a + (t - r)) / 2)
    (cellIdx (ε ^ (a + (t - r)) / 2) (Q - ox kl)) with hQref
  have hVi : ∀ i : Fin 2, |(Vi - Viref) i| ≤ ε ^ a / 2 := abs_sub_cellMid_coord hεa Vi (ov kl)
  have hQi : ∀ i : Fin 2, |(Q - Qref) i| ≤ ε ^ (a + (t - r)) / 2 / 2 :=
    abs_sub_cellMid_coord hmesh Q (ox kl)
  -- the global position along the line at the key time
  have hP : XA + (τ - 1 / 2) • VA - (XJ + ε ^ (r + b) • Qref + (τ - Cr) • VJ +
      ((τ - Cr) - ε ^ r * (bl - 1 / 2)) • (ε ^ b • Viref)) =
      ε ^ (r + b) • (Q - Qref) + ((τ - Cr) - ε ^ r * (bl - 1 / 2)) • (ε ^ b • (Vi - Viref)) := by
    rw [hXA, hVA, hQ]
    unfold globalPos globalVel
    rw [Real.rpow_add hε r b]
    module
  have hV : VA - (VJ + ε ^ b • Viref) = ε ^ b • (Vi - Viref) := by
    rw [hVA]; unfold globalVel; module
  have hεsum : ε ^ (r + b) * (ε ^ (a + (t - r)) / 2 / 2) + ε ^ t * (ε ^ b * (ε ^ a / 2)) =
      (3 / 4) * ε ^ (t + (a + b)) := by
    have e1 : ε ^ (r + b) * ε ^ (a + (t - r)) = ε ^ (t + (a + b)) := by
      rw [← Real.rpow_add hε]; congr 1; ring
    have e2 : ε ^ t * (ε ^ b * ε ^ a) = ε ^ (t + (a + b)) := by
      rw [← Real.rpow_add hε, ← Real.rpow_add hε]; congr 1; ring
    nlinarith [e1, e2]
  have hPi : ∀ i : Fin 2, |(XA + (τ - 1 / 2) • VA) i - (XJ + ε ^ (r + b) • Qref + (τ - Cr) • VJ +
      ((τ - Cr) - ε ^ r * (bl - 1 / 2)) • (ε ^ b • Viref)) i| ≤ (3 / 4) * ε ^ (t + (a + b)) := by
    intro i
    have h1 := congrFun (congrArg (fun v : E2 => (v : Fin 2 → ℝ)) hP) i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 ⊢
    rw [h1]
    have hq := hQi i
    have hv := hVi i
    simp only [PiLp.sub_apply] at hq hv
    calc |ε ^ (r + b) * (Q i - Qref i) +
          ((τ - Cr) - ε ^ r * (bl - 1 / 2)) * (ε ^ b * (Vi i - Viref i))|
        ≤ ε ^ (r + b) * |Q i - Qref i| +
          |(τ - Cr) - ε ^ r * (bl - 1 / 2)| * (ε ^ b * |Vi i - Viref i|) := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε _), abs_of_pos hεb]
      _ ≤ ε ^ (r + b) * (ε ^ (a + (t - r)) / 2 / 2) + ε ^ t * (ε ^ b * (ε ^ a / 2)) := by
          gcongr
      _ = (3 / 4) * ε ^ (t + (a + b)) := hεsum
  have hVcoord : ∀ i : Fin 2, |VA i - (VJ + ε ^ b • Viref) i| ≤ ε ^ (a + b) / 2 := by
    intro i
    have h1 := congrFun (congrArg (fun v : E2 => (v : Fin 2 → ℝ)) hV) i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 ⊢
    rw [h1, abs_mul, abs_of_pos hεb]
    have hv := hVi i
    simp only [PiLp.sub_apply] at hv
    calc ε ^ b * |Vi i - Viref i| ≤ ε ^ b * (ε ^ a / 2) := by gcongr
      _ = ε ^ (a + b) / 2 := by rw [Real.rpow_add hε]; ring
  -- membership
  rw [lineCell_eq]
  unfold globalCellList
  dsimp only
  rw [Finset.mem_biUnion]
  refine ⟨τ, Finset.mem_image.mpr ⟨TimeBoxes.box nt c, box_mem_boxRange nt hcm, rfl⟩, ?_⟩
  rw [Finset.mem_product, Finset.mem_singleton, Fintype.mem_piFinset]
  refine ⟨rfl, fun i => ?_⟩
  fin_cases i
  · show ⌊(planeComplex VA).re / keyVelMesh ε C (a + b) - ((j : ℕ) : ℝ) / 16⌋ ∈
      coarseRange (keyVelMesh ε C (a + b))
        ((VJ + ε ^ b • Viref) 0 - ((j : ℕ) : ℝ) / 16 * keyVelMesh ε C (a + b)) (ε ^ (a + b) / 2)
    rw [planeComplex_re]
    exact shifted_floor_mem hwv (hVcoord 0)
  · show ⌊(planeComplex VA).im / keyVelMesh ε C (a + b) - ((j : ℕ) : ℝ) / 16⌋ ∈
      coarseRange (keyVelMesh ε C (a + b))
        ((VJ + ε ^ b • Viref) 1 - ((j : ℕ) : ℝ) / 16 * keyVelMesh ε C (a + b)) (ε ^ (a + b) / 2)
    rw [planeComplex_im]
    exact shifted_floor_mem hwv (hVcoord 1)
  · show ⌊(planeComplex (XA + (τ - 1 / 2) • VA)).re / keyPosMesh ε C t (a + b) -
        ((j : ℕ) : ℝ) / 16⌋ ∈
      coarseRange (keyPosMesh ε C t (a + b))
        ((XJ + ε ^ (r + b) • Qref + (τ - Cr) • VJ +
          ((τ - Cr) - ε ^ r * (bl - 1 / 2)) • (ε ^ b • Viref)) 0 -
          ((j : ℕ) : ℝ) / 16 * keyPosMesh ε C t (a + b)) ((3 / 4) * ε ^ (t + (a + b)))
    rw [planeComplex_re]
    exact shifted_floor_mem hwx (hPi 0)
  · show ⌊(planeComplex (XA + (τ - 1 / 2) • VA)).im / keyPosMesh ε C t (a + b) -
        ((j : ℕ) : ℝ) / 16⌋ ∈
      coarseRange (keyPosMesh ε C t (a + b))
        ((XJ + ε ^ (r + b) • Qref + (τ - Cr) • VJ +
          ((τ - Cr) - ε ^ r * (bl - 1 / 2)) • (ε ^ b • Viref)) 1 -
          ((j : ℕ) : ℝ) / 16 * keyPosMesh ε C t (a + b)) ((3 / 4) * ε ^ (t + (a + b)))
    rw [planeComplex_im]
    exact shifted_floor_mem hwx (hPi 1)

/-- **The local line cells compatible with a global line cell.** -/
noncomputable def localCellList (S : PacketSystem) (C r b a Cr : ℝ) (j : Fin 16) (VJ XJ : E2)
    (ov ox : ℤ → E2) (G : ℝ × (Fin 4 → ℤ)) : Finset (ℤ × ((ℤ × ℤ) × (ℤ × ℤ))) :=
  let ε := S.ε
  let t := S.t
  let nl := TimeBoxes.exponent ε (t - r)
  let wv := keyVelMesh ε C (a + b)
  let wx := keyPosMesh ε C t (a + b)
  let τ := G.1
  let mv0 := cellMid wv j (G.2 0)
  let mv1 := cellMid wv j (G.2 1)
  let mx0 := cellMid wx j (G.2 2)
  let mx1 := cellMid wx j (G.2 3)
  let Ex := (wx / 2 + ε ^ t * (wv / 2)) / ε ^ (r + b)
  (boxRange nl ((τ - Cr) / ε ^ r + 1 / 2) (ε ^ (t - r) / 2)).biUnion fun kl =>
    let sk := Cr + ε ^ r * (TimeBoxes.center nl kl - 1 / 2)
    ({kl} : Finset ℤ) ×ˢ
      ((coarseRange (ε ^ a) ((mv0 - VJ 0) / ε ^ b - ov kl 0) (wv / (2 * ε ^ b)) ×ˢ
        coarseRange (ε ^ a) ((mv1 - VJ 1) / ε ^ b - ov kl 1) (wv / (2 * ε ^ b))) ×ˢ
      (coarseRange (ε ^ (a + (t - r)) / 2)
          ((mx0 + (sk - τ) * mv0 - XJ 0 - (sk - Cr) * VJ 0) / ε ^ (r + b) - ox kl 0) Ex ×ˢ
        coarseRange (ε ^ (a + (t - r)) / 2)
          ((mx1 + (sk - τ) * mv1 - XJ 1 - (sk - Cr) * VJ 1) / ε ^ (r + b) - ox kl 1) Ex))

/-- **The local line cell lies in the list of the global line cell.** -/
theorem localCell_mem_list (S : PacketSystem) {C r b a Cr : ℝ} (hε : 0 < S.ε)
    (hε1 : S.ε < 1) (hC : 0 < C) (j : Fin 16) (VJ XJ : E2) (ov ox : ℤ → E2) (Vi Xi : E2)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hcl : (c - Cr) / S.ε ^ r + 1 / 2 ∈ Set.Icc (0 : ℝ) 1) :
    localCellOf S.ε S.t r Cr a ov ox Vi Xi c ∈
      localCellList S C r b a Cr j VJ XJ ov ox
        (lineCell S C (a + b) j c (globalVel S.ε b VJ Vi) (globalPos S.ε r b Cr VJ XJ Vi Xi)) := by
  set ε := S.ε with hεdef
  set t := S.t with htdef
  set nl := TimeBoxes.exponent ε (t - r)
  set nt := TimeBoxes.exponent ε t
  set kl := localBox ε t r Cr c with hkl
  set bl := TimeBoxes.center nl kl with hbl
  set τ := PacketSystem.earlierCenter S S.t c with hτ
  have hτdef : τ = TimeBoxes.center nt (TimeBoxes.box nt c) := rfl
  set VA := globalVel ε b VJ Vi with hVA
  set XA := globalPos ε r b Cr VJ XJ Vi Xi with hXA
  set wv := keyVelMesh ε C (a + b) with hwvdef
  set wx := keyPosMesh ε C t (a + b) with hwxdef
  have hεr : 0 < ε ^ r := Real.rpow_pos_of_pos hε r
  have hεb : 0 < ε ^ b := Real.rpow_pos_of_pos hε b
  have hεa : 0 < ε ^ a := Real.rpow_pos_of_pos hε a
  have hεrb : 0 < ε ^ (r + b) := Real.rpow_pos_of_pos hε _
  have hwv : 0 < wv := by rw [hwvdef]; unfold keyVelMesh; positivity
  have hwx : 0 < wx := by rw [hwxdef]; unfold keyPosMesh; positivity
  have hcτ : |c - τ| ≤ ε ^ t / 2 := by
    rw [hτdef]
    refine (TimeBoxes.dist_center_le nt hc).trans ?_
    have hw := TimeBoxes.width_le hε t
    have : (1 / 2 : ℝ) / 2 ^ nt = (1 / 2 ^ nt) / 2 := by ring
    rw [this]; linarith
  have hcm := abs_sub_localCenter_le (t := t) hε hcl
  set sk := Cr + ε ^ r * (bl - 1 / 2) with hsk
  have hskτ : |sk - τ| ≤ ε ^ t := by
    have h1 : sk - τ = (c - τ) - (c - sk) := by ring
    rw [h1]
    calc |(c - τ) - (c - sk)| ≤ |c - τ| + |c - sk| := abs_sub _ _
      _ ≤ ε ^ t / 2 + ε ^ t / 2 := add_le_add hcτ hcm
      _ = ε ^ t := by ring
  -- the global cell columns
  set P := XA + (τ - 1 / 2) • VA with hP
  set o : ℝ := ((j : ℕ) : ℝ) / 16 with ho
  have hk0 : |VA 0 - cellMid wv j ⌊VA 0 / wv - o⌋| ≤ wv / 2 := abs_sub_floor_cell_mid hwv
  have hk1 : |VA 1 - cellMid wv j ⌊VA 1 / wv - o⌋| ≤ wv / 2 := abs_sub_floor_cell_mid hwv
  have hk2 : |P 0 - cellMid wx j ⌊P 0 / wx - o⌋| ≤ wx / 2 := abs_sub_floor_cell_mid hwx
  have hk3 : |P 1 - cellMid wx j ⌊P 1 / wx - o⌋| ≤ wx / 2 := abs_sub_floor_cell_mid hwx
  -- velocity and position of the local line
  have hVi : ∀ i : Fin 2, Vi i = (VA i - VJ i) / ε ^ b := by
    intro i
    rw [hVA]; unfold globalVel
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hQ : ∀ i : Fin 2, (Xi + (bl - 1 / 2) • Vi) i =
      ((P i + (sk - τ) * VA i) - XJ i - (sk - Cr) * VJ i) / ε ^ (r + b) := by
    intro i
    rw [hP, hXA, hVA, hsk]
    unfold globalPos globalVel
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Real.rpow_add hε r b]
    field_simp
    ring
  have hvel : ∀ (m : ℝ) (i : Fin 2), |VA i - m| ≤ wv / 2 →
      |Vi i - ov kl i - ((m - VJ i) / ε ^ b - ov kl i)| ≤ wv / (2 * ε ^ b) := by
    intro m i hm
    rw [hVi i]
    have h1 : (VA i - VJ i) / ε ^ b - ov kl i - ((m - VJ i) / ε ^ b - ov kl i) =
        (VA i - m) / ε ^ b := by field_simp; ring
    rw [h1, abs_div, abs_of_pos hεb, div_le_div_iff₀ hεb (by positivity)]
    nlinarith
  have hpos : ∀ (i : Fin 2) (mx m : ℝ), |P i - mx| ≤ wx / 2 → |VA i - m| ≤ wv / 2 →
      |(P i + (sk - τ) * VA i - XJ i - (sk - Cr) * VJ i) / ε ^ (r + b) - ox kl i -
        ((mx + (sk - τ) * m - XJ i - (sk - Cr) * VJ i) / ε ^ (r + b) - ox kl i)| ≤
        (wx / 2 + ε ^ t * (wv / 2)) / ε ^ (r + b) := by
    intro i mx m hx hm
    have h1 : (P i + (sk - τ) * VA i - XJ i - (sk - Cr) * VJ i) / ε ^ (r + b) - ox kl i -
        ((mx + (sk - τ) * m - XJ i - (sk - Cr) * VJ i) / ε ^ (r + b) - ox kl i) =
        ((P i - mx) + (sk - τ) * (VA i - m)) / ε ^ (r + b) := by field_simp; ring
    rw [h1, abs_div, abs_of_pos hεrb, div_le_div_iff₀ hεrb hεrb]
    apply mul_le_mul_of_nonneg_right _ hεrb.le
    calc |(P i - mx) + (sk - τ) * (VA i - m)| ≤ |P i - mx| + |sk - τ| * |VA i - m| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ wx / 2 + ε ^ t * (wv / 2) := by gcongr
  -- membership
  rw [lineCell_eq]
  unfold localCellList
  dsimp only
  rw [Finset.mem_biUnion]
  refine ⟨kl, ?_, ?_⟩
  · have h1 : |(c - Cr) / ε ^ r + 1 / 2 - ((τ - Cr) / ε ^ r + 1 / 2)| ≤ ε ^ (t - r) / 2 := by
      have h2 : (c - Cr) / ε ^ r + 1 / 2 - ((τ - Cr) / ε ^ r + 1 / 2) = (c - τ) / ε ^ r := by
        field_simp; ring
      rw [h2, abs_div, abs_of_pos hεr, div_le_iff₀ hεr]
      have h3 : ε ^ (t - r) * ε ^ r = ε ^ t := by rw [← Real.rpow_add hε]; congr 1; ring
      have h4 : ε ^ t / 2 = ε ^ (t - r) / 2 * ε ^ r := by rw [← h3]; ring
      linarith
    exact box_mem_boxRange nl h1
  rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_product, Finset.mem_product,
    Finset.mem_product]
  refine ⟨rfl, ⟨?_, ?_⟩, ?_, ?_⟩
  · show ⌊(Vi - ov kl) 0 / ε ^ a⌋ ∈ coarseRange (ε ^ a)
      ((cellMid wv j ⌊(planeComplex VA).re / wv - o⌋ - VJ 0) / ε ^ b - ov kl 0)
      (wv / (2 * ε ^ b))
    rw [planeComplex_re]
    apply floor_mem_coarseRange hεa
    simp only [PiLp.sub_apply]
    exact hvel _ 0 hk0
  · show ⌊(Vi - ov kl) 1 / ε ^ a⌋ ∈ coarseRange (ε ^ a)
      ((cellMid wv j ⌊(planeComplex VA).im / wv - o⌋ - VJ 1) / ε ^ b - ov kl 1)
      (wv / (2 * ε ^ b))
    rw [planeComplex_im]
    apply floor_mem_coarseRange hεa
    simp only [PiLp.sub_apply]
    exact hvel _ 1 hk1
  · show ⌊(Xi + (bl - 1 / 2) • Vi - ox kl) 0 / (ε ^ (a + (t - r)) / 2)⌋ ∈
      coarseRange (ε ^ (a + (t - r)) / 2)
        ((cellMid wx j ⌊(planeComplex P).re / wx - o⌋ +
          (sk - τ) * cellMid wv j ⌊(planeComplex VA).re / wv - o⌋ - XJ 0 -
          (sk - Cr) * VJ 0) / ε ^ (r + b) - ox kl 0)
        ((wx / 2 + ε ^ t * (wv / 2)) / ε ^ (r + b))
    rw [planeComplex_re, planeComplex_re]
    apply floor_mem_coarseRange (by positivity)
    simp only [PiLp.sub_apply]
    rw [hQ 0]
    exact hpos 0 _ _ hk2 hk0
  · show ⌊(Xi + (bl - 1 / 2) • Vi - ox kl) 1 / (ε ^ (a + (t - r)) / 2)⌋ ∈
      coarseRange (ε ^ (a + (t - r)) / 2)
        ((cellMid wx j ⌊(planeComplex P).im / wx - o⌋ +
          (sk - τ) * cellMid wv j ⌊(planeComplex VA).im / wv - o⌋ - XJ 1 -
          (sk - Cr) * VJ 1) / ε ^ (r + b) - ox kl 1)
        ((wx / 2 + ε ^ t * (wv / 2)) / ε ^ (r + b))
    rw [planeComplex_im, planeComplex_im]
    apply floor_mem_coarseRange (by positivity)
    simp only [PiLp.sub_apply]
    rw [hQ 1]
    exact hpos 1 _ _ hk3 hk1

theorem card_boxRange_half_le {ε s : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hs : 0 ≤ s) (m : ℝ) :
    (boxRange (TimeBoxes.exponent ε s) m (ε ^ s / 2)).card ≤ 4 := by
  refine (card_boxRange_le _ (by positivity)).trans ?_
  have h := half_le_width hε hε1 hs
  have h2 : (0 : ℝ) < 2 ^ TimeBoxes.exponent ε s := by positivity
  have h3 : 2 * (ε ^ s / 2) * (2 : ℝ) ^ TimeBoxes.exponent ε s ≤ 2 := by
    rw [le_div_iff₀ h2] at h
    nlinarith
  have h4 : ⌊2 * (ε ^ s / 2) * (2 : ℝ) ^ TimeBoxes.exponent ε s⌋₊ ≤ 2 := by
    have := Nat.floor_le_floor h3
    simpa using this
  omega

theorem card_coarseRange_le_three {W m E : ℝ} (hW : 0 < W) (hE : 0 ≤ E) (h : 2 * E ≤ W) :
    (coarseRange W m E).card ≤ 3 := by
  refine (card_coarseRange_le hW hE).trans ?_
  have h1 : 2 * E / W ≤ 1 := (div_le_one hW).mpr h
  have h2 : ⌊2 * E / W⌋₊ ≤ 1 := by
    have := Nat.floor_le_floor h1
    simpa using this
  omega

/-- **The size of the global cell list.** -/
theorem card_globalCellList_le (S : PacketSystem) {C r b a Cr : ℝ} (hε : 0 < S.ε)
    (hε1 : S.ε < 1) (hC : 1 ≤ C) (ht : 0 ≤ S.t) (j : Fin 16) (VJ XJ : E2) (ov ox : ℤ → E2)
    (F : ℤ × ((ℤ × ℤ) × (ℤ × ℤ))) :
    (globalCellList S C r b a Cr j VJ XJ ov ox F).card ≤ 4 * 81 := by
  unfold globalCellList
  dsimp only
  refine (Finset.card_biUnion_le_card_mul _ _ 81 ?_).trans ?_
  · intro τ _
    rw [Finset.card_product, Finset.card_singleton, one_mul, Fintype.card_piFinset]
    have hwv : 0 < keyVelMesh S.ε C (a + b) := by unfold keyVelMesh; positivity
    have hwx : 0 < keyPosMesh S.ε C S.t (a + b) := by unfold keyPosMesh; positivity
    have hεab : 0 < S.ε ^ (a + b) := Real.rpow_pos_of_pos hε _
    have hεt : 0 < S.ε ^ (S.t + (a + b)) := Real.rpow_pos_of_pos hε _
    have hv : 2 * (S.ε ^ (a + b) / 2) ≤ keyVelMesh S.ε C (a + b) := by
      unfold keyVelMesh; nlinarith
    have hx : 2 * ((3 / 4) * S.ε ^ (S.t + (a + b))) ≤ keyPosMesh S.ε C S.t (a + b) := by
      unfold keyPosMesh; nlinarith
    calc (∏ i : Fin 4, _) ≤ ∏ _i : Fin 4, 3 := Finset.prod_le_prod' (fun i _ => by
          split_ifs
          · exact card_coarseRange_le_three hwv (by positivity) hv
          · exact card_coarseRange_le_three hwv (by positivity) hv
          · exact card_coarseRange_le_three hwx (by positivity) hx
          · exact card_coarseRange_le_three hwx (by positivity) hx)
      _ = 81 := by simp
  · apply Nat.mul_le_mul_right
    exact Finset.card_image_le.trans (card_boxRange_half_le hε hε1 ht _)

/-- **The size of the local cell list.** -/
theorem card_localCellList_le (S : PacketSystem) {C r b a Cr : ℝ} (hε : 0 < S.ε)
    (hε1 : S.ε < 1) (hC : 0 < C) (hrt : r ≤ S.t) (j : Fin 16) (VJ XJ : E2) (ov ox : ℤ → E2)
    (G : ℝ × (Fin 4 → ℤ)) :
    (localCellList S C r b a Cr j VJ XJ ov ox G).card ≤
      4 * (((⌊64 * C⌋₊ + 2) * (⌊64 * C⌋₊ + 2)) * ((⌊384 * C⌋₊ + 2) * (⌊384 * C⌋₊ + 2))) := by
  have hεa : 0 < S.ε ^ a := Real.rpow_pos_of_pos hε _
  have hεb : 0 < S.ε ^ b := Real.rpow_pos_of_pos hε _
  have hεrb : 0 < S.ε ^ (r + b) := Real.rpow_pos_of_pos hε _
  have hmesh : 0 < S.ε ^ (a + (S.t - r)) / 2 := by positivity
  have hv : ⌊2 * (keyVelMesh S.ε C (a + b) / (2 * S.ε ^ b)) / S.ε ^ a⌋₊ ≤ ⌊64 * C⌋₊ := by
    apply le_of_eq; congr 1
    unfold keyVelMesh
    rw [Real.rpow_add hε a b]
    field_simp
  have hx : ⌊2 * ((keyPosMesh S.ε C S.t (a + b) / 2 + S.ε ^ S.t *
      (keyVelMesh S.ε C (a + b) / 2)) / S.ε ^ (r + b)) / (S.ε ^ (a + (S.t - r)) / 2)⌋₊ ≤
      ⌊384 * C⌋₊ := by
    apply le_of_eq; congr 1
    unfold keyPosMesh keyVelMesh
    have e1 : S.ε ^ (S.t + (a + b)) = S.ε ^ (r + b) * S.ε ^ (a + (S.t - r)) := by
      rw [← Real.rpow_add hε]; congr 1; ring
    have e2 : S.ε ^ S.t * S.ε ^ (a + b) = S.ε ^ (r + b) * S.ε ^ (a + (S.t - r)) := by
      rw [← Real.rpow_add hε, ← Real.rpow_add hε]; congr 1; ring
    rw [e1, show S.ε ^ S.t * (64 * (C * S.ε ^ (a + b)) / 2) =
      32 * C * (S.ε ^ S.t * S.ε ^ (a + b)) by ring, e2]
    field_simp
    ring
  unfold localCellList
  dsimp only
  refine (Finset.card_biUnion_le_card_mul _ _
    (((⌊64 * C⌋₊ + 2) * (⌊64 * C⌋₊ + 2)) * ((⌊384 * C⌋₊ + 2) * (⌊384 * C⌋₊ + 2))) ?_).trans ?_
  · intro kl _
    rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_product,
      Finset.card_product, Finset.card_product]
    apply Nat.mul_le_mul
    · apply Nat.mul_le_mul
      · exact (card_coarseRange_le hεa (by unfold keyVelMesh; positivity)).trans (by omega)
      · exact (card_coarseRange_le hεa (by unfold keyVelMesh; positivity)).trans (by omega)
    · apply Nat.mul_le_mul
      · exact (card_coarseRange_le hmesh (by unfold keyPosMesh keyVelMesh; positivity)).trans
          (by omega)
      · exact (card_coarseRange_le hmesh (by unfold keyPosMesh keyVelMesh; positivity)).trans
          (by omega)
  · exact Nat.mul_le_mul_right _ (card_boxRange_half_le hε hε1 (by linarith) _)

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
