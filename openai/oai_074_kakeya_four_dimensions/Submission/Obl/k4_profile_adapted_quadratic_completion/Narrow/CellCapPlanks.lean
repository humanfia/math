import Submission.Obl.k4_initial_horizon_bound.VisitedCells
import Submission.Obl.k4_initial_horizon_bound.Duration
import Submission.Lib.K4FinitePlankAtlases.ContinuousCover
import Submission.Lib.K4ContinuousPlanks.VelocityCap

/-!
# Cell caps give thick-plank caps

The thin-plank cover (`thin_plank_cover`, `thin_plank_cover_of_old_cells`) needs a uniform cap
on thick planks: every plank whose narrow side is at least `s₀` carries line mass at most `φ`
times its area. Here that cap is derived from caps on the incidence mass of space-time cells of
a COARSE mesh `1 / D` (`s₀ = 1 / D`), when every line spends time at least `θ₀` in the
incidence set `E`: `φ = 512 φc / θ₀`, with `φc` the cell density cap.

Proof: the incidences of lines fitting a plank lie in the plank's tube; the coarse cells they
visit are disjoint boxes of volume `D⁻³` inside the tube enlarged by `7 / D` (the plank speed is
bounded along both axes once one unit line fits); the enlarged tube has volume at most
`512 narrow wide` when `narrow ≥ 1 / D`.

Scale note: the cap scale `D` here is independent of the plank mesh `Dp`. For the narrow side the
T1 cover runs on a FINE mesh, where visited cells are filled at the pinned density, while the
cells capped here are coarse; the gain is the ratio of the fine visited density to `φ`.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open scoped ENNReal
open Submission.Lib.K4ContinuousPlanks Submission.Lib.K4FinitePlankAtlases
open Submission.Obl.k4_initial_horizon_bound

noncomputable section

/-- The square of index `m` at mesh `1/D` in the plane. -/
def baseSquare (D : ℕ) (m : Fin 2 → ℤ) : Set Plane :=
  {y : Plane | ∀ i, y i ∈ Ico ((m i : ℝ) / D) (((m i : ℝ) + 1) / D)}

/-- The space-time cell of index `k` at mesh `1/D`. -/
def cellBox (D : ℕ) (k : ℕ × (Fin 2 → ℤ)) : Set (ℝ × Plane) :=
  Ico ((k.1 : ℝ) / D) (((k.1 : ℝ) + 1) / D) ×ˢ baseSquare D k.2

theorem baseSquare_eq_preimage (D : ℕ) (m : Fin 2 → ℤ) :
    baseSquare D m = (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹'
      (pi univ fun i => Ico ((m i : ℝ) / D) (((m i : ℝ) + 1) / D)) := by
  ext y
  simp [baseSquare]

theorem measurableSet_baseSquare (D : ℕ) (m : Fin 2 → ℤ) :
    MeasurableSet (baseSquare D m) := by
  rw [baseSquare_eq_preimage]
  exact (PiLp.volume_preserving_ofLp (Fin 2)).measurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

theorem volume_baseSquare (D : ℕ) (m : Fin 2 → ℤ) :
    volume (baseSquare D m) = ENNReal.ofReal (1 / (D : ℝ)) ^ 2 := by
  rw [baseSquare_eq_preimage, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp only [Fin.prod_univ_two]
  rw [sq]
  congr 1 <;> congr 1 <;> ring

theorem measurableSet_cellBox (D : ℕ) (k : ℕ × (Fin 2 → ℤ)) :
    MeasurableSet (cellBox D k) :=
  measurableSet_Ico.prod (measurableSet_baseSquare D k.2)

theorem volume_cellBox (D : ℕ) (k : ℕ × (Fin 2 → ℤ)) :
    volume (cellBox D k) = ENNReal.ofReal (1 / (D : ℝ)) ^ 3 := by
  rw [cellBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
    volume_baseSquare D]
  rw [pow_succ' _ 2]
  congr 2
  ring

/-- The cell index of a space-time point. -/
def cellIndex (D : ℕ) (z : ℝ × Plane) : ℕ × (Fin 2 → ℤ) :=
  (⌊(D : ℝ) * z.1⌋₊, fun i => ⌊(D : ℝ) * z.2 i⌋)

theorem actualBaseCell_eq_cellIndex {α : Type*} (D : ℕ) (b u : α → Plane) (z : α × ℝ) :
    actualBaseCell D b u z = cellIndex D (z.2, b z.1 + z.2 • u z.1) := rfl

theorem mem_cellBox_cellIndex {D : ℕ} (hD : 0 < D) (z : ℝ × Plane) (hz : 0 ≤ z.1) :
    z ∈ cellBox D (cellIndex D z) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨?_, fun i => ?_⟩
  · have h0 : 0 ≤ (D : ℝ) * z.1 := by positivity
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((D : ℝ) * z.1)
    simp only [cellIndex, mem_Ico]
    constructor
    · rw [div_le_iff₀ hDpos]; linarith [mul_comm (D : ℝ) z.1]
    · rw [lt_div_iff₀ hDpos]; linarith [mul_comm (D : ℝ) z.1]
  · have h1 := Int.floor_le ((D : ℝ) * z.2 i)
    have h2 := Int.lt_floor_add_one ((D : ℝ) * z.2 i)
    simp only [cellIndex, mem_Ico]
    constructor
    · rw [div_le_iff₀ hDpos]; linarith [mul_comm (D : ℝ) (z.2 i)]
    · rw [lt_div_iff₀ hDpos]; linarith [mul_comm (D : ℝ) (z.2 i)]

theorem cellIndex_of_mem_cellBox {D : ℕ} (hD : 0 < D) {k : ℕ × (Fin 2 → ℤ)} {z : ℝ × Plane}
    (hz : z ∈ cellBox D k) : cellIndex D z = k := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨⟨ht1, ht2⟩, hy⟩ := hz
  rw [div_le_iff₀ hDpos] at ht1
  rw [lt_div_iff₀ hDpos] at ht2
  have hk1 : ⌊(D : ℝ) * z.1⌋₊ = k.1 := by
    rw [Nat.floor_eq_iff (by nlinarith [(Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)])]
    constructor <;> linarith [mul_comm (D : ℝ) z.1]
  refine Prod.ext hk1 (funext fun i => ?_)
  obtain ⟨hy1, hy2⟩ := hy i
  rw [div_le_iff₀ hDpos] at hy1
  rw [lt_div_iff₀ hDpos] at hy2
  simp only [cellIndex]
  rw [Int.floor_eq_iff]
  constructor <;> linarith [mul_comm (D : ℝ) (z.2 i)]

theorem pairwiseDisjoint_cellBox {D : ℕ} (hD : 0 < D) (T : Set (ℕ × (Fin 2 → ℤ))) :
    T.PairwiseDisjoint (cellBox D) := by
  intro k _ k' _ hne
  exact Set.disjoint_left.mpr fun z hz hz' =>
    hne ((cellIndex_of_mem_cellBox hD hz).symm.trans (cellIndex_of_mem_cellBox hD hz'))

/-- Points of one cell box are within `2 / D` of each other in the plane. -/
theorem norm_sub_lt_of_mem_cellBox {D : ℕ} (hD : 0 < D) {k : ℕ × (Fin 2 → ℤ)}
    {z z' : ℝ × Plane} (hz : z ∈ cellBox D k) (hz' : z' ∈ cellBox D k) :
    |z'.1 - z.1| < 1 / D ∧ ‖z'.2 - z.2‖ < 2 / D := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨⟨ht1, ht2⟩, hy⟩ := hz
  obtain ⟨⟨ht1', ht2'⟩, hy'⟩ := hz'
  have hcoord (i : Fin 2) : |z'.2 i - z.2 i| < 1 / D := by
    obtain ⟨h1, h2⟩ := hy i
    obtain ⟨h1', h2'⟩ := hy' i
    rw [abs_lt]
    constructor
    · have : ((k.2 i : ℝ) + 1) / D - 1 / D = (k.2 i : ℝ) / D := by ring
      linarith
    · have : ((k.2 i : ℝ) + 1) / D - 1 / D = (k.2 i : ℝ) / D := by ring
      linarith
  refine ⟨?_, ?_⟩
  · rw [abs_lt]
    have : ((k.1 : ℝ) + 1) / D - 1 / D = (k.1 : ℝ) / D := by ring
    constructor <;> linarith
  · have hsq : ‖z'.2 - z.2‖ ^ 2 < (2 / D) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have h0 := hcoord 0
      have h1 := hcoord 1
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hD1 : 0 < 1 / (D : ℝ) := by positivity
      have e0 : (z'.2 0 - z.2 0) ^ 2 < (1 / D) ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ h0 (abs_nonneg _) (by norm_num)
      have e1 : (z'.2 1 - z.2 1) ^ 2 < (1 / D) ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ h1 (abs_nonneg _) (by norm_num)
      have : (2 / (D : ℝ)) ^ 2 = 4 * (1 / D) ^ 2 := by ring
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-- The time-`[0, s]` tube of half-widths `a, β` around the moving rectangle center
`c + t w`. -/
def tubeHull (c w e₁ e₂ : Plane) (a β s : ℝ) : Set (ℝ × Plane) :=
  {z | z.1 ∈ Icc 0 s ∧ |inner ℝ (z.2 - c - z.1 • w) e₁| ≤ a ∧
    |inner ℝ (z.2 - c - z.1 • w) e₂| ≤ β}

theorem measurableSet_tubeHull (c w e₁ e₂ : Plane) (a β s : ℝ) :
    MeasurableSet (tubeHull c w e₁ e₂ a β s) := by
  have h1 : Continuous fun z : ℝ × Plane => |inner ℝ (z.2 - c - z.1 • w) e₁| := by fun_prop
  have h2 : Continuous fun z : ℝ × Plane => |inner ℝ (z.2 - c - z.1 • w) e₂| := by fun_prop
  exact (measurableSet_Icc.preimage measurable_fst).inter
    ((measurableSet_le h1.measurable measurable_const).inter
      (measurableSet_le h2.measurable measurable_const))

theorem volume_tubeHull_le (c w e₁ e₂ : Plane) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he : inner ℝ e₁ e₂ = 0) {a β s : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) :
    volume (tubeHull c w e₁ e₂ a β s) ≤ ENNReal.ofReal (4 * a * β) * volume (Icc (0 : ℝ) s) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_tubeHull c w e₁ e₂ a β s)]
  calc ∫⁻ t, volume (Prod.mk t ⁻¹' tubeHull c w e₁ e₂ a β s)
      ≤ ∫⁻ t, (Icc (0 : ℝ) s).indicator (fun _ => ENNReal.ofReal (4 * a * β)) t := by
        apply lintegral_mono
        intro t
        dsimp only
        by_cases ht : t ∈ Icc (0 : ℝ) s
        · rw [indicator_of_mem ht]
          have hsl : Prod.mk t ⁻¹' tubeHull c w e₁ e₂ a β s =
              {x | |inner ℝ (x - (c + t • w)) e₁| ≤ a ∧ |inner ℝ (x - (c + t • w)) e₂| ≤ β} := by
            ext x
            simp only [tubeHull, mem_preimage, mem_ofPred_eq, ht, true_and, sub_add_eq_sub_sub]
          rw [hsl, volume_planar_rectangle (c + t • w) e₁ e₂ he₁ he₂ he ha hβ]
        · rw [indicator_of_notMem ht]
          have hsl : Prod.mk t ⁻¹' tubeHull c w e₁ e₂ a β s = ∅ := by
            ext x
            simp only [tubeHull, mem_preimage, mem_ofPred_eq, ht, false_and, mem_empty_iff_false]
          rw [hsl, measure_empty]
    _ = ENNReal.ofReal (4 * a * β) * volume (Icc (0 : ℝ) s) :=
        lintegral_indicator_const measurableSet_Icc _

/-- The cell boxes visited by a fitting incidence lie in the tube of the plank, enlarged by
`7 / D` on each side and by `1 / D` in time. -/
theorem cellBox_subset_tubeHull {D : ℕ} (hD : 0 < D) {Dp : ℕ} {α : Type*}
    (b u : α → Plane) (hbu : ∀ x, ‖u x‖ ≤ 1) (p : PhysicalPlank Dp)
    {x : α} (hx : x ∈ p.fitSet b u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cellBox D (actualBaseCell D b u (x, t)) ⊆
      tubeHull p.center p.speed p.axis₁ p.axis₂ (p.narrow + 7 / D) (p.wide + 7 / D)
        (1 + 1 / D) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  intro z hz
  set q₀ : ℝ × Plane := (t, b x + t • u x) with hq₀
  have hq₀mem : q₀ ∈ cellBox D (actualBaseCell D b u (x, t)) := by
    rw [actualBaseCell_eq_cellIndex]
    exact mem_cellBox_cellIndex hD q₀ ht.1
  obtain ⟨hdt, hdy⟩ := norm_sub_lt_of_mem_cellBox hD hq₀mem hz
  have hfit : InFullTracePlank (b x) (u x) p.center p.speed p.axis₁ p.axis₂ p.narrow p.wide := hx
  have hnw : p.narrow ≤ 2 := p.narrow_le_wide.trans p.wide_le_two
  -- the plank speed is controlled along both axes by the fitting line
  have hw (e : Plane) (he : ‖e‖ = 1) (a : ℝ) (ha : a ≤ 2)
      (h0 : |inner ℝ (b x - p.center) e| ≤ a)
      (h1 : |inner ℝ (b x + u x - p.center - p.speed) e| ≤ a) :
      |inner ℝ p.speed e| ≤ 5 := by
    have hu : |inner ℝ (u x) e| ≤ 1 := by
      calc |inner ℝ (u x) e| ≤ ‖u x‖ * ‖e‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 := by rw [he, mul_one]; exact hbu x
    have hsplit : inner ℝ p.speed e = inner ℝ (u x) e + inner ℝ (b x - p.center) e -
        inner ℝ (b x + u x - p.center - p.speed) e := by
      simp only [inner_sub_left, inner_add_left]; ring
    rw [hsplit]
    calc |inner ℝ (u x) e + inner ℝ (b x - p.center) e -
          inner ℝ (b x + u x - p.center - p.speed) e|
        ≤ |inner ℝ (u x) e| + |inner ℝ (b x - p.center) e| +
          |inner ℝ (b x + u x - p.center - p.speed) e| := by
          have := abs_sub (inner ℝ (u x) e + inner ℝ (b x - p.center) e)
            (inner ℝ (b x + u x - p.center - p.speed) e)
          have := abs_add_le (inner ℝ (u x) e) (inner ℝ (b x - p.center) e)
          linarith
      _ ≤ 5 := by linarith
  have hends := (fullTracePlank_iff_endpoints _ _ _ _ _ _ _ _).mp hfit
  have hw₁ := hw p.axis₁ p.unit₁ p.narrow hnw hends.1.1 hends.2.1
  have hw₂ := hw p.axis₂ p.unit₂ p.wide p.wide_le_two hends.1.2 hends.2.2
  have hat := hfit t ht
  -- move from the fitting point to the cell point
  have hmove (e : Plane) (he : ‖e‖ = 1) (a : ℝ) (hwe : |inner ℝ p.speed e| ≤ 5)
      (h : |inner ℝ (b x + t • u x - p.center - t • p.speed) e| ≤ a) :
      |inner ℝ (z.2 - p.center - z.1 • p.speed) e| ≤ a + 7 / D := by
    have hsplit : inner ℝ (z.2 - p.center - z.1 • p.speed) e =
        inner ℝ (b x + t • u x - p.center - t • p.speed) e +
          inner ℝ (z.2 - q₀.2) e - (z.1 - t) * inner ℝ p.speed e := by
      simp only [hq₀, inner_sub_left, inner_add_left, real_inner_smul_left]; ring
    have h2 : |inner ℝ (z.2 - q₀.2) e| ≤ 2 / D := by
      calc |inner ℝ (z.2 - q₀.2) e| ≤ ‖z.2 - q₀.2‖ * ‖e‖ := abs_real_inner_le_norm _ _
        _ ≤ 2 / D := by rw [he, mul_one]; exact hdy.le
    have h3 : |(z.1 - t) * inner ℝ p.speed e| ≤ 5 / D := by
      rw [abs_mul]
      calc |z.1 - t| * |inner ℝ p.speed e| ≤ (1 / D) * 5 :=
            mul_le_mul hdt.le hwe (abs_nonneg _) (by positivity)
        _ = 5 / D := by ring
    rw [hsplit]
    have := abs_sub (inner ℝ (b x + t • u x - p.center - t • p.speed) e +
      inner ℝ (z.2 - q₀.2) e) ((z.1 - t) * inner ℝ p.speed e)
    have := abs_add_le (inner ℝ (b x + t • u x - p.center - t • p.speed) e)
      (inner ℝ (z.2 - q₀.2) e)
    have : (2 : ℝ) / D + 5 / D = 7 / D := by ring
    linarith
  refine ⟨⟨?_, ?_⟩, hmove p.axis₁ p.unit₁ p.narrow hw₁ hat.1,
    hmove p.axis₂ p.unit₂ p.wide hw₂ hat.2⟩
  · exact le_trans (div_nonneg (Nat.cast_nonneg _) hDpos.le) hz.1.1
  · have := hz.1.2
    have hq1 : q₀.1 = t := rfl
    rw [abs_lt] at hdt
    linarith [ht.2]

/-- **Cell caps give plank caps.** If the incidence mass in every space-time cell of mesh
`1 / D` is at most `φc` times the cell volume, and every line spends time at least `θ₀` in `E`,
then every plank whose narrow side is at least one cell carries line mass at most
`512 φc / θ₀` times its area. -/
theorem fitSet_measure_le_of_cell_caps {D : ℕ} (hD : 0 < D) {Dp : ℕ}
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (b u : α → Plane) (hb : Measurable b) (hu : Measurable u) (hbu : ∀ x, ‖u x‖ ≤ 1)
    (E : Set (α × ℝ)) (hE : MeasurableSet E) (hunit : E ⊆ univ ×ˢ Icc (0 : ℝ) 1)
    {θ₀ : ℝ} (hdur : ∀ x, ENNReal.ofReal θ₀ ≤ incidenceDuration E x)
    {φc : ℝ}
    (hcap : ∀ k, (μ.prod volume) (E ∩ actualBaseCell D b u ⁻¹' {k}) ≤
      ENNReal.ofReal φc * ENNReal.ofReal (1 / (D : ℝ)) ^ 3)
    (p : PhysicalPlank Dp) (hp : 1 / (D : ℝ) ≤ p.narrow) :
    ENNReal.ofReal θ₀ * μ (p.fitSet b u) ≤
      ENNReal.ofReal φc * ENNReal.ofReal (512 * p.narrow * p.wide) := by
  classical
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  set P := p.fitSet b u with hPdef
  have hP : MeasurableSet P := measurableSet_fullTracePlank b u hb hu _ _ _ _ _ _
  set A := E ∩ P ×ˢ (univ : Set ℝ) with hA
  -- durations: every fitting line spends time `θ₀` in `E`
  have step1 : ENNReal.ofReal θ₀ * μ P ≤ (μ.prod volume) A := by
    calc ENNReal.ofReal θ₀ * μ P = ∫⁻ _, ENNReal.ofReal θ₀ ∂(μ.restrict P) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x, volume (Prod.mk x ⁻¹' E) ∂(μ.restrict P) :=
          lintegral_mono fun x => hdur x
      _ = ((μ.restrict P).prod volume) E := (Measure.prod_apply hE).symm
      _ = (μ.prod volume) A := by
          rw [hA, ← Measure.restrict_apply hE, ← Measure.prod_restrict, Measure.restrict_univ]
  -- the cells visited by fitting incidences
  set T : Set (ℕ × (Fin 2 → ℤ)) := actualBaseCell D b u '' A with hT
  have hTc : T.Countable := Set.to_countable T
  have step2 : (μ.prod volume) A ≤
      ∑' k : T, (μ.prod volume) (E ∩ actualBaseCell D b u ⁻¹' {(k : ℕ × (Fin 2 → ℤ))}) := by
    refine le_trans (measure_mono ?_) (measure_biUnion_le (μ.prod volume) hTc
      (fun k => E ∩ actualBaseCell D b u ⁻¹' {k}))
    intro z hz
    simp only [mem_iUnion]
    exact ⟨actualBaseCell D b u z, ⟨z, hz, rfl⟩, hz.1, rfl⟩
  have step3 : (∑' k : T, (μ.prod volume) (E ∩ actualBaseCell D b u ⁻¹'
      {(k : ℕ × (Fin 2 → ℤ))})) ≤
      ENNReal.ofReal φc * volume (⋃ k ∈ T, cellBox D k) := by
    rw [measure_biUnion hTc (pairwiseDisjoint_cellBox hD T)
      (fun k _ => measurableSet_cellBox D k), ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [volume_cellBox D]
    exact hcap k
  have step4 : (⋃ k ∈ T, cellBox D k) ⊆
      tubeHull p.center p.speed p.axis₁ p.axis₂ (p.narrow + 7 / D) (p.wide + 7 / D)
        (1 + 1 / D) := by
    intro z hz
    simp only [mem_iUnion] at hz
    obtain ⟨k, ⟨z₀, hz₀, rfl⟩, hzk⟩ := hz
    obtain ⟨hz₀E, hz₀P⟩ := hz₀
    have ht : z₀.2 ∈ Icc (0 : ℝ) 1 := (hunit hz₀E).2
    exact cellBox_subset_tubeHull hD b u hbu p hz₀P.1 ht hzk
  have hnn : 0 ≤ p.narrow := by
    have := p.narrow_ge_mesh; have : (0 : ℝ) ≤ 1 / Dp := by positivity
    linarith
  have hww : 0 ≤ p.wide := hnn.trans p.narrow_le_wide
  have hn0 : 0 ≤ p.narrow + 7 / D := add_nonneg hnn (by positivity)
  have hw0 : 0 ≤ p.wide + 7 / D := add_nonneg hww (by positivity)
  have step5 : volume (tubeHull p.center p.speed p.axis₁ p.axis₂ (p.narrow + 7 / D)
      (p.wide + 7 / D) (1 + 1 / D)) ≤ ENNReal.ofReal (512 * p.narrow * p.wide) := by
    refine (volume_tubeHull_le _ _ _ _ p.unit₁ p.unit₂ p.orthogonal hn0 hw0).trans ?_
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hD1 : 1 / (D : ℝ) ≤ 1 := by
      rw [div_le_one hDpos]; exact_mod_cast hD
    have hn : p.narrow + 7 / D ≤ 8 * p.narrow := by
      have : 7 / (D : ℝ) = 7 * (1 / D) := by ring
      linarith
    have hwd : p.wide + 7 / D ≤ 8 * p.wide := by
      have : 7 / (D : ℝ) = 7 * (1 / D) := by ring
      linarith [p.narrow_le_wide]
    have ht : 1 + 1 / (D : ℝ) - 0 ≤ 2 := by linarith
    calc 4 * (p.narrow + 7 / D) * (p.wide + 7 / D) * (1 + 1 / D - 0)
        ≤ 4 * (8 * p.narrow) * (8 * p.wide) * 2 := by
          have h1 : 0 ≤ 4 * (p.narrow + 7 / D) := by positivity
          have h2 : 4 * (p.narrow + 7 / D) * (p.wide + 7 / D) ≤ 4 * (8 * p.narrow) * (8 * p.wide) :=
            mul_le_mul (by linarith) hwd hw0 (by linarith)
          have h3 : 0 ≤ 4 * (8 * p.narrow) * (8 * p.wide) := by
            have := mul_nonneg hnn hww; nlinarith
          have h4 : (0 : ℝ) ≤ 1 + 1 / D - 0 := by
            have : (0 : ℝ) ≤ 1 / D := by positivity
            linarith
          exact mul_le_mul h2 ht h4 h3
      _ = 512 * p.narrow * p.wide := by ring
  calc ENNReal.ofReal θ₀ * μ P ≤ (μ.prod volume) A := step1
    _ ≤ _ := step2
    _ ≤ ENNReal.ofReal φc * volume (⋃ k ∈ T, cellBox D k) := step3
    _ ≤ ENNReal.ofReal φc * ENNReal.ofReal (512 * p.narrow * p.wide) := by
        gcongr
        exact (measure_mono step4).trans step5

/-- **Thick-plank cap from cell caps**, in the form consumed by `thin_plank_cover` and
`thin_plank_cover_of_old_cells`: every plank at least one coarse cell thick carries line mass at
most `512 φc / θ₀` times its area. -/
theorem thick_plank_cap_of_cell_caps {D : ℕ} (hD : 0 < D) {Dp : ℕ}
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (b u : α → Plane) (hb : Measurable b) (hu : Measurable u) (hbu : ∀ x, ‖u x‖ ≤ 1)
    (E : Set (α × ℝ)) (hE : MeasurableSet E) (hunit : E ⊆ univ ×ˢ Icc (0 : ℝ) 1)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hdur : ∀ x, ENNReal.ofReal θ₀ ≤ incidenceDuration E x)
    {φc : ℝ} (hφc : 0 ≤ φc)
    (hcap : ∀ k, (μ.prod volume).real (E ∩ actualBaseCell D b u ⁻¹' {k}) ≤
      φc / (D : ℝ) ^ 3) :
    ∀ p : PhysicalPlank Dp, 1 / (D : ℝ) ≤ p.narrow →
      μ.real (p.fitSet b u) ≤ (512 * φc / θ₀) * p.narrow * p.wide := by
  intro p hp
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hcap' : ∀ k, (μ.prod volume) (E ∩ actualBaseCell D b u ⁻¹' {k}) ≤
      ENNReal.ofReal φc * ENNReal.ofReal (1 / (D : ℝ)) ^ 3 := by
    intro k
    have hfin : (μ.prod volume) (E ∩ actualBaseCell D b u ⁻¹' {k}) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (inter_subset_left.trans hunit))
      rw [Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_ne_top (measure_ne_top μ univ) ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul hφc]
    apply ENNReal.ofReal_le_ofReal
    calc ((μ.prod volume) (E ∩ actualBaseCell D b u ⁻¹' {k})).toReal ≤ φc / (D : ℝ) ^ 3 :=
          hcap k
      _ = φc * (1 / (D : ℝ)) ^ 3 := by ring
  have hmain := fitSet_measure_le_of_cell_caps hD μ b u hb hu hbu E hE hunit hdur hcap' p hp
  rw [← ENNReal.ofReal_mul hφc] at hmain
  have hnn : 0 ≤ p.narrow := by
    have := p.narrow_ge_mesh; have : (0 : ℝ) ≤ 1 / Dp := by positivity
    linarith
  have hww : 0 ≤ p.wide := hnn.trans p.narrow_le_wide
  have hX : 0 ≤ φc * (512 * p.narrow * p.wide) := by positivity
  have hreal : θ₀ * μ.real (p.fitSet b u) ≤ φc * (512 * p.narrow * p.wide) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ₀.le, ENNReal.toReal_ofReal hX] at h
  rw [show (512 * φc / θ₀) * p.narrow * p.wide = (φc * (512 * p.narrow * p.wide)) / θ₀ by
    field_simp]
  rw [le_div_iff₀ hθ₀]
  linarith

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
