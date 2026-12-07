import Submission.SymbolIntegral

open Filter
open scoped BigOperators Pointwise Topology

namespace Submission.SectorLimit

open SymbolLimit TorusSectors

abbrev ModeIndex (L : ℕ) := Fin 2 → Fin L

noncomputable def modePoint (L : ℕ) (q : ModeIndex L) : Fin 2 → ℝ :=
  fun i => (q i : ℝ) / L

noncomputable def shiftedModePoint (L : ℕ) (s : Fin 2 → Fin 2) (q : ModeIndex L) :
    Fin 2 → ℝ :=
  fun i => ((q i : ℝ) + (s i : ℝ) / 2) / L

noncomputable def shiftedModeLogSymbol (L : ℕ) (s : Fin 2 → Fin 2)
    (t : ℝ) : ℝ :=
  (∑ q : ModeIndex L,
    Real.log (squareSymbol t ((shiftedModePoint L s q) 0)
      ((shiftedModePoint L s q) 1))) / (L : ℝ) ^ 2

noncomputable def modeLogSymbol (L : ℕ) (t : ℝ) : ℝ :=
  (∑ q : ModeIndex L,
    Real.log (squareSymbol t ((modePoint L q) 0) ((modePoint L q) 1))) /
      (L : ℝ) ^ 2

noncomputable abbrev LatticePoint (L : ℕ) :=
  ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice)

theorem modePoint_mem_unitBox (L : ℕ) [NeZero L] (q : ModeIndex L) :
    modePoint L q ∈ unitBox := by
  intro i _
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact (div_lt_one (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L))).2
      (by exact_mod_cast (q i).isLt)

theorem modePoint_mem_scaledLattice (L : ℕ) [NeZero L] (q : ModeIndex L) :
    modePoint L q ∈ (L : ℝ)⁻¹ • integerLattice := by
  rw [integerLattice, ← Submodule.coe_pointwise_smul]
  apply BoxIntegral.unitPartition.mem_smul_span_iff.mpr
  intro i
  refine ⟨(q i : ℤ), ?_⟩
  simp only [modePoint, algebraMap_int_eq]
  field_simp [NeZero.ne L]
  norm_num

noncomputable def modeToLattice (L : ℕ) [NeZero L] (q : ModeIndex L) : LatticePoint L :=
  ⟨modePoint L q, modePoint_mem_unitBox L q, modePoint_mem_scaledLattice L q⟩

noncomputable def latticeCoord (L : ℕ) [NeZero L]
    (p : LatticePoint L) (i : Fin 2) : ℤ :=
  Classical.choose ((BoxIntegral.unitPartition.mem_smul_span_iff.mp (by
    have hp := p.property.2
    rw [integerLattice, ← Submodule.coe_pointwise_smul] at hp
    exact hp)) i)

theorem latticeCoord_spec (L : ℕ) [NeZero L]
    (p : LatticePoint L) (i : Fin 2) :
    (L : ℝ) * p.1 i = (latticeCoord L p i : ℝ) := by
  exact (Classical.choose_spec ((BoxIntegral.unitPartition.mem_smul_span_iff.mp (by
    have hp := p.property.2
    rw [integerLattice, ← Submodule.coe_pointwise_smul] at hp
    exact hp)) i)).symm

theorem latticeCoord_nonneg (L : ℕ) [NeZero L]
    (p : LatticePoint L) (i : Fin 2) : 0 ≤ latticeCoord L p i := by
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
  have hp : 0 ≤ p.1 i := (p.property.1 i (Set.mem_univ i)).1
  have hreal : (0 : ℝ) ≤ (latticeCoord L p i : ℝ) := by
    rw [← latticeCoord_spec]
    positivity
  exact_mod_cast hreal

theorem latticeCoord_lt (L : ℕ) [NeZero L]
    (p : LatticePoint L) (i : Fin 2) : latticeCoord L p i < L := by
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hp : p.1 i < 1 := (p.property.1 i (Set.mem_univ i)).2
  have hreal : (latticeCoord L p i : ℝ) < L := by
    rw [← latticeCoord_spec]
    nlinarith
  exact_mod_cast hreal

noncomputable def latticeToMode (L : ℕ) [NeZero L]
    (p : LatticePoint L) : ModeIndex L :=
  fun i => ⟨(latticeCoord L p i).toNat, by
    have hz := latticeCoord_lt L p i
    have hz0 := latticeCoord_nonneg L p i
    omega⟩

theorem latticeToMode_modeToLattice (L : ℕ) [NeZero L] (q : ModeIndex L) :
    latticeToMode L (modeToLattice L q) = q := by
  funext i
  apply Fin.ext
  have hspec := latticeCoord_spec L (modeToLattice L q) i
  have hcoord : latticeCoord L (modeToLattice L q) i = (q i : ℤ) := by
    have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
    have hreal : (q i : ℝ) = (latticeCoord L (modeToLattice L q) i : ℝ) := by
      calc
        (q i : ℝ) = (L : ℝ) * ((q i : ℝ) / L) := by field_simp
        _ = (latticeCoord L (modeToLattice L q) i : ℝ) := hspec
    exact_mod_cast hreal.symm
  simp [latticeToMode, hcoord]

theorem modeToLattice_latticeToMode (L : ℕ) [NeZero L] (p : LatticePoint L) :
    modeToLattice L (latticeToMode L p) = p := by
  apply Subtype.ext
  funext i
  have hspec := latticeCoord_spec L p i
  have hz0 := latticeCoord_nonneg L p i
  have hzcast : (((latticeCoord L p i).toNat : ℕ) : ℝ) =
      (latticeCoord L p i : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hz0
  change ((latticeCoord L p i).toNat : ℝ) / L = p.1 i
  rw [hzcast]
  rw [← hspec]
  field_simp [NeZero.ne L]

noncomputable def modeLatticeEquiv (L : ℕ) [NeZero L] :
    ModeIndex L ≃ LatticePoint L where
  toFun := modeToLattice L
  invFun := latticeToMode L
  left_inv := latticeToMode_modeToLattice L
  right_inv := modeToLattice_latticeToMode L

theorem latticeLogSymbol_eq_modeLogSymbol (L : ℕ) [NeZero L] (t : ℝ) :
    latticeLogSymbol L t = modeLogSymbol L t := by
  rw [latticeLogSymbol, modeLogSymbol]
  congr 1
  calc
    (∑' p : LatticePoint L,
        Real.log (squareSymbol t (p.1 0) (p.1 1))) =
      ∑' q : ModeIndex L,
        Real.log (squareSymbol t ((modeLatticeEquiv L q).1 0)
          ((modeLatticeEquiv L q).1 1)) :=
      ((modeLatticeEquiv L).tsum_eq
        (fun p : LatticePoint L =>
          Real.log (squareSymbol t (p.1 0) (p.1 1)))).symm
    _ = ∑ q : ModeIndex L,
        Real.log (squareSymbol t ((modePoint L q) 0) ((modePoint L q) 1)) := by
      rw [tsum_fintype]
      rfl

theorem tendsto_modeLogSymbol {t : ℝ} (ht : |t| ≤ 1 / 8) :
    Tendsto (fun L : ℕ => modeLogSymbol L t) atTop (𝓝 (integralLogSymbol t)) := by
  apply (tendsto_latticeLogSymbol ht).congr'
  filter_upwards [eventually_gt_atTop 0] with L hL
  letI : NeZero L := ⟨hL.ne'⟩
  exact latticeLogSymbol_eq_modeLogSymbol L t

theorem abs_symbolCoefficient_le_quarter {t : ℝ} (ht : |t| ≤ 1 / 8) :
    |2 * t * (1 - t ^ 2)| ≤ 1 / 4 := by
  have hmul : |t| * |t| ≤ (1 / 8 : ℝ) * (1 / 8) :=
    mul_le_mul ht ht (abs_nonneg t) (by norm_num)
  have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    nlinarith [sq_abs t]
  have hone : 0 ≤ 1 - t ^ 2 := by nlinarith [sq_nonneg t]
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg hone]
  calc
    2 * |t| * (1 - t ^ 2) ≤ 2 * (1 / 8 : ℝ) * 1 := by
      gcongr
      nlinarith [sq_nonneg t]
    _ = 1 / 4 := by norm_num

theorem half_le_squareSymbol {t x y : ℝ} (ht : |t| ≤ 1 / 8) :
    1 / 2 ≤ squareSymbol t x y := by
  have hsum :
      |Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y)| ≤ 2 := by
    calc
      _ ≤ |Real.cos (2 * Real.pi * x)| +
          |Real.cos (2 * Real.pi * y)| := abs_add_le _ _
      _ ≤ 2 := by
        linarith [Real.abs_cos_le_one (2 * Real.pi * x),
          Real.abs_cos_le_one (2 * Real.pi * y)]
  have hperturb :
      |2 * t * (1 - t ^ 2) *
        (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y))| ≤
          1 / 2 := by
    rw [abs_mul]
    calc
      |2 * t * (1 - t ^ 2)| *
          |Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y)| ≤
        (1 / 4 : ℝ) * 2 := by gcongr; exact abs_symbolCoefficient_le_quarter ht
      _ = 1 / 2 := by norm_num
  have hbase : 1 ≤ (1 + t ^ 2) ^ 2 := by
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  rw [squareSymbol]
  linarith [le_abs_self
    (2 * t * (1 - t ^ 2) *
      (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y)))]

theorem abs_log_sub_log_le_of_half_le {a b : ℝ}
    (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    |Real.log a - Real.log b| ≤ 2 * |a - b| := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rcases le_total a b with hab | hba
  · have hlog : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
    rw [abs_of_nonpos (sub_nonpos.mpr hlog),
      abs_of_nonpos (sub_nonpos.mpr hab)]
    have hratio := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [Real.log_div hb0.ne' ha0.ne'] at hratio
    have hdiv : b / a - 1 ≤ 2 * (b - a) := by
      rw [show b / a - 1 = (b - a) / a by field_simp]
      rw [div_le_iff₀ ha0]
      nlinarith
    linarith
  · have hlog : Real.log b ≤ Real.log a := Real.log_le_log hb0 hba
    rw [abs_of_nonneg (sub_nonneg.mpr hlog),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    have hratio := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [Real.log_div ha0.ne' hb0.ne'] at hratio
    have hdiv : a / b - 1 ≤ 2 * (a - b) := by
      rw [show a / b - 1 = (a - b) / b by field_simp]
      rw [div_le_iff₀ hb0]
      nlinarith
    linarith

theorem abs_squareSymbol_sub_le {t x y x' y' : ℝ} (ht : |t| ≤ 1 / 8) :
    |squareSymbol t x y - squareSymbol t x' y'| ≤
      2 * (|x - x'| + |y - y'|) := by
  have hx :
      |Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * x')| ≤
        8 * |x - x'| := by
    calc
      _ ≤ |2 * Real.pi * x - 2 * Real.pi * x'| :=
        Real.abs_cos_sub_cos_le _ _
      _ = (2 * Real.pi) * |x - x'| := by
        rw [← mul_sub, abs_mul, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
      _ ≤ 8 * |x - x'| := by
        gcongr
        nlinarith [Real.pi_lt_four]
  have hy :
      |Real.cos (2 * Real.pi * y) - Real.cos (2 * Real.pi * y')| ≤
        8 * |y - y'| := by
    calc
      _ ≤ |2 * Real.pi * y - 2 * Real.pi * y'| :=
        Real.abs_cos_sub_cos_le _ _
      _ = (2 * Real.pi) * |y - y'| := by
        rw [← mul_sub, abs_mul, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
      _ ≤ 8 * |y - y'| := by
        gcongr
        nlinarith [Real.pi_lt_four]
  rw [squareSymbol, squareSymbol]
  have heq :
      (1 + t ^ 2) ^ 2 -
          2 * t * (1 - t ^ 2) *
            (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y)) -
        ((1 + t ^ 2) ^ 2 -
          2 * t * (1 - t ^ 2) *
            (Real.cos (2 * Real.pi * x') + Real.cos (2 * Real.pi * y'))) =
      -(2 * t * (1 - t ^ 2)) *
        ((Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * x')) +
          (Real.cos (2 * Real.pi * y) - Real.cos (2 * Real.pi * y'))) := by ring
  rw [heq, abs_mul, abs_neg]
  calc
    |2 * t * (1 - t ^ 2)| *
        |(Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * x')) +
          (Real.cos (2 * Real.pi * y) - Real.cos (2 * Real.pi * y'))| ≤
      (1 / 4 : ℝ) *
        (|Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * x')| +
          |Real.cos (2 * Real.pi * y) - Real.cos (2 * Real.pi * y')|) := by
            gcongr
            · exact abs_symbolCoefficient_le_quarter ht
            · exact abs_add_le _ _
    _ ≤ (1 / 4 : ℝ) * (8 * |x - x'| + 8 * |y - y'|) := by gcongr
    _ = 2 * (|x - x'| + |y - y'|) := by ring

theorem abs_log_squareSymbol_sub_le {t x y x' y' : ℝ}
    (ht : |t| ≤ 1 / 8) :
    |Real.log (squareSymbol t x y) - Real.log (squareSymbol t x' y')| ≤
      4 * (|x - x'| + |y - y'|) := by
  have h := abs_squareSymbol_sub_le (t := t) (x := x) (y := y)
    (x' := x') (y' := y') ht
  exact (abs_log_sub_log_le_of_half_le (half_le_squareSymbol ht)
    (half_le_squareSymbol ht)).trans (by nlinarith)

theorem abs_shiftedModePoint_sub_le (L : ℕ) [NeZero L]
    (s : Fin 2 → Fin 2) (q : ModeIndex L) (i : Fin 2) :
    |(shiftedModePoint L s q) i - (modePoint L q) i| ≤
      1 / (2 * (L : ℝ)) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hs0 : (0 : ℝ) ≤ s i := by positivity
  have hs1 : (s i : ℝ) ≤ 1 := by
    exact_mod_cast Nat.le_of_lt_succ (s i).isLt
  have heq :
      ((q i : ℝ) + (s i : ℝ) / 2) / L - (q i : ℝ) / L =
        (s i : ℝ) / (2 * L) := by
    field_simp
    ring
  rw [shiftedModePoint, modePoint, heq,
    abs_of_nonneg (div_nonneg hs0 (by positivity : (0 : ℝ) ≤ 2 * L))]
  exact div_le_div_of_nonneg_right hs1 (by positivity)

theorem abs_shiftedModeLogTerm_sub_le {L : ℕ} [NeZero L]
    (s : Fin 2 → Fin 2) (q : ModeIndex L) {t : ℝ}
    (ht : |t| ≤ 1 / 8) :
    |Real.log (squareSymbol t ((shiftedModePoint L s q) 0)
          ((shiftedModePoint L s q) 1)) -
        Real.log (squareSymbol t ((modePoint L q) 0) ((modePoint L q) 1))| ≤
      4 / (L : ℝ) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  calc
    _ ≤ 4 *
        (|(shiftedModePoint L s q) 0 - (modePoint L q) 0| +
          |(shiftedModePoint L s q) 1 - (modePoint L q) 1|) :=
      abs_log_squareSymbol_sub_le ht
    _ ≤ 4 * (1 / (2 * (L : ℝ)) + 1 / (2 * (L : ℝ))) := by
      gcongr
      · exact abs_shiftedModePoint_sub_le L s q 0
      · exact abs_shiftedModePoint_sub_le L s q 1
    _ = 4 / (L : ℝ) := by field_simp; ring

theorem abs_shiftedModeLogSymbol_sub_le (L : ℕ) [NeZero L]
    (s : Fin 2 → Fin 2) {t : ℝ} (ht : |t| ≤ 1 / 8) :
    |shiftedModeLogSymbol L s t - modeLogSymbol L t| ≤ 4 / (L : ℝ) := by
  let f : ModeIndex L → ℝ := fun q =>
    Real.log (squareSymbol t ((shiftedModePoint L s q) 0)
      ((shiftedModePoint L s q) 1))
  let g : ModeIndex L → ℝ := fun q =>
    Real.log (squareSymbol t ((modePoint L q) 0) ((modePoint L q) 1))
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hsum : |∑ q, f q - ∑ q, g q| ≤
      (L : ℝ) ^ 2 * (4 / (L : ℝ)) := by
    calc
      |∑ q, f q - ∑ q, g q| = |∑ q, (f q - g q)| := by
        rw [Finset.sum_sub_distrib]
      _ ≤ ∑ q, |f q - g q| := by
        simpa only [Real.norm_eq_abs] using
          norm_sum_le (Finset.univ : Finset (ModeIndex L)) (fun q => f q - g q)
      _ ≤ ∑ _q : ModeIndex L, 4 / (L : ℝ) := by
        apply Finset.sum_le_sum
        intro q _
        exact abs_shiftedModeLogTerm_sub_le s q ht
      _ = (L : ℝ) ^ 2 * (4 / (L : ℝ)) := by
        simp [ModeIndex, Nat.cast_pow]
  rw [shiftedModeLogSymbol, modeLogSymbol]
  change |(∑ q, f q) / (L : ℝ) ^ 2 - (∑ q, g q) / (L : ℝ) ^ 2| ≤ _
  rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hL)]
  calc
    |∑ q, f q - ∑ q, g q| / (L : ℝ) ^ 2 ≤
        ((L : ℝ) ^ 2 * (4 / (L : ℝ))) / (L : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hsum (sq_nonneg _)
    _ = 4 / (L : ℝ) := by field_simp

theorem tendsto_shiftedModeLogSymbol (s : Fin 2 → Fin 2) {t : ℝ}
    (ht : |t| ≤ 1 / 8) :
    Tendsto (fun L : ℕ => shiftedModeLogSymbol L s t) atTop
      (𝓝 (integralLogSymbol t)) := by
  have hbound : ∀ᶠ L : ℕ in atTop,
      |shiftedModeLogSymbol L s t - modeLogSymbol L t| ≤ 4 / (L : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    letI : NeZero L := ⟨hL.ne'⟩
    exact abs_shiftedModeLogSymbol_sub_le L s ht
  have habs : Tendsto
      (fun L : ℕ => |shiftedModeLogSymbol L s t - modeLogSymbol L t|)
      atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      hbound (tendsto_const_div_atTop_nhds_zero_nat 4)
  have hdiff : Tendsto
      (fun L : ℕ => shiftedModeLogSymbol L s t - modeLogSymbol L t)
      atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
  simpa only [zero_add, sub_add_cancel] using
    hdiff.add (tendsto_modeLogSymbol ht)

/-- The two binary Fourier twists encoded by one of the four torus sectors. -/
def sectorShift (i : Fin 4) (j : Fin 2) : Fin 2 :=
  ⟨(i.val / 2 ^ j.val) % 2, Nat.mod_lt _ (by norm_num)⟩

noncomputable def sectorLogSeq (n : ℕ) (t : ℝ) (i : Fin 4) : ℝ :=
  Real.log |torusSignedPolynomial (n + 1) t i| / ((n + 1 : ℕ) : ℝ) ^ 2

noncomputable def maxSectorLogSeq (n : ℕ) (t : ℝ) : ℝ :=
  Real.log (maxTorusSignedAbs (n + 1) t) / ((n + 1 : ℕ) : ℝ) ^ 2

noncomputable def evenSubgraphLogSeq (n : ℕ) (t : ℝ) : ℝ :=
  Real.log (Helpers.evenSubgraphPolynomial (n + 1) t) /
    ((n + 1 : ℕ) : ℝ) ^ 2

/-- The exact finite Kac--Ward/Fourier statement needed by the limiting
argument. It includes nonvanishing, which follows from positivity of every
small-temperature Fourier block. -/
def HasSectorFormula (t : ℝ) : Prop :=
  ∀ (n : ℕ) (i : Fin 4),
    0 < |torusSignedPolynomial (n + 1) t i| ∧
      sectorLogSeq n t i = shiftedModeLogSymbol (n + 1) (sectorShift i) t / 2

theorem tendsto_sectorLogSeq_of_formula {t : ℝ} (ht : |t| ≤ 1 / 8)
    (hformula : HasSectorFormula t) (i : Fin 4) :
    Tendsto (fun n : ℕ => sectorLogSeq n t i) atTop
      (𝓝 (integralLogSymbol t / 2)) := by
  have hshift := (tendsto_shiftedModeLogSymbol (sectorShift i) ht).comp
    (tendsto_add_atTop_nat 1)
  apply (hshift.div_const 2).congr'
  exact Filter.Eventually.of_forall fun n => (hformula n i).2.symm

theorem log_max_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (max a b) = max (Real.log a) (Real.log b) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (Real.log_le_log ha hab)]
  · rw [max_eq_left hba, max_eq_left (Real.log_le_log hb hba)]

theorem maxSectorLogSeq_eq_max (n : ℕ) {t : ℝ}
    (hformula : HasSectorFormula t) :
    maxSectorLogSeq n t =
      max (sectorLogSeq n t 0)
        (max (sectorLogSeq n t 1)
          (max (sectorLogSeq n t 2) (sectorLogSeq n t 3))) := by
  have h₀ := (hformula n 0).1
  have h₁ := (hformula n 1).1
  have h₂ := (hformula n 2).1
  have h₃ := (hformula n 3).1
  have hden : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
  rw [maxSectorLogSeq, sectorLogSeq, sectorLogSeq, sectorLogSeq, sectorLogSeq]
  change
    Real.log
        (max |torusSignedPolynomial (n + 1) t 0|
          (max |torusSignedPolynomial (n + 1) t 1|
            (max |torusSignedPolynomial (n + 1) t 2|
              |torusSignedPolynomial (n + 1) t 3|))) /
        ((n + 1 : ℕ) : ℝ) ^ 2 = _
  rw [log_max_of_pos h₀ (lt_of_lt_of_le h₁ (le_max_left _ _)),
    log_max_of_pos h₁ (lt_of_lt_of_le h₂ (le_max_left _ _)),
    log_max_of_pos h₂ h₃,
    ← max_div_div_right hden, ← max_div_div_right hden,
    ← max_div_div_right hden]

theorem tendsto_maxSectorLogSeq_of_formula {t : ℝ} (ht : |t| ≤ 1 / 8)
    (hformula : HasSectorFormula t) :
    Tendsto (fun n : ℕ => maxSectorLogSeq n t) atTop
      (𝓝 (integralLogSymbol t / 2)) := by
  have h₀ := tendsto_sectorLogSeq_of_formula ht hformula 0
  have h₁ := tendsto_sectorLogSeq_of_formula ht hformula 1
  have h₂ := tendsto_sectorLogSeq_of_formula ht hformula 2
  have h₃ := tendsto_sectorLogSeq_of_formula ht hformula 3
  simpa only [max_self] using
    (h₀.max (h₁.max (h₂.max h₃))).congr'
      (Filter.Eventually.of_forall fun n =>
        (maxSectorLogSeq_eq_max n hformula).symm)

theorem evenSubgraphLogSeq_sandwich (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hformula : HasSectorFormula t) :
    maxSectorLogSeq n t ≤ evenSubgraphLogSeq n t ∧
      evenSubgraphLogSeq n t ≤ maxSectorLogSeq n t +
        Real.log 2 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  have hM : 0 < maxTorusSignedAbs (n + 1) t := by
    rw [maxTorusSignedAbs]
    change 0 <
      max |torusSignedPolynomial (n + 1) t 0|
        (max |torusSignedPolynomial (n + 1) t 1|
          (max |torusSignedPolynomial (n + 1) t 2|
            |torusSignedPolynomial (n + 1) t 3|))
    exact lt_of_lt_of_le (hformula n 0).1 (le_max_left _ _)
  have hE : 0 < Helpers.evenSubgraphPolynomial (n + 1) t :=
    Helpers.evenSubgraphPolynomial_pos (n + 1) ht
  obtain ⟨hME, hEM⟩ := max_signed_sandwich (n + 1) ht
  have hden : 0 < (((n + 1 : ℕ) : ℝ) ^ 2) := by positivity
  have hlogME : Real.log (maxTorusSignedAbs (n + 1) t) ≤
      Real.log (Helpers.evenSubgraphPolynomial (n + 1) t) :=
    Real.log_le_log hM hME
  have hlogEM : Real.log (Helpers.evenSubgraphPolynomial (n + 1) t) ≤
      Real.log 2 + Real.log (maxTorusSignedAbs (n + 1) t) := by
    calc
      Real.log (Helpers.evenSubgraphPolynomial (n + 1) t) ≤
          Real.log (2 * maxTorusSignedAbs (n + 1) t) :=
        Real.log_le_log hE hEM
      _ = Real.log 2 + Real.log (maxTorusSignedAbs (n + 1) t) :=
        Real.log_mul (by norm_num) hM.ne'
  rw [maxSectorLogSeq, evenSubgraphLogSeq]
  constructor
  · exact div_le_div_of_nonneg_right hlogME hden.le
  · have h := div_le_div_of_nonneg_right hlogEM hden.le
    rw [add_div] at h
    simpa only [add_comm] using h

theorem tendsto_evenSubgraphLogSeq_of_formula {t : ℝ}
    (ht0 : 0 ≤ t) (ht : |t| ≤ 1 / 8) (hformula : HasSectorFormula t) :
    Tendsto (fun n : ℕ => evenSubgraphLogSeq n t) atTop
      (𝓝 (integralLogSymbol t / 2)) := by
  have hmax := tendsto_maxSectorLogSeq_of_formula ht hformula
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have herr : Tendsto
      (fun n : ℕ => Real.log 2 / ((n + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := Real.log 2)).mul (hinv.pow 2)
    convert h using 1 <;> norm_num
    funext n
    field_simp
  have hupper : Tendsto
      (fun n : ℕ => maxSectorLogSeq n t +
        Real.log 2 / ((n + 1 : ℕ) : ℝ) ^ 2) atTop
      (𝓝 (integralLogSymbol t / 2)) := by
    simpa only [add_zero] using hmax.add herr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax hupper
  · exact Filter.Eventually.of_forall fun n =>
      (evenSubgraphLogSeq_sandwich n ht0 hformula).1
  · exact Filter.Eventually.of_forall fun n =>
      (evenSubgraphLogSeq_sandwich n ht0 hformula).2

end Submission.SectorLimit
