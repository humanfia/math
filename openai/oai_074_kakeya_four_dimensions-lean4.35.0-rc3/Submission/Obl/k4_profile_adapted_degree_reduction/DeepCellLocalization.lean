import Submission.Obl.k4_profile_adapted_degree_reduction.Defs

/-!
# Localizing a source to one deep cell (x1100, for the original-packet return)

A source `S` whose base points lie in a region `Z` is cut by a family of disjoint cells of
volume at least `v`. Every cell meeting `Z` lies in an enlarged region `Zp`. Then some cell
meeting `Z` carries at least the fraction `v / λ(Zp)` of the source
(`exists_cell_mass_ge`).

Only the cells meeting the region are counted. For a narrowed atlas chart this region is the
chart's own thin strip, of volume comparable to the chart's reference `2^{-T} |det Q₂|`, and not
the whole original packet. So the heavy source fills one deep cell at its own density, with
no loss of the narrowing factor.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set

noncomputable section

/-- **Finite pigeonhole over cells.** -/
theorem exists_cell_mass_ge_of_finset {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (vol : Measure Y) (S : Set X) (base : X → Y)
    (I : Finset ι) (hI : I.Nonempty) (C : ι → Set Y) (hC : ∀ i ∈ I, MeasurableSet (C i))
    (hdisj : (I : Set ι).PairwiseDisjoint C)
    (hcov : ∀ x ∈ S, ∃ i ∈ I, base x ∈ C i)
    (Zp : Set Y) (hsub : ∀ i ∈ I, C i ⊆ Zp)
    {v : ENNReal} (hv : ∀ i ∈ I, v ≤ vol (C i)) :
    ∃ i ∈ I, μ S * v ≤ vol Zp * μ (S ∩ base ⁻¹' C i) := by
  classical
  obtain ⟨i₀, hi₀, hmax⟩ := I.exists_max_image (fun i => μ (S ∩ base ⁻¹' C i)) hI
  refine ⟨i₀, hi₀, ?_⟩
  set M := μ (S ∩ base ⁻¹' C i₀) with hM
  -- the source is covered by its cells
  have hS : μ S ≤ (I.card : ENNReal) * M := by
    have hsubS : S ⊆ ⋃ i ∈ I, S ∩ base ⁻¹' C i := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := hcov x hx
      exact mem_biUnion hi ⟨hx, hxi⟩
    calc μ S ≤ μ (⋃ i ∈ I, S ∩ base ⁻¹' C i) := measure_mono hsubS
      _ ≤ ∑ i ∈ I, μ (S ∩ base ⁻¹' C i) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ I, M := Finset.sum_le_sum hmax
      _ = (I.card : ENNReal) * M := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the cells meeting the region fit in the enlarged region
  have hcount : (I.card : ENNReal) * v ≤ vol Zp := by
    calc (I.card : ENNReal) * v = ∑ _i ∈ I, v := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ I, vol (C i) := Finset.sum_le_sum hv
      _ = vol (⋃ i ∈ I, C i) := (measure_biUnion_finset hdisj hC).symm
      _ ≤ vol Zp := measure_mono (iUnion₂_subset hsub)
  calc μ S * v ≤ (I.card : ENNReal) * M * v := mul_le_mul' hS le_rfl
    _ = ((I.card : ENNReal) * v) * M := by ring
    _ ≤ vol Zp * M := mul_le_mul' hcount le_rfl

/-- **Some deep cell carries its share of the source.** The cells are indexed by any countable
type; only those meeting the region `Z` count, and they are finitely many because they are
disjoint, of volume at least `v ≠ 0`, inside `Zp` of finite volume. -/
theorem exists_cell_mass_ge {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable ι]
    (μ : Measure X) (vol : Measure Y) (S : Set X) (base : X → Y)
    (C : ι → Set Y) (hC : ∀ i, MeasurableSet (C i)) (hdisj : Pairwise (Function.onFun Disjoint C))
    (Z Zp : Set Y) (hS : ∀ x ∈ S, base x ∈ Z) (hcov : Z ⊆ ⋃ i, C i)
    (henl : ∀ i, (C i ∩ Z).Nonempty → C i ⊆ Zp)
    {v : ENNReal} (hv0 : v ≠ 0) (hv : ∀ i, (C i ∩ Z).Nonempty → v ≤ vol (C i))
    (hZp : vol Zp ≠ ⊤) (hSpos : μ S ≠ 0) :
    ∃ i, (C i ∩ Z).Nonempty ∧ μ S * v ≤ vol Zp * μ (S ∩ base ⁻¹' C i) := by
  classical
  set J : Set ι := {i | (C i ∩ Z).Nonempty} with hJdef
  -- finitely many cells meet the region
  have hJfin : J.Finite := by
    by_contra hinf
    have hinf' : Infinite J := Set.infinite_coe_iff.mpr hinf
    have htop : ∑' _i : J, v = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hv0
    have hle : ∑' _i : J, v ≤ vol Zp := by
      calc ∑' _i : J, v ≤ ∑' i : J, vol (C i) := ENNReal.tsum_le_tsum (fun i => hv i i.2)
        _ = vol (⋃ i : J, C i) :=
            (measure_iUnion (μ := vol) (f := fun i : J => C (i : ι))
              (fun a b hab => hdisj (fun h => hab (Subtype.ext h))) (fun i => hC i)).symm
        _ ≤ vol Zp := measure_mono (iUnion_subset (fun i => henl i i.2))
    rw [htop] at hle
    exact hZp (top_le_iff.mp hle)
  have hSne : S.Nonempty := nonempty_of_measure_ne_zero hSpos
  obtain ⟨x₀, hx₀⟩ := hSne
  have hcov' : ∀ x ∈ S, ∃ i ∈ hJfin.toFinset, base x ∈ C i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (hS x hx))
    exact ⟨i, hJfin.mem_toFinset.mpr ⟨base x, hi, hS x hx⟩, hi⟩
  have hIne : hJfin.toFinset.Nonempty := by
    obtain ⟨i, hi, _⟩ := hcov' x₀ hx₀
    exact ⟨i, hi⟩
  obtain ⟨i, hi, hmass⟩ := exists_cell_mass_ge_of_finset μ vol S base hJfin.toFinset hIne C
    (fun i _ => hC i) (fun a _ b _ hab => hdisj hab) hcov' Zp
    (fun i hi => henl i (hJfin.mem_toFinset.mp hi)) (fun i hi => hv i (hJfin.mem_toFinset.mp hi))
  exact ⟨i, hJfin.mem_toFinset.mp hi, hmass⟩

/-! ## Grid cells and the thin chart region in normalized coordinates -/

/-- The deep grid cell of side `1/D` with integer code `code`, in the normalized coordinates of
an original packet frame (as `⌊D * obsBase … i⌋ = code i`). -/
def gridCell (D : ℝ) (code : Fin 3 → ℤ) : Set (Fin 3 → ℝ) := {y | ∀ i, ⌊D * y i⌋ = code i}

theorem gridCell_eq_pi {D : ℝ} (hD : 0 < D) (code : Fin 3 → ℤ) :
    gridCell D code =
      Set.univ.pi (fun i => Set.Ico ((code i : ℝ) / D) (((code i : ℝ) + 1) / D)) := by
  ext y
  simp only [gridCell, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico,
    Int.floor_eq_iff]
  refine forall_congr' (fun i => ?_)
  rw [div_le_iff₀ hD, lt_div_iff₀ hD, mul_comm (y i) D]

theorem measurableSet_gridCell {D : ℝ} (hD : 0 < D) (code : Fin 3 → ℤ) :
    MeasurableSet (gridCell D code) := by
  rw [gridCell_eq_pi hD]
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem volume_gridCell {D : ℝ} (hD : 0 < D) (code : Fin 3 → ℤ) :
    volume (gridCell D code) = ENNReal.ofReal (1 / D ^ 3) := by
  rw [gridCell_eq_pi hD, Real.volume_pi_Ico, Fin.prod_univ_three]
  have h : ∀ c : ℝ, (c + 1) / D - c / D = 1 / D := fun c => by field_simp; ring
  rw [h, h, h, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem gridCell_pairwise_disjoint (D : ℝ) : Pairwise (Function.onFun Disjoint (gridCell D)) := by
  intro c c' hne
  rw [Function.onFun, Set.disjoint_left]
  intro y hy hy'
  apply hne
  funext i
  rw [← hy i, ← hy' i]

theorem mem_gridCell_floor (D : ℝ) (y : Fin 3 → ℝ) : y ∈ gridCell D (fun i => ⌊D * y i⌋) :=
  fun _ => rfl

theorem abs_sub_lt_of_mem_gridCell {D : ℝ} (hD : 0 < D) {code : Fin 3 → ℤ} {y y' : Fin 3 → ℝ}
    (hy : y ∈ gridCell D code) (hy' : y' ∈ gridCell D code) (i : Fin 3) :
    |y' i - y i| < 1 / D := by
  rw [gridCell_eq_pi hD] at hy hy'
  have h1 := hy i (Set.mem_univ _)
  have h2 := hy' i (Set.mem_univ _)
  have hw : ((code i : ℝ) + 1) / D - (code i : ℝ) / D = 1 / D := by field_simp; ring
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The affine rows of a thin chart region in the normalized frame of its original packet:
`M η + τ w + b` with `τ = y 0`, `η = (y 1, y 2)`. For the atlas chart `a` in the frame of `Χ a`,
`M = Q₂⁻¹ D_Χ`, `w = q Q₂⁻¹ (u_Χ - u₂)` and `b = Q₂⁻¹ (c_Χ - c₂ + t₀ (u_Χ - u₂))`. -/
def chartRow (M : Matrix (Fin 2) (Fin 2) ℝ) (w b : Fin 2 → ℝ) (y : Fin 3 → ℝ) (k : Fin 2) : ℝ :=
  M k 0 * y 1 + M k 1 * y 2 + y 0 * w k + b k

/-- The linear part of the chart rows, with the normalized time kept as first coordinate. -/
def chartRowMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; w 0, M 0 0, M 0 1; w 1, M 1 0, M 1 1]

theorem det_chartRowMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) :
    (chartRowMatrix M w).det = M.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp [chartRowMatrix]

/-- The enlarged thin chart region has volume `|det M|⁻¹ (1 + 2ε) (2R + 2ε)²`. -/
theorem volume_chartRegion (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0) (w b : Fin 2 → ℝ)
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) :
    volume {y : Fin 3 → ℝ | y 0 ∈ Set.Icc (-ε) (1 + ε) ∧ ∀ k, |chartRow M w b y k| ≤ R + ε} =
      ENNReal.ofReal (|M.det|⁻¹ * ((1 + 2 * ε) * (2 * R + 2 * ε) ^ 2)) := by
  set L := Matrix.toLin' (chartRowMatrix M w) with hL
  set lo : Fin 3 → ℝ := ![-ε, -(R + ε) - b 0, -(R + ε) - b 1] with hlo
  set hi : Fin 3 → ℝ := ![1 + ε, R + ε - b 0, R + ε - b 1] with hhi
  have hset : {y : Fin 3 → ℝ | y 0 ∈ Set.Icc (-ε) (1 + ε) ∧ ∀ k, |chartRow M w b y k| ≤ R + ε} =
      L ⁻¹' Set.Icc lo hi := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, hL, Matrix.toLin'_apply,
      Pi.le_def, Fin.forall_fin_succ, abs_le, chartRow]
    simp [chartRowMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hlo, hhi]
    constructor
    · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩, ⟨h4, h5⟩⟩
      refine ⟨⟨h0, ?_, ?_⟩, ⟨h1, ?_, ?_⟩⟩ <;> linarith
    · rintro ⟨⟨h0, h2, h4⟩, ⟨h1, h3, h5⟩⟩
      refine ⟨⟨h0, h1⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have hdet : LinearMap.det L ≠ 0 := by
    rw [hL, LinearMap.det_toLin', det_chartRowMatrix]
    exact hM
  rw [hset, Measure.addHaar_preimage_linearMap volume hdet, Real.volume_Icc_pi,
    Fin.prod_univ_three, hL, LinearMap.det_toLin', det_chartRowMatrix]
  simp only [hlo, hhi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have e1 : 1 + ε - -ε = 1 + 2 * ε := by ring
  have e2 : R + ε - b 0 - (-(R + ε) - b 0) = 2 * R + 2 * ε := by ring
  have e3 : R + ε - b 1 - (-(R + ε) - b 1) = 2 * R + 2 * ε := by ring
  rw [e1, e2, e3, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), abs_inv]
  congr 1
  ring

/-- **A deep cell carries its share of a thin chart source.** If the normalized coordinates of
every source point lie in the thin chart region `τ ∈ [0,1]`, `|M η + τ w + b| ≤ R`, then
some deep grid cell of side `1/D` carries at least `|det M| / (D³ (1 + 2ε) (2R + 2ε)²)` of the
source, as soon as `ε` dominates the variation of the rows across one cell. With
`M = Q₂⁻¹ D_Χ` this is the chart reference `2^{-T}|det Q₂|` divided by the original frame
volume: no narrowing factor is lost. -/
theorem exists_gridCell_source_mass {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X)
    (coord : X → (Fin 3 → ℝ)) (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (w b : Fin 2 → ℝ) {R D ε : ℝ} (hR : 0 ≤ R) (hD : 0 < D) (hεD : 1 / D ≤ ε)
    (hεM : ∀ k : Fin 2, (|M k 0| + |M k 1| + |w k|) / D ≤ ε)
    (hS : ∀ x ∈ S, coord x 0 ∈ Set.Icc 0 1 ∧ ∀ k, |chartRow M w b (coord x) k| ≤ R)
    (hSpos : μ S ≠ 0) :
    ∃ code : Fin 3 → ℤ,
      μ S * ENNReal.ofReal (|M.det| / D ^ 3) ≤
        ENNReal.ofReal ((1 + 2 * ε) * (2 * R + 2 * ε) ^ 2) *
          μ (S ∩ coord ⁻¹' gridCell D code) := by
  have hε : 0 ≤ ε := (by positivity : (0 : ℝ) ≤ 1 / D).trans hεD
  set Z : Set (Fin 3 → ℝ) := {y | y 0 ∈ Set.Icc 0 1 ∧ ∀ k, |chartRow M w b y k| ≤ R} with hZ
  set Zp : Set (Fin 3 → ℝ) :=
    {y | y 0 ∈ Set.Icc (-ε) (1 + ε) ∧ ∀ k, |chartRow M w b y k| ≤ R + ε} with hZp
  have henl : ∀ code, (gridCell D code ∩ Z).Nonempty → gridCell D code ⊆ Zp := by
    rintro code ⟨y, hyc, hyZ⟩ y' hy'
    have hd := fun i => abs_sub_lt_of_mem_gridCell hD hyc hy' i
    refine ⟨⟨?_, ?_⟩, fun k => ?_⟩
    · have := hd 0; rw [abs_lt] at this; linarith [hyZ.1.1]
    · have := hd 0; rw [abs_lt] at this; linarith [hyZ.1.2]
    · have hk := hyZ.2 k
      have hdiff : chartRow M w b y' k - chartRow M w b y k =
          M k 0 * (y' 1 - y 1) + M k 1 * (y' 2 - y 2) + (y' 0 - y 0) * w k := by
        simp only [chartRow]; ring
      have hb : |chartRow M w b y' k - chartRow M w b y k| ≤ ε := by
        rw [hdiff]
        calc |M k 0 * (y' 1 - y 1) + M k 1 * (y' 2 - y 2) + (y' 0 - y 0) * w k|
            ≤ |M k 0| * (1 / D) + |M k 1| * (1 / D) + (1 / D) * |w k| := by
              refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
                (add_le_add ?_ ?_)) ?_)
              · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd 1).le (abs_nonneg _)
              · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd 2).le (abs_nonneg _)
              · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hd 0).le (abs_nonneg _)
          _ = (|M k 0| + |M k 1| + |w k|) / D := by ring
          _ ≤ ε := hεM k
      calc |chartRow M w b y' k|
          = |chartRow M w b y k + (chartRow M w b y' k - chartRow M w b y k)| := by ring_nf
        _ ≤ |chartRow M w b y k| + |chartRow M w b y' k - chartRow M w b y k| := abs_add_le _ _
        _ ≤ R + ε := add_le_add hk hb
  have hvol := volume_chartRegion M hM w b hR hε
  have hZpfin : volume Zp ≠ ⊤ := by rw [hZp, hvol]; exact ENNReal.ofReal_ne_top
  obtain ⟨code, _, hmass⟩ := exists_cell_mass_ge μ volume S coord (gridCell D)
    (measurableSet_gridCell hD) (gridCell_pairwise_disjoint D) Z Zp (fun x hx => hS x hx)
    (fun y _ => mem_iUnion.mpr ⟨_, mem_gridCell_floor D y⟩) henl
    (v := ENNReal.ofReal (1 / D ^ 3)) (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)
    (fun code _ => (volume_gridCell hD code).ge) hZpfin hSpos
  refine ⟨code, ?_⟩
  rw [hZp, hvol] at hmass
  -- multiply through by `|det M|`
  have hdet : 0 < |M.det| := abs_pos.mpr hM
  have key : ENNReal.ofReal (|M.det| / D ^ 3) =
      ENNReal.ofReal |M.det| * ENNReal.ofReal (1 / D ^ 3) := by
    rw [← ENNReal.ofReal_mul hdet.le]; congr 1; ring
  have key2 : ENNReal.ofReal (|M.det|⁻¹ * ((1 + 2 * ε) * (2 * R + 2 * ε) ^ 2)) =
      (ENNReal.ofReal |M.det|)⁻¹ * ENNReal.ofReal ((1 + 2 * ε) * (2 * R + 2 * ε) ^ 2) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hdet]
  rw [key2] at hmass
  have hne0 : ENNReal.ofReal |M.det| ≠ 0 := by simpa using hdet
  have hnetop : ENNReal.ofReal |M.det| ≠ ⊤ := ENNReal.ofReal_ne_top
  calc μ S * ENNReal.ofReal (|M.det| / D ^ 3)
      = ENNReal.ofReal |M.det| * (μ S * ENNReal.ofReal (1 / D ^ 3)) := by rw [key]; ring
    _ ≤ ENNReal.ofReal |M.det| * ((ENNReal.ofReal |M.det|)⁻¹ *
          ENNReal.ofReal ((1 + 2 * ε) * (2 * R + 2 * ε) ^ 2) *
            μ (S ∩ coord ⁻¹' gridCell D code)) := mul_le_mul' le_rfl hmass
    _ = (ENNReal.ofReal |M.det| * (ENNReal.ofReal |M.det|)⁻¹) *
          ENNReal.ofReal ((1 + 2 * ε) * (2 * R + 2 * ε) ^ 2) *
            μ (S ∩ coord ⁻¹' gridCell D code) := by ring
    _ = ENNReal.ofReal ((1 + 2 * ε) * (2 * R + 2 * ε) ^ 2) *
          μ (S ∩ coord ⁻¹' gridCell D code) := by
        rw [ENNReal.mul_inv_cancel hne0 hnetop, one_mul]

/-! ## The narrowed atlas chart in the frame of its original packet -/

/-- Normalized coordinates of an incidence in an original packet frame `(t₀, q, c, u, Dm)`:
`((t - t₀)/q, Dm⁻¹ (y - c - t u))`, as the frame's `obsBase` of the incidence's base point. -/
def frameCoord (t₀ q : ℝ) (c u : P2) (Dm : Matrix (Fin 2) (Fin 2) ℝ) (p : Ev) : Fin 3 → ℝ :=
  ![(p.2 - t₀) / q,
    Dm⁻¹ 0 0 * ((y p.1 p.2) 0 - c 0 - p.2 * u 0) + Dm⁻¹ 0 1 * ((y p.1 p.2) 1 - c 1 - p.2 * u 1),
    Dm⁻¹ 1 0 * ((y p.1 p.2) 0 - c 0 - p.2 * u 0) + Dm⁻¹ 1 1 * ((y p.1 p.2) 1 - c 1 - p.2 * u 1)]

/-- The chart matrix in the frame: `Q₂⁻¹ Dm`. -/
def chartFrameM (Q₂ Dm : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Q₂⁻¹ * Dm

/-- The chart drift in the frame: `q Q₂⁻¹ (u - u₂)`. -/
def chartFrameW (q : ℝ) (Q₂ : Matrix (Fin 2) (Fin 2) ℝ) (u u₂ : P2) (k : Fin 2) : ℝ :=
  q * (Q₂⁻¹ k 0 * (u 0 - u₂ 0) + Q₂⁻¹ k 1 * (u 1 - u₂ 1))

/-- The chart offset in the frame: `Q₂⁻¹ (c - c₂ + t₀ (u - u₂))`. -/
def chartFrameB (t₀ : ℝ) (Q₂ : Matrix (Fin 2) (Fin 2) ℝ) (c u c₂ u₂ : P2) (k : Fin 2) : ℝ :=
  Q₂⁻¹ k 0 * (c 0 - c₂ 0 + t₀ * (u 0 - u₂ 0)) + Q₂⁻¹ k 1 * (c 1 - c₂ 1 + t₀ * (u 1 - u₂ 1))

theorem chartRow_frameCoord {t₀ q : ℝ} (hq : q ≠ 0) {c u c₂ u₂ : P2}
    {Dm Q₂ : Matrix (Fin 2) (Fin 2) ℝ} (hDm : Dm.det ≠ 0) (p : Ev) (k : Fin 2) :
    chartRow (chartFrameM Q₂ Dm) (chartFrameW q Q₂ u u₂) (chartFrameB t₀ Q₂ c u c₂ u₂)
        (frameCoord t₀ q c u Dm p) k =
      (Matrix.toEuclideanLin Q₂⁻¹ (y p.1 p.2 - c₂ - p.2 • u₂)) k := by
  have hinv : Dm * Dm⁻¹ = 1 := Matrix.mul_nonsing_inv Dm (isUnit_iff_ne_zero.mpr hDm)
  have h00 : Dm 0 0 * Dm⁻¹ 0 0 + Dm 0 1 * Dm⁻¹ 1 0 = 1 := by
    have := congrFun (congrFun hinv 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : Dm 0 0 * Dm⁻¹ 0 1 + Dm 0 1 * Dm⁻¹ 1 1 = 0 := by
    have := congrFun (congrFun hinv 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : Dm 1 0 * Dm⁻¹ 0 0 + Dm 1 1 * Dm⁻¹ 1 0 = 0 := by
    have := congrFun (congrFun hinv 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : Dm 1 0 * Dm⁻¹ 0 1 + Dm 1 1 * Dm⁻¹ 1 1 = 1 := by
    have := congrFun (congrFun hinv 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  set e0 := (y p.1 p.2) 0 - c 0 - p.2 * u 0
  set e1 := (y p.1 p.2) 1 - c 1 - p.2 * u 1
  have hlhs : chartRow (chartFrameM Q₂ Dm) (chartFrameW q Q₂ u u₂) (chartFrameB t₀ Q₂ c u c₂ u₂)
      (frameCoord t₀ q c u Dm p) k =
      (Q₂⁻¹ k 0 * Dm 0 0 + Q₂⁻¹ k 1 * Dm 1 0) * (Dm⁻¹ 0 0 * e0 + Dm⁻¹ 0 1 * e1) +
      (Q₂⁻¹ k 0 * Dm 0 1 + Q₂⁻¹ k 1 * Dm 1 1) * (Dm⁻¹ 1 0 * e0 + Dm⁻¹ 1 1 * e1) +
      (p.2 - t₀) * (Q₂⁻¹ k 0 * (u 0 - u₂ 0) + Q₂⁻¹ k 1 * (u 1 - u₂ 1)) +
      (Q₂⁻¹ k 0 * (c 0 - c₂ 0 + t₀ * (u 0 - u₂ 0)) + Q₂⁻¹ k 1 * (c 1 - c₂ 1 + t₀ * (u 1 - u₂ 1))) := by
    simp only [chartRow, chartFrameM, chartFrameW, chartFrameB, frameCoord, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, e0, e1]
    field_simp
  have hrhs : (Matrix.toEuclideanLin Q₂⁻¹ (y p.1 p.2 - c₂ - p.2 • u₂)) k =
      Q₂⁻¹ k 0 * ((y p.1 p.2) 0 - c₂ 0 - p.2 * u₂ 0) +
        Q₂⁻¹ k 1 * ((y p.1 p.2) 1 - c₂ 1 - p.2 * u₂ 1) := by
    fin_cases k <;> simp [Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail]
  rw [hlhs, hrhs]
  have key : (Q₂⁻¹ k 0 * Dm 0 0 + Q₂⁻¹ k 1 * Dm 1 0) * (Dm⁻¹ 0 0 * e0 + Dm⁻¹ 0 1 * e1) +
      (Q₂⁻¹ k 0 * Dm 0 1 + Q₂⁻¹ k 1 * Dm 1 1) * (Dm⁻¹ 1 0 * e0 + Dm⁻¹ 1 1 * e1) =
      Q₂⁻¹ k 0 * e0 + Q₂⁻¹ k 1 * e1 := by
    linear_combination (Q₂⁻¹ k 0 * e0) * h00 + (Q₂⁻¹ k 0 * e1) * h01 +
      (Q₂⁻¹ k 1 * e0) * h10 + (Q₂⁻¹ k 1 * e1) * h11
  rw [key]
  simp only [e0, e1]
  ring

theorem abs_det_chartFrameM (Q₂ Dm : Matrix (Fin 2) (Fin 2) ℝ) :
    |(chartFrameM Q₂ Dm).det| = |Dm.det| / |Q₂.det| := by
  rw [chartFrameM, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_mul,
    abs_inv]
  ring

/-- **The deep cell of the original frame that carries a narrowed chart source.** A source
whose incidences lie in the chart `(c₂, u₂, Q₂)` with radius `R` during the frame's time block
fills some deep cell of side `1/D` of the original frame `(t₀, q, c, u, Dm)` at least at the
rate `μ(S) |det Dm| / (|det Q₂| D³)`, up to the factor `(1 + 2ε)(2R + 2ε)²`. The narrowed
chart enters only through `|det Q₂|`, i.e. through the chart's own reference. -/
theorem exists_frame_cell_chart_source_mass {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : Set X) (pt : X → Ev) {t₀ q : ℝ} (hq : 0 < q) {c u c₂ u₂ : P2}
    {Dm Q₂ : Matrix (Fin 2) (Fin 2) ℝ} (hDm : Dm.det ≠ 0) (hQ : Q₂.det ≠ 0)
    {R D ε : ℝ} (hR : 0 ≤ R) (hD : 0 < D) (hεD : 1 / D ≤ ε)
    (hεM : ∀ k : Fin 2, (|(chartFrameM Q₂ Dm) k 0| + |(chartFrameM Q₂ Dm) k 1| +
      |chartFrameW q Q₂ u u₂ k|) / D ≤ ε)
    (hS : ∀ z ∈ S, (pt z).2 ∈ Set.Icc t₀ (t₀ + q) ∧
      ‖Matrix.toEuclideanLin Q₂⁻¹ (y (pt z).1 (pt z).2 - c₂ - (pt z).2 • u₂)‖ ≤ R)
    (hSpos : μ S ≠ 0) :
    ∃ code : Fin 3 → ℤ,
      μ S * ENNReal.ofReal (|Dm.det| / (|Q₂.det| * D ^ 3)) ≤
        ENNReal.ofReal ((1 + 2 * ε) * (2 * R + 2 * ε) ^ 2) *
          μ (S ∩ (fun z => frameCoord t₀ q c u Dm (pt z)) ⁻¹' gridCell D code) := by
  have hM : (chartFrameM Q₂ Dm).det ≠ 0 := by
    rw [chartFrameM, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero hQ) hDm
  have hS' : ∀ z ∈ S, frameCoord t₀ q c u Dm (pt z) 0 ∈ Set.Icc 0 1 ∧
      ∀ k, |chartRow (chartFrameM Q₂ Dm) (chartFrameW q Q₂ u u₂) (chartFrameB t₀ Q₂ c u c₂ u₂)
        (frameCoord t₀ q c u Dm (pt z)) k| ≤ R := by
    intro z hz
    obtain ⟨ht, hnorm⟩ := hS z hz
    refine ⟨?_, fun k => ?_⟩
    · simp only [frameCoord, Matrix.cons_val_zero, Set.mem_Icc]
      constructor
      · exact div_nonneg (by linarith [ht.1]) hq.le
      · rw [div_le_one hq]; linarith [ht.2]
    · rw [chartRow_frameCoord hq.ne' hDm]
      have := PiLp.norm_apply_le (p := 2)
        (Matrix.toEuclideanLin Q₂⁻¹ (y (pt z).1 (pt z).2 - c₂ - (pt z).2 • u₂)) k
      rw [Real.norm_eq_abs] at this
      exact this.trans hnorm
  obtain ⟨code, hcode⟩ := exists_gridCell_source_mass μ S (fun z => frameCoord t₀ q c u Dm (pt z))
    (chartFrameM Q₂ Dm) hM (chartFrameW q Q₂ u u₂) (chartFrameB t₀ Q₂ c u c₂ u₂) hR hD hεD hεM
    hS' hSpos
  refine ⟨code, ?_⟩
  rw [abs_det_chartFrameM] at hcode
  convert hcode using 3
  field_simp

end

end Submission.Obl.k4_profile_adapted_degree_reduction
