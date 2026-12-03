import Submission.Obl.br3_isotropic_uniform_rate_gap.TableUniv

/-!
# Step 1: the velocity is spread given the column

For a near-saturated zero-aspect table, the test with coarse time at mesh `ε^(1-d)`,
velocity cell at mesh `ε^d` and position cell at mesh `ε` is a table of shape `(d, d)`
and duration `1 - d`.  Universality gives `H(V_d | J) ≥ (β d - D - κ) ℓ - 10`.

The test table has the columns `(j, u, σ)`: the original column `j`, the velocity cell
`u` of the particle, and a cover sublabel `σ` choosing one of `16` position rectangles of
width `ε` inside the rectangle of width `4ε` around the transported column center.
-/

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport Submission.Obl.br3_fixed_shape_cap_standardization
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Obs

namespace StepOne

/-- The center of a grid cell of mesh `s`. -/
noncomputable def cellCenter (s : ℝ) (u : ℤ × ℤ) : ℂ :=
  Complex.mk (s * ((u.1 : ℝ) + 1 / 2)) (s * ((u.2 : ℝ) + 1 / 2))

theorem abs_sub_center_le {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |x - s * ((realGridIndex s x : ℝ) + 1 / 2)| ≤ s / 2 := by
  have h := realGridIndex_error hs x
  rw [abs_le]
  constructor <;> nlinarith [h.1, h.2]

theorem cell_inRectangle {s : ℝ} (hs : 0 < s) (v : ℂ) :
    InRectangle v (cellCenter s (gridIndex s v)) 1 s s := by
  have h1 := abs_sub_center_le hs v.re
  have h2 := abs_sub_center_le hs v.im
  unfold InRectangle cellCenter gridIndex
  simp only [mul_one, Complex.sub_re, Complex.sub_im]
  exact ⟨h1.trans (by linarith), h2.trans (by linarith)⟩

theorem norm_sub_cellCenter_le {s : ℝ} (hs : 0 < s) (v : ℂ) :
    ‖v - cellCenter s (gridIndex s v)‖ ≤ s := by
  have h1 := abs_sub_center_le hs v.re
  have h2 := abs_sub_center_le hs v.im
  have hre : |(v - cellCenter s (gridIndex s v)).re| ≤ s / 2 := by
    unfold cellCenter gridIndex
    simpa only [Complex.sub_re] using h1
  have him : |(v - cellCenter s (gridIndex s v)).im| ≤ s / 2 := by
    unfold cellCenter gridIndex
    simpa only [Complex.sub_im] using h2
  calc ‖v - cellCenter s (gridIndex s v)‖
      ≤ |(v - cellCenter s (gridIndex s v)).re| + |(v - cellCenter s (gridIndex s v)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ s / 2 + s / 2 := add_le_add hre him
    _ = s := by ring

/-- The coarse time representative at mesh `τ`. -/
noncomputable def coarseTime (τ x : ℝ) : ℝ := τ * (⌊x / τ⌋ : ℝ)

theorem coarseTime_le {τ : ℝ} (hτ : 0 < τ) (x : ℝ) : coarseTime τ x ≤ x := by
  unfold coarseTime
  have := Int.floor_le (x / τ)
  calc τ * (⌊x / τ⌋ : ℝ) ≤ τ * (x / τ) := mul_le_mul_of_nonneg_left this hτ.le
    _ = x := by field_simp

theorem sub_coarseTime_lt {τ : ℝ} (hτ : 0 < τ) (x : ℝ) : x - coarseTime τ x < τ := by
  unfold coarseTime
  have := Int.lt_floor_add_one (x / τ)
  have h2 : x < τ * ((⌊x / τ⌋ : ℝ) + 1) := by
    calc x = τ * (x / τ) := by field_simp
      _ < τ * ((⌊x / τ⌋ : ℝ) + 1) := mul_lt_mul_of_pos_left this hτ
  linarith

theorem coarseTime_nonneg {τ : ℝ} (hτ : 0 < τ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ coarseTime τ x := by
  unfold coarseTime
  have : (0 : ℤ) ≤ ⌊x / τ⌋ := Int.floor_nonneg.mpr (div_nonneg hx hτ.le)
  exact mul_nonneg hτ.le (by exact_mod_cast this)

theorem coarseTime_floor_eq {τ : ℝ} (hτ : 0 < τ) {x y : ℝ}
    (h : coarseTime τ x = coarseTime τ y) : ⌊x / τ⌋ = ⌊y / τ⌋ := by
  unfold coarseTime at h
  have := mul_left_cancel₀ hτ.ne' h
  exact_mod_cast this

theorem coarseTime_sep {τ : ℝ} (hτ : 0 < τ) {x y : ℝ}
    (h : coarseTime τ x ≠ coarseTime τ y) : τ ≤ |coarseTime τ x - coarseTime τ y| := by
  have hne : ⌊x / τ⌋ ≠ ⌊y / τ⌋ := by
    intro he
    apply h
    unfold coarseTime
    rw [he]
  have h1 : (1 : ℝ) ≤ |(⌊x / τ⌋ : ℝ) - (⌊y / τ⌋ : ℝ)| := by
    have h' : (1 : ℤ) ≤ |⌊x / τ⌋ - ⌊y / τ⌋| := Int.one_le_abs (sub_ne_zero.mpr hne)
    have h'' : ((1 : ℤ) : ℝ) ≤ ((|⌊x / τ⌋ - ⌊y / τ⌋| : ℤ) : ℝ) := by exact_mod_cast h'
    push_cast at h''
    exact h''
  unfold coarseTime
  rw [← mul_sub, abs_mul, abs_of_pos hτ]
  nlinarith

/-- One of sixteen rectangles of width `ε` around the shifted center. -/
noncomputable def coverShift (ε : ℝ) (w₀ : ℂ) (σ : (Bool × Bool) × (Bool × Bool)) : ℂ :=
  (w₀ + Complex.mk (if σ.1.1 then 2 * ε else -(2 * ε)) (if σ.1.2 then 2 * ε else -(2 * ε)) / 1) +
    Complex.mk (if σ.2.1 then ε else -ε) (if σ.2.2 then ε else -ε) / 1

theorem exists_coverShift {ε : ℝ} {x w₀ : ℂ}
    (h : InRectangle x w₀ 1 (2 * (2 * ε)) (2 * (2 * ε))) :
    ∃ σ : (Bool × Bool) × (Bool × Bool), InRectangle x (coverShift ε w₀ σ) 1 ε ε := by
  obtain ⟨s₁, h₁⟩ := rectangle_four_cover one_ne_zero h
  obtain ⟨s₂, h₂⟩ := rectangle_four_cover one_ne_zero h₁
  exact ⟨(s₁, s₂), h₂⟩

/-- Transporting a column of width `ε` to the coarse time, along the velocity cell. -/
theorem position_rect {ε s τ c ct : ℝ} {A V w r : ℂ} (hs : 0 < s) (hτs : τ * s = ε)
    (hr : ‖r‖ = 1) (hpos : InRectangle (A + c • V) w r ε ε) (hct0 : 0 ≤ c - ct)
    (hct1 : c - ct < τ) :
    InRectangle (A + ct • V) (w - (c - ct) • cellCenter s (gridIndex s V)) 1
      (2 * (2 * ε)) (2 * (2 * ε)) := by
  have hz := norm_sub_cellCenter_le hs V
  have h1 : ‖A + c • V - w‖ ≤ 2 * ε := by
    have h0 : ‖(A + c • V - w) * r‖ ≤
        |((A + c • V - w) * r).re| + |((A + c • V - w) * r).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    rw [norm_mul, hr, mul_one] at h0
    linarith [hpos.1, hpos.2]
  have h2 : ‖(c - ct) • (V - cellCenter s (gridIndex s V))‖ ≤ ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hct0]
    have hτ : 0 ≤ τ := by linarith
    calc (c - ct) * ‖V - cellCenter s (gridIndex s V)‖ ≤ τ * s :=
          mul_le_mul hct1.le hz (norm_nonneg _) hτ
      _ = ε := hτs
  have heq : A + ct • V - (w - (c - ct) • cellCenter s (gridIndex s V)) =
      (A + c • V - w) - (c - ct) • (V - cellCenter s (gridIndex s V)) := by
    simp only [Complex.real_smul, Complex.ofReal_sub]
    ring
  have h3 : ‖A + ct • V - (w - (c - ct) • cellCenter s (gridIndex s V))‖ ≤ 3 * ε := by
    rw [heq]
    calc _ ≤ ‖A + c • V - w‖ + ‖(c - ct) • (V - cellCenter s (gridIndex s V))‖ :=
          norm_sub_le _ _
      _ ≤ 2 * ε + ε := add_le_add h1 h2
      _ = 3 * ε := by ring
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) h2
  unfold InRectangle
  simp only [mul_one]
  constructor
  · exact (Complex.abs_re_le_norm _).trans (by linarith)
  · exact (Complex.abs_im_le_norm _).trans (by linarith)

/-- A separated set of reals inside one cell of mesh `τ` has at most `τ / ε + 1` points. -/
theorem coarse_fiber_card {Ω : Type*} (C : Ω → ℝ) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (k : ℤ) (Sx : Finset Ω) (hS : ∀ x ∈ Sx, ⌊C x / τ⌋ = k)
    (hsep : ∀ x ∈ Sx, ∀ y ∈ Sx, C x ≠ C y → ε ≤ |C x - C y|) :
    ((Sx.image C).card : ℝ) ≤ τ / ε + 1 := by
  classical
  have hinj : Function.Injective (fun x : ℝ => x - τ * k) := sub_left_injective
  have hcard : ((Sx.image C).image (fun x : ℝ => x - τ * k)).card = (Sx.image C).card :=
    card_image_of_injective _ hinj
  rw [← hcard]
  apply separated_interval_card_le _ hε hτ.le
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp hy
    have hk := hS ω hω
    have hl := Int.floor_le (C ω / τ)
    have hu := Int.lt_floor_add_one (C ω / τ)
    rw [hk] at hl hu
    have hlo : τ * (k : ℝ) ≤ C ω := by
      calc τ * (k : ℝ) ≤ τ * (C ω / τ) := mul_le_mul_of_nonneg_left hl hτ.le
        _ = C ω := by field_simp
    have hhi : C ω < τ * ((k : ℝ) + 1) := by
      calc C ω = τ * (C ω / τ) := by field_simp
        _ < τ * ((k : ℝ) + 1) := mul_lt_mul_of_pos_left hu hτ
    constructor
    · linarith
    · linarith
  · intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hy
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp hx'
    obtain ⟨ω', hω', rfl⟩ := mem_image.mp hy'
    have hne : C ω ≠ C ω' := by
      intro h
      apply hxy
      rw [h]
    have := hsep ω hω ω' hω' hne
    calc ε ≤ |C ω - C ω'| := this
      _ = |C ω - τ * k - (C ω' - τ * k)| := by ring_nf

theorem log_coarse_count {ε d : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hd : 0 ≤ d) :
    Real.log (ε ^ (1 - d) / ε + 1) ≤ d * Real.log (1 / ε) + Real.log 2 := by
  have hq : ε ^ (1 - d) / ε = ε ^ (-d) := by
    rw [show (1 - d) = (-d) + 1 by ring, Real.rpow_add hε, Real.rpow_one]
    field_simp
  rw [hq]
  have h1 : 1 ≤ ε ^ (-d) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1.le (by linarith)
  have h2 : ε ^ (-d) + 1 ≤ 2 * ε ^ (-d) := by linarith
  have hpos : 0 < ε ^ (-d) + 1 := by linarith
  have hpos2 : 0 < ε ^ (-d) := by linarith
  calc Real.log (ε ^ (-d) + 1) ≤ Real.log (2 * ε ^ (-d)) := Real.log_le_log hpos h2
    _ = Real.log 2 + Real.log (ε ^ (-d)) := Real.log_mul (by norm_num) hpos2.ne'
    _ = d * Real.log (1 / ε) + Real.log 2 := by
        rw [Real.log_rpow hε, one_div, Real.log_inv]
        ring

section Entropy

variable {Ω : Type*} [Fintype Ω] {P : Ω → ℝ}

/-- Information of a label determined by `(J, U, Σ)`. -/
theorem mutInf_label_le (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {τ ι υ κ ν : Type*} [DecidableEq τ] [DecidableEq ι] [DecidableEq υ] [DecidableEq κ]
    [DecidableEq ν] (T : Ω → τ) (J : Ω → ι) (U : Ω → υ) (Sg : Ω → κ) (L : Ω → ν)
    (hL : ∀ ω ω', L ω' = L ω ↔ (J ω', U ω', Sg ω') = (J ω, U ω, Sg ω)) :
    mutInf P T L ≤ mutInf P T J + condEnt P U J + ent P Sg := by
  have e1 : mutInf P T L = mutInf P T (fun ω => (J ω, (U ω, Sg ω))) := by
    unfold mutInf
    have a : ent P L = ent P (fun ω => (J ω, (U ω, Sg ω))) := ent_congr P _ _ hL
    have b : ent P (fun ω => (T ω, L ω)) = ent P (fun ω => (T ω, (J ω, (U ω, Sg ω)))) := by
      apply ent_congr P _ _
      intro ω ω'
      rw [Prod.mk.injEq, Prod.mk.injEq, hL ω ω']
    rw [a, b]
  rw [e1, mutInf_pair P T J (fun ω => (U ω, Sg ω))]
  have e3 := condMutInf_le_condEnt hP T (fun ω => (U ω, Sg ω)) J
  have e4 : condEnt P (fun ω => (U ω, Sg ω)) J ≤ condEnt P U J + ent P Sg := by
    unfold condEnt
    have a : ent P (fun ω => ((U ω, Sg ω), J ω)) = ent P (fun ω => ((U ω, J ω), Sg ω)) :=
      ent_congr P _ _ (fun ω ω' => by simp only [Prod.mk.injEq]; tauto)
    have b := ent_pair_le hP hP1 (fun ω => (U ω, J ω)) Sg
    linarith
  linarith

/-- The conditional entropy of a time splits along a coarsening of it. -/
theorem condEnt_coarse_split {τ : Type*} [DecidableEq τ] (T : Ω → τ) (C : Ω → ℝ)
    (g : ℝ → ℝ) :
    condEnt P C T = condEnt P C (fun ω => (T ω, g (C ω))) + condEnt P (fun ω => g (C ω)) T := by
  unfold condEnt
  have a : ent P (fun ω => (C ω, T ω)) = ent P (fun ω => (C ω, (T ω, g (C ω)))) :=
    ent_congr P _ _ (fun ω ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, by rw [h1]⟩
      · rintro ⟨h1, h2, -⟩
        exact ⟨h1, h2⟩)
  have b := ent_pair_comm P T (fun ω => g (C ω))
  linarith

end Entropy

/-- The fine time given the particle and the coarse time. -/
theorem condEnt_coarse_le {n m : ℕ} {P : Fin n × Fin m → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (hP1 : ∑ ω, P ω = 1) (c : Fin m → ℝ) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hsep : ∀ j k, c j ≠ c k → ε ≤ |c j - c k|) :
    condEnt P (fun x => c x.2) (fun x => (x.1, coarseTime τ (c x.2))) ≤
      Real.log (τ / ε + 1) := by
  have h := condEnt_le_log_of_card hP (fun x => c x.2)
    (fun x => (x.1, coarseTime τ (c x.2))) (N := τ / ε + 1) (by
      intro ω _
      apply coarse_fiber_card (fun x : Fin n × Fin m => c x.2) hε hτ ⌊c ω.2 / τ⌋
      · intro x hx
        rw [mem_filter] at hx
        obtain ⟨_, _, hx2⟩ := hx
        exact coarseTime_floor_eq hτ (Prod.mk.inj hx2).2
      · intro x _ y _ hxy
        exact hsep x.2 y.2 hxy)
  rw [hP1, mul_one] at h
  exact h

end StepOne

open StepOne in
theorem velocity_spread {γ β κ ε h D d : ℝ} {n m : ℕ} {p : Fin n → Fin m → ℝ}
    {V A₀ : Fin n → ℂ} {c : Fin m → ℝ} {r z w : Fin m → ℂ}
    (hε : 0 < ε) (hε1 : ε < 1) (hd : 0 < d) (hd2 : d ≤ 1 / 2)
    (hT : ZeroTable ε γ h p V A₀ c r z w) (hU : UnivAt γ β κ ε)
    (hS : (h + β - D) * Real.log (1 / ε) ≤ tabScore p c) :
    (β * d - D - κ) * Real.log (1 / ε) - 10 ≤
      condEnt (lawOf p) (fun x => gridIndex (ε ^ d) (V x.1)) Prod.snd := by
  classical
  obtain ⟨hp, hprob, hnorm, hc, hsep, hcompat, hroot⟩ := hT
  have hs : 0 < ε ^ d := Real.rpow_pos_of_pos hε d
  have hτ : 0 < ε ^ (1 - d) := Real.rpow_pos_of_pos hε (1 - d)
  have hτs : ε ^ (1 - d) * ε ^ d = ε := by
    rw [← Real.rpow_add hε, show 1 - d + d = (1 : ℝ) by ring, Real.rpow_one]
  have hl : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr hε1)
  have hexp : ε ^ (d + (1 - d)) = ε := by
    rw [show d + (1 - d) = (1 : ℝ) by ring, Real.rpow_one]
  -- cover sublabels
  have hcov : ∀ i j, ∃ σ : (Bool × Bool) × (Bool × Bool), 0 < p i j →
      InRectangle (A₀ i + coarseTime (ε ^ (1 - d)) (c j) • V i)
        (coverShift ε (w j - (c j - coarseTime (ε ^ (1 - d)) (c j)) •
          cellCenter (ε ^ d) (gridIndex (ε ^ d) (V i))) σ) 1 ε ε := by
    intro i j
    by_cases hij : 0 < p i j
    · have hrect := position_rect hs hτs (hc j).2 (hcompat i j hij).2
        (sub_nonneg.mpr (coarseTime_le hτ (c j))) (sub_coarseTime_lt hτ (c j))
      obtain ⟨σ, hσ⟩ := exists_coverShift hrect
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨((false, false), (false, false)), fun h => absurd h hij⟩
  choose σ hσ using hcov
  -- the labels of the test table
  let label : Fin n × Fin m → Fin m × (ℤ × ℤ) × ((Bool × Bool) × (Bool × Bool)) :=
    fun x => (x.2, gridIndex (ε ^ d) (V x.1), σ x.1 x.2)
  let S := (univ : Finset (Fin n × Fin m)).image label
  have hmem : ∀ x, label x ∈ S := fun x => mem_image_of_mem label (mem_univ x)
  let q : Fin n → {y // y ∈ S} → ℝ := fun i y => ∑ j, if label (i, j) = y.1 then p i j else 0
  let ct' : {y // y ∈ S} → ℝ := fun y => coarseTime (ε ^ (1 - d)) (c y.1.1)
  let r' : {y // y ∈ S} → ℂ := fun _ => 1
  let z' : {y // y ∈ S} → ℂ := fun y => cellCenter (ε ^ d) y.1.2.1
  let w' : {y // y ∈ S} → ℂ := fun y =>
    coverShift ε (w y.1.1 - (c y.1.1 - coarseTime (ε ^ (1 - d)) (c y.1.1)) •
      cellCenter (ε ^ d) y.1.2.1) y.1.2.2
  have hq_nonneg : ∀ i y, 0 ≤ q i y := by
    intro i y
    apply sum_nonneg
    intro j _
    split_ifs
    · exact hp i j
    · exact le_rfl
  have hq_row : ∀ i, ∑ y, q i y = ∑ j, p i j := by
    intro i
    show (∑ y : {y // y ∈ S}, ∑ j, if label (i, j) = y.1 then p i j else 0) = ∑ j, p i j
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_eq_single (⟨label (i, j), hmem (i, j)⟩ : {y // y ∈ S})]
    · simp
    · intro y _ hy
      rw [if_neg]
      intro h
      apply hy
      exact Subtype.ext h.symm
    · intro h
      exact absurd (mem_univ _) h
  have hq_pos : ∀ i (y : {y // y ∈ S}), 0 < q i y → ∃ j, label (i, j) = y.1 ∧ 0 < p i j := by
    intro i y hy
    by_contra hne
    push_neg at hne
    have hle : q i y ≤ 0 := by
      apply sum_nonpos
      intro j _
      split_ifs with h
      · exact hne j h
      · exact le_rfl
    linarith
  have hq_prob : ∑ i, ∑ y, q i y = 1 := by
    rw [sum_congr rfl fun i _ => hq_row i]
    exact hprob
  have hc' : ∀ y, ct' y ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r' y‖ = 1 := by
    intro y
    refine ⟨⟨coarseTime_nonneg hτ (hc y.1.1).1.1, ?_⟩, norm_one⟩
    exact (coarseTime_le hτ (c y.1.1)).trans (hc y.1.1).1.2
  have hsep' : ∀ y y', ct' y ≠ ct' y' → ε ^ (1 - d) ≤ |ct' y - ct' y'| :=
    fun y y' hyy => coarseTime_sep hτ hyy
  have hcompat' : ∀ i y, 0 < q i y →
      InRectangle (V i) (z' y) (r' y) (ε ^ d) (ε ^ d) ∧
      InRectangle (A₀ i + ct' y • V i) (w' y) (r' y) (ε ^ (d + (1 - d)))
        (ε ^ (d + (1 - d))) := by
    intro i y hy
    obtain ⟨j, hj, hpij⟩ := hq_pos i y hy
    have h1 : y.1.1 = j := by rw [← hj]
    have h2 : y.1.2.1 = gridIndex (ε ^ d) (V i) := by rw [← hj]
    have h3 : y.1.2.2 = σ i j := by rw [← hj]
    show InRectangle (V i) (cellCenter (ε ^ d) y.1.2.1) 1 (ε ^ d) (ε ^ d) ∧
      InRectangle (A₀ i + coarseTime (ε ^ (1 - d)) (c y.1.1) • V i)
        (coverShift ε (w y.1.1 - (c y.1.1 - coarseTime (ε ^ (1 - d)) (c y.1.1)) •
          cellCenter (ε ^ d) y.1.2.1) y.1.2.2) 1 (ε ^ (d + (1 - d))) (ε ^ (d + (1 - d)))
    rw [h1, h2, h3, hexp]
    exact ⟨cell_inRectangle hs (V i), hσ i j hpij⟩
  have hroot' : CapMassBound ε γ 1 (fun i => ∑ y, q i y) V A₀ h := by
    have e : (fun i => ∑ y, q i y) = fun i => ∑ j, p i j := funext hq_row
    rw [e]
    exact hroot
  have hb := hU (1 - d) d d (by linarith) (by linarith) hd.le le_rfl (by linarith) n
    {y // y ∈ S} q V A₀ ct' r' z' w' h hq_nonneg hq_prob hc' hsep' hcompat' hroot'
  -- the score of the test table in terms of the original law
  let F : Fin n × Fin m → Fin n × {y // y ∈ S} := fun x => (x.1, ⟨label x, hmem x⟩)
  have hpush : lawOf q = push (lawOf p) F := by
    funext x
    obtain ⟨i, y⟩ := x
    show q i y = ∑ x' : Fin n × Fin m, if F x' = (i, y) then lawOf p x' else 0
    rw [Fintype.sum_prod_type, sum_eq_single i]
    · apply sum_congr rfl
      intro j _
      apply if_congr _ rfl rfl
      show label (i, j) = y.1 ↔ ((i, ⟨label (i, j), hmem (i, j)⟩) : Fin n × {y // y ∈ S}) = (i, y)
      constructor
      · intro h
        exact Prod.ext rfl (Subtype.ext h)
      · intro h
        exact congrArg (fun x : Fin n × {y // y ∈ S} => x.2.1) h
    · intro i' _ hi'
      apply sum_eq_zero
      intro j _
      rw [if_neg]
      intro h
      exact hi' (congrArg Prod.fst h)
    · intro h
      exact absurd (mem_univ i) h
  set P := lawOf p with hPdef
  have hP : ∀ x, 0 ≤ P x := fun x => hp x.1 x.2
  have hP1 : ∑ x, P x = 1 := by
    rw [Fintype.sum_prod_type]
    exact hprob
  have hscore : tabScore q ct' =
      2 * condEnt P (fun x => coarseTime (ε ^ (1 - d)) (c x.2)) Prod.fst -
        mutInf P Prod.fst (fun x => (⟨label x, hmem x⟩ : {y // y ∈ S})) := by
    unfold tabScore
    rw [hpush, score_push]
    rfl
  have hSp : tabScore p c = 2 * condEnt P (fun x => c x.2) Prod.fst -
      mutInf P Prod.fst Prod.snd := rfl
  -- information of the test label
  have hE1 : mutInf P Prod.fst (fun x => (⟨label x, hmem x⟩ : {y // y ∈ S})) ≤
      mutInf P Prod.fst Prod.snd +
        condEnt P (fun x => gridIndex (ε ^ d) (V x.1)) Prod.snd + Real.log 16 := by
    have h1 := mutInf_label_le hP hP1 Prod.fst Prod.snd
      (fun x => gridIndex (ε ^ d) (V x.1)) (fun x => σ x.1 x.2)
      (fun x => (⟨label x, hmem x⟩ : {y // y ∈ S}))
      (fun ω ω' => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩)
    have h2 : ent P (fun x => σ x.1 x.2) ≤ Real.log 16 := by
      have h3 := ent_le_log_card hP hP1 (fun x => σ x.1 x.2)
      have hcard : ((univ.image fun x : Fin n × Fin m => σ x.1 x.2).card : ℝ) ≤ 16 := by
        have := card_le_univ (univ.image fun x : Fin n × Fin m => σ x.1 x.2)
        have h16 : Fintype.card ((Bool × Bool) × (Bool × Bool)) = 16 := by
          simp [Fintype.card_prod, Fintype.card_bool]
        rw [h16] at this
        exact_mod_cast this
      rcases Nat.eq_zero_or_pos (univ.image fun x : Fin n × Fin m => σ x.1 x.2).card with
        h0 | hpos
      · rw [h0, Nat.cast_zero, Real.log_zero] at h3
        have : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
        linarith
      · exact h3.trans (Real.log_le_log (by exact_mod_cast hpos) hcard)
    linarith
  -- coarse time entropy
  have hE2 : condEnt P (fun x => c x.2) Prod.fst ≤
      condEnt P (fun x => coarseTime (ε ^ (1 - d)) (c x.2)) Prod.fst +
        (d * Real.log (1 / ε) + Real.log 2) := by
    have h1 := condEnt_coarse_split (P := P) Prod.fst (fun x => c x.2)
      (coarseTime (ε ^ (1 - d)))
    have h2 := condEnt_coarse_le hP hP1 c hε hτ hsep
    have h3 := log_coarse_count hε hε1 hd.le
    have e : (fun ω : Fin n × Fin m => (ω.1, coarseTime (ε ^ (1 - d)) (c ω.2))) =
        fun x => (x.1, coarseTime (ε ^ (1 - d)) (c x.2)) := rfl
    rw [h1]
    linarith
  -- final arithmetic
  have hb' : tabScore q ct' ≤ (h + β * (1 - d) + κ - 2 * d) * Real.log (1 / ε) := by
    have h1 : tabScore q ct' / Real.log (1 / ε) ≤ h + β * (1 - d) + κ - 2 * d := by
      have : (1 + γ) * d + (1 - γ) * d = 2 * d := by ring
      linarith
    rwa [div_le_iff₀ hl] at h1
  have hid : (h + β * (1 - d) + κ - 2 * d) * Real.log (1 / ε) +
      2 * (d * Real.log (1 / ε)) =
      (h + β - D) * Real.log (1 / ε) - (β * d - D - κ) * Real.log (1 / ε) := by ring
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hlog2 := Real.log_two_lt_d9
  rw [hSp] at hS
  rw [hscore] at hb'
  linarith

end Submission.Obl.br3_isotropic_uniform_rate_gap
