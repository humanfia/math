/-
Adapted from: here:o062
Original proof: o062/x0511, f4548015,
Submission/Obl/k4_scalar_mesh_projection/CellJitter.lean.
Original finite incidence and path weights are preserved.
-/

import Mathlib

/-! Uniform redistribution inside original base cells, retaining the original
incidence and path coordinates and their unnormalized finite measures.
Original proof: o062/x0511. -/

namespace Submission.Lib.K4ScalarCoreAssembly

open Set MeasureTheory
open scoped ENNReal

/-- The original code of a half-open uniform mesh cell. -/
noncomputable def jitterCellCode {d : ℕ} (ξ : ℝ) (x : Fin d → ℝ) : Fin d → ℤ :=
  fun i => ⌊x i / ξ⌋

/-- A literal cell of the original base mesh. -/
def jitterCell {d : ℕ} (ξ : ℝ) (q : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.pi univ fun i => Ico (ξ * (q i : ℝ)) (ξ * ((q i : ℝ) + 1))

lemma measurable_jitterCellCode {d : ℕ} (ξ : ℝ) : Measurable (jitterCellCode (d := d) ξ) := by
  unfold jitterCellCode
  fun_prop

lemma measurableSet_jitterCell {d : ℕ} (ξ : ℝ) (q : Fin d → ℤ) :
    MeasurableSet (jitterCell ξ q) := by
  exact (measurableSet_pi (Set.to_countable _)).mpr (Or.inl fun _ _ => measurableSet_Ico)

lemma mem_jitterCell_iff {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    (q : Fin d → ℤ) (x : Fin d → ℝ) :
    x ∈ jitterCell ξ q ↔ jitterCellCode ξ x = q := by
  simp only [jitterCell, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico]
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [jitterCellCode, Int.floor_eq_iff]
  constructor
  · intro h
    exact ⟨(le_div_iff₀ hξ).mpr (by nlinarith [h.1]),
      (div_lt_iff₀ hξ).mpr (by nlinarith [h.2])⟩
  · intro h
    constructor
    · have := (le_div_iff₀ hξ).mp h.1
      nlinarith
    · have := (div_lt_iff₀ hξ).mp h.2
      nlinarith

lemma volume_jitterCell {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (q : Fin d → ℤ) :
    volume (jitterCell ξ q) = ENNReal.ofReal (ξ ^ d) := by
  unfold jitterCell
  rw [Real.volume_pi_Ico]
  simp_rw [show ∀ i : Fin d, ξ * ((q i : ℝ) + 1) - ξ * (q i : ℝ) = ξ by
    intro i; ring]
  simp [ENNReal.ofReal_pow hξ.le]

/-- A probability measure that redraws only the base point inside one original cell. -/
noncomputable def jitterCellLaw {d : ℕ} (ξ : ℝ) (q : Fin d → ℤ) : Measure (Fin d → ℝ) :=
  (ENNReal.ofReal (ξ ^ d))⁻¹ • volume.restrict (jitterCell ξ q)

lemma jitterCellLaw_univ {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (q : Fin d → ℤ) :
    jitterCellLaw ξ q univ = 1 := by
  simp only [jitterCellLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    volume_jitterCell hξ]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top

lemma jitterCellLaw_isProbabilityMeasure {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    (q : Fin d → ℤ) : IsProbabilityMeasure (jitterCellLaw ξ q) :=
  ⟨jitterCellLaw_univ hξ q⟩

lemma sum_restrict_code_fibers {Ω Q : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Q] [Countable Q] [MeasurableSingletonClass Q]
    (ν : Measure Ω) (code : Ω → Q) (hcode : Measurable code) :
    Measure.sum (fun q => ν.restrict {ω | code ω = q}) = ν := by
  have hd : Pairwise (fun q r : Q => Disjoint {ω | code ω = q} {ω | code ω = r}) := by
    intro q r hqr
    exact Set.disjoint_left.mpr fun _ hq hr => hqr (hq.symm.trans hr)
  have hm (q : Q) : MeasurableSet {ω | code ω = q} :=
    hcode (measurableSet_singleton q)
  have hcover : (⋃ q : Q, {ω | code ω = q}) = univ := by
    ext ω
    simp
  have h := Measure.restrict_iUnion (μ := ν) hd hm
  rw [hcover, Measure.restrict_univ] at h
  exact h.symm

/-- The enlarged finite reference keeps the original point, together with a uniform
base redraw in its original cell. No incidence weight is normalized. -/
noncomputable def jitterReference {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ν : Measure Ω) (x : Ω → Fin d → ℝ) (ξ : ℝ) : Measure (Ω × (Fin d → ℝ)) :=
  Measure.sum fun q : Fin d → ℤ =>
    (ν.restrict {ω | jitterCellCode ξ (x ω) = q}).prod (jitterCellLaw ξ q)

lemma jitterReference_map_fst {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ν : Measure Ω) (x : Ω → Fin d → ℝ) (hx : Measurable x)
    {ξ : ℝ} (hξ : 0 < ξ) :
    (jitterReference ν x ξ).map Prod.fst = ν := by
  let (q : Fin d → ℤ) : IsProbabilityMeasure (jitterCellLaw ξ q) :=
    jitterCellLaw_isProbabilityMeasure hξ q
  rw [jitterReference, Measure.map_sum measurable_fst.aemeasurable]
  simp_rw [Measure.map_fst_prod, jitterCellLaw_univ hξ, one_smul]
  exact sum_restrict_code_fibers ν _ ((measurable_jitterCellCode ξ).comp hx)

lemma jitterReference_univ {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ν : Measure Ω) (x : Ω → Fin d → ℝ) (hx : Measurable x)
    {ξ : ℝ} (hξ : 0 < ξ) :
    jitterReference ν x ξ univ = ν univ := by
  have h := congrArg (fun μ : Measure Ω => μ univ) (jitterReference_map_fst ν x hx hξ)
  rwa [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h

/-- A cap on the original discrete cells becomes a continuous base ceiling.
The coefficient C may already include the unchanged finite reference mass. -/
theorem jitterReference_base_domination {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ν : Measure Ω) (x : Ω → Fin d → ℝ) (_hx : Measurable x)
    {ξ : ℝ} (hξ : 0 < ξ) (C : ℝ≥0∞)
    (hcap : ∀ q : Fin d → ℤ,
      ν {ω | jitterCellCode ξ (x ω) = q} ≤ C * ENNReal.ofReal (ξ ^ d)) :
    (jitterReference ν x ξ).map Prod.snd ≤ C • volume := by
  let (q : Fin d → ℤ) : IsProbabilityMeasure (jitterCellLaw ξ q) :=
    jitterCellLaw_isProbabilityMeasure hξ q
  have hcells : Measure.sum (fun q : Fin d → ℤ =>
      volume.restrict (jitterCell ξ q)) = (volume : Measure (Fin d → ℝ)) := by
    have heq (q : Fin d → ℤ) : jitterCell ξ q = {u | jitterCellCode ξ u = q} :=
      Set.ext (mem_jitterCell_iff hξ q)
    simp_rw [heq]
    exact sum_restrict_code_fibers volume (jitterCellCode ξ) (measurable_jitterCellCode ξ)
  rw [jitterReference, Measure.map_sum measurable_snd.aemeasurable]
  simp_rw [Measure.map_snd_prod]
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.sum_apply _ hS, Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ ∑' q : Fin d → ℤ, C * volume.restrict (jitterCell ξ q) S := by
      apply ENNReal.tsum_le_tsum
      intro q
      simp only [Measure.smul_apply, jitterCellLaw, smul_eq_mul,
        Measure.restrict_apply_univ]
      calc
        _ ≤ (C * ENNReal.ofReal (ξ ^ d)) *
            ((ENNReal.ofReal (ξ ^ d))⁻¹ * volume.restrict (jitterCell ξ q) S) :=
          mul_le_mul' (hcap q) le_rfl
        _ = _ := by
          rw [← mul_assoc, mul_assoc C, ENNReal.mul_inv_cancel (by positivity)
            ENNReal.ofReal_ne_top, mul_one]
    _ = C * ∑' q : Fin d → ℤ, volume.restrict (jitterCell ξ q) S :=
      ENNReal.tsum_mul_left
    _ = C * volume S := by
      rw [← Measure.sum_apply _ hS, hcells]

lemma jitterReference_isFiniteMeasure {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ν : Measure Ω) [IsFiniteMeasure ν] (x : Ω → Fin d → ℝ) (hx : Measurable x)
    {ξ : ℝ} (hξ : 0 < ξ) : IsFiniteMeasure (jitterReference ν x ξ) := by
  constructor
  rw [jitterReference_univ ν x hx hξ]
  exact measure_lt_top _ _

lemma jitterCellCode_distance {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    (u v : Fin d → ℝ) (hcode : jitterCellCode ξ u = jitterCellCode ξ v) :
    ∀ i, |u i-v i| ≤ ξ := by
  have hu := (mem_jitterCell_iff hξ (jitterCellCode ξ u) u).mpr rfl
  have hv := (mem_jitterCell_iff hξ (jitterCellCode ξ u) v).mpr hcode.symm
  intro i
  have hu' := hu i (Set.mem_univ i)
  have hv' := hv i (Set.mem_univ i)
  rw [abs_le]
  constructor <;> nlinarith [hu'.1, hu'.2, hv'.1, hv'.2]

/-- The enlargement retains the original cell pointwise almost everywhere. -/
lemma jitterReference_ae_same_cell {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ν : Measure Ω) [IsFiniteMeasure ν] (x : Ω → Fin d → ℝ) (hx : Measurable x)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᵐ z ∂jitterReference ν x ξ, jitterCellCode ξ z.2 = jitterCellCode ξ (x z.1) := by
  let (q : Fin d → ℤ) : IsProbabilityMeasure (jitterCellLaw ξ q) :=
    jitterCellLaw_isProbabilityMeasure hξ q
  rw [jitterReference, Measure.ae_sum_iff]
  intro q
  have hsource : ∀ᵐ z ∂(ν.restrict {ω | jitterCellCode ξ (x ω) = q}).prod
      (jitterCellLaw ξ q), jitterCellCode ξ (x z.1) = q :=
    Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (((measurable_jitterCellCode ξ).comp hx) (measurableSet_singleton q)))
  have hbase : ∀ᵐ y ∂jitterCellLaw ξ q, y ∈ jitterCell ξ q :=
    Measure.ae_smul_measure (ae_restrict_mem (measurableSet_jitterCell ξ q)) _
  have htarget := (Measure.quasiMeasurePreserving_snd
    (μ := ν.restrict {ω | jitterCellCode ξ (x ω) = q})).ae hbase
  filter_upwards [hsource, htarget] with z hz hz'
  exact ((mem_jitterCell_iff hξ q z.2).mp hz').trans hz.symm

/-- Each enlarged base coordinate moves by at most the unchanged mesh width. -/
theorem jitterReference_ae_distance {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ν : Measure Ω) [IsFiniteMeasure ν] (x : Ω → Fin d → ℝ) (hx : Measurable x)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᵐ z ∂jitterReference ν x ξ, ∀ i, |z.2 i-x z.1 i| ≤ ξ := by
  filter_upwards [jitterReference_ae_same_cell ν x hx hξ] with z hz
  exact jitterCellCode_distance hξ _ _ hz

/-- Place the new base coordinate beside the original reference, leaving the path
parameter last. -/
def jitterLastSwap {Ω T B : Type*} (z : (Ω × T) × B) : (Ω × B) × T :=
  ((z.1.1,z.2),z.1.2)

lemma measurable_jitterLastSwap {Ω T B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace B] :
    Measurable (jitterLastSwap : (Ω × T) × B → (Ω × B) × T) := by
  unfold jitterLastSwap
  fun_prop

lemma measurePreserving_jitterLastSwap {Ω T B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace B]
    (ν : Measure Ω) (τ : Measure T) (σ : Measure B)
    [SFinite ν] [SFinite τ] [SFinite σ] :
    MeasurePreserving (jitterLastSwap : (Ω × T) × B → (Ω × B) × T)
      ((ν.prod τ).prod σ) ((ν.prod σ).prod τ) := by
  have h₁ := measurePreserving_prodAssoc ν τ σ
  have h₂ := (MeasurePreserving.id ν).prod
    (Measure.measurePreserving_swap (μ := τ) (ν := σ))
  have h₃ := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc ν σ τ)
  exact h₃.comp (h₂.comp h₁)

/-- Apply the same cell redraw to an actual path law; its original reference and
path coordinates remain as explicit coordinates. -/
noncomputable def jitterPath {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {d : ℕ} (μ : Measure (Ω × T)) (x : Ω → Fin d → ℝ) (ξ : ℝ) :
    Measure ((Ω × (Fin d → ℝ)) × T) :=
  (jitterReference μ (fun z => x z.1) ξ).map jitterLastSwap

/-- Enlarging the reference preserves the original product ceiling, with exactly
the same constant and no posterior normalization. -/
theorem jitterPath_domination {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {d : ℕ} (ν : Measure Ω) (τ : Measure T) [SFinite ν] [SFinite τ]
    (μ : Measure (Ω × T)) (x : Ω → Fin d → ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (L : ℝ≥0∞) (hdom : μ ≤ L • ν.prod τ) :
    jitterPath μ x ξ ≤ L • (jitterReference ν x ξ).prod τ := by
  let (q : Fin d → ℤ) : IsProbabilityMeasure (jitterCellLaw ξ q) :=
    jitterCellLaw_isProbabilityMeasure hξ q
  have hq (q : Fin d → ℤ) :
      ((μ.restrict {z | jitterCellCode ξ (x z.1) = q}).prod (jitterCellLaw ξ q)).map
        jitterLastSwap ≤
      L • ((ν.restrict {ω | jitterCellCode ξ (x ω) = q}).prod
        (jitterCellLaw ξ q)).prod τ := by
    have hrestrict : μ.restrict {z | jitterCellCode ξ (x z.1) = q} ≤
        L • (ν.restrict {ω | jitterCellCode ξ (x ω) = q}).prod τ := by
      have hh := Measure.restrict_mono_measure hdom {z | jitterCellCode ξ (x z.1) = q}
      rw [Measure.restrict_smul,
        show {z : Ω × T | jitterCellCode ξ (x z.1) = q} =
          {ω | jitterCellCode ξ (x ω) = q} ×ˢ (univ : Set T) by ext z; simp,
        ← Measure.restrict_prod_eq_prod_univ] at hh
      simpa only [Set.prod_univ, Set.preimage_ofPred_eq] using hh
    have hh := Measure.map_mono (Measure.prod_mono hrestrict (le_refl (jitterCellLaw ξ q)))
      (measurable_jitterLastSwap (Ω := Ω) (T := T) (B := Fin d → ℝ))
    rw [Measure.prod_smul_left,
      Measure.map_smul L measurable_jitterLastSwap.aemeasurable,
      (measurePreserving_jitterLastSwap
        (ν.restrict {ω | jitterCellCode ξ (x ω) = q}) τ (jitterCellLaw ξ q)).map_eq] at hh
    exact hh
  have htarget : (jitterReference ν x ξ).prod τ = Measure.sum
      (fun q : Fin d → ℤ =>
        ((ν.restrict {ω | jitterCellCode ξ (x ω) = q}).prod
          (jitterCellLaw ξ q)).prod τ) :=
    Measure.prod_sum_left _ _
  unfold jitterPath jitterReference
  rw [Measure.map_sum measurable_jitterLastSwap.aemeasurable]
  change Measure.sum _ ≤ L • (jitterReference ν x ξ).prod τ
  rw [htarget]
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.sum_apply _ hS, Measure.smul_apply, smul_eq_mul,
    Measure.sum_apply _ hS, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro q
  exact hq q S

/-- Forgetting the added base coordinate recovers the entire unchanged original
path law, including its original mass and all original successful events. -/
theorem jitterPath_original_law {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {d : ℕ} (μ : Measure (Ω × T)) (x : Ω → Fin d → ℝ) (hx : Measurable x)
    {ξ : ℝ} (hξ : 0 < ξ) :
    (jitterPath μ x ξ).map (fun z => (z.1.1,z.2)) = μ := by
  unfold jitterPath
  rw [Measure.map_map (by fun_prop) measurable_jitterLastSwap]
  exact jitterReference_map_fst μ (fun z => x z.1) (hx.comp measurable_fst) hξ

/-- Every original measurable path event retains exactly its original mass. -/
theorem jitterPath_original_event {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {d : ℕ} (μ : Measure (Ω × T)) (x : Ω → Fin d → ℝ) (hx : Measurable x)
    {ξ : ℝ} (hξ : 0 < ξ) (S : Set (Ω × T)) (hS : MeasurableSet S) :
    jitterPath μ x ξ {z | (z.1.1,z.2) ∈ S} = μ S := by
  have hforget : Measurable (fun z : (Ω × (Fin d → ℝ)) × T => (z.1.1,z.2)) := by fun_prop
  have h := congrArg (fun η : Measure (Ω × T) => η S) (jitterPath_original_law μ x hx hξ)
  rwa [Measure.map_apply hforget hS] at h

lemma jitterPath_univ {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {d : ℕ} (μ : Measure (Ω × T)) (x : Ω → Fin d → ℝ) (hx : Measurable x)
    {ξ : ℝ} (hξ : 0 < ξ) : jitterPath μ x ξ univ = μ univ := by
  simpa using jitterPath_original_event μ x hx hξ univ MeasurableSet.univ

/-- The actual path lift changes only the initial polynomial base coordinate,
by at most one original mesh width in each direction. -/
theorem jitterPath_ae_distance {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {d : ℕ} (μ : Measure (Ω × T)) [IsFiniteMeasure μ]
    (x : Ω → Fin d → ℝ) (hx : Measurable x) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᵐ z ∂jitterPath μ x ξ, ∀ i, |z.1.2 i-x z.1.1 i| ≤ ξ := by
  have hmeas : MeasurableSet {z : (Ω × (Fin d → ℝ)) × T |
      ∀ i, |z.1.2 i-x z.1.1 i| ≤ ξ} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (by fun_prop) measurable_const
  apply (ae_map_iff measurable_jitterLastSwap.aemeasurable hmeas).mpr
  exact jitterReference_ae_distance μ (fun z => x z.1) (hx.comp measurable_fst) hξ

end Submission.Lib.K4ScalarCoreAssembly
