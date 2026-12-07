import Submission.Obl.Configuration__poweredAngularComparison.Scales

/-! The cutoff error in Cartesian coordinates is integrable and tends to zero on the full cylinder. -/

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Set Filter MeasureTheory
open Submission.Lib CubicalGraphStokes GraphCutoffFlux SectorCutoffIntegration
open scoped Topology ContDiff

noncomputable section

abbrev Field := Coords 19 → Coords 19 [⋀^Fin 18]→L[ℝ] ℝ
def closedDomain (m : ℕ) : Set (Coords (m+16)) := {x | ∀ i, front m x i ∈ Icc 0 1}

theorem isOpen_domain (m : ℕ) : IsOpen (domain m) := by
  rw [show domain m = (front m) ⁻¹' (univ.pi fun _ ↦ Ioo 0 1) by ext x; simp [domain]]
  apply IsOpen.preimage _ (isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo))
  exact
    (continuous_pi fun _ ↦ continuous_apply _)

theorem domain_subset_closedDomain (m : ℕ) : domain m ⊆ closedDomain m :=
  fun _ hx i ↦ Ioo_subset_Icc_self (hx i)

theorem mapsTo_chart (m : ℕ) (O : Order) : MapsTo (chart m O) (box m) (domain m) := by
  intro x hx i
  exact (show front m (chart m O x) i = _ from chart_front m O x i) ▸ (mem_box.mp hx).1 i

def GoodField (A : Field) : Prop := ∀ x ∈ closedDomain 3, regular 3 x →
    ContDiffAt ℝ 1 A x ∧ extDeriv A x = 0

def chartConditions (O : Order) (A B : Field) : Prop :=
  (∀ x ∈ Icc 0 (upper 3), ContDiffAt ℝ 1 B x) ∧
  EqOn B (pullForm (chart 3 O) A) {x ∈ Icc 0 (upper 3) | ∀ k, 0 < ratios 3 x k} ∧
  ∀ j i, i ∈ slots 3 O j → ∀ x ∈ Icc 0 (upper 3), x i = 0 → normalCoefficients B i x = 0

theorem box_subset_closed (m : ℕ) : box m ⊆ Icc 0 (upper m) :=
  fun _ hx ↦ ⟨fun i ↦ (hx i trivial).1.le, fun i ↦ (hx i trivial).2.le⟩

def cutoffField (A : Field) (l : ℕ) (x : Coords 19) := cutoff 3 l x • A x
def error (A : Field) (l : ℕ) (x : Coords 19) := extDeriv (cutoffField A l) x coordinateFrame

theorem weighted_regular {A : Field} (hA : GoodField A) (l : ℕ) {x : Coords 19}
    (hx : x ∈ closedDomain 3) : ContDiffAt ℝ 1 (cutoffField A l) x := by
  by_cases hn : regular 3 x
  · exact ((smooth_cutoff 3 l).of_le (by simp)).contDiffAt.smul (hA x hx hn).1
  · apply (contDiffAt_const (c := (0 : Coords 19 [⋀^Fin 18]→L[ℝ] ℝ))).congr_of_eventuallyEq
    filter_upwards [cutoff_zero_near l hn] with y hy
    simp only [cutoffField, hy, Pi.zero_apply, zero_smul]

theorem error_continuousAt {A : Field} (hA : GoodField A) (l : ℕ) {x : Coords 19}
    (hx : x ∈ closedDomain 3) : ContinuousAt (error A l) x := by
  have h := (weighted_regular hA l hx).continuousAt_fderiv one_ne_zero
  exact (ContinuousAlternatingMap.apply ℝ _ ℝ coordinateFrame).continuous.continuousAt.comp
    ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Coords 19) ℝ).continuous.continuousAt.comp h)

theorem error_zero_far (A : Field) (l : ℕ) {x : Coords 19} {i : Fin 16}
    (hx : Real.exp l < |ratios 3 x i|) : error A l x = 0 := by
  have hc : Continuous (fun y ↦ |ratios 3 y i|) := (continuous_apply _).abs
  have he : cutoffField A l =ᶠ[𝓝 x] 0 := by
    filter_upwards [(hc.continuousAt (x := x)) (lt_mem_nhds hx)] with y hy
    rw [cutoffField, cutoff_zero_far l hy, zero_smul, Pi.zero_apply]
  unfold error extDeriv
  rw [he.fderiv_eq, fderiv_zero]
  change (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Coords 19) ℝ 0) coordinateFrame = 0
  rw [map_zero]; rfl

/-- A box with a margin of width one beyond the support of the cutoff. -/
def bound (l : ℕ) : ℝ := Real.exp l + 1
def lowerWindow (m l : ℕ) : Coords (m+16) := Fin.append (fun _ ↦ 0) (fun _ ↦ -(bound l))
def upperWindow (m l : ℕ) : Coords (m+16) := Fin.append (fun _ ↦ 1) (fun _ ↦ bound l)

theorem bound_pos (l : ℕ) : 0 < bound l := by unfold bound; positivity

theorem window_le (m l : ℕ) : lowerWindow m l ≤ upperWindow m l := by
  intro i
  cases i using Fin.addCases <;> simp [lowerWindow, upperWindow, (bound_pos _).le]

theorem window_closed {m l : ℕ} {x : Coords (m+16)} :
    x ∈ Icc (lowerWindow m l) (upperWindow m l) ↔
    x ∈ closedDomain m ∧ ∀ i, |ratios m x i| ≤ bound l := by
  constructor
  · intro h
    exact ⟨fun i ↦ by simpa [lowerWindow,upperWindow,front] using And.intro (h.1 (i.castAdd 16)) (h.2 (i.castAdd 16)),
      fun i ↦ abs_le.mpr (by simpa [lowerWindow,upperWindow,ratios] using And.intro (h.1 (i.natAdd m)) (h.2 (i.natAdd m)))⟩
  · rintro ⟨h,k⟩
    constructor <;> intro j <;> cases j using Fin.addCases with
    | left i => first | simpa [lowerWindow,front] using (h i).1 | simpa [upperWindow,front] using (h i).2
    | right i => first | simpa [lowerWindow,ratios] using (abs_le.mp (k i)).1 | simpa [upperWindow,ratios] using (abs_le.mp (k i)).2

theorem window_open {m l : ℕ} {x : Coords (m+16)} :
    x ∈ openBox (lowerWindow m l) (upperWindow m l) ↔
    x ∈ domain m ∧ ∀ i, |ratios m x i| < bound l := by
  constructor
  · intro h
    exact ⟨fun i ↦ by simpa [lowerWindow,upperWindow,front] using h (i.castAdd 16) trivial,
      fun i ↦ abs_lt.mpr (by simpa [lowerWindow,upperWindow,ratios] using h (i.natAdd m) trivial)⟩
  · rintro ⟨h,k⟩ j _
    cases j using Fin.addCases with
    | left i => simpa [lowerWindow, upperWindow,front] using h i
    | right i => simpa [lowerWindow, upperWindow,ratios] using abs_lt.mp (k i)

theorem error_outside_window (A : Field) (l : ℕ) {x : Coords 19} (hx : x ∈ domain 3)
    (hw : x ∉ openBox (lowerWindow 3 l) (upperWindow 3 l)) : error A l x = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, bound l ≤ |ratios 3 x i| := by simpa [window_open,hx] using hw
  exact error_zero_far A l ((lt_add_one _).trans_le hi)

theorem integrableOn_error {A : Field} (hA : GoodField A) (l : ℕ) :
    IntegrableOn (error A l) (domain 3) := by
  apply IntegrableOn.of_inter_support (isOpen_domain 3).measurableSet
  have h : ContinuousOn (error A l) (Icc (lowerWindow 3 l) (upperWindow 3 l)) :=
    fun _ hx ↦ (error_continuousAt hA l (window_closed.mp hx).1).continuousWithinAt
  apply (h.integrableOn_compact isCompact_Icc).mono_set
  intro x hx
  apply window_closed.mpr
  refine ⟨domain_subset_closedDomain 3 hx.1, fun i ↦ ?_⟩
  by_contra! hh
  exact hx.2 (error_zero_far A l ((lt_add_one _).trans hh))

theorem error_limit {A : Field} (hA : GoodField A)
    (hchart : ∀ O, ∃ B, chartConditions O A B) :
    Tendsto (fun l ↦ ∫ x in domain 3, |error A l x|) atTop (𝓝 0) := by
  apply tendsto_abs_of_finite_cover orders (isOpen_domain 3).measurableSet (fun O ↦ chart 3 O '' box 3)
    (fun O _ ↦ chart_image_measurable 3 O)
  · filter_upwards [ae_chart_cover 3] with y hh hy
    obtain ⟨O,hm⟩ := hh hy
    exact ⟨O,mem_orders O,hm⟩
  · intro l O _
    exact ((integrableOn_error hA l).mono_set (mapsTo_chart 3 O).image_subset).abs
  · intro O _
    obtain ⟨B,hB,he,hf⟩ := hchart O
    apply cutoff_error_on_image (T := (Finset.univ : Finset Scale)) (slots 3 O)
      (a := 0) (b := upper 3) (fun _ _ _ _ ↦ rfl) (logRemainder 3 O)
      (fun j _ x hx ↦ (smoothAt_logRemainder 3 O j (fun k ↦ hx.1 (k.natAdd 3))).of_le (by simp))
      (chart 3 O) (fun x hx ↦ smoothAt_chart 3 O (fun k ↦ ((mem_box.mp hx).2 k).1))
    · apply (chart_injOn 3 O).mono
      intro x hx k; exact ((mem_box.mp hx).2 k).1
    · intro x hx
      have h := hA _ (domain_subset_closedDomain 3 (mapsTo_chart 3 O hx))
        (regular_chart 3 O (fun k ↦ ((mem_box.mp hx).2 k).1))
      exact ⟨h.1.differentiableAt one_ne_zero,h.2⟩
    · exact hB
    · exact fun x hx ↦ he ⟨box_subset_closed 3 hx, fun k ↦ ((mem_box.mp hx).2 k).1⟩
    · exact fun j _ i hi ↦ hf j i hi
    · intro l _ _
      exact (smooth_cutoff 3 l).differentiable (by simp) _
    · exact fun l ↦ cutoff_chart 3 l O

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
