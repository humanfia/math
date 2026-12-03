import Submission.Obl.k4_profile_adapted_degree_reduction.NativeBaseLines
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeFillingNumerics
import Submission.Obl.k4_physical_parent_potential_candidates.CellCatalogue

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialPlaneMenus Submission.Lib.K4PotentialStripAtlas
open scoped RealInnerProductSpace

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

set_option maxHeartbeats 1200000 in
/-- Apply accepted MK filling to the ACTUAL native affine base lines of an
original atlas source, at its SAME original state grid. No volume, moment,
cell-success or prior-normalization certificate is assumed. -/
theorem AtlasData.Valid.native_assigned_filling
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (hκ : 1 ≤ Nk^α)
    (a : Fin d.C₂) [IsFiniteMeasure (ν (γ (d.Χ a)))]
    (Λ : Set Ln) (hΛm : MeasurableSet Λ) (hΛA : Λ ⊆ d.A₂ a)
    (Source : Set Ev) (hSm : MeasurableSet Source)
    (hSF : Source ⊆ d.F₂ a) (hSL : Source ⊆ Prod.fst ⁻¹' Λ)
    {mesh width Cmk : ℝ} (hmesh : 0 < mesh) (hwidth : 0 < width)
    (hCmk : 0 ≤ Cmk) (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk)
    (aL : ℝ) {θ : ENNReal} (hθ : θ ≤ 1/1000)
    (hb : ∀ state (normal : P2) (offset : ℝ), ‖normal‖ = 1 →
      originalLaw ν E (γ (d.Χ a))
        ((Source ∩ (d.nativeCell T j γ B aL mesh a) ⁻¹' {state}) ∩
          {x | |inner ℝ normal (CoarsePlaneAssignments.nativeVelocity (d.frameOf T j a) x.1)-offset| ≤ width}) ≤
      θ*originalLaw ν E (γ (d.Χ a)) (Source ∩ (d.nativeCell T j γ B aL mesh a) ⁻¹' {state}))
    {m' : ℕ} (code : Fin m' → Fin 3 → ℤ) (hcode : Function.Injective code)
    (hcover : ∀ x ∈ Source, d.nativeCell T j γ B aL mesh a x ∈ Set.range code) :
    (width^2/(1+4*Nk^α)^3/8)*
      (((ν (γ (d.Χ a))).prod volume).real Source)^3 ≤
    (m' : ℝ)*(1000*Cmk)^2*(2*(((2 : ℝ)^T d.i)⁻¹)*mesh)^3*
      ((ν (γ (d.Χ a))).real Λ)^3 := by
  let Fr := d.frameOf T j a
  let w := γ (d.Χ a)
  let μ := originalLaw ν E w
  let z := NativeBaseLines.base Fr
  let v := CoarsePlaneAssignments.nativeVelocity Fr
  let start := Fr.t₀
  let h := Fr.q
  have hh : 0 < h := by dsimp only [h,Fr,AtlasData.frameOf]; positivity
  have hμS : μ.restrict Source = ((ν w).prod volume).restrict Source := by
    have hSE : Source ⊆ E w := fun x hx =>
      ((hd.stripParent_valid hj a).2.2.2.2.2.2.2.2.2.2.1 x (hSF hx)).1
    rw [show μ = ((ν w).prod volume).restrict (E w) from rfl,
      Measure.restrict_restrict hSm,inter_eq_left.mpr hSE]
  have hState x : Submission.Obl.k4_physical_parent_potential_candidates.assignedBaseCode mesh mesh z x =
      d.nativeCell T j γ B aL mesh a x :=
    (NativeBaseLines.assigned_code_same_mesh Fr hmesh x).trans
      (d.nativeCell_eq_baseLineCode T j γ B aL mesh a x).symm
  have hG : Source ⊆ Λ ×ˢ Icc start (start+h) := by
    intro x hx
    have ht := ((hd.stripParent_valid hj a).2.2.2.2.2.2.2.2.2.2.1 x (hSF hx)).2.2.1
    change x.2 ∈ Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i)
      (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i) at ht
    refine ⟨hSL hx,?_⟩
    change x.2 ∈ Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i)
      ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i+((2 : ℝ)^T d.i)⁻¹)
    rw [show ((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i =
      (j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i+((2 : ℝ)^T d.i)⁻¹ by ring] at ht
    exact ht
  have hbases l (hl : l ∈ Λ) := hd.native_base_line_bounds hj hκ a l (hΛA hl)
  obtain ⟨Rball,hball⟩ := Submission.Obl.k4_physical_parent_potential_candidates.finite_assignedUnitCell_ball code
  have hStrip i (normal : P2) (offset : ℝ) (hn : ‖normal‖ = 1) :
      ((((ν w).prod volume).restrict Source).restrict
        {x | x.1 ∈ Λ ∧ Submission.Obl.k4_physical_parent_potential_candidates.assignedBaseCode mesh mesh z x = code i})
        {x | |inner ℝ normal (v x.1)-offset| ≤ width} ≤
      (1/1000 : ENNReal)*(((ν w).prod volume).restrict Source)
        {x | x.1 ∈ Λ ∧ Submission.Obl.k4_physical_parent_potential_candidates.assignedBaseCode mesh mesh z x = code i} := by
    let Q : Set Ev := {x | x.1 ∈ Λ ∧
      Submission.Obl.k4_physical_parent_potential_candidates.assignedBaseCode mesh mesh z x = code i}
    let Strip : Set Ev := {x | |inner ℝ normal (v x.1)-offset| ≤ width}
    have hQeq : Q = Prod.fst ⁻¹' Λ ∩
        (d.nativeCell T j γ B aL mesh a) ⁻¹' {code i} := by
      ext x
      simp only [Q,mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_singleton_iff,hState]
    have hQm : MeasurableSet Q := by
      rw [hQeq]
      exact (hΛm.preimage measurable_fst).inter
        (d.nativeCell_measurable T j γ B aL mesh a (measurableSet_singleton (code i)))
    have hStripm : MeasurableSet Strip := measurableSet_le
      ((((continuous_const.inner continuous_id).measurable.comp
        ((NativeBaseLines.measurable_velocity Fr).comp measurable_fst)).sub_const offset).abs)
      measurable_const
    have heq : (Strip ∩ Q) ∩ Source =
        (Source ∩ (d.nativeCell T j γ B aL mesh a) ⁻¹' {code i}) ∩ Strip := by
      ext x
      simp only [mem_inter_iff,Q,mem_ofPred_eq,hState,mem_preimage,mem_singleton_iff]
      constructor
      · rintro ⟨⟨hs,hL,hc⟩,hx⟩
        exact ⟨⟨hx,hc⟩,hs⟩
      · rintro ⟨⟨hx,hc⟩,hs⟩
        exact ⟨⟨hs,hSL hx,hc⟩,hx⟩
    have heq' : Q ∩ Source = Source ∩ (d.nativeCell T j γ B aL mesh a) ⁻¹' {code i} := by
      ext x
      simp only [mem_inter_iff,Q,mem_ofPred_eq,hState,mem_preimage,mem_singleton_iff]
      constructor
      · rintro ⟨⟨hL,hc⟩,hx⟩
        exact ⟨hx,hc⟩
      · rintro ⟨hx,hc⟩
        exact ⟨⟨hSL hx,hc⟩,hx⟩
    rw [← hμS,Measure.restrict_apply hStripm,Measure.restrict_apply (hStripm.inter hQm),
      Measure.restrict_apply hQm,heq,heq']
    exact (hb (code i) normal offset hn).trans (mul_le_mul' hθ le_rfl)
  have hfill := Submission.Obl.k4_physical_parent_potential_candidates.assigned_original_filling
    (ν w) Λ hΛm h start mesh mesh (4*Nk^α) width Cmk hh hmesh hmesh le_rfl
    (by positivity) hwidth hCmk hMK (NativeBaseLines.origin Fr) v
    (NativeBaseLines.measurable_origin Fr) (NativeBaseLines.measurable_velocity Fr)
    (2*Nk^α) (by positivity) (fun l hl => (hbases l hl).1) (fun l hl => (hbases l hl).2)
    z (NativeBaseLines.measurable_base Fr) (NativeBaseLines.base_first Fr)
    (NativeBaseLines.base_affine Fr hh.ne') Source hSm hG code hcode
    (fun x hx => by simpa only [hState] using hcover x hx) Rball hball hStrip
  simpa only [w,h,Fr,AtlasData.frameOf,Measure.real,Measure.restrict_apply_univ] using hfill

/-- The real efficient original sources have a mass-free base-cell lower
bound: their unchanged old block length cancels exactly. -/
theorem AtlasData.Valid.native_occupied_cells_lower
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (hκ : 1 ≤ Nk^α)
    (a : Fin d.C₂) [IsFiniteMeasure (ν (γ (d.Χ a)))]
    [IsFiniteMeasure (originalLaw ν E (γ (d.Χ a)))]
    (Λ : Set Ln) (hΛm : MeasurableSet Λ) (hΛA : Λ ⊆ d.A₂ a)
    (Source : Set Ev) (hSm : MeasurableSet Source)
    (hSF : Source ⊆ d.F₂ a) (hSL : Source ⊆ Prod.fst ⁻¹' Λ)
    {mesh width Cmk effFloor : ℝ} (hmesh : 0 < mesh) (hwidth : 0 < width) (heffFloor : 0 ≤ effFloor)
    (hCmk : 0 ≤ Cmk) (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk)
    (aL : ℝ) {θ : ENNReal} (hθ : θ ≤ 1/1000)
    (hb : ∀ state (normal : P2) (offset : ℝ), ‖normal‖ = 1 →
      originalLaw ν E (γ (d.Χ a))
        ((Source ∩ (d.nativeCell T j γ B aL mesh a) ⁻¹' {state}) ∩
          {x | |inner ℝ normal (CoarsePlaneAssignments.nativeVelocity (d.frameOf T j a) x.1)-offset| ≤ width}) ≤
      θ*originalLaw ν E (γ (d.Χ a)) (Source ∩ (d.nativeCell T j γ B aL mesh a) ⁻¹' {state}))
    (hpos : originalLaw ν E (γ (d.Χ a)) Source ≠ 0)
    (hprior : (ENNReal.ofReal effFloor*ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹))*
      ν (γ (d.Χ a)) Λ ≤ 2*originalLaw ν E (γ (d.Χ a)) Source)
    {m' : ℕ} (code : Fin m' → Fin 3 → ℤ) (hcode : Function.Injective code)
    (hcover : ∀ x ∈ Source, d.nativeCell T j γ B aL mesh a x ∈ Set.range code) :
    (width^2/(1+4*Nk^α)^3/8)*(effFloor/4)^3 ≤ (m' : ℝ)*(1000*Cmk)^2*mesh^3 := by
  let μ := originalLaw ν E (γ (d.Χ a))
  have heq : μ Source = ((ν (γ (d.Χ a))).prod volume) Source := by
    have hSE : Source ⊆ E (γ (d.Χ a)) := fun x hx =>
      ((hd.stripParent_valid hj a).2.2.2.2.2.2.2.2.2.2.1 x (hSF hx)).1
    rw [show μ = ((ν (γ (d.Χ a))).prod volume).restrict (E (γ (d.Χ a))) from rfl,
      Measure.restrict_apply hSm,inter_eq_left.mpr hSE]
  have hM : 0 < μ.real Source := ENNReal.toReal_pos hpos (measure_ne_top μ Source)
  have hh : 0 ≤ ((2 : ℝ)^T d.i)⁻¹ := by positivity
  have hpr := ENNReal.toReal_mono (by finiteness : 2*μ Source ≠ ⊤) hprior
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal heffFloor,ENNReal.toReal_ofReal hh,
    ENNReal.toReal_ofNat] at hpr
  have hpr' : (effFloor/4)*(2*(((2 : ℝ)^T d.i)⁻¹))*((ν (γ (d.Χ a))).real Λ) ≤ μ.real Source := by
    change effFloor*(((2 : ℝ)^T d.i)⁻¹)*((ν (γ (d.Χ a))).real Λ) ≤ 2*μ.real Source at hpr
    nlinarith
  have hfill := hd.native_assigned_filling hj hκ a Λ hΛm hΛA Source hSm hSF hSL
    hmesh hwidth hCmk hMK aL hθ hb code hcode hcover
  have hreal : ((ν (γ (d.Χ a))).prod volume).real Source = μ.real Source := by
    exact congrArg ENNReal.toReal heq.symm
  rw [hreal] at hfill
  exact native_filling_cancel_time hM (by positivity : 0 ≤ effFloor/4) measureReal_nonneg
    (by positivity) (by positivity : (0 : ℝ) ≤ m') hmesh.le hpr' hfill

end
end Submission.Obl.k4_profile_adapted_degree_reduction
