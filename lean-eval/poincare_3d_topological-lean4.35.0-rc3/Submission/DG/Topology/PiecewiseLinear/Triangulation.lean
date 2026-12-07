-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Arrangement.lean, DifferentialGeometry/Topology/PiecewiseLinear/CellComplex.lean, DifferentialGeometry/Topology/PiecewiseLinear/Triangulation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Basic.Sign.Defs
import Submission.DG.Topology.PiecewiseLinear.Polyhedra
import Submission.DG.Topology.PiecewiseLinear.Derived

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Arrangement.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem signType_cases_of_sign {a : ℝ} {s : SignType} :
    (SignType.sign a = s ∨ SignType.sign a = 0) ↔
      (s = 0 → a = 0) ∧ (s = 1 → 0 ≤ a) ∧ (s = -1 → a ≤ 0) := by
  rcases s with _ | _ | _
  · simp [sign_eq_zero_iff]
  · constructor
    · rintro (h | h)
      · exact ⟨fun h0 => by simp at h0, fun h1 => by simp at h1, fun _ => (sign_eq_neg_one_iff.mp
          h).le⟩
      · exact ⟨fun h0 => by simp at h0, fun h1 => by simp at h1, fun _ => (sign_eq_zero_iff.mp
          h).le⟩
    · rintro ⟨-, -, h⟩
      rcases (h rfl).lt_or_eq with h' | h'
      · exact Or.inl (sign_eq_neg_one_iff.mpr h')
      · exact Or.inr (sign_eq_zero_iff.mpr h')
  · constructor
    · rintro (h | h)
      · exact ⟨fun h0 => by simp at h0, fun _ => (sign_eq_one_iff.mp h).le, fun h1 => by simp at h1⟩
      · exact ⟨fun h0 => by simp at h0, fun _ => (sign_eq_zero_iff.mp h).ge,
          fun h1 => by simp at h1⟩
    · rintro ⟨-, h, -⟩
      rcases (h rfl).lt_or_eq with h' | h'
      · exact Or.inl (sign_eq_one_iff.mpr h')
      · exact Or.inr (sign_eq_zero_iff.mpr h'.symm)

theorem isClosed_setOf_imp {X : Type*} [TopologicalSpace X] (p : Prop) {q : X → Prop}
    (hq : IsClosed {y | q y}) : IsClosed {y | p → q y} := by
  by_cases hp : p
  · have h : {y : X | p → q y} = {y | q y} := by
      ext y
      simp [hp]
    rw [h]
    exact hq
  · have h : {y : X | p → q y} = univ := by
      ext y
      simp [hp]
    rw [h]
    exact isClosed_univ

theorem isOpen_setOf_imp {X : Type*} [TopologicalSpace X] (p : Prop) {q : X → Prop}
    (hq : IsOpen {y | q y}) : IsOpen {y | p → q y} := by
  by_cases hp : p
  · have h : {y : X | p → q y} = {y | q y} := by
      ext y
      simp [hp]
    rw [h]
    exact hq
  · have h : {y : X | p → q y} = univ := by
      ext y
      simp [hp]
    rw [h]
    exact isOpen_univ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Cells

variable {ι : Type*} (l : ι → E →ᵃ[ℝ] ℝ)

def SignLE (σ σ' : ι → SignType) : Prop := ∀ k, σ k = σ' k ∨ σ k = 0

theorem SignLE.refl (σ : ι → SignType) : SignLE σ σ := fun _ => Or.inl rfl

theorem SignLE.trans {σ σ' σ'' : ι → SignType} (h : SignLE σ σ') (h' : SignLE σ' σ'') :
    SignLE σ σ'' := fun k => by
  rcases h k with h1 | h1
  · rw [h1]
    exact h' k
  · exact Or.inr h1

theorem SignLE.antisymm {σ σ' : ι → SignType} (h : SignLE σ σ') (h' : SignLE σ' σ) : σ = σ' := by
  funext k
  rcases h k with h1 | h1
  · exact h1
  · rcases h' k with h2 | h2
    · exact h2.symm
    · rw [h1, h2]

noncomputable def signVec (x : E) : ι → SignType := fun k => SignType.sign (l k x)

def openCell (σ : ι → SignType) : Set E := {y | signVec l y = σ}

def closedCell (σ : ι → SignType) : Set E := {y | SignLE (signVec l y) σ}

theorem mem_openCell_iff {σ : ι → SignType} {y : E} : y ∈ openCell l σ ↔ signVec l y = σ := Iff.rfl

theorem mem_closedCell_iff {σ : ι → SignType} {y : E} :
    y ∈ closedCell l σ ↔ SignLE (signVec l y) σ := Iff.rfl

theorem mem_openCell_signVec (x : E) : x ∈ openCell l (signVec l x) := rfl

theorem openCell_subset_closedCell (σ : ι → SignType) : openCell l σ ⊆ closedCell l σ :=
  fun _ hy => hy ▸ SignLE.refl _

theorem closedCell_mono {σ σ' : ι → SignType} (h : SignLE σ σ') :
    closedCell l σ ⊆ closedCell l σ' :=
  fun _ hy => SignLE.trans hy h

theorem closedCell_signVec_subset {σ : ι → SignType} {y : E} (hy : y ∈ closedCell l σ) :
    closedCell l (signVec l y) ⊆ closedCell l σ :=
  closedCell_mono l hy

theorem openCell_signVec_subset {σ : ι → SignType} {y : E} (hy : y ∈ closedCell l σ) :
    openCell l (signVec l y) ⊆ closedCell l σ :=
  (openCell_subset_closedCell l _).trans (closedCell_signVec_subset l hy)

theorem openCell_disjoint {σ σ' : ι → SignType} (h : σ ≠ σ') :
    Disjoint (openCell l σ) (openCell l σ') :=
  Set.disjoint_left.mpr fun _ hy hy' => h (hy.symm.trans hy')

theorem signLE_of_openCell_subset_closedCell {σ σ' : ι → SignType} {x : E} (hx : x ∈ openCell l σ)
    (h : openCell l σ ⊆ closedCell l σ') : SignLE σ σ' :=
  hx ▸ h hx

theorem mem_closedCell_iff_forall {σ : ι → SignType} {y : E} :
    y ∈ closedCell l σ ↔
      ∀ k, (σ k = 0 → l k y = 0) ∧ (σ k = 1 → 0 ≤ l k y) ∧ (σ k = -1 → l k y ≤ 0) := by
  simp only [mem_closedCell_iff, SignLE, signVec, signType_cases_of_sign]

theorem eq_zero_of_mem_closedCell {σ : ι → SignType} {y : E} (hy : y ∈ closedCell l σ) {k : ι}
    (hk : σ k = 0) : l k y = 0 :=
  ((mem_closedCell_iff_forall l).mp hy k).1 hk

theorem combo_mem_openCell {σ : ι → SignType} {p y : E} (hp : p ∈ openCell l σ)
    (hy : y ∈ closedCell l σ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • p + b • y ∈ openCell l σ := by
  funext k
  have hpk : SignType.sign (l k p) = σ k := congrFun hp k
  have hyk := (mem_closedCell_iff_forall l).mp hy k
  change SignType.sign (l k (a • p + b • y)) = σ k
  rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
  rcases hσ : σ k with _ | _ | _
  · rw [hσ] at hpk hyk
    rw [sign_eq_zero_iff.mp hpk, hyk.1 rfl]
    simp
  · rw [hσ] at hpk hyk
    have h1 := sign_eq_neg_one_iff.mp hpk
    have h2 := hyk.2.2 rfl
    exact sign_eq_neg_one_iff.mpr (by nlinarith)
  · rw [hσ] at hpk hyk
    have h1 := sign_eq_one_iff.mp hpk
    have h2 := hyk.2.1 rfl
    exact sign_eq_one_iff.mpr (by nlinarith)

theorem convex_closedCell (σ : ι → SignType) : Convex ℝ (closedCell l σ) := by
  intro y hy y' hy' a b ha hb hab
  rw [mem_closedCell_iff_forall] at hy hy' ⊢
  intro k
  rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
  obtain ⟨h0, h1, h2⟩ := hy k
  obtain ⟨h0', h1', h2'⟩ := hy' k
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h0 h, h0' h]
    ring
  · nlinarith [h1 h, h1' h]
  · nlinarith [h2 h, h2' h]

theorem exists_ne_zero_eq_zero_of_notMem_openCell {σ : ι → SignType} {y : E}
    (hy : y ∈ closedCell l σ) (hyo : y ∉ openCell l σ) : ∃ k, σ k ≠ 0 ∧ l k y = 0 := by
  by_contra h
  push Not at h
  apply hyo
  funext k
  rcases hy k with h1 | h1
  · exact h1
  · by_cases hσ : σ k = 0
    · rw [hσ]
      exact h1
    · exact absurd (sign_eq_zero_iff.mp h1) (h k hσ)

theorem closedCell_subset_hyperplane {σ : ι → SignType} {k : ι} (hk : σ k = 0) :
    closedCell l σ ⊆ {y | l k y = 0} :=
  fun _ hy => eq_zero_of_mem_closedCell l hy hk

theorem mem_openCell_of_lt {σ : ι → SignType} {p x : E} (hp : p ∈ openCell l σ) {T T' : ℝ}
    (hT : 0 < T) (hlt : T < T') (hy' : p + T' • (x - p) ∈ closedCell l σ) :
    p + T • (x - p) ∈ openCell l σ := by
  have hT' : 0 < T' := hT.trans hlt
  have hcombo : p + T • (x - p) = (1 - T / T') • p + (T / T') • (p + T' • (x - p)) := by
    have hTT : T / T' * T' = T := div_mul_cancel₀ T hT'.ne'
    rw [smul_add, smul_smul, hTT, sub_smul, one_smul]
    abel
  rw [hcombo]
  exact combo_mem_openCell l hp hy' (by rw [sub_pos, div_lt_one hT']; exact hlt)
    (div_nonneg hT.le hT'.le) (by ring)

theorem exit_unique {σ : ι → SignType} {p x : E} (hp : p ∈ openCell l σ) {T T' : ℝ} (hT : 0 < T)
    (hT' : 0 < T') (hy : p + T • (x - p) ∈ closedCell l σ)
    (hy' : p + T' • (x - p) ∈ closedCell l σ) (hyo : p + T • (x - p) ∉ openCell l σ)
    (hyo' : p + T' • (x - p) ∉ openCell l σ) : T = T' := by
  rcases lt_trichotomy T T' with hlt | heq | hgt
  · exact absurd (mem_openCell_of_lt l hp hT hlt hy') hyo
  · exact heq
  · exact absurd (mem_openCell_of_lt l hp hT' hgt hy) hyo'

variable [FiniteDimensional ℝ E]

theorem isClosed_closedCell (σ : ι → SignType) : IsClosed (closedCell l σ) := by
  have h : closedCell l σ = ⋂ k, ({y | σ k = 0 → l k y = 0} ∩ {y | σ k = 1 → 0 ≤ l k y} ∩
      {y | σ k = -1 → l k y ≤ 0}) := by
    ext y
    rw [mem_closedCell_iff_forall, mem_iInter]
    refine forall_congr' fun k => ?_
    simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [h]
  refine isClosed_iInter fun k => ?_
  have hc : Continuous (l k) := (l k).continuous_of_finiteDimensional
  exact ((isClosed_setOf_imp _ (isClosed_eq hc continuous_const)).inter
    (isClosed_setOf_imp _ (isClosed_le continuous_const hc))).inter
    (isClosed_setOf_imp _ (isClosed_le hc continuous_const))

theorem exists_extension_of_mem_openCell [Finite ι] {σ : ι → SignType} {p y : E}
    (hp : p ∈ closedCell l σ) (hy : y ∈ openCell l σ) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) δ, y + t • (y - p) ∈ openCell l σ := by
  let g : ι → ℝ → ℝ := fun k t => l k (y + t • (y - p))
  have hg : ∀ k, Continuous (g k) := fun k =>
    (l k).continuous_of_finiteDimensional.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hg0 : ∀ k, g k 0 = l k y := fun k => by simp [g]
  let U : Set ℝ := ⋂ k, ({t | σ k = 1 → 0 < g k t} ∩ {t | σ k = -1 → g k t < 0})
  have hU : IsOpen U :=
    isOpen_iInter_of_finite fun k =>
      (isOpen_setOf_imp _ (isOpen_lt continuous_const (hg k))).inter
        (isOpen_setOf_imp _ (isOpen_lt (hg k) continuous_const))
  have h0U : (0 : ℝ) ∈ U := by
    refine mem_iInter.mpr fun k => ?_
    have hyk : SignType.sign (l k y) = σ k := congrFun hy k
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · rw [hg0]
      exact sign_eq_one_iff.mp (hyk.trans h1)
    · rw [hg0]
      exact sign_eq_neg_one_iff.mp (hyk.trans h1)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  refine ⟨ε / 2, by positivity, fun t ht => ?_⟩
  have htU : t ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  have htk := mem_iInter.mp htU
  funext k
  change SignType.sign (g k t) = σ k
  rcases hσ : σ k with _ | _ | _
  · have hyk : l k y = 0 := eq_zero_of_mem_closedCell l (openCell_subset_closedCell l σ hy) hσ
    have hpk : l k p = 0 := eq_zero_of_mem_closedCell l hp hσ
    have hlin : (l k).linear (y - p) = 0 := by
      rw [← vsub_eq_sub, (l k).linearMap_vsub, hyk, hpk, vsub_eq_sub, sub_zero]
    have hg : g k t = 0 := by
      simp only [g]
      rw [add_comm, ← vadd_eq_add, (l k).map_vadd, vadd_eq_add, map_smul, hlin, smul_zero,
        zero_add, hyk]
    rw [hg]
    exact sign_zero
  · have h1 : σ k = -1 → g k t < 0 := (htk k).2
    exact sign_neg (h1 hσ)
  · have h1 : σ k = 1 → 0 < g k t := (htk k).1
    exact sign_pos (h1 hσ)

theorem exists_exit_of_mem_openCell [Finite ι] {σ : ι → SignType} (hc : IsCompact (closedCell l σ))
    {p x : E} (hp : p ∈ openCell l σ) (hx : x ∈ closedCell l σ) (hne : x ≠ p) :
    ∃ T : ℝ, 1 ≤ T ∧ p + T • (x - p) ∈ closedCell l σ ∧ p + T • (x - p) ∉ openCell l σ := by
  let S : Set ℝ := {t | p + t • (x - p) ∈ closedCell l σ}
  have hS_closed : IsClosed S :=
    (isClosed_closedCell l σ).preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hxp : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hS_bdd : BddAbove S := by
    obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall p
    refine ⟨R / ‖x - p‖, fun t ht => ?_⟩
    have h := hR ht
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
    rw [le_div_iff₀ hxp]
    exact (mul_le_mul_of_nonneg_right (le_abs_self t) hxp.le).trans h
  have h0 : (0 : ℝ) ∈ S := by
    change p + (0 : ℝ) • (x - p) ∈ closedCell l σ
    rw [zero_smul, add_zero]
    exact openCell_subset_closedCell l σ hp
  have h1 : (1 : ℝ) ∈ S := by
    change p + (1 : ℝ) • (x - p) ∈ closedCell l σ
    rw [one_smul, add_sub_cancel]
    exact hx
  have hT : sSup S ∈ S := hS_closed.csSup_mem ⟨0, h0⟩ hS_bdd
  have hT1 : 1 ≤ sSup S := le_csSup hS_bdd h1
  refine ⟨sSup S, hT1, hT, fun hTo => ?_⟩
  obtain ⟨δ, hδ, hext⟩ :=
    exists_extension_of_mem_openCell l (openCell_subset_closedCell l σ hp) hTo
  have hmem : sSup S * (1 + δ) ∈ S := by
    have h := hext δ ⟨hδ.le, le_rfl⟩
    have heq : p + sSup S • (x - p) + δ • (p + sSup S • (x - p) - p) =
        p + (sSup S * (1 + δ)) • (x - p) := by
      rw [add_sub_cancel_left, smul_smul, mul_comm δ, mul_add, mul_one, add_smul, add_assoc]
    rw [heq] at h
    exact openCell_subset_closedCell l σ h
  have := le_csSup hS_bdd hmem
  nlinarith

end Cells

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Arrangement.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CellComplex.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_ne_zero_of_signLE_ne {ι : Type*} {σ τ : ι → SignType} (h : SignLE σ τ)
    (hne : σ ≠ τ) : ∃ k, τ k ≠ 0 ∧ σ k = 0 := by
  by_contra hcon
  push Not at hcon
  apply hne
  funext k
  rcases h k with h1 | h1
  · exact h1
  · by_cases hτ : τ k = 0
    · rw [h1, hτ]
    · exact absurd h1 (hcon k hτ)

section SignSupport

variable {ι : Type*} [Fintype ι]

def signSupport (σ : ι → SignType) : Finset ι := Finset.univ.filter fun k => σ k ≠ 0

theorem mem_signSupport {σ : ι → SignType} {k : ι} : k ∈ signSupport σ ↔ σ k ≠ 0 := by
  simp [signSupport]

theorem signSupport_mono {σ τ : ι → SignType} (h : SignLE σ τ) :
    signSupport σ ⊆ signSupport τ := by
  intro k hk
  rw [mem_signSupport] at hk ⊢
  rcases h k with h1 | h1
  · rw [← h1]
    exact hk
  · exact absurd h1 hk

theorem SignLE.eq_of_signSupport_subset {σ τ : ι → SignType} (h : SignLE σ τ)
    (hs : signSupport τ ⊆ signSupport σ) : σ = τ := by
  funext k
  rcases h k with h1 | h1
  · exact h1
  · by_cases hτ : τ k = 0
    · rw [h1, hτ]
    · exact absurd h1 (mem_signSupport.mp (hs (mem_signSupport.mpr hτ)))

theorem signSupport_ssubset_of_signLE_ne {σ τ : ι → SignType} (h : SignLE σ τ) (hne : σ ≠ τ) :
    signSupport σ ⊂ signSupport τ :=
  Finset.ssubset_iff_subset_ne.mpr ⟨signSupport_mono h, fun heq =>
    hne (h.eq_of_signSupport_subset heq.ge)⟩

end SignSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eq_of_combo_eq {p y : E} {a : ℝ} (ha : a < 1)
    (h : p = a • p + (1 - a) • y) : y = p := by
  have h1 : 0 < 1 - a := sub_pos.mpr ha
  have h2 : (1 - a) • y = (1 - a) • p := by
    have h3 : p - a • p = (1 - a) • y := (sub_eq_iff_eq_add').mpr h
    rw [← h3, sub_smul, one_smul]
  exact smul_right_injective E h1.ne' h2

variable {ι : Type*} (l : ι → E →ᵃ[ℝ] ℝ) (P : Set E)

def IsCellClosed : Prop := ∀ x ∈ P, closedCell l (signVec l x) ⊆ P

def cellsOf : Set (ι → SignType) := {σ | ∃ x ∈ P, signVec l x = σ}

theorem signVec_mem_cellsOf {x : E} (hx : x ∈ P) : signVec l x ∈ cellsOf l P := ⟨x, hx, rfl⟩

open Classical in
noncomputable def cellPt (σ : ι → SignType) : E :=
  if h : ∃ x ∈ P, signVec l x = σ then Classical.choose h else 0

theorem cellPt_spec {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) :
    cellPt l P σ ∈ P ∧ cellPt l P σ ∈ openCell l σ := by
  have h : ∃ x ∈ P, signVec l x = σ := hσ
  rw [cellPt, dite_eq_left h]
  exact Classical.choose_spec h

theorem cellPt_mem {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) : cellPt l P σ ∈ P :=
  (cellPt_spec l P hσ).1

theorem cellPt_mem_openCell {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) :
    cellPt l P σ ∈ openCell l σ :=
  (cellPt_spec l P hσ).2

theorem cellPt_mem_closedCell {σ τ : ι → SignType} (hσ : σ ∈ cellsOf l P) (h : SignLE σ τ) :
    cellPt l P σ ∈ closedCell l τ :=
  closedCell_mono l h (openCell_subset_closedCell l σ (cellPt_mem_openCell l P hσ))

theorem cellPt_injOn : Set.InjOn (cellPt l P) (cellsOf l P) := by
  intro σ hσ τ hτ h
  by_contra hne
  exact Set.disjoint_left.mp (openCell_disjoint l hne) (cellPt_mem_openCell l P hσ)
    (h ▸ cellPt_mem_openCell l P hτ)

theorem closedCell_subset_of_isCellClosed (hP : IsCellClosed l P) {σ : ι → SignType}
    (hσ : σ ∈ cellsOf l P) : closedCell l σ ⊆ P := by
  obtain ⟨x, hx, rfl⟩ := hσ
  exact hP x hx

def IsCellFlag (d : Finset (ι → SignType)) : Prop :=
  (∀ σ ∈ d, σ ∈ cellsOf l P) ∧ ∀ σ ∈ d, ∀ τ ∈ d, SignLE σ τ ∨ SignLE τ σ

namespace IsCellFlag

variable {l P} {d : Finset (ι → SignType)}

theorem mem_cells (h : IsCellFlag l P d) {σ : ι → SignType} (hσ : σ ∈ d) : σ ∈ cellsOf l P :=
  h.1 σ hσ

theorem le_or_le (h : IsCellFlag l P d) {σ τ : ι → SignType} (hσ : σ ∈ d) (hτ : τ ∈ d) :
    SignLE σ τ ∨ SignLE τ σ :=
  h.2 σ hσ τ hτ

theorem mono (h : IsCellFlag l P d) {d' : Finset (ι → SignType)} (hd' : d' ⊆ d) :
    IsCellFlag l P d' :=
  ⟨fun σ hσ => h.1 σ (hd' hσ), fun σ hσ τ hτ => h.2 σ (hd' hσ) τ (hd' hτ)⟩

theorem injOn (h : IsCellFlag l P d) : Set.InjOn (cellPt l P) (d : Set (ι → SignType)) :=
  (cellPt_injOn l P).mono fun σ hσ => h.1 σ (Finset.mem_coe.mp hσ)

theorem singleton {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) : IsCellFlag l P {σ} :=
  ⟨fun τ hτ => by
      rw [Finset.mem_singleton] at hτ
      exact hτ ▸ hσ,
    fun τ hτ τ' hτ' => by
      rw [Finset.mem_singleton] at hτ hτ'
      exact Or.inl (hτ ▸ hτ' ▸ SignLE.refl _)⟩

theorem exists_top [Finite ι] (h : IsCellFlag l P d) (hd : d.Nonempty) :
    ∃ u ∈ d, ∀ σ ∈ d, SignLE σ u := by
  cases nonempty_fintype ι
  obtain ⟨u, hu, hmax⟩ := d.exists_max_image (fun σ => (signSupport σ).card) hd
  refine ⟨u, hu, fun σ hσ => ?_⟩
  rcases h.le_or_le hσ hu with h1 | h1
  · exact h1
  · have heq : signSupport σ ⊆ signSupport u :=
      (Finset.eq_of_subset_of_card_le (signSupport_mono h1) (hmax σ hσ)).ge
    rw [h1.eq_of_signSupport_subset heq]
    exact SignLE.refl _

end IsCellFlag

theorem notMem_openCell_of_mem_closedCell_of_signLE_ne {σ τ : ι → SignType} (h : SignLE σ τ)
    (hne : σ ≠ τ) {y : E} (hy : y ∈ closedCell l σ) : y ∉ openCell l τ := by
  obtain ⟨k, hτk, hσk⟩ := exists_ne_zero_of_signLE_ne h hne
  intro hyτ
  have h1 : l k y = 0 := eq_zero_of_mem_closedCell l hy hσk
  have h2 : SignType.sign (l k y) = τ k := congrFun hyτ k
  rw [h1, sign_zero] at h2
  exact hτk h2.symm

theorem eq_singleton_of_erase_eq_empty [DecidableEq (ι → SignType)] {d : Finset (ι → SignType)}
    {u : ι → SignType} (hu : u ∈ d)
    (h : d.erase u = ∅) : d = {u} :=
  Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun σ hσ => by
    by_contra hne
    exact Finset.notMem_empty σ (h ▸ Finset.mem_erase.mpr ⟨hne, hσ⟩)⟩

theorem ray_of_decomp {p x z : E} {a : ℝ} (ha : a < 1) (hz : x = a • p + (1 - a) • z) :
    z = p + (1 - a)⁻¹ • (x - p) := by
  have h1 : 0 < 1 - a := sub_pos.mpr ha
  rw [hz]
  have h2 : a • p + (1 - a) • z - p = (1 - a) • (z - p) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [h2, smul_smul, inv_mul_cancel₀ h1.ne', one_smul, add_sub_cancel]

section

variable [FiniteDimensional ℝ E]

theorem isCompact_closedCell_of_mem_cellsOf (hP : IsCellClosed l P) (hPc : IsCompact P)
    {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) : IsCompact (closedCell l σ) :=
  hPc.of_isClosed_subset (isClosed_closedCell l σ) (closedCell_subset_of_isCellClosed l P hP hσ)

end

structure CellCenters where
  point : (ι → SignType) → E
  point_mem : ∀ σ ∈ cellsOf l P, point σ ∈ P ∧ point σ ∈ openCell l σ

noncomputable def canonicalCellCenters : CellCenters l P where
  point := cellPt l P
  point_mem := fun _ hσ => cellPt_spec l P hσ

namespace CellCenters

variable {l P} (c : CellCenters l P)

theorem mem {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) : c.point σ ∈ P :=
  (c.point_mem σ hσ).1

theorem mem_openCell {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) :
    c.point σ ∈ openCell l σ :=
  (c.point_mem σ hσ).2

theorem mem_closedCell {σ τ : ι → SignType} (hσ : σ ∈ cellsOf l P) (h : SignLE σ τ) :
    c.point σ ∈ closedCell l τ :=
  closedCell_mono l h (openCell_subset_closedCell l σ (c.mem_openCell hσ))

theorem injOn : Set.InjOn c.point (cellsOf l P) := by
  intro σ hσ τ hτ h
  by_contra hne
  exact Set.disjoint_left.mp (openCell_disjoint l hne) (c.mem_openCell hσ)
    (h ▸ c.mem_openCell hτ)

theorem injOn_flag {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) :
    Set.InjOn c.point (d : Set (ι → SignType)) :=
  c.injOn.mono fun _ hσ => hd.mem_cells (Finset.mem_coe.mp hσ)

variable (l P)

theorem convexHull_image_subset_closedCell [DecidableEq E] {d : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) {u : ι → SignType} (htop : ∀ σ ∈ d, SignLE σ u) :
    convexHull ℝ ((d.image c.point : Finset E) : Set E) ⊆ closedCell l u := by
  refine convexHull_min (fun p hp => ?_) (convex_closedCell l u)
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  exact c.mem_closedCell (hd.mem_cells hσ) (htop σ hσ)

section FiniteIota

variable [Finite ι]

theorem eq_zero_of_sum_smul_eq_zero {d : Finset (ι → SignType)} (hd : IsCellFlag l P d)
    {m : (ι → SignType) → ℝ} (hm₀ : ∑ σ ∈ d, m σ = 0)
    (hmx : ∑ σ ∈ d, m σ • c.point σ = 0) : ∀ σ ∈ d, m σ = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨σ₀, hσ₀, hmσ₀⟩ := hcon
  set S := d.filter fun σ => m σ ≠ 0 with hSdef
  have hSne : S.Nonempty := ⟨σ₀, Finset.mem_filter.mpr ⟨hσ₀, hmσ₀⟩⟩
  have hS : IsCellFlag l P S := hd.mono (Finset.filter_subset _ _)
  obtain ⟨s₀, hs₀, htop₀⟩ := hS.exists_top hSne
  have hms₀ : m s₀ ≠ 0 := (Finset.mem_filter.mp hs₀).2
  have hsumS : ∑ σ ∈ S, m σ = 0 := by
    rw [← hm₀]
    exact Finset.sum_filter_of_ne fun σ _ h => h
  have hsmulS : ∑ σ ∈ S, m σ • c.point σ = 0 := by
    rw [← hmx]
    exact Finset.sum_filter_of_ne fun σ _ h h0 => h (by rw [h0, zero_smul])
  by_cases hrest : (S.erase s₀).Nonempty
  · obtain ⟨s₁, hs₁, htop₁⟩ := (hS.mono (Finset.erase_subset s₀ S)).exists_top hrest
    obtain ⟨k, hk₀, hk₁⟩ := exists_ne_zero_of_signLE_ne (htop₀ s₁ (Finset.mem_of_mem_erase hs₁))
      (Finset.ne_of_mem_erase hs₁)
    have hl : ∀ q : E, (l k).linear q = l k q - l k 0 := fun q => by
      have h := (l k).linearMap_vsub q 0
      rwa [vsub_eq_sub, sub_zero, vsub_eq_sub] at h
    have hlin : ∑ σ ∈ S, m σ * l k (c.point σ) = 0 := by
      have h := congrArg (l k).linear hsmulS
      rw [map_sum, map_zero] at h
      simp_rw [map_smul, hl, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hsumS, zero_mul, sub_zero] at h
      exact h
    have hzero : ∀ σ ∈ S.erase s₀, l k (c.point σ) = 0 := fun σ hσ =>
      eq_zero_of_mem_closedCell l (c.mem_closedCell
        (hS.mem_cells (Finset.mem_of_mem_erase hσ)) (htop₁ σ hσ)) hk₁
    rw [← Finset.add_sum_erase S _ hs₀,
      Finset.sum_eq_zero fun σ hσ => by rw [hzero σ hσ, mul_zero], add_zero] at hlin
    have hlk : l k (c.point s₀) ≠ 0 := by
      intro h0
      have h := congrFun (c.mem_openCell (hS.mem_cells hs₀)) k
      change SignType.sign (l k (c.point s₀)) = s₀ k at h
      rw [h0, sign_zero] at h
      exact hk₀ h.symm
    exact hms₀ ((mul_eq_zero.mp hlin).resolve_right hlk)
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    rw [eq_singleton_of_erase_eq_empty hs₀ hrest, Finset.sum_singleton] at hsumS
    exact hms₀ hsumS

variable [DecidableEq E]

theorem exists_decomp [DecidableEq (ι → SignType)] {d : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) {u : ι → SignType}
    (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u) {w : (ι → SignType) → ℝ}
    (hw₀ : ∀ σ ∈ d, 0 < w σ) (hw₁ : ∑ σ ∈ d, w σ = 1) (hrest : (d.erase u).Nonempty) :
    ∃ y : E, w u < 1 ∧ ∑ σ ∈ d, w σ • c.point σ = w u • c.point u + (1 - w u) • y ∧
      y ∈ closedCell l u ∧ y ∉ openCell l u ∧ y ∈ openSimplex ((d.erase u).image c.point) := by
  have hpos : 0 < ∑ σ ∈ d.erase u, w σ :=
    Finset.sum_pos (fun σ hσ => hw₀ σ (Finset.mem_of_mem_erase hσ)) hrest
  have hsum : ∑ σ ∈ d.erase u, w σ = 1 - w u := by
    rw [Finset.sum_erase_eq_sub hu, hw₁]
  have hlt : w u < 1 := by linarith
  have h1 : 0 < 1 - w u := sub_pos.mpr hlt
  have hy : (1 - w u)⁻¹ • ∑ σ ∈ d.erase u, w σ • c.point σ =
      ∑ σ ∈ d.erase u, (w σ / (1 - w u)) • c.point σ := by
    simp_rw [div_eq_inv_mul, mul_smul]
    rw [Finset.smul_sum]
  have hw' : ∑ σ ∈ d.erase u, w σ / (1 - w u) = 1 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, hsum, mul_inv_cancel₀ h1.ne']
  have hmem : ∀ s : ι → SignType, (∀ σ ∈ d.erase u, SignLE σ s) →
      (1 - w u)⁻¹ • ∑ σ ∈ d.erase u, w σ • c.point σ ∈ closedCell l s := by
    intro s hs
    rw [hy]
    exact (convex_closedCell l s).sum_mem (fun σ hσ =>
        div_nonneg (hw₀ σ (Finset.mem_of_mem_erase hσ)).le h1.le) hw'
      fun σ hσ => c.mem_closedCell (hd.mem_cells (Finset.mem_of_mem_erase hσ)) (hs σ hσ)
  obtain ⟨s₁, hs₁, htop₁⟩ := (hd.mono (Finset.erase_subset u d)).exists_top hrest
  refine ⟨(1 - w u)⁻¹ • ∑ σ ∈ d.erase u, w σ • c.point σ, hlt, ?_,
    hmem u fun σ hσ => htop σ (Finset.mem_of_mem_erase hσ), ?_, ?_⟩
  · rw [← Finset.add_sum_erase d _ hu, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
  · exact notMem_openCell_of_mem_closedCell_of_signLE_ne l
      (htop s₁ (Finset.mem_of_mem_erase hs₁)) (Finset.ne_of_mem_erase hs₁) (hmem s₁ htop₁)
  · rw [mem_openSimplex_image_iff (c.injOn_flag (hd.mono (Finset.erase_subset u d)))]
    exact ⟨fun σ => w σ / (1 - w u),
      fun σ hσ => div_pos (hw₀ σ (Finset.mem_of_mem_erase hσ)) h1, hw', hy.symm⟩

theorem mem_openCell_top {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) {u : ι → SignType}
    (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u) {x : E}
    (hx : x ∈ openSimplex (d.image c.point)) : x ∈ openCell l u := by
  classical
  obtain ⟨w, hw₀, hw₁, hwx⟩ := (mem_openSimplex_image_iff (c.injOn_flag hd)).mp hx
  by_cases hrest : (d.erase u).Nonempty
  · obtain ⟨y, hlt, hdecomp, hyc, -, -⟩ := exists_decomp l P c hd hu htop hw₀ hw₁ hrest
    rw [← hwx, hdecomp]
    exact combo_mem_openCell l (c.mem_openCell (hd.mem_cells hu)) hyc (hw₀ u hu)
      (sub_pos.mpr hlt).le (by ring)
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    rw [eq_singleton_of_erase_eq_empty hu hrest, Finset.sum_singleton] at hwx hw₁
    rw [← hwx, hw₁, one_smul]
    exact c.mem_openCell (hd.mem_cells hu)

omit [DecidableEq E] in
theorem top_coeff_eq {d d' : Finset (ι → SignType)} (hd : IsCellFlag l P d)
    (hd' : IsCellFlag l P d') {u : ι → SignType} (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u)
    (hu' : u ∈ d') (htop' : ∀ σ ∈ d', SignLE σ u) {w w' : (ι → SignType) → ℝ}
    (hw₀ : ∀ σ ∈ d, 0 < w σ) (hw₁ : ∑ σ ∈ d, w σ = 1) (hw'₀ : ∀ σ ∈ d', 0 < w' σ)
    (hw'₁ : ∑ σ ∈ d', w' σ = 1)
    (heq : ∑ σ ∈ d, w σ • c.point σ = ∑ σ ∈ d', w' σ • c.point σ) : w u = w' u := by
  classical
  have hp : c.point u ∈ openCell l u := c.mem_openCell (hd.mem_cells hu)
  by_cases hrest : (d.erase u).Nonempty
  · by_cases hrest' : (d'.erase u).Nonempty
    · obtain ⟨y, hlt, hdec, hyc, hyo, -⟩ := exists_decomp l P c hd hu htop hw₀ hw₁ hrest
      obtain ⟨y', hlt', hdec', hyc', hyo', -⟩ :=
        exists_decomp l P c hd' hu' htop' hw'₀ hw'₁ hrest'
      have hy := ray_of_decomp hlt hdec
      have hy' := ray_of_decomp hlt' (heq.trans hdec')
      have hT := exit_unique l hp (inv_pos.mpr (sub_pos.mpr hlt)) (inv_pos.mpr (sub_pos.mpr hlt'))
        (by rw [← hy]; exact hyc) (by rw [← hy']; exact hyc') (by rw [← hy]; exact hyo)
        (by rw [← hy']; exact hyo')
      have := inv_inj.mp hT
      linarith
    · exfalso
      rw [Finset.not_nonempty_iff_eq_empty] at hrest'
      rw [eq_singleton_of_erase_eq_empty hu' hrest', Finset.sum_singleton] at heq hw'₁
      rw [hw'₁, one_smul] at heq
      obtain ⟨y, hlt, hdec, -, hyo, -⟩ := exists_decomp l P c hd hu htop hw₀ hw₁ hrest
      rw [heq] at hdec
      apply hyo
      rw [eq_of_combo_eq hlt hdec]
      exact hp
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    rw [eq_singleton_of_erase_eq_empty hu hrest, Finset.sum_singleton] at heq hw₁
    rw [hw₁, one_smul] at heq
    by_cases hrest' : (d'.erase u).Nonempty
    · exfalso
      obtain ⟨y', hlt', hdec', -, hyo', -⟩ :=
        exists_decomp l P c hd' hu' htop' hw'₀ hw'₁ hrest'
      rw [← heq] at hdec'
      apply hyo'
      rw [eq_of_combo_eq hlt' hdec']
      exact hp
    · rw [Finset.not_nonempty_iff_eq_empty] at hrest'
      rw [eq_singleton_of_erase_eq_empty hu' hrest', Finset.sum_singleton] at hw'₁
      rw [hw₁, hw'₁]

theorem eq_of_mem_openSimplex_image_aux :
    ∀ (n : ℕ) {d d' : Finset (ι → SignType)}, d.card ≤ n → IsCellFlag l P d →
      IsCellFlag l P d' → d.Nonempty → d'.Nonempty → ∀ {x : E},
        x ∈ openSimplex (d.image c.point) → x ∈ openSimplex (d'.image c.point) →
          d = d' := by
  classical
  intro n
  induction n with
  | zero =>
    intro d d' hcard _ _ hne _ _ _ _
    exact absurd (Finset.card_pos.mpr hne) (by omega)
  | succ n ih =>
    intro d d' hcard hd hd' hne hne' x hx hx'
    obtain ⟨u, hu, htop⟩ := hd.exists_top hne
    obtain ⟨u', hu', htop'⟩ := hd'.exists_top hne'
    have huu' : u = u' := by
      by_contra hne''
      exact Set.disjoint_left.mp (openCell_disjoint l hne'')
        (mem_openCell_top l P c hd hu htop hx) (mem_openCell_top l P c hd' hu' htop' hx')
    subst huu'
    obtain ⟨w, hw₀, hw₁, hwx⟩ := (mem_openSimplex_image_iff (c.injOn_flag hd)).mp hx
    obtain ⟨w', hw'₀, hw'₁, hw'x⟩ := (mem_openSimplex_image_iff (c.injOn_flag hd')).mp hx'
    have heq := hwx.trans hw'x.symm
    have hwu := top_coeff_eq l P c hd hd' hu htop hu' htop' hw₀ hw₁ hw'₀ hw'₁ heq
    by_cases hrest : (d.erase u).Nonempty
    · obtain ⟨y, hlt, hdec, -, -, hy⟩ := exists_decomp l P c hd hu htop hw₀ hw₁ hrest
      have hrest' : (d'.erase u).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [eq_singleton_of_erase_eq_empty hu' h, Finset.sum_singleton] at hw'₁
        linarith
      obtain ⟨y', -, hdec', -, -, hy'⟩ := exists_decomp l P c hd' hu' htop' hw'₀ hw'₁ hrest'
      have hyy' : y = y' := by
        have h := hdec.symm.trans (heq.trans hdec')
        rw [← hwu] at h
        exact smul_right_injective E (sub_pos.mpr hlt).ne' (add_left_cancel h)
      have hcard' : (d.erase u).card ≤ n := by
        rw [Finset.card_erase_of_mem hu]
        omega
      have := ih hcard' (hd.mono (Finset.erase_subset u d)) (hd'.mono (Finset.erase_subset u d'))
        hrest hrest' hy (hyy' ▸ hy')
      rw [← Finset.insert_erase hu, ← Finset.insert_erase hu', this]
    · rw [Finset.not_nonempty_iff_eq_empty] at hrest
      have hd1 := eq_singleton_of_erase_eq_empty hu hrest
      have hw1 : w u = 1 := by
        rw [hd1, Finset.sum_singleton] at hw₁
        exact hw₁
      have hemp : d'.erase u = ∅ := by
        by_contra hne''
        have h0 : ∑ σ ∈ d'.erase u, w' σ = 0 := by
          rw [Finset.sum_erase_eq_sub hu', hw'₁, ← hwu, hw1, sub_self]
        exact absurd h0 (Finset.sum_pos (fun σ hσ => hw'₀ σ (Finset.mem_of_mem_erase hσ))
          (Finset.nonempty_iff_ne_empty.mpr hne'')).ne'
      rw [hd1, eq_singleton_of_erase_eq_empty hu' hemp]

theorem eq_of_mem_openSimplex_image {d d' : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) (hd' : IsCellFlag l P d') (hne : d.Nonempty) (hne' : d'.Nonempty)
    {x : E} (hx : x ∈ openSimplex (d.image c.point))
    (hx' : x ∈ openSimplex (d'.image c.point)) : d = d' :=
  eq_of_mem_openSimplex_image_aux l P c d.card le_rfl hd hd' hne hne' hx hx'

theorem affineIndependent_image {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) :
    AffineIndependent ℝ ((↑) : ((d.image c.point : Finset E) : Set E) → E) := by
  classical
  have hind : AffineIndependent ℝ fun σ : d => c.point σ := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hvs
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hvs
    let m : (ι → SignType) → ℝ := fun σ => if h : σ ∈ d then w ⟨σ, h⟩ else 0
    have hm : ∀ i : d, m i = w i := fun i => by simp [m, i.2]
    have hm₀ : ∑ σ ∈ d, m σ = 0 := by
      rw [← Finset.sum_coe_sort d m]
      simp_rw [hm]
      exact hw
    have hmx : ∑ σ ∈ d, m σ • c.point σ = 0 := by
      rw [← Finset.sum_coe_sort d (fun σ => m σ • c.point σ)]
      simp_rw [hm]
      exact hvs
    intro i
    rw [← hm i]
    exact eq_zero_of_sum_smul_eq_zero l P c hd hm₀ hmx i i.2
  have hrange : Set.range (fun σ : d => c.point σ) =
      ((d.image c.point : Finset E) : Set E) := by
    ext y
    simp [Finset.coe_image]
  have h := hind.range
  rwa [hrange] at h

def derivedFaces : Set (Finset E) :=
  {f | ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧ f = d.image c.point}

omit [Finite ι] in
theorem derivedFaces_isRelLowerSet :
    IsRelLowerSet (derivedFaces l P c) Finset.Nonempty := by
  rintro f ⟨d, hd, hne, rfl⟩
  refine ⟨hne.image _, fun g hgf hg => ?_⟩
  refine ⟨d.filter fun σ => c.point σ ∈ g, hd.mono (Finset.filter_subset _ _), ?_,
    (image_filter_mem_eq hgf).symm⟩
  obtain ⟨p, hp⟩ := hg
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (hgf hp)
  exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, hp⟩⟩

theorem derivedFaces_indep {f : Finset E} (hf : f ∈ derivedFaces l P c) :
    AffineIndependent ℝ ((↑) : f → E) := by
  obtain ⟨d, hd, -, rfl⟩ := hf
  exact affineIndependent_image l P c hd

theorem derivedFaces_inter {f g : Finset E} (hf : f ∈ derivedFaces l P c)
    (hg : g ∈ derivedFaces l P c) :
    convexHull ℝ (f : Set E) ∩ convexHull ℝ (g : Set E) ⊆ convexHull ℝ ((f : Set E) ∩ g) := by
  obtain ⟨d, hd, hne, rfl⟩ := hf
  obtain ⟨d', hd', hne', rfl⟩ := hg
  rintro x ⟨hxf, hxg⟩
  obtain ⟨T, hTf, hTne, hxT⟩ := exists_openSimplex_of_mem_convexHull hxf
  obtain ⟨T', hTg, hTne', hxT'⟩ := exists_openSimplex_of_mem_convexHull hxg
  rw [← image_filter_mem_eq hTf] at hxT
  rw [← image_filter_mem_eq hTg] at hxT'
  have heT : (d.filter fun σ => c.point σ ∈ T).Nonempty := by
    obtain ⟨p, hp⟩ := hTne
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (hTf hp)
    exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, hp⟩⟩
  have heT' : (d'.filter fun σ => c.point σ ∈ T').Nonempty := by
    obtain ⟨p, hp⟩ := hTne'
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (hTg hp)
    exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, hp⟩⟩
  have heq := eq_of_mem_openSimplex_image l P c (hd.mono (Finset.filter_subset _ _))
    (hd'.mono (Finset.filter_subset _ _)) heT heT' hxT hxT'
  refine convexHull_mono ?_ (openSimplex_subset_convexHull _ hxT)
  intro p hp
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  refine ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_of_mem_filter σ hσ)), ?_⟩
  rw [heq] at hσ
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_of_mem_filter σ hσ))

noncomputable def derived : Geometry.SimplicialComplex ℝ E where
  faces := derivedFaces l P c
  isRelLowerSet_faces := derivedFaces_isRelLowerSet l P c
  indep hf := derivedFaces_indep l P c hf
  inter_subset_convexHull hf hg := derivedFaces_inter l P c hf hg

theorem mem_derived_faces_iff {f : Finset E} :
    f ∈ (derived l P c).faces ↔
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧ f = d.image c.point :=
  Iff.rfl

theorem finite_derived_faces : (derived l P c).faces.Finite := by
  classical
  cases nonempty_fintype ι
  refine Set.Finite.subset (Set.Finite.image (fun d : Finset (ι → SignType) => d.image c.point)
    (Set.toFinite (univ : Set (Finset (ι → SignType))))) ?_
  rintro f ⟨d, -, -, rfl⟩
  exact ⟨d, mem_univ d, rfl⟩

variable [FiniteDimensional ℝ E]

omit [DecidableEq E] in
theorem exists_step (hP : IsCellClosed l P) (hPc : IsCompact P) {x : E} (hx : x ∈ P) :
    x = c.point (signVec l x) ∨
      ∃ (a b : ℝ) (y : E), 0 ≤ a ∧ 0 < b ∧ a + b = 1 ∧ y ∈ P ∧
        SignLE (signVec l y) (signVec l x) ∧ signVec l y ≠ signVec l x ∧
        x = a • c.point (signVec l x) + b • y := by
  have hσ : signVec l x ∈ cellsOf l P := signVec_mem_cellsOf l P hx
  have hp : c.point (signVec l x) ∈ openCell l (signVec l x) := c.mem_openCell hσ
  by_cases hxp : x = c.point (signVec l x)
  · exact Or.inl hxp
  · right
    have hxc : x ∈ closedCell l (signVec l x) :=
      openCell_subset_closedCell l _ (mem_openCell_signVec l x)
    obtain ⟨T, hT1, hyc, hyo⟩ := exists_exit_of_mem_openCell l
      (isCompact_closedCell_of_mem_cellsOf l P hP hPc hσ) hp hxc hxp
    have hT : 0 < T := by linarith
    refine ⟨1 - T⁻¹, T⁻¹, c.point (signVec l x) + T • (x - c.point (signVec l x)),
      ?_, inv_pos.mpr hT, by ring, closedCell_subset_of_isCellClosed l P hP hσ hyc, hyc, ?_, ?_⟩
    · rw [sub_nonneg]
      exact inv_le_one_of_one_le₀ hT1
    · intro heq
      exact hyo ((mem_openCell_iff l).mpr heq)
    · rw [smul_add, smul_smul, inv_mul_cancel₀ hT.ne', one_smul, sub_smul, one_smul]
      abel

section FintypeIota

variable [Fintype ι]

theorem exists_cellFlag_aux (hP : IsCellClosed l P) (hPc : IsCompact P) :
    ∀ (n : ℕ) {x : E}, x ∈ P → (signSupport (signVec l x)).card ≤ n →
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
        (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
        x ∈ convexHull ℝ ((d.image c.point : Finset E) : Set E) := by
  have hsingle : ∀ {x : E}, x ∈ P → x = c.point (signVec l x) →
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
        (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
        x ∈ convexHull ℝ ((d.image c.point : Finset E) : Set E) := by
    intro x hx hxp
    refine ⟨{signVec l x}, IsCellFlag.singleton (signVec_mem_cellsOf l P hx),
      Finset.singleton_nonempty _, fun σ hσ => ?_, ?_⟩
    · rw [Finset.mem_singleton] at hσ
      exact hσ ▸ SignLE.refl _
    · rw [Finset.image_singleton, Finset.coe_singleton]
      exact subset_convexHull ℝ _ (Set.mem_singleton_iff.mpr hxp)
  intro n
  induction n with
  | zero =>
    intro x hx hcard
    rcases exists_step l P c hP hPc hx with h | ⟨a, b, y, -, -, -, -, hle, hne, -⟩
    · exact hsingle hx h
    · exfalso
      have := Finset.card_lt_card (signSupport_ssubset_of_signLE_ne hle hne)
      omega
  | succ n ih =>
    intro x hx hcard
    rcases exists_step l P c hP hPc hx with h | ⟨a, b, y, ha, hb, hab, hy, hle, hne, hxy⟩
    · exact hsingle hx h
    · have hcard' : (signSupport (signVec l y)).card ≤ n := by
        have := Finset.card_lt_card (signSupport_ssubset_of_signLE_ne hle hne)
        omega
      obtain ⟨d₁, hd₁, hne₁, htop₁, hyd₁⟩ := ih hy hcard'
      refine ⟨insert (signVec l x) d₁, ⟨fun σ hσ => ?_, fun σ hσ τ hτ => ?_⟩,
        Finset.insert_nonempty _ _, fun σ hσ => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hσ with hσx | hσ
        · rw [hσx]
          exact signVec_mem_cellsOf l P hx
        · exact hd₁.mem_cells hσ
      · rcases Finset.mem_insert.mp hσ with hσx | hσ <;>
          rcases Finset.mem_insert.mp hτ with hτx | hτ
        · rw [hσx, hτx]
          exact Or.inl (SignLE.refl _)
        · rw [hσx]
          exact Or.inr ((htop₁ τ hτ).trans hle)
        · rw [hτx]
          exact Or.inl ((htop₁ σ hσ).trans hle)
        · exact hd₁.le_or_le hσ hτ
      · rcases Finset.mem_insert.mp hσ with hσx | hσ
        · rw [hσx]
          exact SignLE.refl _
        · exact (htop₁ σ hσ).trans hle
      · have hmem : a • c.point (signVec l x) + b • y ∈
            convexHull ℝ (((insert (signVec l x) d₁).image c.point : Finset E) : Set E) := by
          refine (convex_convexHull ℝ _) ?_ ?_ ha hb.le hab
          · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
              (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)))
          · exact convexHull_mono (Finset.coe_subset.mpr
              (Finset.image_subset_image (Finset.subset_insert _ _))) hyd₁
        rw [← hxy] at hmem
        exact hmem

end FintypeIota

theorem exists_cellFlag (hP : IsCellClosed l P) (hPc : IsCompact P) {x : E} (hx : x ∈ P) :
    ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
      (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
      x ∈ convexHull ℝ ((d.image c.point : Finset E) : Set E) := by
  cases nonempty_fintype ι
  exact exists_cellFlag_aux l P c hP hPc _ hx le_rfl

theorem space_derived (hP : IsCellClosed l P) (hPc : IsCompact P) :
    (derived l P c).space = P := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨f, ⟨d, hd, hne, rfl⟩, hxf⟩ := (derived l P c).mem_space_iff.mp hx
    obtain ⟨u, hu, htop⟩ := hd.exists_top hne
    exact closedCell_subset_of_isCellClosed l P hP (hd.mem_cells hu)
      (convexHull_image_subset_closedCell l P c hd htop hxf)
  · intro x hx
    obtain ⟨d, hd, hne, -, hxd⟩ := exists_cellFlag l P c hP hPc hx
    exact (derived l P c).convexHull_subset_space ⟨d, hd, hne, rfl⟩ hxd

theorem eq_biUnion_derived_faces (hP : IsCellClosed l P) (hPc : IsCompact P) {C : Set E}
    (hC : IsCellClosed l C) (hCP : C ⊆ P) :
    C = ⋃ s ∈ {s ∈ (derived l P c).faces | convexHull ℝ (s : Set E) ⊆ C},
      convexHull ℝ (s : Set E) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨d, hd, hne, htop, hxd⟩ := exists_cellFlag l P c hP hPc (hCP hx)
    refine mem_biUnion (s := {s ∈ (derived l P c).faces | convexHull ℝ (s : Set E) ⊆ C})
      (t := fun s : Finset E => convexHull ℝ (s : Set E)) ⟨⟨d, hd, hne, rfl⟩, ?_⟩ hxd
    exact (convexHull_image_subset_closedCell l P c hd htop).trans (hC x hx)
  · exact iUnion₂_subset fun s hs => hs.2

end FiniteIota

end CellCenters

theorem convexHull_image_cellPt_subset_closedCell [DecidableEq E] {d : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) {u : ι → SignType} (htop : ∀ σ ∈ d, SignLE σ u) :
    convexHull ℝ ((d.image (cellPt l P) : Finset E) : Set E) ⊆ closedCell l u :=
  CellCenters.convexHull_image_subset_closedCell l P (canonicalCellCenters l P) hd htop

section FiniteIota

variable [Finite ι]

theorem eq_zero_of_sum_smul_cellPt_eq_zero {d : Finset (ι → SignType)} (hd : IsCellFlag l P d)
    {m : (ι → SignType) → ℝ} (hm₀ : ∑ σ ∈ d, m σ = 0)
    (hmx : ∑ σ ∈ d, m σ • cellPt l P σ = 0) : ∀ σ ∈ d, m σ = 0 :=
  CellCenters.eq_zero_of_sum_smul_eq_zero l P (canonicalCellCenters l P) hd hm₀ hmx

variable [DecidableEq E]

theorem exists_decomp [DecidableEq (ι → SignType)] {d : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) {u : ι → SignType}
    (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u) {w : (ι → SignType) → ℝ}
    (hw₀ : ∀ σ ∈ d, 0 < w σ) (hw₁ : ∑ σ ∈ d, w σ = 1) (hrest : (d.erase u).Nonempty) :
    ∃ y : E, w u < 1 ∧ ∑ σ ∈ d, w σ • cellPt l P σ = w u • cellPt l P u + (1 - w u) • y ∧
      y ∈ closedCell l u ∧ y ∉ openCell l u ∧ y ∈ openSimplex ((d.erase u).image (cellPt l P)) :=
  CellCenters.exists_decomp l P (canonicalCellCenters l P) hd hu htop hw₀ hw₁ hrest

theorem mem_openCell_top {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) {u : ι → SignType}
    (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u) {x : E}
    (hx : x ∈ openSimplex (d.image (cellPt l P))) : x ∈ openCell l u :=
  CellCenters.mem_openCell_top l P (canonicalCellCenters l P) hd hu htop hx

omit [DecidableEq E] in
theorem top_coeff_eq {d d' : Finset (ι → SignType)} (hd : IsCellFlag l P d)
    (hd' : IsCellFlag l P d') {u : ι → SignType} (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u)
    (hu' : u ∈ d') (htop' : ∀ σ ∈ d', SignLE σ u) {w w' : (ι → SignType) → ℝ}
    (hw₀ : ∀ σ ∈ d, 0 < w σ) (hw₁ : ∑ σ ∈ d, w σ = 1) (hw'₀ : ∀ σ ∈ d', 0 < w' σ)
    (hw'₁ : ∑ σ ∈ d', w' σ = 1)
    (heq : ∑ σ ∈ d, w σ • cellPt l P σ = ∑ σ ∈ d', w' σ • cellPt l P σ) : w u = w' u :=
  CellCenters.top_coeff_eq l P (canonicalCellCenters l P)
    hd hd' hu htop hu' htop' hw₀ hw₁ hw'₀ hw'₁ heq

theorem eq_of_mem_openSimplex_image_cellPt_aux :
    ∀ (n : ℕ) {d d' : Finset (ι → SignType)}, d.card ≤ n → IsCellFlag l P d →
      IsCellFlag l P d' → d.Nonempty → d'.Nonempty → ∀ {x : E},
        x ∈ openSimplex (d.image (cellPt l P)) → x ∈ openSimplex (d'.image (cellPt l P)) →
          d = d' :=
  CellCenters.eq_of_mem_openSimplex_image_aux l P (canonicalCellCenters l P)

theorem eq_of_mem_openSimplex_image_cellPt {d d' : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) (hd' : IsCellFlag l P d') (hne : d.Nonempty) (hne' : d'.Nonempty)
    {x : E} (hx : x ∈ openSimplex (d.image (cellPt l P)))
    (hx' : x ∈ openSimplex (d'.image (cellPt l P))) : d = d' :=
  CellCenters.eq_of_mem_openSimplex_image l P (canonicalCellCenters l P) hd hd' hne hne' hx hx'

theorem affineIndependent_image_cellPt {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) :
    AffineIndependent ℝ ((↑) : ((d.image (cellPt l P) : Finset E) : Set E) → E) :=
  CellCenters.affineIndependent_image l P (canonicalCellCenters l P) hd

def cellDerivedFaces : Set (Finset E) :=
  {f | ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧ f = d.image (cellPt l P)}

omit [Finite ι] in
theorem cellDerivedFaces_isRelLowerSet :
    IsRelLowerSet (cellDerivedFaces l P) Finset.Nonempty :=
  CellCenters.derivedFaces_isRelLowerSet l P (canonicalCellCenters l P)

theorem cellDerivedFaces_indep {f : Finset E} (hf : f ∈ cellDerivedFaces l P) :
    AffineIndependent ℝ ((↑) : f → E) :=
  CellCenters.derivedFaces_indep l P (canonicalCellCenters l P) hf

theorem cellDerivedFaces_inter {f g : Finset E} (hf : f ∈ cellDerivedFaces l P)
    (hg : g ∈ cellDerivedFaces l P) :
    convexHull ℝ (f : Set E) ∩ convexHull ℝ (g : Set E) ⊆ convexHull ℝ ((f : Set E) ∩ g) :=
  CellCenters.derivedFaces_inter l P (canonicalCellCenters l P) hf hg

noncomputable def cellDerived : Geometry.SimplicialComplex ℝ E where
  faces := cellDerivedFaces l P
  isRelLowerSet_faces := cellDerivedFaces_isRelLowerSet l P
  indep hf := cellDerivedFaces_indep l P hf
  inter_subset_convexHull hf hg := cellDerivedFaces_inter l P hf hg

theorem mem_cellDerived_faces_iff {f : Finset E} :
    f ∈ (cellDerived l P).faces ↔
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧ f = d.image (cellPt l P) :=
  Iff.rfl

theorem finite_cellDerived_faces : (cellDerived l P).faces.Finite :=
  CellCenters.finite_derived_faces l P (canonicalCellCenters l P)

variable [FiniteDimensional ℝ E]

omit [DecidableEq E] in
theorem exists_step (hP : IsCellClosed l P) (hPc : IsCompact P) {x : E} (hx : x ∈ P) :
    x = cellPt l P (signVec l x) ∨
      ∃ (a b : ℝ) (y : E), 0 ≤ a ∧ 0 < b ∧ a + b = 1 ∧ y ∈ P ∧
        SignLE (signVec l y) (signVec l x) ∧ signVec l y ≠ signVec l x ∧
        x = a • cellPt l P (signVec l x) + b • y :=
  CellCenters.exists_step l P (canonicalCellCenters l P) hP hPc hx

section FintypeIota

variable [Fintype ι]

theorem exists_cellFlag_aux (hP : IsCellClosed l P) (hPc : IsCompact P) :
    ∀ (n : ℕ) {x : E}, x ∈ P → (signSupport (signVec l x)).card ≤ n →
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
        (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
        x ∈ convexHull ℝ ((d.image (cellPt l P) : Finset E) : Set E) :=
  CellCenters.exists_cellFlag_aux l P (canonicalCellCenters l P) hP hPc

end FintypeIota

theorem exists_cellFlag (hP : IsCellClosed l P) (hPc : IsCompact P) {x : E} (hx : x ∈ P) :
    ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
      (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
      x ∈ convexHull ℝ ((d.image (cellPt l P) : Finset E) : Set E) :=
  CellCenters.exists_cellFlag l P (canonicalCellCenters l P) hP hPc hx

theorem space_cellDerived (hP : IsCellClosed l P) (hPc : IsCompact P) :
    (cellDerived l P).space = P :=
  CellCenters.space_derived l P (canonicalCellCenters l P) hP hPc

theorem eq_biUnion_cellDerived_faces (hP : IsCellClosed l P) (hPc : IsCompact P) {C : Set E}
    (hC : IsCellClosed l C) (hCP : C ⊆ P) :
    C = ⋃ s ∈ {s ∈ (cellDerived l P).faces | convexHull ℝ (s : Set E) ⊆ C},
      convexHull ℝ (s : Set E) :=
  CellCenters.eq_biUnion_derived_faces l P (canonicalCellCenters l P) hP hPc hC hCP

end FiniteIota

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CellComplex.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Triangulation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isSubdivision_of_forall_convexHull_eq_biUnion (K' K : Geometry.SimplicialComplex ℝ E)
    (hspace : K'.space = K.space)
    (h : ∀ t ∈ K.faces, convexHull ℝ (t : Set E) =
      ⋃ s ∈ {s ∈ K'.faces | convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)},
        convexHull ℝ (s : Set E)) : IsSubdivision K' K := by
  refine ⟨hspace, fun f hf => ?_⟩
  have hx : (f.centroid ℝ id) ∈ openSimplex f :=
    centroid_mem_openSimplex (K'.nonempty_of_mem_faces hf)
  have hxK : f.centroid ℝ id ∈ K.space :=
    hspace ▸ K'.convexHull_subset_space hf (openSimplex_subset_convexHull f hx)
  obtain ⟨t, ht, hxt⟩ := K.mem_space_iff.mp hxK
  rw [h t ht] at hxt
  obtain ⟨f', ⟨hf', hf't⟩, hxf'⟩ := mem_iUnion₂.mp hxt
  refine ⟨t, ht, ?_⟩
  exact (convexHull_mono (Finset.coe_subset.mpr
    (face_subset_of_mem_openSimplex_of_mem_convexHull K' hf hf' hx hxf'))).trans hf't

variable [FiniteDimensional ℝ E]

theorem exists_simplicialComplex_of_forall_isHPolytope {J : Type*} [Finite J] (C : J → Set E)
    (hC : ∀ j, IsHPolytope (C j)) :
    ∃ K : Geometry.SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = ⋃ j, C j ∧
      ∀ j, C j = ⋃ s ∈ {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ C j},
        convexHull ℝ (s : Set E) := by
  classical
  choose κ hκ L c hCeq using fun j => (hC j).2
  have := hκ
  let l : (Σ j, κ j) → E →ᵃ[ℝ] ℝ := fun p =>
    (L p.1 p.2).toAffineMap - AffineMap.const ℝ E (c p.1 p.2)
  have hl : ∀ (p : Σ j, κ j) (x : E), l p x = L p.1 p.2 x - c p.1 p.2 := fun p x => by
    simp [l]
  have hcell : ∀ j, IsCellClosed l (C j) := by
    intro j x hx y hy
    rw [hCeq j] at hx ⊢
    intro k
    have hxk : l ⟨j, k⟩ x ≤ 0 := by
      rw [hl]
      linarith [hx k]
    have hyk := (mem_closedCell_iff_forall l).mp hy ⟨j, k⟩
    have hsign : SignType.sign (l ⟨j, k⟩ x) = 0 ∨ SignType.sign (l ⟨j, k⟩ x) = -1 := by
      rcases hxk.lt_or_eq with h | h
      · exact Or.inr (sign_eq_neg_one_iff.mpr h)
      · exact Or.inl (sign_eq_zero_iff.mpr h)
    have hyk' : l ⟨j, k⟩ y ≤ 0 := by
      rcases hsign with h | h
      · exact (hyk.1 h).le
      · exact hyk.2.2 h
    rw [hl] at hyk'
    linarith
  have hP : IsCellClosed l (⋃ j, C j) := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (hcell j x hj).trans (subset_iUnion C j)
  have hPc : IsCompact (⋃ j, C j) := isCompact_iUnion fun j => (hC j).1
  refine ⟨cellDerived l (⋃ j, C j), finite_cellDerived_faces l _, space_cellDerived l _ hP hPc,
    fun j => eq_biUnion_cellDerived_faces l _ hP hPc (hcell j) (subset_iUnion C j)⟩

theorem IsPolyhedron.exists_simplicialComplex {P : Set E} (hP : IsPolyhedron P) :
    ∃ K : Geometry.SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = P := by
  classical
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  have := hι
  obtain ⟨K, hfin, hspace, -⟩ := exists_simplicialComplex_of_forall_isHPolytope C hC
  exact ⟨K, hfin, hspace⟩

theorem exists_isSubdivision_subcomplexes (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {J : Type*} [Finite J] (Q : J → Set E) (hQ : ∀ j, IsPolyhedron (Q j))
    (hQK : ∀ j, Q j ⊆ K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      ∀ j, Q j = ⋃ s ∈ {s ∈ K'.faces | convexHull ℝ (s : Set E) ⊆ Q j},
        convexHull ℝ (s : Set E) := by
  classical
  choose κ hκ C hC hQeq using hQ
  have := hκ
  let C' : K.faces ⊕ (Σ j, κ j) → Set E := fun p =>
    match p with
    | Sum.inl t => convexHull ℝ ((t : Finset E) : Set E)
    | Sum.inr ⟨j, i⟩ => C j i
  have hC' : ∀ p, IsHPolytope (C' p) := by
    rintro (t | ⟨j, i⟩)
    · exact isHPolytope_convexHull_of_affineIndependent _ (K.indep t.2)
    · exact hC j i
  obtain ⟨K', hfin, hspace, hunion⟩ := exists_simplicialComplex_of_forall_isHPolytope C' hC'
  have hspace' : K'.space = K.space := by
    rw [hspace]
    apply Subset.antisymm
    · refine iUnion_subset fun p => ?_
      rcases p with t | ⟨j, i⟩
      · exact K.convexHull_subset_space t.2
      · exact (subset_iUnion (C j) i).trans ((hQeq j).symm.subset.trans (hQK j))
    · intro x hx
      obtain ⟨t, ht, hxt⟩ := K.mem_space_iff.mp hx
      exact mem_iUnion.mpr ⟨Sum.inl ⟨t, ht⟩, hxt⟩
  refine ⟨K', isSubdivision_of_forall_convexHull_eq_biUnion K' K hspace'
    fun t ht => hunion (Sum.inl ⟨t, ht⟩), hfin, fun j => ?_⟩
  apply Subset.antisymm
  · intro x hx
    have hx' : x ∈ ⋃ i, C j i := (hQeq j).subset hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx'
    have hxi' : x ∈ C' (Sum.inr ⟨j, i⟩) := hxi
    rw [hunion (Sum.inr ⟨j, i⟩)] at hxi'
    obtain ⟨s, ⟨hs, hsC⟩, hxs⟩ := mem_iUnion₂.mp hxi'
    exact mem_biUnion (s := {s ∈ K'.faces | convexHull ℝ (s : Set E) ⊆ Q j})
      (t := fun s : Finset E => convexHull ℝ (s : Set E))
      ⟨hs, hsC.trans ((subset_iUnion (C j) i).trans (hQeq j).symm.subset)⟩ hxs
  · exact iUnion₂_subset fun s hs => hs.2

theorem exists_common_subdivision (K₁ K₂ : Geometry.SimplicialComplex ℝ E) [Finite K₁.faces]
    [Finite K₂.faces] (h : K₁.space = K₂.space) :
    ∃ K : Geometry.SimplicialComplex ℝ E, IsSubdivision K K₁ ∧ IsSubdivision K K₂ ∧
      K.faces.Finite := by
  classical
  obtain ⟨K, hK₁, hfin, hunion⟩ := exists_isSubdivision_subcomplexes K₁
    (fun t : K₂.faces => convexHull ℝ ((t : Finset E) : Set E))
    (fun t => isPolyhedron_convexHull_of_affineIndependent _ (K₂.indep t.2))
    (fun t => h ▸ K₂.convexHull_subset_space t.2)
  refine ⟨K, hK₁, isSubdivision_of_forall_convexHull_eq_biUnion K K₂ (hK₁.space_eq.trans h)
    fun t ht => hunion ⟨t, ht⟩, hfin⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Triangulation.lean ======
