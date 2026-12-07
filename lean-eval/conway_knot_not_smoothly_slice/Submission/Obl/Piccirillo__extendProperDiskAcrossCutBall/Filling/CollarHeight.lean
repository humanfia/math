-- Adapted from this LOT tree, o093/x0192 at 34cb04e, Submission/Obl/Piccirillo__boundaryProductOfIncompressibleTorus/CollarHeight.lean.
import Mathlib
import ChallengeDeps

/-! Lifting the angular coordinate of a compact bicollar in three-space. -/

noncomputable section

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling

open Set Function Topology Filter LeanEval.KnotTheory

private theorem extend_chart_constant {Z X Y : Type*}
    [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [Nonempty Z]
    (c : Z → X) (hc : IsOpenEmbedding c) (F : C(Z,Y)) (b : Y) {L : Set Z} (hL : IsCompact L)
    (hF : ∀ z ∉ L, F z = b) :
    ∃ f : C(X,Y), (∀ z, f (c z) = F z) ∧ (∀ x ∉ range c, f x = b) := by
  classical
  let e := hc.toOpenPartialHomeomorph c
  let v (x : X) := if x ∈ range c then F (e.symm x) else b
  have hchart (z : Z) : v (c z) = F z := by
    simp only [v,mem_range_self,ite_true]
    rw [hc.toOpenPartialHomeomorph_left_inv]
  have hout (x : X) (hx : x ∉ range c) : v x = b := ite_eq_right hx
  have hsupport (x : X) (hx : x ∉ c '' L) : v x = b := by
    by_cases h : x ∈ range c
    · obtain ⟨z,rfl⟩ := h
      exact (hchart z).trans (hF z (fun hz => hx (mem_image_of_mem c hz)))
    · exact hout x h
  refine ⟨⟨v,continuous_iff_continuousAt.mpr (fun x => ?_)⟩,hchart,hout⟩
  by_cases hx : x ∈ range c
  · have ht : x ∈ e.target := by rwa [hc.toOpenPartialHomeomorph_target]
    apply (F.continuous.continuousAt.comp (e.symm.continuousAt ht)).congr_of_eventuallyEq
    filter_upwards [hc.isOpen_range.mem_nhds hx] with y hy
    exact ite_eq_left hy
  · have hxL : x ∉ c '' L := fun h => hx (image_subset_range c L h)
    apply (continuousAt_const (x := x) (y := b)).congr_of_eventuallyEq
    filter_upwards [(hL.image hc.continuous).isClosed.isOpen_compl.mem_nhds hxL] with y hy
    exact hsupport y hy

private def phase (t : ℝ) : ℝ := max (-(1/2)) (min (1/2) t)

private theorem phase_pos (t : ℝ) : 0 < phase t ↔ 0 < t := by
  simp [phase,lt_max_iff,lt_min_iff]

private theorem phase_neg (t : ℝ) : phase t < 0 ↔ t < 0 := by
  simp [phase,max_lt_iff,min_lt_iff]

private theorem phase_zero (t : ℝ) : phase t = 0 ↔ t = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy t 0 with ht|ht|ht
    · exact absurd h ((phase_neg t).mpr ht).ne
    · exact ht
    · exact absurd h ((phase_pos t).mpr ht).ne'
  · rintro rfl
    norm_num [phase]

/-- A real-valued height on three-space has this bicollar's central surface as
its exact zero set and takes both signs along every transverse coordinate line. -/
theorem bicollar_height {K : Set R3} [CompactSpace K] [ConnectedSpace K]
    (c : C(K × ℝ,R3)) (hc : IsOpenEmbedding c) (hc0 : ∀ x : K, c (x,0) = x) :
    ∃ l : C(R3,ℝ), (∀ x, l x = 0 ↔ x ∈ K) ∧
      (∀ (x : K) (t : ℝ), 0 < l (c (x,t)) ↔ 0 < t) ∧
      (∀ (x : K) (t : ℝ), l (c (x,t)) < 0 ↔ t < 0) := by
  let π : ℝ → AddCircle (1 : ℝ) := (↑)
  let φ (z : K × ℝ) := phase z.2
  have hcφ : Continuous φ := by unfold φ phase; fun_prop
  let b := π (1/2)
  have hn : b ≠ 0 := fun h => (by norm_num : (1/2 : ℝ) ≠ 0)
    ((AddCircle.coe_eq_zero_iff_of_mem_Ico (a := (1/2 : ℝ)) (p := 1) (by constructor <;> norm_num)).mp h)
  let F : C(K × ℝ,AddCircle (1 : ℝ)) := ⟨π ∘ φ,(AddCircle.continuous_mk' _).comp hcφ⟩
  let L := (univ : Set K) ×ˢ Icc (-1 : ℝ) 1
  have hF (z : K × ℝ) (hz : z ∉ L) : F z = b := by
    have heq : π (-(1/2)) = b := by
      calc
        π (-(1/2)) = π (1/2 - 1) := congrArg π (by ring)
        _ = b := (AddCircle.coe_sub (1 : ℝ) (1/2) 1).trans (by simp [b,π])
    change π (max (-(1/2)) (min (1/2) z.2)) = b
    by_cases h : z.2 < -1
    · rw [min_eq_right (by linarith),max_eq_left (by linarith)]
      exact heq
    · have h' : 1 < z.2 := lt_of_not_ge (fun h' => hz ⟨mem_univ _,le_of_not_gt h,h'⟩)
      rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
  obtain ⟨f,hfc,hout⟩ := extend_chart_constant c hc F b (isCompact_univ.prod isCompact_Icc) hF
  let x₀ : K := Classical.arbitrary K
  let z₀ : K × ℝ := (x₀,0)
  have hφ₀ : φ z₀ = 0 := (phase_zero 0).mpr rfl
  have h₀ : π 0 = f (c z₀) := by rw [hfc]; exact congrArg π hφ₀.symm
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨l,⟨hbase,hl⟩,_⟩ := cov.existsUnique_continuousMap_lifts f (c z₀) 0 h₀
  have hlc : (⇑l ∘ c) = φ := cov.eq_of_comp_eq (l.continuous.comp c.continuous) hcφ
    (funext (fun z => (congrFun hl (c z)).trans (hfc z))) z₀ (hbase.trans hφ₀.symm)
  have coord (x : K) (t : ℝ) : l (c (x,t)) = phase t := congrFun hlc (x,t)
  refine ⟨l,?_,fun x t => (coord x t) ▸ phase_pos t,fun x t => (coord x t) ▸ phase_neg t⟩
  intro x
  constructor
  · intro hx
    by_cases h : x ∈ range c
    · obtain ⟨⟨y,t⟩,rfl⟩ := h
      have ht := (phase_zero t).mp ((coord y t).symm.trans hx)
      rw [ht,hc0]
      exact y.property
    · have he : π (l x) = b := (congrFun hl x).trans (hout x h)
      rw [hx] at he
      exact (hn he.symm).elim
  · intro hx
    exact (congrArg l (hc0 ⟨x,hx⟩)).symm.trans ((coord ⟨x,hx⟩ 0).trans ((phase_zero 0).mpr rfl))

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling
