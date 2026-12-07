import Submission.Lib.WideBandCells
import Submission.Obl.E197__ordered_rank_cells_of_atomless_graphs.Windows

namespace Submission.Obl.E197__ordered_rank_cells_of_atomless_graphs

open Filter MeasureTheory Set
open Submission.Lib.RankedDilation Submission.Lib.WideBandCells

noncomputable section

/-- Slots for the centre and the two points of each signed comparison. -/
abbrev Slot := Option (Bool × Bool × Bool)

def nearSlot (c rising : Bool) : Slot := some (c, rising, false)
def farSlot (c rising : Bool) : Slot := some (c, rising, true)

abbrev siteFintype : Fintype Site :=
  ⟨{.base, .upper, .lower}, by rintro (_ | _ | _) <;> simp⟩

/-- A finite configuration in the group, before reduction modulo a factorial. -/
structure Configuration (m : Model) (r : Bool → m.group → ℝ) (domain : Set m.group) where
  opposed : Bool
  point : Site → Slot → m.group
  mem : ∀ t k, point t k ∈ domain
  ordered : ∀ t u c, Edge opposed t u c → ∀ i j, r c (point t i) < r c (point u j)
  reflected : ∀ t c s, point t (farSlot c s) = reflect (point t none) (point t (nearSlot c s))
  falling : ∀ t c, r c (point t (farSlot c false)) < r c (point t (nearSlot c false))
  rising : ∀ t c, r c (point t (nearSlot c true)) < r c (point t (farSlot c true))

private theorem exists_type_sets {G : Type*} [MeasurableSpace G]
    (μ : Measure G) [IsFiniteMeasure μ] (r : Bool → G → ℝ) (hr : ∀ c, Measurable (r c))
    {S : Set G} (hS : MeasurableSet S) (hpos : 0 < μ S)
    (hnull : ∀ c v, μ (S ∩ r c ⁻¹' {v}) = 0) :
    ∃ opposed : Bool, ∃ T : Site → Set G,
      (∀ t, MeasurableSet (T t) ∧ 0 < μ (T t) ∧ T t ⊆ S) ∧
      ∀ t u c, Edge opposed t u c → ∀ x ∈ T t, ∀ y ∈ T u, r c x < r c y := by
  let : NeZero (μ.restrict S) := ⟨by simpa [Measure.restrict_eq_zero] using hpos.ne'⟩
  classical
  let ν := μ.restrict S
  let pair := fun p ↦ (r false p, r true p)
  have hm : Measurable pair := (hr false).prodMk (hr true)
  -- In the support of the joint rank law, each open rectangle has positive mass.
  have typical : ∀ᵐ p ∂ν, pair p ∈ (ν.map pair).support :=
    ae_of_ae_map hm.aemeasurable Measure.support_mem_ae
  have avoid (p : G) : ∀ᵐ q ∂ν, ∀ c, r c q ≠ r c p := by
    refine ae_all_iff.mpr fun c ↦ ?_
    change ∀ᵐ q ∂ν, q ∉ r c ⁻¹' {r c p}
    apply measure_eq_zero_iff_ae_notMem.mp
    change μ.restrict S (r c ⁻¹' {r c p}) = 0
    rw [Measure.restrict_apply (hr c (measurableSet_singleton _)), inter_comm, hnull]
  obtain ⟨p, hp⟩ := typical.exists
  obtain ⟨q, hq, hqp⟩ := (typical.and (avoid p)).exists
  obtain ⟨s, hs, hsp, hsq⟩ := (typical.and ((avoid p).and (avoid q))).exists
  let sample : Fin 3 → G := ![p, q, s]
  have htyp i : pair (sample i) ∈ (ν.map pair).support := by
    fin_cases i <;> first | exact hp | exact hq | exact hs
  let v (i : Fin 3) (c : Bool) := r c (sample i)
  have inj (c : Bool) : Function.Injective (fun i ↦ v i c) := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hqp c he).elim | exact (hqp c he.symm).elim
      | exact (hsp c he).elim | exact (hsp c he.symm).elim
      | exact (hsq c he).elim | exact (hsq c he.symm).elim
  have types : ∃ opposed : Bool, ∃ idx : Site → Fin 3,
      ∀ t u c, Edge opposed t u c → v (idx t) c < v (idx u) c := by
    by_cases hagree : ∃ i j, v i false < v j false ∧ v i true < v j true
    · obtain ⟨i, j, h₀, h₁⟩ := hagree
      let idx : Site → Fin 3 | .upper => j | _ => i
      refine ⟨false, idx, ?_⟩
      intro t u c h
      cases h with
      | out c => cases c <;> first | exact h₀ | exact h₁
      | back h _ => cases h
    · have rev {i j} (h : v i false < v j false) : v j true < v i true := by
        have hne : j ≠ i := fun he ↦ h.ne (he ▸ rfl)
        exact lt_of_le_of_ne (le_of_not_gt fun h' ↦ hagree ⟨i, j, h, h'⟩) ((inj true).ne hne)
      have sorted : ∃ i j k, v i false < v j false ∧ v j false < v k false := by
        have h₁ := (inj false).ne (by decide : (0 : Fin 3) ≠ 1)
        have h₂ := (inj false).ne (by decide : (1 : Fin 3) ≠ 2)
        have h₃ := (inj false).ne (by decide : (0 : Fin 3) ≠ 2)
        rcases lt_or_gt_of_ne h₁ with h01 | h10 <;> rcases lt_or_gt_of_ne h₂ with h12 | h21
        · exact ⟨0, 1, 2, h01, h12⟩
        · rcases lt_or_gt_of_ne h₃ with h02 | h20
          · exact ⟨0, 2, 1, h02, h21⟩
          · exact ⟨2, 0, 1, h20, h01⟩
        · rcases lt_or_gt_of_ne h₃ with h02 | h20
          · exact ⟨1, 0, 2, h10, h02⟩
          · exact ⟨1, 2, 0, h12, h20⟩
        · exact ⟨2, 1, 0, h21, h10⟩
      obtain ⟨i, j, k, hi, hj⟩ := sorted
      let idx : Site → Fin 3 | .lower => i | .base => j | .upper => k
      refine ⟨true, idx, ?_⟩
      intro t u c h
      cases h with
      | out c => cases c <;> first | exact hj | exact rev hi
      | back _ c => cases c <;> first | exact rev hj | exact hi
  obtain ⟨opposed, idx, hidx⟩ := types
  obtain ⟨bounds, hmem, hbefore⟩ := finite_rank_windows (fun z : Fin 3 × Bool ↦ v z.1 z.2)
  let rect (i : Fin 3) := interval (bounds (v i false)) ×ˢ interval (bounds (v i true))
  have hopen i : IsOpen (rect i) := isOpen_Ioo.prod isOpen_Ioo
  let T (t : Site) := pair ⁻¹' rect (idx t) ∩ S
  refine ⟨opposed, T, ?_, ?_⟩
  · intro t
    have hrect := (hopen (idx t)).measurableSet
    refine ⟨(hm hrect).inter hS, ?_, inter_subset_right⟩
    have hpos := (Measure.mem_support_iff_forall _).mp (htyp (idx t)) _
      ((hopen (idx t)).mem_nhds (show pair (sample (idx t)) ∈ rect (idx t) from
        ⟨hmem _, hmem _⟩))
    rwa [Measure.map_apply hm hrect, Measure.restrict_apply (hm hrect)] at hpos
  · intro t u c hc x hx y hy
    apply hbefore (idx t, c) (idx u, c) (hidx t u c hc)
    · cases c <;> first | exact hx.1.1 | exact hx.1.2
    · cases c <;> first | exact hy.1.1 | exact hy.1.2

theorem exists_configuration {m : Model} (href : HasReferencePairs m)
    (r : Bool → m.group → ℝ) (hr : ∀ c, Measurable (r c))
    (S : Set m.group) (hS : MeasurableSet S)
    [IsFiniteMeasure (m.haar.comap (Subtype.val : m.group → Phase))]
    (hpos : 0 < (m.haar.comap Subtype.val) S)
    (hnull : ∀ c v, (m.haar.comap Subtype.val) (S ∩ r c ⁻¹' {v}) = 0) :
    Nonempty (Configuration m r S) := by
  classical
  let μ := m.haar.comap (Subtype.val : m.group → Phase)
  obtain ⟨opposed, T, hT, horder⟩ := exists_type_sets μ r hr hS hpos hnull
  have refs (t : Site) (c : Bool) : ∀ᵐ s ∂μ, s ∈ T t →
      (∃ l ∈ T t, reflect s l ∈ T t ∧ r c (reflect s l) < r c l) ∧
      (∃ l ∈ T t, reflect s l ∈ T t ∧ r c l < r c (reflect s l)) := by
    have hn v : μ (T t ∩ r c ⁻¹' {v}) = 0 :=
      measure_mono_null (inter_subset_inter_left _ (hT t).2.2) (hnull c v)
    have hn' v : μ (T t ∩ (fun p ↦ -r c p) ⁻¹' {v}) = 0 := by
      apply measure_mono_null _ (hn (-v))
      rintro p ⟨hp, hv⟩
      exact ⟨hp, neg_eq_iff_eq_neg.mp hv⟩
    filter_upwards [href (T t) (hT t).1 (r c) (hr c) hn,
      href (T t) (hT t).1 (fun p ↦ -r c p) (hr c).neg hn'] with s hup hdown hs
    obtain ⟨l, hl, hf, hlt⟩ := nonempty_of_measure_ne_zero (hdown hs).ne'
    exact ⟨⟨l, hl, hf, neg_lt_neg_iff.mp hlt⟩, nonempty_of_measure_ne_zero (hup hs).ne'⟩
  have centres t := Measure.exists_mem_of_measure_ne_zero_of_ae (hT t).2.1.ne'
    ((ae_all_iff.mpr (refs t)).filter_mono (ae_mono Measure.restrict_le_self))
  choose s hs hroles using centres
  choose down hdown downFar downLt using fun t c ↦ (hroles t c (hs t)).1
  choose up hup upFar upLt using fun t c ↦ (hroles t c (hs t)).2
  let mid := fun t c (rising : Bool) ↦ if rising then up t c else down t c
  let point (t : Site) : Slot → m.group
        | none => s t
        | some (c, sign, false) => mid t c sign
        | some (c, sign, true) => reflect (s t) (mid t c sign)
  have hmem t k : point t k ∈ T t := by
    rcases k with _ | ⟨c, sign, far⟩
    · exact hs t
    · cases sign <;> cases far <;> first
        | exact hdown t c | exact downFar t c | exact hup t c | exact upFar t c
  exact ⟨⟨opposed, point, fun t k ↦ (hT t).2.2 (hmem t k),
    fun t u c hedge i j ↦ horder t u c hedge _ (hmem t i) _ (hmem u j),
    fun _ _ _ ↦ rfl, downLt, upLt⟩⟩

end
end Submission.Obl.E197__ordered_rank_cells_of_atomless_graphs
