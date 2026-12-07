import Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres.ArcSelection

namespace Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres

open Set MeasureTheory Function Filter
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs Submission.Lib.PhaseFlows
noncomputable section

def velocity (v : ℕ → ℝ) (γ : Character) : ℝ := γ.sum (fun i n ↦ n • v i)

private theorem eval_neg {A : Type*} [AddCommGroup A] (f : ℕ → A) (γ : Character) :
    (-γ).sum (fun i n ↦ n • f i) = -(γ.sum fun i n ↦ n • f i) := by
  let F := Finsupp.liftAddHom (fun i : ℕ ↦ zmultiplesHom A (f i))
  exact map_neg F γ

theorem half_sub_mem_iff (x : Angle) : ((1/2 : ℝ) : Angle)-x ∈ openHalf ↔ x ∈ openHalf := by
  have h (y : Angle) : y ∈ openHalf → ((1/2 : ℝ) : Angle)-y ∈ openHalf := by
    rintro ⟨t, ht, rfl⟩
    exact ⟨1/2-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, AddCircle.coe_sub _ _ _⟩
  exact ⟨fun hx ↦ by simpa only [sub_sub_cancel] using h _ hx, h x⟩

theorem arcAt_neg {m : Model} {s : Phase} {x : ℝ} {γ : Character} {a : Angle}
    (ha : ArcAt m s x γ a) : ArcAt m s x (-γ) (-a-((1/2 : ℝ) : Angle)) := by
  filter_upwards [ha] with p hp
  change weight _ _ _ _ = openHalf.indicator _ _ at hp ⊢
  rw [hp, show characterValue (-γ) p = -characterValue γ p from eval_neg p γ,
    show -characterValue γ p-(-a-((1/2 : ℝ) : Angle)) =
      ((1/2 : ℝ) : Angle)-(characterValue γ p-a) by abel]
  by_cases h : characterValue γ p - a ∈ openHalf
  · rw [indicator_of_mem h, indicator_of_mem ((half_sub_mem_iff _).mpr h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt (half_sub_mem_iff _).mp h)]

theorem nontrivial_iff_velocity {m : Model} {v : ℕ → ℝ}
    (hdense : closure (range (slopeFlow v)) = connectedComponentIn (m.group : Set Phase) 0)
    (γ : Character) : NontrivialOnConnected m γ ↔ velocity v γ ≠ 0 := by
  have hc : closure (range (slopeFlow v)) =
      Subtype.val '' connectedComponent (0 : m.group) := hdense.trans
    (connectedComponentIn_eq_image m.group.zero_mem)
  constructor
  · rintro ⟨p, hp, hne⟩ hzero
    have hz : closure (range (slopeFlow v)) ⊆ {z | characterValue γ z = 0} := by
      apply closure_minimal _ (isClosed_eq (continuous_characterValue _) continuous_const)
      rintro _ ⟨t,rfl⟩
      change characterValue γ (slopeFlow v t) = 0
      rw [characterValue_slopeFlow, show γ.sum (fun i n ↦ n • v i) = 0 from hzero, mul_zero, AddCircle.coe_zero]
    exact hne (hz (hc.symm ▸ mem_image_of_mem _ hp))
  · intro hv
    let t := (1/2) / velocity v γ
    have ht : slopeFlow v t ∈ Subtype.val '' connectedComponent (0 : m.group) :=
      hc ▸ subset_closure (mem_range_self t)
    obtain ⟨p, hp, he⟩ := ht
    refine ⟨p, hp, ?_⟩
    rw [he, characterValue_slopeFlow, show t * γ.sum _ = 1/2 from div_mul_cancel₀ _ hv]
    intro h
    have hzero : (0 : ℝ) ∈ Ico 0 (0+1) := by constructor <;> norm_num
    have hhalf : (1/2 : ℝ) ∈ Ico 0 (0+1) := by constructor <;> norm_num
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico hhalf hzero).mp h
    norm_num at this

theorem arcAt_of_velocity_eq {m : Model} {s b : Phase} {v : ℕ → ℝ} {γ η : Character}
    (hfibre : ∀ᵐ p ∂fibreLaw m s, p-b ∈ closure (range (slopeFlow v)))
    (heq : velocity v γ = velocity v η) {x : ℝ} {a : Angle} (ha : ArcAt m s x γ a) :
    ArcAt m s x η (a + characterValue η b - characterValue γ b) := by
  have hc : closure (range (slopeFlow v)) ⊆ {z | characterValue γ z = characterValue η z} := by
    apply closure_minimal _ (isClosed_eq (continuous_characterValue _) (continuous_characterValue _))
    rintro _ ⟨t,rfl⟩
    change characterValue γ _ = characterValue η _
    rw [characterValue_slopeFlow, characterValue_slopeFlow, show γ.sum _ = η.sum _ from heq]
  filter_upwards [ha, hfibre] with p hp hb
  have hg (q : Character) : characterValue q (p-b) + characterValue q b = characterValue q p := by
    rw [← characterValue_add_phase, sub_add_cancel]
  change weight _ _ _ _ = openHalf.indicator _ _ at hp ⊢
  rw [hp]
  congr 1
  have h₁ := hg γ
  have h₂ := hg η
  have h₃ : characterValue γ (p-b) = characterValue η (p-b) := hc hb
  rw [← h₁, ← h₂, h₃]
  abel

/-- A nonzero velocity and invariance under the flow give a character marginal
invariant under every circle rotation. -/
theorem character_marginal_openPos {ν : Measure Phase} [IsProbabilityMeasure ν] {v : ℕ → ℝ}
    (hpres : ∀ t, MeasurePreserving (fun p ↦ p + slopeFlow v t) ν ν)
    {γ : Character} (hvel : velocity v γ ≠ 0) :
    (ν.map (characterValue γ)).IsOpenPosMeasure := by
  let χ := characterValue γ
  have hχ := (continuous_characterValue γ).measurable
  let μ := ν.map χ
  let : IsProbabilityMeasure μ := ⟨by change ν.map χ univ = 1; rw [Measure.map_apply hχ .univ, preimage_univ, measure_univ]⟩
  let : μ.IsAddLeftInvariant := ⟨fun a ↦ by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective a
    let t := r / velocity v γ
    have hv : χ (slopeFlow v t) = (r : Angle) := by
      dsimp only [χ]
      rw [characterValue_slopeFlow]
      exact congrArg (fun z : ℝ ↦ (z : Angle)) (div_mul_cancel₀ r hvel)
    change (ν.map χ).map _ = ν.map χ
    rw [Measure.map_map (measurable_const_add _) hχ]
    have he : (fun z : Angle ↦ (r : Angle)+z) ∘ χ = χ ∘ (fun p ↦ p+slopeFlow v t) := by
      funext p
      change (r : Angle)+χ p = characterValue γ (p+_)
      rw [characterValue_add_phase, ← hv, add_comm]
    rw [he, ← Measure.map_map hχ (measurable_add_const _), (hpres t).map_eq]⟩
  show μ.IsOpenPosMeasure
  infer_instance

/-- A single oriented ambient character is used for each width, even if the
original arc witnesses use infinitely many different ordinary characters. -/
theorem exists_measurable_oriented_arcs {m : Model} {s b : Phase} {v : ℕ → ℝ} {μ : Measure ℝ}
    (hdense : closure (range (slopeFlow v)) = connectedComponentIn (m.group : Set Phase) 0)
    (hfibre : ∀ᵐ p ∂fibreLaw m s, p-b ∈ closure (range (slopeFlow v)))
    (hpres : ∀ t, MeasurePreserving (fun p ↦ p + slopeFlow v t) (fibreLaw m s) (fibreLaw m s))
    (harcs : ∀ᵐ x ∂μ, ∃ γ a, NontrivialOnConnected m γ ∧ ArcAt m s x γ a) :
    ∃ (width : ℝ → ℝ) (cut : ℝ → Angle) (rep : ℝ → Character),
      Measurable width ∧ Measurable cut ∧ (range width).Countable ∧ ∀ᵐ x ∂μ,
        0 < width x ∧ velocity v (rep (width x)) = (2*width x)⁻¹ ∧
        NontrivialOnConnected m (rep (width x)) ∧ ArcAt m s x (rep (width x)) (cut x) := by
  classical
  let : IsProbabilityMeasure (fibreLaw m s) := by delta fibreLaw; infer_instance
  let rep (w : ℝ) := invFun (velocity v) (2*w)⁻¹
  let w (γ : Character) := (2 * velocity v γ)⁻¹
  have hp {γ : Character} (h : 0 < velocity v γ) : 0 < w γ := inv_pos.mpr (by linarith)
  have hr {γ : Character} (h : 0 < velocity v γ) : (2*w γ)⁻¹ = velocity v γ := by
    dsimp only [w]
    field_simp
  have he {γ : Character} (h : 0 < velocity v γ) : velocity v (rep (w γ)) = velocity v γ := by
    dsimp only [rep]
    rw [hr h]
    exact invFun_eq ⟨γ,rfl⟩
  obtain ⟨enum, hall⟩ := exists_surjective_nat Character
  let P (n : ℕ) (x : ℝ) (a : Angle) :=
    0 < velocity v (enum n) ∧ ArcAt m s x (rep (w (enum n))) a
  obtain ⟨idx, cut, hi, hcut, hselect⟩ := measurable_cut_selection P
    (fun n ↦ (MeasurableSet.const _).inter (measurableSet_arcAt _ _ _))
    (fun n _ _ _ h h' ↦ arcAt_cut_unique
      (character_marginal_openPos hpres ((he h.1).trans_ne h.1.ne')) h.2 h'.2)
  let width (x : ℝ) := w (enum (idx x))
  refine ⟨width, cut, rep, (measurable_of_countable (f := w ∘ enum)).comp hi, hcut,
    (countable_range (w ∘ enum)).mono (range_comp_subset_range idx (w ∘ enum)), ?_⟩
  filter_upwards [harcs] with x hx
  obtain ⟨γ, a, hpos, ha⟩ : ∃ γ a, 0 < velocity v γ ∧ ArcAt m s x γ a := by
    obtain ⟨γ, a, ht, ha⟩ := hx
    rcases lt_or_gt_of_ne ((nontrivial_iff_velocity hdense _).mp ht) with hn | hp
    · refine ⟨-γ, _, ?_, arcAt_neg ha⟩
      change 0 < (-γ).sum _
      rw [eval_neg]
      exact neg_pos.mpr hn
    · exact ⟨γ, a, hp, ha⟩
  obtain ⟨n,rfl⟩ := hall γ
  have hs := hselect x ⟨n, _, hpos, arcAt_of_velocity_eq hfibre (he hpos).symm ha⟩
  exact ⟨hp hs.1, (he hs.1).trans (hr hs.1).symm,
    (nontrivial_iff_velocity hdense _).mpr ((he hs.1).trans_ne hs.1.ne'), hs.2⟩

end
end Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres
