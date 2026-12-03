import Mathlib

namespace Submission.Obl.E197__stationary_half_arcs_null_on_band

open Filter MeasureTheory Set
open scoped ENNReal Topology symmDiff

/-- An atomless nonzero distribution puts positive mass strictly on both sides of a cut. -/
theorem exists_separating_cut (ν : Measure ℝ) (hne : ν ≠ 0)
    (hdiffuse : ∀ r : ℝ, ν {r} = 0) :
    ∃ c : ℝ, 0 < ν (Iio c) ∧ 0 < ν (Ioi c) := by
  obtain ⟨r,hr⟩ := ν.nonempty_support hne
  have hout := measure_eq_zero_iff_ae_notMem.mp (hdiffuse r)
  let : NeZero ν := ⟨hne⟩
  obtain ⟨s,hs,hsr⟩ := ((show ∀ᵐ x ∂ν, x ∈ ν.support from ν.support_mem_ae).and hout).exists
  have sep (u v : ℝ) (hu : u ∈ ν.support) (hv : v ∈ ν.support) (huv : u < v) :
      ∃ c : ℝ, 0 < ν (Iio c) ∧ 0 < ν (Ioi c) := by
    obtain ⟨c,huc,hcv⟩ := exists_between huv
    exact ⟨c, (Measure.mem_support_iff_forall u).mp hu _ (Iio_mem_nhds huc),
      (Measure.mem_support_iff_forall v).mp hv _ (Ioi_mem_nhds hcv)⟩
  rcases lt_or_gt_of_ne (show s ≠ r from hsr) with h | h
  · exact sep s r hs hr h
  · exact sep r s hr hs h

section Haar

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure]

omit [SecondCountableTopology G] in
/-- All four adjacent terms stay in a positive-measure set for many starts
at each sufficiently small step. -/
theorem eventually_pos_four_ladders {A : Set G} (hA : MeasurableSet A) (hm : 0 < μ A) :
    ∀ᶠ d in 𝓝 (0 : G), 0 < μ {x ∈ A | x+d ∈ A ∧ x+d+d ∈ A ∧ x-d ∈ A} := by
  let τ (d : G) : C(G,G) := ⟨fun x ↦ x+d, continuous_add_const _⟩
  have hc : Continuous τ := ContinuousMap.continuous_of_continuous_uncurry τ
    (show Continuous (fun p : G × G ↦ p.2+p.1) from continuous_snd.add continuous_fst)
  let err (d : G) := μ ((τ d ⁻¹' A) ∆ A)
  have hlim : Tendsto err (𝓝 0) (𝓝 0) := by
    simpa only [err, τ, ContinuousMap.coe_mk, add_zero, show (fun x : G ↦ x) ⁻¹' A = A from rfl] using
      tendsto_measure_symmDiff_preimage_nhds_zero (hc.tendsto 0)
        (.of_forall (fun d ↦ measurePreserving_add_right μ d))
        (measurePreserving_add_right μ 0) hA.nullMeasurableSet (measure_ne_top μ A)
  have hdouble : Tendsto (fun d : G ↦ d+d) (𝓝 0) (𝓝 0) := by
    simpa only [add_zero] using ((show Continuous (fun d : G ↦ d+d) by fun_prop).tendsto 0)
  have hneg : Tendsto (fun d : G ↦ -d) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0 : G)
  have small : ∀ᶠ d in 𝓝 0, err d + (err (d+d) + err (-d)) < μ A := by
    have ht := hlim.add ((hlim.comp hdouble).add (hlim.comp hneg))
    simpa only [Function.comp_apply, zero_add] using ht.eventually (Iio_mem_nhds (by simpa using hm))
  filter_upwards [small] with d hd
  by_contra! hzero
  have sub : A ⊆ {x ∈ A | x+d ∈ A ∧ x+d+d ∈ A ∧ x-d ∈ A} ∪
      (((τ d ⁻¹' A) ∆ A) ∪ (((τ (d+d) ⁻¹' A) ∆ A) ∪ ((τ (-d) ⁻¹' A) ∆ A))) := by
    intro x hx
    by_cases h₁ : x+d ∈ A
    · by_cases h₂ : x+d+d ∈ A
      · by_cases h₃ : x-d ∈ A
        · exact Or.inl ⟨hx,h₁,h₂,h₃⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, by simpa [τ,sub_eq_add_neg] using h₃⟩)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hx, by simpa [τ,add_assoc] using h₂⟩)))
    · exact Or.inr (Or.inl (Or.inr ⟨hx,h₁⟩))
  have hle := (measure_mono (μ := μ) sub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))))
  exact hd.not_ge (by simpa only [nonpos_iff_eq_zero.mp hzero, zero_add, err] using hle)

omit [SecondCountableTopology G] in
theorem eventually_pos_ladders {A : Set G} (hA : MeasurableSet A) (hm : 0 < μ A) :
    ∀ᶠ d in 𝓝 (0 : G), 0 < μ {x ∈ A | x+d ∈ A ∧ x+d+d ∈ A} :=
  (eventually_pos_four_ladders μ hA hm).mono fun _ hd ↦
    hd.trans_le (measure_mono (fun _ hx ↦ ⟨hx.1,hx.2.1,hx.2.2.1⟩))

private def rejectsBetween (u v w : ℝ) : Prop := ¬ (u < v ∧ v < w ∨ w < v ∧ v < u)

/-- If the reflected endpoint has the same rank as its source on a positive set,
then admissible third sites are absent near the anchor. The neighbourhood is tested
in the parameter of the doubling map, which permits an open finite-index image. -/
theorem measure_reflection_ties_zero
    {S : Set G} (hS : MeasurableSet S) {R : G → ℝ} (hR : Measurable R)
    (ha : ∀ r : ℝ, μ {x ∈ S | R x = r} = 0)
    (hprog : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S → p.2 ∈ S → p.2+p.2-p.1 ∈ S →
      ¬ (R p.1 < R p.2 ∧ R p.2 < R (p.2+p.2-p.1) ∨
        R (p.2+p.2-p.1) < R p.2 ∧ R p.2 < R p.1))
    (b : G) (hdouble : QuasiMeasurePreserving (fun x : G ↦ x+x-b) μ μ)
    (hb : (0 : G) ∈ (μ.restrict ((fun d : G ↦ b+(d+d)) ⁻¹' S)).support) :
    μ {x ∈ S | x+x-b ∈ S ∧ R (x+x-b) = R x} = 0 := by
  let T := {x ∈ S | x+x-b ∈ S ∧ R (x+x-b) = R x}
  change μ T = 0
  by_contra hT
  have ht : Measurable (fun x : G ↦ x+x-b) := by fun_prop
  have hmT : MeasurableSet T := hS.inter ((ht hS).inter (measurableSet_eq_fun (hR.comp ht) hR))
  let ν := (μ.restrict T).map R
  have νpos : ν ≠ 0 := by
    intro hz
    have := congrArg (fun ρ : Measure ℝ ↦ ρ univ) hz
    exact hT (by simpa [ν, Measure.map_apply hR] using this)
  have ev (B : Set ℝ) (hB : MeasurableSet B) : ν B = μ {x ∈ T | R x ∈ B} := by
    rw [show ν B = (μ.restrict T) (R ⁻¹' B) from Measure.map_apply hR hB,
      Measure.restrict_apply (hR hB), inter_comm]
    rfl
  obtain ⟨r,hr₁,hr₂⟩ := exists_separating_cut ν νpos fun t ↦ by
    rw [ev _ (measurableSet_singleton t)]
    apply measure_mono_null _ (ha t)
    intro x hx
    exact ⟨hx.1.1, hx.2⟩
  rw [ev _ measurableSet_Iio] at hr₁
  rw [ev _ measurableSet_Ioi] at hr₂
  let L := {x ∈ T | R x < r}
  let U := {x ∈ T | r < R x}
  have hl := eventually_pos_ladders μ (A := L) (hmT.inter (hR measurableSet_Iio)) hr₁
  have hu := eventually_pos_ladders μ (A := U) (hmT.inter (hR measurableSet_Ioi)) hr₂
  have hne : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S → p.2 ∈ S → R p.1 ≠ R p.2 := by
    apply (Measure.ae_prod_iff_ae_ae _).mpr
    rotate_left
    · exact (measurable_fst hS).imp ((measurable_snd hS).imp
        (measurableSet_eq_fun (hR.comp measurable_fst) (hR.comp measurable_snd)).compl)
    · refine .of_forall fun x ↦ ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (ha (R x))] with y hy _ hys h
      exact hy ⟨hys,h.symm⟩
  let test (a m : G) := a ∈ S → m ∈ S → m+m-a ∈ S → rejectsBetween (R a) (R m) (R (m+m-a))
  let step (d x : G) := test x (x+d) ∧ test (x+x-b) (x+d) ∧
    (x ∈ S → x+d ∈ S → R x ≠ R (x+d))
  have hg : ∀ᵐ d ∂μ, ∀ᵐ x ∂μ, step d x := by
    let shear : G × G → G × G := fun z ↦ (z.2,z.2+z.1)
    have hs : MeasurePreserving shear (μ.prod μ) (μ.prod μ) := measurePreserving_prod_add_swap μ μ
    have hanch := hdouble.prodMap (MeasurePreserving.id μ).quasiMeasurePreserving
    have hp : ∀ᵐ z ∂μ.prod μ, test z.1 z.2 := hprog
    exact Measure.ae_ae_of_ae_prod <| (hs.quasiMeasurePreserving.ae hp).and
      (((hanch.comp hs.quasiMeasurePreserving).ae hp).and (hs.quasiMeasurePreserving.ae hne))
  let good := {d : G | 0 < μ {x ∈ L | x+d ∈ L ∧ x+d+d ∈ L} ∧
                         0 < μ {x ∈ U | x+d ∈ U ∧ x+d+d ∈ U}}
  let D := (fun d : G ↦ b+(d+d)) ⁻¹' S
  have hsup := (Measure.mem_support_iff_forall 0).mp hb good (hl.and hu)
  have hμg : ∃ d ∈ good, d ∈ D ∧ ∀ᵐ x ∂μ, step d x := by
    by_contra! hn
    have hzero : (μ.restrict D) good = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [ae_restrict_mem (show MeasurableSet D from (by fun_prop : Measurable (fun d : G ↦ b+(d+d))) hS),
        (ae_restrict_of_ae (s := D) hg)] with d hd hstep hgood
      exact hn d hgood hd (hstep.mono fun _ hx hnx ↦ hnx hx)
    exact hsup.ne' hzero
  obtain ⟨d,⟨hlo,hhi⟩,hdS,hstep⟩ := hμg
  have tests := hstep.and ((measurePreserving_add_right μ d).quasiMeasurePreserving.ae hstep)
  have pick (A : Set G) (mass : 0 < μ {x ∈ A | x+d ∈ A ∧ x+d+d ∈ A}) :
      ∃ x, x ∈ A ∧ x+d ∈ A ∧ x+d+d ∈ A ∧ step d x ∧ step d (x+d) := by
    by_contra! hn
    apply mass.ne'
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [tests] with x ht hx
    exact hn x hx.1 hx.2.1 hx.2.2 ht.1 ht.2
  have bracket (x : G) (h₀ : x ∈ T) (h₁ : x+d ∈ T) (h₂ : x+d+d ∈ T)
      (st : step d x) (st' : step d (x+d)) : R (b+(d+d)) ∈
      Icc (min (R x) (min (R (x+d)) (R (x+d+d)))) (max (R x) (max (R (x+d)) (R (x+d+d)))) := by
    have ht₁ : x+d+(x+d)-x = x+d+d := by abel
    have ht₂ (y : G) : y+d+(y+d)-(y+y-b) = b+(d+d) := by abel
    have h₃ := st.1 h₀.1 h₁.1 (ht₁.symm ▸ h₂.1)
    have h₄ := st.2.1 h₀.2.1 h₁.1 ((ht₂ x).symm ▸ hdS)
    have h₅ := st'.2.1 h₁.2.1 h₂.1 ((ht₂ (x+d)).symm ▸ hdS)
    rw [ht₁] at h₃
    rw [ht₂, h₀.2.2] at h₄
    rw [ht₂, h₁.2.2] at h₅
    have h01 := st.2.2 h₀.1 h₁.1
    have h12 := st'.2.2 h₁.1 h₂.1
    change _ ≤ _ ∧ _ ≤ _
    unfold rejectsBetween at *
    grind
  obtain ⟨x,hx₀,hx₁,hx₂,sx,sx'⟩ := pick L hlo
  obtain ⟨y,hy₀,hy₁,hy₂,sy,sy'⟩ := pick U hhi
  have low := (bracket x hx₀.1 hx₁.1 hx₂.1 sx sx').2
  have high := (bracket y hy₀.1 hy₁.1 hy₂.1 sy sy').1
  exact not_lt_of_ge (high.trans' (le_of_lt (lt_min hy₀.2 (lt_min hy₁.2 hy₂.2))))
    (low.trans_lt (max_lt hx₀.2 (max_lt hx₁.2 hx₂.2)))

end Haar
end Submission.Obl.E197__stationary_half_arcs_null_on_band
