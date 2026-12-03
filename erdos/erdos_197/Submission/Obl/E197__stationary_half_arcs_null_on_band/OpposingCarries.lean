import Submission.Obl.E197__stationary_half_arcs_null_on_band.ResidueSampling

namespace Submission.Obl.E197__stationary_half_arcs_null_on_band

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-- On a positive event, two equally weighted moves with a balanced marginal cannot
both lower the rank if one lowers it strictly almost everywhere. -/
theorem frequently_increase_of_bin_balance {X : Type*} [MeasurableSpace X]
    (L : Measure X) [IsFiniteMeasure L] {W : Set X} (hW : MeasurableSet W) (hpos : 0 < L W)
    (r a b : X → ℝ) (hr : Measurable r)
    (hbin : ∀ q : ℚ, L {x ∈ W | a x < q} + L {x ∈ W | b x < q} =
      L {x ∈ W | r x < q} + L {x ∈ W | r x < q})
    (hstrict : ∀ᵐ x ∂L, x ∈ W → b x < r x) : ∃ᵐ x ∂L, x ∈ W ∧ r x < a x := by
  by_contra hn
  have hweak := not_frequently.mp hn
  have eqbin (q : ℚ) : ∀ᵐ x ∂L, (x ∈ W ∧ b x < q) → r x < q := by
    let A := {x ∈ W | a x < q}
    let B := {x ∈ W | b x < q}
    let R := {x ∈ W | r x < q}
    have ha : R ≤ᵐ[L] A := by
      filter_upwards [hweak] with x hx h
      exact ⟨h.1,(not_lt.mp (fun he ↦ hx ⟨h.1,he⟩)).trans_lt h.2⟩
    have hb : R ≤ᵐ[L] B := by
      filter_upwards [hstrict] with x hx h
      exact ⟨h.1,(hx h.1).trans h.2⟩
    have hle : L B ≤ L R := ENNReal.le_of_add_le_add_left (measure_ne_top L R) <|
      (add_le_add (measure_mono_ae ha) (le_refl (L B))).trans (hbin q).le
    have heq := ae_eq_of_ae_subset_of_measure_ge hb hle
      (hW.inter (hr measurableSet_Iio)).nullMeasurableSet (measure_ne_top L B)
    filter_upwards [heq.mem_iff] with x hx h
    exact (hx.mpr h).2
  have hm : ∃ᵐ x ∂L, x ∈ W := frequently_ae_iff.mpr hpos.ne'
  obtain ⟨x,hx,hlt,heq⟩ := (hm.and_eventually (hstrict.and (ae_all_iff.mpr eqbin))).exists
  obtain ⟨q,hb,hr'⟩ := exists_rat_btwn (hlt hx)
  exact (heq q ⟨hx,hb⟩).asymm hr'

section Anchors

variable {K H S : Type*}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [CompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [AddCommGroup S] [TopologicalSpace S] [IsTopologicalAddGroup S] [CompactSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

omit [CompactSpace H] [SecondCountableTopology H] in
/-- Almost every eligible anchor turns the fixed-carry comparison into a strict comparison
at almost every eligible source. -/
theorem ae_strict_reflected_rank
    (μ : Measure K) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (η : Measure H) [η.IsAddHaarMeasure] [IsProbabilityMeasure η]
    (σ : Measure S) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (π : K →+ S) (hπ : Continuous π) (i : H →+ K) (hi : Continuous i)
    (hsurj : Surjective (π.comp i)) (k : K) (hk : π k = 0)
    {A : Set S} (hA : MeasurableSet A) {R : K → ℝ} (hR : Measurable R)
    (ha : ∀ r, μ {x | π x ∈ A ∧ R x = r} = 0)
    (hprog : ∀ᵐ p ∂μ.prod μ, π p.1 ∈ A → π p.2 ∈ A → π (p.2+p.2-p.1) ∈ A →
      ¬ (R p.1 < R p.2 ∧ R p.2 < R (p.2+p.2-p.1) ∨
        R (p.2+p.2-p.1) < R p.2 ∧ R p.2 < R p.1))
    (hdbl : QuasiMeasurePreserving (fun x : K ↦ x+x) μ μ)
    (hweak : ∀ h : H, π (i h) ∈ A → ∀ᵐ x ∂μ, π x ∈ A → π (x+x-i h) ∈ A →
      R (x+x-i h+k) ≤ R x) :
    ∀ᵐ h ∂η, π (i h) ∈ A → ∀ᵐ x ∂μ, π x ∈ A → π (x+x-i h) ∈ A →
      R (x+x-i h+k) < R x := by
  have hpres : MeasurePreserving (π.comp i) η σ :=
    AddMonoidHom.measurePreserving (hπ.comp hi) hsurj (by simp)
  have hs := hpres.quasiMeasurePreserving.ae <| ae_support_translated_preimage μ σ (π+π)
    (hπ.add hπ) hA
  filter_upwards [hs] with h hv hh
  let b := i h-k
  have hb : (0 : K) ∈ (μ.restrict ((fun d : K ↦ b+(d+d)) ⁻¹' (π ⁻¹' A))).support := by
    simpa only [b, preimage_preimage, comp_def, map_add, map_sub, hk, sub_zero,
      AddMonoidHom.add_apply, AddMonoidHom.comp_apply] using hv hh
  have hnull := measure_reflection_ties_zero μ (hπ.measurable hA) hR ha hprog b
    ((measurePreserving_sub_right μ b).quasiMeasurePreserving.comp hdbl) hb
  filter_upwards [hweak h hh, measure_eq_zero_iff_ae_notMem.mp hnull] with x hw hn hx ht
  have heq : x+x-b = x+x-i h+k := by dsimp [b]; abel
  apply lt_of_le_of_ne (hw hx ht)
  intro eq
  exact hn ⟨hx,by simpa only [heq, mem_preimage, map_add, hk, add_zero] using ht,heq ▸ eq⟩

/-- Choose one anchor on which carry one decreases almost everywhere and carry zero
increases on a positive-measure set of sources. Both comparisons use the same
eligible source and target residues. -/
theorem exists_anchor_opposing_carries
    (μ : Measure K) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (η : Measure H) [η.IsAddHaarMeasure] [IsProbabilityMeasure η]
    (σ : Measure S) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (π : K →+ S) (hπ : Continuous π) (i : H →+ K) (hi : Continuous i)
    (hsurj : Surjective (π.comp i)) (k : K) (hk : π k = 0)
    (hhalf : ∀ z : K, π z = 0 → ∃ v : K, π v = 0 ∧ (z = v+v ∨ z = v+v+k))
    {A : Set S} (hA : MeasurableSet A) (hp : 0 < σ A) {R : K → ℝ} (hR : Measurable R)
    (ha : ∀ r, μ {x | π x ∈ A ∧ R x = r} = 0)
    (hprog : ∀ᵐ p ∂μ.prod μ, π p.1 ∈ A → π p.2 ∈ A → π (p.2+p.2-p.1) ∈ A →
      ¬ (R p.1 < R p.2 ∧ R p.2 < R (p.2+p.2-p.1) ∨
        R (p.2+p.2-p.1) < R p.2 ∧ R p.2 < R p.1))
    (hdbl : QuasiMeasurePreserving (fun x : K ↦ x+x) μ μ)
    (hweak : ∀ h : H, π (i h) ∈ A → ∀ᵐ x ∂μ, π x ∈ A → π (x+x-i h) ∈ A →
      R (x+x-i h+k) ≤ R x) :
    ∃ h : H, π (i h) ∈ A ∧
      (∀ᵐ x ∂μ, π x ∈ A → π (x+x-i h) ∈ A → R (x+x-i h+k) < R x) ∧
      0 < μ {x | π x ∈ A ∧ π (x+x-i h) ∈ A ∧ R x < R (x+x-i h)} := by
  let T (p : K × H) := p.1+p.1-i p.2
  have ht : Measurable T := (measurable_fst.add measurable_fst).sub (hi.measurable.comp measurable_snd)
  let W := {p : K × H | compatible A (π (T p)) (π p.1)}
  have hmW : MeasurableSet W :=
    ((hπ.measurable.comp ht).prodMk (hπ.measurable.comp measurable_fst)) (measurableSet_compatible hA)
  have wh (p : K × H) (hw : p ∈ W) : π (i p.2) ∈ A := by
    have e : π p.1 + π p.1 - π (T p) = π (i p.2) := by simp [T]
    exact e ▸ hw.2.2.2
  have stage (P : K × H → Prop) (hm : MeasurableSet {p | P p})
      (h : ∀ᵐ h ∂η, ∀ᵐ x ∂μ, P (x,h)) : ∀ᵐ p ∂μ.prod η, P p :=
    (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr h)
  obtain ⟨hbal,hrev⟩ := two_carry_balance μ η σ π hπ i hi hsurj k hk hhalf
  have hpr : MeasurePreserving (fun p : K × H ↦ (π (T p), p.1)) (μ.prod η) (σ.prod μ) :=
    ⟨(hπ.measurable.comp ht).prodMk measurable_fst, hrev⟩
  have hπs : Surjective π := fun s ↦ by obtain ⟨h,hh⟩ := hsurj s; exact ⟨i h,hh⟩
  have hπpres : MeasurePreserving π μ σ := AddMonoidHom.measurePreserving hπ hπs (by simp)
  have hpos : 0 < (μ.prod η) W := by
    have hjoint := ((MeasurePreserving.id σ).prod hπpres).comp hpr
    exact (hjoint.measure_preimage (measurableSet_compatible hA).nullMeasurableSet).symm ▸
      pos_measure_compatible σ hA hp
  have hbin (q : ℚ) : (μ.prod η) {p ∈ W | R (T p) < q} +
      (μ.prod η) {p ∈ W | R (T p+k) < q} =
      (μ.prod η) {p ∈ W | R p.1 < q} + (μ.prod η) {p ∈ W | R p.1 < q} := by
    let E := {z : S × K | compatible A z.1 (π z.2) ∧ R z.2 < q}
    have hE : MeasurableSet E := ((measurable_fst.prodMk (hπ.measurable.comp measurable_snd))
      (measurableSet_compatible hA)).inter ((hR.comp measurable_snd) measurableSet_Iio)
    have h := congrArg (fun M : Measure (S × K) ↦ M E) hbal
    change ((μ.prod η).map (fun p ↦ (π p.1,T p))) E + ((μ.prod η).map (fun p ↦ (π p.1,T p+k))) E =
      (σ.prod μ) E + (σ.prod μ) E at h
    have hf : Measurable (fun p : K × H ↦ (π p.1,T p)) := (hπ.measurable.comp measurable_fst).prodMk ht
    have hg : Measurable (fun p : K × H ↦ (π p.1,T p+k)) := (hπ.measurable.comp measurable_fst).prodMk (ht.add_const k)
    rw [Measure.map_apply hf hE, Measure.map_apply hg hE] at h
    have e₀ : (fun p : K × H ↦ (π p.1,T p)) ⁻¹' E = {p ∈ W | R (T p) < q} :=
      Set.ext fun _ ↦ and_congr_left' compatible_symm
    have e₁ : (fun p : K × H ↦ (π p.1,T p+k)) ⁻¹' E = {p ∈ W | R (T p+k) < q} := by
      ext p
      change (compatible A (π p.1) (π (T p+k)) ∧ _) ↔ (compatible A (π (T p)) (π p.1) ∧ _)
      rw [map_add, hk, add_zero]
      exact and_congr_left' compatible_symm
    rw [e₀,e₁,← hpr.measure_preimage hE.nullMeasurableSet] at h
    exact h
  have hs := ae_strict_reflected_rank μ η σ π hπ i hi hsurj k hk hA hR ha hprog hdbl hweak
  have hstrict : ∀ᵐ p ∂μ.prod η, p ∈ W → R (T p+k) < R p.1 := by
    apply stage _ (hmW.imp (measurableSet_lt (hR.comp (ht.add_const k)) (hR.comp measurable_fst)))
    filter_upwards [hs] with h hs
    by_cases hh : π (i h) ∈ A
    · filter_upwards [hs hh] with x hx hw
      exact hx hw.2.1 hw.1
    · exact .of_forall fun x hw ↦ (hh (wh (x,h) hw)).elim
  have hinc := frequently_increase_of_bin_balance (μ.prod η) hmW hpos
    (fun p ↦ R p.1) (fun p ↦ R (T p)) (fun p ↦ R (T p+k)) (hR.comp measurable_fst) hbin hstrict
  by_contra hn
  apply hinc
  apply stage _ (hmW.inter (measurableSet_lt (hR.comp measurable_fst) (hR.comp ht))).compl
  filter_upwards [hs] with h hs
  by_cases hh : π (i h) ∈ A
  · have hn' : ¬∃ᵐ x ∂μ, π x ∈ A ∧ π (T (x,h)) ∈ A ∧ R x < R (T (x,h)) :=
      fun hx ↦ hn ⟨h,hh,hs hh,pos_iff_ne_zero.mpr (frequently_ae_iff.mp hx)⟩
    filter_upwards [not_frequently.mp hn'] with x hx hw
    exact hx ⟨hw.1.2.1,hw.1.1,hw.2⟩
  · exact .of_forall fun x hx ↦ hh (wh (x,h) hx.1)

end Anchors
end Submission.Obl.E197__stationary_half_arcs_null_on_band
