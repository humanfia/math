-- Adapted from: here:root
import Submission.Lib.LogMean

/-!
The logarithmic colour weight is strictly below one half on any maximal interval with a
common rank and two finite positive endpoints. The almost-everywhere reflection comparison
first passes to each endpoint. A positive-measure level set violating this limit would
intersect a sufficiently small translate of itself, by Steinhaus.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal Pointwise

namespace Submission.Lib.RankComponents

noncomputable section

/-- An almost-everywhere reflection comparison on an interval persists at a limit of anchors. -/
theorem ae_reflection_le_of_tendsto {a b t : ℝ} {z : ℕ → ℝ} {w : ℝ → ℝ}
    (hw : Measurable w) (hz : Tendsto z atTop (𝓝 t))
    (hcomp : ∀ n, ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo a b → 2*x-z n ∈ Ioo a b →
      w x + w (2*x-z n) ≤ 1) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo a b → 2*x-t ∈ Ioo a b → w x + w (2*x-t) ≤ 1 := by
  let d (n : ℕ) := (z n-t)/2
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [sub_self, zero_div] using (hz.sub_const t).div_const 2
  have hrefl : Measurable (fun x : ℝ => 2*x-t) := by fun_prop
  let level (q : ℚ) := {x : ℝ | x ∈ Ioo a b ∧ 2*x-t ∈ Ioo a b ∧
    (q:ℝ) < w x ∧ 1-(q:ℝ) < w (2*x-t)}
  have hnull (q : ℚ) : volume (level q) = 0 := by
    have hm : MeasurableSet (level q) := by
      change MeasurableSet (Ioo a b ∩ ((fun x : ℝ => 2*x-t) ⁻¹' Ioo a b ∩
        ({x : ℝ | (q:ℝ) < w x} ∩ {x : ℝ | 1-(q:ℝ) < w (2*x-t)})))
      exact measurableSet_Ioo.inter ((measurableSet_Ioo.preimage hrefl).inter
        ((measurableSet_lt measurable_const hw).inter
          (measurableSet_lt measurable_const (hw.comp hrefl))))
    have hbad (n : ℕ) : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ level q → d n + x ∉ level q := by
      filter_upwards [(measurePreserving_add_left (volume : Measure ℝ) (d n)).quasiMeasurePreserving.ae
        (hcomp n)] with x hx hmem hshift
      have he : 2*(d n+x)-z n = 2*x-t := by dsimp [d]; ring
      change d n+x ∈ Ioo a b → 2*(d n+x)-z n ∈ Ioo a b →
        w (d n+x) + w (2*(d n+x)-z n) ≤ 1 at hx
      rw [he] at hx
      linarith [hx hshift.1 hmem.2.1, hshift.2.2.1, hmem.2.2.2]
    let G := level q ∩ ⋂ n, (fun x : ℝ => d n+x) ⁻¹' (level q)ᶜ
    have hG : MeasurableSet G := hm.inter (MeasurableSet.iInter fun n =>
      hm.compl.preimage (measurable_const_add _))
    have heq : G =ᵐ[volume] level q := by
      filter_upwards [ae_all_iff.mpr hbad] with x hx
      exact ⟨fun h => h.1, fun h => ⟨h, mem_iInter.mpr fun n => hx n h⟩⟩
    by_contra hpos
    have hGpos : 0 < volume G := pos_iff_ne_zero.mpr ((measure_congr heq).trans_ne hpos)
    obtain ⟨n, v, hv, u, hu, hdiff⟩ := (hd.eventually
      (Measure.sub_mem_nhds_zero_of_addHaar_pos volume G hG hGpos)).exists
    have hu' : d n+u ∉ level q := mem_iInter.mp hu.2 n
    exact hu' ((show d n+u = v by linarith [hdiff]).symm ▸ hv.1)
  have ha (q : ℚ) : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ level q :=
    (measure_eq_zero_iff_ae_notMem).mp (hnull q)
  filter_upwards [ae_all_iff.mpr ha] with x hx hmem hother
  by_contra! hlarge
  obtain ⟨q, hlo, hhi⟩ := exists_rat_btwn (show 1-w (2*x-t) < w x by linarith)
  exact hx q ⟨hmem, hother, hhi, by linarith⟩

abbrev RankSection := Bool → ProbabilityTheory.Kernel ℝ ℝ

namespace RankSection

def weight (profile : RankSection) (colour : Bool) (point : ℝ) : ℝ :=
  (profile colour point univ).toReal

def HasComplementaryWeights (profile : RankSection) : Prop :=
  ∀ᵐ point ∂volume.restrict (Ioi (0 : ℝ)),
    profile false point univ + profile true point univ = 1

def HasReflectionInequality (profile : RankSection) : Prop :=
  ∀ (colour : Bool) (value : ℝ), ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
    0 < pair.1 → 0 < pair.2 → 0 < 2 * pair.1 - pair.2 →
      profile colour pair.1 {value}ᶜ = 0 → profile colour pair.2 {value}ᶜ = 0 →
      profile colour (2 * pair.1 - pair.2) {value}ᶜ ≠ 0 →
      profile colour pair.1 univ + profile colour pair.2 univ ≤ 1

def IsConstantRankOn (profile : RankSection) (colour : Bool) (band : Set ℝ) : Prop :=
  ∃ value : ℝ, ∀ᵐ point ∂volume.restrict band, profile colour point {value}ᶜ = 0

def HasStrictReflectionInequality (profile : RankSection) : Prop :=
  ∀ (colour : Bool) (value : ℝ), ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
    0 < pair.1 → 0 < pair.2 → 0 < 2 * pair.1 - pair.2 →
      profile colour pair.1 {value}ᶜ = 0 → profile colour pair.2 {value}ᶜ = 0 →
      profile colour (2 * pair.1 - pair.2) {value}ᶜ ≠ 0 →
      profile colour pair.1 univ ∈ Ioo 0 1 → profile colour pair.2 univ ∈ Ioo 0 1 →
      profile colour pair.1 univ + profile colour pair.2 univ < 1

private abbrev plane : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

private theorem reflection_pair_qmp :
    QuasiMeasurePreserving (fun p : ℝ × ℝ => (p.2, 2*p.2-p.1)) plane plane := by
  let a := LinearMap.fst ℝ ℝ ℝ
  let b := LinearMap.snd ℝ ℝ ℝ
  let f := b.prod ((2:ℝ) • b - a)
  have he (p : ℝ × ℝ) : f p = (p.2, 2*p.2-p.1) := rfl
  suffices f.det ≠ 0 from (Measure.LinearMap.quasiMeasurePreserving plane f this).congr
    (Eventually.of_forall he)
  intro hzero
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mp hzero
  apply LinearMap.ker_eq_bot.mpr
  intro p q heq
  rw [he, he, Prod.mk.injEq] at heq
  exact Prod.ext (by linarith [heq.1, heq.2]) heq.1

private theorem ae_mass_le_one {p : RankSection} (hp : HasComplementaryWeights p) (c : Bool) :
    ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → p c x univ ≤ 1 := by
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hp] with x hx hpos
  have he := hx hpos
  rw [← he]
  cases c
  · exact le_self_add
  · exact le_add_self

/-- For almost every anchor carrying a different rank, both comparisons hold along its fibre. -/
private theorem ae_anchor {p : RankSection} (hp : HasComplementaryWeights p)
    (hr : HasReflectionInequality p) (hs : HasStrictReflectionInequality p)
    (c : Bool) {v a b : ℝ} (ha : 0 < a)
    (hv : ∀ᵐ x ∂volume.restrict (Ioo a b), p c x {v}ᶜ = 0) :
    ∀ᵐ z ∂(volume : Measure ℝ), 0 < z → p c z {v}ᶜ ≠ 0 →
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo a b → 2*x-z ∈ Ioo a b →
        weight p c x + weight p c (2*x-z) ≤ 1 ∧
        ¬ (weight p c x = 1/2 ∧ weight p c (2*x-z) = 1/2) := by
  have hconst := (ae_restrict_iff' measurableSet_Ioo).mp hv
  have hmass := ae_mass_le_one hp c
  let test (z x : ℝ) := 0 < z → p c z {v}ᶜ ≠ 0 → x ∈ Ioo a b → 2*x-z ∈ Ioo a b →
    weight p c x + weight p c (2*x-z) ≤ 1 ∧
    ¬ (weight p c x = 1/2 ∧ weight p c (2*x-z) = 1/2)
  have pair : ∀ᵐ q ∂plane, (q.1 ∈ Ioo a b ∧ q.2 ∈ Ioo a b) →
      0 < 2*q.1-q.2 → p c (2*q.1-q.2) {v}ᶜ ≠ 0 →
      weight p c q.1 + weight p c q.2 ≤ 1 ∧
      ¬ (weight p c q.1 = 1/2 ∧ weight p c q.2 = 1/2) := by
    filter_upwards [hr c v, hs c v, (Measure.quasiMeasurePreserving_fst (ν := volume)).ae hconst,
      (Measure.quasiMeasurePreserving_snd (μ := volume)).ae hconst,
      (Measure.quasiMeasurePreserving_fst (ν := volume)).ae hmass,
      (Measure.quasiMeasurePreserving_snd (μ := volume)).ae hmass] with q h h' hf hl hmf hml hI hz hd
    have h₁ := ha.trans hI.1.1
    have h₂ := ha.trans hI.2.1
    have h₃ := hf hI.1
    have h₄ := hl hI.2
    have m₁ : p c q.1 univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hmf h₁)
    have m₂ : p c q.2 univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hml h₂)
    have hle := h h₁ h₂ hz h₃ h₄ hd
    have hsum := ENNReal.toReal_mono ENNReal.one_ne_top hle
    rw [ENNReal.toReal_add m₁ m₂, ENNReal.toReal_one] at hsum
    refine ⟨hsum, ?_⟩
    intro ⟨ha1, ha2⟩
    change (p c q.1 univ).toReal = 1/2 at ha1
    change (p c q.2 univ).toReal = 1/2 at ha2
    have hhalf {r : ℝ≥0∞} (hm : r ≠ ⊤) (he : r.toReal = 1/2) : r ∈ Ioo 0 1 := by
      constructor
      · contrapose! he
        simp [nonpos_iff_eq_zero.mp he]
      · apply (ENNReal.toReal_lt_toReal hm ENNReal.one_ne_top).mp
        rw [he, ENNReal.toReal_one]
        norm_num
    have hslt := h' h₁ h₂ hz h₃ h₄ hd (hhalf m₁ ha1) (hhalf m₂ ha2)
    have hlt := (ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.mpr ⟨m₁,m₂⟩)
      ENNReal.one_ne_top).mpr hslt
    rw [ENNReal.toReal_add m₁ m₂, ENNReal.toReal_one, ha1, ha2] at hlt
    linarith
  have hplane : ∀ᵐ q ∂plane, test q.1 q.2 := by
    filter_upwards [reflection_pair_qmp.ae pair] with q hq hz hdiff hx hy
    simp only [show 2*q.2 - (2*q.2-q.1) = q.1 by ring] at hq
    exact hq ⟨hx, hy⟩ hz hdiff
  filter_upwards [Measure.ae_ae_of_ae_prod (p := fun q : ℝ × ℝ => test q.1 q.2) hplane]
    with z hz hpos hdiff
  exact hz.mono fun x hx => hx hpos hdiff

private theorem frequently_different_rank_at_boundary {p : RankSection} {c : Bool} {a b v : ℝ}
    (ha : 0 < a) (hv : ∀ᵐ x ∂volume.restrict (Ioo a b), p c x {v}ᶜ = 0)
    (hmax : ∀ l r, 0 < l → l ≤ a → b ≤ r → IsConstantRankOn p c (Ioo l r) →
      l = a ∧ r = b) {t : ℝ} (ht : t = a ∨ t = b) {r : ℝ} (hr : 0 < r) :
    ∃ᶠ z in ae (volume : Measure ℝ), 0 < z ∧ |z-t| < r ∧ p c z {v}ᶜ ≠ 0 := by
  by_contra hn
  have hlocal := not_frequently.mp hn
  have hinside := (ae_restrict_iff' measurableSet_Ioo).mp hv
  rcases ht with rfl | rfl
  · let l := max (t/2) (t-r/2)
    have hl : l < t := max_lt (by linarith) (by linarith)
    have hlpos : 0 < l := lt_of_lt_of_le (by linarith : 0 < t/2) (le_max_left _ _)
    have hlr : t-r/2 ≤ l := le_max_right _ _
    apply hl.ne
    apply (hmax l b hlpos hl.le le_rfl ?_).1
    refine ⟨v, (ae_restrict_iff' measurableSet_Ioo).mpr ?_⟩
    filter_upwards [hlocal, hinside] with x hx hconst hI
    by_cases hin : t < x
    · exact hconst ⟨hin, hI.2⟩
    · by_contra hd
      exact hx ⟨hlpos.trans hI.1, abs_lt.mpr ⟨by linarith [hI.1], by linarith⟩, hd⟩
  · let R := t+r/2
    have hR : t < R := by dsimp [R]; linarith
    apply hR.ne'
    apply (hmax a R ha le_rfl hR.le ?_).2
    refine ⟨v, (ae_restrict_iff' measurableSet_Ioo).mpr ?_⟩
    filter_upwards [hlocal, hinside] with x hx hconst hI
    by_cases hin : x < t
    · exact hconst ⟨hI.1, hin⟩
    · by_contra hd
      have hxR : x < t+r/2 := hI.2
      exact hx ⟨ha.trans hI.1, abs_lt.mpr ⟨by linarith, by linarith⟩, hd⟩

/-- The logarithmic mass on a bounded maximal common-rank interval is strictly below half of
the interval's logarithmic mass. -/
theorem integral_weight_sub_half_div_neg_of_maximal_constantRankOn
    {profile : RankSection} (hweights : profile.HasComplementaryWeights)
    (hreflection : profile.HasReflectionInequality)
    (hstrict : profile.HasStrictReflectionInequality) (colour : Bool)
    {lower upper : ℝ} (hlower : 0 < lower) (hinterval : lower < upper)
    (hconstant : profile.IsConstantRankOn colour (Ioo lower upper))
    (hmaximal : ∀ left right, 0 < left → left ≤ lower → upper ≤ right →
      profile.IsConstantRankOn colour (Ioo left right) → left = lower ∧ right = upper) :
    (∫ point in Ioo lower upper, (profile.weight colour point - 1/2) / point) < 0 := by
  obtain ⟨v, hv⟩ := hconstant
  let w := profile.weight colour
  have hw : Measurable w := ENNReal.measurable_toReal.comp ((profile colour).measurable_coe .univ)
  have witnesses (t : ℝ) (ht : t = lower ∨ t = upper) (r : ℝ) (hr : 0 < r) :
      ∃ z : ℝ, |z-t| < r ∧ ∀ᵐ x ∂(volume : Measure ℝ),
        x ∈ Ioo lower upper → 2*x-z ∈ Ioo lower upper → w x + w (2*x-z) ≤ 1 ∧
        ¬ (w x = 1/2 ∧ w (2*x-z) = 1/2) := by
    obtain ⟨z, ⟨hzpos, hzdist, hdiff⟩, hz⟩ :=
      ((frequently_different_rank_at_boundary hlower hv hmaximal ht hr).and_eventually
        (ae_anchor hweights hreflection hstrict colour hlower hv)).exists
    exact ⟨z, hzdist, hz hzpos hdiff⟩
  have endpt (t : ℝ) (ht : t = lower ∨ t = upper) :
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo lower upper → 2*x-t ∈ Ioo lower upper →
        w x + w (2*x-t) ≤ 1 := by
    choose z hz hc using fun n : ℕ => witnesses t ht (1/(n+1:ℝ)) (by positivity)
    apply ae_reflection_le_of_tendsto hw (z := z)
    · apply tendsto_iff_dist_tendsto_zero.mpr
      apply squeeze_zero (fun n => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [Real.dist_eq] using (hz n).le
    · intro n
      filter_upwards [hc n] with x hx hmem hother
      exact (hx hmem hother).1
  let f (x : ℝ) := w x-1/2
  have hfm : Measurable f := hw.sub_const _
  have hb : ∀ᵐ x ∂volume.restrict (Ioo lower upper), |f x| ≤ 1 := by
    filter_upwards [ae_restrict_of_ae (ae_mass_le_one hweights colour),
      ae_restrict_mem measurableSet_Ioo] with x hx hI
    have hle := ENNReal.toReal_mono ENNReal.one_ne_top (hx (hlower.trans hI.1))
    rw [ENNReal.toReal_one] at hle
    have hpos := ENNReal.toReal_nonneg (a := profile colour x univ)
    change |(profile colour x univ).toReal - 1/2| ≤ 1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdouble : ∀ᵐ x ∂volume.restrict (Ioo lower upper),
      f x + f (Submission.Lib.LogMean.intervalDouble lower upper x) ≤ 0 := by
    filter_upwards [ae_restrict_of_ae (endpt lower (.inl rfl)),
      ae_restrict_of_ae (endpt upper (.inr rfl)), ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne ((lower+upper)/2))]
      with x hl hr hI hne
    delta Submission.Lib.LogMean.intervalDouble
    split_ifs with hleft
    · have he := hl hI ⟨by linarith [hI.1], by linarith⟩
      dsimp only [f]
      linarith
    · have he := hr hI ⟨by contrapose! hne; linarith, by linarith [hI.2]⟩
      dsimp only [f]
      linarith
  obtain ⟨hle, heq⟩ := Submission.Lib.LogMean.integral_div_nonpos_of_ae_add_comp_intervalDouble_nonpos
    hlower hinterval hfm hb hdouble
  apply lt_of_le_of_ne hle
  intro hzero
  have he := (ae_restrict_iff' measurableSet_Ioo).mp (heq hzero)
  have hhalf : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo lower upper → w x = 1/2 := by
    filter_upwards [he] with x hx hI
    have h : w x-1/2 = 0 := hx hI
    linarith
  obtain ⟨z, hz, hall⟩ := witnesses upper (.inr rfl) ((upper-lower)/8) (by linarith)
  have hmap : QuasiMeasurePreserving (fun x : ℝ => 2*x-z) volume volume :=
    (measurePreserving_sub_right (volume : Measure ℝ) z).quasiMeasurePreserving.comp
      ((volume : Measure ℝ).quasiMeasurePreserving_smul (by norm_num : (2:ℝ) ≠ 0))
  let J := Ioo ((3*lower+5*upper)/8) ((lower+3*upper)/4)
  have hJ : volume J ≠ 0 := (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (by linarith))).ne'
  let : NeBot (ae (volume.restrict J)) := ae_restrict_neBot.mpr hJ
  obtain ⟨x, hx, hboth⟩ := ((ae_restrict_mem (μ := (volume : Measure ℝ)) (s := J) measurableSet_Ioo).and
    (ae_restrict_of_ae (hall.and (hhalf.and (hmap.ae hhalf))))).exists
  obtain ⟨hcomp, hfirst, hlast⟩ := hboth
  have hz' := abs_lt.mp hz
  have hx₁ : (3*lower+5*upper)/8 < x := hx.1
  have hx₂ : x < (lower+3*upper)/4 := hx.2
  have hxI : x ∈ Ioo lower upper := ⟨by linarith, by linarith⟩
  have hother : 2*x-z ∈ Ioo lower upper := ⟨by linarith [hz'.2], by linarith [hz'.1]⟩
  exact (hcomp hxI hother).2 ⟨hfirst hxI, hlast hother⟩

end RankSection
end
end Submission.Lib.RankComponents
