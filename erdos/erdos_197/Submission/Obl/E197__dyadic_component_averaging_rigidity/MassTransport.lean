import Mathlib

/-!
The dyadic mass transport identity used to pass from logarithmic means on components to
the invariant mean on a fundamental band. The measure on pairs comprises the joint law
of an initial and a terminal real coordinate, after averaging over the stationary states.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Submission.Obl.E197__dyadic_component_averaging_rigidity

private noncomputable def dyadicBand (n : ℤ) := Ioc ((2:ℝ)^n) ((2:ℝ)^(n+1))

private theorem iUnion_dyadicBand : ⋃ n, dyadicBand n = Ioi (0:ℝ) := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact lt_trans (by positivity : (0:ℝ) < 2^n) hn.1
  · intro hx
    have hx' : 0 < x := hx
    let r := Real.logb 2 x
    let k := ⌈r⌉
    apply mem_iUnion.mpr
    refine ⟨k-1, ?_, ?_⟩
    · rw [← Real.rpow_intCast]
      apply (Real.lt_logb_iff_rpow_lt (by norm_num) hx').mp
      change ((⌈r⌉-1 : ℤ):ℝ) < r
      push_cast
      linarith [Int.ceil_lt_add_one r]
    · rw [sub_add_cancel, ← Real.rpow_intCast]
      exact (Real.logb_le_iff_le_rpow (by norm_num) hx').mp (Int.le_ceil r)

private theorem disjoint_dyadicBand : Pairwise (fun i j => Disjoint (dyadicBand i) (dyadicBand j)) := by
  have hd {i j : ℤ} (hij : i < j) : Disjoint (dyadicBand i) (dyadicBand j) := by
    apply disjoint_left.mpr
    intro x hi hj
    have hpow : (2:ℝ)^(i+1) ≤ (2:ℝ)^j :=
      (zpow_right_mono₀ (by norm_num : (1:ℝ) ≤ 2)) (by omega)
    exact hj.1.not_ge (hi.2.trans hpow)
  intro i j hne
  rcases hne.lt_or_gt with h | h
  exacts [hd h, (hd h).symm]

/-- Any measure on real pairs invariant under simultaneous doubling sends as much mass
from the fundamental dyadic interval into the positive axis as it sends in the reverse
direction. No integrability or finiteness assumption on the transport is needed. -/
theorem dyadic_mass_transport (μ : Measure (ℝ × ℝ))
    (hμ : MeasurePreserving (fun q : ℝ × ℝ => (2*q.1, 2*q.2)) μ μ) :
    μ (Ioc (1:ℝ) 2 ×ˢ Ioi (0:ℝ)) = μ (Ioi (0:ℝ) ×ˢ Ioc (1:ℝ) 2) := by
  let cell (i j : ℤ) := μ (dyadicBand i ×ˢ dyadicBand j)
  have hin (i : ℤ) (x : ℝ) : 2*x ∈ dyadicBand (i+1) ↔ x ∈ dyadicBand i := by
    change (2:ℝ)^(i+1) < 2*x ∧ 2*x ≤ (2:ℝ)^((i+1)+1) ↔
      (2:ℝ)^i < x ∧ x ≤ (2:ℝ)^(i+1)
    rw [zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0) (i+1),
      zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0) i]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have carry (i j : ℤ) : cell i j = cell (i+1) (j+1) := by
    have he : (fun q : ℝ × ℝ => (2*q.1, 2*q.2)) ⁻¹' (dyadicBand (i+1) ×ˢ dyadicBand (j+1)) =
        dyadicBand i ×ˢ dyadicBand j := by
      ext q
      exact and_congr (hin i q.1) (hin j q.2)
    have h := hμ.measure_preimage (s := dyadicBand (i+1) ×ˢ dyadicBand (j+1))
      ((measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet)
    rwa [he] at h
  have shift (i j k : ℤ) : cell i j = cell (i+k) (j+k) := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => simpa only [← add_assoc] using ih.trans (carry (i+n) (j+n))
    | pred n ih =>
      have h := (carry (i+(-(n:ℤ)-1)) (j+(-(n:ℤ)-1))).symm
      simp only [show ∀ z : ℤ, z+(-(n:ℤ)-1)+1 = z+(-(n:ℤ)) by intro z; omega] at h
      exact ih.trans h
  have hrow (k : ℤ) : cell 0 k = cell (-k) 0 := by simpa using shift 0 k (-k)
  have hs (k : ℤ) : MeasurableSet (dyadicBand k) := measurableSet_Ioc
  have h₀ : dyadicBand 0 = Ioc (1:ℝ) 2 := by norm_num [dyadicBand]
  rw [← h₀, ← iUnion_dyadicBand, prod_iUnion, iUnion_prod_const]
  rw [measure_iUnion (fun i j hij => disjoint_prod.mpr (.inr (disjoint_dyadicBand hij)))
    (fun i => (hs 0).prod (hs i)),
    measure_iUnion (fun i j hij => disjoint_prod.mpr (.inl (disjoint_dyadicBand hij)))
    (fun i => (hs i).prod (hs 0))]
  exact (tsum_congr hrow).trans ((Equiv.neg ℤ).tsum_eq fun k => cell k 0)

/-- Logarithmic measure on the positive real axis. The positive part in `ofReal` makes
the density vanish on the nonpositive half-line. -/
noncomputable def logarithmicVolume : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal x⁻¹)

private local instance : SigmaFinite logarithmicVolume := by
  unfold logarithmicVolume
  infer_instance

theorem logarithmicVolume_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    logarithmicVolume (Ioc a b) = ENNReal.ofReal (Real.log (b/a)) := by
  have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Icc a b) :=
    continuousOn_inv₀.mono fun x hx => (ha.trans_le hx.1).ne'
  have hni : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 ≤ x⁻¹ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => inv_nonneg.mpr (ha.trans hx.1).le
  rw [logarithmicVolume, withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hni,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

theorem setIntegral_logarithmicVolume_eq_div {s : Set ℝ} (hs : MeasurableSet s)
    (hpos : s ⊆ Ioi 0) (f : ℝ → ℝ) :
    (∫ x in s, f x ∂logarithmicVolume) = ∫ x in s, f x / x := by
  rw [logarithmicVolume, restrict_withDensity hs, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (hpos hx).le), smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem measurePreserving_double_logarithmicVolume :
    MeasurePreserving (fun x : ℝ => 2*x) logarithmicVolume logarithmicVolume := by
  let d (x : ℝ) := ENNReal.ofReal x⁻¹
  have hd : Measurable d := by unfold d; fun_prop
  have hT : Measurable (fun x : ℝ => 2*x) := by fun_prop
  have he (x : ℝ) : (2:ℝ≥0∞) * d (2*x) = d x := by
    change 2 * ENNReal.ofReal (2*x)⁻¹ = ENNReal.ofReal x⁻¹
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [mul_inv_rev]
    ring
  have hbase : (2:ℝ≥0∞) • Measure.map (fun x : ℝ => 2*x) volume = volume := by
    simpa using Real.smul_map_volume_mul_left (by norm_num : (2:ℝ) ≠ 0)
  refine ⟨hT, ?_⟩
  ext1 s hs
  rw [Measure.map_apply hT hs]
  change (volume.withDensity d) ((fun x : ℝ => 2*x) ⁻¹' s) = (volume.withDensity d) s
  rw [withDensity_apply _ (hT hs), withDensity_apply _ hs]
  calc
    _ = ∫⁻ x in (fun x : ℝ => 2*x) ⁻¹' s, (2:ℝ≥0∞) * d (2*x) := by simp_rw [he]
    _ = 2 * ∫⁻ y in s, d y ∂Measure.map (fun x : ℝ => 2*x) volume := by
      rw [setLIntegral_map hs hd hT]
      exact lintegral_const_mul 2 (hd.comp hT)
    _ = ∫⁻ y in s, d y ∂(2:ℝ≥0∞) • Measure.map (fun x : ℝ => 2*x) volume := by
      rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    _ = _ := by rw [hbase]

private theorem preserving_weighted {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ) {g : X → ℝ≥0∞}
    (hg : Measurable g) (hinv : (fun x => g (T x)) =ᵐ[μ] g) :
    MeasurePreserving T (μ.withDensity g) (μ.withDensity g) := by
  refine ⟨hT.measurable, ?_⟩
  ext1 s hs
  rw [Measure.map_apply hT.measurable hs, withDensity_apply _ (hT.measurable hs), withDensity_apply _ hs]
  calc
    _ = ∫⁻ x in T ⁻¹' s, g (T x) ∂μ := lintegral_congr_ae (ae_restrict_of_ae hinv.symm)
    _ = ∫⁻ x in s, g x ∂Measure.map T μ := (setLIntegral_map hs hg hT.measurable).symm
    _ = _ := by rw [hT.map_eq]

private theorem lintegral_mass_transport_of_pair_balance {State : Type*} [MeasurableSpace State]
    (D : ℝ → ℝ) (hD : MeasurePreserving D logarithmicVolume logarithmicVolume)
    (hbalance : ∀ μ : Measure (ℝ × ℝ), MeasurePreserving (Prod.map D D) μ μ →
      μ (Ioc (1:ℝ) 2 ×ˢ Ioi (0:ℝ)) = μ (Ioi (0:ℝ) ×ˢ Ioc (1:ℝ) 2))
    (law : Measure State) [SFinite law] {step : State → State}
    (hstep : MeasurePreserving step law law) {density : State × ℝ × ℝ → ℝ≥0∞}
    (hdensity : Measurable density)
    (hequiv : ∀ᵐ q ∂law.prod (logarithmicVolume.prod logarithmicVolume),
      density (step q.1, D q.2.1, D q.2.2) = density q) :
    (∫⁻ p, ∫⁻ x in Ioc (1:ℝ) 2, ∫⁻ y in Ioi (0:ℝ), density (p,x,y)
      ∂logarithmicVolume ∂logarithmicVolume ∂law) =
    ∫⁻ p, ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioc (1:ℝ) 2, density (p,x,y)
      ∂logarithmicVolume ∂logarithmicVolume ∂law := by
  let T := Prod.map step (Prod.map D D)
  let base := law.prod (logarithmicVolume.prod logarithmicVolume)
  let W := base.withDensity density
  have hT : MeasurePreserving T base base := hstep.prod (hD.prod hD)
  have hW : MeasurePreserving T W W := preserving_weighted hT hdensity hequiv
  let M := W.map Prod.snd
  have hpair : MeasurePreserving (Prod.map D D) M M := by
    have hmeas : Measurable (Prod.map D D) := hD.measurable.prodMap hD.measurable
    refine ⟨hmeas, ?_⟩
    change Measure.map (Prod.map D D) (Measure.map Prod.snd W) = Measure.map Prod.snd W
    rw [Measure.map_map hmeas measurable_snd]
    calc
      _ = Measure.map (Prod.snd ∘ T) W := rfl
      _ = Measure.map Prod.snd (Measure.map T W) := (Measure.map_map measurable_snd hW.measurable).symm
      _ = _ := by rw [hW.map_eq]
  have cell {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      M (s ×ˢ t) = ∫⁻ p, ∫⁻ x in s, ∫⁻ y in t, density (p,x,y)
        ∂logarithmicVolume ∂logarithmicVolume ∂law := by
    rw [show M = W.map Prod.snd from rfl, Measure.map_apply measurable_snd (hs.prod ht)]
    change base.withDensity density (Prod.snd ⁻¹' (s ×ˢ t)) = _
    rw [withDensity_apply _ (measurable_snd (hs.prod ht))]
    have he : (Prod.snd : State × ℝ × ℝ → ℝ × ℝ) ⁻¹' (s ×ˢ t) = univ ×ˢ (s ×ˢ t) := by
      ext q
      simp
    rw [he]
    change ∫⁻ q in univ ×ˢ (s ×ˢ t), density q ∂law.prod (logarithmicVolume.prod logarithmicVolume) = _
    rw [setLIntegral_prod _ hdensity.aemeasurable, Measure.restrict_univ]
    apply lintegral_congr
    intro p
    exact setLIntegral_prod _ (hdensity.comp measurable_prodMk_left).aemeasurable
  exact (cell measurableSet_Ioc measurableSet_Ioi).symm.trans
    ((hbalance M hpair).trans (cell measurableSet_Ioi measurableSet_Ioc))

/-- A stationary state and a dilation-equivariant density define a balanced transport
between the fundamental interval and the whole positive axis, with logarithmic measure
on both real coordinates. -/
theorem lintegral_dyadic_mass_transport {State : Type*} [MeasurableSpace State]
    (law : Measure State) [SFinite law] {step : State → State}
    (hstep : MeasurePreserving step law law) {density : State × ℝ × ℝ → ℝ≥0∞}
    (hdensity : Measurable density)
    (hequiv : ∀ᵐ q ∂law.prod (logarithmicVolume.prod logarithmicVolume),
      density (step q.1, 2*q.2.1, 2*q.2.2) = density q) :
    (∫⁻ p, ∫⁻ x in Ioc (1:ℝ) 2, ∫⁻ y in Ioi (0:ℝ), density (p,x,y)
      ∂logarithmicVolume ∂logarithmicVolume ∂law) =
    ∫⁻ p, ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioc (1:ℝ) 2, density (p,x,y)
      ∂logarithmicVolume ∂logarithmicVolume ∂law :=
  lintegral_mass_transport_of_pair_balance _ measurePreserving_double_logarithmicVolume
    dyadic_mass_transport law hstep hdensity hequiv

/-- The same balance law for a state transition that acts by halving the real coordinates. -/
theorem lintegral_dyadic_mass_transport_halving {State : Type*} [MeasurableSpace State]
    (law : Measure State) [SFinite law] {step : State → State}
    (hstep : MeasurePreserving step law law) {density : State × ℝ × ℝ → ℝ≥0∞}
    (hdensity : Measurable density)
    (hequiv : ∀ᵐ q ∂law.prod (logarithmicVolume.prod logarithmicVolume),
      density (step q.1, q.2.1/2, q.2.2/2) = density q) :
    (∫⁻ p, ∫⁻ x in Ioc (1:ℝ) 2, ∫⁻ y in Ioi (0:ℝ), density (p,x,y)
      ∂logarithmicVolume ∂logarithmicVolume ∂law) =
    ∫⁻ p, ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioc (1:ℝ) 2, density (p,x,y)
      ∂logarithmicVolume ∂logarithmicVolume ∂law := by
  let d := (Homeomorph.mulLeft₀ (2:ℝ) (by norm_num)).toMeasurableEquiv
  have hhalf : MeasurePreserving d.symm logarithmicVolume logarithmicVolume :=
    measurePreserving_double_logarithmicVolume.symm d
  have hinv (x : ℝ) : d.symm x = x/2 := by change (2:ℝ)⁻¹ * x = _; ring
  refine lintegral_mass_transport_of_pair_balance d.symm hhalf ?_ law hstep hdensity ?_
  · intro μ hμ
    exact dyadic_mass_transport μ (hμ.symm (d.symm.prodCongr d.symm))
  · simpa only [hinv] using hequiv

end Submission.Obl.E197__dyadic_component_averaging_rigidity
