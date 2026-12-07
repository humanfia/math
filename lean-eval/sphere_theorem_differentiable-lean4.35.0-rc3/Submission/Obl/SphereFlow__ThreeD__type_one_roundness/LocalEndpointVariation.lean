import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.EndpointEnergyVariation

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace CoordinateVariation
open Set Filter
open scoped Topology ContDiff
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform chart containment needs continuity only on the closed time interval.
The subtype formulation avoids assumptions on the curve outside that interval. -/
theorem variation_stays_in_open_set_on_interval
    {z : ℝ → ℝ → F} {U : Set F} {a b : ℝ} (hU : IsOpen U)
    (hz : ∀ t : Icc a b, ContinuousAt (fun p : ℝ × Icc a b => z p.1 p.2) (0, t))
    (hbase : ∀ t ∈ Icc a b, z 0 t ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (-δ) δ, ∀ t ∈ Icc a b, z u t ∈ U := by
  letI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Icc a b))
  have he : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ t : Icc a b, z u t ∈ U := by
    have h := (isCompact_univ : IsCompact (univ : Set (Icc a b))).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun u (t : Icc a b) => z u t ∈ U)
      (fun t _ => (hz t).tendsto.eventually (hU.mem_nhds (hbase t t.property)))
    simpa only [mem_univ, forall_const] using h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r / 2, by positivity, ?_⟩
  intro u hu t ht
  have hm : u ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    have : |u| ≤ r / 2 := abs_le.mpr hu
    linarith
  exact hball hm ⟨t, ht⟩

/-- A C² germ with zero value and first derivative supplies a right endpoint
correction on some uniform variation interval. All four central jets agree
with the prescribed position, velocity and variation field. -/
theorem exists_endpoint_energy_variation
    {U : Set F} (hU : IsOpen U) {a b : ℝ} (hab : a < b)
    {y T J W β : ℝ → F}
    (hy : ContDiffOn ℝ 1 y (Icc a b)) (hJ : ContDiffOn ℝ 1 J (Icc a b))
    (hT : ContinuousOn T (Icc a b)) (hW : ContinuousOn W (Icc a b))
    (hy' : ∀ t ∈ Icc a b, HasDerivWithinAt y (T t) (Icc a b) t)
    (hJ' : ∀ t ∈ Icc a b, HasDerivWithinAt J (W t) (Icc a b) t)
    (hyU : ∀ t ∈ Icc a b, y t ∈ U)
    (hβ : ContDiffAt ℝ 2 β 0) (hβ0 : β 0 = 0) (hβd : deriv β 0 = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ V : EnergyVariation U a b δ,
      V.p = endpointVariation a b y J (fun _ => 0) β ∧
      V.p 0 = y ∧ V.q 0 = T ∧ V.v 0 = J ∧ V.w 0 = W ∧
      V.A 0 = (fun s => ((s - a) / (b - a)) • deriv (deriv β) 0) ∧
      V.A 0 a = 0 ∧ V.A 0 b = deriv (deriv β) 0 := by
  have hyc : Continuous (fun t : Icc a b => y t) :=
    continuousOn_iff_continuous_domRestrict.mp hy.continuousOn
  have hJc : Continuous (fun t : Icc a b => J t) :=
    continuousOn_iff_continuous_domRestrict.mp hJ.continuousOn
  have hz (t : Icc a b) : ContinuousAt
      (fun p : ℝ × Icc a b => endpointVariation a b y J (fun _ => 0) β p.1 p.2) (0, t) := by
    simp only [endpointVariation, smul_zero, add_zero]
    have h1 : ContinuousAt (fun p : ℝ × Icc a b => y p.2) (0, t) :=
      (hyc.comp continuous_snd).continuousAt
    have h2 : ContinuousAt (fun p : ℝ × Icc a b => J p.2) (0, t) :=
      (hJc.comp continuous_snd).continuousAt
    have h3 : ContinuousAt (fun p : ℝ × Icc a b => (p.2.val - a) / (b - a)) (0, t) := by fun_prop
    have h4 : ContinuousAt (fun p : ℝ × Icc a b => β p.1) (0, t) :=
      hβ.continuousAt.comp (x := (0, t)) continuous_fst.continuousAt
    exact (h1.add (continuous_fst.continuousAt.smul h2)).add (h3.smul h4)
  obtain ⟨ε, hε, hεmem⟩ := variation_stays_in_open_set_on_interval hU hz
    (fun t ht => by simpa [endpointVariation, hβ0] using hyU t ht)
  obtain ⟨r, hr, hrβ⟩ := Metric.mem_nhds_iff.mp (hβ.eventually (by decide))
  let δ : ℝ := min ε (r / 2)
  have hδ : 0 < δ := lt_min hε (by positivity)
  have hδβ : ∀ u ∈ Icc (-δ) δ, ContDiffAt ℝ 2 β u := by
    intro u hu
    apply hrβ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    have hbound : |u| ≤ δ := abs_le.mpr hu
    have : δ ≤ r / 2 := min_le_right _ _
    linarith
  have hcontβ : ContinuousOn β (Icc (-δ) δ) :=
    fun u hu => (hδβ u hu).continuousAt.continuousWithinAt
  have hcontβ' : ContinuousOn (deriv β) (Icc (-δ) δ) :=
    fun u hu => ((hδβ u hu).derivWithin (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have hcontβ'' : ContinuousOn (deriv (deriv β)) (Icc (-δ) δ) :=
    fun u hu => (((hδβ u hu).derivWithin (m := 1) (by norm_num)).derivWithin
      (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  let V : EnergyVariation U a b δ := endpointEnergyVariation
    (A := fun _ => 0) (A' := fun _ => 0) (A'' := fun _ => 0)
    (B := β) (B' := deriv β) (B'' := deriv (deriv β))
    hy hJ hT hW hy' hJ' continuousOn_const continuousOn_const continuousOn_const
    hcontβ hcontβ' hcontβ''
    (fun u _ => hasDerivAt_const u 0) (fun u _ => hasDerivAt_const u 0)
    (fun u hu => ((hδβ u (Ioo_subset_Icc_self hu)).differentiableAt (by decide)).hasDerivAt)
    (fun u hu => (((hδβ u (Ioo_subset_Icc_self hu)).derivWithin (m := 1)
      (by norm_num)).differentiableAt (by decide)).hasDerivAt)
    (fun u hu t ht => hεmem u
      ⟨(neg_le_neg (min_le_left _ _)).trans hu.1, hu.2.trans (min_le_left _ _)⟩ t ht)
  refine ⟨δ, hδ, V, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext s
    simp [V, endpointEnergyVariation, endpointVariation, hβ0]
  · funext s
    simp [V, endpointEnergyVariation, endpointVelocity, hβ0]
  · funext s
    simp [V, endpointEnergyVariation, hβd]
  · funext s
    simp [V, endpointEnergyVariation, hβd]
  · funext s
    simp [V, endpointEnergyVariation]
  · simp [V, endpointEnergyVariation]
  · simp [V, endpointEnergyVariation, (sub_pos.mpr hab).ne']

end CoordinateVariation
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
