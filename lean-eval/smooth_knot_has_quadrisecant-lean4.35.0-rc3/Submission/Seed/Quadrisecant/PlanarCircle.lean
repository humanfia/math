import Mathlib
import ChallengeDeps

/-!
# Planar circle data, circles in a C¹ disk, C¹ gluing (B2f/B2g toolkit)

Ported from our team's earlier recursive run (Humanifa gap26 recursive, 2026-09-27, workspace
`smooth_knot_has_quadrisecant`, `Submission.lean` at commit `4ffad00`; Lean v4.34) to the pins
(Lean v4.35.0-rc3, Mathlib 5e0c4e5). Proved nodes of the run's `c1_path_of_embedded_disk`
subtree (integrated commits): `planar_circle_c1_data` (7881063) with `pcc1_circle_calculus`,
`pcc1_circle_periodic_inj_on`, `pcc1_unit_pair_estimates`; `positive_radius_disk_slice_c1`
(d98194f) with `disk_slice_scaled_circle_data`, `disk_slice_open_c1_curve_composition`;
`disk_circle_fields_continuous_on` (124fe6a); `nsc1_controlled_derivative_ball` (bdb0dde),
`nsc1_radial_affine_remainder` (535c33d); and `qsc_attach_c1_open_gluing` (ce1a135).
Statements and proofs unchanged except for the namespace.

Use in the package route (B2f/B2g): if the bottom-end curve (smoothed triangle, a planar convex
curve) is the boundary `F (cos t, sin t)` of a C¹ embedded disk `F` (e.g. the cone over an
interior point), the circles `F (ρ • (cos t, sin t))`, `0 < ρ ≤ 1`, form a C¹ family of regular
periodic embeddings (`positive_radius_disk_slice_c1`, `disk_circle_fields_continuous_on`); near
`ρ = 0` they are `C¹`-close to the affine ellipse `F 0 + ρ • DF(0) (cos t, sin t)`
(`nsc1_*`), which the `Frames` normalisation turns into `standardCircle`.
-/

open LeanEval.KnotTheory.Quadrisecant

namespace Submission.Seed.Quadrisecant

/-- The standard planar circle is C¹ with its usual tangent vector. -/
theorem pcc1_circle_calculus :
    ContDiff ℝ 1 (fun t : ℝ => (Real.cos t, Real.sin t)) ∧
      ∀ t : ℝ, HasDerivAt (fun s : ℝ => (Real.cos s, Real.sin s))
        (-Real.sin t, Real.cos t) t := by
  exact ⟨Real.contDiff_cos.prodMk Real.contDiff_sin,
    fun t => (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)⟩

/-- The circle parametrization is periodic and injective on a half-open period. -/
theorem pcc1_circle_periodic_inj_on :
    Function.Periodic (fun t : ℝ => (Real.cos t, Real.sin t))
      LeanEval.KnotTheory.Quadrisecant.period ∧
    Set.InjOn (fun t : ℝ => (Real.cos t, Real.sin t))
      (Set.Ico (0 : ℝ) LeanEval.KnotTheory.Quadrisecant.period) := by
  unfold period
  constructor
  · intro t
    exact Prod.ext (Real.cos_add_two_pi t) (Real.sin_add_two_pi t)
  · intro a ha b hb hab
    obtain ⟨hcos, hsin⟩ := Prod.mk.inj hab
    have hdiff : Real.cos (a - b) = 1 := by
      rw [Real.cos_sub, hcos, hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    apply sub_eq_zero.mp
    exact (Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [ha.1, hb.2]) (by linarith [ha.2, hb.1])).mp hdiff

/-- A pair on the unit circle is nonzero, has product norm at most one, and scales into the disk. -/
theorem pcc1_unit_pair_estimates :
    ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      (x, y) ≠ (0 : ℝ × ℝ) ∧ ‖(x, y)‖ ≤ 1 ∧
        ∀ a ∈ Set.Icc (0 : ℝ) 1, (a * x) ^ 2 + (a * y) ^ 2 ≤ 1 := by
  intro x y hxy
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    have hx : x = 0 := congrArg Prod.fst hzero
    have hy : y = 0 := congrArg Prod.snd hzero
    norm_num [hx, hy] at hxy
  · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
    exact ⟨(sq_le_one_iff_abs_le_one x).mp (by nlinarith [sq_nonneg y]),
      (sq_le_one_iff_abs_le_one y).mp (by nlinarith [sq_nonneg x])⟩
  · intro a ha
    calc
      (a * x) ^ 2 + (a * y) ^ 2 = a ^ 2 * (x ^ 2 + y ^ 2) := by ring
      _ = a ^ 2 := by rw [hxy, mul_one]
      _ ≤ 1 := by
        simpa only [pow_two, mul_one] using mul_self_le_mul_self ha.1 ha.2

/-- The standard planar circle has regular C¹ data and stays in the unit disk. -/
theorem planar_circle_c1_data :
    ContDiff ℝ 1 (fun t : ℝ => (Real.cos t, Real.sin t)) ∧
      Function.Periodic (fun t : ℝ => (Real.cos t, Real.sin t))
        LeanEval.KnotTheory.Quadrisecant.period ∧
      Set.InjOn (fun t : ℝ => (Real.cos t, Real.sin t))
        (Set.Ico (0 : ℝ) LeanEval.KnotTheory.Quadrisecant.period) ∧
      ∀ t : ℝ,
        deriv (fun z : ℝ => (Real.cos z, Real.sin z)) t = (-Real.sin t, Real.cos t) ∧
          (-Real.sin t, Real.cos t) ≠ (0 : ℝ × ℝ) ∧
          ‖(Real.cos t, Real.sin t)‖ ≤ 1 ∧
          ‖(-Real.sin t, Real.cos t)‖ ≤ 1 ∧
          ∀ a ∈ Set.Icc (0 : ℝ) 1,
            (a * Real.cos t) ^ 2 + (a * Real.sin t) ^ 2 ≤ 1 := by
  obtain ⟨hcontDiff, hderiv⟩ := pcc1_circle_calculus
  obtain ⟨hperiodic, hinj⟩ := pcc1_circle_periodic_inj_on
  refine ⟨hcontDiff, hperiodic, hinj, ?_⟩
  intro t
  have hu := pcc1_unit_pair_estimates (Real.cos t) (Real.sin t)
    (Real.cos_sq_add_sin_sq t)
  have hv := pcc1_unit_pair_estimates (-Real.sin t) (Real.cos t)
    (by simpa only [neg_sq] using Real.sin_sq_add_cos_sq t)
  exact ⟨(hderiv t).deriv, hv.1, hu.2.1, hv.2.1, hu.2.2⟩

/-- A positive circle of radius at most one is a regular C¹ parametrization in the unit disk. -/
theorem disk_slice_scaled_circle_data :
    ∀ r : ℝ, 0 < r → r ≤ 1 →
      (∀ t : ℝ, r • (Real.cos t, Real.sin t) ∈
        {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 ≤ 1}) ∧
      ContDiff ℝ 1 (fun t : ℝ => r • (Real.cos t, Real.sin t)) ∧
      Function.Periodic (fun t : ℝ => r • (Real.cos t, Real.sin t)) period ∧
      Set.InjOn (fun t : ℝ => r • (Real.cos t, Real.sin t)) (Set.Ico (0 : ℝ) period) ∧
      ∀ t : ℝ, HasDerivAt (fun z : ℝ => r • (Real.cos z, Real.sin z))
        (r • (-Real.sin t, Real.cos t)) t ∧
        r • (-Real.sin t, Real.cos t) ≠ (0 : ℝ × ℝ) := by
  intro r hr hr_one
  refine ⟨?_, (Real.contDiff_cos.prodMk Real.contDiff_sin).const_smul r, ?_, ?_, ?_⟩
  · intro t
    change (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 ≤ 1
    calc
      _ = r ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ ≤ 1 := by
        simpa only [pow_two, mul_one] using mul_self_le_mul_self hr.le hr_one
  · intro t
    simp only [period, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro s hs t ht hst
    have hcos : Real.cos s = Real.cos t :=
      mul_left_cancel₀ hr.ne' (congrArg Prod.fst hst)
    have hsin : Real.sin s = Real.sin t :=
      mul_left_cancel₀ hr.ne' (congrArg Prod.snd hst)
    change 0 ≤ s ∧ s < 2 * Real.pi at hs
    change 0 ≤ t ∧ t < 2 * Real.pi at ht
    apply sub_eq_zero.mp
    apply (Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [hs.1, ht.2]) (by linarith [hs.2, ht.1])).mp
    rw [Real.cos_sub, hcos, hsin]
    simpa only [pow_two] using Real.cos_sq_add_sin_sq t
  · intro t
    refine ⟨((Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)).const_smul r, ?_⟩
    intro hv
    have hzero : (-Real.sin t, Real.cos t) = (0 : ℝ × ℝ) :=
      (smul_eq_zero.mp hv).resolve_left hr.ne'
    have hsin : Real.sin t = 0 := neg_eq_zero.mp (congrArg Prod.fst hzero)
    have hcos : Real.cos t = 0 := congrArg Prod.snd hzero
    simpa [hsin, hcos] using Real.sin_sq_add_cos_sq t

/-- Composing a C¹ map on an open set with a C¹ curve in that set obeys the chain rule. -/
theorem disk_slice_open_c1_curve_composition :
    ∀ (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] (G : X → Y) (O : Set X) (c : ℝ → X),
      IsOpen O → ContDiffOn ℝ 1 G O → ContDiff ℝ 1 c → (∀ t : ℝ, c t ∈ O) →
      ContDiff ℝ 1 (fun t : ℝ => G (c t)) ∧
        ∀ t : ℝ, HasDerivAt (fun s : ℝ => G (c s))
          (fderiv ℝ G (c t) (deriv c t)) t ∧
          deriv (fun s : ℝ => G (c s)) t = fderiv ℝ G (c t) (deriv c t) := by
  intro X Y _ _ _ _ G O c hO hG hc hmem
  have hGAt (t : ℝ) : ContDiffAt ℝ 1 G (c t) :=
    hG.contDiffAt (hO.mem_nhds (hmem t))
  refine ⟨contDiff_iff_contDiffAt.mpr (fun t => (hGAt t).comp t hc.contDiffAt), ?_⟩
  intro t
  have hderiv := (hGAt t).differentiableAt_one.hasFDerivAt.comp_hasDerivAt t
    (hc.differentiable_one t).hasDerivAt
  exact ⟨hderiv, hderiv.deriv⟩

/-- Every positive-radius circle in an immersed embedded disk gives a regular C¹ curve. -/
theorem positive_radius_disk_slice_c1 (F : (ℝ × ℝ) → Space)
    (U : Set (ℝ × ℝ)) (r : ℝ) (hU : IsOpen U)
    (hDU : {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 ≤ 1} ⊆ U)
    (hFC1 : ContDiffOn ℝ 1 F U)
    (hFinj : Set.InjOn F {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 ≤ 1})
    (hDFinj : ∀ x ∈ {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 ≤ 1},
      Function.Injective (fderiv ℝ F x))
    (hr : 0 < r) (hr1 : r ≤ 1) :
    ContDiff ℝ 1 (fun t : ℝ => F (r • (Real.cos t, Real.sin t))) ∧
      Function.Periodic (fun t : ℝ => F (r • (Real.cos t, Real.sin t))) period ∧
      Set.InjOn (fun t : ℝ => F (r • (Real.cos t, Real.sin t)))
        (Set.Ico (0 : ℝ) period) ∧
      ∀ t : ℝ,
        HasDerivAt (fun z : ℝ => F (r • (Real.cos z, Real.sin z)))
          (fderiv ℝ F (r • (Real.cos t, Real.sin t))
            (r • (-Real.sin t, Real.cos t))) t ∧
        deriv (fun z : ℝ => F (r • (Real.cos z, Real.sin z))) t ≠ 0 := by
  obtain ⟨hc_mem, hcC1, hc_periodic, hc_inj, hc_deriv⟩ :=
    disk_slice_scaled_circle_data r hr hr1
  obtain ⟨hkC1, hk_deriv⟩ :=
    disk_slice_open_c1_curve_composition (ℝ × ℝ) Space F U
      (fun t : ℝ => r • (Real.cos t, Real.sin t)) hU hFC1 hcC1
      (fun t => hDU (hc_mem t))
  refine ⟨hkC1, ?_, ?_, ?_⟩
  · intro t
    exact congrArg F (hc_periodic t)
  · intro s hs t ht hst
    exact hc_inj hs ht (hFinj (hc_mem s) (hc_mem t) hst)
  · intro t
    obtain ⟨hc_at, hc_nonzero⟩ := hc_deriv t
    obtain ⟨hk_at, hk_eq⟩ := hk_deriv t
    rw [hc_at.deriv] at hk_at hk_eq
    refine ⟨hk_at, ?_⟩
    rw [hk_eq]
    intro hzero
    apply hc_nonzero
    apply hDFinj _ (hc_mem t)
    simpa only [map_zero] using hzero

/-- A continuous family of circles in a C¹ disk has continuous position and tangent fields. -/
theorem disk_circle_fields_continuous_on
    (F : (ℝ × ℝ) → Space) (U : Set (ℝ × ℝ)) (a : ℝ → ℝ)
    (hU : IsOpen U) (hDU : {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 ≤ 1} ⊆ U)
    (hF : ContDiffOn ℝ 1 F U) (ha : ContinuousOn a (Set.Icc (0 : ℝ) 1))
    (ha_bounds : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a s ∧ a s ≤ 1) :
    ContinuousOn (fun p : ℝ × ℝ => F (a p.2 • (Real.cos p.1, Real.sin p.1)))
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1} ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      fderiv ℝ F (a p.2 • (Real.cos p.1, Real.sin p.1))
        (a p.2 • (-Real.sin p.1, Real.cos p.1)))
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1} := by
  have ha_snd : ContinuousOn (fun p : ℝ × ℝ => a p.2)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1} :=
    ha.comp continuous_snd.continuousOn (fun _ hp => hp)
  have hq : ContinuousOn (fun p : ℝ × ℝ => a p.2 • (Real.cos p.1, Real.sin p.1))
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1} :=
    ha_snd.smul ((Real.continuous_cos.comp continuous_fst).prodMk
      (Real.continuous_sin.comp continuous_fst)).continuousOn
  have hv : ContinuousOn (fun p : ℝ × ℝ => a p.2 • (-Real.sin p.1, Real.cos p.1))
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1} :=
    ha_snd.smul ((Real.continuous_sin.comp continuous_fst).neg.prodMk
      (Real.continuous_cos.comp continuous_fst)).continuousOn
  have hqU : Set.MapsTo (fun p : ℝ × ℝ => a p.2 • (Real.cos p.1, Real.sin p.1))
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1} U := by
    intro p hp
    apply hDU
    change (a p.2 * Real.cos p.1) ^ 2 + (a p.2 * Real.sin p.1) ^ 2 ≤ 1
    calc
      _ = (a p.2) ^ 2 * (Real.cos p.1 ^ 2 + Real.sin p.1 ^ 2) := by ring
      _ = (a p.2) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ ≤ 1 := by
        simpa only [pow_two, mul_one] using
          mul_self_le_mul_self (ha_bounds p.2 hp).1 (ha_bounds p.2 hp).2
  exact ⟨hF.continuousOn.comp hq hqU,
    ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).comp hq hqU).clm_apply hv⟩

/-- A C¹ map has uniformly small derivative variation on a sufficiently small ball at zero. -/
theorem nsc1_controlled_derivative_ball :
    ∀ (F : (ℝ × ℝ) → Space) (U : Set (ℝ × ℝ)), IsOpen U →
      (0 : ℝ × ℝ) ∈ U → ContDiffOn ℝ 1 F U → ∀ η : ℝ, 0 < η →
        ∃ b : ℝ, 0 < b ∧ Metric.ball (0 : ℝ × ℝ) b ⊆ U ∧
          ∀ x ∈ Metric.ball (0 : ℝ × ℝ) b,
            DifferentiableAt ℝ F x ∧ ‖fderiv ℝ F x - fderiv ℝ F 0‖ ≤ η := by
  intro F U hU h0 hF η hη
  have hDF : ContinuousOn (fderiv ℝ F) U :=
    hF.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hDF 0 h0) η hη
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  have hsub : Metric.ball (0 : ℝ × ℝ) (min r δ) ⊆ U :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hrU
  refine ⟨min r δ, lt_min hr hδ, hsub, ?_⟩
  intro x hx
  have hxU : x ∈ U := hsub hx
  refine ⟨hF.differentiableOn_one.differentiableAt (hU.mem_nhds hxU), ?_⟩
  have hxδ : dist x 0 < δ := lt_of_lt_of_le hx (min_le_right _ _)
  simpa only [dist_eq_norm] using (hclose hxU hxδ).le

/-- A uniform derivative bound controls the affine remainder on a ball about zero. -/
theorem nsc1_radial_affine_remainder :
    ∀ (H : (ℝ × ℝ) → LeanEval.KnotTheory.Quadrisecant.Space)
      (A : (ℝ × ℝ) →L[ℝ] LeanEval.KnotTheory.Quadrisecant.Space) (b M : ℝ),
      0 < b → 0 ≤ M →
      (∀ y ∈ Metric.ball (0 : ℝ × ℝ) b, DifferentiableAt ℝ H y) →
      (∀ y ∈ Metric.ball (0 : ℝ × ℝ) b, ‖fderiv ℝ H y - A‖ ≤ M) →
      ∀ x ∈ Metric.ball (0 : ℝ × ℝ) b, ‖H x - H 0 - A x‖ ≤ M * ‖x‖ := by
  intro H A b M hb _hM hdiff hbound x hx
  simpa only [sub_zero] using
    (convex_ball (0 : ℝ × ℝ) b).norm_image_sub_le_of_norm_fderiv_le'
      hdiff hbound (Metric.mem_ball_self hb) hx

/-- C¹ maps agreeing on an overlap glue on the open union, with unchanged derivatives. -/
theorem qsc_attach_c1_open_gluing :
    let E := LeanEval.KnotTheory.Quadrisecant.Space;
    ∀ (A B : Set (ℝ × ℝ)) (f g : (ℝ × ℝ) → E),
      IsOpen A → IsOpen B → ContDiffOn ℝ 1 f A → ContDiffOn ℝ 1 g B →
      Set.EqOn f g (A ∩ B) →
      ∃ F : (ℝ × ℝ) → E, ContDiffOn ℝ 1 F (A ∪ B) ∧
        Set.EqOn F f A ∧ Set.EqOn F g B ∧
        (∀ x ∈ A, fderiv ℝ F x = fderiv ℝ f x) ∧
        (∀ x ∈ B, fderiv ℝ F x = fderiv ℝ g x) := by
  classical
  dsimp only
  intro A B f g hA hB hf hg hfg
  let F : (ℝ × ℝ) → Space := fun x => if x ∈ A then f x else g x
  have hFA : Set.EqOn F f A := by
    intro x hx
    simp only [F, ite_eq_left hx]
  have hFB : Set.EqOn F g B := by
    intro x hx
    by_cases hxA : x ∈ A
    · simpa only [F, ite_eq_left hxA] using hfg ⟨hxA, hx⟩
    · simp only [F, ite_eq_right hxA]
  refine ⟨F, ?_, hFA, hFB, ?_, ?_⟩
  · exact (hf.congr (fun _ hx => hFA hx)).union_of_isOpen
      (hg.congr (fun _ hx => hFB hx)) hA hB
  · intro x hx
    exact (Filter.eventuallyEq_of_mem (hA.mem_nhds hx) (fun _ hy => hFA hy)).fderiv_eq
  · intro x hx
    exact (Filter.eventuallyEq_of_mem (hB.mem_nhds hx) (fun _ hy => hFB hy)).fderiv_eq

end Submission.Seed.Quadrisecant
