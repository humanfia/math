import Mathlib
import ChallengeDeps

/-!
# C¹ families of periodic curves: pasting, affine transport, strip stability (B2 toolkit)

Ported from our team's earlier recursive run (Humanifa gap26 recursive, 2026-09-27, workspace
`smooth_knot_has_quadrisecant`, `Submission.lean` at commit `4ffad00`; Lean v4.34) to the pins
(Lean v4.35.0-rc3, Mathlib 5e0c4e5). Every declaration below is a *proved* node of that run (or
a helper used by one), statement and proof unchanged except for the namespace. The run's nodes
(integrated commits): `uniform_c1_stability` (915579f) with children
`uniform_periodic_speed_bound`, `uniform_periodic_pair_separation` (+ `periodic_noncollision`,
`continuous_on_pair_separation`, `compact_nonempty_separated_triples`),
`uniform_strip_variation_radius`, `affine_chord_lower_bound`; `affine_transport_c1_family`
(f7abeba) with `affine_transport_fixed_affine_calculus`, `affine_transport_eval_continuous_on_strip`;
`concat_horizontal_pasting_data` (2c43db7), `concat_continuous_strip_pullback` (0b01b54);
`ubc1_periodic_jet_common_representative`, `ubc1_rectangle_continuous_slice_map`;
`qsec_tube_periodic_parameter_equality`, `qsec_distant_noncollision`,
`qsec_distant_chord_bound_transport`, `qsec_chord_bounded_deriv_increment`,
`qsec_chord_c1_normalization`, `qsec_chord_perturbed_projection`.

Use in the package route (B2 = `qsec_c1_isotopy_of_clean_crossing`):
* families are handled on the strip `{p | p.2 ∈ [0,1]}` (`ContinuousOn`), as B2 builds them;
  `concat_horizontal_pasting_data` glues two C¹ families along a slice `s = r`,
  `concat_continuous_strip_pullback` reparametrizes `s` (e.g. by the seed `clamp01`), so the
  final `H` is defined and jointly continuous on all of `ℝ²`;
* `affine_transport_c1_family`: `b s + A s (P t s)` with `A s` injective linear, continuous in
  `s`, keeps all child-A slice properties (B2g rigid/affine normalisation);
* `uniform_c1_stability`: one `δ` such that every periodic C¹ `g` that is `δ`-close in `C¹` to some
  slice is an embedding and regular (B2d smoothing; complements the seed `exists_stability`,
  which needs a family jointly continuous on `ℝ²`);
* chord/increment estimates for B2b.
-/

open LeanEval.KnotTheory.Quadrisecant

namespace Submission.Seed.Quadrisecant

/-- Parameters separated from both collision distances in a closed period have distinct images. -/
theorem periodic_noncollision :
    ∀ (Y : Type) (g : ℝ → Y) (P ρ : ℝ), 0 < P → 0 < ρ →
      Function.Periodic g P → Set.InjOn g (Set.Ico (0 : ℝ) P) →
      ∀ a ∈ Set.Icc (0 : ℝ) P, ∀ b ∈ Set.Icc (0 : ℝ) P,
        ρ ≤ |a - b| → |a - b| ≤ P - ρ → g a ≠ g b := by
  intro Y g P ρ hP hρ hper hinj a ha b hb hlower hupper hab
  have hP0 : g P = g 0 := by simpa only [zero_add] using hper 0
  have hzero : (0 : ℝ) ∈ Set.Ico (0 : ℝ) P := ⟨le_rfl, hP⟩
  have hne : a ≠ b := by
    intro heq
    rw [heq, sub_self, abs_zero] at hlower
    exact (not_le_of_gt hρ) hlower
  rcases lt_or_eq_of_le ha.2 with haP | rfl
  · rcases lt_or_eq_of_le hb.2 with hbP | rfl
    · exact hne (hinj ⟨ha.1, haP⟩ ⟨hb.1, hbP⟩ hab)
    · have ha0 : a = 0 := hinj ⟨ha.1, haP⟩ hzero (hab.trans hP0)
      rw [ha0, zero_sub, abs_neg, abs_of_pos hP] at hupper
      linarith
  · rcases lt_or_eq_of_le hb.2 with hbP | rfl
    · have hb0 : b = 0 := hinj ⟨hb.1, hbP⟩ hzero (hab.symm.trans hP0)
      rw [hb0, sub_zero, abs_of_pos hP] at hupper
      linarith
    · exact hne rfl

/-- A periodic function injective on one period identifies exactly the integer period shifts. -/
theorem qsec_tube_periodic_parameter_equality :
    ∀ (X : Type) (T : ℝ) (f : ℝ → X), 0 < T → Function.Periodic f T →
      Set.InjOn f (Set.Ico 0 T) →
      ∀ s t : ℝ, f s = f t ↔ ∃ k : ℤ, s - t = (k : ℝ) * T := by
  intro X T f hT hper hinj s t
  constructor
  · intro hst
    have hmod : toIcoMod hT 0 s = toIcoMod hT 0 t := by
      apply hinj (toIcoMod_mem_Ico' hT s) (toIcoMod_mem_Ico' hT t)
      simpa only [toIcoMod, hper.sub_zsmul_eq] using hst
    simpa only [zsmul_eq_mul] using (toIcoMod_eq_toIcoMod hT).mp hmod.symm
  · rintro ⟨k, hk⟩
    rw [sub_eq_iff_eq_add] at hk
    rw [hk, add_comm]
    exact hper.int_mul k t

/-- A nonzero parameter shift shorter than one period cannot preserve the image. -/
theorem qsec_distant_noncollision :
    ∀ (X : Type) (T : ℝ) (f : ℝ → X), 0 < T → Function.Periodic f T →
      Set.InjOn f (Set.Ico (0 : ℝ) T) →
      ∀ t h : ℝ, 0 < |h| → |h| < T → f (t + h) ≠ f t := by
  intro X T f hT hper hinj t h hh hhT heq
  let r : ℝ → ℝ := fun x => x - (⌊x / T⌋ : ℝ) * T
  have hr (x : ℝ) : r x ∈ Set.Ico (0 : ℝ) T :=
    ⟨Int.sub_floor_div_mul_nonneg x hT, Int.sub_floor_div_mul_lt x hT⟩
  have hfr (x : ℝ) : f (r x) = f x :=
    (hper.int_mul ⌊x / T⌋).sub_eq x
  have hre : r (t + h) = r t :=
    hinj (hr (t + h)) (hr t) ((hfr (t + h)).trans (heq.trans (hfr t).symm))
  let k : ℤ := ⌊(t + h) / T⌋ - ⌊t / T⌋
  have hk : h = (k : ℝ) * T := by
    dsimp [r] at hre
    dsimp [k]
    push_cast
    linarith
  have hkabs : |(k : ℝ)| < 1 := by
    apply (mul_lt_iff_lt_one_left hT).mp
    simpa only [hk, abs_mul, abs_of_pos hT] using hhT
  have hkint : |k| < (1 : ℤ) := by exact_mod_cast hkabs
  have hkzero : k = 0 := by
    have := abs_lt.mp hkint
    omega
  simp [hk, hkzero] at hh

/-- A chord bound on one period and positive increments extends to all admissible increments. -/
theorem qsec_distant_chord_bound_transport :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (T a b d : ℝ) (f : ℝ → V),
      0 < T → 0 < a → Function.Periodic f T →
      (∀ s ∈ Set.Icc (0 : ℝ) T, ∀ u ∈ Set.Icc a b, d ≤ ‖f (s + u) - f s‖) →
      ∀ t h : ℝ, a ≤ |h| → |h| ≤ b → d ≤ ‖f (t + h) - f t‖ := by
  intro V _ _ T a b d f hT ha hperiodic hbound
  have htransport (x u : ℝ) (hu : u ∈ Set.Icc a b) : d ≤ ‖f (x + u) - f x‖ := by
    have hchord : Function.Periodic (fun y => ‖f (y + u) - f y‖) T := by
      intro y
      dsimp only
      rw [add_right_comm y T u, hperiodic (y + u), hperiodic y]
    obtain ⟨s, hs, heq⟩ := hchord.exists_mem_Ico₀ hT x
    rw [heq]
    exact hbound s ⟨hs.1, hs.2.le⟩ u hu
  intro t h hlower hupper
  rcases lt_or_gt_of_ne (abs_pos.mp (ha.trans_le hlower)) with hneg | hpos
  · rw [abs_of_neg hneg] at hlower hupper
    simpa only [add_neg_cancel_right, norm_sub_rev] using
      htransport (t + h) (-h) ⟨hlower, hupper⟩
  · rw [abs_of_pos hpos] at hlower hupper
    exact htransport t h ⟨hlower, hupper⟩

/-- One representative in a period preserves every slice's value and derivative. -/
theorem ubc1_periodic_jet_common_representative :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (τ : ℝ) (S : Set ℝ) (H : ℝ → ℝ → V), 0 < τ →
      (∀ s ∈ S, Differentiable ℝ (fun t : ℝ => H t s) ∧
        Function.Periodic (fun t : ℝ => H t s) τ) →
      ∀ t : ℝ, ∃ a ∈ Set.Ico (0 : ℝ) τ, ∀ s ∈ S,
        H t s = H a s ∧
          deriv (fun u : ℝ => H u s) t = deriv (fun u : ℝ => H u s) a := by
  intro V _ _ τ S H hτ hH t
  refine ⟨toIcoMod hτ 0 t, toIcoMod_mem_Ico' hτ t, ?_⟩
  intro s hs
  have hper := (hH s hs).2
  have hderiv : Function.Periodic (deriv (fun u : ℝ => H u s)) τ := by
    intro x
    rw [← deriv_comp_add_const, hper.funext]
  exact ⟨(hper.sub_zsmul_eq (toIcoDiv hτ 0 t)).symm,
    (hderiv.sub_zsmul_eq (toIcoDiv hτ 0 t)).symm⟩

/-- Joint continuity on a strip gives continuity of pairwise separation. -/
theorem continuous_on_pair_separation (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : Set ℝ) (G : ℝ → ℝ → V)
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) {p : ℝ × ℝ | p.2 ∈ J}) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ => ‖G q.2.1 q.1 - G q.2.2 q.1‖)
      {q : ℝ × ℝ × ℝ | q.1 ∈ J} := by
  apply ContinuousOn.norm
  refine ContinuousOn.sub ?_ ?_
  · exact hG.comp (continuous_snd.fst.prodMk continuous_fst).continuousOn (fun _ hq => hq)
  · exact hG.comp (continuous_snd.snd.prodMk continuous_fst).continuousOn (fun _ hq => hq)

/-- The triples with separation between `ρ` and `P - ρ` form a nonempty compact set. -/
theorem compact_nonempty_separated_triples (P ρ : ℝ) (hP : 0 < P) (hρ : 0 < ρ)
    (hρP : ρ ≤ P / 4) :
    IsCompact {q : ℝ × ℝ × ℝ | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      q.2.1 ∈ Set.Icc (0 : ℝ) P ∧ q.2.2 ∈ Set.Icc (0 : ℝ) P ∧
      ρ ≤ |q.2.1 - q.2.2| ∧ |q.2.1 - q.2.2| ≤ P - ρ} ∧
    Set.Nonempty {q : ℝ × ℝ × ℝ | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      q.2.1 ∈ Set.Icc (0 : ℝ) P ∧ q.2.2 ∈ Set.Icc (0 : ℝ) P ∧
      ρ ≤ |q.2.1 - q.2.2| ∧ |q.2.1 - q.2.2| ≤ P - ρ} := by
  constructor
  · have hbox : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ
        (Set.Icc (0 : ℝ) P ×ˢ Set.Icc (0 : ℝ) P)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hsep : Continuous (fun q : ℝ × ℝ × ℝ => |q.2.1 - q.2.2|) :=
      (continuous_snd.fst.sub continuous_snd.snd).abs
    have hclosed : IsClosed {q : ℝ × ℝ × ℝ |
        ρ ≤ |q.2.1 - q.2.2| ∧ |q.2.1 - q.2.2| ≤ P - ρ} :=
      (isClosed_le continuous_const hsep).inter (isClosed_le hsep continuous_const)
    convert hbox.inter_right hclosed using 1
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, and_assoc]
  · refine ⟨(0, 0, ρ), ⟨le_rfl, by norm_num⟩, ⟨le_rfl, hP.le⟩,
      ⟨hρ.le, ?_⟩, ?_, ?_⟩
    · linarith
    · simp [abs_of_pos hρ]
    · simp only [zero_sub, abs_neg, abs_of_pos hρ]
      linarith

/-- A continuous family of periodic embeddings uniformly separates admissible parameter pairs. -/
theorem uniform_periodic_pair_separation :
    ∀ (H : ℝ → ℝ → Space) (P ρ : ℝ), 0 < P → 0 < ρ → ρ ≤ P / 4 →
      ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2)
        {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1} →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Periodic (fun t : ℝ => H t s) P ∧
        Set.InjOn (fun t : ℝ => H t s) (Set.Ico (0 : ℝ) P)) →
      ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∀ a ∈ Set.Icc (0 : ℝ) P, ∀ b ∈ Set.Icc (0 : ℝ) P,
          ρ ≤ |a - b| → |a - b| ≤ P - ρ → η ≤ ‖H a s - H b s‖ := by
  intro H P ρ hP hρ hρP hH hperiodic
  let K : Set (ℝ × ℝ × ℝ) := {q | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
    q.2.1 ∈ Set.Icc (0 : ℝ) P ∧ q.2.2 ∈ Set.Icc (0 : ℝ) P ∧
    ρ ≤ |q.2.1 - q.2.2| ∧ |q.2.1 - q.2.2| ≤ P - ρ}
  have hK : IsCompact K ∧ K.Nonempty :=
    compact_nonempty_separated_triples P ρ hP hρ hρP
  have hcont : ContinuousOn (fun q : ℝ × ℝ × ℝ => ‖H q.2.1 q.1 - H q.2.2 q.1‖) K :=
    (continuous_on_pair_separation Space (Set.Icc (0 : ℝ) 1) H hH).mono
      (fun _ hq => hq.1)
  obtain ⟨q, hq, hmin⟩ := hK.1.exists_isMinOn hK.2 hcont
  refine ⟨‖H q.2.1 q.1 - H q.2.2 q.1‖, ?_, ?_⟩
  · exact norm_pos_iff.mpr (sub_ne_zero.mpr
      (periodic_noncollision Space (fun t => H t q.1) P ρ hP hρ
        (hperiodic q.1 hq.1).1 (hperiodic q.1 hq.1).2
        q.2.1 hq.2.1 q.2.2 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2))
  · intro s hs a ha b hb hlower hupper
    exact isMinOn_iff.mp hmin (s, a, b) ⟨hs, ha, hb, hlower, hupper⟩

/-- A jointly continuous, nonvanishing velocity for a periodic family has a uniform positive bound. -/
theorem uniform_periodic_speed_bound (H : ℝ → ℝ → Space) (P : ℝ) (hP : 0 < P)
    (hD : ContinuousOn (fun p : ℝ × ℝ => deriv (fun t : ℝ => H t p.2) p.1)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1})
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ContDiff ℝ 1 (fun t : ℝ => H t s) ∧
      Function.Periodic (fun t : ℝ => H t s) P ∧
      ∀ t : ℝ, deriv (fun u : ℝ => H u s) t ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ,
      m ≤ ‖deriv (fun u : ℝ => H u s) t‖ := by
  let K : Set (ℝ × ℝ) := (Set.Icc 0 P).prod (Set.Icc 0 1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hspeed : ContinuousOn (fun p : ℝ × ℝ => ‖deriv (fun t : ℝ => H t p.2) p.1‖) K :=
    hD.norm.mono (fun _ hp => hp.2)
  obtain ⟨m, hm, hbound⟩ := hK.exists_forall_le' hspeed
    (fun p hp => norm_pos_iff.mpr ((hH p.2 hp.2).2.2 p.1))
  refine ⟨m, hm, ?_⟩
  intro s hs t
  have hperiodic : Function.Periodic (deriv (fun u : ℝ => H u s)) P := by
    intro u
    rw [← deriv_comp_add_const, (hH s hs).2.1.funext]
  obtain ⟨u, hu, heq⟩ := hperiodic.exists_mem_Ico₀ hP t
  rw [heq]
  exact hbound (u, s) ⟨⟨hu.1, hu.2.le⟩, hs⟩

/-- Continuity on a strip gives one radius controlling variation along every short segment. -/
theorem uniform_strip_variation_radius (D : ℝ → ℝ → Space) (P c : ℝ)
    (hP : 0 < P) (hc : 0 < c)
    (hD : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1}) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ P / 4 ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) P,
        ∀ y : ℝ, |y - x| ≤ ρ → ∀ u ∈ Set.uIcc x y, ‖D u s - D x s‖ < c := by
  let K : Set (ℝ × ℝ) := (Set.Icc (-(P / 4)) (5 * P / 4)).prod (Set.Icc 0 1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hDK : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) K :=
    hD.mono (fun _ hp => hp.2)
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hDK) c hc
  refine ⟨min (P / 4) (δ / 2), lt_min (by positivity) (by positivity), min_le_left _ _, ?_⟩
  intro s hs x hx y hy u hu
  have huρ : |u - x| ≤ min (P / 4) (δ / 2) :=
    (Set.abs_sub_left_of_mem_uIcc hu).trans hy
  have huP : |u - x| ≤ P / 4 := huρ.trans (min_le_left _ _)
  have hubounds := abs_le.mp huP
  have hxK : (x, s) ∈ K := ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hs⟩
  have huK : (u, s) ∈ K := ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hs⟩
  have hdist : dist (u, s) (x, s) < δ := by
    rw [dist_prod_same_right, Real.dist_eq]
    exact lt_of_le_of_lt (huρ.trans (min_le_right _ _)) (by linarith)
  simpa only [dist_eq_norm] using hclose (u, s) huK (x, s) hxK hdist

/-- A curve whose derivative stays close to `v` has a uniform lower chord bound. -/
theorem affine_chord_lower_bound (g : ℝ → Space) (x y : ℝ) (v : Space) (m : ℝ)
    (hg : ContDiff ℝ 1 g) (_hm : 0 < m) (hv : m ≤ ‖v‖)
    (hderiv : ∀ u ∈ Set.uIcc x y, ‖deriv g u - v‖ ≤ m / 2) :
    (m / 2) * |y - x| ≤ ‖g y - g x‖ := by
  -- The affine error t ↦ g t - t • v has derivative deriv g t - v.
  have hderiv_error (u : ℝ) := (hg.differentiable_one u).hasDerivAt.sub
    ((hasDerivAt_id u).smul_const v)
  simp only [one_smul] at hderiv_error
  have herror : ‖g y - g x - (y - x) • v‖ ≤ (m / 2) * |y - x| := by
    -- The convex unordered interval handles either endpoint order, including x = y.
    have hbound := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hderiv_error u).hasDerivWithinAt) hderiv
      Set.left_mem_uIcc Set.right_mem_uIcc
    have heq : (g y - y • v) - (g x - x • v) = g y - g x - (y - x) • v := by
      rw [sub_smul]
      abel
    simpa only [Pi.sub_apply, id_eq, heq, Real.norm_eq_abs] using hbound
  -- The affine chord is bounded by the actual chord plus its affine error.
  have htriangle := norm_sub_le (g y - g x) (g y - g x - (y - x) • v)
  rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs] at htriangle
  have hlower := mul_le_mul_of_nonneg_left hv (abs_nonneg (y - x))
  -- Subtract the error bound from m * |y - x|; no division by the chord length is needed.
  linarith only [herror, htriangle, hlower]

/-- A compact continuous family of regular C¹ periodic embeddings has a uniform C¹ margin. -/
theorem uniform_c1_stability :
    ∀ H : ℝ → ℝ → Space,
      (ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2)
          {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1} ∧
        ContinuousOn (fun p : ℝ × ℝ => deriv (fun t : ℝ => H t p.2) p.1)
          {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1} ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          ContDiff ℝ 1 (fun t : ℝ => H t s) ∧
          Function.Periodic (fun t : ℝ => H t s) period ∧
          Set.InjOn (fun t : ℝ => H t s) (Set.Ico (0 : ℝ) period) ∧
          ∀ t : ℝ, deriv (fun u : ℝ => H u s) t ≠ 0)) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ g : ℝ → Space,
        ContDiff ℝ 1 g → Function.Periodic g period →
        (∀ t : ℝ, ‖g t - H t s‖ < δ ∧
          ‖deriv g t - deriv (fun u : ℝ => H u s) t‖ < δ) →
        Set.InjOn g (Set.Ico (0 : ℝ) period) ∧ ∀ t : ℝ, deriv g t ≠ 0 := by
  intro H ⟨hH, hD, hfamily⟩
  have hperiod : 0 < period := by unfold period; positivity
  obtain ⟨m, hm, hspeed⟩ := uniform_periodic_speed_bound H period hperiod hD
    (fun s hs => ⟨(hfamily s hs).1, (hfamily s hs).2.1, (hfamily s hs).2.2.2⟩)
  obtain ⟨ρ, hρ, hρperiod, hvariation⟩ := uniform_strip_variation_radius
    (fun t s => deriv (fun u => H u s) t) period (m / 4) hperiod (by positivity) hD
  obtain ⟨η, hη, hseparation⟩ := uniform_periodic_pair_separation H period ρ
    hperiod hρ hρperiod hH
    (fun s hs => ⟨(hfamily s hs).2.1, (hfamily s hs).2.2.1⟩)
  have hδm := min_le_left (m / 4) (η / 4)
  have hδη := min_le_right (m / 4) (η / 4)
  refine ⟨min (m / 4) (η / 4), lt_min (by positivity) (by positivity), ?_⟩
  intro s hs g hg hgperiod hclose
  -- The same chord estimate applies to ordinary intervals and intervals across the seam.
  have hchord : ∀ x ∈ Set.Icc (0 : ℝ) period, ∀ y : ℝ, |y - x| ≤ ρ →
      (m / 2) * |y - x| ≤ ‖g y - g x‖ := by
    intro x hx y hxy
    apply affine_chord_lower_bound g x y (deriv (fun u => H u s) x) m hg hm
      (hspeed s hs x)
    intro u hu
    have hvar := hvariation s hs x hx y hxy u hu
    have herr := (hclose u).2
    calc
      ‖deriv g u - deriv (fun t => H t s) x‖ ≤
          ‖deriv g u - deriv (fun t => H t s) u‖ +
            ‖deriv (fun t => H t s) u - deriv (fun t => H t s) x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ m / 2 := by linarith
  constructor
  · have hordered : ∀ a ∈ Set.Ico (0 : ℝ) period,
        ∀ b ∈ Set.Ico (0 : ℝ) period, a < b → g a ≠ g b := by
      intro a ha b hb hab heq
      have ha' : a ∈ Set.Icc (0 : ℝ) period := ⟨ha.1, ha.2.le⟩
      have hb' : b ∈ Set.Icc (0 : ℝ) period := ⟨hb.1, hb.2.le⟩
      by_cases hnear : b - a ≤ ρ
      · have hbound := hchord a ha' b (by rwa [abs_of_pos (sub_pos.mpr hab)])
        rw [heq, sub_self, norm_zero, abs_of_pos (sub_pos.mpr hab)] at hbound
        nlinarith
      · by_cases hseam : period - (b - a) ≤ ρ
        · have hneg : b - period - a < 0 := by linarith [ha.1, hb.2]
          have hbound := hchord a ha' (b - period) (by
            rw [abs_of_neg hneg]
            linarith)
          have hshift : g (b - period) = g b := by
            simpa only [sub_add_cancel] using (hgperiod (b - period)).symm
          rw [hshift, heq, sub_self, norm_zero, abs_of_neg hneg] at hbound
          nlinarith
        · have hsep := hseparation s hs a ha' b hb'
            (by rw [abs_of_neg (sub_neg.mpr hab)]; linarith)
            (by rw [abs_of_neg (sub_neg.mpr hab)]; linarith)
          have htriangle : ‖H a s - H b s‖ ≤
              ‖g a - H a s‖ + ‖g b - H b s‖ := by
            calc
              ‖H a s - H b s‖ ≤ ‖H a s - g a‖ + ‖g a - H b s‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ = ‖g a - H a s‖ + ‖g b - H b s‖ := by
                rw [norm_sub_rev (H a s) (g a), heq]
          linarith [(hclose a).1, (hclose b).1]
    intro a ha b hb heq
    rcases lt_trichotomy a b with hab | hab | hab
    · exact (hordered a ha b hb hab heq).elim
    · exact hab
    · exact (hordered b hb a ha hab heq.symm).elim
  · intro t hzero
    have herr := (hclose t).2
    rw [hzero, zero_sub, norm_neg] at herr
    linarith [hspeed s hs t]

/-- A uniform derivative bound controls every increment of a C¹ curve. -/
theorem qsec_chord_bounded_deriv_increment :
    ∀ (g : ℝ → EuclideanSpace ℝ (Fin 3)) (B : ℝ), ContDiff ℝ 1 g → 0 ≤ B →
      (∀ x : ℝ, ‖deriv g x‖ ≤ B) → ∀ a k : ℝ, ‖g (a + k) - g a‖ ≤ B * |k| := by
  intro g B hg _hB hbound a k
  simpa only [add_sub_cancel_left, Real.norm_eq_abs] using
    (convex_uIcc a (a + k)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hg.differentiable_one x) (fun x _ => hbound x)
      Set.left_mem_uIcc Set.right_mem_uIcc

/-- Normalizing a nonvanishing C¹ Euclidean curve preserves C¹ regularity. -/
theorem qsec_chord_c1_normalization :
    ∀ v : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 v →
      (∀ x : ℝ, v x ≠ 0) →
      ContDiff ℝ 1 (fun x : ℝ => ‖v x‖⁻¹ • v x) := by
  intro v hv hne
  exact ((hv.norm ℝ hne).inv (fun x => norm_ne_zero_iff.mpr (hne x))).smul hv

/-- A perturbation reduces the absolute projection along a nonzero vector by at most its norm. -/
theorem qsec_chord_perturbed_projection :
    ∀ (v z : EuclideanSpace ℝ (Fin 3)) (a : ℝ), v ≠ 0 →
      |a| * ‖v‖ - ‖z‖ ≤ |inner ℝ (a • v + z) (‖v‖⁻¹ • v)| := by
  intro v z a hv
  have hinner : inner ℝ v (‖v‖⁻¹ • v) = ‖v‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]
  have hunit : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm hv
  have hperturb : |inner ℝ z (‖v‖⁻¹ • v)| ≤ ‖z‖ := by
    simpa only [hunit, mul_one] using
      abs_real_inner_le_norm z (‖v‖⁻¹ • v)
  rw [inner_add_left, real_inner_smul_left, hinner]
  calc
    |a| * ‖v‖ - ‖z‖ ≤ |a| * ‖v‖ - |inner ℝ z (‖v‖⁻¹ • v)| :=
      sub_le_sub_left hperturb _
    _ = |a * ‖v‖| - |inner ℝ z (‖v‖⁻¹ • v)| := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg v)]
    _ ≤ |a * ‖v‖ + inner ℝ z (‖v‖⁻¹ • v)| := by
      simpa only [abs_neg, sub_neg_eq_add] using
        abs_sub_abs_le_abs_sub (a * ‖v‖) (-inner ℝ z (‖v‖⁻¹ • v))

/-- Joint continuity on a compact rectangle gives a continuous family of continuous slices. -/
theorem ubc1_rectangle_continuous_slice_map :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (L : ℝ) (G : ℝ → ℝ → V),
      0 < L →
      ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2)
        {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) L ∧ p.2 ∈ Set.Icc (0 : ℝ) 1} →
      ∃ F : ContinuousMap (Set.Icc (0 : ℝ) 1) (ContinuousMap (Set.Icc (0 : ℝ) L) V),
        ∀ (s : Set.Icc (0 : ℝ) 1) (t : Set.Icc (0 : ℝ) L),
          F s t = G (t : ℝ) (s : ℝ) := by
  intro V _ _ L G _hL hG
  let H : ContinuousMap (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) L) V :=
    ⟨fun p => G p.2 p.1,
      hG.comp_continuous
        ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_subtype_val.comp continuous_fst))
        (fun p => ⟨p.2.property, p.1.property⟩)⟩
  exact ⟨H.curry, fun _ _ => rfl⟩

/-- Pasting C¹ families across a matching parameter slice preserves their time-derivative data. -/
theorem concat_horizontal_pasting_data :
    ∀ (r : ℝ) (A B : ℝ → ℝ → Space),
      (Continuous (fun p : ℝ × ℝ => A p.1 p.2) ∧
        Continuous (fun p : ℝ × ℝ => deriv (fun t : ℝ => A t p.2) p.1) ∧
        ∀ s : ℝ, ContDiff ℝ 1 (fun t : ℝ => A t s)) →
      (Continuous (fun p : ℝ × ℝ => B p.1 p.2) ∧
        Continuous (fun p : ℝ × ℝ => deriv (fun t : ℝ => B t p.2) p.1) ∧
        ∀ s : ℝ, ContDiff ℝ 1 (fun t : ℝ => B t s)) →
      (∀ t : ℝ, A t r = B t r) →
      let H : ℝ → ℝ → Space := fun t s => if s ≤ r then A t s else B t s
      Continuous (fun p : ℝ × ℝ => H p.1 p.2) ∧
        Continuous (fun p : ℝ × ℝ => deriv (fun t : ℝ => H t p.2) p.1) ∧
        (∀ s : ℝ, ContDiff ℝ 1 (fun t : ℝ => H t s)) ∧
        ∀ t s : ℝ, deriv (fun x : ℝ => H x s) t =
          if s ≤ r then deriv (fun x : ℝ => A x s) t
          else deriv (fun x : ℝ => B x s) t := by
  rintro r A B ⟨hA, hDA, hAs⟩ ⟨hB, hDB, hBs⟩ hAB
  dsimp only
  have hderiv (t s : ℝ) :
      deriv (fun x : ℝ => if s ≤ r then A x s else B x s) t =
        if s ≤ r then deriv (fun x : ℝ => A x s) t
        else deriv (fun x : ℝ => B x s) t := by
    by_cases hs : s ≤ r <;> simp [hs]
  refine ⟨?_, ?_, ?_, hderiv⟩
  · apply hA.if_le hB continuous_snd continuous_const
    intro p hp
    simpa only [hp] using hAB p.1
  · simp_rw [hderiv]
    apply hDA.if_le hDB continuous_snd continuous_const
    intro p hp
    rw [hp, funext hAB]
  · intro s
    by_cases hs : s ≤ r
    · simpa only [ite_eq_left hs] using hAs s
    · simpa only [ite_eq_right hs] using hBs s

/-- Pulling back a continuous family on the unit strip along a continuous interval-valued map
is continuous. -/
theorem concat_continuous_strip_pullback :
    ∀ (A : ℝ → ℝ → LeanEval.KnotTheory.Quadrisecant.Space) (r : ℝ → ℝ),
      ContinuousOn (fun p : ℝ × ℝ => A p.1 p.2)
        {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1} →
      Continuous r → (∀ s : ℝ, r s ∈ Set.Icc (0 : ℝ) 1) →
      Continuous (fun p : ℝ × ℝ => A p.1 (r p.2)) := by
  intro A r hA hr hrange
  exact hA.comp_continuous (continuous_fst.prodMk (hr.comp continuous_snd))
    (fun p => hrange p.2)

/-- A fixed affine map transports curve derivatives and preserves C¹ regularity. -/
theorem affine_transport_fixed_affine_calculus
    (U W : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : U →L[ℝ] W) (c : W) (f : ℝ → U) :
    (∀ x : ℝ, DifferentiableAt ℝ f x →
      DifferentiableAt ℝ (fun t : ℝ => c + L (f t)) x ∧
        deriv (fun t : ℝ => c + L (f t)) x = L (deriv f x)) ∧
      (ContDiff ℝ 1 f → ContDiff ℝ 1 (fun t : ℝ => c + L (f t))) := by
  constructor
  · intro x hf
    have h := (L.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).const_add c
    exact ⟨h.differentiableAt, h.deriv⟩
  · intro hf
    exact contDiff_const.add (L.contDiff.comp hf)

/-- Evaluation on a strip remains continuous after adding a continuous translation. -/
theorem affine_transport_eval_continuous_on_strip
    (U W : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J : Set ℝ) (f : ℝ × ℝ → U) (H : ℝ × U → W)
    (hf : ContinuousOn f {p : ℝ × ℝ | p.2 ∈ J})
    (hH : ContinuousOn H {q : ℝ × U | q.1 ∈ J}) :
    ContinuousOn (fun p : ℝ × ℝ => H (p.2, f p)) {p : ℝ × ℝ | p.2 ∈ J} ∧
      (∀ (d : ℝ → W), ContinuousOn d J →
        ContinuousOn (fun p : ℝ × ℝ => d p.2 + H (p.2, f p))
          {p : ℝ × ℝ | p.2 ∈ J}) := by
  -- Both composition domain obligations reduce to the strip hypothesis p.2 ∈ J.
  have hEval : ContinuousOn (fun p : ℝ × ℝ => H (p.2, f p))
      {p : ℝ × ℝ | p.2 ∈ J} :=
    hH.comp (continuous_snd.continuousOn.prodMk hf) (fun _ hp => hp)
  refine ⟨hEval, ?_⟩
  intro d hd
  exact (hd.comp continuous_snd.continuousOn (fun _ hp => hp)).add hEval

/-- Injective affine maps preserve a C¹ family and transport its actual slice derivatives. -/
theorem affine_transport_c1_family
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : ℝ) (P : ℝ → ℝ → V) (b : ℝ → Space) (A : ℝ → (V →L[ℝ] Space))
    (hP : ContinuousOn (fun p : ℝ × ℝ => P p.1 p.2)
        {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1} ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (fun t : ℝ => P t p.2) p.1)
        {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1} ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        ContDiff ℝ 1 (fun t : ℝ => P t s) ∧
        Function.Periodic (fun t : ℝ => P t s) T ∧
        Set.InjOn (fun t : ℝ => P t s) (Set.Ico (0 : ℝ) T) ∧
        ∀ t : ℝ, deriv (fun t : ℝ => P t s) t ≠ 0))
    (hb : ContinuousOn b (Set.Icc (0 : ℝ) 1))
    (hA : ContinuousOn (fun p : ℝ × V => A p.1 p.2)
      {p : ℝ × V | p.1 ∈ Set.Icc (0 : ℝ) 1})
    (hAinj : ∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (A s)) :
    (ContinuousOn (fun p : ℝ × ℝ => b p.2 + A p.2 (P p.1 p.2))
        {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1} ∧
      ContinuousOn (fun p : ℝ × ℝ =>
        deriv (fun t : ℝ => b p.2 + A p.2 (P t p.2)) p.1)
        {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1} ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        ContDiff ℝ 1 (fun t : ℝ => b s + A s (P t s)) ∧
        Function.Periodic (fun t : ℝ => b s + A s (P t s)) T ∧
        Set.InjOn (fun t : ℝ => b s + A s (P t s)) (Set.Ico (0 : ℝ) T) ∧
        ∀ t : ℝ, deriv (fun t : ℝ => b s + A s (P t s)) t ≠ 0)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ,
        deriv (fun z : ℝ => b s + A s (P z s)) t =
          A s (deriv (fun z : ℝ => P z s) t)) := by
  rcases hP with ⟨hPcont, hPderiv, hPslice⟩
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ,
      deriv (fun z : ℝ => b s + A s (P z s)) t =
        A s (deriv (fun z : ℝ => P z s) t) := by
    intro s hs t
    exact ((affine_transport_fixed_affine_calculus V Space
      (A s) (b s) (fun z : ℝ => P z s)).1 t
        ((hPslice s hs).1.differentiable_one t)).2
  refine ⟨⟨?_, ?_, ?_⟩, hderiv⟩
  · exact (affine_transport_eval_continuous_on_strip V Space
      (Set.Icc (0 : ℝ) 1) (fun p : ℝ × ℝ => P p.1 p.2)
      (fun p : ℝ × V => A p.1 p.2) hPcont hA).2 b hb
  · have hcont := (affine_transport_eval_continuous_on_strip V Space
      (Set.Icc (0 : ℝ) 1)
      (fun p : ℝ × ℝ => deriv (fun t : ℝ => P t p.2) p.1)
      (fun p : ℝ × V => A p.1 p.2) hPderiv hA).1
    exact hcont.congr (fun p hp => hderiv p.2 hp p.1)
  · intro s hs
    rcases hPslice s hs with ⟨hPsmooth, hPperiodic, hPinj, hPregular⟩
    refine ⟨(affine_transport_fixed_affine_calculus V Space
      (A s) (b s) (fun t : ℝ => P t s)).2 hPsmooth, ?_, ?_, ?_⟩
    · intro t
      exact congrArg (fun v : V => b s + A s v) (hPperiodic t)
    · intro t₁ ht₁ t₂ ht₂ heq
      exact hPinj ht₁ ht₂ (hAinj s hs (add_left_cancel heq))
    · intro t hzero
      apply hPregular t
      apply hAinj s hs
      rw [map_zero, ← hderiv s hs t]
      exact hzero

end Submission.Seed.Quadrisecant
