import Submission.Lib.PolyhedralPairs
import Submission.Lib.ChartMotion.Radial
import Submission.Lib.ChartMotion.ChartSupport
import Submission.Lib.SquareTubeGeometry.Model

/-! Concentric contractions supported in the open extension of a tube chart. -/

noncomputable section

namespace Submission.Lib.SquareTubeGeometry

open LeanEval.KnotTheory Submission.Lib.PolyhedralTorus Submission.Lib.PolyhedralPairs
  Submission.Lib.ChartMotion Set Filter Topology Metric

/-- Move radius one to radius `s` and fix all radii at and above `R`. -/
theorem exists_radius_change {s R : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hR : 1 < R) :
    ∃ p : ℝ ≃o ℝ, p 0 = 0 ∧ p 1 = s ∧ ∀ t, R ≤ t → p t = t := by
  let c := (1 - s) / (R - 1)
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hs₁) (sub_nonneg.mpr hR.le)
  let f (t : ℝ) := min t (max (s * t) (t + c * (t - R)))
  have hi : StrictMono f := by
    intro x y h
    exact min_lt_min h (max_lt_max (mul_lt_mul_of_pos_left h hs)
      (add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left (sub_le_sub_right h.le _) hc)))
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hleft {t : ℝ} (ht : t ≤ 0) : f t = t := by
    apply min_eq_left
    apply le_trans _ (le_max_left _ _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) (neg_nonneg.mpr ht)]
  have hright (t : ℝ) (ht : R ≤ t) : f t = t :=
    min_eq_left ((le_add_of_nonneg_right (mul_nonneg hc (sub_nonneg.mpr ht))).trans
      (le_max_right _ _))
  have ha : f =ᶠ[atTop] id := (eventually_ge_atTop R).mono hright
  have hb : f =ᶠ[atBot] id := (eventually_le_atBot 0).mono fun _ => hleft
  refine ⟨hi.orderIsoOfSurjective _ (hf.surjective (tendsto_id.congr' ha.symm)
    (tendsto_id.congr' hb.symm)), hleft le_rfl, ?_, hright⟩
  change min 1 (max (s * 1) (1 + c * (1 - R))) = s
  have he : c * (1 - R) = -(1 - s) := by
    rw [show 1 - R = -(R - 1) by ring, mul_neg, div_mul_cancel₀ _ (sub_ne_zero.mpr hR.ne')]
  simp [he, min_eq_right hs₁]

def chartLevel {D : Set R3} (e : Chart D) (r : ℝ) := e.coord '' sublevel r

theorem chart_room {D : Set R3} (e : Chart D) :
    ∃ R : ℝ, 1 < R ∧ R < 2 ∧ sublevel R ⊆ e.coord.source ∧
      chartLevel e R ⊆ interior D := by
  obtain ⟨R, hR, h₂, hsub⟩ := exists_thicker_sublevel (r := 1) (by norm_num)
    (e.coord.isOpen_inter_preimage isOpen_interior)
    (fun x hx => ⟨e.definedOn hx, e.inside ⟨x,hx,rfl⟩⟩)
  exact ⟨R, hR, h₂, fun _ h => (hsub h).1, Set.image_subset_iff.mpr fun _ h => (hsub h).2⟩

theorem chartLevel_small {D : Set R3} (e : Chart D) {U : Set R3} (hU : IsOpen U)
    (hmark : e.mark ⊆ U) : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ chartLevel e s ⊆ U := by
  obtain ⟨t, ht, _, hsub⟩ := exists_thicker_sublevel (r := 0) (by norm_num)
    (e.coord.isOpen_inter_preimage hU)
    (fun x hx => ⟨e.definedOn (sublevel_mono zero_le_one hx),
      hmark ⟨x,sublevel_zero ▸ hx,rfl⟩⟩)
  refine ⟨min t (1/2), lt_min ht (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    Set.image_subset_iff.mpr fun _ hx => (hsub (sublevel_mono (min_le_left _ _) hx)).2⟩

theorem core_inside_chartLevel {D : Set R3} (e : Chart D) {s : ℝ} (hs : 0 < s)
    (hs₁ : s ≤ 1) : e.mark ⊆ interior (chartLevel e s) := by
  let U := {x | depth x < s}
  have ho : IsOpen U := isOpen_lt continuous_depth continuous_const
  have hsub : U ⊆ sublevel s := fun x hx => (show depth x < s from hx).le
  have Uo := e.coord.isOpen_image_of_subset_source ho ((hsub.trans (sublevel_mono hs₁)).trans e.definedOn)
  apply Set.Subset.trans _ (interior_maximal (image_mono hsub) Uo)
  exact image_mono fun x (hx : depth x = 0) => (hx.trans_lt hs : depth x < s)

/-- Restrict an ambient homeomorphism supported in the interior of a set. -/
theorem restrict_interior_support {D : Set R3} (a : R3 ≃ₜ R3)
    (hfix : EqOn a id (interior D)ᶜ) :
    ∃ g : D ≃ₜ D, FixesBoundary g ∧ ∀ x : D, (g x).val = a x.val := by
  have hD (x : R3) : x ∈ D ↔ a x ∈ D := by
    by_cases h : x ∈ D
    · refine iff_of_true h ?_
      by_contra hn
      have h' : a x ∉ interior D := fun hh => hn (interior_subset hh)
      have he : a (a x) = a x := hfix h'
      exact hn ((a.injective he).symm ▸ h)
    · have h' : x ∉ interior D := fun hh => h (interior_subset hh)
      rw [show a x = x from hfix h']
  exact ⟨a.subtype hD, fun x hx => Subtype.ext (hfix hx.2), fun _ => rfl⟩

/-- A boundary-fixed homeomorphism carries an entire tube onto any of its
smaller positive concentric tubes and fixes its core pointwise. -/
theorem shrink_chart {D : Set R3} (e : Chart D) {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    ∃ g : D ≃ₜ D, FixesBoundary g ∧ Carries g e.carrier (chartLevel e s) ∧
      ∀ x : D, x.val ∈ e.mark → g x = x := by
  obtain ⟨R, h₁R, hR, hdef, hinside⟩ := chart_room e
  obtain ⟨p, h₀, h₁, hp⟩ := exists_radius_change hs hs₁ h₁R
  let a := (Homeomorph.refl Square).prodCongr (radialHomeomorph (E := Plane) p h₀)
  let c := squareChart.trans e.coord
  have hc {q : Square × Plane} (hq : q ∈ productDisk R) : q ∈ c.source :=
    ⟨productDisk_source hR hq, hdef (squareChart_image_disk hR ▸ mem_image_of_mem _ hq)⟩
  have ha : EqOn a id (productDisk R)ᶜ := by
    intro q hq
    have hr : R ≤ ‖q.2‖ := le_of_not_ge (fun h => hq ⟨trivial, mem_closedBall_zero_iff.mpr h⟩)
    exact Prod.ext rfl (radialHomeomorph_of_fixed p h₀ (hp _ hr))
  obtain ⟨b, hb, hfix⟩ := transport_compact_support c a (productDisk R) (productDisk_compact R)
    (fun _ => hc) ha
  have heq {r : ℝ} (hr : r < 2) : c '' productDisk r = chartLevel e r := by
    rw [chartLevel, ← squareChart_image_disk hr, Set.image_image]
    rfl
  have hfix' : EqOn b id (interior D)ᶜ := hfix.mono (compl_subset_compl.mpr ((heq hR) ▸ hinside))
  obtain ⟨g, hg, hgb⟩ := restrict_interior_support b hfix'
  have hmon {r : ℝ} (hr : r ≤ R) : productDisk r ⊆ productDisk R :=
    fun q hq => ⟨trivial, closedBall_subset_closedBall hr hq.2⟩
  have hbim : b '' e.carrier = chartLevel e s := by
    change b '' chartLevel e 1 = _
    rw [← heq (by norm_num : (1 : ℝ) < 2), ← heq (hs₁.trans_lt (by norm_num : (1 : ℝ) < 2))]
    ext y
    constructor
    · rintro ⟨_, ⟨q,hq,rfl⟩,rfl⟩
      refine ⟨a q, ⟨trivial, mem_closedBall_zero_iff.mpr ?_⟩, (hb q (hc (hmon h₁R.le hq))).symm⟩
      change ‖radialHomeomorph p h₀ q.2‖ ≤ s
      rw [norm_radialHomeomorph, ← h₁]
      exact p.monotone (mem_closedBall_zero_iff.mp hq.2)
    · rintro ⟨q,hq,rfl⟩
      let q' := a.symm q
      have hq' : q' ∈ productDisk 1 := by
        have hn := norm_radialHomeomorph p h₀ q'.2
        change ‖(a q').2‖ = _ at hn
        rw [a.apply_symm_apply] at hn
        refine ⟨trivial, mem_closedBall_zero_iff.mpr (p.le_iff_le.mp ?_)⟩
        rw [← hn, h₁]
        exact mem_closedBall_zero_iff.mp hq.2
      exact ⟨c q', ⟨q',hq',rfl⟩, (hb q' (hc (hmon h₁R.le hq'))).trans (congrArg c (a.apply_symm_apply q))⟩
  refine ⟨g, hg, fun x => ?_, ?_⟩
  · rw [hgb, ← hbim, b.injective.mem_set_image]
  · intro x hx
    have he0 : c '' productDisk 0 = e.mark := (heq (by norm_num)).trans (by rw [chartLevel, sublevel_zero]; rfl)
    obtain ⟨q, hq, hqx⟩ := he0 ▸ hx
    apply Subtype.ext
    rw [hgb, ← hqx, hb q (hc (hmon (zero_le_one.trans h₁R.le) hq))]
    have hn := le_antisymm (mem_closedBall_zero_iff.mp hq.2) (norm_nonneg q.2)
    exact congrArg c (Prod.ext rfl (radialHomeomorph_of_fixed p h₀ (by rwa [hn])))

end Submission.Lib.SquareTubeGeometry
