-- Adapted from: here:o014
import Submission.Lib.ChartMotion.ChartSupport
import Submission.Lib.ChartMotion.Radial
import Submission.Lib.TorusMotion.Bounded

namespace Submission.Lib.GermLocalization

open Function Set Metric Filter Topology
open Submission.Lib.ChartMotion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- Compress a compact set into a ball, fixing the concentric inner closed
ball and every point sufficiently far away. -/
theorem squeeze_into_ball (c : E) {a R : ℝ} (ha : 0 ≤ a) (haR : a < R)
    {K : Set E} (hK : IsCompact K) :
    ∃ (u : E ≃ₜ E) (S : Set E), IsCompact S ∧ EqOn u id Sᶜ ∧
      EqOn u id (closedBall c a) ∧ MapsTo u K (ball c R) := by
  obtain ⟨D, hD, hKD⟩ := hK.isBounded.subset_closedBall_lt 0 c
  let t := min 1 ((R-a)/(2*D))
  have ht : 0 < t := lt_min one_pos (div_pos (sub_pos.mpr haR) (by positivity))
  have ht₁ : t ≤ 1 := min_le_left _ _
  have htd : t * (2*D) ≤ R-a :=
    (le_div_iff₀ (by positivity : 0 < 2*D)).mp (min_le_right _ _)
  let B := 2*D + 1
  let q (s : ℝ) := min s (max (a + t*(s-a)) (2*s-B))
  have qlo {s : ℝ} (hs : s ≤ a) : q s = s := by
    apply min_eq_left
    apply le_trans _ (le_max_left _ _)
    nlinarith [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr hs)]
  have qhi {s : ℝ} (hs : B ≤ s) : q s = s :=
    min_eq_left (le_trans (by linarith : s ≤ 2*s-B) (le_max_right _ _))
  have qi : StrictMono q := fun x y h =>
    min_lt_min h (max_lt_max (add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h a) ht) a)
      (by linarith))
  have qc : Continuous q := by dsimp [q]; fun_prop
  have qtop : q =ᶠ[atTop] id := by filter_upwards [eventually_ge_atTop B] with s hs using qhi hs
  have qbot : q =ᶠ[atBot] id := by filter_upwards [eventually_le_atBot a] with s hs using qlo hs
  let p := qi.orderIsoOfSurjective q (qc.surjective (tendsto_id.congr' qtop.symm)
    (tendsto_id.congr' qbot.symm))
  let v : E ≃ₜ E := radialHomeomorph p (qlo ha)
  let u := (Homeomorph.addRight (-c)).trans (v.trans (Homeomorph.addRight c))
  have ueq {x : E} (h : q (dist x c) = dist x c) : u x = x := by
    have hv : v (x - c) = x - c := radialHomeomorph_of_fixed p (qlo ha)
      (by change q ‖x-c‖ = ‖x-c‖; simpa only [dist_eq_norm] using h)
    change v (x + -c) + c = x
    rw [← sub_eq_add_neg, hv, sub_add_cancel]
  refine ⟨u, closedBall c B, isCompact_closedBall _ _, ?_, ?_, ?_⟩
  · exact fun x hx => ueq (qhi (le_of_not_ge hx))
  · exact fun x hx => ueq (qlo hx)
  · intro x hx
    have hnorm : ‖x-c‖ ≤ D := by simpa only [mem_closedBall, dist_eq_norm] using hKD hx
    have hleft : a + t*(‖x-c‖-a) < R := by
      nlinarith [mul_le_mul_of_nonneg_left hnorm ht.le, mul_nonneg ht.le ha]
    have hright : 2*‖x-c‖-B < R := by dsimp [B]; linarith
    change dist (v (x + -c) + c) c < R
    rw [dist_eq_norm, add_sub_cancel_right, ← sub_eq_add_neg, show ‖v (x-c)‖ = q ‖x-c‖ from norm_radialHomeomorph p _ _]
    exact (min_le_right _ _).trans_lt (max_lt hleft hright)

/-- Compress a prescribed compact set into a neighborhood of one point. -/
private theorem shrink_compact_to_nhds {K U : Set E} (hK : IsCompact K) {c : E}
    (hU : U ∈ 𝓝 c) :
    ∃ (u : E ≃ₜ E) (S : Set E), IsCompact S ∧ EqOn u id Sᶜ ∧ MapsTo u K U := by
  obtain ⟨d, hd, hdU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨u, S, hS, hu, -, hmap⟩ := squeeze_into_ball c le_rfl hd hK
  exact ⟨u, S, hS, hu, fun x hx => hdU (hmap hx)⟩

/-- If a global homeomorphism agrees with the identity near one point, then it
agrees on any compact set with a compactly supported homeomorphism. -/
private theorem localize_fixed_germ (f : E ≃ₜ E) {c : E} (hf : ⇑f =ᶠ[𝓝 c] id)
    (K : Set E) (hK : IsCompact K) :
    ∃ (g : E ≃ₜ E) (L : Set E), IsCompact L ∧ EqOn g id Lᶜ ∧ EqOn g f K := by
  obtain ⟨u, S, hS, hu, hnear⟩ := shrink_compact_to_nhds hK hf
  let g : E ≃ₜ E := u.trans ((f.symm.trans u.symm).trans f)
  refine ⟨g, S ∪ f '' S, hS.union (hS.image f.continuous), ?_, ?_⟩
  · intro x hx
    have h₁ : u x = x := hu (fun hs => hx (Or.inl hs))
    have h₂ : u (f.symm x) = f.symm x := hu (fun hs =>
      hx (Or.inr ⟨f.symm x, hs, f.apply_symm_apply x⟩))
    change f (u.symm (f.symm (u x))) = x
    rw [h₁, ← h₂, u.symm_apply_apply, f.apply_symm_apply]
  · intro x hx
    have hu₁ : f (u x) = u x := hnear hx
    have hu₂ : f.symm (u x) = u x := f.injective ((f.apply_symm_apply _).trans hu₁.symm)
    change f (u.symm (f.symm (u x))) = f x
    rw [hu₂, u.symm_apply_apply]

/-- A bounded-displacement realization of the germ at just one point gives a
compactly supported realization of the entire homeomorphism on any compact set.
The point need not belong to that set. -/
theorem localize_of_bounded_germ (f b : E ≃ₜ E) {c : E} (hfb : ⇑f =ᶠ[𝓝 c] ⇑b)
    {C : ℝ} (hb : ∀ x, ‖b x - x‖ ≤ C) (K : Set E) (hK : IsCompact K) :
    ∃ (g : E ≃ₜ E) (L : Set E), IsCompact L ∧ EqOn g id Lᶜ ∧ EqOn g f K := by
  let a := f.trans b.symm
  have ha : ⇑a =ᶠ[𝓝 c] id := by
    filter_upwards [hfb] with x hx
    change b.symm (f x) = x
    rw [hx, b.symm_apply_apply]
  obtain ⟨g, S, hS, hg, hga⟩ := localize_fixed_germ a ha K hK
  obtain ⟨v, T, hT, hv, hvb⟩ :=
    TorusMotion.localize_bounded_displacement b (g '' K) (hK.image g.continuous) hb
  refine ⟨g.trans v, S ∪ T, hS.union hT, ?_, ?_⟩
  · intro x hx
    change v (g x) = x
    rw [show g x = x from hg (fun h => hx (Or.inl h))]
    exact hv (fun h => hx (Or.inr h))
  · intro x hx
    change v (g x) = f x
    rw [hvb (mem_image_of_mem g hx), hga hx]
    exact b.apply_symm_apply _

omit [NormedSpace ℝ E] [ProperSpace E] in
private theorem bound_of_compact_support (g : E ≃ₜ E) {L : Set E} (hL : IsCompact L)
    (hg : EqOn g id Lᶜ) : ∃ C : ℝ, ∀ x, ‖g x - x‖ ≤ C := by
  obtain ⟨D, hD⟩ := hL.exists_bound_of_continuousOn (g.continuous.sub continuous_id).continuousOn
  refine ⟨max D 0, fun x => ?_⟩
  by_cases hx : x ∈ L
  · exact (hD x hx).trans (le_max_left _ _)
  · rw [hg hx, id_eq, sub_self, norm_zero]
    exact le_max_right _ _

/-- A compactly supported endpoint motion with both marked compact sets in an
open ball can be realized with compact support inside that same ball. -/
theorem restrict_support_to_ball (g : E ≃ₜ E) {L K : Set E} (hL : IsCompact L)
    (hg : EqOn g id Lᶜ) (hK : IsCompact K) (c : E) {R : ℝ} (hR : 0 < R)
    (hIn : K ∪ g '' K ⊆ ball c R) :
    ∃ (v : E ≃ₜ E) (S : Set E), IsCompact S ∧ S ⊆ ball c R ∧ EqOn v id Sᶜ ∧ EqOn v g K := by
  let A := (K ∪ g '' K) ∪ {c}
  have hA : IsCompact A := (hK.union (hK.image g.continuous)).union (isCompact_singleton (X := E))
  have hc : c ∈ A := Or.inr (mem_singleton c)
  have hAB : A ⊆ ball c R := union_subset hIn (singleton_subset_iff.mpr (mem_ball_self hR))
  obtain ⟨z, hz, hzmax⟩ := hA.exists_isMaxOn ⟨c, hc⟩ (continuous_id.dist continuous_const).continuousOn
  have ha : A ⊆ closedBall c (dist z c) := fun x hx => hzmax hx
  obtain ⟨w, _, _, _, hfix, hmap⟩ := squeeze_into_ball c dist_nonneg (hAB hz) hL
  refine ⟨(w.symm.trans g).trans w, w '' L, hL.image w.continuous, image_subset_iff.mpr hmap, ?_, ?_⟩
  · intro x hx
    have hn : w.symm x ∉ L := fun hy => hx ⟨w.symm x, hy, w.apply_symm_apply x⟩
    change w (g (w.symm x)) = x
    rw [hg hn, id_eq, w.apply_symm_apply]
  · intro x hx
    have wx : w x = x := hfix (ha (Or.inl (Or.inl hx)))
    have wy : w (g x) = g x := hfix (ha (Or.inl (Or.inr (mem_image_of_mem g hx))))
    change w (g (w.symm x)) = g x
    rw [w.symm_apply_eq.mpr wx.symm, wy]

/-- A bounded-displacement map in local coordinates determines a bounded
realization in the ambient space. A chart ball need only contain the point
and its image. The coordinate change can be an arbitrary open chart. -/
theorem bounded_germ_in_chart {F : Type*} [NormedAddCommGroup F]
    (e : OpenPartialHomeomorph E F) (f : F ≃ₜ F) (b : E ≃ₜ E) (c : E) {R C : ℝ}
    (hR : 0 < R) (hB : ball c R ⊆ e.source) (hbc : b c ∈ ball c R)
    (hb : ∀ x, ‖b x-x‖ ≤ C) (hfb : ∀ᶠ x in 𝓝 c, f (e x) = e (b x)) :
    ∃ (u : F ≃ₜ F) (D : ℝ), (∀ y, ‖u y-y‖ ≤ D) ∧ ⇑f =ᶠ[𝓝 (e c)] ⇑u := by
  have near : ball c R ∩ b ⁻¹' ball c R ∈ 𝓝 c :=
    inter_mem (ball_mem_nhds _ hR) (b.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hbc))
  obtain ⟨r, hr, hnear⟩ := Metric.mem_nhds_iff.mp near
  let K := closedBall c (r/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hkball : K ⊆ ball c r := closedBall_subset_ball (half_lt_self hr)
  obtain ⟨g, L, hL, hg, hgb⟩ := TorusMotion.localize_bounded_displacement b K hK hb
  have hin : K ∪ g '' K ⊆ ball c R := by
    apply union_subset
    · exact fun x hx => (hnear (hkball hx)).1
    · rintro y ⟨x, hx, rfl⟩
      rw [hgb hx]
      exact (hnear (hkball hx)).2
  obtain ⟨v, S, hS, hSB, hv, hvg⟩ := restrict_support_to_ball g hL hg hK c hR hin
  obtain ⟨u, hu, hufix⟩ := transport_compact_support e v S hS (hSB.trans hB) hv
  have hcpt := hS.image_of_continuousOn (e.continuousOn.mono (hSB.trans hB))
  obtain ⟨D, hD⟩ := bound_of_compact_support u hcpt hufix
  refine ⟨u, D, hD, ?_⟩
  rw [← e.map_nhds_eq (hB (mem_ball_self hR))]
  apply eventually_map.mpr
  filter_upwards [hfb, closedBall_mem_nhds c (half_pos hr)] with x hx hxK
  rw [hx, hu x (hB (hin (Or.inl hxK))), hvg hxK, hgb hxK]

/-- Along a connected parameter space it suffices to realize one germ of every
short increment by a bounded-displacement homeomorphism. The germ may be
chosen at a different point for each increment. -/
theorem localize_of_germ_increments {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (H : T → E ≃ₜ E) (hlocal : ∀ t, ∀ᶠ s in 𝓝 t,
      ∃ (c : E) (b : E ≃ₜ E) (C : ℝ), (∀ x, ‖b x-x‖ ≤ C) ∧
        ⇑((H t).symm.trans (H s)) =ᶠ[𝓝 c] ⇑b)
    (t s : T) (K : Set E) (hK : IsCompact K) :
    ∃ (g : E ≃ₜ E) (L : Set E), IsCompact L ∧ EqOn g id Lᶜ ∧ EqOn (g ∘ H t) (H s) K := by
  apply TorusMotion.localize_of_bounded_increments (fun t => ⇑(H t)) K _ t s
    (hK.image (H t).continuous)
  intro i
  filter_upwards [hlocal i] with j hj
  obtain ⟨c, b, C, hb, heq⟩ := hj
  obtain ⟨g, L, hL, hg, hGj⟩ := localize_of_bounded_germ _ b heq hb ((H i) '' K)
    (hK.image (H i).continuous)
  obtain ⟨D, hD⟩ := bound_of_compact_support g hL hg
  refine ⟨g, D, hD, fun x hx => ?_⟩
  change g (H i x) = H j x
  rw [hGj (mem_image_of_mem _ hx), Homeomorph.trans_apply, (H i).symm_apply_apply]

end Submission.Lib.GermLocalization
