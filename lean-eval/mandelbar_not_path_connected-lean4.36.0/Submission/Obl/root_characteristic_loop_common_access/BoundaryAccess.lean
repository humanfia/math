import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.RootSectors

open Set Filter Topology Function Metric
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

/-- The radial extension is constant in the radial variable below the unit circle. -/
noncomputable def radialExtension (φ : ℂ → ℂ) (u : ℝ × Circle) : ℂ :=
  if 1 < u.1 then φ ((u.1 : ℂ) * (u.2 : ℂ)) else externalLanding φ u.2

lemma UniformRadialLanding.continuousAt_radialExtension_boundary {φ : ℂ → ℂ}
    (h : UniformRadialLanding φ) (hφ : ContinuousOn φ {w : ℂ | 1 < ‖w‖})
    (ξ : Circle) : ContinuousAt (radialExtension φ) (1, ξ) := by
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨τ, hτ, hτbound⟩ := h.estimate (show 0 < ε / 2 by positivity)
  obtain ⟨δ, hδ, hδbound⟩ := Metric.continuousAt_iff.mp
    (h.continuous_externalLanding hφ).continuousAt (ε / 2) (by positivity)
  refine ⟨min τ δ, lt_min hτ hδ, fun {u} hu => ?_⟩
  have hrad : |u.1 - 1| < τ := by
    exact (le_max_left (dist u.1 1) (dist u.2 ξ)).trans_lt (hu.trans_le (min_le_left _ _))
  have hang : dist u.2 ξ < δ :=
    (le_max_right (dist u.1 1) (dist u.2 ξ)).trans_lt (hu.trans_le (min_le_right _ _))
  have hbd := hδbound hang
  have h0 : radialExtension φ (1, ξ) = externalLanding φ ξ := by simp [radialExtension]
  rw [h0]
  by_cases hr : 1 < u.1
  · rw [radialExtension, ite_eq_left hr]
    have hr' : u.1 < 1 + τ := by linarith [le_abs_self (u.1 - 1)]
    calc dist (φ ((u.1 : ℂ) * (u.2 : ℂ))) (externalLanding φ ξ) ≤
        dist (φ ((u.1 : ℂ) * (u.2 : ℂ))) (externalLanding φ u.2) +
          dist (externalLanding φ u.2) (externalLanding φ ξ) := dist_triangle _ _ _
      _ < ε := by linarith [hτbound u.2 u.1 ⟨hr, hr'⟩]
  · simpa [radialExtension, hr] using hbd.trans (show ε / 2 < ε by linarith)

lemma UniformRadialLanding.continuousOn_radialExtension {φ : ℂ → ℂ}
    (h : UniformRadialLanding φ) (hφ : ContinuousOn φ {w : ℂ | 1 < ‖w‖}) :
    ContinuousOn (radialExtension φ) (Ici (1 : ℝ) ×ˢ (univ : Set Circle)) := by
  intro u hu
  rcases eq_or_lt_of_le (show 1 ≤ u.1 from hu.1) with he | he
  · obtain ⟨r, ξ⟩ := u
    dsimp at he
    subst r
    exact (h.continuousAt_radialExtension_boundary hφ ξ).continuousWithinAt
  · have hn : 1 < ‖(u.1 : ℂ) * (u.2 : ℂ)‖ := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans he)]
      exact he
    have hc : ContinuousAt (fun v : ℝ × Circle => φ ((v.1 : ℂ) * (v.2 : ℂ))) u :=
      ContinuousAt.comp (f := fun v : ℝ × Circle => (v.1 : ℂ) * (v.2 : ℂ))
        (hφ.continuousAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hn))
        (by fun_prop)
    apply (hc.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds he] with v hv
    simp only [radialExtension, ite_eq_left hv]

lemma BoettcherData.tendsto_norm_of_escaping_tendsto {c p : ℂ}
    {b : OpenPartialHomeomorph ℂ ℂ} (hb : BoettcherData c b)
    {α : Type*} {l : Filter α} {w : α → ℂ}
    (hp : p ∈ filledSet c) (hw : ∀ᶠ i in l, w i ∉ filledSet c)
    (ht : Tendsto w l (𝓝 p)) : Tendsto (fun i => ‖b (w i)‖) l (𝓝 (1 : ℝ)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hw] with i hi
    exact ha.trans (hb.norm_gt_one (hb.source.symm ▸ hi))
  · intro a ha
    obtain ⟨ε, hε, hfar⟩ := hb.inverse_far (a - 1) (by linarith)
    filter_upwards [hw, ht (ball_mem_nhds p hε)] with i hi hid
    have hs : w i ∈ b.source := hb.source.symm ▸ hi
    by_contra hn
    have hbound := hfar (b (w i)) (by linarith [not_lt.mp hn])
    rw [b.left_inv hs] at hbound
    have := infDist_le_dist_of_mem hp (x := w i)
    change dist (w i) p < ε at hid
    linarith

/-- The external directions of a sequence approaching a filled point have a
subsequence which converges to a ray landing at precisely that point. -/
lemma BoettcherData.landing_direction_subseq {c p : ℂ}
    {b : OpenPartialHomeomorph ℂ ℂ} (hb : BoettcherData c b)
    (hl : UniformRadialLanding b.symm) {w : ℕ → ℂ}
    (hp : p ∈ filledSet c) (hw : ∀ n, w n ∉ filledSet c)
    (ht : Tendsto w atTop (𝓝 p)) :
    ∃ (ξ : Circle) (v : ℕ → ℕ), StrictMono v ∧
      Tendsto (fun n => externalDirection b (w (v n))) atTop (𝓝 ξ) ∧
      externalLanding b.symm ξ = p := by
  obtain ⟨ξ, v, hv, hξ⟩ := CompactSpace.tendsto_subseq (fun n => externalDirection b (w n))
  have hr := (hb.tendsto_norm_of_escaping_tendsto hp (Eventually.of_forall hw) ht).comp
    hv.tendsto_atTop
  have hpairs : Tendsto (fun n => (‖b (w (v n))‖, externalDirection b (w (v n))))
      atTop (𝓝 (1, ξ)) := hr.prodMk_nhds hξ
  have hlim := (hl.continuousAt_radialExtension_boundary hb.inverse_continuousOn ξ).tendsto.comp
    hpairs
  have he (n : ℕ) : radialExtension b.symm
      (‖b (w (v n))‖, externalDirection b (w (v n))) = w (v n) := by
    have hs : w (v n) ∈ b.source := hb.source.symm ▸ hw (v n)
    rw [radialExtension, ite_eq_left (hb.norm_gt_one hs), externalDirection_decompose, b.left_inv hs]
  change Tendsto (fun n => radialExtension b.symm
    (‖b (w (v n))‖, externalDirection b (w (v n)))) atTop
    (𝓝 (radialExtension b.symm (1, ξ))) at hlim
  simp only [he] at hlim
  simp only [radialExtension, lt_self_iff_false, ite_false] at hlim
  exact ⟨ξ, v, hv, hξ, tendsto_nhds_unique hlim (ht.comp hv.tendsto_atTop)⟩

/-- A boundary point is accessible from the specified escaping component.
Uniform landing supplies a connected angular sector in a local inverse chart;
a convergent sequence from the component identifies the component of that sector. -/
lemma RepellingData.accessible_of_frontier_component {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    {b : OpenPartialHomeomorph ℂ ℂ} (h : RepellingData c ψ R)
    (hb : BoettcherData c b) (hl : UniformRadialLanding b.symm)
    (hc : c ∈ interior (filledSet c)) {a p : ℂ}
    (hp : p ∈ frontier (pathComponentIn (escapingCoordinates c ψ R) a)) :
    Accessible (pathComponentIn (escapingCoordinates c ψ R) a) p := by
  let : LocallyPathConnectedSpace Circle :=
    (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
      Circle.exp_surjective).locallyPathConnectedSpace
  let E := escapingCoordinates c ψ R
  let L := repellingExtension c ψ R
  have hpE : p ∈ frontier E := by
    refine ⟨closure_mono pathComponentIn_subset hp.1, ?_⟩
    rw [h.escapingCoordinates_open.interior_eq]
    exact disjoint_left.mp (frontier_pathComponentIn_disjoint h.escapingCoordinates_open a) hp
  have hpK : L p ∈ filledSet c :=
    (isClosed_filledSet c).frontier_subset (h.extension_mem_frontier hpE)
  obtain ⟨q, hq0, hqA, hqr, hql⟩ := h.extension_local_inverse
    (h.extension_frontier_not_critical_orbit hc hpE)
  obtain ⟨ε, hε, hεq⟩ := Metric.eventually_nhds_iff.mp (hqA.eventually_analyticAt.and hqr)
  obtain ⟨w, hw, hwt⟩ := mem_closure_iff_seq_limit.mp hp.1
  have hwE (n : ℕ) : w n ∈ E := pathComponentIn_subset (hw n)
  have hwK (n : ℕ) : L (w n) ∉ filledSet c := by
    simpa only [E, L, h.escapingCoordinates_eq_preimage, mem_preimage, mem_compl_iff] using hwE n
  have hLt : Tendsto (fun n => L (w n)) atTop (𝓝 (L p)) :=
    h.extension_differentiable.continuous.continuousAt.tendsto.comp hwt
  obtain ⟨ξ, v, hv, hξt, hξp⟩ := hb.landing_direction_subseq hl hpK hwK hLt
  have hrt : Tendsto (fun n => ‖b (L (w (v n)))‖) atTop (𝓝 (1 : ℝ)) :=
    (hb.tendsto_norm_of_escaping_tendsto hpK (Eventually.of_forall hwK) hLt).comp hv.tendsto_atTop
  have hV : {u : ℝ × Circle | radialExtension b.symm u ∈ ball (L p) ε} ∈ 𝓝 (1, ξ) := by
    have ht := (hl.continuousAt_radialExtension_boundary hb.inverse_continuousOn ξ).tendsto
    have he : radialExtension b.symm (1, ξ) = L p := by simp [radialExtension, hξp]
    rw [he] at ht
    exact ht (ball_mem_nhds _ hε)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hV
  obtain ⟨d, hd, hdA⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨V, ⟨hVn, hVpc⟩, hVB⟩ := (path_connected_basis ξ).mem_iff.mp hB
  have hξV : ξ ∈ V := mem_of_mem_nhds hVn
  let S : Set (ℝ × Circle) := Ioo 1 (1 + d) ×ˢ V
  have hS (u : ℝ × Circle) (hu : u ∈ S) : radialExtension b.symm u ∈ ball (L p) ε := by
    apply hAB
    refine ⟨hdA ?_, hVB hu.2⟩
    change |u.1 - 1| < d
    rw [abs_of_pos (sub_pos.mpr hu.1.1)]
    linarith [hu.1.2]
  have hSpc : IsPathConnected S :=
    (convex_Ioo (1 : ℝ) (1 + d)).isPathConnected
      ⟨1 + d / 2, by constructor <;> linarith⟩ |>.prod hVpc
  let F : ℝ × Circle → ℂ := fun u => q (radialExtension b.symm u)
  have hFc : ContinuousOn F S := by
    have hqc : ContinuousOn q (ball (L p) ε) :=
      fun x hx => (hεq hx).1.continuousAt.continuousWithinAt
    exact hqc.comp ((hl.continuousOn_radialExtension hb.inverse_continuousOn).mono
      (fun u hu => ⟨hu.1.1.le, mem_univ _⟩)) hS
  have hFE : MapsTo F S E := by
    intro u hu
    change F u ∈ escapingCoordinates c ψ R
    rw [h.escapingCoordinates_eq_preimage]
    change repellingExtension c ψ R (q (radialExtension b.symm u)) ∉ filledSet c
    rw [(hεq (hS u hu)).2]
    rw [radialExtension, ite_eq_left hu.1.1]
    apply hb.inverse_mapsTo
    change 1 < ‖(u.1 : ℂ) * (u.2 : ℂ)‖
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans hu.1.1)]
    exact hu.1.1
  have hevR : ∀ᶠ n in atTop, ‖b (L (w (v n)))‖ < 1 + d :=
    hrt (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + d))
  have hevV : ∀ᶠ n in atTop, externalDirection b (L (w (v n))) ∈ V := hξt hVn
  have hevQ : ∀ᶠ n in atTop, q (L (w (v n))) = w (v n) :=
    (hwt.comp hv.tendsto_atTop) hql
  obtain ⟨N, hNR, hNV, hNQ⟩ := (hevR.and (hevV.and hevQ)).exists
  let uN : ℝ × Circle := (‖b (L (w (v N)))‖, externalDirection b (L (w (v N))))
  have hNu : uN ∈ S :=
    ⟨⟨hb.norm_gt_one (hb.source.symm ▸ hwK (v N)), hNR⟩, hNV⟩
  have hNF : F uN = w (v N) := by
    dsimp only [F, uN]
    rw [radialExtension, ite_eq_left (hb.norm_gt_one (hb.source.symm ▸ hwK (v N))),
      externalDirection_decompose, b.left_inv (hb.source.symm ▸ hwK (v N)), hNQ]
  have hFC : F '' S ⊆ pathComponentIn E a := by
    intro y hy
    have hj := (hSpc.image' hFc).joinedIn (F uN) (mem_image_of_mem F hNu) y hy
    have hjE : JoinedIn E (F uN) y := hj.mono hFE.image_subset
    rw [hNF] at hjE
    exact (hw (v N)).trans hjE
  obtain ⟨δ, hδ0, hδ⟩ := hl.radial_access hb.inverse_continuousOn ξ
  let t : unitInterval := ⟨min (d / 2) (1 / 2),
    le_min (by linarith) (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  have ht0 : (0 : ℝ) < t := lt_min (by linarith) (by norm_num)
  have htd : (t : ℝ) < d := (min_le_left _ _).trans_lt (by linarith)
  have hts {s : unitInterval} (hs : s ≠ 0) : t * s ≠ 0 :=
    unitInterval.coe_ne_zero.mp (mul_ne_zero (ne_of_gt ht0) (unitInterval.coe_ne_zero.mpr hs))
  have hrads (s : unitInterval) (hs : s ≠ 0) :
      (1 + ((t * s : unitInterval) : ℝ), ξ) ∈ S := by
    have hspos : (0 : ℝ) < s :=
      unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hs)
    refine ⟨⟨?_, ?_⟩, hξV⟩
    · change 1 < 1 + (t : ℝ) * (s : ℝ)
      nlinarith [mul_pos ht0 hspos]
    · change 1 + (t : ℝ) * (s : ℝ) < 1 + d
      nlinarith [s.2.2]
  have hδV (s : unitInterval) : δ (t * s) ∈ ball (L p) ε := by
    by_cases hs : s = 0
    · simp only [hs, mul_zero, hδ0, hξp]
      exact mem_ball_self hε
    · rw [hδ _ (hts hs)]
      have hh := hS (1 + ((t * s : unitInterval) : ℝ), ξ) (hrads s hs)
      rwa [radialExtension, ite_eq_left (hrads s hs).1.1] at hh
  let γ : C(unitInterval, ℂ) :=
    ⟨fun s => q (δ (t * s)), continuous_iff_continuousAt.mpr fun s =>
      ContinuousAt.comp (f := fun u : unitInterval => δ (t * u))
        ((hεq (hδV s)).1.continuousAt)
        ((δ.continuous.comp (continuous_const.mul continuous_id)).continuousAt)⟩
  refine ⟨γ, ?_, fun s hs => ?_⟩
  · change q (δ (t * 0)) = p
    rw [mul_zero, hδ0, hξp]
    exact hq0
  · apply hFC
    refine ⟨(1 + ((t * s : unitInterval) : ℝ), ξ), hrads s hs, ?_⟩
    change q (radialExtension b.symm _) = q (δ (t * s))
    rw [hδ _ (hts hs), radialExtension, ite_eq_left (hrads s hs).1.1]

lemma Accessible.mem_closure {U : Set ℂ} {p : ℂ} (hp : Accessible U p) :
    p ∈ closure U := by
  obtain ⟨δ, hδ0, hδ⟩ := hp
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨t, ht, hprefix⟩ := curve_prefix_in_nhds δ
    (hδ0.symm ▸ ball_mem_nhds p hε)
  refine ⟨δ t, hδ t ht, ?_⟩
  have hh := hprefix 1
  simp only [mul_one, mem_ball] at hh
  rw [hδ0] at hh
  exact (dist_comm _ _).trans_lt hh

/-- For an escaping component, closure membership and accessibility agree. -/
lemma RepellingData.accessible_iff_mem_closure_component {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    {b : OpenPartialHomeomorph ℂ ℂ} (h : RepellingData c ψ R)
    (hb : BoettcherData c b) (hl : UniformRadialLanding b.symm)
    (hc : c ∈ interior (filledSet c)) {a p : ℂ} :
    Accessible (pathComponentIn (escapingCoordinates c ψ R) a) p ↔
      p ∈ closure (pathComponentIn (escapingCoordinates c ψ R) a) := by
  refine ⟨Accessible.mem_closure, fun hp => ?_⟩
  by_cases hi : p ∈ pathComponentIn (escapingCoordinates c ψ R) a
  · exact ⟨ContinuousMap.const _ p, rfl, fun _ _ => hi⟩
  · apply h.accessible_of_frontier_component hb hl hc
    rw [(h.escapingCoordinates_open.pathComponentIn a).frontier_eq]
    exact ⟨hp, hi⟩

/-- Common closure points supply actual accesses in both prescribed components. -/
lemma RepellingData.common_access_iff_closure_inter {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    {b : OpenPartialHomeomorph ℂ ℂ} (h : RepellingData c ψ R)
    (hb : BoettcherData c b) (hl : UniformRadialLanding b.symm)
    (hc : c ∈ interior (filledSet c)) (a d : ℂ) :
    (∃ p : ℂ, Accessible (pathComponentIn (escapingCoordinates c ψ R) a) p ∧
      Accessible (pathComponentIn (escapingCoordinates c ψ R) d) p) ↔
      (closure (pathComponentIn (escapingCoordinates c ψ R) a) ∩
        closure (pathComponentIn (escapingCoordinates c ψ R) d)).Nonempty := by
  simp only [h.accessible_iff_mem_closure_component hb hl hc, Set.Nonempty, mem_inter_iff]

/-- For a given good loop, the remaining geometric input is a common closure
point; no additional endpoint-lifting or accessibility assumption is needed. -/
lemma RepellingData.characteristicAccess_of_common_closure {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    {b : OpenPartialHomeomorph ℂ ℂ} (h : RepellingData c ψ R)
    (hb : BoettcherData c b) (hl : UniformRadialLanding b.symm)
    (hc : c ∈ interior (filledSet c)) {γ : C(unitInterval, ℂ)}
    (hγ : GoodLoop c ψ R γ)
    (hp : (closure (pathComponentIn (escapingCoordinates c ψ R) (γ 0)) ∩
      closure (pathComponentIn (escapingCoordinates c ψ R) (conj (γ 0) + 1 / 2))).Nonempty) :
    Nonempty (CharacteristicAccess (escapingCoordinates c ψ R)) := by
  obtain ⟨p, ha, hd⟩ := (h.common_access_iff_closure_inter hb hl hc _ _).mpr hp
  refine ⟨⟨γ, hγ.1, ?_, hγ.2.2.1, hγ.2.2.2, p, ha, hd⟩⟩
  intro s
  refine ⟨0, ?_, ?_⟩
  · simpa only [Nat.cast_zero, sub_zero] using
      (show (γ s).re < -R by linarith [(hγ.2.1 s).1])
  · simpa only [Nat.cast_zero, sub_zero] using (hγ.2.1 s).2

end Submission.Obl.root_characteristic_loop_common_access
