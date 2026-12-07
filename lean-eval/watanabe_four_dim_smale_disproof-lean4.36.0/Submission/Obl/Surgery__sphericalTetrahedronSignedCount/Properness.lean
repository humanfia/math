import Submission.Obl.Surgery__sphericalTetrahedronSignedCount.ConfigurationLimits

/-!
# Compactness away from the exceptional targets

We extract limits along an ultrafilter. If a vertex escapes to infinity
there are two possibilities. With two finite vertices there are repeated
limiting outputs towards the escaping point. With at most one finite vertex,
every edge uses the common exterior chart. At a finite limit, the parameter
sides and the collisions have already prescribed outputs.
-/

namespace Submission.Obl.Surgery__sphericalTetrahedronSignedCount

open Submission.Lib.TetrahedronDegree Submission.Lib.TetrahedronIntegral
open Set Filter NormedSpace Metric Topology

noncomputable section

variable {p : SmoothLoop} {A : Type*}

/-- Along an ultrafilter in Euclidean space, failure to have a finite
limit implies that the norm tends to infinity. -/
theorem norm_escape (U : Ultrafilter A) (f : A → E)
    (h : ¬ ∃ x, Tendsto f (U : Filter A) (𝓝 x)) :
    Tendsto (fun a ↦ ‖f a‖) (U : Filter A) atTop := by
  apply Filter.tendsto_atTop.mpr
  intro R
  by_contra hh
  have hle : ∀ᶠ a in U, f a ∈ closedBall 0 R :=
    (Ultrafilter.eventually_not.mpr hh).mono fun a ha ↦
      mem_closedBall_zero_iff.mpr (le_of_lt (lt_of_not_ge ha))
  obtain ⟨v,_,hv⟩ := compact_limit U f (isCompact_closedBall 0 R) hle
  exact h ⟨v,hv⟩

private def chart (p : SmoothLoop) (q : Base) (v : E) :=
  v + q.1 • (p.motion (q.2, v) - v)

private theorem continuous_chart (p : SmoothLoop) :
    Continuous (fun z : Base × E ↦ chart p z.1 z.2) := by
  unfold chart
  have h := p.smooth_motion.continuous
  fun_prop

variable {U : Ultrafilter A} {q : A → Base} {x : A → Fin 4 → E}
  {y : Fin 6 → E} {q₀ : Base}

/-- At a bounded point the edge towards a point at infinity has a limit
depending only on the asymptotic direction of the latter. -/
private theorem escaping_edge (G : DirectionMap p)
    (hcfg : ∀ᶠ a in U, q a ∈ square ∧ Function.Injective (x a))
    (hq : Tendsto q (U : Filter A) (𝓝 q₀))
    (hy : Tendsto (fun a ↦ directions G (q a) (x a)) (U : Filter A) (𝓝 y))
    {i j : Fin 4} (hij : i ≠ j) {c u : E}
    (hc : Tendsto (fun a ↦ x a i) (U : Filter A) (𝓝 c))
    (hj : Tendsto (fun a ↦ ‖x a j‖) (U : Filter A) atTop)
    (hu : ‖u‖ = 1) (hdir : Tendsto (fun a ↦ normalize (x a j)) (U : Filter A) (𝓝 u)) :
    y (edgeIndex i j hij) = poweredDirection G.degree u := by
  obtain ⟨R,hR,hext⟩ := G.exterior
  obtain ⟨r,hr,hcollar⟩ := p.collar
  have hpart := (continuous_chart p).continuousAt.tendsto.comp (hq.prodMk_nhds hc)
  have hsmall := (tendsto_inv_atTop_zero.comp hj).smul hpart
  have hvec : Tendsto (fun a ↦ normalize (x a j) - ‖x a j‖⁻¹ • chart p (q a) (x a i))
      (U : Filter A) (𝓝 u) := by
    simpa using hdir.sub hsmall
  have hnu : u ≠ 0 := by intro h; simp [h] at hu
  apply tendsto_nhds_unique_of_eventuallyEq (limit_between G hcfg hy i j hij)
    ((continuousAt_poweredDirection G.degree hnu).tendsto.comp hvec)
  filter_upwards [hcfg, hj.eventually_gt_atTop R] with a ha hfar
  rw [hext (q a, x a i, x a j) ha.1 (ha.2.ne hij) (lt_max_of_lt_right hfar)]
  have hfix : chart p (q a) (x a j) = x a j := by
    simp [chart, (hcollar (q a) ha.1 (x a j) (hr.trans (hR.trans hfar))).1]
  change poweredDirection _ (chart p (q a) (x a j) - chart p (q a) (x a i)) = _
  rw [hfix]
  change _ = poweredDirection _ (‖x a j‖⁻¹ • x a j - ‖x a j‖⁻¹ • chart p (q a) (x a i))
  rw [← smul_sub, poweredDirection_smul _ (inv_pos.mpr (zero_lt_one.trans (hR.trans hfar)))]

/-- An edge tuple tending to a nonexceptional target prevents escape of
any vertex. -/
theorem finite_vertex_limits (G : DirectionMap p)
    (hcfg : ∀ᶠ a in U, q a ∈ square ∧ Function.Injective (x a))
    (hq : Tendsto q (U : Filter A) (𝓝 q₀))
    (hy : Tendsto (fun a ↦ directions G (q a) (x a)) (U : Filter A) (𝓝 y))
    (hgood : y ∉ exceptional) :
    ∀ i, ∃ c, Tendsto (fun a ↦ x a i) (U : Filter A) (𝓝 c) := by
  classical
  let B (i : Fin 4) := ∃ c, Tendsto (fun a ↦ x a i) (U : Filter A) (𝓝 c)
  intro j
  by_contra h
  have hj := norm_escape U (fun a ↦ x a j) h
  by_cases htwo : ∃ i k, B i ∧ B k ∧ i ≠ k
  · obtain ⟨i,k,hi,hk,hik⟩ := htwo
    have hij : i ≠ j := fun a ↦ h (a ▸ hi)
    have hkj : k ≠ j := fun a ↦ h (a ▸ hk)
    obtain ⟨ci,hci⟩ := hi
    obtain ⟨ck,hck⟩ := hk
    obtain ⟨u,hu,hdir⟩ := unit_limit U (fun a ↦ x a j)
      ((hj.eventually_gt_atTop 0).mono fun a ha ↦ norm_pos_iff.mp ha)
    apply hgood (Or.inr ?_)
    intro hinj
    apply edgeIndex_ne hik hij hkj (hinj ?_)
    rw [escaping_edge G hcfg hq hy hij hci hj hu hdir, escaping_edge G hcfg hq hy hkj hck hj hu hdir]
  · obtain ⟨R,_,hext⟩ := G.exterior
    have hfar (e : Fin 6) :
        ∀ᶠ a in U, R < max ‖x a (firstVertex e)‖ ‖x a (lastVertex e)‖ := by
      by_cases hb : B (firstVertex e)
      · have hlast : ¬B (lastVertex e) := fun hc ↦ htwo ⟨_,_,hb,hc,vertices_ne e⟩
        exact ((norm_escape U _ hlast).eventually_gt_atTop R).mono fun a ha ↦ lt_max_of_lt_right ha
      · exact ((norm_escape U _ hb).eventually_gt_atTop R).mono fun a ha ↦ lt_max_of_lt_left ha
    have hmem : ∀ᶠ a in U, directions G (q a) (x a) ∈ triangleLocus := by
      filter_upwards [hcfg, eventually_all.mpr hfar] with a ha hf
      have he : directions G (q a) (x a) = chordTuple G.degree (chart p (q a) ∘ x a) :=
        funext fun e ↦ hext (q a, _, _) ha.1 (ha.2.ne (vertices_ne e)) (hf e)
      rw [he]
      exact chordTuple_mem_triangleLocus _ _
    exact hgood (Or.inl (isClosed_triangleLocus.mem_of_tendsto hy hmem))

private theorem directions_on_side (G : DirectionMap p) {q : Base} {v : Fin 4 → E}
    (hx : Function.Injective v) (side : ℝ → Base) (g : ℝ × E → E)
    (h : SideValue G.degree G.toFun side g) {t : ℝ} (ht : t ∈ Icc 0 1) (hq : q = side t) :
    directions G q v ∈ triangleLocus := by
  have he : directions G q v = chordTuple G.degree (fun i ↦ g (t, v i)) := by
    subst q
    exact funext fun e ↦ h t ht _ _ (hx.ne (vertices_ne e))
  rw [he]
  exact chordTuple_mem_triangleLocus _ _

theorem parameter_boundary_mem_triangleLocus (G : DirectionMap p) {q : Base} {v : Fin 4 → E}
    (hx : Function.Injective v) (hq : q ∈ square) (hb : q ∉ Ioo 0 1 ×ˢ Ioo 0 1) :
    directions G q v ∈ triangleLocus := by
  have he : q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1 := by
    change q.1 ∈ Icc 0 1 ∧ q.2 ∈ Icc 0 1 at hq
    change ¬(q.1 ∈ Ioo 0 1 ∧ q.2 ∈ Ioo 0 1) at hb
    simp only [mem_Icc, mem_Ioo] at hq hb
    grind
  rcases he with h|h|h|h
  · exact directions_on_side G hx _ _ G.bottom hq.2 (Prod.ext h rfl)
  · exact directions_on_side G hx _ _ G.top hq.2 (Prod.ext h rfl)
  · exact directions_on_side G hx _ _ G.left hq.1 (Prod.ext rfl h)
  · exact directions_on_side G hx _ _ G.right hq.1 (Prod.ext rfl h)

private theorem total_limit (U : Ultrafilter Total) {q : Base} {v : Fin 4 → E}
    (hq : Tendsto parameter (U : Filter Total) (𝓝 q))
    (hv : ∀ i, Tendsto (fun z ↦ vertex z i) (U : Filter Total) (𝓝 (v i))) :
    ∃ z : Total, (U : Filter Total) ≤ 𝓝 z := by
  have hcoord (k : Fin 18) : ∃ r, Tendsto (fun z : Total ↦ z k) (U : Filter Total) (𝓝 r) := by
    have hidx : ∀ k : Fin 18, k = 0 ∨ k = 1 ∨ ∃ i j : Fin 4,
        k = ⟨2 + 4*i.val + j.val, by omega⟩ := by decide
    rcases hidx k with rfl|rfl|⟨i,j,rfl⟩
    · exact ⟨q.1, continuous_fst.continuousAt.tendsto.comp hq⟩
    · exact ⟨q.2, continuous_snd.continuousAt.tendsto.comp hq⟩
    · exact ⟨_, (PiLp.continuous_apply 2 _ j).continuousAt.tendsto.comp (hv i)⟩
  choose w hw using hcoord
  exact ⟨WithLp.toLp 2 w, (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hw)⟩

/-- Properness over the complement of the repeated-output and triangle loci,
for the exact interior configuration space of the frozen signed count. -/
theorem isCompact_preimage (G : DirectionMap p) {K : Set (Fin 6 → E)}
    (hK : IsCompact K) (hgood : ∀ y ∈ K, y ∉ exceptional) :
    IsCompact {z ∈ configurationInterior | (fun e ↦ edgeMap G e z) ∈ K} := by
  apply isCompact_iff_ultrafilter_le_nhds'.mpr
  intro U hU
  change ∀ᶠ z in U, z ∈ configurationInterior ∧ (fun e ↦ edgeMap G e z) ∈ K at hU
  have hcfg : ∀ᶠ z in U, parameter z ∈ square ∧ Function.Injective (vertex z) :=
    hU.mono fun z hz ↦ ⟨⟨Ioo_subset_Icc_self hz.1.1.1, Ioo_subset_Icc_self hz.1.1.2⟩, hz.1.2⟩
  obtain ⟨q,hq,htq⟩ := compact_limit U parameter (isCompact_Icc.prod isCompact_Icc)
    (hcfg.mono fun _ h ↦ h.1)
  obtain ⟨y,hy,hty⟩ := compact_limit U (fun z ↦ directions G (parameter z) (vertex z)) hK
    (hU.mono fun _ h ↦ h.2)
  have hgood' := hgood y hy
  choose v hv using finite_vertex_limits G hcfg htq hty hgood'
  have hinj : Function.Injective v := by
    intro i j he
    by_contra hij
    by_cases hall : ∀ k, v k = v i
    · apply hgood' (Or.inl (totalCollision_mem_triangleLocus G U hcfg htq hq (c := v i) ?_ hty))
      exact fun k ↦ hall k ▸ hv k
    · obtain ⟨k,hk⟩ := not_forall.mp hall
      exact hgood' (Or.inr (collision_repeats_edge G hcfg htq hq hv hty hij he (Ne.symm hk)))
  have he : y = directions G q v := by
    funext e
    apply tendsto_nhds_unique (tendsto_pi_nhds.mp hty e)
    exact (continuousAt_onPair G hq (hinj.ne (vertices_ne e))).tendsto.comp
      (htq.prodMk_nhds ((hv (firstVertex e)).prodMk_nhds (hv (lastVertex e))))
  have hqi : q ∈ Ioo 0 1 ×ˢ Ioo 0 1 := by
    by_contra h
    exact hgood' (he ▸ Or.inl (parameter_boundary_mem_triangleLocus G hinj hq h))
  obtain ⟨z,hz⟩ := total_limit U htq hv
  have hqz : parameter z = q := tendsto_nhds_unique
    ((show Continuous parameter by unfold parameter; fun_prop).continuousAt.tendsto.mono_left hz) htq
  have hvz : vertex z = v := funext fun i ↦ tendsto_nhds_unique
    ((show Continuous (fun z ↦ vertex z i) by unfold vertex; fun_prop).continuousAt.tendsto.mono_left hz) (hv i)
  refine ⟨z, ⟨⟨hqz ▸ hqi, hvz ▸ hinj⟩, ?_⟩, hz⟩
  change directions G (parameter z) (vertex z) ∈ K
  rwa [hqz,hvz,← he]

end

end Submission.Obl.Surgery__sphericalTetrahedronSignedCount
