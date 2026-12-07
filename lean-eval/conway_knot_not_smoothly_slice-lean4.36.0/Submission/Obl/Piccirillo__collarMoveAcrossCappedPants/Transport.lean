import Submission.Obl.Piccirillo__collarMoveAcrossCappedPants.StageChart

namespace Submission.Obl.Piccirillo__collarMoveAcrossCappedPants

open Set Filter Function Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.KirbyStage
open Submission.Lib.PantsBlock (Chart)
open Submission.Lib.MarkedHandles (carved)
open Submission.Lib.KirbyMeridians (SmoothEquivOn)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped ContDiff

noncomputable section

/-- Model space including the limiting floor, used to bound the support of motions. -/
def wide : Set Q := {p | |p.1.2| < 1/4 ∧ p.2 < 2 ∧
    radius p.1.1 < 9/2 ∧ 1/2 < radius (p.1.1-blue)}

theorem wide_open : IsOpen wide := by
  unfold wide
  simp only [ofPred_and]
  exact (isOpen_lt (f := fun p : Q => |p.1.2|) (by fun_prop) continuous_const).inter
    ((isOpen_lt continuous_snd continuous_const).inter ((isOpen_lt (radius_cont.comp (by fun_prop))
    continuous_const).inter (isOpen_lt continuous_const (radius_cont.comp (by fun_prop)))))

theorem domain_iff {p : Q} : p ∈ domain ↔ p ∈ wide ∧ 0 < p.2 :=
  ⟨fun h => ⟨⟨h.1,h.2.1.2,h.2.2⟩,h.2.1.1⟩,fun ⟨h,d⟩ => ⟨h.1,⟨d,h.2.1⟩,h.2.2⟩⟩

theorem maps_domain (g : Q ≃ₜ Q) {K : Set Q} (hw : K ⊆ wide)
    (hf : EqOn g id Kᶜ) (hd : ∀ p, (g p).2 = p.2) : MapsTo g domain domain := by
  intro x hx
  obtain ⟨w,d⟩ := domain_iff.mp hx
  refine domain_iff.mpr ⟨?_,(hd x).symm ▸ d⟩
  by_contra hn
  have h : g (g x) = g x := hf (fun hk => hn (hw hk))
  exact hn ((g.injective h).symm ▸ w)

private theorem local_section {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {b : E → F} {p : E} (r : RegularAt b p) :
    ∃ j : F → E, j (b p) = p ∧ ContDiffAt ℝ ∞ j (b p) ∧ b ∘ j =ᶠ[𝓝 (b p)] id := by
  let A := fderiv ℝ b p
  let L := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr r.inj)
    (LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) hdim).mp r.inj))
  have he : HasFDerivAt b (L : E →L[ℝ] F) p := (r.smooth.differentiableAt (by decide)).hasFDerivAt
  have hs := r.smooth.hasStrictFDerivAt he (by decide)
  exact ⟨r.smooth.localInverse he (by decide),hs.eventually_left_inverse.self_of_nhds,
    r.smooth.to_localInverse he (by decide),hs.eventually_right_inverse⟩

variable {P : Chart} {S : Set TraceSpace} (s : Stage (P.tube 1) S)

private def lift (g : Q → Q) (x : TraceSpace) := by
  classical
  exact if x ∈ realize s '' domain then realize s (g (invFunOn (realize s) domain x)) else x

private theorem lift_on (g : Q → Q) {p : Q} (h : p ∈ domain) :
    lift s g (realize s p) = realize s (g p) := by
  classical
  simp [lift,mem_image_of_mem _ h,(realize_inj s).leftInvOn_invFunOn h]

private theorem lift_off (g : Q → Q) {x : TraceSpace} (h : x ∉ realize s '' domain) :
    lift s g x = x := by classical simp [lift,h]

private theorem lift_maps (g : Q → Q) (m : MapsTo g domain domain) : MapsTo (lift s g) S S := by
  intro x hx
  by_cases h : x ∈ realize s '' domain
  · obtain ⟨p,hp,rfl⟩ := h
    rw [lift_on s g hp]
    exact realize_maps s (m hp)
  · rwa [lift_off s g h]

private theorem lift_inv (g : Q ≃ₜ Q) (m : MapsTo g domain domain) :
    LeftInvOn (lift s g.symm) (lift s g) S := by
  intro x _
  by_cases h : x ∈ realize s '' domain
  · obtain ⟨p,hp,rfl⟩ := h
    rw [lift_on s g hp,lift_on s g.symm (m hp),g.symm_apply_apply]
  · rw [lift_off s g h,lift_off s g.symm h]

/-- In either stage chart a positive lower bound on the level cuts the moving
support down to a compact subset of the open model. -/
private theorem lift_in_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (dim : Module.finrank ℝ Q = Module.finrank ℝ E)
    {V : Set E} (vo : IsOpen V) (c : E → TraceSpace) (cs : ContDiffOn ℝ ∞ c V)
    {W : Set Q} (wo : IsOpen W) (wd : W ⊆ domain) (b : Q → E)
    (br : ∀ p ∈ W, RegularAt b p)
    (onW : ∀ p ∈ W, realize s p = c (b p))
    (back : ∀ p ∈ domain, ∀ a ∈ V, realize s p = c a → p ∈ W ∧ b p = a)
    (bar : E → ℝ) (bc : Continuous bar) (bp : ∀ a ∈ V, 0 < bar a)
    (lb : ∀ p ∈ W, bar (b p) ≤ depth p.2)
    {K : Set Q} (kc : IsCompact K) (kw : K ⊆ wide)
    (g : Q → Q) (gs : ContDiff ℝ ∞ g) (gm : MapsTo g domain domain) (fix : EqOn g id Kᶜ) :
    ContDiffOn ℝ ∞ (lift s g ∘ c) V := by
  intro a ha
  apply ContDiffAt.contDiffWithinAt
  by_cases hy : c a ∈ realize s '' domain
  · obtain ⟨p,hp,eq⟩ := hy
    obtain ⟨wp,rfl⟩ := back p hp a ha eq
    obtain ⟨j,jp,js,ji⟩ := local_section dim (br p wp)
    have near := js.continuousAt.preimage_mem_nhds (wo.mem_nhds (show j (b p) ∈ W by rwa [jp]))
    have act : ContDiffAt ℝ ∞ (realize s ∘ g ∘ j) (b p) := by
      apply (realize_smooth s (gm (jp.symm ▸ hp))).comp (b p) (f := g ∘ j)
      exact gs.contDiffAt.comp _ js
    apply act.congr_of_eventuallyEq
    filter_upwards [near,ji] with z hz ez
    change b (j z) = z at ez
    change lift s g (c z) = realize s (g (j z))
    rw [← ez, ← onW _ hz, lift_on s g (wd hz), ez]
  · let T := K ∩ {p : Q | 0 ≤ p.2 ∧ bar a/2 ≤ depth p.2}
    have dc : Continuous depth := by unfold depth; fun_prop
    have tc : IsCompact T := kc.inter_right ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_const (dc.comp continuous_snd)))
    have td : T ⊆ domain := by
      intro p h
      refine domain_iff.mpr ⟨kw h.1,h.2.1.lt_of_ne ?_⟩
      intro eq
      have le := h.2.2
      rw [← eq,show depth 0 = 0 by norm_num [depth]] at le
      linarith [bp a ha]
    have closed := (tc.image_of_continuousOn fun p hp => (realize_smooth s (td hp)).continuousAt.continuousWithinAt).isClosed
    have off : c a ∉ realize s '' T := fun h => hy (image_mono td h)
    apply (cs.contDiffAt (vo.mem_nhds ha)).congr_of_eventuallyEq
    filter_upwards [vo.mem_nhds ha, (cs.continuousOn.continuousAt (vo.mem_nhds ha)).preimage_mem_nhds
      (closed.isOpen_compl.mem_nhds off),bc.continuousAt.preimage_mem_nhds
      (lt_mem_nhds (show bar a / 2 < bar a by linarith [bp a ha]))] with z hz hnot hbar
    change lift s g (c z) = c z
    by_cases h : c z ∈ realize s '' domain
    · obtain ⟨p,hp,ep⟩ := h
      obtain ⟨wp,bz⟩ := back p hp z hz ep
      have bot := lb p wp
      rw [bz] at bot
      have out : p ∉ K := fun pk => hnot ⟨p,⟨pk,(domain_iff.mp hp).2.le,le_trans (le_of_lt hbar) bot⟩,ep⟩
      rw [← ep,lift_on s g hp,fix out,id_eq]
    · exact lift_off s g h

private theorem lift_smooth {K : Set Q} (kc : IsCompact K) (kw : K ⊆ wide)
    (g : Q → Q) (gs : ContDiff ℝ ∞ g) (gm : MapsTo g domain domain) (fix : EqOn g id Kᶜ) :
    ContDiffOn ℝ ∞ (lift s g) S := by
  have cs : ContDiffOn ℝ ∞ (lift s g ∘ s.base) carved := by
    apply lift_in_chart s (by norm_num [Q,Plane,FourSpace,R3,Module.finrank_prod,finrank_euclideanSpace_fin])
      carved_open s.base s.base_chart.1 basePart_open (fun _ h => h.1) (baseParam P)
      (fun _ => baseParam_regular P) (fun _ => realize_base s)
      (fun _ hp _ ha => realize_eq_base s hp ha)
      (fun a => expNegInvGlue ((1-a.2)^2-1)) (by fun_prop) _ _ kc kw g gs gm fix
    · intro a ha
      apply expNegInvGlue.pos_of_pos
      have t : a.2 < 0 := ha.1
      nlinarith [sq_nonneg a.2]
    · intro p hp
      simpa [baseParam,floorMap,baseCoord,floorArg_eq] using floor_le hp.1
  have ch : ContDiffOn ℝ ∞ (lift s g ∘ s.handle) twoHandle := by
    apply lift_in_chart s (by norm_num [Q,Plane,HandleDomain,Module.finrank_prod])
      twoHandle_open' s.handle s.handle_chart.1 handlePart_open (fun _ h => h.1) handParam
      (fun _ h => handParam_regular h.1) (fun _ => realize_hand s)
      (fun _ hp _ ha => realize_eq_hand s hp ha)
      (fun a => expNegInvGlue (16*(1-radius a.2^2))) (by unfold radius; fun_prop) _ _ kc kw g gs gm fix
    · intro a ha
      have h := ha.2
      apply expNegInvGlue.pos_of_pos
      nlinarith [radius_nonneg a.2]
    · intro p hp
      simpa [handParam,capArg_eq] using cap_le hp.1
  intro x hx
  rcases s.cover.le hx with hb | hh
  · apply (Submission.Lib.TraceGluing.smooth_on_chart_image carved_open s.base_chart.1
      s.base_chart.2.1 s.base_chart.2.2 cs x hb).mono_of_mem_nhdsWithin
    rw [← map_nhds_subtype_val (⟨x,hx⟩ : S)]
    exact s.base_open.mem_nhds (x := (⟨x,hx⟩ : S)) hb
  · apply (Submission.Lib.TraceGluing.smooth_on_chart_image twoHandle_open' s.handle_chart.1
      s.handle_chart.2.1 s.handle_chart.2.2 ch x hh).mono_of_mem_nhdsWithin
    rw [← map_nhds_subtype_val (⟨x,hx⟩ : S)]
    exact s.handle_open.mem_nhds (x := (⟨x,hx⟩ : S)) hh

theorem transport_motion (g : Q ≃ₜ Q) (gs : ContDiff ℝ ∞ g) (gi : ContDiff ℝ ∞ g.symm)
    {K : Set Q} (kc : IsCompact K) (kw : K ⊆ wide) (fix : EqOn g id Kᶜ)
    (hd : ∀ p, (g p).2 = p.2) :
    ∃ e : SmoothEquivOn S S, ∀ p ∈ domain, e.f (realize s p) = realize s (g p) := by
  have fi : EqOn g.symm id Kᶜ := fun x hx => g.symm_apply_eq.mpr (fix hx).symm
  have di (p : Q) : (g.symm p).2 = p.2 :=
    (hd (g.symm p)).symm.trans (congrArg Prod.snd (g.apply_symm_apply p))
  have m := maps_domain g kw fix hd
  have mi := maps_domain g.symm kw fi di
  exact ⟨⟨lift s g,lift s g.symm,lift_maps s g m,lift_maps s g.symm mi,lift_inv s g m,
    lift_inv s g.symm mi,lift_smooth s kc kw g gs m fix,lift_smooth s kc kw g.symm gi mi fi⟩,
    fun _ h => lift_on s g h⟩

end
end Submission.Obl.Piccirillo__collarMoveAcrossCappedPants
