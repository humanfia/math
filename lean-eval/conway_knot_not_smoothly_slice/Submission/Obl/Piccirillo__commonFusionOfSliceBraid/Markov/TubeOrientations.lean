-- Adapted from this LOT tree, o053/x0123, Orientation.lean (2ebc393) and
-- Homotopy.lean (4f9b5bc) in Piccirillo__finitePLOfOrientedLinkPair.
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.AffineSweep
import Submission.Lib.PolygonRibbon

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function LeanEval.KnotTheory
open Lib.OrientedBraidClosure Lib.OrientedPolygonMoves
open Piccirillo__triangleMovesOfFinitePLLinkMap (loop_range loop_periodic simple_loop carrier)
open scoped Topology

theorem compact_polygon_image (P : PLKnot) : IsCompact P.image := by
  simpa [carrier] using carrier_isCompact (Set.finite_singleton P)

noncomputable def loopChart (P : PLKnot) (hs : P.IsSimple) : AddCircle (1 : ℝ) ≃ₜ P.image := by
  let p := (loop_periodic P).lift
  have hcoe (x : ℝ) : p x = loop P x := rfl
  have hc : Continuous p :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr (continuous_loop P)
  have hi : Injective p := by
    intro x y heq
    let e := AddCircle.equivIco (1 : ℝ) 0
    apply e.injective
    apply Subtype.ext
    apply ((simple_loop P).mp hs) (by simpa using (e x).property) (by simpa using (e y).property)
    rw [← hcoe, ← hcoe]
    dsimp only [e]
    rwa [AddCircle.coe_equivIco, AddCircle.coe_equivIco]
  have him : range p = P.image := by
    rw [← loop_range]
    exact (show Surjective (fun t : ℝ => (t : AddCircle (1 : ℝ))) from
      QuotientAddGroup.mk_surjective).range_comp p |>.symm
  exact (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr him)

theorem loopChart_apply (P : PLKnot) (hs : P.IsSimple) (t : ℝ) :
    ((loopChart P hs (t : AddCircle (1 : ℝ))) : R3) = loop P t := rfl

/-- A homeomorphism of the circle homotopic to the identity lifts to an increasing
homeomorphism commuting with the unit translation. -/
theorem increasing_lift_of_homotopy (e : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ))
    (he : (ContinuousMap.id _).Homotopic ⟨e, e.continuous⟩) :
    ∃ s : ℝ ≃o ℝ, (∀ t, s (t + 1) = s t + 1) ∧ ∀ t : ℝ, (s t : AddCircle (1 : ℝ)) = e t := by
  obtain ⟨H⟩ := he
  let q : C(ℝ, AddCircle (1 : ℝ)) := ⟨(↑), AddCircle.continuous_mk' _⟩
  let B : C(unitInterval × ℝ, AddCircle (1 : ℝ)) :=
    ⟨fun p => H (p.1, q p.2), H.continuous.comp (continuous_fst.prodMk (q.continuous.comp continuous_snd))⟩
  have hB (x : ℝ) : B (0, x) = q x := H.apply_zero _
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let V := cov.liftHomotopy B (ContinuousMap.id _) hB
  have hV (t : unitInterval) (x : ℝ) : q (V (t,x)) = H (t, q x) :=
    congrFun (cov.liftHomotopy_lifts B _ hB) (t,x)
  have hV₀ (x : ℝ) : V (0,x) = x := cov.liftHomotopy_zero B _ hB x
  have per (x : ℝ) : V (1, x+1) = V (1,x)+1 := by
    have H₁ : (fun t : unitInterval => V (t, x+1)) = (fun t => V (t,x)+1) := by
      refine cov.eq_of_comp_eq (V.continuous.comp (continuous_id.prodMk continuous_const))
        ((V.continuous.comp (continuous_id.prodMk continuous_const)).add_const 1) ?_ 0 ?_
      · funext t
        change q (V (t,x+1)) = ((V (t,x)+1 : ℝ) : AddCircle (1 : ℝ))
        rw [AddCircle.coe_add_period, hV]
        change H (t, ((x+1:ℝ) : AddCircle (1 : ℝ))) = q (V (t,x))
        rw [AddCircle.coe_add_period, hV]
        rfl
      · rw [hV₀, hV₀]
    exact congrFun H₁ 1
  let f (x : ℝ) := V (1,x)
  have hf (x : ℝ) : q (f x) = e (q x) := (hV 1 x).trans (H.apply_one _)
  have hdisp : Periodic (fun x => f x - x) 1 := fun x => by dsimp [f]; rw [per]; ring
  have hi : Injective f := by
    intro x y heq
    have hxy : q x = q y := e.injective ((hf x).symm.trans ((congrArg q heq).trans (hf y)))
    have hd : f x - x = f y - y := congrArg hdisp.lift hxy
    linarith
  have hc : Continuous f := V.continuous.comp (continuous_const.prodMk continuous_id)
  rcases hc.strictMono_of_inj hi with hm | hm
  · let d : CircleDeg1Lift := ⟨⟨f, hm.monotone⟩, per⟩
    exact ⟨StrictMono.orderIsoOfSurjective f hm (d.continuous_iff_surjective.mp hc), per, hf⟩
  · have bad := hm (show (0 : ℝ) < 0+1 by norm_num)
    change V (1, 0+1) < V (1,0) at bad
    linarith [per 0]

/-- A simple polygon has a neighborhood retraction obtained by extending its inverse
circle coordinate and normalizing the complex extension wherever it is nonzero. -/
theorem polygon_neighborhood_retraction {P : PLKnot} (hp : P.IsSimple) :
    ∃ (N : Set R3) (_ : IsOpen N) (hN : P.image ⊆ N) (r : C(N, P.image)),
      ∀ x : P.image, r ⟨x.val, hN x.property⟩ = x := by
  let E := (loopChart P hp).symm.trans (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero)
  let F : C(P.image, ℂ) := ⟨fun x => E x, continuous_subtype_val.comp E.continuous⟩
  obtain ⟨g, hrestrict⟩ := F.exists_restrict_eq (compact_polygon_image P).isClosed
  have hg (x : P.image) : g x = (E x : ℂ) := DFunLike.congr_fun hrestrict x
  let N := g ⁻¹' ({0}ᶜ : Set ℂ)
  have ho : IsOpen N := isClosed_singleton.isOpen_compl.preimage g.continuous
  have hN : P.image ⊆ N := by
    intro x hx
    change g x ≠ 0
    rw [hg ⟨x, hx⟩]
    exact Circle.coe_ne_zero _
  let w (x : N) : Circle := ⟨‖g x‖⁻¹ • g x, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)]⟩
  have hw : Continuous w := by
    have hgN : Continuous fun x : N => g x := g.continuous.comp continuous_subtype_val
    exact ((hgN.norm.inv₀ fun x => norm_ne_zero_iff.mpr x.2).smul hgN).subtype_mk _
  refine ⟨N, ho, hN, ⟨fun x => E.symm (w x), E.symm.continuous.comp hw⟩, ?_⟩
  intro x
  apply E.symm_apply_eq.mpr
  apply Subtype.ext
  change ‖g x‖⁻¹ • g x = _
  rw [hg]
  simp

private theorem parallel_inside (P : PLKnot) {N : Set R3} (ho : IsOpen N) (hN : P.image ⊆ N) :
    ∃ v : R3, Disjoint P.image ((fun x => x+v) '' P.image) ∧
      ∀ (x : P.image) (t : unitInterval), x.val + t.val • v ∈ N := by
  obtain ⟨δ, hδ, hthick⟩ := (compact_polygon_image P).exists_thickening_subset_open ho hN
  obtain ⟨d, ε, hd, hε, hr⟩ := Submission.Lib.PolygonRibbon.exists_translation_ribbon P
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hε (div_pos hδ (norm_pos_iff.mpr hd)))
  have hv : ‖a • d‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact (lt_div_iff₀ (norm_pos_iff.mpr hd)).mp (lt_of_lt_of_le ha' (min_le_right ..))
  refine ⟨a • d, disjoint_left.mpr ?_, fun x t => hthick (Metric.mem_thickening_iff.mpr
    ⟨x.val, x.property, ?_⟩)⟩
  · rintro _ hx ⟨y, hy, rfl⟩
    exact ha.ne' (hr _ hx y hy a (by rw [abs_of_pos ha]; exact ha'.trans_le (min_le_left ..))
      (add_sub_cancel_left ..))
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt hv

/-- Restrict a ball map to its marked set, keeping the ambient point values. -/
noncomputable def restrictCore {D A : Set R3} (hD : A ⊆ D) (k : D ≃ₜ D)
    (hk : ∀ x : D, x.val ∈ A ↔ (k x).val ∈ A) : A ≃ₜ A where
  toFun x := ⟨(k ⟨x.val, hD x.property⟩).val, (hk _).mp x.property⟩
  invFun x := ⟨(k.symm ⟨x.val, hD x.property⟩).val, (hk _).mpr (by rw [k.apply_symm_apply]; exact x.property)⟩
  left_inv x := Subtype.ext (congrArg (fun z : D => z.val) (k.symm_apply_apply ⟨x.val, hD x.property⟩))
  right_inv x := Subtype.ext (congrArg (fun z : D => z.val) (k.apply_symm_apply ⟨x.val, hD x.property⟩))
  continuous_toFun := (continuous_subtype_val.comp
    (k.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp
    (k.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _

/-- In a sufficiently small support, any homeomorphism taking the polygonal circle
to itself preserves its direction. A disjoint parallel copy outside the support
joins the two core maps by a homotopy inside a retracting neighborhood. -/
theorem orientation_neighborhood {D : Set R3} (P : PLKnot) (hp : P.IsSimple)
    (hD : P.image ⊆ interior D) :
    ∃ W : Set R3, IsOpen W ∧ P.image ⊆ W ∧ W ⊆ interior D ∧
      ∀ k : D ≃ₜ D, (∀ x : D, x.val ∉ W → k x = x) →
        (∀ x : D, x.val ∈ P.image ↔ (k x).val ∈ P.image) →
        ∃ s : ℝ ≃o ℝ, (∀ t, s (t+1) = s t+1) ∧
          ∀ (t : ℝ) (x : D), x.val = loop P t → (k x).val = loop P (s t) := by
  obtain ⟨V, hV, hPV, r, hr⟩ := polygon_neighborhood_retraction hp
  let N := V ∩ interior D
  have hPN : P.image ⊆ N := subset_inter hPV hD
  obtain ⟨v, hdis, hstrip⟩ := parallel_inside P (hV.inter isOpen_interior) hPN
  let B := (fun x => x+v) '' P.image
  have hB : IsClosed B := ((compact_polygon_image P).image (continuous_id.add_const v)).isClosed
  let W := N \ B
  refine ⟨W, (hV.inter isOpen_interior).sdiff hB, subset_sdiff.mpr ⟨hPN, hdis⟩,
    fun _ hx => hx.1.2, ?_⟩
  intro k hoff hk
  have incl : N ⊆ D := fun _ hx => interior_subset hx.2
  have kn {x : D} (hx : x.val ∈ N) : (k x).val ∈ N := by
    by_contra hn
    have hy := hoff (k x) (fun h => hn h.1)
    exact hn ((k.injective hy).symm ▸ hx)
  let φ := loopChart P hp
  let kP := restrictCore (hD.trans interior_subset) k hk
  let e := (φ.trans kP).trans φ.symm
  let read : C(N, AddCircle (1 : ℝ)) := ⟨fun x => φ.symm (r ⟨x.val, x.property.1⟩),
    φ.symm.continuous.comp (r.continuous.comp (continuous_subtype_val.subtype_mk _))⟩
  have hread (x : P.image) : read ⟨x.val, hPN x.property⟩ = φ.symm x :=
    congrArg φ.symm (hr x)
  let strip : C(unitInterval × AddCircle (1 : ℝ), N) :=
    ⟨fun p => ⟨(φ p.2).val + p.1.val • v, hstrip (φ p.2) p.1⟩, by fun_prop⟩
  let knMap : C(N,N) := ⟨fun x => ⟨(k ⟨x.val, incl x.property⟩).val, kn x.property⟩,
    (continuous_subtype_val.comp (k.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩
  let p : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) :=
    read.comp (strip.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩)
  have ret₀ (x : AddCircle (1 : ℝ)) : strip (0, x) = ⟨(φ x).val, hPN (φ x).property⟩ :=
    Subtype.ext (by simp [strip])
  have ret₁ (x : AddCircle (1 : ℝ)) : knMap (strip (1,x)) = strip (1,x) := by
    apply Subtype.ext
    let z : D := ⟨(strip (1,x)).val, incl (strip (1,x)).property⟩
    have hz : z.val ∈ B := by
      use (φ x).val, (φ x).property
      simp [z, strip]
    exact congrArg (fun y : D => y.val) (hoff z fun H => H.2 hz)
  let H : (ContinuousMap.id _).Homotopy p := {
    toContinuousMap := read.comp strip
    map_zero_left := fun x => by
      change read (strip (0,x)) = x
      rw [ret₀, hread, φ.symm_apply_apply]
    map_one_left := fun _ => rfl }
  let J : (⟨e,e.continuous⟩ : C(_, _)).Homotopy p := {
    toContinuousMap := (read.comp knMap).comp strip
    map_zero_left := fun x => by
      change read (knMap (strip (0,x))) = φ.symm (kP (φ x))
      rw [ret₀]
      exact hread (kP (φ x))
    map_one_left := fun x => by
      change read (knMap (strip (1,x))) = read (strip (1,x))
      rw [ret₁] }
  obtain ⟨s, hs, he⟩ := increasing_lift_of_homotopy e ⟨H.trans J.symm⟩
  refine ⟨s, hs, ?_⟩
  intro t x hx
  have he' := congrArg (fun y => (φ y).val) (he t)
  change loop P (s t) = (φ (φ.symm (kP (φ t)))).val at he'
  rw [φ.apply_symm_apply] at he'
  rw [he']
  let y : D := ⟨(φ t).val, interior_subset (hD (φ t).property)⟩
  exact congrArg (fun z : D => (k z).val) (show x = y from Subtype.ext hx)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
