-- Adapted from: here:o050
import Submission.Lib.PantsBlock
import Submission.Lib.KirbyMeridians.Transport
import Submission.Lib.SliceHandle

namespace Submission.Lib.KirbyStage

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.PantsBlock (Charts)
open Submission.Lib.KnotTrace
open Submission.Lib.MarkedHandles hiding Plane
open Submission.Lib.KirbyMeridians (SmoothEquivOn)

abbrev HandleDomain := Plane × Plane
open Submission.Lib.PantsBlock (Tube)

/-- Charts after attaching the stationary two-handle, before attaching the sliding one. -/
structure Stage (v : Tube) (S : Set TraceSpace) where
  base : FourSpace → TraceSpace
  handle : HandleDomain → TraceSpace
  base_chart : IsChartOn carved base
  handle_chart : IsChartOn twoHandle handle
  cover : S = base '' carved ∪ handle '' twoHandle
  base_open : IsOpen (Subtype.val ⁻¹' (base '' carved) : Set S)
  handle_open : IsOpen (Subtype.val ⁻¹' (handle '' twoHandle) : Set S)
  maps : MapsTo (attach v) overlap carved
  seam : ∀ a ∈ carved, ∀ p ∈ twoHandle,
    base a = handle p ↔ p ∈ overlap ∧ a = attach v p

/-- The sliding handle meets the partial stage on its parametrized attaching collar. -/
structure Attaches {v : Tube} {S : Set TraceSpace} (s : Stage v S) (u : Tube)
    (blue : HandleDomain → TraceSpace) (T : Set TraceSpace) : Prop where
  chart : IsChartOn twoHandle blue
  cover : T = S ∪ blue '' twoHandle
  stage_open : IsOpen (Subtype.val ⁻¹' S : Set T)
  blue_open : IsOpen (Subtype.val ⁻¹' (blue '' twoHandle) : Set T)
  maps : MapsTo (attach u) overlap carved
  seam : ∀ y ∈ S, ∀ p ∈ twoHandle,
    y = blue p ↔ p ∈ overlap ∧ y = s.base (attach u p)

/-- A new chart system on the partial stage may be used with the original blue
chart as soon as the two parametrized collars agree there. -/
theorem Attaches.of_collar_eq {u v u' v' : Tube} {S T : Set TraceSpace}
    {blue : HandleDomain → TraceSpace} {s : Stage v S} (a : Attaches s u blue T)
    (s' : Stage v' S) (hm : MapsTo (attach u') overlap carved)
    (he : EqOn (s'.base ∘ attach u') (s.base ∘ attach u) overlap) :
    Attaches s' u' blue T := by
  refine ⟨a.chart, a.cover, a.stage_open, a.blue_open, hm, fun y hy p hp => ?_⟩
  rw [a.seam y hy p hp]
  exact and_congr_right fun h => by rw [show s'.base (attach u' p) = s.base (attach u p) from he h]

private theorem open_in_open {X : Type*} [TopologicalSpace X] {A S T : Set X}
    (hAS : A ⊆ S) (hs : IsOpen (Subtype.val ⁻¹' S : Set T))
    (ha : IsOpen (Subtype.val ⁻¹' A : Set S)) : IsOpen (Subtype.val ⁻¹' A : Set T) := by
  obtain ⟨U, ho, hu⟩ := isOpen_induced_iff.mp ha
  have he : (Subtype.val ⁻¹' A : Set T) = (Subtype.val ⁻¹' S) ∩ (Subtype.val ⁻¹' U) := by
    ext x
    constructor
    · intro hx
      have ys := hAS hx
      exact ⟨ys, (congrArg (fun V : Set S => (⟨x.val,ys⟩ : S) ∈ V) hu).mpr hx⟩
    · rintro ⟨hs, hU⟩
      exact (congrArg (fun V : Set S => (⟨x.val,hs⟩ : S) ∈ V) hu).mp hU
  rw [he]
  exact hs.inter (ho.preimage continuous_subtype_val)

theorem attach_mem_tubeImage (u : Tube) {p : HandleDomain} (hp : p ∈ overlap) :
    (attach u p).1 ∈ tubeImage u := by
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩
  · have hpos := zero_lt_one.trans hp.2
    change ((radius p.1)⁻¹ * p.1.1)^2 + ((radius p.1)⁻¹ * p.1.2)^2 = 1
    rw [mul_pow, mul_pow, ← mul_add, ← Real.sq_sqrt (show 0 ≤ p.1.1^2 + p.1.2^2 by positivity)]
    change (radius p.1)⁻¹ ^ 2 * radius p.1 ^ 2 = 1
    rw [← mul_pow, inv_mul_cancel₀ hpos.ne', one_pow]
  · have h : radius p.2 < 1 := hp.1.2
    change radius p.2 ≤ 3 / 2
    linarith

theorem maps_attach_carved {u : Tube} (hr : Disjoint (tubeImage u) redCircle) :
    MapsTo (attach u) overlap carved := by
  intro p hp
  have hp₁ : 1 < radius p.1 := hp.2
  have hp₂ : radius p.1 < 2 := hp.1.1
  refine ⟨show 1 - radius p.1 < 0 by linarith, ?_⟩
  rintro (h | h)
  · exact disjoint_left.mp hr (attach_mem_tubeImage u hp) h.1
  · have hz : 1 - radius p.1 = -2 := h.2
    linarith

theorem carved_open : IsOpen carved := by
  have hf : Continuous floorPoint := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hcircle : IsClosed circle1 := isClosed_eq
    (show Continuous (fun p : Plane => p.1^2 + p.2^2) by fun_prop) continuous_const
  have hr : IsClosed redCircle := ((Submission.Lib.SliceHandle.disk2_compact.of_isClosed_subset hcircle
    (fun _ h => h.le)).image hf).isClosed
  have hd := (Submission.Lib.SliceHandle.disk2_compact.image hf).isClosed
  exact (isOpen_lt continuous_snd continuous_const).sdiff
    ((hr.prod isClosed_Ici).union (hd.prod isClosed_singleton))

private theorem handle_open_domain : IsOpen twoHandle := by
  have radius_cont : Continuous radius := by delta radius; fun_prop
  exact (isOpen_lt (radius_cont.comp continuous_fst) continuous_const).inter
    (isOpen_lt (radius_cont.comp continuous_snd) continuous_const)

/-- Changing the parametrization of the partial stage by a diffeomorphism transports
both of its charts and their overlap, keeping the stationary attaching tube. -/
def Stage.transport {S S' : Set TraceSpace} {v : Tube} (s : Stage v S) (e : SmoothEquivOn S S') :
    Stage v S' := by
  have hb : s.base '' carved ⊆ S := subset_union_left.trans s.cover.ge
  have hh : s.handle '' twoHandle ⊆ S := subset_union_right.trans s.cover.ge
  refine ⟨e.f ∘ s.base, e.f ∘ s.handle, e.map_chart carved_open s.base_chart
      (mapsTo_iff_image_subset.mpr hb), e.map_chart handle_open_domain s.handle_chart
      (mapsTo_iff_image_subset.mpr hh), ?_, ?_, ?_, s.maps, ?_⟩
  · rw [image_comp, image_comp, ← image_union, ← s.cover]
    exact Subset.antisymm (fun y hy => ⟨_, e.map_g hy, e.right_inv hy⟩) e.map_f.image_subset
  · rw [image_comp]
    exact e.open_image hb s.base_open
  · rw [image_comp]
    exact e.open_image hh s.handle_open
  · intro a ha p hp
    rw [← s.seam a ha p hp]
    exact e.left_inv.injOn.eq_iff (hb (mem_image_of_mem _ ha)) (hh (mem_image_of_mem _ hp))


/-- A description with the stationary handle attached first. -/
def Staged (u v : Tube) (T : Set TraceSpace) : Prop :=
  ∃ (S : Set TraceSpace) (s : Stage v S) (blue : HandleDomain → TraceSpace), Attaches s u blue T

private theorem smaller_source_open {X : Type*} [TopologicalSpace X] {S T A : Set X}
    (hs : S ⊆ T) (ha : IsOpen (Subtype.val ⁻¹' A : Set T)) :
    IsOpen (Subtype.val ⁻¹' A : Set S) :=
  ha.preimage (continuous_inclusion hs)

/-- Separate the stationary handle from a three-chart atlas. Its union with the
base is an open partial stage, whose intersection with blue is exactly its old collar. -/
theorem staged_of_charts {T : Set TraceSpace} {tube : Bool → Tube}
    (hC : Charts tube T) : Staged (tube false) (tube true) T := by
  obtain ⟨b,h,bc,hc,cov,bo,ho,dh,compat⟩ := hC
  let S := b '' carved ∪ h true '' twoHandle
  have cov' : T = S ∪ h false '' twoHandle := by rw [cov]; dsimp [S]; ac_rfl
  have sub : S ⊆ T := subset_union_left.trans cov'.ge
  let s : Stage (tube true) S := ⟨b, h true, bc, hc true, rfl, smaller_source_open sub bo,
    smaller_source_open sub (ho true), (compat true).1, (compat true).2⟩
  refine ⟨S, s, h false, hc false, cov', bo.union (ho true), ho false, (compat false).1, ?_⟩
  intro y hy p hp
  constructor
  · intro he
    rcases hy with ⟨a,ha,rfl⟩ | hgreen
    · obtain ⟨hov,rfl⟩ := ((compat false).2 a ha p hp).mp he
      exact ⟨hov,rfl⟩
    · exact (disjoint_left.mp dh (mem_image_of_mem _ hp) (he ▸ hgreen)).elim
  · rintro ⟨hov, rfl⟩
    exact ((compat false).2 _ ((compat false).1 hov) p hp).mpr ⟨hov,rfl⟩

/-- Reassemble a three-chart atlas from the partial stage and one attached chart.
The disjointness of the tubes makes the two full handle images disjoint. -/
theorem charts_of_staged {T : Set TraceSpace} {tube : Bool → Tube}
    (hrt : Disjoint (tubeImage (tube false)) (tubeImage (tube true)))
    (hA : Staged (tube false) (tube true) T) :
    Charts tube T := by
  obtain ⟨S, s, blue, att⟩ := hA
  have hb : s.base '' carved ⊆ S := subset_union_left.trans s.cover.ge
  have hh : s.handle '' twoHandle ⊆ S := subset_union_right.trans s.cover.ge
  let h : Bool → HandleDomain → TraceSpace := fun i => cond i s.handle blue
  refine ⟨s.base, h, s.base_chart, ?_, ?_, open_in_open hb att.stage_open s.base_open, ?_, ?_, ?_⟩
  · intro i
    cases i
    · exact att.chart
    · exact s.handle_chart
  · change T = s.base '' carved ∪ (blue '' twoHandle ∪ s.handle '' twoHandle)
    apply att.cover.trans
    conv_lhs => rw [s.cover]
    ac_rfl
  · intro i
    cases i
    · exact att.blue_open
    · exact open_in_open hh att.stage_open s.handle_open
  · apply disjoint_left.mpr
    rintro _ ⟨p, hp, rfl⟩ ⟨q,hq,he⟩
    obtain ⟨hp', hc⟩ := (att.seam _ (hh (mem_image_of_mem _ hq)) p hp).mp he
    obtain ⟨hq', eq⟩ := (s.seam _ (att.maps hp') _ hq).mp hc.symm
    exact disjoint_left.mp hrt (attach_mem_tubeImage _ hp')
      ((congrArg Prod.fst eq).symm ▸ attach_mem_tubeImage _ hq')
  · intro i
    cases i
    · refine ⟨att.maps, fun a ha p hp => ?_⟩
      change s.base a = blue p ↔ _
      rw [att.seam _ (hb (mem_image_of_mem _ ha)) p hp]
      exact and_congr_right fun hov =>
        ((show InjOn s.base carved from fun x hx y hy hxy => congrArg Subtype.val
          (s.base_chart.2.1.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy)).eq_iff ha (att.maps hov))
    · exact ⟨s.maps, s.seam⟩

theorem handleAtlas_iff_staged {J : Bool → Knot} {T : Set TraceSpace} :
    HandleAtlas J T ↔ ∃ tube : Bool → Tube,
      (∀ i, IsZeroFraming (J i) (tube i)) ∧
      Disjoint (tubeImage (tube false)) (tubeImage (tube true)) ∧
      (∀ i, Disjoint (tubeImage (tube i)) redCircle) ∧ Staged (tube false) (tube true) T := by
  constructor
  · rintro ⟨u,b,h,hf,dt,dr,bc,hc,cov,bo,ho,dh,ov⟩
    exact ⟨u,hf,dt,dr,staged_of_charts ⟨b,h,bc,hc,cov,bo,ho,dh,ov⟩⟩
  · rintro ⟨u,hf,dt,dr,hs⟩
    obtain ⟨b,h,bc,hc,cov,bo,ho,dh,ov⟩ := charts_of_staged dt hs
    exact ⟨u,b,h,hf,dt,dr,bc,hc,cov,bo,ho,dh,ov⟩


/-- In the interior obtained by attaching just the stationary handle, one
diffeomorphism carries the entire new attaching collar onto the old one. -/
def CollarMove (stationary old newTube : Tube) : Prop :=
  ∀ (S : Set TraceSpace) (s : Stage stationary S), ∃ e : SmoothEquivOn S S,
    ∀ p ∈ overlap, e.f (s.base (attach newTube p)) = s.base (attach old p)

private def inverseEquiv {X Y : Set TraceSpace} (e : SmoothEquivOn X Y) : SmoothEquivOn Y X :=
  ⟨e.g, e.f, e.map_g, e.map_f, e.right_inv, e.left_inv, e.smooth_g, e.smooth_f⟩

theorem CollarMove.symm {w u v : Tube} (h : CollarMove w u v) (hv : MapsTo (attach v) overlap carved) :
    CollarMove w v u := by
  intro S s
  obtain ⟨e, he⟩ := h S s
  refine ⟨inverseEquiv e, fun p hp => ?_⟩
  change e.g (s.base (attach u p)) = s.base (attach v p)
  rw [← he p hp]
  exact e.left_inv (s.cover.ge (Or.inl (mem_image_of_mem _ (hv hp))))

theorem Staged.slide {w u v : Tube} {T : Set TraceSpace} (a : Staged u w T)
    (h : CollarMove w u v) (hv : MapsTo (attach v) overlap carved) : Staged v w T := by
  obtain ⟨S,s,blue,att⟩ := a
  obtain ⟨e,he⟩ := h S s
  exact ⟨S, s.transport e, blue, att.of_collar_eq _ hv (fun p hp => he p hp)⟩

/-- A relative collar move after the stationary attachment gives equivalent
prescribed atlases on every trace subset, in both directions. -/
theorem charts_iff_of_collarMove {t t' : Bool → Tube} (hfixed : t' true = t true)
    (h : CollarMove (t true) (t false) (t' false))
    (hc : Disjoint (tubeImage (t false)) (tubeImage (t true)))
    (hc' : Disjoint (tubeImage (t' false)) (tubeImage (t' true)))
    (hr : Disjoint (tubeImage (t false)) redCircle)
    (hr' : Disjoint (tubeImage (t' false)) redCircle)
    (T : Set TraceSpace) : Charts t T ↔ Charts t' T := by
  have hu := maps_attach_carved hr
  have hv := maps_attach_carved hr'
  constructor
  · intro a
    apply charts_of_staged hc'
    rw [hfixed]
    exact (staged_of_charts a).slide h hv
  · intro a
    have ha := staged_of_charts a
    rw [hfixed] at ha
    exact charts_of_staged hc (ha.slide (h.symm hv) hu)

end Submission.Lib.KirbyStage
