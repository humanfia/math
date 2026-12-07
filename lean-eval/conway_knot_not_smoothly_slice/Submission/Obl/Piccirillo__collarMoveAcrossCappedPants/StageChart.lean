import Submission.Obl.Piccirillo__collarMoveAcrossCappedPants.Regions
import Submission.Lib.TraceGluing

namespace Submission.Obl.Piccirillo__collarMoveAcrossCappedPants

open Set Filter Function Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.KirbyStage
open Submission.Lib.PantsBlock (Chart)
open Submission.Lib.MarkedHandles (carved)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped ContDiff

noncomputable section

def basePart := {p ∈ domain | 1 < radius (hand (bend p)).1}
def handlePart := {p ∈ domain | hand (bend p) ∈ twoHandle}
def baseParam (P : Chart) := floorMap P ∘ baseCoord ∘ bend
def handParam := hand ∘ bend

theorem baseParam_mem (P : Chart) {p : Q} (hp : p ∈ basePart) : baseParam P p ∈ carved :=
  floor_carved P hp.1 hp.2

theorem handParam_regular {p : Q} (hp : p ∈ domain) : RegularAt handParam p :=
  (hand_regular (zero_lt_one.trans (bend_mem hp).1)).comp (bend_regular hp)

theorem twoHandle_open' : IsOpen twoHandle :=
  (isOpen_lt (radius_cont.comp continuous_fst) continuous_const).inter
    (isOpen_lt (radius_cont.comp continuous_snd) continuous_const)

theorem basePart_open : IsOpen basePart := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨hp,hr⟩
  have h := radius_cont.continuousAt.comp (handParam_regular hp).smooth.fst.continuousAt
  exact inter_mem (domain_open.mem_nhds hp) (h.preimage_mem_nhds (lt_mem_nhds hr))

theorem handlePart_open : IsOpen handlePart := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨hp,hr⟩
  exact inter_mem (domain_open.mem_nhds hp) ((handParam_regular hp).smooth.continuousAt.preimage_mem_nhds
    (twoHandle_open'.mem_nhds hr))

theorem baseParam_regular (P : Chart) {p : Q} (hp : p ∈ basePart) : RegularAt (baseParam P) p := by
  obtain ⟨h,hr⟩ := hp
  have pos := zero_lt_one.trans hr
  have k := zero_lt_one.trans (bend_mem h).1
  let a := baseCoord (bend p)
  have ha : a.1 ∈ P.coord.source := P.definedOn (base_block h pos)
  have r : RegularAt (floorMap P) a := by
    apply regularAt_of_leftInverse (floorMap_smooth P ha) (g := floorBack P)
    · exact (floorBack_smooth P (P.coord.map_source ha)).differentiableAt (by decide)
    · filter_upwards [(P.coord.open_source.preimage (continuous_fst (X := Plane × ℝ) (Y := ℝ))).mem_nhds ha]
        with b hb
      exact Prod.ext (P.coord.left_inv hb) rfl
  exact r.comp (f := baseCoord ∘ bend) ((baseCoord_regular k pos).comp (bend_regular h))

theorem baseParam_inj (P : Chart) : InjOn (baseParam P) basePart := by
  intro p hp q hq eq
  have back {p : Q} (h : p ∈ basePart) :
      fromBase (floorBack P (baseParam P p)) = bend p := by
    have pos := zero_lt_one.trans h.2
    have e : floorBack P (baseParam P p) = baseCoord (bend p) :=
      Prod.ext (P.coord.left_inv (P.definedOn (base_block h.1 pos))) rfl
    rw [e]
    exact fromBase_base (zero_lt_one.trans (bend_mem h.1).1) pos
  exact bend_inj hp.1 hq.1 ((back hp).symm.trans ((congrArg (fromBase ∘ floorBack P) eq).trans (back hq)))

theorem handParam_inj : InjOn handParam handlePart := by
  intro p hp q hq eq
  exact bend_inj hp.1 hq.1 ((fromHand_hand (zero_lt_one.trans (bend_mem hp.1).1)).symm.trans
    ((congrArg fromHand eq).trans (fromHand_hand (zero_lt_one.trans (bend_mem hq.1).1))))

variable {P : Chart} {S : Set TraceSpace} (s : Stage (P.tube 1) S)

def realize (p : Q) : TraceSpace := by
  classical
  exact if p ∈ basePart then s.base (baseParam P p) else s.handle (handParam p)

theorem realize_base {p : Q} (hp : p ∈ basePart) : realize s p = s.base (baseParam P p) := by
  classical simp [realize,hp]

theorem realize_hand {p : Q} (hp : p ∈ handlePart) : realize s p = s.handle (handParam p) := by
  classical
  by_cases h : p ∈ basePart
  · rw [realize_base s h]
    apply (s.seam _ (baseParam_mem P h) _ hp.2).mpr
    exact ⟨⟨hp.2,h.2⟩,(hand_seam P hp.2 (bend_mem hp.1).1).symm⟩
  · simp [realize,h]

theorem parts_cover {p : Q} (hp : p ∈ domain) : p ∈ basePart ∨ p ∈ handlePart :=
  (covered hp).imp (fun h => ⟨hp,h⟩) (fun h => ⟨hp,h⟩)

theorem realize_maps : MapsTo (realize s) domain S := by
  intro p hp
  apply s.cover.ge
  rcases parts_cover hp with h | h
  · rw [realize_base s h]
    exact Or.inl (mem_image_of_mem _ (baseParam_mem P h))
  · rw [realize_hand s h]
    exact Or.inr (mem_image_of_mem _ h.2)

theorem chart_injOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {e : E → TraceSpace} (he : IsChartOn D e) : InjOn e D :=
  fun _ hx _ hy eq => congrArg Subtype.val (he.2.1.injective (a₁ := ⟨_,hx⟩) (a₂ := ⟨_,hy⟩) eq)

theorem realize_eq_base {p : Q} (hp : p ∈ domain) {a : FourSpace} (ha : a ∈ carved)
    (he : realize s p = s.base a) : p ∈ basePart ∧ baseParam P p = a := by
  rcases parts_cover hp with hb | hh
  · rw [realize_base s hb] at he
    exact ⟨hb,chart_injOn s.base_chart (baseParam_mem P hb) ha he⟩
  · rw [realize_hand s hh] at he
    obtain ⟨hov,eq⟩ := (s.seam _ ha _ hh.2).mp he.symm
    exact ⟨⟨hp,hov.2⟩,(eq.trans (hand_seam P hh.2 (bend_mem hp).1)).symm⟩

theorem realize_eq_hand {p : Q} (hp : p ∈ domain) {a : HandleDomain} (ha : a ∈ twoHandle)
    (he : realize s p = s.handle a) : p ∈ handlePart ∧ handParam p = a := by
  rcases parts_cover hp with hb | hh
  · rw [realize_base s hb] at he
    obtain ⟨hov,eq⟩ := (s.seam _ (baseParam_mem P hb) _ ha).mp he
    -- Recover all four handle coordinates from their images on the open overlap.
    let q := bend p
    let k := 1+a.2.1/16
    have ak : 0 < k := by
      have v := radius_sq a.2
      have r := ha.2
      have n := radius_nonneg a.2
      dsimp [k]
      nlinarith [sq_nonneg a.2.2, sq_nonneg (a.2.1+16)]
    have dx := direction_mem (zero_lt_one.trans hov.2)
    let u : Plane × ℝ := (green+k • direction a.1,a.2.2/16)
    have ru : radius (u.1-green) = k := by simp [u,radius_smul,abs_of_pos ak,mem_circle.mp dx]
    have kr : k ∈ Ioo (15/16) (17/16) := by
      have v := radius_sq a.2
      have r := ha.2
      dsimp [k]
      constructor <;> nlinarith [sq_nonneg a.2.2,radius_nonneg a.2,sq_nonneg (a.2.1+1),sq_nonneg (a.2.1-1)]
    have hu : u ∈ Submission.Lib.PantsBlock.block := by
      have t := rad_add (u.1-green) green
      rw [sub_add_cancel,ru,show radius green = 2 by norm_num [green,radius]] at t
      have v := rad_tri green u.1 blue
      rw [rad_sub_comm green u.1,ru,show radius (green-blue) = 4 by norm_num [green,blue,radius]] at v
      refine ⟨by linarith [kr.2],by change 1/2 ≤ radius (u.1-blue); linarith [kr.2],
        by change 1/2 ≤ radius (u.1-green); rw [ru]; linarith [kr.1],?_⟩
      have b := radius_sq a.2
      change |a.2.2/16| ≤ 1
      apply abs_le.mpr
      constructor <;> nlinarith [ha.2,radius_nonneg a.2,sq_nonneg a.2.1,sq_nonneg (a.2.2-16),sq_nonneg (a.2.2+16)]
    have ux : (baseCoord q).1 = u :=
      P.coord.injOn (P.definedOn (base_block hp (zero_lt_one.trans hb.2))) (P.definedOn hu)
        (congrArg Prod.fst eq)
    have rh : radius (hand q).1 = radius a.1 := by
      have tt : 1-radius (hand q).1 = 1-radius a.1 := congrArg Prod.snd eq
      linarith
    have kq := (base_radius (zero_lt_one.trans (bend_mem hp).1) (zero_lt_one.trans hb.2)).symm.trans
      ((congrArg (fun v : Plane × ℝ => radius (v.1-green)) ux).trans ru)
    have dir : direction (hand q).1 = direction a.1 := by
      have pos := congrArg Prod.fst ux
      change green + q.2 • direction (hand q).1 = green+k • direction a.1 at pos
      rw [kq] at pos
      exact (smul_right_injective _ ak.ne') (add_left_cancel pos)
    have y := congrArg Prod.snd ux
    change thick q.2 * q.1.2 = a.2.2/16 at y
    rw [kq,thick_near (by linarith [kr.2])] at y
    have hh' : handParam p = a := by
      refine Prod.ext ?_ (Prod.ext ?_ (by change q.1.2 = a.2.2; linarith))
      · rw [show (handParam p).1 = (hand q).1 from rfl, ← smul_direction (hand q).1,rh,dir,smul_direction]
      · change 16*(q.2-1) = a.2.1
        rw [kq]; dsimp [k]; ring
    exact ⟨⟨hp,show handParam p ∈ twoHandle from hh'.symm ▸ ha⟩,hh'⟩
  · rw [realize_hand s hh] at he
    exact ⟨hh,chart_injOn s.handle_chart hh.2 ha he⟩

theorem realize_inj : InjOn (realize s) domain := by
  intro p hp q hq eq
  rcases parts_cover hq with h | h
  · obtain ⟨h',ep⟩ := realize_eq_base s hp (baseParam_mem P h) (eq.trans (realize_base s h))
    exact baseParam_inj P h' h ep
  · obtain ⟨h',ep⟩ := realize_eq_hand s hp h.2 (eq.trans (realize_hand s h))
    exact handParam_inj h' h ep

theorem realize_smooth {p : Q} (hp : p ∈ domain) : ContDiffAt ℝ ∞ (realize s) p := by
  rcases parts_cover hp with h | h
  · apply ((s.base_chart.1.contDiffAt (carved_open.mem_nhds (baseParam_mem P h))).comp p
      (baseParam_regular P h).smooth).congr_of_eventuallyEq
    filter_upwards [basePart_open.mem_nhds h] with z hz using realize_base s hz
  · apply ((s.handle_chart.1.contDiffAt (twoHandle_open'.mem_nhds h.2)).comp p
      (handParam_regular hp).smooth).congr_of_eventuallyEq
    filter_upwards [handlePart_open.mem_nhds h] with z hz using realize_hand s hz

end
end Submission.Obl.Piccirillo__collarMoveAcrossCappedPants
