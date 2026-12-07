-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, PatchLift.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.AutonomousFiltration
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.LocalClip

/-! Pass an equivariant physical contraction to a neighborhood of the lifted
orbit in the index. Compactness of its time interval keeps the whole local
motion in the live chart. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.AutonomousFiber

open Set Topology Function Filter StoppedFlow OrbitExcision
open Submission.Lib.FiniteMorseApproximation Submission.Lib.FiniteBorelFiltration
open Submission.Lib.IsolatedRampIndex.FiniteIsolation Submission.Lib.IsolatedRampIndex.ExitQuotient

variable {b c N : ℕ} {Y : Type*} [TopologicalSpace Y] {B : Presentation b c N Y}

structure PhysicalPatch (f : State b c → ℝ) (x : State b c) where
  patch : Set (State b c)
  open_patch : IsOpen patch
  contains : x ∈ patch
  stable : Invariant patch
  move : C(unitInterval × patch,State b c)
  start : ∀ y, move (0,y) = y.val
  finish : ∀ y, f (move (1,y)) ≤ f x
  cap : ∀ t a, f x ≤ a → ∀ y, f y.val ≤ a → f (move (t,y)) ≤ a
  fixes : ∀ t y, critical f y.val → move (t,y) = y.val
  equivariant : ∀ z : ℂ, ‖z‖ = 1 → ∀ t y y', y'.val = rotate z y.val → move (t,y') = rotate z (move (t,y))

variable (F : Fiber B) {x : State b c} (P : PhysicalPatch F.f x)

theorem open_lift : IsOpen (B.liftSet P.patch) := by
  apply B.quotient.isQuotientMap.isOpen_preimage.mp
  have he : B.project ⁻¹' B.liftSet P.patch = Prod.fst ⁻¹' P.patch := by
    ext z; exact project_mem B P.stable z.1 z.2
  rw [he]
  exact P.open_patch.preimage continuous_fst

theorem lift_motion : ∃ H : C(unitInterval × B.liftSet P.patch,Y),
    ∀ t (y : P.patch) (w : Sphere N), H (t,⟨B.project (y.val,w),(project_mem B P.stable _ _).mpr y.property⟩) =
      B.project (P.move (t,y),w) := by
  let U := B.liftSet P.patch
  let D := B.project ⁻¹' U
  let proj := U.restrictPreimage B.project
  let q := Prod.map (id : unitInterval → unitInterval) proj
  have hq : IsOpenQuotientMap q := IsOpenQuotientMap.id.prodMap (B.quotient.restrictPreimage U)
  let y : C(D,P.patch) := ⟨fun d => ⟨d.val.1,(project_mem B P.stable _ _).mp d.property⟩,
    (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  let raw : C(unitInterval × D,Y) := ⟨fun z => B.project (P.move (z.1,y z.2),z.2.val.2),
    B.quotient.continuous.comp ((P.move.continuous.comp (continuous_fst.prodMk (y.continuous.comp continuous_snd))).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))⟩
  have coh (u v : unitInterval × D) (h : q u = q v) : raw u = raw v := by
    have ht : u.1 = v.1 := congrArg (fun z : unitInterval × U => z.1) h
    obtain ⟨g,hg,hy,hw⟩ := (B.fiber _ _).mp (congrArg (fun z : unitInterval × U => z.2.val) h)
    apply (B.fiber _ _).mpr
    refine ⟨g,hg,?_,hw⟩
    change rotate g (P.move (v.1,y v.2)) = P.move (u.1,y u.2)
    rw [ht,P.equivariant g hg v.1 (y v.2) (y u.2) hy.symm]
  refine ⟨ProjectiveCell.descend q hq.isQuotientMap raw coh,fun t u w => ?_⟩
  exact ProjectiveCell.descend_eq q hq.isQuotientMap raw coh
    (t,⟨(u.val,w),(project_mem B P.stable _ _).mpr u.property⟩)

private theorem tube {D : Type*} [TopologicalSpace D] (H : C(unitInterval × D,Y)) {V : Set Y}
    (hV : IsOpen V) : IsOpen {d | ∀ t, H (t,d) ∈ V} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro d hd
  obtain ⟨_,W,_,hw,hh,hdW,hinc⟩ := generalized_tube_lemma (isCompact_univ (X := unitInterval))
    (isCompact_singleton (x := d)) (hV.preimage H.continuous) (fun ⟨t,y⟩ ⟨_,hy⟩ => by
      obtain rfl : y = d := hy
      exact hd t)
  exact ⟨W,fun y hy t => @hinc (t,y) ⟨hh trivial,hy⟩,hw,hdW rfl⟩

private theorem chart_level (y : region (system F) parameter) (a : ℝ) :
    chart (system F) parameter y ∈ level (system F) parameter a ↔ F.a y.val ≤ a := by
  have ha := IndexChart.chart_action F.ψ _ F.T F.time_nonneg F.a y
  have hl := IndexChart.chart_live F.ψ _ F.T F.time_nonneg y
  exact ⟨fun h => ha.ge.trans (h hl),fun h _ => ha.le.trans h⟩

private theorem chart_rest (y : region (system F) parameter) (a : ℝ)
    (h : chart (system F) parameter y ∈ center (system F) parameter a) : Rest (system F) parameter y.val := by
  obtain ⟨z,he,hr,_⟩ := h
  have ez := live_unique (system F) parameter (resting_live _ _ hr) he
  exact (congrArg Subtype.val ez) ▸ hr

private theorem clip_embedding {X Z : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Z]
    (S : CappedSystem X) (p : Parameter) (c : ℝ) (j : C(Z,S.Space p)) (hj : IsOpenEmbedding j)
    {K : Set (S.Space p)} (hc : IsCompact K) (cover : K ⊆ range j)
    (H : C(unitInterval × Z,S.Space p)) (start : ∀ z, H (0,z) = j z)
    (cap : ∀ t a, c ≤ a → ∀ z, j z ∈ level S p a → H (t,z) ∈ level S p a)
    (fixes : ∀ t z, j z ∈ center S p c → H (t,z) = j z)
    (end_at : ∀ z, H (1,z) ∈ level S p c) : Nonempty (Clip S p c K) := by
  let e := hj.isEmbedding.toHomeomorph
  have he (z : range j) : j (e.symm z) = z.val := congrArg Subtype.val (e.apply_symm_apply _)
  let M := H.comp ((ContinuousMap.id unitInterval).prodMap (⟨e.symm,e.symm.continuous⟩ : C(range j,Z)))
  exact Clip.of_patch hc hj.isOpen_range cover M (fun z => (start _).trans (he z))
    (fun t a ha z hz => cap t a ha _ ((he z).symm ▸ hz))
    (fun t z hz => (fixes t _ ((he z).symm ▸ hz)).trans (he z)) (fun z => end_at (e.symm z))

include P in
theorem clip_orbit (hx : x ∈ F.K) (crit : critical F.f x) :
    Nonempty (Clip (system F) parameter (F.f x) (core F x)) := by
  let : T2Space Y := hausdorff B
  obtain ⟨H,eval⟩ := lift_motion F P
  let U := B.liftSet P.patch
  let G := region (system F) parameter
  have allorb : orbit x ⊆ P.patch := fun _ ⟨g,hg,he⟩ => he ▸ P.stable g hg x P.contains
  have hlift : B.liftSet (orbit x) ⊆ U := image_mono (Set.prod_mono_left allorb)
  have rep (y : U) : ∃ (u : P.patch) (w : Sphere N), B.project (u.val,w) = y.val := by
    obtain ⟨⟨u,w⟩,hu,he⟩ := y.property
    exact ⟨⟨u,hu.1⟩,w,he⟩
  have move (t) (y : U) {u : P.patch} {w : Sphere N} (e : B.project (u.val,w) = y.val) :
      H (t,y) = B.project (P.move (t,u),w) := by
    have he : (⟨B.project (u.val,w),(project_mem B P.stable _ _).mpr u.property⟩ : U) = y := Subtype.ext e
    exact he ▸ eval t u w
  have start (y : U) : H (0,y) = y.val := by
    obtain ⟨u,w,he⟩ := rep y
    rw [move 0 y he,P.start,he]
  have fixes (t) (y : U) (hk : y.val ∈ B.liftSet F.K) (hr : Rest (system F) parameter y.val) : H (t,y) = y.val := by
    obtain ⟨u,w,he⟩ := rep y
    have hy := (project_mem B F.invariant u.val w).mp (he.symm ▸ hk)
    rw [move t y he,P.fixes t u ((rest_iff F _ w hy).mp (he.symm ▸ hr)),he]
  let D := {u : U | ∀ t, H (t,u) ∈ G}
  have hD : IsOpen D := tube H (IndexChart.region_open ..)
  let k : C(D,G) := ⟨fun d => ⟨d.val.val,(start d.val) ▸ d.property 0⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hk : IsOpenEmbedding k := (IndexChart.region_open _ _ _).isOpenEmbedding_subtypeVal.of_comp k
    ((open_lift F P).isOpenEmbedding_subtypeVal.comp hD.isOpenEmbedding_subtypeVal)
  let j := (chart (system F) parameter).comp k
  have hj : IsOpenEmbedding j := (IndexChart.chart_isOpenEmbedding _ _ _ (system F).time_nonneg).comp hk
  let m : C(unitInterval × D,G) := ⟨fun z => ⟨H (z.1,z.2.val),z.2.property z.1⟩,
    (H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let M := (chart (system F) parameter).comp m
  refine clip_embedding (system F) parameter (F.f x) j hj
    (image_compact _ _ (lift_compact B (orbit_compact x)) (lift_region F hx crit)) ?_ M ?_ ?_ ?_ ?_
  · rintro _ ⟨u,hu,rfl⟩
    let y : U := ⟨u.val,hlift hu⟩
    obtain ⟨hb,hr,_⟩ := lift_rest F hx crit hu
    exact ⟨⟨y,fun t => (fixes t y hb hr).symm ▸ u.property⟩,rfl⟩
  · intro y
    exact congrArg (chart (system F) parameter) (Subtype.ext (start y.val))
  · intro t a ha y hy
    apply (chart_level F (m (t,y)) a).mpr
    obtain ⟨u,w,he⟩ := rep y.val
    have hya := (chart_level F (k y) a).mp hy
    change F.a y.val.val ≤ a at hya
    rw [← he,F.observes] at hya
    change F.a (H (t,y.val)) ≤ a
    rw [move t y.val he,F.observes]
    exact P.cap t a ha u hya
  · intro t y hy
    have hr := chart_rest F (k y) _ hy
    have hb : y.val.val ∈ B.liftSet F.K := by
      have hh := (k y).property 0 ⟨neg_nonpos.mpr F.time_nonneg,F.time_nonneg⟩
      change F.ψ 0 y.val.val ∈ interior (B.liftSet F.K) at hh
      rw [Flow.map_zero_apply] at hh
      exact interior_subset hh
    exact congrArg (chart (system F) parameter) (Subtype.ext (fixes t y.val hb hr))
  · intro y
    apply (chart_level F (m (1,y)) _).mpr
    obtain ⟨u,w,he⟩ := rep y.val
    change F.a (H (1,y.val)) ≤ F.f x
    rw [move 1 y.val he,F.observes]
    exact P.finish u

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.AutonomousFiber
