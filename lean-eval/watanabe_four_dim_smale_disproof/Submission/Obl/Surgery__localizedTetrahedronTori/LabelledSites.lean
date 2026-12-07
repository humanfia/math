-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/LabelledSites.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.RoomCompletion
import Submission.Obl.Surgery__localizedTetrahedronTori.StaticLeafTrace
import Submission.Obl.Surgery__localizedTetrahedronTori.VertexFlags

/-! A smooth spatial parametrization of each complete labelled site.
For an active stationary site, the physical page coordinate is read after
the exterior cut. Each of the four parametrizations extends globally. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.LabelledSites

open PhysicalKernels PhysicalSurgerySystem Set Filter Topology Function Classical
open Submission.Lib.TetrahedronIntegral
open scoped ContDiff Manifold

noncomputable section

variable (S : PhysicalSurgerySystem.System)

def readSite (a b : Bool) (i : Fin 4) : Equiv.Perm E :=
  if Active a b i then (placed S i).read else Equiv.refl _

theorem read_room (a b : Bool) (i : Fin 4) (x : E) :
    readSite S a b i x ∈ S.disk.room i ↔ x ∈ S.disk.room i := by
  unfold readSite
  split_ifs with h
  · have hi := active_le h
    let e := chart S.stationary S.moving S.disk i
    obtain ⟨p,rfl⟩ := e.surjective x
    have room (u : PhysicalPageCoordinates.P) :
        e u ∈ S.disk.room i ↔ u ∈ S.staticFamily.body := by
      rw [← image_body S.stationary S.staticFamily S.moving S.disk i]
      change e u ∈ e '' _ ↔ _
      simp only [original,hi,ite_true]
      exact ⟨fun ⟨v,hv,eq⟩ ↦ e.injective eq ▸ hv, fun hu ↦ ⟨u,hu,rfl⟩⟩
    rw [read_placed]
    change e ((localKernel S i).read (e.symm (e p))) ∈ _ ↔ e p ∈ _
    rw [e.symm_apply_apply,room,room]
    simp only [localKernel,hi,ite_true]
    exact StaticLeafTrace.preserves_body S.staticFamily p
  · rfl

private def idle (A : ResidualCharts.Cut E) (K : Set E) : SiteCompletion (A.toggle false) K :=
  ⟨Diffeomorph.refl _ _ _,fun _ _ ↦ rfl,fun _ _ ↦ EventuallyEq.rfl⟩

private def inactive (a b : Bool) (i : Fin 4) (hi : ¬Active a b i) :
    SiteCompletion (change S a b) (S.disk.room i) := by
  have part (k : Fin 4) (hk : k.val ≤ 1) (c : PairChoice.LeafColor) (v : Bool)
      (hne : v = true → k ≠ i) :
      Nonempty (SiteCompletion ((cut S k hk c).toggle v) (S.disk.room i)) := by
    cases v with
    | false => exact ⟨idle _ _⟩
    | true => exact ⟨((complete_neighbor S k i hk (hne rfl) c).some).toggle true⟩
  let U := (part 0 (by decide) .peg a (fun ha e ↦ hi (Or.inl ⟨e.symm,ha⟩))).some
  let V := (part 1 (by decide) .mark b (fun hb e ↦ hi (Or.inr ⟨e.symm,hb⟩))).some
  exact U.join V (first_second S a b)

private theorem completion_fixed (i : Fin 4) (hi : i.val ≤ 1) (c : PairChoice.LeafColor)
    {x : E} (hx : 1/2 < ‖x‖) : (completion S i c).symm x = x := by
  let e := chart S.stationary S.moving S.disk i
  let p := e.symm x
  have h : p ∉ S.staticFamily.carrier := by
    intro hp
    have h' : p ∈ track S.stationary S.staticFamily S.moving i := by simpa [track,hi] using hp
    have h'' := S.collar i p h'
    change ‖e (e.symm x)‖ < _ at h''
    rw [e.apply_symm_apply] at h''
    linarith
  have hfix := S.staticFamily.bounded true c.bits.1 c.bits.2 h
  change e (S.staticFamily.extDir true c.bits.1 c.bits.2 p) = x
  rw [hfix,e.apply_symm_apply]

structure Gauge (a b : Bool) (i : Fin 4) where
  map : E ≃ₘ[ℝ] E
  fixed : ∀ x, 1/2 < ‖x‖ → map x = x
  germ : ∀ x ∈ S.disk.room i, (readSite S a b i) ∘ (input S a b) =ᶠ[𝓝 ((change S a b).perm x)] map.symm

private def reference (i : Fin 4) : PairChoice.LeafColor := if i = 0 then .peg else .mark

private theorem active_germ (a b : Bool) (i : Fin 4) (ha : Active a b i)
    {x : E} (hx : x ∈ S.disk.room i) :
    readSite S a b i ∘ input S a b =ᶠ[𝓝 ((change S a b).perm x)] completion S i (reference i) := by
  rw [readSite,if_pos ha]
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · filter_upwards [(first_site S (a := true) (b := b) (x := x) hx).2] with y hy
    change (placed S 0).read ((change S true b).perm.symm y) = completion S 0 .peg y
    rw [hy,read_residual S 0 (by decide) .peg]
    exact congrArg (completion S 0 .peg) ((first S true).perm.apply_symm_apply _)
  · filter_upwards [(second_site S (a := a) (b := true) (x := x) hx).2] with y hy
    change (placed S 1).read ((change S a true).perm.symm y) = completion S 1 .mark y
    rw [hy,read_residual S 1 (by decide) .mark]
    exact congrArg (completion S 1 .mark) ((second S true).perm.apply_symm_apply _)

private theorem compose_idle {X : Type*} [TopologicalSpace X] (r k : Equiv.Perm X) (d : X → X)
    (hr : r = Equiv.refl X) (x : X) (hk : (k : X → X) =ᶠ[𝓝 x] d) :
    r ∘ k =ᶠ[𝓝 x] d := by subst r; exact hk

private theorem read_idle (a b : Bool) (i : Fin 4) (ha : ¬Active a b i) :
    readSite S a b i = Equiv.refl E := if_neg ha

private theorem inactive_germ (a b : Bool) (i : Fin 4) (ha : ¬ Active a b i)
    (U : SiteCompletion (change S a b) (S.disk.room i)) {x : E} (hx : x ∈ S.disk.room i) :
    readSite S a b i ∘ input S a b =ᶠ[𝓝 ((change S a b).perm x)] U.diffeo.symm :=
  compose_idle (readSite S a b i) (input S a b) U.diffeo.symm (read_idle S a b i ha)
    ((change S a b).perm x) ((change S a b).inverse_germ (U.agree x hx).symm)

def gauge (a b : Bool) (i : Fin 4) : Gauge S a b i := by
  by_cases ha : Active a b i
  · exact ⟨(completion S i (reference i)).symm,
      fun _ hx ↦ completion_fixed S i (active_le ha) (reference i) hx,
      fun _ hx ↦ active_germ S a b i ha hx⟩
  · let U := inactive S a b i ha
    exact ⟨U.diffeo,fun x hx ↦ U.fixed (fun h ↦ (not_le_of_gt hx) (change_bounded S a b h).le),
      fun _ hx ↦ inactive_germ S a b i ha U hx⟩

abbrev spatial (a b : Bool) (i : Fin 4) : E ≃ₘ[ℝ] E :=
  (S.disk.chart i).trans (gauge S a b i).map

theorem image_point (a b : Bool) (i : Fin 4) {u : E} (hu : u ∈ S.disk.room i) :
    (gauge S a b i).map (readSite S a b i u) = (change S a b).perm u := by
  have h := ((gauge S a b i).germ u hu).self_of_nhds
  change (readSite S a b i) ((change S a b).perm.symm ((change S a b).perm u)) = _ at h
  rw [Equiv.symm_apply_apply] at h
  exact (congrArg (gauge S a b i).map h).trans ((gauge S a b i).map.apply_symm_apply _)

theorem preimage_point (a b : Bool) (i : Fin 4) {x : E} (hx : x ∈ S.disk.room i) :
    let u := (readSite S a b i).symm x
    u ∈ S.disk.room i ∧ (gauge S a b i).map x = (change S a b).perm u := by
  let u := (readSite S a b i).symm x
  have eq : readSite S a b i u = x := (readSite S a b i).apply_symm_apply x
  have hu := (read_room S a b i u).mp (eq.symm ▸ hx)
  refine ⟨hu,?_⟩
  simpa only [eq] using image_point S a b i hu

end

end Submission.Obl.Surgery__localizedTetrahedronTori.LabelledSites
