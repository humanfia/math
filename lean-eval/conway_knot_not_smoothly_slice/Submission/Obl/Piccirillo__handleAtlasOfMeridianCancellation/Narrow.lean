import Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation.Comparison
import Submission.Lib.MeridianModels

namespace Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation

open Set Function LeanEval.KnotTheory
open Lib.KnotTrace Lib.MarkedHandles
open Lib.MeridianModels (Compression narrow)
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped ContDiff

private theorem mem_iff_of_fixed {U : Set FourSpace} (e : FourSpace ≃ₜ FourSpace)
    (fixes : EqOn e id U) (a : FourSpace) : e a ∈ U ↔ a ∈ U := by
  constructor
  · intro ha
    have h : e a = a := e.injective (fixes ha)
    rwa [h] at ha
  · intro ha
    simpa only [show e a = a from fixes ha] using ha

private theorem mem_zero_iff {t : Tube} {k : ℝ} (c : Compression t k) (a : FourSpace) :
    c.map a ∈ zeroHandle ↔ a ∈ zeroHandle := by
  change (c.map a).2 < 0 ↔ a.2 < 0
  rw [c.height]

private theorem mem_carved_iff {t : Tube} {k : ℝ} (c : Compression t k)
    (red : Disjoint (tubeImage t) redCircle) (a : FourSpace) :
    c.map a ∈ carved ↔ a ∈ carved := by
  refine and_congr (mem_zero_iff c a) (not_congr (mem_iff_of_fixed c.map ?_ a))
  intro x hx
  rcases hx with h | h
  · exact c.outside x (fun ht => Set.disjoint_left.mp red ht h.1)
  · exact c.deep x (show x.2 = -2 from h.2).le

private theorem stays_in_tube {t : Tube} {k : ℝ} (c : Compression t k) {a : FourSpace}
    (ha : a.1 ∈ tubeImage t) : (c.map a).1 ∈ tubeImage t := by
  by_contra h
  have eq : c.map a = a := c.map.injective (c.outside _ h)
  exact h (by simpa only [eq] using ha)

/-- Reparametrizing a base patch by a smooth automorphism preserves its entire image. -/
private theorem pull_base {U : Set FourSpace} {T : Set TraceSpace} {b : FourSpace → TraceSpace}
    (c : Chart U T b) (e : FourSpace ≃ₜ FourSpace) (s : ContDiff ℝ ∞ e)
    (si : ContDiff ℝ ∞ e.symm) (keep : ∀ x, e x ∈ U ↔ x ∈ U) :
    Chart U T (b ∘ e.symm) ∧ (b ∘ e.symm) '' U = b '' U := by
  have image_eq : e.symm '' U = U := by
    rw [e.symm.image_eq_preimage_symm]
    exact Set.ext keep
  have maps : MapsTo e.symm U U := mapsTo_iff_image_subset.mpr image_eq.subset
  have bc : Chart U U e.symm := {
    maps := maps
    embedding := ((e.symm.image U).trans (Homeomorph.setCongr image_eq)).isOpenEmbedding
    regular := fun _ _ => regularAt_of_leftInverse si.contDiffAt
      (s.differentiable (by simp) _) (Filter.Eventually.of_forall e.apply_symm_apply) }
  exact ⟨c.comp bc, by rw [image_comp, image_eq]⟩

private theorem inverse_collar {t q : Tube} {a : FourSpace} {p : Handle}
    (e : FourSpace ≃ₜ FourSpace) (eq : e (attach t p) = attach q p) :
    e.symm a = attach t p ↔ a = attach q p := by
  rw [← eq]
  exact e.symm_apply_eq

noncomputable def TwoCharts.narrow {t : Tube} {k : ℝ} {T : Set TraceSpace} (z : TwoCharts t T)
    (c : Compression t k) : TwoCharts (Lib.MeridianModels.narrow k t) T := by
  obtain ⟨bc,img⟩ := pull_base z.base_chart c.map c.smooth c.smooth_inv (mem_zero_iff c)
  refine ⟨z.base ∘ c.map.symm,z.handle,bc,z.handle_chart,?_,?_⟩
  · rw [img]
    exact z.cover
  · intro a ha p hp
    have hmem := (mem_zero_iff c (c.map.symm a)).mp (by simpa using ha)
    change z.base (c.map.symm a) = _ ↔ _
    rw [z.meet _ hmem p hp]
    exact and_congr_right fun h => inverse_collar c.map (c.collar p h)

noncomputable def ThreeCharts.narrow {t : Bool → Tube} {k : ℝ} {T : Set TraceSpace} {J : Bool → Knot}
    (z : ThreeCharts t T) (ht : MarkedTubes J t) (c : ∀ i, Compression (t i) k) :
    ThreeCharts (fun i => Lib.MeridianModels.narrow k (t i)) T := by
  let e := (c false).map.trans (c true).map
  have keep (x : FourSpace) : e x ∈ carved ↔ x ∈ carved :=
    (mem_carved_iff (c true) (ht.red true) _).trans (mem_carved_iff (c false) (ht.red false) _)
  have collar (i : Bool) (p : Handle) (hp : p ∈ overlap) :
      e (attach (t i) p) = attach (Lib.MeridianModels.narrow k (t i)) p := by
    change (c true).map ((c false).map _) = _
    cases i
    · have hf := stays_in_tube (c false) (attach_mem_image (t false) hp)
      rw [(c true).outside _ (Set.disjoint_left.mp ht.disjoint hf), (c false).collar _ hp]
    · have hg := attach_mem_image (t true) hp
      rw [(c false).outside _ (Set.disjoint_right.mp ht.disjoint hg), (c true).collar _ hp]
  obtain ⟨bc,img⟩ := pull_base z.base_chart e ((c true).smooth.comp (c false).smooth)
    ((c false).smooth_inv.comp (c true).smooth_inv) keep
  refine ⟨z.base ∘ e.symm,z.handle,bc,z.handle_chart,?_,z.separate,?_⟩
  · rw [img]
    exact z.cover
  · intro i a ha p hp
    have hmem := (keep (e.symm a)).mp (by simpa using ha)
    change z.base (e.symm a) = _ ↔ _
    rw [z.meet i _ hmem p hp]
    exact and_congr_right fun h => inverse_collar e (collar i p h)

end Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation
