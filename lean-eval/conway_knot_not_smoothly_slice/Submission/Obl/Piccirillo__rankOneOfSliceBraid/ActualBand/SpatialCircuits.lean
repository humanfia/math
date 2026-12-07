-- Adapted from this LOT tree, o011/x0328 at 573ba9e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/SpatialCircuits.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.JoinedArcs

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands

open Set Function Equiv Equiv.Perm LeanEval.KnotTheory
open Submission.Lib.BandedUnlink Submission.Lib.RibbonSurface Submission.Lib.BraidBands

noncomputable section

variable {d : ℕ} {B : Presentation d}

namespace Listing

variable (L : Listing B) (T : Finset (Fin B.bands))

def planarLoop := Circuit.loop (resolution L T) (L.path T)

def spatialLoop (q : Side B) := B.spatial ∘ L.planarLoop T q

theorem planar_continuous (q : Side B) : Continuous (L.planarLoop T q) :=
  Circuit.loop_continuous _ _ (L.path_join T) (fun a => (L.path_continuous T a).continuousOn) q

theorem planar_periodic (q : Side B) : Periodic (L.planarLoop T q) 1 :=
  Circuit.loop_periodic _ _ q

theorem planar_simple (q : Side B) : InjOn (L.planarLoop T q) (Ico 0 1) :=
  Circuit.loop_injOn _ _ (fun ht hu => L.path_unique T ht hu) q

theorem planar_range (q : Side B) :
    range (L.planarLoop T q) = ⋃ r : {i // (resolution L T).SameCycle q i},
      L.path T r '' Icc 0 1 :=
  (Circuit.loop_range _ _ q).trans (Circuit.walk_range _ _ (L.path_join T) q)

theorem planar_frontier (hn : 0 < B.bands) :
    (⋃ q : Side B, range (L.planarLoop T q)) = frontier (region B (↑T : Set _)ᶜ) := by
  rw [←L.path_cover T hn]
  ext x
  simp only [L.planar_range,mem_iUnion]
  constructor
  · rintro ⟨_,⟨q,_⟩,h⟩
    exact ⟨q,h⟩
  · rintro ⟨q,h⟩
    exact ⟨q,⟨q,SameCycle.rfl⟩,h⟩

theorem unique_frontier (hn : 0 < B.bands)
    (hc : ∀ q r, (resolution L T).SameCycle q r) (q : Side B) :
    range (L.planarLoop T q) = frontier (region B (↑T : Set _)ᶜ) := by
  rw [L.planar_range,←L.path_cover T hn]
  ext x
  simp only [mem_iUnion]
  exact ⟨fun ⟨r,h⟩ => ⟨r,h⟩,fun ⟨r,h⟩ => ⟨⟨r,hc q r⟩,h⟩⟩

theorem loop_on_spine (hn : 0 < B.bands) (q : Side B) (t : ℝ) :
    L.planarLoop T q t ∈ spine B := by
  have h := (L.planar_frontier T hn) ▸ mem_iUnion_of_mem q (mem_range_self (f := L.planarLoop T q) t)
  rw [region_frontier] at h
  rcases h with h|h
  · exact Or.inl h.2
  · obtain ⟨j,_,hf⟩ := mem_iUnion₂.mp h
    right
    apply mem_iUnion_of_mem j
    have incl (s : Bool) : foot B j s ⊆ bandSet B j := by
      rintro _ ⟨u,hu,rfl⟩
      exact mem_image_of_mem _ (show (_,_) ∈ strip from ⟨sideLevel_mem s,hu⟩)
    exact union_subset (incl false) (incl true) hf

theorem spatial_continuous (q : Side B) : Continuous (L.spatialLoop T q) :=
  B.smooth.continuous.comp (L.planar_continuous T q)

theorem spatial_periodic (q : Side B) : Periodic (L.spatialLoop T q) 1 :=
  (L.planar_periodic T q).comp _

theorem spatial_simple (hn : 0 < B.bands) (q : Side B) :
    InjOn (L.spatialLoop T q) (Ico 0 1) := by
  intro t ht u hu e
  exact L.planar_simple T q ht hu (spatial_inj_spine B (L.loop_on_spine T hn q t)
    (L.loop_on_spine T hn q u) e)

theorem orbit_of_spatial_meet (hn : 0 < B.bands) {q r : Side B} {t u : ℝ}
    (he : L.spatialLoop T q t = L.spatialLoop T r u) : (resolution L T).SameCycle q r := by
  let p := resolution L T
  let t' := t * Circuit.length p q
  let u' := u * Circuit.length p r
  have eq := spatial_inj_spine B (L.loop_on_spine T hn q t) (L.loop_on_spine T hn r u) he
  have labels := (L.path_unique T (t := Int.fract t') (u := Int.fract u')
    ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩ eq).1
  have a : p.SameCycle q ((p ^ ⌊t'⌋) q) := ⟨_,rfl⟩
  have b : p.SameCycle r ((p ^ ⌊u'⌋) r) := ⟨_,rfl⟩
  exact a.trans (labels ▸ b.symm)

/-- The selected partial resolution is one embedded, oriented spatial loop.
Its image is the actual spatial image of the whole resolved frontier. -/
theorem common_spatial_loop (hn : 0 < B.bands) :
    ∃ T : Finset (Fin B.bands), T.card = d ∧
      ∀ q : Side B, Continuous (L.spatialLoop T q) ∧ Periodic (L.spatialLoop T q) 1 ∧
        InjOn (L.spatialLoop T q) (Ico 0 1) ∧
        range (L.spatialLoop T q) = B.spatial '' frontier (region B (↑T : Set _)ᶜ) := by
  obtain ⟨S,hS,hc⟩ := exists_common_circuit L hn
  refine ⟨S,hS,fun q => ⟨L.spatial_continuous S q,L.spatial_periodic S q,L.spatial_simple S hn q,?_⟩⟩
  rw [←L.unique_frontier S hn hc q,←range_comp]
  rfl

end Listing
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands
