import Mathlib
import ChallengeDeps
import Submission.Lib.BandedUnlink
import Submission.Lib.RibbonImmersion
import Submission.Lib.RibbonSurface
import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.Coordinates
import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.Sweep

/-! Cut the original parameter surface along a Morse sweep adapted to the ribbon arcs. -/

namespace Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands

open Function Set Topology LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open scoped ContDiff Manifold

noncomputable section

theorem pullback_cuts {K R : Set Plane} (e : Plane ≃ₘ[ℝ] Plane) (C : Cuts (e '' K) (e '' R)) :
    ∃ D : Cuts K R, ∀ S, bandsImage D.band S = e ⁻¹' bandsImage C.band S := by
  let f (i : Fin C.count) := e.symm ∘ C.band i
  have atim (x : Plane) (S : Set Plane) : e.symm x ∈ S ↔ x ∈ e '' S := by
    constructor
    · exact fun h => ⟨e.symm x,h,e.apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩; simpa using hy
  have im (S : Set Plane) : bandsImage f S = e ⁻¹' bandsImage C.band S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,u,hu,eq⟩ := mem_iUnion.mp hx
      exact mem_iUnion_of_mem i ⟨u,hu,(e.apply_symm_apply _).symm.trans (congrArg e eq)⟩
    · intro hx
      obtain ⟨i,u,hu,eq⟩ := mem_iUnion.mp hx
      exact mem_iUnion_of_mem i ⟨u,hu,(congrArg e.symm eq).trans (e.symm_apply_apply x)⟩
  have dset : e.symm '' ((e '' K) \ bandsImage C.band width) = K \ bandsImage f width := by
    rw [im]
    ext x
    constructor
    · rintro ⟨p,⟨pk,hp⟩,rfl⟩
      exact ⟨(atim _ _).mpr pk,fun h => hp (by simpa using h)⟩
    · rintro ⟨hk,hn⟩
      exact ⟨e x,⟨mem_image_of_mem _ hk,hn⟩,e.symm_apply_apply x⟩
  let D : Cuts K R := {
    count := C.count
    band := f
    smooth := fun i => e.symm.contMDiff.contDiff.comp (C.smooth i)
    regular := fun i u hu => by
      change Injective (fderiv ℝ (e.symm ∘ C.band i) u)
      rw [fderiv_comp u (e.symm.contMDiff.contDiff.differentiable (by decide) _) ((C.smooth i).differentiable (by decide) _)]
      exact (diffeo_reg e.symm _).comp (C.regular i u hu)
    location := fun i u hu => ⟨(atim _ _).mpr (C.location i u hu).1,(atim _ _).trans (C.location i u hu).2⟩
    injective := fun u v eq => C.injective (e.symm.injective eq)
    disks := dset ▸ C.disks.image e.symm.continuous.continuousOn e.symm.injective.injOn }
  exact ⟨D,im⟩

theorem ribbon_cuts {d n : ℕ} (q : Bool → Fin n → Plane → Plane)
    (sq : ∀ b i, ContDiff ℝ ∞ (q b i))
    (rq : ∀ b i, ∀ u ∈ strip, Injective (fderiv ℝ (q b i) u))
    (iq : Injective (fun p : (Bool × Fin n) × ↥strip => q p.1.1 p.1.2 p.2))
    (loc : ∀ b i, ∀ u ∈ strip, q b i u ∈ domain d ∧
      (q b i u ∈ frontier (domain d) ↔ b = true ∧ (u.2 = 0 ∨ u.2 = 1))) :
    ∃ C : Cuts (domain d) (rim d),
      (∀ i t, t ∈ Icc (0:ℝ) 1 → q true i (1/2,t) ∈ bandsImage C.band width) ∧
      ∀ i t, t ∈ Icc (0:ℝ) 1 → q false i (1/2,t) ∈ interior (domain d) \ bandsImage C.band strip := by
  obtain ⟨e,z,zi,line,morse,inj,away⟩ := sweep_coordinates q sq rq iq loc
  let K := e '' domain d
  let R := e '' rim d
  let r (j : Option (Fin d)) := e ∘ clock j
  have ck : IsCompact K := (Lib.BranchedCoverSheets.domain_compact d).image e.continuous
  have bound : frontier K = R := (e.toHomeomorph.image_frontier (domain d)).symm.trans (congrArg (e '' ·) (frontier_rim d))
  have df (p) (hp : p ∈ R) : DefiningAt K R p := by
    obtain ⟨x,hx,rfl⟩ := hp
    exact (defined_rim hx).map e
  have sr (j) : ContDiff ℝ ∞ (r j) := e.contMDiff.contDiff.comp (clock_smooth j)
  have rr (j) (t : ℝ) : Injective (fderiv ℝ (r j) t) := by
    unfold r
    rw [fderiv_comp t (e.contMDiff.contDiff.differentiable (by decide) _) ((clock_smooth _).differentiable (by decide) _)]
    exact (diffeo_reg e _).comp (clock_reg j t)
  have cr : ⋃ j, r j '' Icc (0:ℝ) 1 = R := by
    dsimp only [r,R]
    rw [← clock_cover]
    simp only [image_iUnion,image_comp]
  obtain ⟨reg,turns⟩ := region_of_clocks ck bound df r sr rr cr (fun j t => mem_image_of_mem e (clock_mem j t)) morse inj
  let P := range (fun i : Fin n => z (true,i))
  let F := range (fun i : Fin n => z (false,i))
  have sep : Disjoint P F := by
    apply disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,he⟩
    exact Bool.false_ne_true (congrArg Prod.fst (zi he))
  have clear : Disjoint (Prod.fst '' reg.turns) P := by
    rw [turns]
    exact away.mono_right (by rintro _ ⟨i,rfl⟩; exact mem_range_self (true,i))
  obtain ⟨C,hit,avoid⟩ := sweep_cuts reg P F (finite_range _) (finite_range _) sep clear
  obtain ⟨D,im⟩ := pullback_cuts e C
  have hs (t : ℝ) (ht : t ∈ Icc 0 1) : ((1/2,t) : Plane) ∈ strip := ⟨⟨by norm_num,by norm_num⟩,ht⟩
  refine ⟨D,fun i t ht => ?_,fun i t ht => ?_⟩
  · rw [im]
    apply hit _ (mem_image_of_mem e (loc true i _ (hs t ht)).1)
    exact ⟨i,(line true i t ht).symm⟩
  · obtain ⟨hk,boundary⟩ := loc false i _ (hs t ht)
    refine ⟨?_,?_⟩
    · by_contra hi
      exact Bool.false_ne_true (boundary.mp ⟨subset_closure hk,hi⟩).1
    · rw [im]
      exact fun h => avoid _ h ⟨i,(line false i t ht).symm⟩

end
end Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands

open Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands in
theorem Submission.Piccirillo.cutRibbonImmersionIntoDisksAndBands : ∀ (d : ℕ) (g : Submission.Lib.RibbonSurface.Plane → LeanEval.KnotTheory.R3), Submission.Lib.RibbonImmersion.IsRibbon (Submission.Lib.RibbonSurface.domain d) g → ∃ B : Submission.Lib.BandedUnlink.Presentation d, Submission.Lib.BandedUnlink.Presentation.spatial B = g := by
  rintro d g ⟨sg,rg,n,q,sq,rq,iq,loc,coinc⟩
  obtain ⟨C,proper,partner⟩ := ribbon_cuts q sq rq iq loc
  exact presentation_of_cuts sg rg q (fun x hx y hy h => (coinc x hx y hy h).mp) C proper partner
