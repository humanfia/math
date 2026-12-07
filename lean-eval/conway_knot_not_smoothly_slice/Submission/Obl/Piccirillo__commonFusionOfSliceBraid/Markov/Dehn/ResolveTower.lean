import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.PlacedSpan

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Geometry LeanEval.KnotTheory

namespace PlacedSpan
variable {D B U : Set R3} {h : R3 ≃ₜ R3} {A : PreparedMeridian D B U h}
    {L : LiftedDisk (A.flatDisk.restrict D)} {S : DoubleCoverStep L} {W : Set L.ambient}
    (P : PlacedSpan S W) (H : MeridianFrame D B)

abbrev planeMap := S.down ∘ P.lift ∘ H.lift

theorem plane_continuous : ContinuousOn (P.planeMap H) H.triangle :=
  (S.down.continuous.comp_continuousOn P.continuous).comp H.lift.continuous_of_finiteDimensional.continuousOn
    (fun _ hx => H.carrier.subset (mem_image_of_mem _ hx))

def safeRegion := (W ∩ L.projection ⁻¹' interior A.side) \ ((S.down ∘ P.lift) '' (D ∩ frontier B))

theorem open_safeRegion (openW : IsOpen W) (hd : IsCompact D) : IsOpen P.safeRegion := by
  let := L.hausdorff
  apply (openW.inter (isOpen_interior.preimage L.projection.continuous)).sdiff
  exact ((hd.inter_right isClosed_frontier).image_of_continuousOn
    ((S.down.continuous.comp_continuousOn P.continuous).mono inter_subset_left)).isClosed

/-- Every projected double curve can be resolved in the open lower region
that stays on the prescribed side and misses the image of the entire rim. -/
theorem double_safe {x y : DiskPlane} (hx : x ∈ H.triangle) (hy : y ∈ H.triangle) (ne : x ≠ y)
    (eq : P.planeMap H x = P.planeMap H y) : P.planeMap H x ∈ P.safeRegion := by
  have xd := H.carrier.subset (mem_image_of_mem H.lift hx)
  have yd := H.carrier.subset (mem_image_of_mem H.lift hy)
  have xy := H.undo.injective.ne ne
  obtain ⟨rim,side⟩ := P.clear _ xd _ yd xy eq
  refine ⟨⟨(P.within _ xd).1,side⟩,?_⟩
  rintro ⟨z,⟨zd,zw⟩,hit⟩
  have distinct : z ≠ H.lift x := fun he => rim (he ▸ zw)
  exact (P.clear z zd _ xd distinct hit).1 zw

/-- A localized resolution of a finite transverse projected disk in its
original plane parameters. This formulation only tests the open set needed
for the ambient neighborhood and the wall. -/
def HasResolution : Prop :=
  ∃ g : DiskPlane → L.ambient, ContinuousOn g H.triangle ∧ InjOn g H.triangle ∧
    EqOn g (P.planeMap H) (frontier H.triangle) ∧
    g '' H.triangle ⊆ P.planeMap H '' H.triangle ∪ P.safeRegion ∧
    ∃ F : Finset (DiskPlane →ᵃ[ℝ] R3), ∀ x ∈ H.triangle, ∃ M ∈ F, L.projection (g x) = M x

theorem spans_of_resolution (hd : IsCompact D) (repaired : P.HasResolution H) : SpansIn A L W := by
  classical
  let := L.hausdorff
  let := isCompact_iff_compactSpace.mp hd
  obtain ⟨g,cg,ig,fixed,rangeG,F,form⟩ := repaired
  have into (x : D) : H.project x.val ∈ H.triangle := H.projected.subset (mem_image_of_mem _ x.property)
  let d (x : D) : L.ambient := g (H.project x.val)
  have cd : Continuous d := continuousOn_iff_continuous_domRestrict.mp (cg.comp H.project.continuous_of_finiteDimensional.continuousOn
    (fun x hx => into ⟨x,hx⟩))
  have idisk : Injective d := by
    intro x y eq
    have e := ig (into x) (into y) eq
    exact Subtype.ext ((H.source _ x.property).symm.trans ((congrArg H.lift e).trans (H.source _ y.property)))
  let p : D ≃ₜ range d := (show Continuous (Equiv.ofInjective d idisk) from cd.subtype_mk _).homeoOfEquivCompactToT2
  refine ⟨range d,p,?_,?_,F.image (fun M => M.comp H.project),?_⟩
  · rintro _ ⟨x,rfl⟩
    change g (H.project x.val) ∈ W ∩ L.projection ⁻¹' A.side
    rcases rangeG (mem_image_of_mem g (into x)) with ⟨z,hz,eq⟩|safe
    · exact eq ▸ P.within _ (H.carrier.subset (mem_image_of_mem H.lift hz))
    · exact ⟨safe.1.1,(interior_subset (s := A.side)) safe.1.2⟩
  · intro x hx
    have read := fixed ((H.rim_iff x.property).mp hx)
    exact read.trans ((congrArg (S.down ∘ P.lift) (H.source _ x.property)).trans ((congrArg S.down (P.fixed x hx)).trans (S.commutes x)))
  · intro x
    obtain ⟨M,hm,eq⟩ := form _ (into x)
    exact ⟨M.comp H.project,Finset.mem_image_of_mem _ hm,eq⟩

end PlacedSpan
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
