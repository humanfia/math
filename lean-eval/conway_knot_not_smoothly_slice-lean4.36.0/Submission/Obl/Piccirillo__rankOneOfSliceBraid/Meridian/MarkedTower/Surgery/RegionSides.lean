-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/RegionSides.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/RegionSides.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/RegionSides.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.ComponentGerm

/-! Read off the quadrant of each incident planar region in the shrunken tube. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.ComponentGerm

open Set Function Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)

noncomputable section

variable {I E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
    {q : Y → E} {J : NestedPolygons (I × Bool)} {f : Plane → Y} {P : PairedCaps J f} {c : I}
    (G : ComponentGerm q P c) (N : J.Parents)

def sheet (s : Bool) : SheetPatch G.tube f (J.polygon (some (c,s))) s :=
  match s with
  | false => G.second
  | true => G.first

structure SourceCollar (s : Bool) where
  domain : Set Plane
  isOpen : IsOpen domain
  contains : J.rim (some (c,s)) ⊆ domain
  within : domain ⊆ (G.sheet s).domain
  keep : Bool
  sign : ∀ x ∈ domain, (x ∈ J.cap (some (c,s)) → orientedAxis keep (G.tube.scalar s (f x)) ≤ 0) ∧
    (x ∉ J.cap (some (c,s)) → 0 ≤ orientedAxis keep (G.tube.scalar s (f x)))
  adjacent : ∀ v x, x ∈ domain → x ∈ N.cutRegion v → v = some (c,s) ∨ v = N.parent (c,s)

/-- The source collars on the two sheets may be taken in arbitrarily small
prescribed source neighborhoods, missing all nonincident planar regions. -/
theorem source_collar [Finite I] [T2Space Y] (cf : ContinuousOn f (J.cap none)) (s : Bool)
    {V : Set Plane} (op : IsOpen V) (contains : J.rim (some (c,s)) ⊆ V) :
    ∃ C : SourceCollar G N s, C.domain ⊆ V := by
  obtain ⟨W,ow,inside,adj⟩ := N.near_rim (c,s)
  let B := G.sheet s
  let U := B.domain ∩ (W ∩ V)
  have oU : IsOpen U := B.isOpen.inter (ow.inter op)
  have ju : J.rim (some (c,s)) ⊆ U := subset_inter B.contains (subset_inter inside contains)
  let patch := B.restrict oU ju inter_subset_left
  obtain ⟨Z,keep,oz,jz,zu,sign⟩ := patch.signed_collar (P.core_mark cf (c,s))
  exact ⟨⟨Z,oz,jz,fun x hx => (zu hx).1,keep,sign,fun v x hx => adj v x (zu hx).2.1⟩,
    fun x hx => (zu hx).2.2⟩

namespace SourceCollar

variable {G N} {s : Bool}

theorem signed_region (C : SourceCollar G N s) (v : Option (I × Bool)) (x : Plane)
    (inC : x ∈ C.domain) (region : x ∈ N.cutRegion v) :
    (v = some (c,s) → orientedAxis C.keep (G.tube.scalar s (f x)) ≤ 0) ∧
    (v ≠ some (c,s) → 0 ≤ orientedAxis C.keep (G.tube.scalar s (f x))) := by
  constructor
  · rintro rfl
    exact (C.sign x inC).1 region.1
  · intro ne
    have eq := (C.adjacent v x inC region).resolve_left ne
    by_cases cap : x ∈ J.cap (some (c,s))
    · have front : x ∈ frontier (J.cap (some (c,s))) := ⟨subset_closure cap,region.2 (c,s) eq.symm⟩
      have rim : x ∈ J.rim (some (c,s)) := by rwa [(J.polygon _).frontier_closedRegion] at front
      rw [((G.sheet s).rim x (C.within inC)).mpr rim,map_zero]
    · exact (C.sign x inC).2 cap

end SourceCollar

private theorem negate_axis (s : Bool) (x : ℝ) : orientedAxis (!s) x = - orientedAxis s x := by
  cases s <;> simp [orientedAxis]

/-- In the reoriented tube the first cap lies on the negative horizontal
ray and the second cap on the positive vertical ray. Their exterior sides
occupy the other two rays. -/
theorem region_rays (L : SourceCollar G N true) (R : SourceCollar G N false) {δ : ℝ} (small : δ ≤ G.width)
    (v : Option (I × Bool)) (x : Plane) (region : x ∈ N.cutRegion v) (hit : f x ∈ G.tube.innerTube δ) (s : Bool)
    (collar : if s then x ∈ L.domain else x ∈ R.domain) :
    ∃ u : ℝ, (((G.tube.shrink small).oriented L.keep (!R.keep)).chart.symm ⟨f x,hit⟩).val.2 =
      crossingBranch 0 (seamSide v (c,s)) u := by
  classical
  let y : G.support := ⟨f x,G.tube.inner_sub hit⟩
  let z := (G.tube.chart.symm y).val.2
  have fst : G.tube.scalar true (f x) = z.1 := G.tube.scalar_in true y
  have snd : G.tube.scalar false (f x) = z.2 := G.tube.scalar_in false y
  change ∃ u, (orientedAxis L.keep z.1,orientedAxis (!R.keep) z.2) = crossingBranch 0 (seamSide v (c,s)) u
  cases s
  · have lc : x ∈ R.domain := collar
    have flat : z.1 = 0 := fst.symm.trans (G.second.flat x (R.within lc))
    have sign := R.signed_region v x lc region
    have first : orientedAxis L.keep z.1 = 0 := by rw [flat,map_zero]
    by_cases eq : v = some (c,false)
    · have bound := sign.1 eq
      rw [snd] at bound
      rw [seamSide,ite_eq_left eq]
      exact vertical_ray _ first true (by rw [negate_axis]; exact neg_nonneg.mpr bound)
    · have bound := sign.2 eq
      rw [snd] at bound
      rw [seamSide,ite_eq_right eq]
      exact vertical_ray _ first false (by rw [negate_axis]; exact neg_nonpos.mpr bound)
  · have lc : x ∈ L.domain := collar
    have flat : z.2 = 0 := snd.symm.trans (G.first.flat x (L.within lc))
    have sign := L.signed_region v x lc region
    have second : orientedAxis (!R.keep) z.2 = 0 := by rw [flat,map_zero]
    by_cases eq : v = some (c,true)
    · have bound := sign.1 eq
      rw [fst] at bound
      rw [seamSide,ite_eq_left eq]
      exact horizontal_ray _ second false bound
    · have bound := sign.2 eq
      rw [fst] at bound
      rw [seamSide,ite_eq_right eq]
      exact horizontal_ray _ second true bound

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.ComponentGerm
