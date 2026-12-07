-- Adapted from: here:o018
import Submission.Lib.KirbyMovieChecks.PatchGraph

namespace Submission.Lib.KirbyMovieChecks

open Set Submission.Lib.KirbyBands

namespace PatchGraph

/-- Cut each parameter triangle by a planar polyhedron, then project the remaining
weights to the spatial vertices. -/
private def cutImage (u : Patch × Polyhedron 2) : Option (Polyhedron 3) :=
  Polyhedron.imagePoly (space u.1)
    ((Cell.closed (space u.1)).weights ++ Polyhedron.preimage (parameter u.1) u.2)

private theorem cutImage_correct (u : Patch × Polyhedron 2) (p : Polyhedron 3)
    (h : cutImage u = some p) :
    Polyhedron.points p = {x | ∃ w, normalized w ∧
      weighted (parameter u.1) w ∈ Polyhedron.points u.2 ∧ weighted (space u.1) w = x} := by
  rw [Polyhedron.imagePoly_correct h, Polyhedron.points_append, Polyhedron.preimage_points]
  ext x
  simp [Set.mem_image, Cell.weights_spec, Cell.closed, SignTest.holds, normalized, and_assoc]

def projectedSection (ps : List Patch) (s : Region 2) : Option (Region 3) :=
  (ps.product s).mapM cutImage

theorem projectedSection_correct {ps : List Patch} {s : Region 2} {r : Region 3}
    (h : projectedSection ps s = some r) (S : Set Plane)
    (hs : ∀ x, planeVec x ∈ Region.points s ↔ x ∈ S) :
    Region.points r = Prod.snd '' (graph ps ∩ Prod.fst ⁻¹' S) := by
  ext x
  rw [Region.evaluated_union cutImage_correct h x]
  constructor
  · rintro ⟨⟨p,q⟩, hpq, w, hw, hq, hx⟩
    obtain ⟨hp,hqs⟩ := List.mem_product.mp hpq
    let z := ∑ i, w i • p i
    refine ⟨z, ⟨⟨p,hp,(Cell.hull_weights p _).mpr ⟨w,hw.1,hw.2,rfl⟩⟩, (hs z.1).mp ?_⟩,
      (space_sum p w).trans hx⟩
    exact ⟨q,hqs,parameter_sum p w ▸ hq⟩
  · rintro ⟨z,⟨hg,hS⟩,rfl⟩
    obtain ⟨p,hp,w,hw,hd,hv⟩ := (mem_graph _ _).mp hg
    obtain ⟨q,hqs,hq⟩ := (hs z.1).mpr hS
    exact ⟨(p,q), List.mem_product.mpr ⟨hp,hqs⟩, w, hw, hd ▸ hq, hv⟩

def cuffCheck (ps : List Patch) (x₀ x₁ y₀ y₁ : ℚ) (l : Loop) : Option Bool := do
  let actual ← projectedSection ps (Rectangles.boundary x₀ x₁ y₀ y₁)
  let target ← Region.loopRegion l
  return actual.equalTest target

theorem cuffCheck_correct {ps : List Patch} {x₀ x₁ y₀ y₁ : ℚ} {l : Loop}
    (h : cuffCheck ps x₀ x₁ y₀ y₁ l = some true) :
    Prod.snd '' (graph ps ∩ Prod.fst ⁻¹' rim x₀ x₁ y₀ y₁) = locus l := by
  obtain ⟨actual,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨target,ht,h⟩ := Option.bind_eq_some_iff.mp h
  exact (projectedSection_correct ha _ (Rectangles.boundary_spec _ _ _ _)).symm.trans
    ((Region.eq_of_test (Option.some.inj h)).trans (Region.loopRegion_correct ht))

def domainCheck (ps : List Patch) : Option Bool := do
  let p ← project parameter ps
  return Region.equalTest p Rectangles.pantsRegion

private theorem domainCheck_correct {ps : List Patch} (h : domainCheck ps = some true) :
    Prod.fst '' graph ps = pants := by
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  ext x
  rw [← parameter_project hr x, Region.eq_of_test (Option.some.inj h), Rectangles.pants_spec]

def avoidsDot (ps : List Patch) (dot : Loop) :=
  ps.all fun p => (edges dot).all fun e => (Cell.closed (space p)).separated (Cell.edge e)

private theorem avoidsDot_correct {ps : List Patch} {dot : Loop} (h : avoidsDot ps dot = true) :
    Disjoint (Prod.snd '' graph ps) (locus dot) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,hz,rfl⟩ ⟨e,he,hx⟩
  obtain ⟨p,hp,w,hw,_,hv⟩ := (mem_graph _ _).mp hz
  have hd := Cell.disjoint_of_separated (List.all_eq_true.mp (List.all_eq_true.mp h p hp) e he)
  exact Set.disjoint_left.mp hd ⟨w,hw.1,hw.2,hv⟩ (Cell.edge_points _ ▸ hx)

/-- All the geometric conditions on the slide graph, including its three
exact boundary images. The three signed linking conditions are supplied separately. -/
def surfaceTest (ps : List Patch) (dot old fixed outer : Loop) : Prop :=
  domainCheck ps = some true ∧ functional ps parameter space = true ∧
    functional ps space parameter = true ∧ avoidsDot ps dot = true ∧
    cuffCheck ps 1 2 1 2 old = some true ∧ cuffCheck ps 3 4 1 2 fixed = some true ∧
    cuffCheck ps 0 5 0 3 outer = some true

scoped instance (ps : List Patch) (r b g n : Loop) : Decidable (surfaceTest ps r b g n) := by
  unfold surfaceTest
  infer_instance

theorem slide_of_surface {ps : List Patch} {dot old fixed outer : Loop}
    (h : surfaceTest ps dot old fixed outer)
    (h₁ : ZeroLink old fixed) (h₂ : ZeroLink old outer) (h₃ : ZeroLink fixed outer) :
    Slide dot old fixed outer := by
  obtain ⟨hd, hf, hs, hr, ho, hfix, hout⟩ := h
  exact ⟨ps, domainCheck_correct hd, fst_inj hf, snd_inj hs, avoidsDot_correct hr,
    cuffCheck_correct ho, cuffCheck_correct hfix, cuffCheck_correct hout, h₁, h₂, h₃⟩

end PatchGraph
end Submission.Lib.KirbyMovieChecks
