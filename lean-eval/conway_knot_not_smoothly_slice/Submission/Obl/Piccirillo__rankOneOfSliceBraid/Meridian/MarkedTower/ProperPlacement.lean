-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/ProperPlacement.lean.
-- Adapted from o150/x0392 at 715ed45, ProperPlacement.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PairedPosition

open Set Function Geometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

/-- For a disk meeting a prescribed wall only at the marked rim, general
position can preserve this contact, even when the open side has no uniform
clearance near the rim. A compact clean collar is held fixed. -/
theorem place_proper_mesh {E Y : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace Y] [T2Space Y] (π : E → Y) (pLoc : IsLocalHomeomorph π)
    (two : ∀ a b d : E, π a = π b → π a = π d → a = b ∨ a = d ∨ b = d)
    (r : Y → R3) (rLoc : IsLocalHomeomorph r)
    (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite) (c : PlanarCoordinates K)
    (reg : closure (interior (c.project '' K.space)) = c.project '' K.space)
    (f : R3 → E) (cf : ContinuousOn f K.space) (inj : InjOn f K.space)
    (aff : ∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn (r ∘ π ∘ f) A (sourceHull s))
    {R : Set R3} (cr : IsCompact R) (sub : R ⊆ K.space)
    (rim : ∀ x ∈ K.space, c.project x ∉ interior (c.project '' K.space) → x ∈ R)
    (clean : ∀ x ∈ R, ∀ y ∈ K.space, π (f x) = π (f y) → x = y)
    {O : Set Y} (op : IsOpen O) (proper : MapsTo (π ∘ f) (K.space \ R) O)
    (W : Set (K.space × E)) (ow : IsOpen W) (within : ∀ x : K.space, (x,f x) ∈ W) :
    ∃ (J : SimplicialComplex ℝ R3) (g : R3 → E) (U : Set R3) (d : PlanarCoordinates J),
      J.faces.Finite ∧ J.space = K.space ∧ d.project = c.project ∧ d.lift = c.lift ∧
      ContinuousOn g K.space ∧ InjOn g K.space ∧ (∀ x : K.space, (x,g x) ∈ W) ∧
      IsOpen U ∧ R ⊆ U ∧ EqOn g f (K.space ∩ U) ∧ MapsTo (π ∘ g) (K.space \ R) O ∧
      Nonempty (PairedDiagram d (π ∘ g) r) := by
  classical
  let X := K.space
  let : CompactSpace X := isCompact_iff_compactSpace.mp
    (fin.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ))
  let pf : X → Y := fun x => π (f x.val)
  have cF := continuousOn_iff_continuous_domRestrict.mp cf
  have loc : IsLocallyInjective pf := pLoc.isLocallyInjective.comp_right cF
    (fun a b e => Subtype.ext (inj a.2 b.2 e))
  let R₀ : Set X := Subtype.val ⁻¹' R
  have single (x : X) (hx : x ∈ R₀) (y : X) (eq : pf x = pf y) : x = y :=
    Subtype.ext (clean x.val hx y.val y.2 eq)
  obtain ⟨Z,oz,rz,one⟩ := clean_neighborhood pf (pLoc.continuous.comp cF) loc single
  obtain ⟨V,ov,rv,hV⟩ := normal_exists_closure_subset
    (show IsClosed R₀ from cr.isClosed.preimage continuous_subtype_val) oz rz
  let B := (Subtype.val : X → R3) '' closure V
  have cb : IsCompact B := isClosed_closure.isCompact.image continuous_subtype_val
  have rB : R ⊆ B := fun x hx => ⟨⟨x,sub hx⟩,subset_closure (rv hx),rfl⟩
  have cleanB (x) (hx : x ∈ B) (y) (hy : y ∈ X) (eq : π (f x) = π (f y)) : x = y := by
    obtain ⟨z,hz,rfl⟩ := hx
    exact congrArg Subtype.val (one z (hV hz) ⟨y,hy⟩ eq)
  let Q : Set (X × E) := W ∩ (Prod.fst ⁻¹' V ∪ (π ∘ Prod.snd) ⁻¹' O)
  have oq : IsOpen Q := ow.inter ((ov.preimage continuous_fst).union
    (op.preimage (pLoc.continuous.comp continuous_snd)))
  have inQ (x : X) : (x,f x.val) ∈ Q := by
    refine ⟨within x,?_⟩
    by_cases xr : x.val ∈ R
    · exact Or.inl (rv xr)
    · exact Or.inr (proper ⟨x.2,xr⟩)
  obtain ⟨J,g,U,d,finite,space,proj,lift,cg,ig,points,ou,inU,fix,diagram⟩ :=
    place_paired_diagram π pLoc two r rLoc K fin c reg f cf inj aff cb
      (fun x hx h => rB (rim x hx h)) cleanB Q oq inQ
  refine ⟨J,g,U,d,finite,space,proj,lift,cg,ig,fun x => (points x).1,ou,rB.trans inU,fix,?_,diagram⟩
  intro x hx
  rcases (points ⟨x,hx.1⟩).2 with atV | good
  · have hb : x ∈ B := ⟨⟨x,hx.1⟩,subset_closure atV,rfl⟩
    change π (g x) ∈ O
    rw [fix ⟨hx.1,inU hb⟩]
    exact proper hx
  · exact good

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
