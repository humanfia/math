-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/TubeFibers.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/TubeFibers.lean.
-- Adapted from LOT o011, branch x0254, d94b553, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/TubeFibers.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.PrismCycle

/-! The fibers of a physical closed PL tube over its polygonal core. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.SpatialPrism

open Set Function

noncomputable section

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def square (ε : ℝ) : Set (ℝ × ℝ) := Icc (-ε) ε ×ˢ Icc (-ε) ε

def brick (ε : ℝ) : Set PrismCoordinates := square ε ×ˢ Icc 0 1

theorem mem_brick {ε : ℝ} {p : PrismCoordinates} : p ∈ brick ε ↔ inBox ε p := by
  change ((-ε ≤ p.1.1 ∧ p.1.1 ≤ ε) ∧ -ε ≤ p.1.2 ∧ p.1.2 ≤ ε) ∧ p.2 ∈ Icc 0 1 ↔ _
  simp only [inBox,abs_le]
  tauto

theorem compact_brick (ε : ℝ) : IsCompact (brick ε) := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc

theorem regular_brick {ε : ℝ} (positive : 0 < ε) : closure (interior (brick ε)) = brick ε := by
  simp only [brick,square,interior_prod_eq,interior_Icc,closure_prod_eq,
    closure_Ioo (show -ε ≠ ε by linarith),closure_Ioo zero_ne_one]

def coreSet (C : I → SpatialPrism E) : Set E := ⋃ i, (C i).core '' Icc (0:ℝ) 1

def tubeSet (C : I → SpatialPrism E) (ε : ℝ) : Set E := ⋃ i, (C i).cell ε '' brick ε

/-- Along compatible closed cells the face identifications account for
every coincidence in a sufficiently thin tube. -/
structure GluedAt (next : I → I) (C : I → SpatialPrism E) (ε : ℝ) : Prop where
  follows : ∀ i, (C i).Follows (C (next i))
  overlaps : ∀ (i j : I) (x y : PrismCoordinates), inBox ε x → inBox ε y →
    (C i).cell ε x = (C j).cell ε y →
    (i = j ∧ x = y) ∨ (next i = j ∧ x.2 = 1 ∧ y.2 = 0 ∧ x.1 = y.1) ∨
    (next j = i ∧ y.2 = 1 ∧ x.2 = 0 ∧ y.1 = x.1)

theorem core_injective (C : SpatialPrism E) : Injective C.core := fun _ _ eq =>
  congrArg Prod.snd (C.place_injective eq)

theorem core_join {C D : SpatialPrism E} (follows : C.Follows D) : C.core 1 = D.core 0 := by
  simpa [core,finish,start,EdgeFrame.lastFace] using follows.face (0,0)

theorem edge_join {C D : SpatialPrism E} (follows : C.Follows D) {ε : ℝ} (w : ℝ × ℝ)
    (hw : w ∈ square ε) : C.cell ε (w,1) = D.cell ε (w,0) := by
  rcases w with ⟨u,v⟩
  unfold cell
  rw [C.frame.prism_end (abs_le.mpr hw.1) (abs_le.mpr hw.2),D.frame.prism_start]
  exact follows.face (u,v)

/-- Face identifications determine the fibers over the marked zero section,
also for cells with values in a covering space. -/
theorem fibers_from_faces {Y : Type*} {F : I → PrismCoordinates → Y} {next : I → I} {ε : ℝ}
    (width : 0 ≤ ε)
    (joins : ∀ i w, w ∈ square ε → F i (w,1) = F (next i) (w,0))
    (overlaps : ∀ i j x y, inBox ε x → inBox ε y → F i x = F j y →
      (i = j ∧ x = y) ∨ (next i = j ∧ x.2 = 1 ∧ y.2 = 0 ∧ x.1 = y.1) ∨
      (next j = i ∧ y.2 = 1 ∧ x.2 = 0 ∧ y.1 = x.1))
    (i j : I) (x y : PrismCoordinates) (hx : x ∈ brick ε) (hy : y ∈ brick ε) :
    F i x = F j y ↔ F i ((0,0),x.2) = F j ((0,0),y.2) ∧ x.1 = y.1 := by
  rcases x with ⟨u,t⟩
  rcases y with ⟨v,s⟩
  have zero : (0,0) ∈ square ε := ⟨⟨neg_nonpos.mpr width,width⟩,neg_nonpos.mpr width,width⟩
  constructor
  · intro eq
    rcases overlaps i j (u,t) (v,s) (mem_brick.mp hx) (mem_brick.mp hy) eq with
      ⟨rfl,h⟩ | ⟨rfl,ht,hs,h⟩ | ⟨rfl,hs,ht,h⟩
    · exact ⟨congrArg (fun x => F i ((0,0),x.2)) h,congrArg Prod.fst h⟩
    · change t = 1 at ht
      change s = 0 at hs
      subst t s
      exact ⟨joins i _ zero,h⟩
    · change t = 0 at ht
      change s = 1 at hs
      subst t s
      exact ⟨(joins j _ zero).symm,h.symm⟩
  · rintro ⟨eq,h⟩
    change u = v at h
    subst v
    have hit := overlaps i j ((0,0),t) ((0,0),s)
      (mem_brick.mp (show ((0,0),t) ∈ brick ε from ⟨zero,hx.2⟩))
      (mem_brick.mp (show ((0,0),s) ∈ brick ε from ⟨zero,hy.2⟩)) eq
    rcases hit with ⟨rfl,he⟩ | ⟨rfl,ht,hs,_⟩ | ⟨rfl,hs,ht,_⟩
    · exact congrArg (fun r => F i (u,r)) (congrArg Prod.snd he)
    · change t = 1 at ht
      change s = 0 at hs
      subst t s
      exact joins i u hx.1
    · change s = 1 at hs
      change t = 0 at ht
      subst t s
      exact (joins j u hx.1).symm

/-- Two prism parameters give equal points exactly when the physical
points of the core and the two transverse coordinates coincide. -/
theorem GluedAt.fibers {next : I → I} {C : I → SpatialPrism E} {ε : ℝ}
    (G : GluedAt next C ε) (width : 0 ≤ ε) (i j : I) (x y : PrismCoordinates)
    (hx : x ∈ brick ε) (hy : y ∈ brick ε) :
    (C i).cell ε x = (C j).cell ε y ↔ (C i).core x.2 = (C j).core y.2 ∧ x.1 = y.1 := by
  have h := fibers_from_faces width (F := fun i => (C i).cell ε)
    (fun k => edge_join (G.follows k)) G.overlaps i j x y hx hy
  have coreEq (k : I) (t : ℝ) (ht : 0 ≤ t) : (C k).cell ε ((0,0),t) = (C k).core t :=
    congrArg (C k).place ((C k).frame.prism_core ε t (mul_nonneg width ht))
  rwa [coreEq i _ hx.2.1,coreEq j _ hy.2.1] at h

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.SpatialPrism
