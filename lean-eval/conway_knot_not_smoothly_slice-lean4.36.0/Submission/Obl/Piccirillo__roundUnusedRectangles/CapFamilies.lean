-- From o045, branch x0112 at 1ed384f, Submission/Obl/Piccirillo__matchSplitRims/CapFamilies.lean.
import Submission.Obl.Piccirillo__roundUnusedRectangles.Parameters
import Submission.Obl.Piccirillo__roundUnusedRectangles.Paths
import Submission.Obl.Piccirillo__roundUnusedRectangles.CapContraction

namespace Submission.Obl.Piccirillo__roundUnusedRectangles

open Set Function LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.RibbonBoundary Submission.Lib.PolygonRounding
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open scoped ContDiff

structure Cap where
  map : Plane → R3
  smooth : ContDiff ℝ ∞ map
  inj : InjOn map disk2
  immersion : ∀ x ∈ disk2, Injective (fderiv ℝ map x)

namespace Cap

def disk (C : Cap) := C.map '' disk2
def boundary (C : Cap) := C.map '' circle1
noncomputable def loop (C : Cap) := C.map ∘ unitCircle

theorem boundary_sub (C : Cap) : C.boundary ⊆ C.disk :=
  image_mono (fun _ h => le_of_eq h)

theorem loop_range (C : Cap) : range C.loop = C.boundary := by
  rw [loop, range_comp, unitCircle_range, boundary]

theorem simpleLoop (C : Cap) : SimpleLoop C.loop :=
  unitCircle_simpleLoop.map (S := disk2) (unitCircle_range ▸ (fun _ h => le_of_eq h))
    C.smooth.continuous.continuousOn C.inj

theorem compact_boundary (C : Cap) : IsCompact C.boundary := circle_compact.image C.smooth.continuous

theorem nullCones_boundary (C : Cap) : NullCones C.boundary := by
  rw [← C.loop_range]
  apply nullCones_range
  exact (C.smooth.differentiable (by simp)).comp (by unfold unitCircle; fun_prop)

theorem center_mem (C : Cap) : C.map 0 ∈ C.disk :=
  mem_image_of_mem _ (by norm_num [disk2])

theorem loop_mem (C : Cap) (s : ℝ) : C.loop s ∈ C.boundary :=
  C.loop_range ▸ mem_range_self s

end Cap

/-- Move a finite family of oriented cap boundaries, fixing the outer set. A source disk
and its own destination disk may intersect. Disks with distinct labels avoid one another,
including between the two configurations. -/
theorem move_cap_family {ι : Type*} [Fintype ι] {K : Set R3} (hK : IsClosed K)
    (hconn : IsPreconnected Kᶜ) (A B : ι → Cap)
    (ha : ∀ i, Disjoint (A i).disk K) (hb : ∀ i, Disjoint (B i).disk K)
    (haa : Pairwise (fun i j => Disjoint (A i).disk (A j).disk))
    (hbb : Pairwise (fun i j => Disjoint (B i).disk (B j).disk))
    (hab : ∀ i j, i ≠ j → Disjoint (A i).disk (B j).disk) :
    ∃ H : TopAmbientIsotopy, EqOn (H.H 1) id K ∧
      ∀ i s, H.H 1 ((A i).loop s) = (B i).loop s := by
  classical
  let moved (I : Finset ι) (j : ι) := if j ∈ I then B j else A j
  suffices hall : ∀ I : Finset ι, ∃ H : TopAmbientIsotopy, EqOn (H.H 1) id K ∧
      ∀ j s, H.H 1 ((A j).loop s) = (moved I j).loop s by
    simpa [moved] using hall Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨identityIsotopy,fun _ _ => rfl,by simp [moved, identityIsotopy]⟩
  | @insert i I hi ih =>
    obtain ⟨H,hH,hA⟩ := ih
    let others := ⋃ j : {j // j ≠ i}, (moved I j).boundary
    have hothers : IsClosed others := isClosed_iUnion_of_finite (fun j => (moved I j).compact_boundary.isClosed)
    have hn : NullCones others := NullCones.iUnion (fun j => (moved I j).nullCones_boundary)
    have disA : Disjoint (A i).disk others := by
      apply disjoint_iUnion_right.mpr
      intro j
      apply Disjoint.mono_right (moved I j).boundary_sub
      dsimp only [moved]
      split
      exacts [hab _ _ (Ne.symm j.2), haa (Ne.symm j.2)]
    have disB : Disjoint (B i).disk others := by
      apply disjoint_iUnion_right.mpr
      intro j
      apply Disjoint.mono_right (moved I j).boundary_sub
      dsimp only [moved]
      split
      exacts [hbb (Ne.symm j.2), (hab _ _ j.2).symm]
    have hp : JoinedIn (K ∪ others)ᶜ ((A i).map 0) ((B i).map 0) := by
      apply (joinedIn_diff hK.isOpen_compl hconn hn
        (show (A i).map 0 ∈ Kᶜ \ others from ⟨disjoint_left.mp (ha _) (A i).center_mem,
          disjoint_left.mp disA (A i).center_mem⟩)
        (show (B i).map 0 ∈ Kᶜ \ others from ⟨disjoint_left.mp (hb _) (B i).center_mem,
          disjoint_left.mp disB (B i).center_mem⟩)).mono
      exact fun _ h => not_or.mpr h
    obtain ⟨G,hG,he⟩ := relative_caps_of_joined_centers _ _ (A i).smooth (B i).smooth
      (A i).inj (B i).inj (A i).immersion (B i).immersion (hK.union hothers)
      (disjoint_union_right.mpr ⟨ha _,disA⟩) (disjoint_union_right.mpr ⟨hb _,disB⟩) hp
    have fix : EqOn (G.H 1) id (K ∪ others) := hG 1
    refine ⟨composeIsotopies H G, fun x hx => ?_, fun j s => ?_⟩
    · change G.H 1 (H.H 1 x) = x
      rw [hH hx]
      exact fix (Or.inl hx)
    · change G.H 1 (H.H 1 _) = _
      rw [hA]
      by_cases e : j = i
      · subst j
        simpa [moved,hi,Cap.loop,unitCircle,unitVec] using he (2 * Real.pi * s)
      · have hmem : (moved I j).loop s ∈ others :=
          mem_iUnion.mpr ⟨⟨j,e⟩,(moved I j).loop_mem s⟩
        rw [fix (Or.inr hmem)]
        simp [moved,e]

end Submission.Obl.Piccirillo__roundUnusedRectangles
