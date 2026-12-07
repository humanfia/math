-- Adapted from o046/x0235, commit e16d62d, Submission/Obl/Piccirillo__braidRibbonSurface/DoubleLocus.lean.
import Submission.Lib.RibbonImmersion

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open LeanEval.KnotTheory Set Function Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open Submission.Lib.RibbonImmersion
open scoped ContDiff

/-- Both preimages of every self-intersection, in the parameters of the old sheet. -/
def doubleLocus (K : Set Plane) (g : Plane → R3) : Set Plane :=
  {x ∈ K | ∃ y ∈ K, x ≠ y ∧ g x = g y}

/-- The entire double locus in parameter space is a compact union of smooth
marked intervals. Its spatial image can be avoided when perturbing a core. -/
theorem ribbon_double_curves {K : Set Plane} {g : Plane → R3} (ribbon : IsRibbon K g) :
    IsCompact (doubleLocus K g) ∧
      ∃ (n : ℕ) (a : Bool × Fin n → ℝ → R3), (∀ i, ContDiff ℝ ∞ (a i)) ∧
        g '' doubleLocus K g ⊆ ⋃ i, range (a i) := by
  obtain ⟨sg,_,n,q,sq,_,emb,loc,dbl⟩ := ribbon
  let c (i : Bool × Fin n) (t : ℝ) := q i.1 i.2 (1/2,t)
  have sc (i) : ContDiff ℝ ∞ (c i) := (sq i.1 i.2).comp (contDiff_const.prodMk contDiff_id)
  have axis : doubleLocus K g = ⋃ i, c i '' Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨hx,y,hy,hne,he⟩
      obtain ⟨b,i,t,ht,hx',_⟩ := (dbl x hx y hy hne).mp he
      exact mem_iUnion.mpr ⟨(b,i),t,ht,hx'.symm⟩
    · intro hx
      obtain ⟨⟨b,i⟩,t,ht,rfl⟩ := mem_iUnion.mp hx
      have hu : ((1/2,t) : Plane) ∈ strip := ⟨⟨by norm_num,by norm_num⟩,ht⟩
      have hx := (loc b i _ hu).1
      have hy := (loc (!b) i _ hu).1
      have ne : q b i (1/2,t) ≠ q (!b) i (1/2,t) := by
        intro he
        have e := emb (a₁ := ((b,i),⟨_,hu⟩)) (a₂ := ((!b,i),⟨_,hu⟩)) he
        have eb : b = !b := congrArg (fun p : (Bool × Fin n) × ↥strip => p.1.1) e
        cases b <;> contradiction
      exact ⟨hx,_,hy,ne,(dbl _ hx _ hy ne).mpr ⟨b,i,t,ht,rfl,rfl⟩⟩
  refine ⟨axis ▸ isCompact_iUnion (fun i => isCompact_Icc.image (sc i).continuous),
    n,fun i => g ∘ c i,fun i => sg.comp (sc i),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [axis] at hx
  obtain ⟨i,t,_,rfl⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i,t,rfl⟩

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
