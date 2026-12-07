-- Adapted from o011 x0019, 37ebac3.
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.SlabTracks
import Submission.Obl.Piccirillo__wordOfGeometricBraid.PointConfigurations
import Submission.Lib.BraidBands.WordPermutation

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.RectanglePages

open Function Set Complex
open Submission.Lib.DiskMeridians (Conf standardConf standardPoint crossingPoint GeometricBraid PositiveLoops loopValue)
open Submission.Obl.Piccirillo__wordOfGeometricBraid (confOf conf_ext continuous_confOf)
open Submission.Lib.BraidBands (letterPerm endPos_single)
open scoped unitInterval

variable {n : ℕ} {g : ℤ}

attribute [local irreducible] slabHomotopy boxPoint

private theorem index_inj (n : ℕ) : Injective (fun i : Fin n => i.val+1) :=
  fun _ _ h => Fin.ext (Nat.add_right_cancel h)

private theorem swapped (hg : 0 < g.natAbs ∧ g.natAbs < n) (i : Fin n) :
    Equiv.swap g.natAbs (g.natAbs+1) (i.val+1) = (letterPerm (hg.1.trans hg.2) g i).val+1 := by
  rw [← endPos_single _ hg]
  by_cases hl : i.val+1 = g.natAbs
  · simp [Submission.Lib.BraidLee.endPos,hl]
  by_cases hr : i.val+1 = g.natAbs+1
  · simp [Submission.Lib.BraidLee.endPos,hr]
  rw [Equiv.swap_apply_of_ne_of_ne hl hr]
  change _ = if i.val+1 = g.natAbs then _ else if i.val+1 = g.natAbs+1 then _ else _
  rw [ite_eq_right hl,ite_eq_right hr]

private theorem neg_track (k p : ℕ) (t : ℝ) :
    star (crossingPoint k t p) = crossingPoint k (1-t) (Equiv.swap k (k+1) p) := by
  by_cases hl : p = k
  · subst p
    apply Complex.ext <;> simp [crossingPoint] <;> ring
  by_cases hr : p = k+1
  · subst p
    apply Complex.ext <;> simp [crossingPoint] <;> ring
  simp [crossingPoint,hl,hr,Equiv.swap_apply_of_ne_of_ne hl hr]

private noncomputable def family (n : ℕ) (g : ℤ) (s t : I) : Conf n :=
  confOf (fun i : Fin n => slabHomotopy g s t (i.val+1))
    ((slabHomotopy_injective g s.property t.property).comp (index_inj n))

private theorem family_cont (n : ℕ) (g : ℤ) : Continuous (fun z : I × I => family n g z.1 z.2) := by
  let param : I × I → ℝ × ℝ := fun z => (z.1.val,z.2.val)
  have hp : Continuous param := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  let f (z : I × I) (i : Fin n) := slabHomotopy g z.1 z.2 (i.val+1)
  have hi (z : I × I) : Injective (f z) := (slabHomotopy_injective g z.1.property z.2.property).comp (index_inj n)
  have hc (i : Fin n) : Continuous (fun z => f z i) := Continuous.comp
    (g := fun a : ℝ × ℝ => slabHomotopy g a.1 a.2 (i.val+1)) (f := param) (slabHomotopy_cont g (i.val+1)) hp
  exact continuous_confOf (p := f) hi hc

private theorem family_start (s : I) : family n g s 0 = standardConf n := by
  apply conf_ext
  change range (fun i : Fin n => slabHomotopy g s 0 (i.val+1)) = range standardPoint
  simp only [slabHomotopy_zero]; rfl

private theorem family_end (hg : 0 < g.natAbs ∧ g.natAbs < n) (s : I) : family n g s 1 = standardConf n := by
  apply conf_ext
  change range (fun i : Fin n => slabHomotopy g s 1 (i.val+1)) = range standardPoint
  simp_rw [slabHomotopy_one,swapped hg]
  exact (letterPerm (hg.1.trans hg.2) g).surjective.range_comp standardPoint

noncomputable def polygonLetter (hg : 0 < g.natAbs ∧ g.natAbs < n) : Path (standardConf n) (standardConf n) :=
  ⟨⟨fun t => family n g 0 t,(family_cont n g).comp (show Continuous (fun t : I => ((0:I),t)) from
      continuous_const.prodMk continuous_id)⟩,family_start (n := n) (g := g) 0,family_end hg 0⟩

theorem polygonLetter_points (hg : 0 < g.natAbs ∧ g.natAbs < n) (t : I) :
    ((polygonLetter hg t).val : Set ℂ) = range (fun i : Fin n => boxPoint g t (i.val+1)) := by
  change range (fun i : Fin n => slabHomotopy g 0 t (i.val+1)) = _
  simp [slabHomotopy]

private noncomputable def signedLetter (A : PositiveLoops n) (hg : 0 < g.natAbs ∧ g.natAbs < n) :=
  if 0 < g then A.loop g.natAbs hg else (A.loop g.natAbs hg).symm

private theorem family_target (A : PositiveLoops n) (hg : 0 < g.natAbs ∧ g.natAbs < n) (t : I) :
    family n g 1 t = signedLetter A hg t := by
  by_cases h : 0 < g
  · apply conf_ext
    rw [signedLetter,ite_eq_left h,A.points]
    change range (fun i : Fin n => slabHomotopy g 1 t (i.val+1)) = _
    simp [slabHomotopy,h]
  · apply conf_ext
    rw [signedLetter,ite_eq_right h]
    change range (fun i : Fin n => slabHomotopy g 1 t (i.val+1)) = ((A.loop _ hg (unitInterval.symm t)).val : Set ℂ)
    rw [A.points]
    simp only [slabHomotopy,Complex.ofReal_one,sub_self,zero_mul,one_mul,zero_add,ite_eq_right h]
    simp_rw [neg_track,swapped hg]
    exact (letterPerm (hg.1.trans hg.2) g).surjective.range_comp (fun i => crossingPoint g.natAbs (1-t) (i.val+1))

theorem polygonLetter_class (A : PositiveLoops n) (hg : 0 < g.natAbs ∧ g.natAbs < n) :
    FundamentalGroup.fromPath (.mk (polygonLetter hg)) = A.generator g := by
  let H : (polygonLetter hg).Homotopy (signedLetter A hg) :=
    { toFun := fun z => family n g z.1 z.2
      continuous_toFun := family_cont n g
      map_zero_left := fun _ => rfl
      map_one_left := family_target A hg
      prop' := by
        intro s t ht
        rcases ht with h|h
        · subst t; simp [family_start]
        · obtain rfl : t = 1 := h
          simp [family_end hg] }
  have e := congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr ⟨H⟩)
  rw [e,PositiveLoops.generator,dite_eq_left hg]
  by_cases h : 0 < g <;> simp only [signedLetter,h,↓reduceIte]
  rfl

theorem polygonLetter_word (A : PositiveLoops n) (hg : 0 < g.natAbs ∧ g.natAbs < n) :
    loopValue (polygonLetter hg) = A.wordClass [g] := by
  simp [loopValue,polygonLetter_class A hg,PositiveLoops.wordClass]

end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.RectanglePages
