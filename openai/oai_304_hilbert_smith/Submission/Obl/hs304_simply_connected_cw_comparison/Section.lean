import Mathlib
import Submission.Obl.hs304_simply_connected_cw_comparison.Stages

/-!
# A cellular section of the singular simplices

For a cellular model `f : W → Y`, every singular `n`-simplex `sg` of `Y` lifts to a singular
simplex `s sg` of `W` with image in `skel (n + 1)`, `f ∘ s sg = sg`, compatibly with faces:
lift the vertices, then the edges along the lifted vertices, and so on.
-/

namespace Submission.Obl.hs304_simply_connected_cw_comparison

open CategoryTheory Convexity Opposite
open scoped Simplicial unitInterval

variable {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y] {f : C(W, Y)}
  {skel : ℕ → Set W}

/-- The face data of a singular simplex under a family `s`, as maps on the faces. -/
noncomputable def faceData {X Z : TopCat.{0}} {n : ℕ} (s : Sing X n → Sing Z n)
    (sg : Sing X (n + 1)) (i : Fin (n + 2)) : C(Simplex n × Unit, Z) :=
  (smap (s ((TopCat.toSSet.obj X).δ i sg))).comp ContinuousMap.fst

namespace CellularModel

variable (hM : CellularModel f skel)
include hM

/-- The properties of the section in dimension `n`. -/
def SectionGood (n : ℕ) (s : Sing (TopCat.of Y) n → Sing (TopCat.of W) n) : Prop :=
  (∀ sg x, f (smap (s sg) x) = smap sg x) ∧ (∀ sg x, smap (s sg) x ∈ skel (n + 1)) ∧
    ∀ sg : Sing (TopCat.of Y) (n + 1), FacesCompat (faceData s sg)

omit hM in
/-- Lifting a singular simplex with a given lift of its boundary. -/
theorem lift_simplex (hM : CellularModel f skel) {m : ℕ} (b : C(SBdry m, W))
    (hb : ∀ x, b x ∈ skel m) (sg : C(Simplex m, Y)) (hsg : ∀ x : SBdry m, f (b x) = sg x) :
    ∃ w : C(Simplex m, W), (∀ x, w x ∈ skel (m + 1)) ∧ (∀ x : SBdry m, w x = b x) ∧
      ∀ x, f (w x) = sg x :=
  hM.lift_of_homeo (simplexDisk m) (simplexDisk_bdry_iff m) b hb sg hsg

omit hM in
theorem exists_section (hM : CellularModel f skel) :
    ∃ s : ∀ n, Sing (TopCat.of Y) n → Sing (TopCat.of W) n, ∀ n,
      SectionGood (f := f) (skel := skel) n (s n) ∧
      ∀ (sg : Sing (TopCat.of Y) (n + 1)) (i : Fin (n + 2)),
        s n ((TopCat.toSSet.obj _).δ i sg) = (TopCat.toSSet.obj _).δ i (s (n + 1) sg) := by
  apply exists_seq (A := fun n => Sing (TopCat.of Y) n → Sing (TopCat.of W) n)
    (fun n s => SectionGood (f := f) (skel := skel) n s)
    (fun n s s' => ∀ (sg : Sing (TopCat.of Y) (n + 1)) (i : Fin (n + 2)),
        s ((TopCat.toSSet.obj _).δ i sg) = (TopCat.toSSet.obj _).δ i (s' sg))
  · -- vertices
    have hb : ∀ x : SBdry 0, False := fun x => sBdry_zero_empty x.1 x.2
    have key : ∀ sg : Sing (TopCat.of Y) 0, ∃ w : C(Simplex 0, W),
        (∀ x, w x ∈ skel 1) ∧ ∀ x, f (w x) = smap sg x := by
      intro sg
      obtain ⟨w, h1, -, h3⟩ := hM.lift_simplex (m := 0)
        ⟨fun x => (hb x).elim, continuous_of_discreteTopology⟩ (fun x => (hb x).elim)
        (smap sg) (fun x => (hb x).elim)
      exact ⟨w, h1, h3⟩
    choose w hw1 hw2 using key
    refine ⟨fun sg => ssimp (w sg), fun sg x => ?_, fun sg x => ?_, fun sg => facesCompat_zero _⟩
    · simp [hw2]
    · simp [hw1]
  · intro n s hs
    obtain ⟨hs1, hs2, hs3⟩ := hs
    -- the boundary datum of an `(n+1)`-simplex
    let b : Sing (TopCat.of Y) (n + 1) → C(SBdry (n + 1), W) := fun sg =>
      (glueFaces (faceData s sg) (hs3 sg)).comp
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ ()))
    have hbface : ∀ sg (i : Fin (n + 2)) (t : Simplex n),
        b sg ⟨face i t, face_mem_sBdry i t⟩ = smap (s ((TopCat.toSSet.obj _).δ i sg)) t := by
      intro sg i t
      show glueFaces (faceData s sg) (hs3 sg) (⟨face i t, face_mem_sBdry i t⟩, ()) = _
      rw [glueFaces_face]
      rfl
    have hbapply : ∀ sg (x : SBdry (n + 1)) (i : Fin (n + 2)), x.1.weights i = 0 →
        b sg x = smap (s ((TopCat.toSSet.obj _).δ i sg)) (faceRetract i x.1) := by
      intro sg x i hi
      show glueFaces (faceData s sg) (hs3 sg) (x, ()) = _
      rw [glueFaces_apply _ _ _ i hi]
      rfl
    have key : ∀ sg : Sing (TopCat.of Y) (n + 1), ∃ w : C(Simplex (n + 1), W),
        (∀ x, w x ∈ skel (n + 2)) ∧ (∀ x : SBdry (n + 1), w x = b sg x) ∧
          ∀ x, f (w x) = smap sg x := by
      intro sg
      apply hM.lift_simplex (b sg)
      · intro x
        obtain ⟨i, hi⟩ := x.2
        rw [hbapply sg x i hi]
        exact hs2 _ _
      · intro x
        obtain ⟨i, hi⟩ := x.2
        rw [hbapply sg x i hi, hs1, smap_δ_apply, face_faceRetract i x.1 hi]
    choose w hw1 hw2 hw3 using key
    have hR : ∀ (sg : Sing (TopCat.of Y) (n + 1)) (i : Fin (n + 2)),
        s ((TopCat.toSSet.obj _).δ i sg) = (TopCat.toSSet.obj _).δ i (ssimp (w sg)) := by
      intro sg i
      apply smap_injective
      ext t
      rw [smap_δ_apply, smap_ssimp, ← hbface sg i t]
      exact (hw2 sg ⟨face i t, face_mem_sBdry i t⟩).symm
    refine ⟨fun sg => ssimp (w sg), ⟨fun sg x => ?_, fun sg x => ?_, fun sg => ?_⟩, hR⟩
    · simp [hw3]
    · simp [hw1]
    · apply facesCompat_of
      intro i j hij u p
      simp only [faceData, ContinuousMap.comp_apply, ContinuousMap.fst_apply]
      rw [← smap_δ_apply, ← smap_δ_apply, ← hR, ← hR, sset_δ_δ i j hij]

end CellularModel

end Submission.Obl.hs304_simply_connected_cw_comparison
