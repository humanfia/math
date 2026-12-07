import Submission.Obl.hs304_simply_connected_cw_comparison.LiftFamily
import Submission.Obl.hs304_simply_connected_cw_whitehead.ClassicalColimit

/-! Self-homotopies lift through a cellular model with matching classical skeleta.
The skeletal gluing pattern follows x0593's ClassicalHEP.lean on this obligation
(branch x0593, commit 5ee7819). The prism lifts here additionally retain both
endpoints and the exact map to the target. -/

namespace Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.CellularSelfHomotopy

open Set Metric Topology CategoryTheory
open scoped unitInterval
open Submission.Obl.hs304_simply_connected_cw_comparison
open Submission.Obl.hs304_simply_connected_cw_whitehead.ClassicalCW

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y]
  {f : C(W, Y)} {skel : ℕ → Set W}

/-- Lift one prism, retaining its entire boundary and its target homotopy. -/
theorem prism_lift (hM : CellularModel f skel)
    (H : (ContinuousMap.id Y).Homotopy (ContinuousMap.id Y)) (n : ℕ)
    (b : C(Simplex n, W)) (sd : C(SBdry n × I, W))
    (hs0 : ∀ a, sd (a, 0) = b a.val) (hs1 : ∀ a, sd (a, 1) = b a.val)
    (hb : ∀ a, b a ∈ skel (n + 1))
    (hs : ∀ a, sd a ∈ skel (n + 1))
    (hf : ∀ (a : SBdry n) t, f (sd (a, t)) = H (t, f (b a.val))) :
    ∃ k : C(Simplex n × I, W),
      (∀ a, k (a, 0) = b a) ∧ (∀ a, k (a, 1) = b a) ∧
      (∀ (a : SBdry n) t, k (a.val, t) = sd (a, t)) ∧
      (∀ a t, f (k (a, t)) = H (t, f (b a))) ∧
      ∀ a, k a ∈ skel (n + 2) := by
  let u := gluePrism b b sd hs0 hs1
  let v : C(Simplex n × I, Y) :=
    ⟨fun p => H (p.2, f (b p.1)), by fun_prop⟩
  obtain ⟨k, hk, hbd, hmap⟩ :=
    hM.lift_of_homeo (prismDisk n) (prismDisk_bdry_iff n) u
      (gluePrism_mem b b sd hs0 hs1 _ hb hb hs) v (fun p => by
        change f (u p) = H (p.val.2, f (b p.val.1))
        simp only [u, gluePrism, ContinuousMap.coe_mk]
        split_ifs with h0 h1
        · rw [h0, H.apply_zero]; rfl
        · rw [h1, H.apply_one]; rfl
        · exact hf _ _)
  refine ⟨k, ?_, ?_, ?_, ?_, hk⟩
  · intro a
    exact (hbd ⟨(a, 0), Or.inl (Or.inl rfl)⟩).trans
      (gluePrism_bot b b sd hs0 hs1 a)
  · intro a
    exact (hbd ⟨(a, 1), Or.inl (Or.inr rfl)⟩).trans
      (gluePrism_top b b sd hs0 hs1 a)
  · intro a t
    exact (hbd ⟨(a.val, t), Or.inr a.property⟩).trans
      (gluePrism_side b b sd hs0 hs1 a t)
  · intro a t
    exact hmap (a, t)

variable [T2Space W] (C : Set W) [Topology.CWComplex C]
  (hM : CellularModel f skel)
  (hsk : ∀ (n : ℕ) (z : Sk C n), z.val ∈ skel n)
  (H : (ContinuousMap.id Y).Homotopy (ContinuousMap.id Y))

/-- A coherent lifted homotopy on the preceding skeleton. -/
structure StageData (n : ℕ) where
  hom : C(Sk C n, C(I, W))
  bottom : ∀ z, hom z 0 = z.val
  top : ∀ z, hom z 1 = z.val
  projects : ∀ z t, f (hom z t) = H (t, f z.val)
  cellular : ∀ z t, hom z t ∈ skel (n + 1)

private def simplexBdryToSphere (n : ℕ) : C(SBdry n, Bdry n) :=
  ⟨fun a => ⟨(simplexDisk n a.val).val, (simplexDisk_bdry_iff n a.val).mpr a.property⟩,
    by fun_prop⟩

include hM hsk in
/-- Extend over a characteristic cell using the one-higher-dimensional model lift. -/
theorem cell_extension (n : ℕ) (g : StageData C (f := f) (skel := skel) H n)
    (j : Topology.CWComplex.cell C n) :
    ∃ d : C(Disk n, C(I, W)),
      (∀ a, d a 0 = Topology.CWComplex.map n j a) ∧
      (∀ a, d a 1 = Topology.CWComplex.map n j a) ∧
      (∀ a : Bdry n, d (toDisk a) = g.hom (skAttach C n j a)) ∧
      (∀ a t, f (d a t) = H (t, f (Topology.CWComplex.map n j a))) ∧
      ∀ a t, d a t ∈ skel (n + 2) := by
  let b : C(Simplex n, W) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(C, W)).comp
      ((characteristic C n j).comp ⟨simplexDisk n, (simplexDisk n).continuous⟩)
  let a : C(SBdry n, Sk C n) := (skAttach C n j).comp (simplexBdryToSphere n)
  let sd : C(SBdry n × I, W) := (g.hom.comp a).uncurry
  have hs0 (z : SBdry n) : sd (z, 0) = b z.val := g.bottom (a z)
  have hs1 (z : SBdry n) : sd (z, 1) = b z.val := g.top (a z)
  have hb (z : Simplex n) : b z ∈ skel (n + 1) :=
    hsk (n + 1) (skCharacteristic C (n + 1) n j (by omega) (simplexDisk n z))
  obtain ⟨k, k0, k1, kb, kf, kc⟩ := prism_lift hM H n b sd hs0 hs1 hb
    (fun z => g.cellular (a z.1) z.2) (fun z t => g.projects (a z) t)
  let d : C(Disk n, C(I, W)) :=
    k.curry.comp ⟨(simplexDisk n).symm, (simplexDisk n).continuous_symm⟩
  refine ⟨d, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact (k0 ((simplexDisk n).symm z)).trans
      (congrArg (Topology.CWComplex.map n j) (congrArg (fun q : Disk n => q.val)
        ((simplexDisk n).apply_symm_apply z)))
  · intro z
    exact (k1 ((simplexDisk n).symm z)).trans
      (congrArg (Topology.CWComplex.map n j) (congrArg (fun q : Disk n => q.val)
        ((simplexDisk n).apply_symm_apply z)))
  · intro z
    let s : SBdry n :=
      ⟨(simplexDisk n).symm (toDisk z), by
        rw [← simplexDisk_bdry_iff, Homeomorph.apply_symm_apply]; exact z.property⟩
    apply ContinuousMap.ext
    intro t
    have he : simplexBdryToSphere n s = z :=
      Subtype.ext (congrArg (fun q : Disk n => q.val)
        ((simplexDisk n).apply_symm_apply (toDisk z)))
    exact (kb s t).trans (congrArg (fun q : Bdry n => g.hom (skAttach C n j q) t) he)
  · intro z t
    exact (kf ((simplexDisk n).symm z) t).trans
      (congrArg (fun q : Disk n => H (t, f (Topology.CWComplex.map n j q)))
        ((simplexDisk n).apply_symm_apply z))
  · intro z t
    exact kc (((simplexDisk n).symm z), t)

include hM hsk in
/-- Extend coherently across every cell of the next dimension. -/
theorem stage_extension (n : ℕ) (g : StageData C (f := f) (skel := skel) H n) :
    ∃ k : StageData C (f := f) (skel := skel) H (n + 1),
      ∀ z, k.hom (skSucc C n z) = g.hom z := by
  classical
  choose d d0 d1 db df dc using cell_extension C hM hsk H n g
  let k := skGlue C n g.hom d db
  have hk (j : Topology.CWComplex.cell C n) (a : Disk n) :
      k (skCharacteristic C (n + 1) n j (by omega) a) = d j a :=
    skGlue_skCharacteristic C n g.hom d db j a
  have hg (z : Sk C n) : k (skSucc C n z) = g.hom z :=
    skGlue_skSucc C n g.hom d db z
  refine ⟨⟨k, ?_, ?_, ?_, ?_⟩, hg⟩
  · intro z
    obtain ⟨a, rfl⟩ := surjective_skQuotient C n z
    rcases a with a | ⟨j, a⟩
    · exact (congrArg (fun p : C(I, W) => p 0) (hg a)).trans (g.bottom a)
    · exact (congrArg (fun p : C(I, W) => p 0) (hk j a)).trans (d0 j a)
  · intro z
    obtain ⟨a, rfl⟩ := surjective_skQuotient C n z
    rcases a with a | ⟨j, a⟩
    · exact (congrArg (fun p : C(I, W) => p 1) (hg a)).trans (g.top a)
    · exact (congrArg (fun p : C(I, W) => p 1) (hk j a)).trans (d1 j a)
  · intro z t
    obtain ⟨a, rfl⟩ := surjective_skQuotient C n z
    rcases a with a | ⟨j, a⟩
    · exact (congrArg (fun p : C(I, W) => f (p t)) (hg a)).trans (g.projects a t)
    · exact (congrArg (fun p : C(I, W) => f (p t)) (hk j a)).trans (df j a t)
  · intro z t
    obtain ⟨a, rfl⟩ := surjective_skQuotient C n z
    rcases a with a | ⟨j, a⟩
    · rw [show k (skQuotient C n (Sum.inl a)) = g.hom a from hg a]
      exact hM.skel_mono (n + 1) (g.cellular a t)
    · rw [show k (skQuotient C n (Sum.inr ⟨j, a⟩)) = d j a from hk j a]
      exact dc j a t

/-- The empty skeleton carries the unique lifted homotopy. -/
def initial_stage : StageData C (f := f) (skel := skel) H 0 := by
  letI : IsEmpty (Sk C 0) := ⟨fun z => by
    have hz := z.property
    change z.val ∈ (Topology.CWComplex.skeletonLT C (0 : ℕ∞) : Set W) at hz
    simp only [Topology.CWComplex.skeletonLT_zero_eq_empty, mem_empty_iff_false] at hz⟩
  refine ⟨⟨isEmptyElim, continuous_of_discreteTopology⟩, ?_, ?_, ?_, ?_⟩ <;>
    intro z <;> exact (isEmptyElim z)

/-- Successive choices of lifted homotopies on the skeleta. -/
def stageFamily : ∀ n, StageData C (f := f) (skel := skel) H n
  | 0 => initial_stage C H
  | n + 1 => (stage_extension C hM hsk H n (stageFamily n)).choose

theorem stageFamily_step (n : ℕ) (z : Sk C n) :
    (stageFamily C hM hsk H (n + 1)).hom (skSucc C n z) =
      (stageFamily C hM hsk H n).hom z :=
  (stage_extension C hM hsk H n (stageFamily C hM hsk H n)).choose_spec z

include hM hsk in
/-- The weak CW topology assembles the lifted homotopies into one continuous family. -/
theorem curried_lift :
    ∃ K : C(C, C(I, W)),
      (∀ z, K z 0 = z.val) ∧ (∀ z, K z 1 = z.val) ∧
      ∀ z t, f (K z t) = H (t, f z.val) := by
  let a := stageFamily C hM hsk H
  let s : Limits.Cocone (Functor.ofSequence (skSuccHom C)) :=
    { pt := TopCat.of C(I, W)
      ι := NatTrans.ofSequence (fun n => TopCat.ofHom (a n).hom)
        (fun n => by
          simp only [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map,
            Category.comp_id]
          apply TopCat.hom_ext
          apply ContinuousMap.ext
          intro z
          exact stageFamily_step C hM hsk H n z) }
  let K := ((skIsColimit C).desc s).hom
  have Kstage (n : ℕ) (z : Sk C n) : K (skInclusion C n z) = (a n).hom z :=
    ConcreteCategory.congr_hom ((skIsColimit C).fac s n) z
  refine ⟨K, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨⟨n, v⟩, rfl⟩ := surjective_skSum C z
    exact (congrArg (fun p : C(I, W) => p 0) (Kstage n v)).trans ((a n).bottom v)
  · intro z
    obtain ⟨⟨n, v⟩, rfl⟩ := surjective_skSum C z
    exact (congrArg (fun p : C(I, W) => p 1) (Kstage n v)).trans ((a n).top v)
  · intro z t
    obtain ⟨⟨n, v⟩, rfl⟩ := surjective_skSum C z
    exact (congrArg (fun p : C(I, W) => f (p t)) (Kstage n v)).trans ((a n).projects v t)

/-- Identity self-homotopies lift with exact endpoints and exact evaluation under
the model map. This statement uses no simple-connectivity hypothesis. -/
theorem exists_lift [Topology.CWComplex (Set.univ : Set W)]
    (hM : CellularModel f skel)
    (hsk : ∀ (n : ℕ) (z : Sk (Set.univ : Set W) n), z.val ∈ skel n)
    (H : (ContinuousMap.id Y).Homotopy (ContinuousMap.id Y)) :
    ∃ K : (ContinuousMap.id W).Homotopy (ContinuousMap.id W),
      ∀ (t : I) (z : W), f (K (t, z)) = H (t, f z) := by
  obtain ⟨K, K0, K1, Kf⟩ := curried_lift (Set.univ : Set W) hM hsk H
  let j : C(W, (Set.univ : Set W)) :=
    ⟨fun z => ⟨z, mem_univ z⟩, continuous_id.subtype_mk _⟩
  refine ⟨{ toContinuousMap := (K.comp j).uncurry.comp ContinuousMap.prodSwap
            map_zero_left := fun z => K0 (j z)
            map_one_left := fun z => K1 (j z) }, ?_⟩
  intro t z
  exact Kf (j z) t

end

end Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.CellularSelfHomotopy
