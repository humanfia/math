-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/FlagLevels.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.MarkedWeights

variable {V : Type} [DecidableEq V]

private noncomputable def least (t : Finset V) (x : V → ℝ) : ℝ :=
  if h : t.Nonempty then t.inf' h x else 0

/-- The height on a face that is 0 at each vertex, 1 at the face center,
and either 0 or 1 at each edge midpoint according to the primal tree. -/
noncomputable def flagLevel (P : Finset (Finset V)) (t : Finset V) (x : V → ℝ) : ℝ :=
  3*least t x + 2*∑ i ∈ t,
    (if t.erase i ∈ P then 0 else max (least (t.erase i) x - x i) 0)

noncomputable def edgeBump (P : Finset (Finset V)) (u v : V) (a b c : ℝ) : ℝ :=
  if {u,v} ∈ P then 0 else max (min a b - c) 0

noncomputable def tripleLevel (P : Finset (Finset V)) (i j k : V) (a b c : ℝ) : ℝ :=
  3*min a (min b c) + 2*(edgeBump P j k b c a + edgeBump P i k a c b + edgeBump P i j a b c)

theorem flagLevel_triple (P : Finset (Finset V)) {i j k : V} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x : V → ℝ) : flagLevel P {i,j,k} x = tripleLevel P i j k (x i) (x j) (x k) := by
  classical
  have eraseI : ({i,j,k} : Finset V).erase i = {j,k} := Finset.erase_insert (by simp [ij,ik])
  have eraseJ : ({i,j,k} : Finset V).erase j = {i,k} := by
    rw [Finset.insert_comm]; exact Finset.erase_insert (by simp [Ne.symm ij,jk])
  have eraseK : ({i,j,k} : Finset V).erase k = {i,j} := by
    rw [show ({i,j,k} : Finset V) = {k,i,j} by ext x; simp; tauto]
    exact Finset.erase_insert (by simp [Ne.symm ik,Ne.symm jk])
  simp only [flagLevel,tripleLevel,edgeBump,Finset.sum_insert (show i ∉ ({j,k} : Finset V) by simp [ij,ik]),
    Finset.sum_insert (show j ∉ ({k} : Finset V) by simp [jk]),Finset.sum_singleton,eraseI,eraseJ,eraseK,
    least,Finset.insert_nonempty,Finset.singleton_nonempty,↓reduceDIte,Finset.inf'_insert,
    Finset.inf'_singleton,add_assoc]

theorem flagLevel_sorted (P : Finset (Finset V)) {i j k : V} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x : V → ℝ) (a : x j ≤ x i) (b : x k ≤ x j) :
    flagLevel P {i,j,k} x = 3*x k + (if {i,j} ∈ P then 0 else 2*(x j-x k)) := by
  rw [flagLevel_triple P ij ik jk]
  simp only [tripleLevel,edgeBump,min_eq_right a,min_eq_right b,min_eq_right (b.trans a),
    max_eq_right (sub_nonpos.mpr (b.trans a)),max_eq_right (sub_nonpos.mpr b),
    max_eq_left (sub_nonneg.mpr b),ite_self,zero_add]
  split <;> simp

theorem continuous_tripleLevel (P : Finset (Finset V)) (i j k : V) :
    Continuous (fun z : ℝ × ℝ × ℝ => tripleLevel P i j k z.1 z.2.1 z.2.2) := by
  have bump (u v : V) {f g h : ℝ × ℝ × ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) (ch : Continuous h) :
      Continuous (fun z => edgeBump P u v (f z) (g z) (h z)) := by
    by_cases e : {u,v} ∈ P
    · simpa [edgeBump,e] using (continuous_const : Continuous (fun _ : ℝ × ℝ × ℝ => (0:ℝ)))
    · simpa [edgeBump,e] using (((cf.min cg).sub ch).max continuous_const)
  exact (continuous_const.mul (continuous_fst.min (continuous_snd.fst.min continuous_snd.snd))).add
    (continuous_const.mul (((bump j k continuous_snd.fst continuous_snd.snd continuous_fst).add
      (bump i k continuous_fst continuous_snd.snd continuous_snd.fst)).add
      (bump i j continuous_fst continuous_snd.fst continuous_snd.snd)))

theorem continuous_flagLevel (P : Finset (Finset V)) {t : Finset V} (ht : t.card = 3) :
    Continuous (flagLevel P t) := by
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := Finset.card_eq_three.mp ht
  rw [show flagLevel P {i,j,k} = (fun x => tripleLevel P i j k (x i) (x j) (x k)) from
    funext (flagLevel_triple P ij ik jk)]
  let f (x : V → ℝ) : ℝ × ℝ × ℝ := (x i,x j,x k)
  have cf : Continuous f := (continuous_apply i).prodMk ((continuous_apply j).prodMk (continuous_apply k))
  exact (continuous_tripleLevel P i j k).comp (f := f) cf

theorem tripleLevel_add (P : Finset (Finset V)) (i j k : V) (d a b c : ℝ) :
    tripleLevel P i j k (d+a) (d+b) (d+c) = 3*d + tripleLevel P i j k a b c := by
  simp only [tripleLevel,edgeBump,min_add_add_left,add_sub_add_left_eq_sub]
  ring

theorem tripleLevel_smul (P : Finset (Finset V)) (i j k : V) {r : ℝ} (hr : 0 ≤ r) (a b c : ℝ) :
    tripleLevel P i j k (r*a) (r*b) (r*c) = r * tripleLevel P i j k a b c := by
  have bump (s t u : ℝ) : max (min (r*s) (r*t) - r*u) 0 = r * max (min s t - u) 0 := by
    rw [← mul_min_of_nonneg _ _ hr,← mul_sub,mul_max_of_nonneg _ _ hr,mul_zero]
  have eb (i j : V) (s t u : ℝ) :
      edgeBump P i j (r*s) (r*t) (r*u) = r*edgeBump P i j s t u := by
    by_cases h : {i,j} ∈ P
    · simp [edgeBump,h]
    · simpa only [edgeBump,ite_eq_right h] using bump s t u
  simp only [tripleLevel,eb,← mul_min_of_nonneg _ _ hr]
  ring

variable [Fintype V]

/-- The closed face region on the face-center side of the half-height cut. -/
noncomputable def facePiece (P : Finset (Finset V)) (t : Finset V) : Set (V → ℝ) :=
  face t ∩ {x | 1/2 ≤ flagLevel P t x}

/-- The portion of the vertex side where the named vertex has largest weight. -/
noncomputable def vertexPiece (C P : Finset (Finset V)) (v : V) : Set (V → ℝ) :=
  {x | ∃ t ∈ C, v ∈ t ∧ x ∈ face t ∧ (∀ j ∈ t, x j ≤ x v) ∧ flagLevel P t x ≤ 1/2}

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.MarkedWeights
