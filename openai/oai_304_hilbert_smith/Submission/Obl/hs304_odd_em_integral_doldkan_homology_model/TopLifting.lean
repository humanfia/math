module

public import Mathlib
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2
import all Submission.Obl.hs304_polyhedral_primary_obstruction.HornFilling

/-!
# Filling simplex boundaries in a space

A compatible family of faces is a continuous map on the boundary of a simplex.
We show that such a family is the boundary of a singular simplex when it is
homotopic, through compatible face homotopies, to a family that is, and that
every such family of `m + 1`-simplices bounds when all `m + 1`-st homotopy
groups vanish.

The simplex, face, gluing and homotopy-extension API is the private API of
`LeanPool.HopfProblem` (`HomologyTheory/SingularMayerVietoris.lean`,
`Hurewicz/SecondHurewicz.lean`, `Hurewicz/HigherHurewicz1.lean`), used by
`import all`; `Horn.faceCompatible_of_boundary` is imported from the accepted
module `Submission.Obl.hs304_polyhedral_primary_obstruction.HornFilling`.
-/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.TopLifting

open Mathoverflow1973 SecondHurewicz.SimplyConnected
open scoped unitInterval

noncomputable section

variable {Y : Type} [TopologicalSpace Y]

/-! ### Transfer of fillers along face homotopies -/

/-- Reverse the time direction of a homotopy. -/
def reverseTime {A : Type} [TopologicalSpace A] (H : C(I × A, Y)) : C(I × A, Y) :=
  H.comp ((⟨unitInterval.symm, unitInterval.continuous_symm⟩ : C(I, I)).prodMap
    (ContinuousMap.id A))

@[simp]
theorem reverseTime_apply {A : Type} [TopologicalSpace A] (H : C(I × A, Y)) (t : I) (a : A) :
    reverseTime H (t, a) = H (unitInterval.symm t, a) := rfl

/-- The time-`t` restriction of a homotopy. -/
def atTime {A : Type} [TopologicalSpace A] (H : C(I × A, Y)) (t : I) : C(A, Y) :=
  H.comp ((ContinuousMap.const A t).prodMk (ContinuousMap.id A))

@[simp]
theorem atTime_apply {A : Type} [TopologicalSpace A] (H : C(I × A, Y)) (t : I) (a : A) :
    atTime H t a = H (t, a) := rfl

section Transport

variable {m : ℕ}

theorem reverse_compatible (F : Fin (m + 2) → C(I × FirstHurewicz.Simplex m, Y))
    (hF : FaceCompatible F) : FaceCompatible (fun i => reverseTime (F i)) := by
  intro i j s t hst r
  exact hF i j s t hst (unitInterval.symm r)

theorem reverse_glue_zero (F : Fin (m + 2) → C(I × FirstHurewicz.Simplex m, Y))
    (hF : FaceCompatible F) (g : C(FirstHurewicz.Simplex (m + 1), Y))
    (hg : ∀ i s, g (FirstHurewicz.simplexFace m i s) = F i (1, s))
    (b : SimplexBoundary (m + 1)) :
    glueFaceHomotopies (fun i => reverseTime (F i)) (reverse_compatible F hF) (0, b) =
      g b.val := by
  refine glueFaceHomotopies_zero _ _ g (fun i s => ?_) b
  change F i (unitInterval.symm 0, s) = g _
  rw [unitInterval.symm_zero, hg]

/-- The homotopy of a simplex extending the reversed face homotopies. -/
def transportHomotopy (F : Fin (m + 2) → C(I × FirstHurewicz.Simplex m, Y))
    (hF : FaceCompatible F) (g : C(FirstHurewicz.Simplex (m + 1), Y))
    (hg : ∀ i s, g (FirstHurewicz.simplexFace m i s) = F i (1, s)) :
    C(I × FirstHurewicz.Simplex (m + 1), Y) :=
  extendBoundaryHomotopy g (glueFaceHomotopies (fun i => reverseTime (F i))
    (reverse_compatible F hF)) (reverse_glue_zero F hF g hg)

variable (F : Fin (m + 2) → C(I × FirstHurewicz.Simplex m, Y))
  (hF : FaceCompatible F) (g : C(FirstHurewicz.Simplex (m + 1), Y))
  (hg : ∀ i s, g (FirstHurewicz.simplexFace m i s) = F i (1, s))

theorem transportHomotopy_zero (s : FirstHurewicz.Simplex (m + 1)) :
    transportHomotopy F hF g hg (0, s) = g s :=
  extendBoundaryHomotopy_bottom _ _ _ s

theorem transportHomotopy_face (t : I) (i : Fin (m + 2)) (s : FirstHurewicz.Simplex m) :
    transportHomotopy F hF g hg (t, FirstHurewicz.simplexFace m i s) =
      F i (unitInterval.symm t, s) := by
  change extendBoundaryHomotopy _ _ _ (t, FirstHurewicz.simplexFace m i s) = _
  rw [extendBoundaryHomotopy_face]
  change glueFaceHomotopies _ _ (t, simplexFaceBoundary m i s) = _
  rw [glueFaceHomotopies_face]
  rfl

theorem transportHomotopy_comp_face (i : Fin (m + 2)) :
    (transportHomotopy F hF g hg).comp
        ((ContinuousMap.id I).prodMap (FirstHurewicz.simplexFace m i)) =
      reverseTime (F i) := by
  ext ⟨t, s⟩
  exact transportHomotopy_face F hF g hg t i s

/-- The simplex obtained by transporting `g` back along the face homotopies. -/
def transport : C(FirstHurewicz.Simplex (m + 1), Y) := atTime (transportHomotopy F hF g hg) 1

theorem transport_face (i : Fin (m + 2)) (s : FirstHurewicz.Simplex m) :
    transport F hF g hg (FirstHurewicz.simplexFace m i s) = F i (0, s) := by
  change transportHomotopy F hF g hg (1, FirstHurewicz.simplexFace m i s) = _
  rw [transportHomotopy_face, unitInterval.symm_one]

end Transport

/-- If compatible face homotopies end at the faces of a simplex, then their
initial faces are the faces of a simplex. -/
theorem fill_of_faceHomotopy {m : ℕ} (F : Fin (m + 2) → C(I × FirstHurewicz.Simplex m, Y))
    (hF : FaceCompatible F) (g : C(FirstHurewicz.Simplex (m + 1), Y))
    (hg : ∀ i s, g (FirstHurewicz.simplexFace m i s) = F i (1, s)) :
    ∃ τ : C(FirstHurewicz.Simplex (m + 1), Y),
      ∀ i s, τ (FirstHurewicz.simplexFace m i s) = F i (0, s) :=
  ⟨transport F hF g hg, transport_face F hF g hg⟩

/-- Face homotopies taking a common value at each time on the boundaries are
compatible. -/
theorem faceCompatible_of_boundary_path {m : ℕ}
    (F : Fin (m + 2) → C(I × FirstHurewicz.Simplex m, Y)) (γ : I → Y)
    (hF : ∀ i (r : I), ∀ s ∈ simplexBoundary m, F i (r, s) = γ r) : FaceCompatible F := by
  intro i j s t hst r
  by_cases hij : i = j
  · subst hij
    rw [simplexFace_injective m i hst]
  · rw [hF i r s (Submission.Obl.hs304_polyhedral_primary_obstruction.Horn.mem_boundary_of_face_eq
      hij hst), hF j r t (Submission.Obl.hs304_polyhedral_primary_obstruction.Horn.mem_boundary_of_face_eq
      (Ne.symm hij) hst.symm)]

/-! ### Compatible families of faces -/

/-- A family of `m + 1`-simplices compatible along common faces, as the faces of
an `m + 2`-simplex would be. -/
def IsSphere {m : ℕ} (g : Fin (m + 3) → C(FirstHurewicz.Simplex (m + 1), Y)) : Prop :=
  ∀ (i j : Fin (m + 2)), i ≤ j →
    (g j.succ).comp (FirstHurewicz.simplexFace m i) =
      (g i.castSucc).comp (FirstHurewicz.simplexFace m j)

/-- The faces of a simplex form a compatible family. -/
theorem isSphere_faces {m : ℕ} (τ : C(FirstHurewicz.Simplex (m + 2), Y)) :
    IsSphere (fun i => τ.comp (FirstHurewicz.simplexFace (m + 1) i)) := by
  intro i j hij
  rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
    PeriodTorusLineBundle.ChernCocycle.simplexFace_comp hij]

/-- The time-constant face family of a compatible family of faces. -/
def constFamily {m : ℕ} (g : Fin (m + 3) → C(FirstHurewicz.Simplex (m + 1), Y)) :
    Fin (m + 3) → C(I × FirstHurewicz.Simplex (m + 1), Y) :=
  fun i => (g i).comp ContinuousMap.snd

theorem constFamily_compatible {m : ℕ} {g : Fin (m + 3) → C(FirstHurewicz.Simplex (m + 1), Y)}
    (hg : IsSphere g) : FaceCompatible (constFamily g) := by
  apply faceCompatible_of_cofaceCompatible
  intro i j hij r u
  exact ContinuousMap.congr_fun (hg i j hij) u

/-- The map on the boundary of a simplex given by a compatible family of faces. -/
def sphereMap {m : ℕ} (g : Fin (m + 3) → C(FirstHurewicz.Simplex (m + 1), Y))
    (hg : IsSphere g) : C(SimplexBoundary (m + 2), Y) :=
  (glueFaceHomotopies (constFamily g) (constFamily_compatible hg)).comp
    ((ContinuousMap.const _ (0 : I)).prodMk (ContinuousMap.id _))

theorem sphereMap_face {m : ℕ} (g : Fin (m + 3) → C(FirstHurewicz.Simplex (m + 1), Y))
    (hg : IsSphere g) (i : Fin (m + 3)) (s : FirstHurewicz.Simplex (m + 1)) :
    sphereMap g hg (simplexFaceBoundary (m + 1) i s) = g i s := by
  change glueFaceHomotopies (constFamily g) (constFamily_compatible hg)
    (0, simplexFaceBoundary (m + 1) i s) = _
  rw [glueFaceHomotopies_face]
  rfl

theorem sphereMap_eq {m : ℕ} (g : Fin (m + 3) → C(FirstHurewicz.Simplex (m + 1), Y))
    (hg : IsSphere g) (i : Fin (m + 3)) (s : FirstHurewicz.Simplex (m + 1))
    (b : SimplexBoundary (m + 2)) (hb : b.val = FirstHurewicz.simplexFace (m + 1) i s) :
    sphereMap g hg b = g i s := by
  have : b = simplexFaceBoundary (m + 1) i s := Subtype.ext hb
  rw [this, sphereMap_face]

/-! ### Contracting a simplex to its vertex `0` -/

/-- The straight-line contraction of a simplex to its vertex `0`. -/
def contractZero (n : ℕ) : C(I × FirstHurewicz.Simplex n, FirstHurewicz.Simplex n) where
  toFun z := ⟨Fin.cases ((1 - (z.1 : ℝ)) * z.2 0 + z.1) (fun j => (1 - (z.1 : ℝ)) * z.2 j.succ), by
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cases_zero]
        have h0 := SimplexSet.zero_le z.2 0
        have h1 := z.1.property.1
        have h2 := z.1.property.2
        have : 0 ≤ (1 - (z.1 : ℝ)) * z.2 0 := mul_nonneg (sub_nonneg.mpr h2) h0
        linarith
      · simp only [Fin.cases_succ]
        exact mul_nonneg (sub_nonneg.mpr z.1.property.2) (SimplexSet.zero_le z.2 j.succ)
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      rw [← Finset.mul_sum]
      have h := SimplexSet.sum_eq_one z.2
      rw [Fin.sum_univ_succ] at h
      linear_combination (1 - (z.1 : ℝ)) * h⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cases_zero]
      have h1 : Continuous fun z : I × FirstHurewicz.Simplex n => (z.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have h2 : Continuous fun z : I × FirstHurewicz.Simplex n => z.2 0 :=
        (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
      exact ((continuous_const.sub h1).mul h2).add h1
    · simp only [Fin.cases_succ]
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_apply j.succ).comp (continuous_subtype_val.comp continuous_snd))

theorem contractZero_succ (n : ℕ) (t : I) (x : FirstHurewicz.Simplex n) (j : Fin n) :
    contractZero n (t, x) j.succ = (1 - (t : ℝ)) * x j.succ := by
  change Fin.cases (motive := fun _ => ℝ) ((1 - (t : ℝ)) * x 0 + t)
    (fun j : Fin n => (1 - (t : ℝ)) * x j.succ) j.succ = _
  simp only [Fin.cases_succ]

theorem contractZero_zero_coord (n : ℕ) (t : I) (x : FirstHurewicz.Simplex n) :
    contractZero n (t, x) 0 = (1 - (t : ℝ)) * x 0 + t := by
  change Fin.cases (motive := fun _ => ℝ) ((1 - (t : ℝ)) * x 0 + t)
    (fun j : Fin n => (1 - (t : ℝ)) * x j.succ) 0 = _
  simp only [Fin.cases_zero]

theorem contractZero_time_zero (n : ℕ) (x : FirstHurewicz.Simplex n) :
    contractZero n (0, x) = x := by
  apply Subtype.ext
  funext i
  change contractZero n (0, x) i = x i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [contractZero_zero_coord]
    simp
  · rw [contractZero_succ]
    simp

theorem contractZero_time_one (n : ℕ) (x : FirstHurewicz.Simplex n) :
    contractZero n (1, x) = SimplexSet.vertex (S := ℝ) (0 : Fin (n + 1)) := by
  apply Subtype.ext
  funext i
  change contractZero n (1, x) i = SimplexSet.vertex (S := ℝ) (0 : Fin (n + 1)) i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [contractZero_zero_coord]
    simp [SimplexSet.vertex]
  · rw [contractZero_succ]
    simp [SimplexSet.vertex, Fin.succ_ne_zero]

/-- The contraction keeps a point on every face through the vertex `0`. -/
theorem contractZero_succ_eq_zero (n : ℕ) (t : I) (x : FirstHurewicz.Simplex n) (j : Fin n)
    (hx : x j.succ = 0) : contractZero n (t, x) j.succ = 0 := by
  rw [contractZero_succ, hx, mul_zero]

theorem contractZero_face_succ_mem (m : ℕ) (t : I) (i : Fin (m + 2))
    (s : FirstHurewicz.Simplex (m + 1)) :
    contractZero (m + 2) (t, FirstHurewicz.simplexFace (m + 1) i.succ s) ∈
      simplexBoundary (m + 2) :=
  ⟨i.succ, contractZero_succ_eq_zero (m + 2) t _ i
    (FirstHurewicz.simplexFace_apply_self (m + 1) i.succ s)⟩

theorem contractZero_face_zero_mem (m : ℕ) (t : I) (u : SimplexBoundary (m + 1)) :
    contractZero (m + 2) (t, FirstHurewicz.simplexFace (m + 1) 0 u.val) ∈
      simplexBoundary (m + 2) := by
  obtain ⟨k, hk⟩ := u.property
  refine ⟨k.succ, contractZero_succ_eq_zero (m + 2) t _ k ?_⟩
  rw [show (k.succ : Fin (m + 3)) = (0 : Fin (m + 3)).succAbove k from
    (Fin.zero_succAbove k).symm, FirstHurewicz.simplexFace_apply_succAbove]
  exact hk

theorem vertexZero_mem (m : ℕ) :
    (SimplexSet.vertex (S := ℝ) (0 : Fin (m + 3)) : FirstHurewicz.Simplex (m + 2)) ∈
      simplexBoundary (m + 2) :=
  ⟨Fin.last (m + 2), by simp [SimplexSet.vertex, Fin.last_pos.ne']⟩

/-! ### Pushing a compatible family into its face `0` -/

section Push

variable {m : ℕ} (g : Fin (m + 3) → C(FirstHurewicz.Simplex (m + 1), Y)) (hg : IsSphere g)

/-- The value of the boundary map at the vertex `0`. -/
def vertexValue : Y := sphereMap g hg ⟨_, vertexZero_mem m⟩

/-- Contract the faces through the vertex `0` to that vertex. -/
def sideHomotopy (i : Fin (m + 2)) : C(I × FirstHurewicz.Simplex (m + 1), Y) :=
  (sphereMap g hg).comp
    ⟨fun z => ⟨contractZero (m + 2) (z.1, FirstHurewicz.simplexFace (m + 1) i.succ z.2),
      contractZero_face_succ_mem m z.1 i z.2⟩, by
      apply Continuous.subtype_mk
      exact (contractZero (m + 2)).continuous.comp
        (continuous_fst.prodMk ((FirstHurewicz.simplexFace (m + 1) i.succ).continuous.comp
          continuous_snd))⟩

theorem sideHomotopy_apply (i : Fin (m + 2)) (t : I) (s : FirstHurewicz.Simplex (m + 1)) :
    sideHomotopy g hg i (t, s) =
      sphereMap g hg ⟨_, contractZero_face_succ_mem m t i s⟩ := rfl

/-- The induced homotopy on the boundary of the face `0`. -/
def faceZeroBoundaryHomotopy : C(I × SimplexBoundary (m + 1), Y) :=
  (sphereMap g hg).comp
    ⟨fun z => ⟨contractZero (m + 2) (z.1, FirstHurewicz.simplexFace (m + 1) 0 z.2.val),
      contractZero_face_zero_mem m z.1 z.2⟩, by
      apply Continuous.subtype_mk
      exact (contractZero (m + 2)).continuous.comp
        (continuous_fst.prodMk ((FirstHurewicz.simplexFace (m + 1) 0).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))⟩

theorem faceZeroBoundaryHomotopy_zero (u : SimplexBoundary (m + 1)) :
    faceZeroBoundaryHomotopy g hg (0, u) = g 0 u.val := by
  change sphereMap g hg ⟨_, contractZero_face_zero_mem m 0 u⟩ = _
  apply sphereMap_eq g hg 0 u.val
  exact contractZero_time_zero _ _

/-- Extend the induced homotopy over the face `0`. -/
def faceZeroHomotopy : C(I × FirstHurewicz.Simplex (m + 1), Y) :=
  extendBoundaryHomotopy (g 0) (faceZeroBoundaryHomotopy g hg) (faceZeroBoundaryHomotopy_zero g hg)

/-- The homotopy of the whole compatible family. -/
def pushFamily : Fin (m + 3) → C(I × FirstHurewicz.Simplex (m + 1), Y) :=
  Fin.cases (faceZeroHomotopy g hg) (sideHomotopy g hg)

theorem pushFamily_zero_face (t : I) (s : FirstHurewicz.Simplex (m + 1))
    (hs : s ∈ simplexBoundary (m + 1)) :
    pushFamily g hg 0 (t, s) =
      sphereMap g hg ⟨_, contractZero_face_zero_mem m t ⟨s, hs⟩⟩ := by
  change extendBoundaryHomotopy (g 0) (faceZeroBoundaryHomotopy g hg)
    (faceZeroBoundaryHomotopy_zero g hg) (t, s) = _
  rw [extendBoundaryHomotopy_boundary _ _ _ t s hs]
  rfl

theorem pushFamily_compatible : FaceCompatible (pushFamily g hg) := by
  intro a b s t hst r
  -- Points of the boundary are compared through the boundary map.
  have key : ∀ (a b : Fin (m + 3)) (s t : FirstHurewicz.Simplex (m + 1)),
      FirstHurewicz.simplexFace (m + 1) a s = FirstHurewicz.simplexFace (m + 1) b t →
      a ≠ 0 → pushFamily g hg a (r, s) = pushFamily g hg b (r, t) := by
    intro a b s t hst ha
    obtain ⟨a', rfl⟩ := Fin.exists_succ_eq.mpr ha
    change sphereMap g hg ⟨_, contractZero_face_succ_mem m r a' s⟩ = _
    cases b using Fin.cases with
    | zero =>
      have hb : t ∈ simplexBoundary (m + 1) :=
        Submission.Obl.hs304_polyhedral_primary_obstruction.Horn.mem_boundary_of_face_eq
          (Fin.succ_ne_zero a').symm hst.symm
      rw [pushFamily_zero_face g hg r t hb]
      congr 2
      rw [hst]
    | succ b' =>
      change _ = sphereMap g hg ⟨_, contractZero_face_succ_mem m r b' t⟩
      congr 2
      rw [hst]
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · subst ha hb
      rw [simplexFace_injective (m + 1) 0 hst]
    · exact (key b a t s hst.symm hb).symm
  · exact key a b s t hst ha

theorem pushFamily_time_zero (i : Fin (m + 3)) (s : FirstHurewicz.Simplex (m + 1)) :
    pushFamily g hg i (0, s) = g i s := by
  cases i using Fin.cases with
  | zero =>
    change extendBoundaryHomotopy (g 0) (faceZeroBoundaryHomotopy g hg)
      (faceZeroBoundaryHomotopy_zero g hg) (0, s) = _
    rw [extendBoundaryHomotopy_bottom]
  | succ i =>
    change sphereMap g hg ⟨_, contractZero_face_succ_mem m 0 i s⟩ = _
    apply sphereMap_eq g hg i.succ s
    exact contractZero_time_zero _ _

theorem pushFamily_time_one_succ (i : Fin (m + 2)) (s : FirstHurewicz.Simplex (m + 1)) :
    pushFamily g hg i.succ (1, s) = vertexValue g hg := by
  change sphereMap g hg ⟨_, contractZero_face_succ_mem m 1 i s⟩ = _
  unfold vertexValue
  congr 1
  exact Subtype.ext (contractZero_time_one _ _)

/-- The face `0` at the end of the push. -/
def pushedFace : C(FirstHurewicz.Simplex (m + 1), Y) := atTime (pushFamily g hg 0) 1

theorem pushedFace_boundary (s : FirstHurewicz.Simplex (m + 1))
    (hs : s ∈ simplexBoundary (m + 1)) : pushedFace g hg s = vertexValue g hg := by
  change pushFamily g hg 0 (1, s) = _
  rw [pushFamily_zero_face g hg 1 s hs]
  unfold vertexValue
  congr 1
  exact Subtype.ext (contractZero_time_one _ _)

end Push

/-! ### Filling when the homotopy group vanishes -/

/-- A compatible family whose faces through the vertex `0` are constant and whose
face `0` is null-homotopic relative to its boundary bounds a simplex. -/
theorem fill_of_based_faceZero {m : ℕ} (y : Y) (G : C(FirstHurewicz.Simplex (m + 1), Y))
    (N : G.HomotopyRel (ContinuousMap.const _ y) (simplexBoundary (m + 1))) :
    ∃ τ : C(FirstHurewicz.Simplex (m + 2), Y),
      ∀ i s, τ (FirstHurewicz.simplexFace (m + 1) i s) =
        (Fin.cases (motive := fun _ => C(FirstHurewicz.Simplex (m + 1), Y)) G
          (fun _ => ContinuousMap.const _ y) i) s := by
  have hGb : ∀ s ∈ simplexBoundary (m + 1), G s = y := fun s hs => by
    have := N.eq_fst 1 hs
    rw [N.apply_one] at this
    exact this.symm
  let F : Fin (m + 3) → C(I × FirstHurewicz.Simplex (m + 1), Y) :=
    Fin.cases N.toHomotopy.toContinuousMap (fun _ => ContinuousMap.const _ y)
  have hF : FaceCompatible F := by
    refine Submission.Obl.hs304_polyhedral_primary_obstruction.Horn.faceCompatible_of_boundary
      (y := y) F (fun i r s hs => ?_)
    cases i using Fin.cases with
    | zero =>
      change N (r, s) = y
      rw [N.eq_fst r hs]
      exact hGb s hs
    | succ i => rfl
  obtain ⟨τ, hτ⟩ := fill_of_faceHomotopy F hF (ContinuousMap.const _ y) (fun i s => by
    cases i using Fin.cases with
    | zero =>
      change y = N (1, s)
      rw [N.apply_one]
      rfl
    | succ i => rfl)
  refine ⟨τ, fun i s => ?_⟩
  rw [hτ i s]
  cases i using Fin.cases with
  | zero =>
    change N (0, s) = G s
    exact N.apply_zero s
  | succ i => rfl

/-- If the `m + 1`-st homotopy groups vanish at every point, every compatible
family of `m + 1`-simplices is the boundary of an `m + 2`-simplex. -/
theorem exists_fill_of_isSphere {m : ℕ}
    (hπ : ∀ y : Y, Subsingleton (HomotopyGroup.Pi (m + 1) Y y))
    (g : Fin (m + 3) → C(FirstHurewicz.Simplex (m + 1), Y)) (hg : IsSphere g) :
    ∃ τ : C(FirstHurewicz.Simplex (m + 2), Y),
      ∀ i s, τ (FirstHurewicz.simplexFace (m + 1) i s) = g i s := by
  let y := vertexValue g hg
  have := hπ y
  let β : HigherHurewicz.BasedSimplex (m + 1) y :=
    ⟨pushedFace g hg, fun s hs => pushedFace_boundary g hg s hs⟩
  obtain ⟨τ₁, hτ₁⟩ := fill_of_based_faceZero y (pushedFace g hg)
    (HigherHurewicz.simplexNullHomotopy β)
  obtain ⟨τ, hτ⟩ := fill_of_faceHomotopy (pushFamily g hg) (pushFamily_compatible g hg) τ₁
    (fun i s => by
      rw [hτ₁ i s]
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact (pushFamily_time_one_succ g hg i s).symm)
  exact ⟨τ, fun i s => (hτ i s).trans (pushFamily_time_zero g hg i s)⟩

end

end Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.TopLifting
