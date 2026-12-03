module

public import Mathlib
public import Submission.Obl.hs304_as_sphere_homology_detection.Rational
import all Submission.Obl.hs304_as_sphere_homology_detection.Rational
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2

/-!
# Singular homology below the first nonzero homotopy group

We use the simplex boundary extension and prism operators of
`LeanPool.HopfProblem`, in `Hurewicz/SecondHurewicz.lean` and
`Hurewicz/HigherHurewicz1.lean`. At each stage we extend a coherent family of
face homotopies and then contract its based endpoint. This only uses homotopy
groups through the degree being considered.
-/

open CategoryTheory Mathoverflow1973 SecondHurewicz.SimplyConnected
open scoped unitInterval

noncomputable section

namespace Submission.Obl.hs304_odd_em_rational_homology_concentration

variable {X : Type} [TopologicalSpace X]

/-- Coherent contractions of all singular simplices in one dimension. -/
structure ContractionLevel (x : X) (n : ℕ) where
  H : FirstHurewicz.SingularSimplex X n → C(I × FirstHurewicz.Simplex n, X)
  zero : ∀ smp s, H smp (0, s) = smp s
  one : ∀ smp s, H smp (1, s) = x
  compatible : ∀ smp : FirstHurewicz.SingularSimplex X (n + 1),
    FaceCompatible (fun i => H (smp.comp (FirstHurewicz.simplexFace n i)))

namespace ContractionLevel

variable {x : X} {n : ℕ} (D : ContractionLevel x n)

/-- The given contraction, as a homotopy. -/
def homotopy (smp : FirstHurewicz.SingularSimplex X n) :
    smp.Homotopy (ContinuousMap.const _ x) where
  toContinuousMap := D.H smp
  map_zero_left := D.zero smp
  map_one_left := D.one smp

/-- Extend the contractions from the faces to the next simplex. -/
def extension (smp : FirstHurewicz.SingularSimplex X (n + 1)) :
    C(I × FirstHurewicz.Simplex (n + 1), X) :=
  extendBoundaryHomotopy smp
    (glueFaceHomotopies (fun i => D.H (smp.comp (FirstHurewicz.simplexFace n i)))
      (D.compatible smp))
    (glueFaceHomotopies_zero _ _ smp (fun _ s => D.zero _ s))

theorem extension_zero (smp : FirstHurewicz.SingularSimplex X (n + 1))
    (s : FirstHurewicz.Simplex (n + 1)) : D.extension smp (0, s) = smp s :=
  extendBoundaryHomotopy_bottom _ _ _ s

theorem extension_face (smp : FirstHurewicz.SingularSimplex X (n + 1))
    (i : Fin (n + 2)) (t : I) (s : FirstHurewicz.Simplex n) :
    D.extension smp (t, FirstHurewicz.simplexFace n i s) =
      D.H (smp.comp (FirstHurewicz.simplexFace n i)) (t, s) := by
  rw [extension, extendBoundaryHomotopy_face]
  exact glueFaceHomotopies_face _ _ i t s

/-- The endpoint of the extension has constant boundary. -/
def endpoint (smp : FirstHurewicz.SingularSimplex X (n + 1)) :
    HigherHurewicz.BasedSimplex (n + 1) x :=
  ⟨timeSlice (D.extension smp) 1, by
    intro s hs
    obtain ⟨i, u, hu⟩ := simplexBoundary_exists_face n ⟨s, hs⟩
    have hu' : FirstHurewicz.simplexFace n i u = s := congrArg Subtype.val hu
    rw [← hu']
    exact (D.extension_face smp i 1 u).trans (D.one _ u)⟩

/-- The first half of the next contraction. -/
def extensionHomotopy (smp : FirstHurewicz.SingularSimplex X (n + 1)) :
    smp.Homotopy (D.endpoint smp).val where
  toContinuousMap := D.extension smp
  map_zero_left := D.extension_zero smp
  map_one_left _ := rfl

/-- Insert a stationary second half in a lower-dimensional contraction. -/
def delayed (smp : FirstHurewicz.SingularSimplex X n) :
    C(I × FirstHurewicz.Simplex n, X) :=
  ((D.homotopy smp).trans (ContinuousMap.Homotopy.refl (ContinuousMap.const _ x))).toContinuousMap

/-- Complete the contraction using the vanishing next homotopy group. -/
def nextHomotopy [Subsingleton (HomotopyGroup.Pi (n + 1) X x)]
    (smp : FirstHurewicz.SingularSimplex X (n + 1)) :
    smp.Homotopy (ContinuousMap.const _ x) :=
  (D.extensionHomotopy smp).trans (HigherHurewicz.simplexNullHomotopy (D.endpoint smp)).toHomotopy

theorem nextHomotopy_face [Subsingleton (HomotopyGroup.Pi (n + 1) X x)] :
    FaceCompatibleHomotopies n D.delayed (fun smp => (D.nextHomotopy smp).toContinuousMap) := by
  intro smp i
  ext z
  change D.nextHomotopy smp (z.1, FirstHurewicz.simplexFace n i z.2) =
    ((D.homotopy (smp.comp (FirstHurewicz.simplexFace n i))).trans
      (ContinuousMap.Homotopy.refl (ContinuousMap.const _ x))) z
  simp only [nextHomotopy, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact D.extension_face smp i _ z.2
  · exact ((HigherHurewicz.simplexNullHomotopy (D.endpoint smp)).eq_fst _
      (simplexFace_mem_boundary n i z.2)).trans
      ((D.endpoint smp).property _ (simplexFace_mem_boundary n i z.2))

/-- Coherent contractions in the next dimension. -/
def next [Subsingleton (HomotopyGroup.Pi (n + 1) X x)] : ContractionLevel x (n + 1) where
  H smp := (D.nextHomotopy smp).toContinuousMap
  zero smp := (D.nextHomotopy smp).apply_zero
  one smp := (D.nextHomotopy smp).apply_one
  compatible := nextFaceHomotopies_compatible _ _ D.nextHomotopy_face

/-- Initial contractions, of points. -/
def initial [SimplyConnectedSpace X] (x : X) : ContractionLevel x 0 where
  H := vertexHomotopy x
  zero := vertexHomotopy_zero x
  one := vertexHomotopy_one x
  compatible _ := faceCompatible_zero _

/-- Contract singular simplices through any degree in which all homotopy groups vanish. -/
def ofVanishing [SimplyConnectedSpace X] (x : X) :
    ∀ n, (∀ k, 1 ≤ k → k ≤ n → Subsingleton (HomotopyGroup.Pi k X x)) →
      ContractionLevel x n
  | 0, _ => initial x
  | n + 1, h =>
      have : Subsingleton (HomotopyGroup.Pi (n + 1) X x) := h _ (by omega) le_rfl
      (ofVanishing x n (fun k hk hkn => h k hk (by omega))).next

end ContractionLevel

/-- Integral singular homology vanishes in a positive degree when all homotopy
groups through that degree vanish. -/
public theorem integralHomology_subsingleton_of_pi_vanishing [SimplyConnectedSpace X]
    (x : X) (q : ℕ) (hq : 0 < q)
    (h : ∀ k, 2 ≤ k → k ≤ q → Subsingleton (HomotopyGroup.Pi k X x)) :
    Subsingleton ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
      (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  have h' : ∀ k, 1 ≤ k → k ≤ n + 1 → Subsingleton (HomotopyGroup.Pi k X x) := by
    intro k hk hkn
    by_cases hk1 : k = 1
    · subst k
      exact HomotopyGroup.pi1EquivFundamentalGroup.injective.subsingleton
    · exact h k (by omega) hkn
  let D := ContractionLevel.ofVanishing x n (fun k hk hkn => h' k hk (by omega))
  have : Subsingleton (HomotopyGroup.Pi (n + 1) X x) := h' _ (by omega) le_rfl
  let f : FirstHurewicz.SingularSimplex X (n + 1) →
      HigherHurewicz.SimplexGeometry.BasedSimplex (n + 1) x :=
    fun _ => HigherHurewicz.constantBasedSimplex (n + 1) x
  have hf0 : HigherHurewicz.normalizedCycleAssignment n x f = 0 := by
    apply FirstHurewicz.chainMap_ext X (n + 1)
    intro smp
    rw [HigherHurewicz.normalizedCycleAssignment_simplex]
    apply Subtype.ext
    exact sub_self _
  have hz : ∀ a : SingularMayerVietoris.SingularHomology X (n + 1), a = 0 := by
    intro a
    obtain ⟨c, rfl⟩ := SingularMayerVietoris.ModuleHomology.cycleClass_surjective _ (n + 1) a
    have hc := HigherHurewicz.normalizedCycleAssignment_class n x f D.delayed
      (fun smp => (D.nextHomotopy smp).toContinuousMap) D.nextHomotopy_face
      (fun smp => by ext s; exact (D.nextHomotopy smp).apply_zero s)
      (fun smp => by ext s; exact ((D.nextHomotopy smp).apply_one s).symm) c
    rw [hf0, LinearMap.zero_apply, map_zero] at hc
    exact hc.symm
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- Rational singular homology vanishes in the same low-degree range. -/
public theorem rationalHomology_subsingleton_of_pi_vanishing [SimplyConnectedSpace X]
    (x : X) (q : ℕ) (hq : 0 < q)
    (h : ∀ k, 2 ≤ k → k ≤ q → Subsingleton (HomotopyGroup.Pi k X x)) :
    Subsingleton ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
      (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))) := by
  have : Subsingleton (SingularMayerVietoris.SingularHomology X q) :=
    integralHomology_subsingleton_of_pi_vanishing x q hq h
  have hzero := Submission.Obl.hs304_as_sphere_homology_detection.rational_map_eq_zero_of_integral
    (ContinuousMap.id X) q (by ext a; exact Subsingleton.elim _ _)
  have hid : TopCat.ofHom (ContinuousMap.id X) = 𝟙 (TopCat.of X) := rfl
  rw [hid, CategoryTheory.Functor.map_id] at hzero
  refine ⟨fun a b => ?_⟩
  have ha := congrArg (fun f => f.hom a) hzero
  have hb := congrArg (fun f => f.hom b) hzero
  exact ha.trans hb.symm

/-- The part of odd EM concentration strictly below its homotopy degree. -/
public theorem oddEM_lowDegree (j : ℕ) (Y : TopCat.{0}) [SimplyConnectedSpace Y]
    (h : ∀ (m : ℕ) (y : Y), m + 2 ≠ 2 * j + 3 →
      Subsingleton (HomotopyGroup.Pi (m + 2) Y y))
    (q : ℕ) (hq : 0 < q) (hqn : q < 2 * j + 3) :
    Subsingleton ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
      (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).obj Y)) := by
  let x : Y := Classical.choice (inferInstance : Nonempty Y)
  apply rationalHomology_subsingleton_of_pi_vanishing x q hq
  intro k hk hkq
  have hkeq : k - 2 + 2 = k := by omega
  have hs := h (k - 2) x (by omega)
  simpa only [hkeq] using hs

end Submission.Obl.hs304_odd_em_rational_homology_concentration
