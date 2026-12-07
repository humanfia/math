import Mathlib
import Submission.Lib.HS304LocalInterfaces
import Submission.Seed.HSPort.hs_newman.BallHomotopy
import Submission.Seed.HSPort.hs_newman.DegreeAdditivity

/-!
# Finite gluing for sphere maps of prescribed degree

Disjointly supported ball collapses will supply the bonding maps in the
rationalizing telescope. All degree calculations use the seed convention.
-/

namespace Submission.Obl.hs304_finite_odd_sphere_killing

open Set Function Filter Topology
open Submission.Seed.HSPort.hs_newman

section Gluing

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Finite ι]

/-- Finitely many continuous maps with disjoint open supports glue to a
continuous map with the common value away from those supports. -/
theorem exists_glue_disjoint_supports (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise (Disjoint on U)) (g : ι → C(X, Y)) (b : Y)
    (hoff : ∀ i x, x ∉ U i → g i x = b) :
    ∃ G : C(X, Y), (∀ i x, x ∈ U i → G x = g i x) ∧
      (∀ x, (∀ i, x ∉ U i) → G x = b) := by
  classical
  let F : X → Y := fun x => if hx : ∃ i, x ∈ U i then g hx.choose x else b
  have hFon (i : ι) (x : X) (hx : x ∈ U i) : F x = g i x := by
    have hex : ∃ i, x ∈ U i := ⟨i, hx⟩
    have hi : hex.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hd hne) hex.choose_spec hx
    simp only [F, dite_eq_left hex]
    rw [hi]
  have hFoff (x : X) (hx : ∀ i, x ∉ U i) : F x = b := by
    have hnot : ¬ ∃ i, x ∈ U i := by simpa only [not_exists] using hx
    simp only [F, dite_eq_right hnot]
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := hx
      have heq : F =ᶠ[𝓝 x] g i := by
        filter_upwards [(hU i).mem_nhds hi] with y hy
        exact hFon i y hy
      exact (g i).continuous.continuousAt.congr heq.symm
    · have hout : ∀ i, x ∉ U i := by simpa only [not_exists] using hx
      change Tendsto F (𝓝 x) (𝓝 (F x))
      rw [hFoff x hout, Filter.tendsto_def]
      intro V hV
      have hev : ∀ i, ∀ᶠ y in 𝓝 x, g i y ∈ V := by
        intro i
        apply (g i).continuous.continuousAt.eventually
        change V ∈ 𝓝 (g i x)
        rwa [hoff i x (hout i)]
      have hev' : ∀ᶠ y in 𝓝 x, ∀ i, g i y ∈ V := Filter.eventually_all.mpr hev
      filter_upwards [hev'] with y hy
      change F y ∈ V
      by_cases hyU : ∃ i, y ∈ U i
      · obtain ⟨i, hi⟩ := hyU
        rw [hFon i y hi]
        exact hy i
      · rw [hFoff y (by simpa only [not_exists] using hyU)]
        exact mem_of_mem_nhds hV
  exact ⟨⟨F, hFc⟩, hFon, hFoff⟩

end Gluing

section BallCollapses

open Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type} [Fintype ι]

/-- Gluing identical ball collapses on disjoint balls adds their integral
degrees. No orientation convention for an individual collapse is needed. -/
theorem exists_degree_card_mul (c : ι → E)
    (hd : Pairwise (Disjoint on (fun i => ball (c i) 1))) (k : ℕ)
    (e : HomologyCoordinate (OnePoint E) (k + 2)) :
    ∃ G : C(OnePoint E, OnePoint E), homologicalDegree e e G =
      (Fintype.card ι : ℤ) * homologicalDegree e e (compactBallCollapse 0 1 one_ne_zero) := by
  classical
  let U : ι → Set (OnePoint E) := fun i => OnePoint.some '' ball (c i) 1
  let g : ι → C(OnePoint E, OnePoint E) := fun i => compactBallCollapse (c i) 1 one_ne_zero
  have hU : ∀ i, IsOpen (U i) := fun i => OnePoint.isOpen_image_coe.mpr isOpen_ball
  have hdU : Pairwise (Disjoint on U) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have heq : y = x := OnePoint.coe_injective hxy
    subst y
    exact Set.disjoint_left.mp (hd hij) hx hy
  have hoff (i : ι) (z : OnePoint E) (hz : z ∉ U i) : g i z = OnePoint.infty := by
    induction z using OnePoint.rec with
    | infty => exact compactBallCollapse_infty _ _ _
    | coe x =>
        have hx : x ∉ ball (c i) 1 := fun h => hz ⟨x, h, rfl⟩
        change compactBallCollapse (c i) 1 one_ne_zero (x : OnePoint E) = _
        rw [compactBallCollapse_coe]
        exact ballCollapse_of_le_dist _ _ _ zero_lt_one (not_lt.mp hx)
  obtain ⟨G, hGon, hGoff⟩ := exists_glue_disjoint_supports U hU hdU g OnePoint.infty hoff
  have hcover (z : OnePoint E) (hz : G z = ((0 : E) : OnePoint E)) : ∃ i, z ∈ U i := by
    by_contra hnot
    have hout : ∀ i, z ∉ U i := by simpa only [not_exists] using hnot
    exact OnePoint.infty_ne_coe 0 ((hGoff z hout).symm.trans hz)
  refine ⟨G, ?_⟩
  calc homologicalDegree e e G
      = ∑ i, homologicalDegree e e (g i) :=
        homologicalDegree_sum_of_disjoint_open_supports G g U hU hdU hcover
          (fun i z hz => (hGon i z hz).symm) hoff (k + 1) e e
    _ = ∑ _i : ι, homologicalDegree e e (compactBallCollapse 0 1 one_ne_zero) := by
      apply Finset.sum_congr rfl
      intro i _
      exact homologicalDegree_compactBallCollapse_eq (c i) 0 1 1 zero_lt_one zero_lt_one _ e
    _ = _ := by simp

/-- A second unit-degree collapse corrects the common orientation sign, giving
a map of degree equal to the number of balls. -/
theorem exists_degree_card (c : ι → E)
    (hd : Pairwise (Disjoint on (fun i => ball (c i) 1))) (k : ℕ)
    (e : HomologyCoordinate (OnePoint E) (k + 2)) :
    ∃ G : C(OnePoint E, OnePoint E), homologicalDegree e e G = (Fintype.card ι : ℤ) := by
  obtain ⟨G, hG⟩ := exists_degree_card_mul c hd k e
  let B : C(OnePoint E, OnePoint E) := compactBallCollapse 0 1 one_ne_zero
  have hu : homologicalDegree e e B = 1 ∨ homologicalDegree e e B = -1 :=
    Int.isUnit_iff.mp (isUnit_homologicalDegree_compactBallCollapse 0 1 one_ne_zero k e)
  refine ⟨B.comp G, ?_⟩
  rw [homologicalDegree_comp, hG]
  change homologicalDegree e e B * ((Fintype.card ι : ℤ) * homologicalDegree e e B) = _
  rcases hu with hu | hu <;> rw [hu] <;> ring

end BallCollapses

theorem homologicalDegree_conjugate {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {d : ℕ} (eX : HomologyCoordinate X d)
    (eY : HomologyCoordinate Y d) (h : X ≃ₜ Y) (G : C(X, X)) :
    homologicalDegree eY eY
      ((h : C(X, Y)).comp (G.comp (h.symm : C(Y, X)))) = homologicalDegree eX eX G := by
  rw [homologicalDegree_comp, homologicalDegree_comp]
  have hh := homologicalDegree_homeomorph_mul_symm eX eY h
  calc homologicalDegree eX eY (h : C(X, Y)) *
        (homologicalDegree eX eX G * homologicalDegree eY eX (h.symm : C(Y, X)))
      = (homologicalDegree eY eX (h.symm : C(Y, X)) *
          homologicalDegree eX eY (h : C(X, Y))) * homologicalDegree eX eX G := by ring
    _ = _ := by rw [hh, one_mul]

section Euclidean

open Metric

/-- Place finitely many pairwise disjoint unit balls along a coordinate axis. -/
theorem disjoint_coordinate_balls (n q : ℕ) :
    Pairwise (Disjoint on (fun i : Fin q =>
      ball (EuclideanSpace.single (0 : Fin (n + 2)) (4 * (i.val : ℝ))) 1)) := by
  intro i j hij
  apply ball_disjoint_ball
  simp only [PiLp.dist_single_same, Real.dist_eq]
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hlt
    have habs := neg_le_abs (4 * (i.val : ℝ) - 4 * (j.val : ℝ))
    linarith
  · have hle : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hlt
    have habs := le_abs_self (4 * (i.val : ℝ) - 4 * (j.val : ℝ))
    linarith

/-- Every nonnegative integer occurs as a seed integral degree on a sphere
of dimension at least two, in its one-point compactification model. -/
theorem exists_euclidean_degree_nat (n q : ℕ) :
    ∃ G : C(OnePoint (EuclideanSpace ℝ (Fin (n + 2))),
      OnePoint (EuclideanSpace ℝ (Fin (n + 2)))), euclideanDegree (n + 1) G = (q : ℤ) := by
  simpa only [Fintype.card_fin, euclideanDegree] using
    exists_degree_card (fun i : Fin q =>
      EuclideanSpace.single (0 : Fin (n + 2)) (4 * (i.val : ℝ)))
      (disjoint_coordinate_balls n q) n (euclideanHomologyCoordinate (n + 1))

/-- Every nonnegative integer occurs as the seed degree on every sphere of
dimension at least two. -/
theorem exists_sphere_degree_nat (d q : ℕ) :
    ∃ D : C(Submission.Lib.HS304LocalInterfaces.Sphere (d + 2),
      Submission.Lib.HS304LocalInterfaces.Sphere (d + 2)),
      sphereDegree (d + 1) D = (q : ℤ) := by
  obtain ⟨G, hG⟩ := exists_euclidean_degree_nat d q
  let h := onePointSphereHomeomorph (d + 1)
  refine ⟨(h : C(_, _)).comp (G.comp (h.symm : C(_, _))), ?_⟩
  change homologicalDegree (sphereHomologyCoordinate (d + 1))
    (sphereHomologyCoordinate (d + 1)) _ = _
  rw [homologicalDegree_conjugate (euclideanHomologyCoordinate (d + 1))]
  exact hG

end Euclidean

end Submission.Obl.hs304_finite_odd_sphere_killing
