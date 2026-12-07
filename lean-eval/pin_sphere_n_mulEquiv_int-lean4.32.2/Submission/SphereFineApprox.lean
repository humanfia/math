import Submission.SmoothSphereApprox

open scoped unitInterval Topology ContDiff

noncomputable section

namespace Submission.SphereFineApprox

open Set
open Submission.SphereHomotopy
open Submission.SmoothSphereApprox

variable {N E : Type*}
variable [Fintype N]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : UnitSphere (E := E)}

/-- A closed collar strictly contained in the open collar used by the smooth
approximation construction.  Requiring exact agreement here makes the chosen
smooth representatives genuinely fixed near every cubical face. -/
def ambientClosedCollar (N : Type*) : Set (Ambient N) :=
  {v | ∃ i, v i ≤ 1 / 8 ∨ 7 / 8 ≤ v i}

theorem isClosed_ambientClosedCollar (N : Type*) [Fintype N] :
    IsClosed (ambientClosedCollar N) := by
  rw [show ambientClosedCollar N =
      ⋃ i, {v : Ambient N | v i ≤ 1 / 8} ∪
        {v : Ambient N | 7 / 8 ≤ v i} by
    ext v
    simp [ambientClosedCollar]]
  apply isClosed_iUnion_of_finite
  intro i
  exact
    (isClosed_le (continuous_apply i) continuous_const).union
      (isClosed_le continuous_const (continuous_apply i))

theorem ambientClosedCollar_subset_neighborhood (N : Type*) :
    ambientClosedCollar N ⊆ ambientNeighborhood N := by
  rintro v ⟨i, hi | hi⟩
  · exact ⟨i, Or.inl (hi.trans_lt (by norm_num))⟩
  · exact ⟨i, Or.inr ((by norm_num : (3 / 4 : ℝ) < 7 / 8).trans_le hi)⟩

omit [Fintype N] in
theorem cubeCoe_mem_ambientClosedCollar {t : N → I}
    (ht : t ∈ Cube.boundary N) :
    cubeCoe t ∈ ambientClosedCollar N := by
  obtain ⟨i, hi | hi⟩ := ht
  · exact ⟨i, Or.inl (by norm_num [cubeCoe, hi])⟩
  · exact ⟨i, Or.inr (by norm_num [cubeCoe, hi])⟩

/-- A controlled version of `SmoothSphereApprox.Approximation`: the ambient
raw map is within `1/8` of the collared loop everywhere and agrees with the
basepoint on a fixed closed collar. -/
structure Approximation (p : GenLoop N (UnitSphere (E := E)) x)
    extends SmoothSphereApprox.Approximation p where
  raw_close : ∀ v, dist (toApproximation.raw v) (extended p v) < 1 / 8
  raw_eq_basepoint_on_collar :
    ∀ v ∈ ambientClosedCollar N, toApproximation.raw v = (x : E)

/-- Every cubical sphere loop admits a controlled smooth approximation. -/
theorem exists_approximation
    (p : GenLoop N (UnitSphere (E := E)) x) :
    Nonempty (Approximation p) := by
  obtain ⟨g, hg, hclose, heq, _⟩ :=
    (continuous_extended p).exists_contDiff_approx_and_eqOn ⊤
      (ε := fun _ => (1 / 8 : ℝ)) continuous_const
      (fun _ => by norm_num)
      (isClosed_ambientClosedCollar N)
      ((isOpen_ambientNeighborhood N).mem_nhdsSet.mpr
        (ambientClosedCollar_subset_neighborhood N))
      (contDiffOn_extended_neighborhood p)
  have hg_ne : ∀ v, g v ≠ 0 := by
    intro v hzero
    have h := hclose v
    rw [hzero, dist_zero_left, norm_extended] at h
    norm_num at h
  let fMap : C(N → I, UnitSphere (E := E)) :=
    (CubeCollar.collared p).1
  let gMap : C(N → I, E) :=
    ⟨fun t => g (cubeCoe t), hg.continuous.comp continuous_cubeCoe⟩
  have hfg : ∀ t, dist (fMap t : E) (gMap t) < 1 := by
    intro t
    calc
      dist (fMap t : E) (gMap t) =
          dist (g (cubeCoe t)) (extended p (cubeCoe t)) := by
        rw [dist_comm, extended_cubeCoe]
        rfl
      _ < 1 / 8 := hclose (cubeCoe t)
      _ < 1 := by norm_num
  have hrel : ∀ t ∈ Cube.boundary N, gMap t = (fMap t : E) := by
    intro t ht
    have h := heq (cubeCoe_mem_ambientClosedCollar ht)
    change g (cubeCoe t) = (CubeCollar.collared p t : E)
    simpa only [extended_cubeCoe] using h
  let H :=
    SphereRawHomotopy.normalizedRawHomotopyRel
      fMap gMap hfg (Cube.boundary N) hrel
  let qMap :=
    SphereRawHomotopy.normalizeMap gMap
      (SphereRawHomotopy.map_ne_zero_of_dist_lt_one fMap gMap hfg)
  let q : GenLoop N (UnitSphere (E := E)) x :=
    ⟨qMap, fun t ht => by
      rw [← H.fst_eq_snd ht]
      exact (CubeCollar.collared p).property t ht⟩
  refine ⟨{
    toApproximation := {
      raw := g
      contDiff_raw := hg
      raw_ne_zero := hg_ne
      representative := q
      representative_apply := ?_
      homotopic :=
        (CubeCollar.homotopic_collared p).trans
          (show GenLoop.Homotopic (CubeCollar.collared p) q from ⟨H⟩)
    }
    raw_close := hclose
    raw_eq_basepoint_on_collar := ?_
  }⟩
  · intro t
    rfl
  · intro v hv
    calc
      g v = extended p v := heq hv
      _ = (x : E) :=
        extended_eq_basepoint_on_neighborhood p
          (ambientClosedCollar_subset_neighborhood N hv)

/-- A fixed controlled approximation, chosen once for each generalized loop. -/
def chosenApproximation
    (p : GenLoop N (UnitSphere (E := E)) x) :
    Approximation p :=
  Classical.choice (exists_approximation p)

theorem norm_raw_gt_seven_eighths
    {p : GenLoop N (UnitSphere (E := E)) x}
    (a : Approximation p) (v : Ambient N) :
    7 / 8 < ‖a.toApproximation.raw v‖ := by
  have h := a.raw_close v
  rw [dist_eq_norm] at h
  have htri :
      ‖extended p v‖ ≤
        ‖extended p v - a.toApproximation.raw v‖ +
          ‖a.toApproximation.raw v‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (extended p v - a.toApproximation.raw v)
        (a.toApproximation.raw v)
  rw [norm_extended] at htri
  rw [norm_sub_rev] at h
  linarith

/-- Uniform pointwise closeness of two loops. -/
def Close
    (p q : GenLoop N (UnitSphere (E := E)) x) : Prop :=
  ∀ t, dist (p t : E) (q t : E) < 1 / 4

omit [Fintype N] [NormedSpace ℝ E] in
theorem dist_extended_lt_one_quarter
    {p q : GenLoop N (UnitSphere (E := E)) x}
    (hpq : Close p q) (v : Ambient N) :
    dist (extended p v) (extended q v) < 1 / 4 := by
  change
    dist
      ((CubeCollar.collared p (project v) : UnitSphere (E := E)) : E)
      ((CubeCollar.collared q (project v) : UnitSphere (E := E)) : E) <
        1 / 4
  exact hpq (CubeCollar.cubeMap (project v))

theorem dist_raw_lt_one_half
    {p q : GenLoop N (UnitSphere (E := E)) x}
    (a : Approximation p) (b : Approximation q)
    (hpq : Close p q) (v : Ambient N) :
    dist (a.toApproximation.raw v) (b.toApproximation.raw v) < 1 / 2 := by
  calc
    dist (a.toApproximation.raw v) (b.toApproximation.raw v) ≤
        dist (a.toApproximation.raw v) (extended p v) +
          dist (extended p v) (extended q v) +
            dist (extended q v) (b.toApproximation.raw v) :=
      dist_triangle4 _ _ _ _
    _ < 1 / 8 + 1 / 4 + 1 / 8 := by
      gcongr
      · exact a.raw_close v
      · exact dist_extended_lt_one_quarter hpq v
      · simpa only [dist_comm] using b.raw_close v
    _ = 1 / 2 := by norm_num

/-- The straight line between the raw maps of two controlled
approximations. -/
def rawLine
    {p q : GenLoop N (UnitSphere (E := E)) x}
    (a : Approximation p) (b : Approximation q)
    (z : I × Ambient N) : E :=
  (1 - (z.1 : ℝ)) • a.toApproximation.raw z.2 +
    (z.1 : ℝ) • b.toApproximation.raw z.2

theorem rawLine_ne_zero
    {p q : GenLoop N (UnitSphere (E := E)) x}
    (a : Approximation p) (b : Approximation q)
    (hpq : Close p q) (z : I × Ambient N) :
    rawLine a b z ≠ 0 := by
  intro hz
  let s : ℝ := z.1
  let u := a.toApproximation.raw z.2
  let v := b.toApproximation.raw z.2
  have huv : ‖v - u‖ < 1 / 2 := by
    simpa only [dist_eq_norm, norm_sub_rev] using
      dist_raw_lt_one_half a b hpq z.2
  have hu : 7 / 8 < ‖u‖ :=
    norm_raw_gt_seven_eighths a z.2
  have hs0 : 0 ≤ s := z.1.property.1
  have hs1 : s ≤ 1 := z.1.property.2
  have hrewrite :
      rawLine a b z = u + s • (v - u) := by
    dsimp only [u, v, s]
    unfold rawLine
    module
  have hzero : u = -(s • (v - u)) := by
    rw [hrewrite] at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hnorm :
      ‖u‖ = s * ‖v - u‖ := by
    calc
      ‖u‖ = ‖-(s • (v - u))‖ := congrArg norm hzero
      _ = s * ‖v - u‖ := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hs0]
  have hsMul : s * ‖v - u‖ < 1 / 2 := by
    calc
      s * ‖v - u‖ ≤ 1 * ‖v - u‖ :=
        mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
      _ < 1 * (1 / 2) := by gcongr
      _ = 1 / 2 := by ring
  linarith

theorem rawLine_eq_basepoint_on_collar
    {p q : GenLoop N (UnitSphere (E := E)) x}
    (a : Approximation p) (b : Approximation q)
    (s : I) {v : Ambient N} (hv : v ∈ ambientClosedCollar N) :
    rawLine a b (s, v) = (x : E) := by
  rw [rawLine, a.raw_eq_basepoint_on_collar v hv,
    b.raw_eq_basepoint_on_collar v hv]
  module

end Submission.SphereFineApprox
