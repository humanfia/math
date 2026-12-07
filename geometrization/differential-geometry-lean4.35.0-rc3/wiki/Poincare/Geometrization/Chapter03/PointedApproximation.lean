module

public import Poincare.Geometrization.Chapter03.GlobalApproximation

@[expose] public section

/-!
# GC blueprint, Chapter 3: quantitative pointed approximations

This file starts MG03--MG04 with MC06 and MC07.  Approximation data retain
the actual map and coverage witnesses on closed balls; continuity is not
assumed.
-/

open Set
open scoped Topology

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- The center as a point of its closed ball, using `0 < ε < R`. -/
def closedBallCenter
    {X : Type*} [PseudoMetricSpace X] (p : X) (R ε : ℝ)
    (hε : 0 < ε) (hεR : ε < R) : Metric.closedBall p R :=
  ⟨p, Metric.mem_closedBall_self (hε.trans hεR).le⟩

/-- A pointed closed-ball approximation `𝒜_{R,ε}` from `(X,p)` to
`(Y,q)`, with strict pairwise error and witnessed coverage of the smaller
target ball. -/
structure ClosedBallApproximation
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (p : X) (q : Y) (R ε : ℝ) where
  error_pos : 0 < ε
  error_lt_radius : ε < R
  map : Metric.closedBall p R → Y
  map_basepoint : map (closedBallCenter p R ε error_pos error_lt_radius) = q
  distortion : ∀ x x',
    |dist (map x) (map x') - dist (x : X) (x' : X)| < ε
  covers : ∀ y ∈ Metric.closedBall q (R - ε),
    ∃ x : Metric.closedBall p R, dist y (map x) < ε

namespace ClosedBallApproximation

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {p : X} {q : Y} {R ε : ℝ}
  (A : ClosedBallApproximation p q R ε)

/-- The pairwise distortion estimate with one point equal to the basepoint.
-/
theorem basepoint_distortion (x : Metric.closedBall p R) :
    |dist q (A.map x) - dist p (x : X)| < ε := by
  have h := A.distortion
    (closedBallCenter p R ε A.error_pos A.error_lt_radius) x
  rw [A.map_basepoint] at h
  simpa only [closedBallCenter] using h

/-- Restricting to radius `s` costs a second copy of the error.  The radius
loss guarantees that witnesses supplied by the original covering property
remain inside the restricted source ball. -/
def restrict (s : ℝ) (h2εs : 2 * ε < s) (hsR : s ≤ R) :
    ClosedBallApproximation p q s (2 * ε) where
  error_pos := mul_pos (by norm_num) A.error_pos
  error_lt_radius := h2εs
  map x := A.map ⟨(x : X), (Metric.mem_closedBall.mp x.2).trans hsR⟩
  map_basepoint := by
    exact A.map_basepoint
  distortion x x' := by
    have h := A.distortion
      ⟨(x : X), (Metric.mem_closedBall.mp x.2).trans hsR⟩
      ⟨(x' : X), (Metric.mem_closedBall.mp x'.2).trans hsR⟩
    exact h.trans (by linarith [A.error_pos])
  covers y hy := by
    have hyA : y ∈ Metric.closedBall q (R - ε) := by
      rw [Metric.mem_closedBall] at hy ⊢
      linarith [A.error_pos]
    obtain ⟨x, hyx⟩ := A.covers y hyA
    have hrad := A.basepoint_distortion x
    rw [abs_lt] at hrad
    have htri : dist q (A.map x) ≤ dist q y + dist y (A.map x) :=
      dist_triangle _ _ _
    have hy' : dist q y ≤ s - 2 * ε := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp hy
    have hxlt : dist p (x : X) < s := by
      linarith
    let xs : Metric.closedBall p s :=
      ⟨(x : X), Metric.mem_closedBall.mpr (by simpa only [dist_comm] using hxlt.le)⟩
    refine ⟨xs, ?_⟩
    simpa only [xs] using hyx.trans (by linarith [A.error_pos])

/-- The evident inclusion of a smaller closed ball into a larger one. -/
def includeClosedBall (s : ℝ) (hsR : s ≤ R) :
    Metric.closedBall p s → Metric.closedBall p R := fun x ↦
  ⟨(x : X), (Metric.mem_closedBall.mp x.2).trans hsR⟩

/-- The radial estimate places the image of the closed `s`-ball in the
closed `S`-ball whenever `s + ε ≤ S`. -/
def mapIntoClosedBall
    (C : ClosedBallApproximation p q R ε)
    (s S : ℝ) (hsR : s ≤ R) (hsS : s + ε ≤ S) :
    Metric.closedBall p s → Metric.closedBall q S := fun x ↦ by
  let xR := includeClosedBall (p := p) (R := R) s hsR x
  have hrad := C.basepoint_distortion xR
  rw [abs_lt] at hrad
  have hx : dist p (x : X) ≤ s := by
    simpa only [dist_comm] using Metric.mem_closedBall.mp x.2
  have hxR : dist p (xR : X) ≤ s := by
    simpa only [xR, includeClosedBall] using hx
  refine ⟨C.map xR, Metric.mem_closedBall.mpr ?_⟩
  rw [dist_comm]
  linarith

/-- Composition on a controlled domain, with the explicit loss
`2(ε+η)` from MC08. -/
def compose
    {Z : Type*} [PseudoMetricSpace Z] {z : Z} {S η : ℝ}
    (B : ClosedBallApproximation q z S η)
    (s : ℝ) (h2sum : 2 * (ε + η) < s)
    (hsR : s ≤ R) (hsS : s + ε ≤ S) :
    ClosedBallApproximation p z s (2 * (ε + η)) where
  error_pos := mul_pos (by norm_num) (add_pos A.error_pos B.error_pos)
  error_lt_radius := h2sum
  map x := B.map (mapIntoClosedBall A s S hsR hsS x)
  map_basepoint := by
    let xp := closedBallCenter p s (2 * (ε + η))
      (mul_pos (by norm_num) (add_pos A.error_pos B.error_pos)) h2sum
    have hAx : A.map (includeClosedBall (p := p) (R := R) s hsR xp) = q := by
      exact A.map_basepoint
    calc
      B.map (mapIntoClosedBall A s S hsR hsS xp) =
          B.map (closedBallCenter q S η B.error_pos B.error_lt_radius) := by
        apply congrArg B.map
        exact Subtype.ext hAx
      _ = z := B.map_basepoint
  distortion x x' := by
    let xR := includeClosedBall (p := p) (R := R) s hsR x
    let xR' := includeClosedBall (p := p) (R := R) s hsR x'
    let yS := mapIntoClosedBall A s S hsR hsS x
    let yS' := mapIntoClosedBall A s S hsR hsS x'
    have hA := A.distortion xR xR'
    have hB := B.distortion yS yS'
    have htriangle :
        |dist (B.map yS) (B.map yS') - dist (x : X) (x' : X)| ≤
          |dist (B.map yS) (B.map yS') - dist (yS : Y) (yS' : Y)| +
          |dist (yS : Y) (yS' : Y) - dist (x : X) (x' : X)| := by
      calc
        |dist (B.map yS) (B.map yS') - dist (x : X) (x' : X)| =
            |(dist (B.map yS) (B.map yS') - dist (yS : Y) (yS' : Y)) +
              (dist (yS : Y) (yS' : Y) - dist (x : X) (x' : X))| := by
                rw [sub_add_sub_cancel]
        _ ≤ _ := abs_add_le _ _
    apply htriangle.trans_lt
    have hA' :
        |dist (yS : Y) (yS' : Y) - dist (x : X) (x' : X)| < ε := by
      simpa only [yS, yS', mapIntoClosedBall, includeClosedBall, xR, xR'] using hA
    have herr :
        |dist (B.map yS) (B.map yS') - dist (yS : Y) (yS' : Y)| +
          |dist (yS : Y) (yS' : Y) - dist (x : X) (x' : X)| < η + ε :=
      add_lt_add hB hA'
    have hsmall : η + ε < 2 * (ε + η) := by
      linarith [A.error_pos, B.error_pos]
    exact herr.trans hsmall
  covers w hw := by
    have hwB : w ∈ Metric.closedBall z (S - η) := by
      rw [Metric.mem_closedBall] at hw ⊢
      linarith [A.error_pos, B.error_pos]
    obtain ⟨yS, hwy⟩ := B.covers w hwB
    have hBrad := B.basepoint_distortion yS
    rw [abs_lt] at hBrad
    have hw' : dist z w ≤ s - 2 * (ε + η) := by
      simpa only [dist_comm] using Metric.mem_closedBall.mp hw
    have hzy : dist z (B.map yS) ≤ dist z w + dist w (B.map yS) :=
      dist_triangle _ _ _
    have hylt : dist q (yS : Y) < s - 2 * ε := by
      linarith
    have hyA : (yS : Y) ∈ Metric.closedBall q (R - ε) := by
      rw [Metric.mem_closedBall, dist_comm]
      linarith [A.error_pos]
    obtain ⟨xR, hyx⟩ := A.covers (yS : Y) hyA
    have hArad := A.basepoint_distortion xR
    rw [abs_lt] at hArad
    have hqfx : dist q (A.map xR) ≤
        dist q (yS : Y) + dist (yS : Y) (A.map xR) := dist_triangle _ _ _
    have hxlt : dist p (xR : X) < s := by
      linarith
    let xs : Metric.closedBall p s :=
      ⟨(xR : X), Metric.mem_closedBall.mpr (by simpa only [dist_comm] using hxlt.le)⟩
    refine ⟨xs, ?_⟩
    let yS' := mapIntoClosedBall A s S hsR hsS xs
    have hyx' : dist (yS : Y) (yS' : Y) < ε := by
      simpa only [yS', mapIntoClosedBall, includeClosedBall, xs] using hyx
    have hBdist := B.distortion yS yS'
    rw [abs_lt] at hBdist
    have htri : dist w (B.map yS') ≤
        dist w (B.map yS) + dist (B.map yS) (B.map yS') := dist_triangle _ _ _
    linarith [A.error_pos, B.error_pos]

/-- Every point of the target `s`-ball has an original covering witness;
the witness at the basepoint can be chosen to be the source basepoint. -/
theorem exists_localQuasiInversePoint
    (C : ClosedBallApproximation p q R ε)
    (s : ℝ) (hsR : s + ε ≤ R) (y : Metric.closedBall q s) :
    ∃ x : Metric.closedBall p R,
      dist (y : Y) (C.map x) < ε ∧ ((y : Y) = q → (x : X) = p) := by
  by_cases hyq : (y : Y) = q
  · let c := closedBallCenter p R ε C.error_pos C.error_lt_radius
    refine ⟨c, ?_, fun _ ↦ rfl⟩
    rw [hyq, C.map_basepoint, dist_self]
    exact C.error_pos
  · have hyR : (y : Y) ∈ Metric.closedBall q (R - ε) := by
      rw [Metric.mem_closedBall]
      exact (Metric.mem_closedBall.mp y.2).trans (by linarith)
    obtain ⟨x, hx⟩ := C.covers (y : Y) hyR
    exact ⟨x, hx, fun h ↦ (hyq h).elim⟩

/-- The chosen source-ball witness for a point of the target `s`-ball. -/
def localQuasiInversePoint
    (C : ClosedBallApproximation p q R ε)
    (s : ℝ) (hsR : s + ε ≤ R) (y : Metric.closedBall q s) :
    Metric.closedBall p R :=
  Classical.choose (exists_localQuasiInversePoint C s hsR y)

theorem localQuasiInversePoint_close
    (C : ClosedBallApproximation p q R ε)
    (s : ℝ) (hsR : s + ε ≤ R) (y : Metric.closedBall q s) :
    dist (y : Y) (C.map (localQuasiInversePoint C s hsR y)) < ε :=
  (Classical.choose_spec (exists_localQuasiInversePoint C s hsR y)).1

theorem localQuasiInversePoint_eq_center
    (C : ClosedBallApproximation p q R ε)
    (s : ℝ) (hsR : s + ε ≤ R) (y : Metric.closedBall q s)
    (hyq : (y : Y) = q) :
    (localQuasiInversePoint C s hsR y : X) = p :=
  (Classical.choose_spec (exists_localQuasiInversePoint C s hsR y)).2 hyq

/-- The local quasi-inverse, valued in the underlying source space. -/
def localQuasiInverse
    (C : ClosedBallApproximation p q R ε)
    (s : ℝ) (hsR : s + ε ≤ R) : Metric.closedBall q s → X := fun y ↦
  (localQuasiInversePoint C s hsR y : X)

/-- The forward-after-reverse error is strictly below `ε`. -/
theorem localQuasiInverse_forward_close
    (C : ClosedBallApproximation p q R ε)
    (s : ℝ) (hsR : s + ε ≤ R) (y : Metric.closedBall q s) :
    dist (C.map (localQuasiInversePoint C s hsR y)) (y : Y) < ε := by
  simpa only [dist_comm] using localQuasiInversePoint_close C s hsR y

/-- Two selected covering witnesses give the printed `3ε` distortion
bound for the local quasi-inverse. -/
theorem localQuasiInverse_distortion
    (C : ClosedBallApproximation p q R ε)
    (s : ℝ) (hsR : s + ε ≤ R) (y y' : Metric.closedBall q s) :
    |dist (localQuasiInverse C s hsR y) (localQuasiInverse C s hsR y') -
      dist (y : Y) (y' : Y)| < 3 * ε := by
  let gy := localQuasiInversePoint C s hsR y
  let gy' := localQuasiInversePoint C s hsR y'
  have hC := C.distortion gy gy'
  have hC' :
      |dist (gy : X) (gy' : X) - dist (C.map gy) (C.map gy')| < ε := by
    simpa only [abs_sub_comm] using hC
  have hy := localQuasiInversePoint_close C s hsR y
  have hy' := localQuasiInversePoint_close C s hsR y'
  have hcross := abs_dist_sub_dist_le_cross
    (C.map gy) (y : Y) (C.map gy') (y' : Y)
  have hcross' :
      |dist (C.map gy) (C.map gy') - dist (y : Y) (y' : Y)| < 2 * ε := by
    apply hcross.trans_lt
    rw [dist_comm (C.map gy) (y : Y), dist_comm (C.map gy') (y' : Y)]
    linarith
  have htriangle :
      |dist (gy : X) (gy' : X) - dist (y : Y) (y' : Y)| ≤
        |dist (gy : X) (gy' : X) - dist (C.map gy) (C.map gy')| +
        |dist (C.map gy) (C.map gy') - dist (y : Y) (y' : Y)| := by
    calc
      |dist (gy : X) (gy' : X) - dist (y : Y) (y' : Y)| =
          |(dist (gy : X) (gy' : X) - dist (C.map gy) (C.map gy')) +
            (dist (C.map gy) (C.map gy') - dist (y : Y) (y' : Y))| := by
              rw [sub_add_sub_cancel]
      _ ≤ _ := abs_add_le _ _
  change |dist (gy : X) (gy' : X) - dist (y : Y) (y' : Y)| < 3 * ε
  exact htriangle.trans_lt (by linarith)

/-- A point in the smaller source ball maps into the target `s`-ball, so
the local quasi-inverse can be evaluated there. -/
def forwardPointForLocalInverse
    (C : ClosedBallApproximation p q R ε)
    (s : ℝ) (hsR : s + ε ≤ R)
    (x : Metric.closedBall p (s - 4 * ε)) : Metric.closedBall q s := by
  have hxR : (x : X) ∈ Metric.closedBall p R := by
    rw [Metric.mem_closedBall]
    exact (Metric.mem_closedBall.mp x.2).trans (by linarith [C.error_pos])
  let xR : Metric.closedBall p R := ⟨(x : X), hxR⟩
  have hrad := C.basepoint_distortion xR
  rw [abs_lt] at hrad
  have hx : dist p (x : X) ≤ s - 4 * ε := by
    simpa only [dist_comm] using Metric.mem_closedBall.mp x.2
  refine ⟨C.map xR, Metric.mem_closedBall.mpr ?_⟩
  rw [dist_comm]
  linarith [C.error_pos]

/-- On the displayed smaller source ball, reverse after forward moves a
point by strictly less than `2ε`. -/
theorem localQuasiInverse_reverse_close
    (C : ClosedBallApproximation p q R ε)
    (s : ℝ) (hsR : s + ε ≤ R)
    (x : Metric.closedBall p (s - 4 * ε)) :
    dist (localQuasiInverse C s hsR (forwardPointForLocalInverse C s hsR x))
      (x : X) < 2 * ε := by
  let xR : Metric.closedBall p R :=
    ⟨(x : X), by
      rw [Metric.mem_closedBall]
      exact (Metric.mem_closedBall.mp x.2).trans (by linarith [C.error_pos])⟩
  let y := forwardPointForLocalInverse C s hsR x
  let gy := localQuasiInversePoint C s hsR y
  have hclose := localQuasiInversePoint_close C s hsR y
  have hclose0 : dist (C.map xR) (C.map gy) < ε := by
    change dist (C.map xR) (C.map gy) < ε at hclose
    exact hclose
  have hclose' : dist (C.map gy) (C.map xR) < ε := by
    rw [dist_comm]
    exact hclose0
  have hdist := C.distortion gy xR
  rw [abs_lt] at hdist
  change dist (gy : X) (xR : X) < 2 * ε
  linarith

/-- MC09: the selected local inverse assembles to a reverse
`𝒜_{s,4ε}` approximation, while retaining the sharper auxiliary bounds
above. -/
def localInverseApproximation
    (C : ClosedBallApproximation p q R ε)
    (s : ℝ) (h4εs : 4 * ε < s) (hsR : s + ε ≤ R) :
    ClosedBallApproximation q p s (4 * ε) where
  error_pos := mul_pos (by norm_num) C.error_pos
  error_lt_radius := h4εs
  map := localQuasiInverse C s hsR
  map_basepoint := by
    apply localQuasiInversePoint_eq_center C s hsR
    rfl
  distortion y y' :=
    (localQuasiInverse_distortion C s hsR y y').trans (by
      linarith [C.error_pos])
  covers x hx := by
    let xs : Metric.closedBall p (s - 4 * ε) := ⟨x, hx⟩
    let y := forwardPointForLocalInverse C s hsR xs
    refine ⟨y, ?_⟩
    have hclose := localQuasiInverse_reverse_close C s hsR xs
    change dist x (localQuasiInverse C s hsR y) < 4 * ε
    rw [dist_comm]
    exact hclose.trans (by linarith [C.error_pos])

end ClosedBallApproximation

end

end Poincare.Geometrization.Chapter03
