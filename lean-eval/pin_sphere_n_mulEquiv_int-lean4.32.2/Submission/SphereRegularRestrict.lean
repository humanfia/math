import Submission.SphereRegularLocal

open scoped Matrix.Norms.L2Operator unitInterval

noncomputable section

namespace Submission.SphereRegularRestrict

open Matrix
open Submission.SphereRegularApprox

variable {m : ℕ}

/-- Linear part of the affine restriction to the left of a cubical cut. -/
def leftMatrix (i : Fin (m + 1)) (c : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  diagonal fun j => if j = i then c else 1

/-- Linear part of the affine restriction to the right of a cubical cut. -/
def rightMatrix (i : Fin (m + 1)) (c : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  diagonal fun j => if j = i then 1 - c else 1

def leftAmbient (i : Fin (m + 1)) (c : ℝ)
    (v : Domain m) : Domain m :=
  (leftMatrix i c).toEuclideanLin v

def rightOffset (i : Fin (m + 1)) (c : ℝ) : Domain m :=
  WithLp.toLp 2 fun j => if j = i then c else 0

def rightAmbient (i : Fin (m + 1)) (c : ℝ)
    (v : Domain m) : Domain m :=
  letI : AddCommGroup (Domain m) :=
    (inferInstance : NormedAddCommGroup (Domain m)).toAddCommGroup
  rightOffset i c + (rightMatrix i c).toEuclideanLin v

theorem cubeDomain_leftCube
    (i : Fin (m + 1)) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1)
    (t : Fin (m + 1) → I) :
    cubeDomain m (SphereSplit.leftCube i c hc0 hc1 t) =
      leftAmbient i c (cubeDomain m t) := by
  apply PiLp.ext
  intro j
  by_cases hji : j = i
  · subst j
    simp [cubeDomain, leftAmbient, leftMatrix, SphereSplit.leftCube,
      SphereSplit.leftCoordinate, SmoothSphereApprox.cubeCoe,
      Matrix.mulVec_diagonal]
  · simp [cubeDomain, leftAmbient, leftMatrix, SphereSplit.leftCube,
      SmoothSphereApprox.cubeCoe, Matrix.mulVec_diagonal, hji]

theorem cubeDomain_rightCube
    (i : Fin (m + 1)) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1)
    (t : Fin (m + 1) → I) :
    cubeDomain m (SphereSplit.rightCube i c hc0 hc1 t) =
      rightAmbient i c (cubeDomain m t) := by
  apply PiLp.ext
  intro j
  by_cases hji : j = i
  · subst j
    simp [cubeDomain, rightAmbient, rightOffset, rightMatrix,
      SphereSplit.rightCube, SphereSplit.rightCoordinate,
      SmoothSphereApprox.cubeCoe, Matrix.mulVec_diagonal]
  · simp [cubeDomain, rightAmbient, rightOffset, rightMatrix,
      SphereSplit.rightCube, SmoothSphereApprox.cubeCoe,
      Matrix.mulVec_diagonal, hji]

theorem hasFDerivAt_leftAmbient
    (i : Fin (m + 1)) (c : ℝ) (v : Domain m) :
    HasFDerivAt (leftAmbient i c)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (m + 1))
        (leftMatrix i c)) v := by
  exact
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (m + 1))
      (leftMatrix i c)).hasFDerivAt

theorem hasFDerivAt_rightAmbient
    (i : Fin (m + 1)) (c : ℝ) (v : Domain m) :
    HasFDerivAt (rightAmbient i c)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (m + 1))
        (rightMatrix i c)) v := by
  exact
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (m + 1))
      (rightMatrix i c)).hasFDerivAt.const_add (rightOffset i c)

theorem leftMatrix_det_ne_zero
    (i : Fin (m + 1)) (c : ℝ) (hc0 : 0 < c) :
    (leftMatrix i c).det ≠ 0 := by
  rw [leftMatrix, Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  by_cases hji : j = i
  · simpa [hji] using hc0.ne'
  · simp [hji]

theorem rightMatrix_det_ne_zero
    (i : Fin (m + 1)) (c : ℝ) (hc1 : c < 1) :
    (rightMatrix i c).det ≠ 0 := by
  rw [rightMatrix, Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  by_cases hji : j = i
  · simp [hji, sub_ne_zero.mpr (ne_of_gt hc1)]
  · simp [hji]

theorem leftGenLoop_hasRegularAntipode
    (p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (i : Fin (m + 1)) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1)
    (hcut : ∀ t, (t i : ℝ) = c →
      p t = SphereGenerator.canonicalBasepoint m)
    (hp : SphereRegularLocal.HasRegularAntipode p) :
    SphereRegularLocal.HasRegularAntipode
      (SphereSplit.leftGenLoop p i c hc0 hc1 hcut) := by
  apply SphereRegularLocal.precomp_hasRegularAntipode
    p (SphereSplit.leftGenLoop p i c hc0 hc1 hcut)
    (SphereSplit.leftCube i c hc0 hc1)
    (leftAmbient i c) (leftMatrix i c)
  · intro t
    rfl
  · exact SphereSplit.continuous_leftCube i c hc0 hc1
  · exact cubeDomain_leftCube i c hc0 hc1
  · exact fun t => hasFDerivAt_leftAmbient i c _
  · exact leftMatrix_det_ne_zero i c hc0
  · exact hp

theorem rightGenLoop_hasRegularAntipode
    (p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (i : Fin (m + 1)) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1)
    (hcut : ∀ t, (t i : ℝ) = c →
      p t = SphereGenerator.canonicalBasepoint m)
    (hp : SphereRegularLocal.HasRegularAntipode p) :
    SphereRegularLocal.HasRegularAntipode
      (SphereSplit.rightGenLoop p i c hc0 hc1 hcut) := by
  apply SphereRegularLocal.precomp_hasRegularAntipode
    p (SphereSplit.rightGenLoop p i c hc0 hc1 hcut)
    (SphereSplit.rightCube i c hc0 hc1)
    (rightAmbient i c) (rightMatrix i c)
  · intro t
    rfl
  · exact SphereSplit.continuous_rightCube i c hc0 hc1
  · exact cubeDomain_rightCube i c hc0 hc1
  · exact fun t => hasFDerivAt_rightAmbient i c _
  · exact rightMatrix_det_ne_zero i c hc1
  · exact hp

end Submission.SphereRegularRestrict
