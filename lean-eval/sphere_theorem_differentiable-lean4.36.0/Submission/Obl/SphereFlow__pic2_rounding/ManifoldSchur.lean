import Submission.Obl.SphereFlow__pic2_rounding.Schur
import Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi
import Submission.Obl.constant_curvature_sphere.Constancy

/-!
Schur's local constancy theorem, using the accepted differential Bianchi identity
and global smooth extensions of a pointwise orthonormal basis.  No neighbourhood
orthonormal frame is needed.
-/

open Bundle
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [T2Space M] in
/-- Product rule for directional differentiation of smooth scalar functions. -/
theorem schur_dir_mul (A : Fields I M) (f g : Scalars I M) :
    dir A (f * g) = dir A f * g + f * dir A g := by
  ext x
  have h := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (A x))
    (mvfderiv_mul (f.contMDiff.mdifferentiable (by simp) x)
      (g.contMDiff.mdifferentiable (by simp) x))
  simpa only [dir_apply, ContMDiffMap.coe_mul, ContMDiffMap.coe_add, Pi.mul_apply,
    Pi.add_apply, add_apply, smul_apply,
    smul_eq_mul, add_comm, mul_comm] using h

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- Differentiating a variable multiple of the round curvature tensor leaves
only the derivative of the multiplier, by metric compatibility. -/
theorem schur_drm_round
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (κ : Scalars I M)
    (hround : ∀ X Y Z W : Fields I M,
      rm cov X Y Z W = κ * (pairing X W * pairing Y Z - pairing X Z * pairing Y W))
    (A X Y Z W : Fields I M) (x : M) :
    drm cov A X Y Z W x = dir A κ x *
      (inner ℝ (X x) (W x) * inner ℝ (Y x) (Z x) -
        inner ℝ (X x) (Z x) * inner ℝ (Y x) (W x)) := by
  rw [drm_eq cov hmet]
  simp only [hround, schur_dir_mul, map_sub]
  have hp (U V : Fields I M) :
      dir A (pairing U V) = pairing (nabla cov A U) V + pairing U (nabla cov A V) :=
    direction_pairing cov hmet A U V
  simp only [hp, ContMDiffMap.coe_mul, ContMDiffMap.coe_sub, ContMDiffMap.coe_add,
    Pi.mul_apply, Pi.sub_apply, Pi.add_apply, pairing_apply]
  ring

/-- The differential Bianchi identity controls the derivatives of a curvature
factor in any pointwise orthonormal frame. -/
theorem schur_component_bound
    (hn : 3 ≤ Module.finrank ℝ E) (htor : cov.torsion = 0)
    (κ : Scalars I M) (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (horth : ∀ i j, inner ℝ (e i x) (e j x) = if i = j then 1 else 0)
    {ε : ℝ}
    (hdefect : ∀ a i j k l,
      |drm cov (e a) (e i) (e j) (e l) (e k) x - dir (e a) κ x *
        (inner ℝ (e i x) (e k x) * inner ℝ (e j x) (e l x) -
          inner ℝ (e i x) (e l x) * inner ℝ (e j x) (e k x))| ≤ ε) :
    ∀ a, |dir (e a) κ x| ≤ 3 * ε := by
  apply schur_defect_bound_of_bianchi hn
    (fun a i j k l => drm cov (e a) (e i) (e j) (e l) (e k) x)
    (fun a => dir (e a) κ x)
    (fun a i j k l => drm_bianchi cov htor (e a) (e i) (e j) (e l) (e k) x)
  intro a i j k l
  simpa only [horth, schurRound] using hdefect a i j k l

/-- In dimension at least three, the scalar factor of a smooth pointwise round
curvature tensor has vanishing differential. -/
theorem schur_mvfderiv_eq_zero
    (hn : 3 ≤ Module.finrank ℝ E) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (κ : Scalars I M)
    (hround : ∀ X Y Z W : Fields I M,
      rm cov X Y Z W = κ * (pairing X W * pairing Y Z - pairing X Z * pairing Y W))
    (x : M) : mvfderiv I κ x = 0 := by
  classical
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    stdOrthonormalBasis ℝ (TangentSpace I x)
  have hext (i : Fin (Module.finrank ℝ E)) : ∃ X : Fields I M, X x = b i := by
    obtain ⟨X, hX, hXx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq
      (I := I) (b i)
    exact ⟨⟨X, hX⟩, hXx⟩
  choose e he using hext
  have horth (i j : Fin (Module.finrank ℝ E)) :
      inner ℝ (e i x) (e j x) = if i = j then 1 else 0 := by
    rw [he, he]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  let D := fun a i j k l => drm cov (e a) (e i) (e j) (e l) (e k) x
  let s := fun a => dir (e a) κ x
  have hb : ∀ a i j k l, D a i j k l + D i j a k l + D j a i k l = 0 :=
    fun a i j k l => drm_bianchi cov htor (e a) (e i) (e j) (e l) (e k) x
  have hr : ∀ a i j k l, D a i j k l = s a * schurRound i j k l := by
    intro a i j k l
    dsimp [D, s]
    rw [schur_drm_round cov hmet κ hround]
    simp only [horth, schurRound, dir_apply]
  have hs := schur_factor_derivative_eq_zero hn D s hb hr
  apply ContinuousLinearMap.ext
  intro v
  have hv := b.sum_repr' v
  rw [← hv, map_sum]
  simp only [map_smul]
  apply Finset.sum_eq_zero
  intro i _
  have hsi : mvfderiv I κ x (b i) = 0 := by
    have hi := congrFun hs i
    simpa only [s, dir_apply, he, Pi.zero_apply] using hi
  rw [hsi, smul_zero]

/-- The Gram-determinant sectional identity itself forces its scalar factor to
be smooth.  Two smooth fields orthonormal at the point give a nonzero local
 denominator for the curvature quotient. -/
theorem schur_factor_contMDiff
    (hn : 2 ≤ Module.finrank ℝ E) (κ : M → ℝ)
    (hsection : ∀ X Y : Fields I M, ∀ x,
      rm cov X Y Y X x = κ x *
        (inner ℝ (X x) (X x) * inner ℝ (Y x) (Y x) - (inner ℝ (X x) (Y x)) ^ 2)) :
    ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ κ := by
  classical
  intro x
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    stdOrthonormalBasis ℝ (TangentSpace I x)
  let i : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let j : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [i, j] at this; omega
  obtain ⟨X₀, hX₀, hXx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq
    (I := I) (b i)
  obtain ⟨Y₀, hY₀, hYx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq
    (I := I) (b j)
  let X : Fields I M := ⟨X₀, hX₀⟩
  let Y : Fields I M := ⟨Y₀, hY₀⟩
  let d : Scalars I M := pairing X X * pairing Y Y - pairing X Y ^ 2
  have hd : d x = 1 := by
    simp only [d, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_pow,
      Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, pairing_apply, X, Y,
      ContMDiffSection.coeFn_mk, hXx, hYx, orthonormal_iff_ite.mp b.orthonormal, ite_true,
      ite_eq_right hij]
    norm_num
  have hq : ContMDiffAt I (modelWithCornersSelf ℝ ℝ) ∞
      (fun y => rm cov X Y Y X y / d y) x :=
    (rm cov X Y Y X).contMDiff.contMDiffAt.div₀ d.contMDiff.contMDiffAt (by rw [hd]; norm_num)
  apply hq.congr_of_eventuallyEq
  have hdn : ∀ᶠ y in 𝓝 x, d y ≠ 0 := d.contMDiff.continuous.continuousAt.eventually_ne
    (by rw [hd]; norm_num)
  filter_upwards [hdn] with y hy
  rw [hsection]
  change κ y = κ y * d y / d y
  rw [mul_div_cancel_right₀ _ hy]

/-- Schur's theorem on a possibly disconnected boundaryless manifold. -/
theorem schur_isLocallyConstant [I.Boundaryless]
    (hn : 3 ≤ Module.finrank ℝ E) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (κ : Scalars I M)
    (hround : ∀ X Y Z W : Fields I M,
      rm cov X Y Z W = κ * (pairing X W * pairing Y Z - pairing X Z * pairing Y W)) :
    IsLocallyConstant (κ : M → ℝ) :=
  Submission.Obl.constant_curvature_sphere.isLocallyConstant_of_mvfderiv_eq_zero
    (κ.contMDiff.mdifferentiable (by simp)) (schur_mvfderiv_eq_zero cov hn htor hmet κ hround)

end Submission.Obl.SphereFlow__pic2_rounding
