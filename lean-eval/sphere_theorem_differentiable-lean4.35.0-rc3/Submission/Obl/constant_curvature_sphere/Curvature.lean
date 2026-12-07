import Submission.Obl.constant_curvature_sphere.Connection

open Bundle CovariantDerivative VectorField LeanEval.Geometry.SphereTheorem
open scoped Manifold ContDiff Topology

namespace Submission.Obl.constant_curvature_sphere

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Curvature applied to smooth vector fields is a smooth vector field. -/
theorem contMDiff_curv {X Y Z : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) :
    ContMDiff I I.tangent ∞ (T% (curv cov X Y Z)) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  have : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hb : ContMDiff I I.tangent ∞ (T% (mlieBracket I X Y)) :=
    ContDiff.mlieBracket_vectorField hX hY (by simp)
  exact ((contMDiff_cov_apply cov hX (contMDiff_cov_apply cov hY hZ)).sub_section
    (contMDiff_cov_apply cov hY (contMDiff_cov_apply cov hX hZ))).sub_section
      (contMDiff_cov_apply cov hb hZ)

omit [CompleteSpace E] [ContMDiffCovariantDerivative cov ∞] in
/-- Curvature is alternating in its first two fields without regularity assumptions on them. -/
theorem curv_swap (X Y Z : ∀ x : M, TangentSpace I x) (x : M) :
    curv cov X Y Z x = - curv cov Y X Z x := by
  unfold curv
  rw [mlieBracket_swap_apply (V := X), map_neg]
  abel

omit [CompleteSpace E] [ContMDiffCovariantDerivative cov ∞] in
/-- Curvature is zero when its first two fields agree. -/
theorem curv_self (X Z : ∀ x : M, TangentSpace I x) (x : M) :
    curv cov X X Z x = 0 := by
  unfold curv
  simp

omit [CompleteSpace E] [ContMDiffCovariantDerivative cov ∞] in
/-- A smooth connection respects germs in its section argument. -/
theorem cov_congr_germ
    {Y Y' : ∀ x : M, TangentSpace I x} {x : M}
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hY' : ContMDiff I I.tangent ∞ (T% Y'))
    (he : ∀ᶠ y in 𝓝 x, Y y = Y' y) : cov Y x = cov Y' x :=
  cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hY x).mdifferentiableAt (by simp)) ((hY' x).mdifferentiableAt (by simp))
    Filter.univ_mem he

omit [CompleteSpace E] [ContMDiffCovariantDerivative cov ∞] in
/-- Covariant derivatives of equal germs of smooth fields have equal germs. -/
theorem cov_apply_congr_germ
    {X X' Y Y' : ∀ x : M, TangentSpace I x} {x : M}
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hY' : ContMDiff I I.tangent ∞ (T% Y'))
    (hXe : ∀ᶠ y in 𝓝 x, X y = X' y)
    (hYe : ∀ᶠ y in 𝓝 x, Y y = Y' y) :
    ∀ᶠ y in 𝓝 x, cov Y y (X y) = cov Y' y (X' y) := by
  filter_upwards [hXe, (Filter.EventuallyEq.eventuallyEq_nhds hYe)] with y hyX hyY
  rw [cov_congr_germ cov hY hY' hyY, hyX]

omit [CompleteSpace E] in
/-- The curvature of globally smooth fields depends only on their germs at the base point. -/
theorem curv_congr_germ
    {X X' Y Y' Z Z' : ∀ x : M, TangentSpace I x} {x : M}
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hX' : ContMDiff I I.tangent ∞ (T% X'))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hY' : ContMDiff I I.tangent ∞ (T% Y'))
    (hZ : ContMDiff I I.tangent ∞ (T% Z))
    (hZ' : ContMDiff I I.tangent ∞ (T% Z'))
    (hXe : ∀ᶠ y in 𝓝 x, X y = X' y)
    (hYe : ∀ᶠ y in 𝓝 x, Y y = Y' y)
    (hZe : ∀ᶠ y in 𝓝 x, Z y = Z' y) :
    curv cov X Y Z x = curv cov X' Y' Z' x := by
  have hYZ := cov_congr_germ cov
    (contMDiff_cov_apply cov hY hZ) (contMDiff_cov_apply cov hY' hZ')
    (cov_apply_congr_germ cov hZ hZ' hYe hZe)
  have hXZ := cov_congr_germ cov
    (contMDiff_cov_apply cov hX hZ) (contMDiff_cov_apply cov hX' hZ')
    (cov_apply_congr_germ cov hZ hZ' hXe hZe)
  unfold curv
  rw [hYZ, hXZ, cov_congr_germ cov hZ hZ' hZe,
    Filter.EventuallyEq.mlieBracket_vectorField_eq hXe hYe,
    hXe.self_of_nhds, hYe.self_of_nhds]

/-- Curvature is tensorial in the first argument even when the second field is arbitrary. -/
theorem tensorial_curv_first (Y : ∀ x : M, TangentSpace I x)
    {Z : ∀ x : M, TangentSpace I x}
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) (x : M) :
    TensorialAt I E (fun X ↦ curv cov X Y Z x) x := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  have hd {X : ∀ x : M, TangentSpace I x} (hX : MDifferentiableAt I I.tangent (T% X) x) :
      MDifferentiableAt I I.tangent
        (fun y ↦ TotalSpace.mk' E y (cov Z y (X y))) x :=
    ((contMDiff_cov cov hZ x).mdifferentiableAt (by simp)).clm_bundle_apply hX
  constructor
  · intro f X hf hX
    have he : (fun y ↦ cov Z y ((f • X) y)) = f • (fun y ↦ cov Z y (X y)) := by
      funext y
      simp
    unfold curv
    rw [he, cov.isCovariantDerivativeOnUniv.leibniz (hd hX) hf,
      mlieBracket_smul_left hf hX]
    simp only [Pi.smul_apply', map_smul, map_add,
      add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply]
    module
  · intro X X' hX hX'
    have he : (fun y ↦ cov Z y ((X + X') y)) =
        (fun y ↦ cov Z y (X y)) + (fun y ↦ cov Z y (X' y)) := by
      funext y
      simp
    unfold curv
    rw [he, cov.isCovariantDerivativeOnUniv.add (hd hX) (hd hX'),
      mlieBracket_add_left hX hX']
    simp only [Pi.add_apply, map_add, add_apply]
    abel

/-- Curvature is tensorial in its second argument. -/
theorem tensorial_curv_second (X : ∀ x : M, TangentSpace I x)
    {Z : ∀ x : M, TangentSpace I x}
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) (x : M) :
    TensorialAt I E (fun Y ↦ curv cov X Y Z x) x := by
  have ht := tensorial_curv_first cov X hZ x
  constructor
  · intro f Y hf hY
    calc
      curv cov X (f • Y) Z x = -curv cov (f • Y) X Z x := curv_swap cov _ _ _ _
      _ = -(f x • curv cov Y X Z x) := by rw [ht.smul hf hY]
      _ = f x • curv cov X Y Z x := by rw [curv_swap cov X Y]; simp
  · intro Y Y' hY hY'
    calc
      curv cov X (Y + Y') Z x = -curv cov (Y + Y') X Z x := curv_swap cov _ _ _ _
      _ = -(curv cov Y X Z x + curv cov Y' X Z x) := by rw [ht.add hY hY']
      _ = curv cov X Y Z x + curv cov X Y' Z x := by
        rw [curv_swap cov X Y, curv_swap cov X Y']
        abel

variable [FiniteDimensional ℝ E]

/-- In the first two arguments, curvature depends only on the vector values at the point. -/
theorem curv_congr_first_second
    {X X' Y Y' Z : ∀ x : M, TangentSpace I x} {x : M}
    (hX : MDifferentiableAt I I.tangent (T% X) x)
    (hX' : MDifferentiableAt I I.tangent (T% X') x)
    (hY : MDifferentiableAt I I.tangent (T% Y) x)
    (hY' : MDifferentiableAt I I.tangent (T% Y') x)
    (hZ : ContMDiff I I.tangent ∞ (T% Z))
    (heX : X x = X' x) (heY : Y x = Y' x) :
    curv cov X Y Z x = curv cov X' Y' Z x := by
  exact ((tensorial_curv_first cov Y hZ x).pointwise hX hX' heX).trans
    ((tensorial_curv_second cov X' hZ x).pointwise hY hY' heY)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [ContMDiffCovariantDerivative cov ∞] in
/-- Subtraction rule for a covariant derivative on differentiable sections. -/
theorem cov_sub {X Y : ∀ x : M, TangentSpace I x} {x : M}
    (hX : MDifferentiableAt I I.tangent (T% X) x)
    (hY : MDifferentiableAt I I.tangent (T% Y) x) :
    cov (X - Y) x = cov X x - cov Y x := by
  have hn : cov (-Y) x = -cov Y x := by
    simpa only [neg_one_smul] using cov.isCovariantDerivativeOnUniv.smul_const (-1 : ℝ) hY
  rw [sub_eq_add_neg, cov.isCovariantDerivativeOnUniv.add hX (mdifferentiableAt_neg_section hY), hn]
  exact (sub_eq_add_neg _ _).symm

/-- The first Bianchi identity for the supplied torsion-free smooth connection. -/
theorem curv_first_bianchi (htor : cov.torsion = 0)
    {X Y Z : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) (x : M) :
    curv cov X Y Z x + curv cov Y Z X x + curv cov Z X Y x = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  have : IsManifold I (minSmoothness ℝ 3) M := by
    simpa using (inferInstance : IsManifold I 3 M)
  have : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hd {A : ∀ x : M, TangentSpace I x} (hA : ContMDiff I I.tangent ∞ (T% A)) (y : M) :
      MDifferentiableAt I I.tangent (T% A) y := (hA y).mdifferentiableAt (by simp)
  have hb {A B : ∀ x : M, TangentSpace I x}
      (hA : ContMDiff I I.tangent ∞ (T% A)) (hB : ContMDiff I I.tangent ∞ (T% B)) :
      ContMDiff I I.tangent ∞ (T% (mlieBracket I A B)) :=
    ContDiff.mlieBracket_vectorField hA hB (by simp)
  have ht {A B : ∀ x : M, TangentSpace I x}
      (hA : ContMDiff I I.tangent ∞ (T% A)) (hB : ContMDiff I I.tangent ∞ (T% B)) :
      mlieBracket I A B = (fun y ↦ cov B y (A y)) - (fun y ↦ cov A y (B y)) := by
    funext y
    exact (cov.torsion_eq_zero_iff.mp htor (hd hA y) (hd hB y)).symm
  have haux {A B C : ∀ x : M, TangentSpace I x}
      (hA : ContMDiff I I.tangent ∞ (T% A)) (hB : ContMDiff I I.tangent ∞ (T% B))
      (hC : ContMDiff I I.tangent ∞ (T% C)) :
      mlieBracket I A (mlieBracket I B C) x =
        cov (fun y ↦ cov C y (B y)) x (A x) -
        cov (fun y ↦ cov B y (C y)) x (A x) - cov A x (mlieBracket I B C x) := by
    rw [← cov.torsion_eq_zero_iff.mp htor (hd hA x) (hd (hb hB hC) x)]
    nth_rw 1 [ht hB hC]
    rw [cov_sub cov (hd (contMDiff_cov_apply cov hB hC) x)
      (hd (contMDiff_cov_apply cov hC hB) x)]
    rfl
  have hswap : mlieBracket I Y (mlieBracket I Z X) x =
      -mlieBracket I Y (mlieBracket I X Z) x := by
    rw [mlieBracket_swap (V := Z) (W := X)]
    simpa only [neg_one_smul] using
      mlieBracket_const_smul_right (V := Y) (c := (-1 : ℝ)) (hd (hb hX hZ) x)
  have hJac : mlieBracket I X (mlieBracket I Y Z) x +
      mlieBracket I Y (mlieBracket I Z X) x + mlieBracket I Z (mlieBracket I X Y) x = 0 := by
    have hh := leibniz_identity_mlieBracket_apply
      ((hX x).of_le (by simp)) ((hY x).of_le (by simp)) ((hZ x).of_le (by simp))
    rw [hswap, mlieBracket_swap_apply (V := Z) (W := mlieBracket I X Y), hh]
    abel
  rw [haux hX hY hZ, haux hY hZ hX, haux hZ hX hY] at hJac
  convert hJac using 1
  unfold curv
  abel

/-- Torsion-freeness and Bianchi give pointwise dependence in the third argument. -/
theorem curv_congr_third (htor : cov.torsion = 0)
    {X Y Z Z' : ∀ x : M, TangentSpace I x} {x : M}
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hZ : ContMDiff I I.tangent ∞ (T% Z))
    (hZ' : ContMDiff I I.tangent ∞ (T% Z')) (heZ : Z x = Z' x) :
    curv cov X Y Z x = curv cov X Y Z' x := by
  have hd {A : ∀ x : M, TangentSpace I x} (hA : ContMDiff I I.tangent ∞ (T% A)) :
      MDifferentiableAt I I.tangent (T% A) x := (hA x).mdifferentiableAt (by simp)
  have h₁ := curv_first_bianchi cov htor hX hY hZ x
  have h₂ := curv_first_bianchi cov htor hX hY hZ' x
  rw [curv_congr_first_second cov (hd hY) (hd hY) (hd hZ) (hd hZ') hX rfl heZ,
    curv_congr_first_second cov (hd hZ) (hd hZ') (hd hX) (hd hX) hY heZ rfl] at h₁
  exact add_right_cancel (add_right_cancel (h₁.trans h₂.symm))

/-- The challenge's curvature on smooth fields is a pointwise operation in all three inputs. -/
theorem curv_congr (htor : cov.torsion = 0)
    {X X' Y Y' Z Z' : ∀ x : M, TangentSpace I x} {x : M}
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hX' : ContMDiff I I.tangent ∞ (T% X'))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hY' : ContMDiff I I.tangent ∞ (T% Y'))
    (hZ : ContMDiff I I.tangent ∞ (T% Z))
    (hZ' : ContMDiff I I.tangent ∞ (T% Z'))
    (heX : X x = X' x) (heY : Y x = Y' x) (heZ : Z x = Z' x) :
    curv cov X Y Z x = curv cov X' Y' Z' x := by
  refine (curv_congr_first_second cov ((hX x).mdifferentiableAt (by simp))
    ((hX' x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
    ((hY' x).mdifferentiableAt (by simp)) hZ heX heY).trans ?_
  exact curv_congr_third cov htor hX' hY' hZ hZ' heZ

/-- A rearrangement of Bianchi convenient for the last input. -/
theorem curv_eq_neg_add (htor : cov.torsion = 0)
    {X Y Z : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) (x : M) :
    curv cov X Y Z x = -(curv cov Y Z X x + curv cov Z X Y x) := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [add_assoc] using curv_first_bianchi cov htor hX hY hZ x

/-- Additivity in the third smooth vector field. -/
theorem curv_add_third (htor : cov.torsion = 0)
    {X Y Z W : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hZ : ContMDiff I I.tangent ∞ (T% Z))
    (hW : ContMDiff I I.tangent ∞ (T% W)) (x : M) :
    curv cov X Y (Z + W) x = curv cov X Y Z x + curv cov X Y W x := by
  have hdZ := (hZ x).mdifferentiableAt (by simp)
  have hdW := (hW x).mdifferentiableAt (by simp)
  rw [curv_eq_neg_add cov htor hX hY (hZ.add_section hW),
    (tensorial_curv_second cov Y hX x).add hdZ hdW,
    (tensorial_curv_first cov X hY x).add hdZ hdW,
    curv_eq_neg_add cov htor hX hY hZ, curv_eq_neg_add cov htor hX hY hW]
  abel

/-- Scalar multiplication in the third smooth vector field. -/
theorem curv_smul_third (htor : cov.torsion = 0)
    {X Y Z : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) (c : ℝ) (x : M) :
    curv cov X Y (c • Z) x = c • curv cov X Y Z x := by
  have hdZ := (hZ x).mdifferentiableAt (by simp)
  have hc : ContMDiff I I.tangent ∞ (T% (c • Z)) :=
    contMDiff_const.smul_section hZ
  have hc' : MDifferentiableAt I 𝓘(ℝ) (fun _ : M ↦ c) x := mdifferentiableAt_const
  have h₁ : curv cov Y (c • Z) X x = c • curv cov Y Z X x := by
    simpa only [Pi.smul_def, Pi.smul_def'] using
      (tensorial_curv_second cov Y hX x).smul hc' hdZ
  have h₂ : curv cov (c • Z) X Y x = c • curv cov Z X Y x := by
    simpa only [Pi.smul_def, Pi.smul_def'] using
      (tensorial_curv_first cov X hY x).smul hc' hdZ
  rw [curv_eq_neg_add cov htor hX hY hc, h₁, h₂,
    curv_eq_neg_add cov htor hX hY hZ]
  module

end Curvature

end Submission.Obl.constant_curvature_sphere
