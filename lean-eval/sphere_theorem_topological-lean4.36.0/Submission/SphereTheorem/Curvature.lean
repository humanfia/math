import Submission.SphereTheorem.ScalarCommutator

open LeanEval.Geometry.SphereTheorem
open scoped Bundle ContDiff Manifold Topology
open Bundle ContDiff Set VectorField CovariantDerivative

namespace Submission.SphereTheorem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem cov_apply_mdifferentiableAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    {X Z : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hZ : CMDiff ∞ (T% Z)) :
    MDiffAt (T% (fun y => cov Z y (X y))) x := by
  have hcovZ : CMDiff ∞
      (fun y : M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) y (cov Z y)) := by
    rw [← contMDiffOn_univ]
    exact ContMDiffCovariantDerivative.contMDiff.contMDiff hZ.contMDiffOn
  exact hcovZ.contMDiffAt.mdifferentiableAt (by simp) |>.clm_bundle_apply hX

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem cov_apply_contMDiff
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    {X Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hZ : CMDiff ∞ (T% Z)) :
    CMDiff ∞ (T% (fun y => cov Z y (X y))) := by
  have hcovZ : CMDiff ∞
      (fun y : M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) y (cov Z y)) := by
    rw [← contMDiffOn_univ]
    exact ContMDiffCovariantDerivative.contMDiff.contMDiff hZ.contMDiffOn
  exact hcovZ.clm_bundle_apply hX

omit [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curv_smul_first
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    {X Y Z : Π x : M, TangentSpace I x} {f : M → ℝ} {x : M}
    (hX : MDiffAt (T% X) x) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (hf : MDiffAt f x) :
    curv cov (f • X) Y Z x = f x • curv cov X Y Z x := by
  let covY : Π y : M, TangentSpace I y := fun y => cov Z y (Y y)
  let covX : Π y : M, TangentSpace I y := fun y => cov Z y (X y)
  have hcovY : MDiffAt (T% covY) x :=
    cov_apply_mdifferentiableAt (I := I) cov (hY.mdifferentiableAt (by simp)) hZ
  have hcovX : MDiffAt (T% covX) x :=
    cov_apply_mdifferentiableAt (I := I) cov hX hZ
  have hinner : (fun y => cov Z y ((f • X) y)) = f • covX := by
    funext y
    change cov Z y (f y • X y) = f y • cov Z y (X y)
    exact map_smul (cov Z y) (f y) (X y)
  change cov covY x (f x • X x) - cov (fun y => cov Z y ((f • X) y)) x (Y x) -
      cov Z x (mlieBracket I (f • X) Y x) =
    f x • (cov covY x (X x) - cov covX x (Y x) - cov Z x (mlieBracket I X Y x))
  rw [map_smul, hinner,
    cov.isCovariantDerivativeOnUniv.leibniz hcovX hf,
    mlieBracket_smul_left hf hX]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    map_add, map_smul]
  rw [smul_sub, smul_sub]
  dsimp only [covX]
  simp only [sub_eq_add_neg, neg_add_rev, neg_smul]
  abel

omit [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curv_add_first
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    {X X' Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hX' : MDiffAt (T% X') x)
    (_hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    curv cov (X + X') Y Z x = curv cov X Y Z x + curv cov X' Y Z x := by
  let covY : Π y : M, TangentSpace I y := fun y => cov Z y (Y y)
  let covX : Π y : M, TangentSpace I y := fun y => cov Z y (X y)
  let covX' : Π y : M, TangentSpace I y := fun y => cov Z y (X' y)
  have hcovX : MDiffAt (T% covX) x := cov_apply_mdifferentiableAt (I := I) cov hX hZ
  have hcovX' : MDiffAt (T% covX') x := cov_apply_mdifferentiableAt (I := I) cov hX' hZ
  have hinner : (fun y => cov Z y ((X + X') y)) = covX + covX' := by
    funext y
    simp only [Pi.add_apply, covX, covX', ContinuousLinearMap.map_add]
  change cov covY x ((X + X') x) - cov (fun y => cov Z y ((X + X') y)) x (Y x) -
      cov Z x (mlieBracket I (X + X') Y x) =
    (cov covY x (X x) - cov covX x (Y x) - cov Z x (mlieBracket I X Y x)) +
      (cov covY x (X' x) - cov covX' x (Y x) - cov Z x (mlieBracket I X' Y x))
  rw [Pi.add_apply, map_add, hinner,
    cov.isCovariantDerivativeOnUniv.add hcovX hcovX',
    mlieBracket_add_left hX hX']
  simp only [add_apply, map_add]
  module

omit [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curv_tensorial_first
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    {Y Z : Π x : M, TangentSpace I x} {x : M}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    TensorialAt I E (fun X => curv cov X Y Z x) x where
  smul hf hX := curv_smul_first (I := I) cov hX hY hZ hf
  add hX hX' := curv_add_first (I := I) cov hX hX' hY hZ

omit [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curv_smul_second
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    {X Y Z : Π x : M, TangentSpace I x} {f : M → ℝ} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : MDiffAt (T% Y) x)
    (hZ : CMDiff ∞ (T% Z)) (hf : MDiffAt f x) :
    curv cov X (f • Y) Z x = f x • curv cov X Y Z x := by
  let covY : Π y : M, TangentSpace I y := fun y => cov Z y (Y y)
  let covX : Π y : M, TangentSpace I y := fun y => cov Z y (X y)
  have hcovY : MDiffAt (T% covY) x :=
    cov_apply_mdifferentiableAt (I := I) cov hY hZ
  have hcovX : MDiffAt (T% covX) x :=
    cov_apply_mdifferentiableAt (I := I) cov (hX.mdifferentiableAt (by simp)) hZ
  have hinner : (fun y => cov Z y ((f • Y) y)) = f • covY := by
    funext y
    change cov Z y (f y • Y y) = f y • cov Z y (Y y)
    exact map_smul (cov Z y) (f y) (Y y)
  change cov (fun y => cov Z y ((f • Y) y)) x (X x) - cov covX x (f x • Y x) -
      cov Z x (mlieBracket I X (f • Y) x) =
    f x • (cov covY x (X x) - cov covX x (Y x) - cov Z x (mlieBracket I X Y x))
  rw [hinner, cov.isCovariantDerivativeOnUniv.leibniz hcovY hf,
    map_smul, mlieBracket_smul_right hf hY]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    map_add, map_smul]
  rw [smul_sub, smul_sub]
  dsimp only [covY]
  simp only [sub_eq_add_neg, neg_add_rev]
  abel

omit [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curv_add_second
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    {X Y Y' Z : Π x : M, TangentSpace I x} {x : M}
    (_hX : CMDiff ∞ (T% X)) (hY : MDiffAt (T% Y) x)
    (hY' : MDiffAt (T% Y') x) (hZ : CMDiff ∞ (T% Z)) :
    curv cov X (Y + Y') Z x = curv cov X Y Z x + curv cov X Y' Z x := by
  let covY : Π y : M, TangentSpace I y := fun y => cov Z y (Y y)
  let covY' : Π y : M, TangentSpace I y := fun y => cov Z y (Y' y)
  let covX : Π y : M, TangentSpace I y := fun y => cov Z y (X y)
  have hcovY : MDiffAt (T% covY) x := cov_apply_mdifferentiableAt (I := I) cov hY hZ
  have hcovY' : MDiffAt (T% covY') x := cov_apply_mdifferentiableAt (I := I) cov hY' hZ
  have hinner : (fun y => cov Z y ((Y + Y') y)) = covY + covY' := by
    funext y
    simp only [Pi.add_apply, covY, covY', map_add]
  change cov (fun y => cov Z y ((Y + Y') y)) x (X x) - cov covX x ((Y + Y') x) -
      cov Z x (mlieBracket I X (Y + Y') x) =
    (cov covY x (X x) - cov covX x (Y x) - cov Z x (mlieBracket I X Y x)) +
      (cov covY' x (X x) - cov covX x (Y' x) - cov Z x (mlieBracket I X Y' x))
  rw [hinner, cov.isCovariantDerivativeOnUniv.add hcovY hcovY',
    Pi.add_apply, map_add, mlieBracket_add_right hY hY']
  simp only [add_apply, map_add]
  module

omit [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curv_tensorial_second
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    {X Z : Π x : M, TangentSpace I x} {x : M}
    (hX : CMDiff ∞ (T% X)) (hZ : CMDiff ∞ (T% Z)) :
    TensorialAt I E (fun Y => curv cov X Y Z x) x where
  smul hf hY := curv_smul_second (I := I) cov hX hY hZ hf
  add hY hY' := curv_add_second (I := I) cov hX hY hY' hZ

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curv_swap
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    {X Y Z : Π x : M, TangentSpace I x} (x : M) :
    curv cov X Y Z x = -curv cov Y X Z x := by
  change
    cov (fun y => cov Z y (Y y)) x (X x) -
      cov (fun y => cov Z y (X y)) x (Y x) - cov Z x (mlieBracket I X Y x) =
    -(cov (fun y => cov Z y (X y)) x (Y x) -
      cov (fun y => cov Z y (Y y)) x (X x) - cov Z x (mlieBracket I Y X x))
  rw [show mlieBracket I X Y x = -mlieBracket I Y X x by
    exact congrFun (mlieBracket_swap (I := I) (V := X) (W := Y)) x, map_neg]
  module

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curv_add_third
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    {X Y Z Z' : Π x : M, TangentSpace I x} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (hZ' : CMDiff ∞ (T% Z')) :
    curv cov X Y (Z + Z') x = curv cov X Y Z x + curv cov X Y Z' x := by
  have hinnerY : (fun y => cov (Z + Z') y (Y y)) =
      (fun y => cov Z y (Y y)) + fun y => cov Z' y (Y y) := by
    funext y
    rw [cov.isCovariantDerivativeOnUniv.add
      (hZ.mdifferentiableAt (by simp)) (hZ'.mdifferentiableAt (by simp))]
    rfl
  have hinnerX : (fun y => cov (Z + Z') y (X y)) =
      (fun y => cov Z y (X y)) + fun y => cov Z' y (X y) := by
    funext y
    rw [cov.isCovariantDerivativeOnUniv.add
      (hZ.mdifferentiableAt (by simp)) (hZ'.mdifferentiableAt (by simp))]
    rfl
  change
    cov (fun y => cov (Z + Z') y (Y y)) x (X x) -
      cov (fun y => cov (Z + Z') y (X y)) x (Y x) -
      cov (Z + Z') x (mlieBracket I X Y x) =
    (cov (fun y => cov Z y (Y y)) x (X x) -
      cov (fun y => cov Z y (X y)) x (Y x) - cov Z x (mlieBracket I X Y x)) +
    (cov (fun y => cov Z' y (Y y)) x (X x) -
      cov (fun y => cov Z' y (X y)) x (Y x) - cov Z' x (mlieBracket I X Y x))
  rw [hinnerY, hinnerX,
    cov.isCovariantDerivativeOnUniv.add
      (cov_apply_mdifferentiableAt (I := I) cov
        (hY.mdifferentiableAt (by simp)) hZ)
      (cov_apply_mdifferentiableAt (I := I) cov
        (hY.mdifferentiableAt (by simp)) hZ'),
    cov.isCovariantDerivativeOnUniv.add
      (cov_apply_mdifferentiableAt (I := I) cov
        (hX.mdifferentiableAt (by simp)) hZ)
      (cov_apply_mdifferentiableAt (I := I) cov
        (hX.mdifferentiableAt (by simp)) hZ'),
    cov.isCovariantDerivativeOnUniv.add
      (hZ.mdifferentiableAt (by simp)) (hZ'.mdifferentiableAt (by simp))]
  simp only [add_apply]
  module

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curv_smul_const_third
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    {X Y Z : Π x : M, TangentSpace I x} {c : ℝ} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) :
    curv cov X Y (c • Z) x = c • curv cov X Y Z x := by
  have hinnerY : (fun y => cov (c • Z) y (Y y)) =
      c • fun y => cov Z y (Y y) := by
    funext y
    rw [cov.isCovariantDerivativeOnUniv.smul_const c (hZ.mdifferentiableAt (by simp))]
    rfl
  have hinnerX : (fun y => cov (c • Z) y (X y)) =
      c • fun y => cov Z y (X y) := by
    funext y
    rw [cov.isCovariantDerivativeOnUniv.smul_const c (hZ.mdifferentiableAt (by simp))]
    rfl
  change
    cov (fun y => cov (c • Z) y (Y y)) x (X x) -
      cov (fun y => cov (c • Z) y (X y)) x (Y x) -
      cov (c • Z) x (mlieBracket I X Y x) =
    c • (cov (fun y => cov Z y (Y y)) x (X x) -
      cov (fun y => cov Z y (X y)) x (Y x) - cov Z x (mlieBracket I X Y x))
  rw [hinnerY, hinnerX,
    cov.isCovariantDerivativeOnUniv.smul_const c
      (cov_apply_mdifferentiableAt (I := I) cov
        (hY.mdifferentiableAt (by simp)) hZ),
    cov.isCovariantDerivativeOnUniv.smul_const c
      (cov_apply_mdifferentiableAt (I := I) cov
        (hX.mdifferentiableAt (by simp)) hZ),
    cov.isCovariantDerivativeOnUniv.smul_const c (hZ.mdifferentiableAt (by simp))]
  simp only [smul_apply]
  module

omit [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curv_bianchi
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) :
    curv cov X Y Z x + curv cov Y Z X x + curv cov Z X Y x = 0 := by
  letI : IsManifold I (minSmoothness ℝ 3) M :=
    IsManifold.of_le (n := ∞) (m := minSmoothness ℝ 3) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)
  letI : IsManifold I ((↑(2 : ℕ∞) : ℕ∞ω) + 1) M :=
    IsManifold.of_le (n := (∞ : ℕ∞ω)) (by
      norm_num <;> exact ENat.LEInfty.out)
  have hfree {A B : Π x : M, TangentSpace I x}
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (y : M) :
      cov B y (A y) - cov A y (B y) = mlieBracket I A B y :=
    (cov.torsion_eq_zero_iff.mp htor)
      (hA.mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp))
  have hXY : MDiffAt (T% (mlieBracket I X Y)) x :=
    (ContMDiffAt.mlieBracket_vectorField (n := (2 : ℕ∞)) (m := (1 : ℕ∞))
      (hX.contMDiffAt.of_le
        (show (↑(2 : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) from ENat.LEInfty.out))
      (hY.contMDiffAt.of_le
        (show (↑(2 : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) from ENat.LEInfty.out))
      (by norm_num [minSmoothness_of_isRCLikeNormedField])).mdifferentiableAt one_ne_zero
  have hYZ : MDiffAt (T% (mlieBracket I Y Z)) x :=
    (ContMDiffAt.mlieBracket_vectorField (n := (2 : ℕ∞)) (m := (1 : ℕ∞))
      (hY.contMDiffAt.of_le
        (show (↑(2 : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) from ENat.LEInfty.out))
      (hZ.contMDiffAt.of_le
        (show (↑(2 : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) from ENat.LEInfty.out))
      (by norm_num [minSmoothness_of_isRCLikeNormedField])).mdifferentiableAt one_ne_zero
  have hZX : MDiffAt (T% (mlieBracket I Z X)) x :=
    (ContMDiffAt.mlieBracket_vectorField (n := (2 : ℕ∞)) (m := (1 : ℕ∞))
      (hZ.contMDiffAt.of_le
        (show (↑(2 : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) from ENat.LEInfty.out))
      (hX.contMDiffAt.of_le
        (show (↑(2 : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) from ENat.LEInfty.out))
      (by norm_num [minSmoothness_of_isRCLikeNormedField])).mdifferentiableAt one_ne_zero
  have hXY_free := hfree hX hY
  have hYZ_free := hfree hY hZ
  have hZX_free := hfree hZ hX
  have hX_YZ_free := (cov.torsion_eq_zero_iff.mp htor)
    (hX.mdifferentiableAt (by simp)) hYZ
  have hY_ZX_free := (cov.torsion_eq_zero_iff.mp htor)
    (hY.mdifferentiableAt (by simp)) hZX
  have hZ_XY_free := (cov.torsion_eq_zero_iff.mp htor)
    (hZ.mdifferentiableAt (by simp)) hXY
  change
    (cov (fun y => cov Z y (Y y)) x (X x) -
      cov (fun y => cov Z y (X y)) x (Y x) - cov Z x (mlieBracket I X Y x)) +
    (cov (fun y => cov X y (Z y)) x (Y x) -
      cov (fun y => cov X y (Y y)) x (Z x) - cov X x (mlieBracket I Y Z x)) +
    (cov (fun y => cov Y y (X y)) x (Z x) -
      cov (fun y => cov Y y (Z y)) x (X x) - cov Y x (mlieBracket I Z X x)) = 0
  rw [show (fun y => cov Z y (Y y)) =
      fun y => cov Y y (Z y) + mlieBracket I Y Z y by
        funext y
        rw [← hYZ_free y]
        module,
    show (fun y => cov X y (Z y)) =
      fun y => cov Z y (X y) + mlieBracket I Z X y by
        funext y
        rw [← hZX_free y]
        module,
    show (fun y => cov Y y (X y)) =
      fun y => cov X y (Y y) + mlieBracket I X Y y by
        funext y
        rw [← hXY_free y]
        module]
  have hcovYZ :
      cov (fun y => cov Y y (Z y) + mlieBracket I Y Z y) x (X x) =
        cov (fun y => cov Y y (Z y)) x (X x) +
          cov (mlieBracket I Y Z) x (X x) := by
    change cov ((fun y => cov Y y (Z y)) + mlieBracket I Y Z) x (X x) = _
    rw [cov.isCovariantDerivativeOnUniv.add
      (cov_apply_mdifferentiableAt (I := I) cov
        (hZ.mdifferentiableAt (by simp)) hY)
      hYZ]
    simp only [add_apply]
  have hcovZX :
      cov (fun y => cov Z y (X y) + mlieBracket I Z X y) x (Y x) =
        cov (fun y => cov Z y (X y)) x (Y x) +
          cov (mlieBracket I Z X) x (Y x) := by
    change cov ((fun y => cov Z y (X y)) + mlieBracket I Z X) x (Y x) = _
    rw [cov.isCovariantDerivativeOnUniv.add
      (cov_apply_mdifferentiableAt (I := I) cov
        (hX.mdifferentiableAt (by simp)) hZ)
      hZX]
    simp only [add_apply]
  have hcovXY :
      cov (fun y => cov X y (Y y) + mlieBracket I X Y y) x (Z x) =
        cov (fun y => cov X y (Y y)) x (Z x) +
          cov (mlieBracket I X Y) x (Z x) := by
    change cov ((fun y => cov X y (Y y)) + mlieBracket I X Y) x (Z x) = _
    rw [cov.isCovariantDerivativeOnUniv.add
      (cov_apply_mdifferentiableAt (I := I) cov
        (hY.mdifferentiableAt (by simp)) hX)
      hXY]
    simp only [add_apply]
  rw [hcovYZ, hcovZX, hcovXY]
  rw [show
      (cov (fun y => cov Y y (Z y)) x (X x) + cov (mlieBracket I Y Z) x (X x) -
          cov (fun y => cov Z y (X y)) x (Y x) - cov Z x (mlieBracket I X Y x)) +
        (cov (fun y => cov Z y (X y)) x (Y x) + cov (mlieBracket I Z X) x (Y x) -
          cov (fun y => cov X y (Y y)) x (Z x) - cov X x (mlieBracket I Y Z x)) +
        (cov (fun y => cov X y (Y y)) x (Z x) + cov (mlieBracket I X Y) x (Z x) -
          cov (fun y => cov Y y (Z y)) x (X x) - cov Y x (mlieBracket I Z X x)) =
      (cov (mlieBracket I Y Z) x (X x) - cov X x (mlieBracket I Y Z x)) +
        (cov (mlieBracket I Z X) x (Y x) - cov Y x (mlieBracket I Z X x)) +
        (cov (mlieBracket I X Y) x (Z x) - cov Z x (mlieBracket I X Y x)) by
      module]
  rw [hX_YZ_free, hY_ZX_free, hZ_XY_free]
  have hjacobi := leibniz_identity_mlieBracket_apply
    (I := I) (x := x) (U := X) (V := Y) (W := Z)
    (hX.contMDiffAt.of_le
      (show minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact ENat.LEInfty.out))
    (hY.contMDiffAt.of_le
      (show minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact ENat.LEInfty.out))
    (hZ.contMDiffAt.of_le
      (show minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact ENat.LEInfty.out))
  have hswapFirst : mlieBracket I (mlieBracket I X Y) Z x =
      -mlieBracket I Z (mlieBracket I X Y) x := by
    exact congrFun (mlieBracket_swap (I := I)
      (V := mlieBracket I X Y) (W := Z)) x
  have hswapSecond : mlieBracket I Y (mlieBracket I X Z) x =
      -mlieBracket I Y (mlieBracket I Z X) x := by
    rw [mlieBracket_swap (I := I) (V := X) (W := Z)]
    have hneg : -(mlieBracket I Z X) = (-1 : ℝ) • mlieBracket I Z X := by
      ext y
      simp
    rw [hneg, mlieBracket_const_smul_right hZX]
    simp
  rw [hswapFirst, hswapSecond] at hjacobi
  rw [hjacobi]
  module

omit [FiniteDimensional ℝ E] in
theorem curv_inner_skew
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {X Y Z W : Π x : M, TangentSpace I x} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (hW : CMDiff ∞ (T% W)) :
    inner ℝ (curv cov X Y Z x) (W x) =
      -inner ℝ (Z x) (curv cov X Y W x) := by
  let covYZ : Π y : M, TangentSpace I y := fun y => cov Z y (Y y)
  let covYW : Π y : M, TangentSpace I y := fun y => cov W y (Y y)
  let covXZ : Π y : M, TangentSpace I y := fun y => cov Z y (X y)
  let covXW : Π y : M, TangentSpace I y := fun y => cov W y (X y)
  have hcovYZ : CMDiff ∞ (T% covYZ) := cov_apply_contMDiff (I := I) cov hY hZ
  have hcovYW : CMDiff ∞ (T% covYW) := cov_apply_contMDiff (I := I) cov hY hW
  have hcovXZ : CMDiff ∞ (T% covXZ) := cov_apply_contMDiff (I := I) cov hX hZ
  have hcovXW : CMDiff ∞ (T% covXW) := cov_apply_contMDiff (I := I) cov hX hW
  have smoothInner {A B : Π y : M, TangentSpace I y}
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      CMDiff ∞ (fun y => inner ℝ (A y) (B y)) := by
    apply ContMDiff.inner_bundle (IB := I) (F := E)
      (E := fun y : M => TangentSpace I y) (b := id)
    · exact hA
    · exact hB
  let metricZW : M → ℝ := fun y => inner ℝ (Z y) (W y)
  have hmetricZW : CMDiff 2 metricZW :=
    (smoothInner hZ hW).of_le (by exact ENat.LEInfty.out)
  let derivativeY : M → ℝ := fun y => mvfderiv I metricZW y (Y y)
  let derivativeX : M → ℝ := fun y => mvfderiv I metricZW y (X y)
  have hderivativeY : derivativeY = fun y =>
      inner ℝ (covYZ y) (W y) + inner ℝ (Z y) (covYW y) := by
    funext y
    exact hmet Z W hZ hW y (Y y)
  have hderivativeX : derivativeX = fun y =>
      inner ℝ (covXZ y) (W y) + inner ℝ (Z y) (covXW y) := by
    funext y
    exact hmet Z W hZ hW y (X y)
  have hcomm := mvfderiv_apply_mlieBracket (I := I) hmetricZW hX hY (x := x)
  change mvfderiv I metricZW x (mlieBracket I X Y x) =
    mvfderiv I derivativeY x (X x) - mvfderiv I derivativeX x (Y x) at hcomm
  rw [hderivativeY, hderivativeX] at hcomm
  have hYZ_W : MDiffAt (fun y => inner ℝ (covYZ y) (W y)) x :=
    (smoothInner hcovYZ hW).mdifferentiableAt (by simp)
  have hZ_YW : MDiffAt (fun y => inner ℝ (Z y) (covYW y)) x :=
    (smoothInner hZ hcovYW).mdifferentiableAt (by simp)
  have hXZ_W : MDiffAt (fun y => inner ℝ (covXZ y) (W y)) x :=
    (smoothInner hcovXZ hW).mdifferentiableAt (by simp)
  have hZ_XW : MDiffAt (fun y => inner ℝ (Z y) (covXW y)) x :=
    (smoothInner hZ hcovXW).mdifferentiableAt (by simp)
  have hsumY : mvfderiv I
      (fun y => inner ℝ (covYZ y) (W y) + inner ℝ (Z y) (covYW y)) x =
      mvfderiv I (fun y => inner ℝ (covYZ y) (W y)) x +
        mvfderiv I (fun y => inner ℝ (Z y) (covYW y)) x := by
    change mvfderiv I
      ((fun y => inner ℝ (covYZ y) (W y)) + fun y => inner ℝ (Z y) (covYW y)) x = _
    rw [mvfderiv_add hYZ_W hZ_YW]
  have hsumX : mvfderiv I
      (fun y => inner ℝ (covXZ y) (W y) + inner ℝ (Z y) (covXW y)) x =
      mvfderiv I (fun y => inner ℝ (covXZ y) (W y)) x +
        mvfderiv I (fun y => inner ℝ (Z y) (covXW y)) x := by
    change mvfderiv I
      ((fun y => inner ℝ (covXZ y) (W y)) + fun y => inner ℝ (Z y) (covXW y)) x = _
    rw [mvfderiv_add hXZ_W hZ_XW]
  rw [hsumY, hsumX] at hcomm
  simp only [add_apply] at hcomm
  rw [hmet Z W hZ hW x (mlieBracket I X Y x),
    hmet covYZ W hcovYZ hW x (X x),
    hmet Z covYW hZ hcovYW x (X x),
    hmet covXZ W hcovXZ hW x (Y x),
    hmet Z covXW hZ hcovXW x (Y x)] at hcomm
  change
    inner ℝ
      (cov covYZ x (X x) - cov covXZ x (Y x) - cov Z x (mlieBracket I X Y x))
      (W x) =
    -inner ℝ (Z x)
      (cov covYW x (X x) - cov covXW x (Y x) - cov W x (mlieBracket I X Y x))
  simp only [inner_sub_left, inner_sub_right]
  dsimp only [covYZ, covYW, covXZ, covXW] at hcomm ⊢
  linear_combination -hcomm

omit [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curv_eq_of_third_eq
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    {X Y Z Z' : Π x : M, TangentSpace I x} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (hZ' : CMDiff ∞ (T% Z'))
    (hZZ' : Z x = Z' x) :
    curv cov X Y Z x = curv cov X Y Z' x := by
  have hsecond := (curv_tensorial_second (I := I) cov hY hX).pointwise
    (hZ.mdifferentiableAt (by simp)) (hZ'.mdifferentiableAt (by simp)) hZZ'
  have hfirst := (curv_tensorial_first (I := I) cov hX hY).pointwise
    (hZ.mdifferentiableAt (by simp)) (hZ'.mdifferentiableAt (by simp)) hZZ'
  have hleft := curv_bianchi (I := I) cov htor hX hY hZ (x := x)
  have hright := curv_bianchi (I := I) cov htor hX hY hZ' (x := x)
  rw [hsecond, hfirst] at hleft
  apply add_right_cancel (b := curv cov Y Z' X x)
  apply add_right_cancel (b := curv cov Z' X Y x)
  exact hleft.trans hright.symm

noncomputable def smoothVectorFieldExtension
    [T2Space M] [SigmaCompactSpace M]
    (x : M) (v : TangentSpace I x) : Π y : M, TangentSpace I y :=
  Classical.choose (exists_smooth_vectorField_extension (I := I) x v)

omit [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem smoothVectorFieldExtension_contMDiff
    [T2Space M] [SigmaCompactSpace M]
    (x : M) (v : TangentSpace I x) :
    CMDiff ∞ (T% (smoothVectorFieldExtension (I := I) x v)) :=
  (Classical.choose_spec (exists_smooth_vectorField_extension (I := I) x v)).1

omit [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem smoothVectorFieldExtension_apply
    [T2Space M] [SigmaCompactSpace M]
    (x : M) (v : TangentSpace I x) :
    smoothVectorFieldExtension (I := I) x v x = v :=
  (Classical.choose_spec (exists_smooth_vectorField_extension (I := I) x v)).2

noncomputable def curvatureAtValue
    [T2Space M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (x : M) (u v w : TangentSpace I x) : TangentSpace I x :=
  curv cov (smoothVectorFieldExtension (I := I) x u)
    (smoothVectorFieldExtension (I := I) x v)
    (smoothVectorFieldExtension (I := I) x w) x

omit [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curvatureAtValue_add_first
    [T2Space M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (x : M) (u u' v w : TangentSpace I x) :
    curvatureAtValue (I := I) cov x (u + u') v w =
      curvatureAtValue (I := I) cov x u v w +
        curvatureAtValue (I := I) cov x u' v w := by
  let U := smoothVectorFieldExtension (I := I) x u
  let U' := smoothVectorFieldExtension (I := I) x u'
  let Uadd := smoothVectorFieldExtension (I := I) x (u + u')
  let V := smoothVectorFieldExtension (I := I) x v
  let W := smoothVectorFieldExtension (I := I) x w
  have hU := smoothVectorFieldExtension_contMDiff (I := I) x u
  have hU' := smoothVectorFieldExtension_contMDiff (I := I) x u'
  have hUadd := smoothVectorFieldExtension_contMDiff (I := I) x (u + u')
  have hV := smoothVectorFieldExtension_contMDiff (I := I) x v
  have hW := smoothVectorFieldExtension_contMDiff (I := I) x w
  change curv cov Uadd V W x = curv cov U V W x + curv cov U' V W x
  calc
    curv cov Uadd V W x = curv cov (U + U') V W x :=
      (curv_tensorial_first (I := I) cov hV hW).pointwise
        (hUadd.mdifferentiableAt (by simp))
        ((hU.add_section hU').mdifferentiableAt (by simp)) (by
          simp only [Uadd, U, U', Pi.add_apply, smoothVectorFieldExtension_apply])
    _ = _ := curv_add_first (I := I) cov
      (hU.mdifferentiableAt (by simp)) (hU'.mdifferentiableAt (by simp)) hV hW

omit [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curvatureAtValue_smul_first
    [T2Space M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (x : M) (c : ℝ) (u v w : TangentSpace I x) :
    curvatureAtValue (I := I) cov x (c • u) v w =
      c • curvatureAtValue (I := I) cov x u v w := by
  let U := smoothVectorFieldExtension (I := I) x u
  let Uc := smoothVectorFieldExtension (I := I) x (c • u)
  let V := smoothVectorFieldExtension (I := I) x v
  let W := smoothVectorFieldExtension (I := I) x w
  have hU := smoothVectorFieldExtension_contMDiff (I := I) x u
  have hUc := smoothVectorFieldExtension_contMDiff (I := I) x (c • u)
  have hV := smoothVectorFieldExtension_contMDiff (I := I) x v
  have hW := smoothVectorFieldExtension_contMDiff (I := I) x w
  change curv cov Uc V W x = c • curv cov U V W x
  calc
    curv cov Uc V W x = curv cov ((fun _ : M => c) • U) V W x :=
      (curv_tensorial_first (I := I) cov hV hW).pointwise
        (hUc.mdifferentiableAt (by simp))
        ((contMDiff_const.smul_section hU).mdifferentiableAt (by simp)) (by
          change smoothVectorFieldExtension (I := I) x (c • u) x =
            c • smoothVectorFieldExtension (I := I) x u x
          rw [smoothVectorFieldExtension_apply, smoothVectorFieldExtension_apply])
    _ = _ := curv_smul_first (I := I) cov
      (hU.mdifferentiableAt (by simp)) hV hW mdifferentiableAt_const

omit [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curvatureAtValue_add_second
    [T2Space M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (x : M) (u v v' w : TangentSpace I x) :
    curvatureAtValue (I := I) cov x u (v + v') w =
      curvatureAtValue (I := I) cov x u v w +
        curvatureAtValue (I := I) cov x u v' w := by
  let U := smoothVectorFieldExtension (I := I) x u
  let V := smoothVectorFieldExtension (I := I) x v
  let V' := smoothVectorFieldExtension (I := I) x v'
  let Vadd := smoothVectorFieldExtension (I := I) x (v + v')
  let W := smoothVectorFieldExtension (I := I) x w
  have hU := smoothVectorFieldExtension_contMDiff (I := I) x u
  have hV := smoothVectorFieldExtension_contMDiff (I := I) x v
  have hV' := smoothVectorFieldExtension_contMDiff (I := I) x v'
  have hVadd := smoothVectorFieldExtension_contMDiff (I := I) x (v + v')
  have hW := smoothVectorFieldExtension_contMDiff (I := I) x w
  change curv cov U Vadd W x = curv cov U V W x + curv cov U V' W x
  calc
    curv cov U Vadd W x = curv cov U (V + V') W x :=
      (curv_tensorial_second (I := I) cov hU hW).pointwise
        (hVadd.mdifferentiableAt (by simp))
        ((hV.add_section hV').mdifferentiableAt (by simp)) (by
          simp only [Vadd, V, V', Pi.add_apply, smoothVectorFieldExtension_apply])
    _ = _ := curv_add_second (I := I) cov hU
      (hV.mdifferentiableAt (by simp)) (hV'.mdifferentiableAt (by simp)) hW

omit [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curvatureAtValue_smul_second
    [T2Space M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (x : M) (c : ℝ) (u v w : TangentSpace I x) :
    curvatureAtValue (I := I) cov x u (c • v) w =
      c • curvatureAtValue (I := I) cov x u v w := by
  let U := smoothVectorFieldExtension (I := I) x u
  let V := smoothVectorFieldExtension (I := I) x v
  let Vc := smoothVectorFieldExtension (I := I) x (c • v)
  let W := smoothVectorFieldExtension (I := I) x w
  have hU := smoothVectorFieldExtension_contMDiff (I := I) x u
  have hV := smoothVectorFieldExtension_contMDiff (I := I) x v
  have hVc := smoothVectorFieldExtension_contMDiff (I := I) x (c • v)
  have hW := smoothVectorFieldExtension_contMDiff (I := I) x w
  change curv cov U Vc W x = c • curv cov U V W x
  calc
    curv cov U Vc W x = curv cov U ((fun _ : M => c) • V) W x :=
      (curv_tensorial_second (I := I) cov hU hW).pointwise
        (hVc.mdifferentiableAt (by simp))
        ((contMDiff_const.smul_section hV).mdifferentiableAt (by simp)) (by
          change smoothVectorFieldExtension (I := I) x (c • v) x =
            c • smoothVectorFieldExtension (I := I) x v x
          rw [smoothVectorFieldExtension_apply, smoothVectorFieldExtension_apply])
    _ = _ := curv_smul_second (I := I) cov hU
      (hV.mdifferentiableAt (by simp)) hW mdifferentiableAt_const

omit [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curvatureAtValue_add_third
    [T2Space M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (x : M) (u v w w' : TangentSpace I x) :
    curvatureAtValue (I := I) cov x u v (w + w') =
      curvatureAtValue (I := I) cov x u v w +
        curvatureAtValue (I := I) cov x u v w' := by
  let U := smoothVectorFieldExtension (I := I) x u
  let V := smoothVectorFieldExtension (I := I) x v
  let W := smoothVectorFieldExtension (I := I) x w
  let W' := smoothVectorFieldExtension (I := I) x w'
  let Wadd := smoothVectorFieldExtension (I := I) x (w + w')
  have hU := smoothVectorFieldExtension_contMDiff (I := I) x u
  have hV := smoothVectorFieldExtension_contMDiff (I := I) x v
  have hW := smoothVectorFieldExtension_contMDiff (I := I) x w
  have hW' := smoothVectorFieldExtension_contMDiff (I := I) x w'
  have hWadd := smoothVectorFieldExtension_contMDiff (I := I) x (w + w')
  change curv cov U V Wadd x = curv cov U V W x + curv cov U V W' x
  calc
    curv cov U V Wadd x = curv cov U V (W + W') x :=
      curv_eq_of_third_eq (I := I) cov htor hU hV hWadd (hW.add_section hW') (by
        simp only [Wadd, W, W', Pi.add_apply, smoothVectorFieldExtension_apply])
    _ = _ := curv_add_third (I := I) cov hU hV hW hW'

omit [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curvatureAtValue_smul_third
    [T2Space M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (x : M) (c : ℝ) (u v w : TangentSpace I x) :
    curvatureAtValue (I := I) cov x u v (c • w) =
      c • curvatureAtValue (I := I) cov x u v w := by
  let U := smoothVectorFieldExtension (I := I) x u
  let V := smoothVectorFieldExtension (I := I) x v
  let W := smoothVectorFieldExtension (I := I) x w
  let Wc := smoothVectorFieldExtension (I := I) x (c • w)
  have hU := smoothVectorFieldExtension_contMDiff (I := I) x u
  have hV := smoothVectorFieldExtension_contMDiff (I := I) x v
  have hW := smoothVectorFieldExtension_contMDiff (I := I) x w
  have hWc := smoothVectorFieldExtension_contMDiff (I := I) x (c • w)
  change curv cov U V Wc x = c • curv cov U V W x
  calc
    curv cov U V Wc x = curv cov U V (c • W) x :=
      curv_eq_of_third_eq (I := I) cov htor hU hV hWc
        (contMDiff_const.smul_section hW) (by
          simp only [Wc, W, Pi.smul_apply, smoothVectorFieldExtension_apply])
    _ = _ := curv_smul_const_third (I := I) cov hU hV hW

noncomputable def curvatureAt
    [T2Space M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun u := {
    toFun := fun v => {
      toFun := curvatureAtValue (I := I) cov x u v
      map_add' := curvatureAtValue_add_third (I := I) cov htor x u v
      map_smul' := fun c => curvatureAtValue_smul_third (I := I) cov htor x c u v }
    map_add' := fun v v' => LinearMap.ext fun w =>
      curvatureAtValue_add_second (I := I) cov x u v v' w
    map_smul' := fun c v => LinearMap.ext fun w =>
      curvatureAtValue_smul_second (I := I) cov x c u v w }
  map_add' := fun u u' => LinearMap.ext fun v => LinearMap.ext fun w =>
    curvatureAtValue_add_first (I := I) cov x u u' v w
  map_smul' := fun c u => LinearMap.ext fun v => LinearMap.ext fun w =>
    curvatureAtValue_smul_first (I := I) cov x c u v w

omit [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
@[simp]
theorem curvatureAt_apply
    [T2Space M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (x : M) (u v w : TangentSpace I x) :
    curvatureAt (I := I) cov htor x u v w = curvatureAtValue (I := I) cov x u v w :=
  rfl

omit [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curvatureAt_swap
    [T2Space M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (x : M) (u v w : TangentSpace I x) :
    curvatureAt (I := I) cov htor x u v w =
      -curvatureAt (I := I) cov htor x v u w := by
  simp only [curvatureAt_apply, curvatureAtValue]
  exact curv_swap (I := I) cov x

omit [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curvatureAt_bianchi
    [T2Space M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (x : M) (u v w : TangentSpace I x) :
    curvatureAt (I := I) cov htor x u v w +
      curvatureAt (I := I) cov htor x v w u +
      curvatureAt (I := I) cov htor x w u v = 0 := by
  simp only [curvatureAt_apply, curvatureAtValue]
  exact curv_bianchi (I := I) cov htor
    (smoothVectorFieldExtension_contMDiff (I := I) x u)
    (smoothVectorFieldExtension_contMDiff (I := I) x v)
    (smoothVectorFieldExtension_contMDiff (I := I) x w)

theorem curvatureAt_inner_skew
    [T2Space M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) (u v w z : TangentSpace I x) :
    inner ℝ (curvatureAt (I := I) cov htor x u v w) z =
      -inner ℝ w (curvatureAt (I := I) cov htor x u v z) := by
  simp only [curvatureAt_apply, curvatureAtValue]
  simpa only [smoothVectorFieldExtension_apply] using
    curv_inner_skew (I := I) cov hmet
      (smoothVectorFieldExtension_contMDiff (I := I) x u)
      (smoothVectorFieldExtension_contMDiff (I := I) x v)
      (smoothVectorFieldExtension_contMDiff (I := I) x w)
      (smoothVectorFieldExtension_contMDiff (I := I) x z) (x := x)

theorem curvatureAt_pair_symm
    [T2Space M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) (u v w z : TangentSpace I x) :
    inner ℝ (curvatureAt (I := I) cov htor x u v w) z =
      inner ℝ (curvatureAt (I := I) cov htor x w z u) v := by
  let T : TangentSpace I x → TangentSpace I x → TangentSpace I x →
      TangentSpace I x → ℝ :=
    fun a b c d => inner ℝ (curvatureAt (I := I) cov htor x a b c) d
  have hinput (a b c d : TangentSpace I x) : T b a c d = -T a b c d := by
    dsimp only [T]
    rw [curvatureAt_swap (I := I) cov htor]
    simp only [inner_neg_left]
  have houtput (a b c d : TangentSpace I x) : T a b d c = -T a b c d := by
    dsimp only [T]
    rw [curvatureAt_inner_skew (I := I) cov htor hmet]
    rw [real_inner_comm d]
  have hcyclic (a b c d : TangentSpace I x) :
      T a b c d + T b c a d + T c a b d = 0 := by
    have h := congrArg (fun q : TangentSpace I x => inner ℝ q d)
      (curvatureAt_bianchi (I := I) cov htor x a b c)
    simpa only [T, inner_add_left, inner_zero_left] using h
  have h₁ := hcyclic u v w z
  have h₂ := hcyclic u v z w
  rw [houtput u v w z] at h₂
  have h₃ := hcyclic v w z u
  rw [houtput v w u z, houtput w z u v, hinput v z w u,
    houtput v z u w] at h₃
  simp only [neg_neg] at h₃
  have h₄ := hcyclic w u z v
  rw [houtput w u v z, hinput z u w v, houtput z u v w,
    hinput w z u v] at h₄
  simp only [neg_neg] at h₄
  change T u v w z = T w z u v
  linear_combination (1 / 2 : ℝ) * h₁ - (1 / 2 : ℝ) * h₂ +
    (1 / 2 : ℝ) * h₃ + (1 / 2 : ℝ) * h₄

omit [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curv_eq_curvatureAt
    [T2Space M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (x : M) :
    curv cov X Y Z x = curvatureAt (I := I) cov htor x (X x) (Y x) (Z x) := by
  let SX := smoothVectorFieldExtension (I := I) x (X x)
  let SY := smoothVectorFieldExtension (I := I) x (Y x)
  let SZ := smoothVectorFieldExtension (I := I) x (Z x)
  have hSX := smoothVectorFieldExtension_contMDiff (I := I) x (X x)
  have hSY := smoothVectorFieldExtension_contMDiff (I := I) x (Y x)
  have hSZ := smoothVectorFieldExtension_contMDiff (I := I) x (Z x)
  change curv cov X Y Z x = curv cov SX SY SZ x
  calc
    curv cov X Y Z x = curv cov SX Y Z x :=
      (curv_tensorial_first (I := I) cov hY hZ).pointwise
        (hX.mdifferentiableAt (by simp)) (hSX.mdifferentiableAt (by simp)) (by
          simp only [SX, smoothVectorFieldExtension_apply])
    _ = curv cov SX SY Z x :=
      (curv_tensorial_second (I := I) cov hSX hZ).pointwise
        (hY.mdifferentiableAt (by simp)) (hSY.mdifferentiableAt (by simp)) (by
          simp only [SY, smoothVectorFieldExtension_apply])
    _ = curv cov SX SY SZ x :=
      curv_eq_of_third_eq (I := I) cov htor hSX hSY hZ hSZ (by
        simp only [SZ, smoothVectorFieldExtension_apply])

theorem cov_coordinateFields_eventuallyEq
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (htor : cov.torsion = 0)
    (hmet : IsMetricCompatible cov)
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (v w : E) :
    (fun y => cov (smoothChartCoordinateField (I := I) p x hx w) y
      (smoothChartCoordinateField (I := I) p x hx v y)) =ᶠ[𝓝 x]
      (fun y => Submission.GeodesicODE.modelToTangent I p y
        (Submission.GeodesicODE.christoffel I M p (extChartAt I p y) v w)) := by
  let V := smoothChartCoordinateField (I := I) p x hx v
  let W := smoothChartCoordinateField (I := I) p x hx w
  let modelV : (y : M) → TangentSpace I y := fun y =>
    Submission.GeodesicODE.modelToTangent I p y v
  let modelW : (y : M) → TangentSpace I y := fun y =>
    Submission.GeodesicODE.modelToTangent I p y w
  have hVevent : V =ᶠ[𝓝 x] modelV :=
    smoothChartCoordinateField_eventuallyEq (I := I) p x hx v
  have hWevent : W =ᶠ[𝓝 x] modelW :=
    smoothChartCoordinateField_eventuallyEq (I := I) p x hx w
  obtain ⟨sV, hsV, hsVopen, hxsV⟩ := mem_nhds_iff.mp hVevent
  obtain ⟨sW, hsW, hsWopen, hxsW⟩ := mem_nhds_iff.mp hWevent
  have hxsource : x ∈ (extChartAt I p).source := by
    simpa [extChartAt_source] using hx
  filter_upwards [hsVopen.mem_nhds hxsV, hsWopen.mem_nhds hxsW,
    (isOpen_extChartAt_source p).mem_nhds hxsource] with y hyV hyW hysource
  have hybase : y ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    simpa [extChartAt_source] using hysource
  let Vy := smoothChartCoordinateField (I := I) p y hybase v
  let Wy := smoothChartCoordinateField (I := I) p y hybase w
  have hVvalue : V y = Vy y := by
    rw [hsV hyV]
    exact (smoothChartCoordinateField_self (I := I) p y hybase v).symm
  have hWmodel : W =ᶠ[𝓝 y] modelW := by
    filter_upwards [hsWopen.mem_nhds hyW] with z hz
    exact hsW hz
  have hWgerm : W =ᶠ[𝓝 y] Wy :=
    hWmodel.trans
      (smoothChartCoordinateField_eventuallyEq (I := I) p y hybase w).symm
  have hcov : cov W y = cov Wy y :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (smoothChartCoordinateField_contMDiff (I := I) p x hx w |>.mdifferentiableAt
        (by simp))
      (smoothChartCoordinateField_contMDiff (I := I) p y hybase w |>.mdifferentiableAt
        (by simp)) Filter.univ_mem hWgerm
  change cov W y (V y) = _
  calc
    cov W y (V y) = cov Wy y (Vy y) := by rw [hcov, hVvalue]
    _ = Submission.GeodesicODE.modelToTangent I p y
        (covariantChristoffelAt (I := I) cov p y hybase v w) := by
      exact (modelToTangent_coordinate p y hybase _).symm
    _ = Submission.GeodesicODE.modelToTangent I p y
        (Submission.GeodesicODE.christoffel I M p (extChartAt I p y) v w) := by
      rw [covariantChristoffelAt_eq_christoffel (I := I) cov htor hmet p y hybase]

theorem inner_cov_coordinateFields_eventuallyEq
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (htor : cov.torsion = 0)
    (hmet : IsMetricCompatible cov)
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (v w z : E) :
    (fun y => inner ℝ
      (cov (smoothChartCoordinateField (I := I) p x hx w) y
        (smoothChartCoordinateField (I := I) p x hx v y))
      (smoothChartCoordinateField (I := I) p x hx z y)) =ᶠ[𝓝 x]
      (fun y => Submission.GeodesicODE.coordMetric I M p (extChartAt I p y)
        (Submission.GeodesicODE.christoffel I M p (extChartAt I p y) v w) z) := by
  have hcov := cov_coordinateFields_eventuallyEq
    (I := I) cov htor hmet p x hx v w
  have hZ := smoothChartCoordinateField_eventuallyEq (I := I) p x hx z
  have hxsource : x ∈ (extChartAt I p).source := by
    simpa [extChartAt_source] using hx
  filter_upwards [hcov, hZ, (isOpen_extChartAt_source p).mem_nhds hxsource]
    with y hcov hZ hysource
  rw [hcov, hZ, Submission.GeodesicODE.coordMetric_apply I M p
    ((extChartAt I p).map_source hysource),
    (extChartAt I p).left_inv hysource,
    ← Submission.GeodesicODE.inner_eq_metricCoefficients]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem mvfderiv_extChartAt_comp
    (p x : M) (hx : x ∈ (extChartAt I p).source)
    (f : E → ℝ) (hf : DifferentiableAt ℝ f (extChartAt I p x)) (a : E) :
    mvfderiv I (fun y => f (extChartAt I p y)) x
        (Submission.GeodesicODE.modelToTangent I p x a) =
      fderiv ℝ f (extChartAt I p x) a := by
  have hfM : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (extChartAt I p x) :=
    hf.mdifferentiableAt
  have hchart : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) x :=
    mdifferentiableAt_extChartAt (by simpa [extChartAt_source] using hx)
  have hcomp := mfderiv_comp_apply x hfM hchart
    (Submission.GeodesicODE.modelToTangent I p x a)
  rw [mfderiv_extChartAt_apply_modelToTangent p x hx a,
    mfderiv_eq_fderiv] at hcomp
  have h := congrArg
    (NormedSpace.fromTangentSpace (f (extChartAt I p x))) hcomp
  rw [show mvfderiv I (fun y => f (extChartAt I p y)) x
      (Submission.GeodesicODE.modelToTangent I p x a) =
      NormedSpace.fromTangentSpace (f (extChartAt I p x))
        ((mfderiv I 𝓘(ℝ, ℝ) (fun y => f (extChartAt I p y)) x)
          (Submission.GeodesicODE.modelToTangent I p x a)) by rfl]
  exact h

omit [CompleteSpace E] in
theorem fderiv_coordMetric_christoffel_inner
    (p : M) {position : E} (hposition : position ∈ (extChartAt I p).target)
    (u v w z : E) :
    fderiv ℝ (fun point => Submission.GeodesicODE.coordMetric I M p point
      (Submission.GeodesicODE.christoffel I M p point v w) z) position u =
      Submission.GeodesicODE.coordMetric I M p position
        (fderiv ℝ (fun point => Submission.GeodesicODE.christoffel I M p point v w)
          position u) z +
      fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) position u
        (Submission.GeodesicODE.christoffel I M p position v w) z := by
  let metric := Submission.GeodesicODE.coordMetric I M p
  let christoffel := Submission.GeodesicODE.christoffel I M p
  have hmetric : DifferentiableAt ℝ metric position :=
    (((Submission.GeodesicODE.coordMetric_contDiffOn I M p) position hposition).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hposition)).differentiableAt (by norm_num)
  have hchristoffel : DifferentiableAt ℝ christoffel position :=
    (((Submission.GeodesicODE.christoffel_contDiffOn_top I M p) position hposition).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hposition)).differentiableAt (by norm_num)
  have hvw : DifferentiableAt ℝ (fun point => christoffel point v w) position :=
    hchristoffel.clm_apply (differentiableAt_const (c := v)) |>.clm_apply
      (differentiableAt_const (c := w))
  have hinner : DifferentiableAt ℝ
      (fun point => metric point (christoffel point v w)) position :=
    hmetric.clm_apply hvw
  change fderiv ℝ (fun point => metric point (christoffel point v w) z) position u =
      metric position (fderiv ℝ (fun point => christoffel point v w) position u) z +
      fderiv ℝ metric position u (christoffel position v w) z
  rw [fderiv_clm_apply hinner (differentiableAt_const (c := z)),
    fderiv_clm_apply hmetric hvw]
  have hz : fderiv ℝ (fun _ : E => z) position = 0 :=
    (hasFDerivAt_const (x := position) (c := z)).fderiv
  rw [hz]
  simp

omit [CompleteSpace E] in
theorem fderiv_coordMetric_christoffel_inner_eq
    (p : M) {position : E} (hposition : position ∈ (extChartAt I p).target)
    (u v w z : E) :
    fderiv ℝ (fun point => Submission.GeodesicODE.coordMetric I M p point
      (Submission.GeodesicODE.christoffel I M p point v w) z) position u =
      Submission.GeodesicODE.coordMetric I M p position
          (fderiv ℝ (fun point => Submission.GeodesicODE.christoffel I M p point v w)
            position u +
            Submission.GeodesicODE.christoffel I M p position u
              (Submission.GeodesicODE.christoffel I M p position v w)) z +
        Submission.GeodesicODE.coordMetric I M p position
          (Submission.GeodesicODE.christoffel I M p position v w)
          (Submission.GeodesicODE.christoffel I M p position u z) := by
  rw [fderiv_coordMetric_christoffel_inner (I := I) (M := M)
    p hposition u v w z,
    Submission.NormalNeighborhood.coordinate_metric_compatibility
      I M p position hposition u
        (Submission.GeodesicODE.christoffel I M p position v w) z]
  simp only [map_add, add_apply]
  abel

theorem inner_cov_cov_coordinateFields
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (hmet : IsMetricCompatible cov)
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (u v w z : E) :
    inner ℝ
      (cov (fun y => cov (smoothChartCoordinateField (I := I) p x hx w) y
          (smoothChartCoordinateField (I := I) p x hx v y)) x
        (smoothChartCoordinateField (I := I) p x hx u x))
      (smoothChartCoordinateField (I := I) p x hx z x) =
      Submission.GeodesicODE.coordMetric I M p (extChartAt I p x)
        (fderiv ℝ
            (fun point => Submission.GeodesicODE.christoffel I M p point v w)
            (extChartAt I p x) u +
          Submission.GeodesicODE.christoffel I M p (extChartAt I p x) u
            (Submission.GeodesicODE.christoffel I M p (extChartAt I p x) v w)) z := by
  let U := smoothChartCoordinateField (I := I) p x hx u
  let V := smoothChartCoordinateField (I := I) p x hx v
  let W := smoothChartCoordinateField (I := I) p x hx w
  let Z := smoothChartCoordinateField (I := I) p x hx z
  let A : (y : M) → TangentSpace I y := fun y => cov W y (V y)
  let metric := Submission.GeodesicODE.coordMetric I M p
  let christoffel := Submission.GeodesicODE.christoffel I M p
  let position := extChartAt I p x
  have hU := smoothChartCoordinateField_contMDiff (I := I) p x hx u
  have hV := smoothChartCoordinateField_contMDiff (I := I) p x hx v
  have hW := smoothChartCoordinateField_contMDiff (I := I) p x hx w
  have hZ := smoothChartCoordinateField_contMDiff (I := I) p x hx z
  have hA : CMDiff ∞ (T% A) := cov_apply_contMDiff (I := I) cov hV hW
  have hposition : position ∈ (extChartAt I p).target := by
    exact (extChartAt I p).map_source (by simpa [extChartAt_source] using hx)
  have hmetricDiff : DifferentiableAt ℝ metric position :=
    (((Submission.GeodesicODE.coordMetric_contDiffOn I M p)
      position hposition).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hposition)).differentiableAt (by norm_num)
  have hchristoffelDiff : DifferentiableAt ℝ christoffel position :=
    (((Submission.GeodesicODE.christoffel_contDiffOn_top I M p)
      position hposition).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hposition)).differentiableAt (by norm_num)
  have hscalarDiff : DifferentiableAt ℝ
      (fun point => metric point (christoffel point v w) z) position :=
    (hmetricDiff.clm_apply
      (hchristoffelDiff.clm_apply (differentiableAt_const (c := v)) |>.clm_apply
        (differentiableAt_const (c := w)))).clm_apply
          (differentiableAt_const (c := z))
  have hUvalue : U x = Submission.GeodesicODE.modelToTangent I p x u :=
    smoothChartCoordinateField_self (I := I) p x hx u
  have hVW := cov_coordinateFields_eventuallyEq
    (I := I) cov htor hmet p x hx v w
  have hUZ := cov_coordinateFields_eventuallyEq
    (I := I) cov htor hmet p x hx u z
  have hscalar := inner_cov_coordinateFields_eventuallyEq
    (I := I) cov htor hmet p x hx v w z
  have hderivCongr :
      mvfderiv I (fun y => inner ℝ (A y) (Z y)) x =
        mvfderiv I (fun y => metric (extChartAt I p y)
          (christoffel (extChartAt I p y) v w) z) x := by
    unfold mvfderiv
    rw [hscalar.self_of_nhds, hscalar.mfderiv_eq]
    first | rfl | (ext; rfl)
  have hderiv :
      mvfderiv I (fun y => inner ℝ (A y) (Z y)) x (U x) =
        metric position
            (fderiv ℝ (fun point => christoffel point v w) position u +
              christoffel position u (christoffel position v w)) z +
          metric position (christoffel position v w) (christoffel position u z) := by
    rw [hderivCongr, hUvalue]
    calc
      mvfderiv I (fun y => metric (extChartAt I p y)
          (christoffel (extChartAt I p y) v w) z) x
          (Submission.GeodesicODE.modelToTangent I p x u) =
          fderiv ℝ (fun point => metric point (christoffel point v w) z)
            position u :=
        mvfderiv_extChartAt_comp (I := I) p x
          (by simpa [extChartAt_source] using hx) _ hscalarDiff u
      _ = _ := fderiv_coordMetric_christoffel_inner_eq (I := I) (M := M)
        p hposition u v w z
  have hcross : inner ℝ (A x) (cov Z x (U x)) =
      metric position (christoffel position v w) (christoffel position u z) := by
    rw [show A x = Submission.GeodesicODE.modelToTangent I p x
        (christoffel position v w) by exact hVW.self_of_nhds,
      show cov Z x (U x) = Submission.GeodesicODE.modelToTangent I p x
        (christoffel position u z) by exact hUZ.self_of_nhds,
      Submission.GeodesicODE.coordMetric_apply I M p hposition,
      (extChartAt I p).left_inv (by simpa [extChartAt_source] using hx),
      ← Submission.GeodesicODE.inner_eq_metricCoefficients]
  have hcompat := hmet A Z hA hZ x (U x)
  change inner ℝ (cov A x (U x)) (Z x) = _
  rw [hderiv, hcross] at hcompat
  linarith

noncomputable def coordinateCurvatureField
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (x : M) (u v w : E) : Π y : M, TangentSpace I y :=
  let hx := mem_baseSet_trivializationAt E (TangentSpace I) x
  curv cov
    (smoothChartCoordinateField (I := I) x x hx u)
    (smoothChartCoordinateField (I := I) x x hx v)
    (smoothChartCoordinateField (I := I) x x hx w)

noncomputable def covariantCoordinateCurvature
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (x : M) (u v w : E) (y : M) : E :=
  ((trivializationAt E (TangentSpace I) x)
    ⟨y, coordinateCurvatureField (I := I) cov x u v w y⟩).2

noncomputable def coordinateCurvature
    (x : M) (position u v w : E) : E :=
  let christoffel := Submission.GeodesicODE.christoffel I M x
  fderiv ℝ (fun point => christoffel point v w) position u -
      fderiv ℝ (fun point => christoffel point u w) position v +
    christoffel position u (christoffel position v w) -
      christoffel position v (christoffel position u w)

noncomputable def coordinateCurvatureSmoothFormula
    (x : M) (position u v w : E) : E :=
  let christoffel := Submission.GeodesicODE.christoffel I M x
  fderiv ℝ christoffel position u v w - fderiv ℝ christoffel position v u w +
    christoffel position u (christoffel position v w) -
      christoffel position v (christoffel position u w)

noncomputable def christoffelUncurried (x : M) (input : E × (E × E)) : E :=
  Submission.GeodesicODE.christoffel I M x input.1 input.2.1 input.2.2

noncomputable def coordinateCurvatureJointFormula
    (x : M) (position u v w : E) : E :=
  fderiv ℝ (christoffelUncurried (I := I) (M := M) x)
      (position, (v, w)) (u, (0, 0)) -
    fderiv ℝ (christoffelUncurried (I := I) (M := M) x)
      (position, (u, w)) (v, (0, 0)) +
    Submission.GeodesicODE.christoffel I M x position u
      (Submission.GeodesicODE.christoffel I M x position v w) -
    Submission.GeodesicODE.christoffel I M x position v
      (Submission.GeodesicODE.christoffel I M x position u w)

set_option synthInstance.maxHeartbeats 200000 in
omit [CompleteSpace E] in
theorem christoffelUncurried_contDiffAt
    (x : M) (input : E × (E × E))
    (hposition : input.1 ∈ (extChartAt I x).target) :
    ContDiffAt ℝ ∞ (christoffelUncurried (I := I) (M := M) x) input := by
  let christoffel := Submission.GeodesicODE.christoffel I M x
  have hchristoffel : ContDiffAt ℝ ∞ christoffel input.1 :=
    ((Submission.GeodesicODE.christoffel_contDiffOn_top I M x)
      input.1 hposition).contDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hposition)
  have hchristoffelPair : ContDiffAt ℝ ∞
      (christoffel ∘ fun state : E × (E × E) => state.1) input := by
    exact hchristoffel.comp input contDiffAt_fst
  have happly := (hchristoffelPair.clm_apply contDiffAt_snd.fst).clm_apply
    contDiffAt_snd.snd
  exact happly.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 500000 in
omit [CompleteSpace E] in
theorem fderiv_christoffel_apply_const
    (x : M) {position : E} (hposition : position ∈ (extChartAt I x).target)
    (u v w : E) :
    fderiv ℝ (fun point => Submission.GeodesicODE.christoffel I M x point v w)
        position u =
      fderiv ℝ (Submission.GeodesicODE.christoffel I M x) position u v w := by
  let christoffel := Submission.GeodesicODE.christoffel I M x
  have hchristoffel : DifferentiableAt ℝ christoffel position :=
    (((Submission.GeodesicODE.christoffel_contDiffOn_top I M x)
      position hposition).contDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hposition)).differentiableAt (by norm_num)
  have happly := (hchristoffel.hasFDerivAt.clm_apply
    (hasFDerivAt_const v position)).clm_apply (hasFDerivAt_const w position)
  have hderivative := congrArg (fun derivative : E →L[ℝ] E => derivative u) happly.fderiv
  simpa using hderivative

omit [CompleteSpace E] in
theorem coordinateCurvature_eq_smoothFormula
    (x : M) {position : E} (hposition : position ∈ (extChartAt I x).target)
    (u v w : E) :
    coordinateCurvature (I := I) (M := M) x position u v w =
      coordinateCurvatureSmoothFormula (I := I) (M := M) x position u v w := by
  dsimp only [coordinateCurvature, coordinateCurvatureSmoothFormula]
  rw [fderiv_christoffel_apply_const (I := I) (M := M) x hposition,
    fderiv_christoffel_apply_const (I := I) (M := M) x hposition]

set_option synthInstance.maxHeartbeats 200000 in
omit [CompleteSpace E] in
theorem fderiv_christoffelUncurried_position
    (x : M) {position : E} (hposition : position ∈ (extChartAt I x).target)
    (u v w : E) :
    fderiv ℝ (christoffelUncurried (I := I) (M := M) x)
        (position, (v, w)) (u, (0, 0)) =
      fderiv ℝ (fun point => Submission.GeodesicODE.christoffel I M x point v w)
        position u := by
  let christoffel := Submission.GeodesicODE.christoffel I M x
  let uncurried := christoffelUncurried (I := I) (M := M) x
  have hchristoffel : DifferentiableAt ℝ christoffel position :=
    (((Submission.GeodesicODE.christoffel_contDiffOn_top I M x)
      position hposition).contDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hposition)).differentiableAt (by norm_num)
  have hfst : HasFDerivAt (fun input : E × (E × E) => input.1)
      (ContinuousLinearMap.fst ℝ E (E × E)) (position, (v, w)) :=
    hasFDerivAt_fst
  have hchristoffelAtFst : HasFDerivAt christoffel (fderiv ℝ christoffel position)
      ((position, (v, w)) : E × (E × E)).1 := by
    simpa only [Prod.fst] using hchristoffel.hasFDerivAt
  have hchristoffelPair : HasFDerivAt
      (christoffel ∘ fun input : E × (E × E) => input.1)
      ((fderiv ℝ christoffel position).comp (ContinuousLinearMap.fst ℝ E (E × E)))
      (position, (v, w)) := by
    exact HasFDerivAt.comp
      (𝕜 := ℝ) (E := E × (E × E)) (F := E)
      (G := E →L[ℝ] E →L[ℝ] E)
      (f := fun input : E × (E × E) => input.1)
      (f' := ContinuousLinearMap.fst ℝ E (E × E))
      (g := christoffel) (g' := fderiv ℝ christoffel position)
      (position, (v, w)) hchristoffelAtFst hfst
  have huncurried : DifferentiableAt ℝ uncurried (position, (v, w)) := by
    have h := (hchristoffelPair.differentiableAt.clm_apply
      differentiableAt_snd.fst).clm_apply differentiableAt_snd.snd
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hinclusion : HasFDerivAt (fun point : E => (point, (v, w)))
      ((1 : E →L[ℝ] E).prod (0 : E →L[ℝ] E × E)) position :=
    (hasFDerivAt_id position).prodMk (hasFDerivAt_const (v, w) position)
  have hcomp := huncurried.hasFDerivAt.comp position hinclusion
  have hderivative := congrArg (fun derivative : E →L[ℝ] E => derivative u) hcomp.fderiv
  change fderiv ℝ (fun point => christoffel point v w) position u =
      fderiv ℝ uncurried (position, (v, w)) (u, (0, 0)) at hderivative
  exact hderivative.symm

omit [CompleteSpace E] in
theorem coordinateCurvature_eq_jointFormula
    (x : M) {position : E} (hposition : position ∈ (extChartAt I x).target)
    (u v w : E) :
    coordinateCurvature (I := I) (M := M) x position u v w =
      coordinateCurvatureJointFormula (I := I) (M := M) x position u v w := by
  dsimp only [coordinateCurvature, coordinateCurvatureJointFormula]
  rw [fderiv_christoffelUncurried_position (I := I) (M := M) x hposition,
    fderiv_christoffelUncurried_position (I := I) (M := M) x hposition]

omit [CompleteSpace E] in
theorem coordinateCurvature_contDiffAt
    (x : M) {position : E} (hposition : position ∈ (extChartAt I x).target)
    (u v w : E) :
    ContDiffAt ℝ ∞ (fun point => coordinateCurvature (I := I) (M := M)
      x point u v w) position := by
  let christoffel := Submission.GeodesicODE.christoffel I M x
  have hchristoffel : ContDiffAt ℝ ∞ christoffel position :=
    (Submission.GeodesicODE.christoffel_contDiffOn_top I M x).contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hposition)
  have hfirst : ContDiffAt ℝ ∞
      (fun point => fderiv ℝ (fun q => christoffel q v w) point u) position :=
    (((hchristoffel.clm_apply contDiffAt_const).clm_apply contDiffAt_const).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hsecond : ContDiffAt ℝ ∞
      (fun point => fderiv ℝ (fun q => christoffel q u w) point v) position :=
    (((hchristoffel.clm_apply contDiffAt_const).clm_apply contDiffAt_const).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hthird : ContDiffAt ℝ ∞
      (fun point => christoffel point u (christoffel point v w)) position :=
    (hchristoffel.clm_apply contDiffAt_const).clm_apply
      ((hchristoffel.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  have hfourth : ContDiffAt ℝ ∞
      (fun point => christoffel point v (christoffel point u w)) position :=
    (hchristoffel.clm_apply contDiffAt_const).clm_apply
      ((hchristoffel.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  exact (hfirst.sub hsecond |>.add hthird |>.sub hfourth).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun point => by rfl)

omit [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem coordinateCurvatureField_contMDiff
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (x : M) (u v w : E) :
    CMDiff ∞ (T% (coordinateCurvatureField (I := I) cov x u v w)) := by
  let hx := mem_baseSet_trivializationAt E (TangentSpace I) x
  let U := smoothChartCoordinateField (I := I) x x hx u
  let V := smoothChartCoordinateField (I := I) x x hx v
  let W := smoothChartCoordinateField (I := I) x x hx w
  have hU := smoothChartCoordinateField_contMDiff (I := I) x x hx u
  have hV := smoothChartCoordinateField_contMDiff (I := I) x x hx v
  have hW := smoothChartCoordinateField_contMDiff (I := I) x x hx w
  have hcovVW : CMDiff ∞ (T% (fun y => cov W y (V y))) :=
    cov_apply_contMDiff (I := I) cov hV hW
  have hcovUW : CMDiff ∞ (T% (fun y => cov W y (U y))) :=
    cov_apply_contMDiff (I := I) cov hU hW
  have hfirst : CMDiff ∞ (T% (fun y => cov (fun z => cov W z (V z)) y (U y))) :=
    cov_apply_contMDiff (I := I) cov hU hcovVW
  have hsecond : CMDiff ∞ (T% (fun y => cov (fun z => cov W z (U z)) y (V y))) :=
    cov_apply_contMDiff (I := I) cov hV hcovUW
  letI : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (m := minSmoothness ℝ 2) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)
  letI : IsManifold I ((↑(⊤ : ℕ∞) : ℕ∞ω) + 1) M :=
    IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have hbracket : CMDiff ∞ (T% (mlieBracket I U V)) :=
    ContDiff.mlieBracket_vectorField hU hV (by simp)
  have hthird : CMDiff ∞ (T% (fun y => cov W y (mlieBracket I U V y))) :=
    cov_apply_contMDiff (I := I) cov hbracket hW
  change CMDiff ∞ (T% (fun y =>
    cov (fun z => cov W z (V z)) y (U y) -
      cov (fun z => cov W z (U z)) y (V y) - cov W y (mlieBracket I U V y)))
  exact (hfirst.sub_section hsecond).sub_section hthird

omit [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem covariantCoordinateCurvature_contMDiffAt
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (x : M) (u v w : E) :
    CMDiffAt ∞ (covariantCoordinateCurvature (I := I) cov x u v w) x := by
  have hfield := coordinateCurvatureField_contMDiff (I := I) cov x u v w
  have hcoord : CMDiffAt ∞
      (fun y => covariantCoordinateCurvature (I := I) cov x u v w y) x := by
    exact (contMDiffAt_section (IB := I) (F := E)
      (E := fun y : M => TangentSpace I y) x).mp (hfield x)
  exact hcoord

omit [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem covariantCoordinateCurvature_eq_curvatureAt
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (x : M) (u v w : E) :
    Submission.GeodesicODE.modelToTangent I x x
        (covariantCoordinateCurvature (I := I) cov x u v w x) =
      curvatureAt (I := I) cov htor x
        (Submission.GeodesicODE.modelToTangent I x x u)
        (Submission.GeodesicODE.modelToTangent I x x v)
        (Submission.GeodesicODE.modelToTangent I x x w) := by
  let hx := mem_baseSet_trivializationAt E (TangentSpace I) x
  let U := smoothChartCoordinateField (I := I) x x hx u
  let V := smoothChartCoordinateField (I := I) x x hx v
  let W := smoothChartCoordinateField (I := I) x x hx w
  let SU := smoothVectorFieldExtension (I := I) x
    (Submission.GeodesicODE.modelToTangent I x x u)
  let SV := smoothVectorFieldExtension (I := I) x
    (Submission.GeodesicODE.modelToTangent I x x v)
  let SW := smoothVectorFieldExtension (I := I) x
    (Submission.GeodesicODE.modelToTangent I x x w)
  have hU := smoothChartCoordinateField_contMDiff (I := I) x x hx u
  have hV := smoothChartCoordinateField_contMDiff (I := I) x x hx v
  have hW := smoothChartCoordinateField_contMDiff (I := I) x x hx w
  have hSU := smoothVectorFieldExtension_contMDiff (I := I) x
    (Submission.GeodesicODE.modelToTangent I x x u)
  have hSV := smoothVectorFieldExtension_contMDiff (I := I) x
    (Submission.GeodesicODE.modelToTangent I x x v)
  have hSW := smoothVectorFieldExtension_contMDiff (I := I) x
    (Submission.GeodesicODE.modelToTangent I x x w)
  have hUx : U x = SU x := by
    simp only [U, SU, smoothChartCoordinateField_self,
      smoothVectorFieldExtension_apply]
  have hVx : V x = SV x := by
    simp only [V, SV, smoothChartCoordinateField_self,
      smoothVectorFieldExtension_apply]
  have hWx : W x = SW x := by
    simp only [W, SW, smoothChartCoordinateField_self,
      smoothVectorFieldExtension_apply]
  rw [show Submission.GeodesicODE.modelToTangent I x x
      (covariantCoordinateCurvature (I := I) cov x u v w x) =
      coordinateCurvatureField (I := I) cov x u v w x by
    exact modelToTangent_coordinate x x hx _]
  change curv cov U V W x = curv cov SU SV SW x
  calc
    curv cov U V W x = curv cov SU V W x :=
      (curv_tensorial_first (I := I) cov hV hW).pointwise
        (hU.mdifferentiableAt (by simp)) (hSU.mdifferentiableAt (by simp)) hUx
    _ = curv cov SU SV W x :=
      (curv_tensorial_second (I := I) cov hSU hW).pointwise
        (hV.mdifferentiableAt (by simp)) (hSV.mdifferentiableAt (by simp)) hVx
    _ = curv cov SU SV SW x :=
      curv_eq_of_third_eq (I := I) cov htor hSU hSV hW hSW hWx

theorem coordinateCurvature_eq_curvatureAt_inChart
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (hmet : IsMetricCompatible cov)
    (p x : M) (hx : x ∈ (extChartAt I p).source) (u v w : E) :
    Submission.GeodesicODE.modelToTangent I p x
        (coordinateCurvature (I := I) (M := M) p (extChartAt I p x) u v w) =
      curvatureAt (I := I) cov htor x
        (Submission.GeodesicODE.modelToTangent I p x u)
        (Submission.GeodesicODE.modelToTangent I p x v)
        (Submission.GeodesicODE.modelToTangent I p x w) := by
  let hxbase : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    simpa [extChartAt_source] using hx
  let position := extChartAt I p x
  let U := smoothChartCoordinateField (I := I) p x hxbase u
  let V := smoothChartCoordinateField (I := I) p x hxbase v
  let W := smoothChartCoordinateField (I := I) p x hxbase w
  have hU := smoothChartCoordinateField_contMDiff (I := I) p x hxbase u
  have hV := smoothChartCoordinateField_contMDiff (I := I) p x hxbase v
  have hW := smoothChartCoordinateField_contMDiff (I := I) p x hxbase w
  have hposition : position ∈ (extChartAt I p).target := (extChartAt I p).map_source hx
  have hcurv : curv cov U V W x =
      curvatureAt (I := I) cov htor x
        (Submission.GeodesicODE.modelToTangent I p x u)
        (Submission.GeodesicODE.modelToTangent I p x v)
        (Submission.GeodesicODE.modelToTangent I p x w) := by
    simpa only [U, V, W, smoothChartCoordinateField_self] using
      curv_eq_curvatureAt (I := I) cov htor hU hV hW x
  apply ext_inner_right ℝ
  intro tangent
  let z := ((trivializationAt E (TangentSpace I) p) ⟨x, tangent⟩).2
  let Z := smoothChartCoordinateField (I := I) p x hxbase z
  have hZvalue : Z x = tangent := by
    rw [show Z x = Submission.GeodesicODE.modelToTangent I p x z by
      exact smoothChartCoordinateField_self (I := I) p x hxbase z]
    exact modelToTangent_coordinate p x hxbase tangent
  have hZmodel : Z x = Submission.GeodesicODE.modelToTangent I p x z :=
    smoothChartCoordinateField_self (I := I) p x hxbase z
  have hfirst := inner_cov_cov_coordinateFields
    (I := I) cov htor hmet p x hxbase u v w z
  have hsecond := inner_cov_cov_coordinateFields
    (I := I) cov htor hmet p x hxbase v u w z
  have hbracket : mlieBracket I U V x = 0 :=
    mlieBracket_smoothChartCoordinateField (I := I) p x hxbase u v
  have hmodelInner (a b : E) :
      inner ℝ (Submission.GeodesicODE.modelToTangent I p x a)
          (Submission.GeodesicODE.modelToTangent I p x b) =
        Submission.GeodesicODE.coordMetric I M p position a b := by
    rw [Submission.GeodesicODE.coordMetric_apply I M p hposition,
      (extChartAt I p).left_inv hx,
      ← Submission.GeodesicODE.inner_eq_metricCoefficients]
  rw [← hcurv, ← hZvalue, hZmodel, hmodelInner]
  unfold curv
  rw [← hZmodel]
  symm
  change inner ℝ
      (cov (fun y => cov W y (V y)) x (U x) -
        cov (fun y => cov W y (U y)) x (V x) - cov W x (mlieBracket I U V x))
      (Z x) = _
  rw [hbracket, map_zero, sub_zero, inner_sub_left, hfirst, hsecond]
  unfold coordinateCurvature
  dsimp only [position]
  simp only [map_sub, map_add, sub_apply, add_apply]
  abel

theorem coordinateCurvature_eq_curvatureAt
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (hmet : IsMetricCompatible cov)
    (x : M) (u v w : E) :
    Submission.GeodesicODE.modelToTangent I x x
        (coordinateCurvature (I := I) (M := M) x (extChartAt I x x) u v w) =
      curvatureAt (I := I) cov htor x
        (Submission.GeodesicODE.modelToTangent I x x u)
        (Submission.GeodesicODE.modelToTangent I x x v)
        (Submission.GeodesicODE.modelToTangent I x x w) := by
  exact coordinateCurvature_eq_curvatureAt_inChart
    (I := I) (M := M) cov htor hmet x x (mem_extChartAt_source x) u v w

end Submission.SphereTheorem
