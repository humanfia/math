import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Submission.Spectral

namespace Submission.MatrixHyperbolic

open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The bilinear expression represented by a finite real matrix. -/
noncomputable def bilinear (A : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, x i * ∑ j, A i j * y j

omit [DecidableEq ι] in
/-- A row-stochastic maximum principle, written before diagonal
normalization. -/
theorem positive_generalized_eigenvalue_le_one
    (A : Matrix ι ι ℝ) (d p x : ι → ℝ) (lam : ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hd : ∀ i, 0 < d i)
    (hp : ∀ i, 0 < p i)
    (hrow : ∀ i, ∑ j, A i j * p j = d i * p i)
    (heig : ∀ i, ∑ j, A i j * x j = lam * d i * x i)
    (hx : x ≠ 0) (_hlam : 0 < lam) : lam ≤ 1 := by
  classical
  let r : ι → ℝ := fun i ↦ |x i| / p i
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image (Finset.univ : Finset ι) r
    Finset.univ_nonempty
  have hxne : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hxne
  have hripos : 0 < r i := div_pos (abs_pos.mpr hi) (hp i)
  have hrmpos : 0 < r m := hripos.trans_le (hm i (Finset.mem_univ i))
  have hxmpos : 0 < |x m| := by
    have := mul_pos hrmpos (hp m)
    simpa only [r, div_mul_cancel₀ _ (hp m).ne'] using this
  have hxbound : ∀ j, |x j| ≤ r m * p j := by
    intro j
    exact (div_le_iff₀ (hp j)).mp (hm j (Finset.mem_univ j))
  have habs :
      |lam| * d m * |x m| ≤ d m * |x m| := by
    calc
      |lam| * d m * |x m| = |lam * d m * x m| := by
        rw [abs_mul, abs_mul, abs_of_pos (hd m)]
      _ = |∑ j, A m j * x j| := by rw [heig]
      _ ≤ ∑ j, |A m j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, A m j * |x j| := by
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, abs_of_nonneg (hA m j)]
      _ ≤ ∑ j, A m j * (r m * p j) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (hxbound j) (hA m j)
      _ = r m * ∑ j, A m j * p j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = r m * (d m * p m) := by rw [hrow]
      _ = d m * |x m| := by
        have hrm : r m * p m = |x m| := by
          simp only [r, div_mul_cancel₀ _ (hp m).ne']
        rw [← hrm]
        ring
  have hfactor : 0 < d m * |x m| := mul_pos (hd m) hxmpos
  have habsle : |lam| ≤ 1 := by
    apply le_of_mul_le_mul_right _ hfactor
    simpa [mul_assoc] using habs
  exact (le_abs_self lam).trans habsle

omit [DecidableEq ι] in
/-- A connected reversible averaging operator has only uniform fixed
vectors.  It is enough that one hub is joined positively to every index. -/
theorem generalized_fixed_eq_smul
    (A : Matrix ι ι ℝ) (d p x : ι → ℝ) (hub : ι)
    (hA : ∀ i j, 0 ≤ A i j) (hAsymm : A.IsSymm)
    (_hd : ∀ i, 0 < d i) (hp : ∀ i, 0 < p i)
    (hrow : ∀ i, ∑ j, A i j * p j = d i * p i)
    (hstar : ∀ i, 0 < A hub i)
    (hfix : ∀ i, ∑ j, A i j * x j = d i * x i) :
    ∃ c : ℝ, x = c • p := by
  classical
  let r : ι → ℝ := fun i ↦ x i / p i
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image (Finset.univ : Finset ι) r
    Finset.univ_nonempty
  have hx_repr : ∀ i, p i * r i = x i := by
    intro i
    dsimp only [r]
    field_simp [(hp i).ne']
  have hgap (i : ι) :
      ∑ j, A i j * p j * (r i - r j) = 0 := by
    calc
      (∑ j, A i j * p j * (r i - r j)) =
          ∑ j, (r i * (A i j * p j) - A i j * (p j * r j)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = r i * (∑ j, A i j * p j) - ∑ j, A i j * (p j * r j) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = r i * (d i * p i) - ∑ j, A i j * x j := by
        rw [hrow]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [hx_repr]
      _ = r i * (d i * p i) - d i * x i := by rw [hfix]
      _ = 0 := by rw [← hx_repr i]; ring
  have hnonneg_m : ∀ j, 0 ≤ A m j * p j * (r m - r j) := by
    intro j
    exact mul_nonneg (mul_nonneg (hA m j) (hp j).le)
      (sub_nonneg.mpr (hm j (Finset.mem_univ j)))
  have hmhub_le : A m hub * p hub * (r m - r hub) ≤ 0 := by
    have hle := Finset.single_le_sum
      (fun j _ ↦ hnonneg_m j) (Finset.mem_univ hub)
    simpa [hgap m] using hle
  have hmhub : r hub = r m := by
    have hmhpos : 0 < A m hub := by
      rw [(Matrix.IsSymm.ext_iff.mp hAsymm) hub m]
      exact hstar m
    have hfactor : 0 < A m hub * p hub := mul_pos hmhpos (hp hub)
    have hscaled :
        (A m hub * p hub) * (r m - r hub) ≤
          (A m hub * p hub) * 0 := by
      simpa only [mul_assoc, mul_zero] using hmhub_le
    have hdiff_le : r m - r hub ≤ 0 :=
      le_of_mul_le_mul_left hscaled hfactor
    linarith [hm hub (Finset.mem_univ hub)]
  have hmaxhub : ∀ j, r j ≤ r hub := by
    intro j
    rw [hmhub]
    exact hm j (Finset.mem_univ j)
  have hnonneg_hub : ∀ j, 0 ≤ A hub j * p j * (r hub - r j) := by
    intro j
    exact mul_nonneg (mul_nonneg (hA hub j) (hp j).le)
      (sub_nonneg.mpr (hmaxhub j))
  have hr : ∀ j, r j = r hub := by
    intro j
    have hle := Finset.single_le_sum
      (fun k _ ↦ hnonneg_hub k) (Finset.mem_univ j)
    have hterm : A hub j * p j * (r hub - r j) ≤ 0 := by
      simpa [hgap hub] using hle
    have hfactor : 0 < A hub j * p j := mul_pos (hstar j) (hp j)
    have hscaled :
        (A hub j * p j) * (r hub - r j) ≤
          (A hub j * p j) * 0 := by
      simpa only [mul_assoc, mul_zero] using hterm
    have hdiff_le : r hub - r j ≤ 0 :=
      le_of_mul_le_mul_left hscaled hfactor
    linarith [hmaxhub j]
  refine ⟨r hub, funext fun i ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← hx_repr i, hr i]
  ring

/-- Diagonal normalization of a symmetric matrix. -/
noncomputable def normalize (A : Matrix ι ι ℝ) (d : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ A i j / (Real.sqrt (d i) * Real.sqrt (d j))

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem normalize_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (d : ι → ℝ) :
    (normalize A d).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [normalize, (Matrix.IsSymm.ext_iff.mp hA) i j]
  rw [mul_comm]

/-- The normalized Hessian operator. -/
noncomputable def normalizedOperator (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
  Matrix.toLpLin 2 2 (normalize A d)

omit [Nonempty ι] in
theorem normalizedOperator_isSymmetric {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (d : ι → ℝ) : (normalizedOperator A d).IsSymmetric := by
  intro x y
  simp only [normalizedOperator, Matrix.toLpLin_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [(Matrix.IsSymm.ext_iff.mp (normalize_isSymm hA d)) i j]
  ring

/-- Reverse Cauchy--Schwarz for a nonnegative symmetric matrix from the
local-to-global quadratic inequality. -/
theorem reverse_cauchy_schwarz
    (A : Matrix ι ι ℝ) (d p : ι → ℝ) (hub : ι)
    (hA : ∀ i j, 0 ≤ A i j) (hAsymm : A.IsSymm)
    (hd : ∀ i, 0 < d i) (hp : ∀ i, 0 < p i)
    (hrow : ∀ i, ∑ j, A i j * p j = d i * p i)
    (hstar : ∀ i, 0 < A hub i)
    (hreverse : ∀ x : ι → ℝ,
      bilinear A x x ≤ ∑ i, (∑ j, A i j * x j) ^ 2 / d i) :
    ∀ x : ι → ℝ,
      bilinear A p p * bilinear A x x ≤ bilinear A p x ^ 2 := by
  classical
  let T := normalizedOperator A d
  let w : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun i ↦ Real.sqrt (d i) * p i
  have hsqrt (i : ι) : 0 < Real.sqrt (d i) := Real.sqrt_pos.2 (hd i)
  have hT : T.IsSymmetric := normalizedOperator_isSymmetric hAsymm d
  have hw0 : w ≠ 0 := by
    intro hw
    have hi := congrArg (fun z : EuclideanSpace ℝ ι ↦ z hub) hw
    change Real.sqrt (d hub) * p hub = 0 at hi
    exact (mul_pos (hsqrt hub) (hp hub)).ne' hi
  have hw : T w = w := by
    apply PiLp.ext
    intro i
    simp only [T, normalizedOperator, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, w, PiLp.toLp_apply]
    have hsne : Real.sqrt (d i) ≠ 0 := (hsqrt i).ne'
    calc
      (∑ j, normalize A d i j * (Real.sqrt (d j) * p j)) =
          (∑ j, A i j * p j) / Real.sqrt (d i) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        simp only [normalize]
        field_simp [hsne, (hsqrt j).ne']
      _ = (d i * p i) / Real.sqrt (d i) := by rw [hrow]
      _ = Real.sqrt (d i) * p i := by
        apply (div_eq_iff hsne).2
        calc
          d i * p i =
              (Real.sqrt (d i) * Real.sqrt (d i)) * p i := by
            rw [Real.mul_self_sqrt (hd i).le]
          _ = (Real.sqrt (d i) * p i) * Real.sqrt (d i) := by ring
  have hpositive : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)),
      0 < hT.eigenvalues rfl i →
        ∃ c : ℝ, hT.eigenvectorBasis rfl i = c • w := by
    intro i hlampos
    let u := hT.eigenvectorBasis (n := Module.finrank ℝ (EuclideanSpace ℝ ι)) rfl i
    let lam := hT.eigenvalues (n := Module.finrank ℝ (EuclideanSpace ℝ ι)) rfl i
    let x : ι → ℝ := fun j ↦ u j / Real.sqrt (d j)
    have hu0 : u ≠ 0 := by
      exact (hT.eigenvectorBasis rfl).toBasis.ne_zero i
    have hx0 : x ≠ 0 := by
      intro hx
      apply hu0
      apply PiLp.ext
      intro j
      have hj := congrFun hx j
      simp only [x] at hj ⊢
      exact (div_eq_zero_iff.mp hj).resolve_right (hsqrt j).ne'
    have heigT : T u = lam • u := hT.apply_eigenvectorBasis rfl i
    have heig : ∀ j, ∑ k, A j k * x k = lam * d j * x j := by
      intro j
      have hj := congrArg (fun z : EuclideanSpace ℝ ι ↦ z j) heigT
      simp only [T, normalizedOperator, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, PiLp.smul_apply, smul_eq_mul] at hj
      have hsne : Real.sqrt (d j) ≠ 0 := (hsqrt j).ne'
      have hrewrite :
          (∑ k, normalize A d j k * u k) =
            (∑ k, A j k * x k) / Real.sqrt (d j) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        simp only [normalize, x]
        field_simp [hsne, (hsqrt k).ne']
      rw [hrewrite] at hj
      have hj' :
          (∑ k, A j k * x k) = lam * u j * Real.sqrt (d j) :=
        (div_eq_iff hsne).mp hj
      calc
        (∑ k, A j k * x k) = lam * u j * Real.sqrt (d j) := hj'
        _ = lam * d j * x j := by
          simp only [x]
          calc
            lam * u j * Real.sqrt (d j) =
                lam * (Real.sqrt (d j) * Real.sqrt (d j)) *
                  (u j / Real.sqrt (d j)) := by
              field_simp [hsne]
            _ = lam * d j * (u j / Real.sqrt (d j)) := by
              rw [Real.mul_self_sqrt (hd j).le]
    have hlamle : lam ≤ 1 :=
      positive_generalized_eigenvalue_le_one A d p x lam hA hd hp hrow heig hx0 hlampos
    have hrev := hreverse x
    have hsumpos : 0 < ∑ j, d j * x j ^ 2 := by
      have hxne : ∃ j, x j ≠ 0 := by
        by_contra h
        push Not at h
        exact hx0 (funext h)
      obtain ⟨j, hj⟩ := hxne
      have hterm : 0 < d j * x j ^ 2 := mul_pos (hd j) (sq_pos_of_ne_zero hj)
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hd k).le (sq_nonneg _))
          (Finset.mem_univ j))
    have hlam_sq : lam ≤ lam ^ 2 := by
      have hleft : bilinear A x x = lam * ∑ j, d j * x j ^ 2 := by
        simp only [bilinear, heig]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hright : (∑ j, (∑ k, A j k * x k) ^ 2 / d j) =
          lam ^ 2 * ∑ j, d j * x j ^ 2 := by
        simp only [heig]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        field_simp [(hd j).ne']
      rw [hleft, hright] at hrev
      exact le_of_mul_le_mul_right hrev hsumpos
    have hlam : lam = 1 := by nlinarith
    have hfix : ∀ j, ∑ k, A j k * x k = d j * x j := by
      intro j
      simpa [hlam] using heig j
    obtain ⟨c, hc⟩ := generalized_fixed_eq_smul A d p x hub hA hAsymm hd hp hrow hstar hfix
    refine ⟨c, ?_⟩
    apply PiLp.ext
    intro j
    change u j = (c • w) j
    have hcj := congrFun hc j
    simp only [Pi.smul_apply, smul_eq_mul, x] at hcj
    simp only [w, PiLp.smul_apply, smul_eq_mul]
    calc
      u j = c * p j * Real.sqrt (d j) :=
        (div_eq_iff (hsqrt j).ne').mp hcj
      _ = c * (Real.sqrt (d j) * p j) := by ring
  have hhyper : Hyperbolic.IsHyperbolicAt (Spectral.operatorForm T) w :=
    Spectral.operatorForm_hyperbolic_of_positive_eigenvectors hT hw0 hw hpositive
  have hsymm := Spectral.operatorForm_isSymm hT
  have hform (x y : ι → ℝ) :
      Spectral.operatorForm T
          (WithLp.toLp 2 fun i ↦ Real.sqrt (d i) * x i)
          (WithLp.toLp 2 fun i ↦ Real.sqrt (d i) * y i) =
        bilinear A x y := by
    simp only [Spectral.operatorForm_apply, T, normalizedOperator,
      Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.mulVec, dotProduct, bilinear]
    apply Finset.sum_congr rfl
    intro i _
    have hsne : Real.sqrt (d i) ≠ 0 := (hsqrt i).ne'
    have hinner :
        (∑ j, normalize A d i j * (Real.sqrt (d j) * y j)) =
          (∑ j, A i j * y j) / Real.sqrt (d i) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      simp only [normalize]
      field_simp [hsne, (hsqrt j).ne']
    rw [hinner]
    field_simp [hsne]
  intro x
  let u : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun i ↦ Real.sqrt (d i) * x i
  have hrcs := hhyper.reverse_cauchy_schwarz hsymm u
  have hpp : Spectral.operatorForm T w w = bilinear A p p := by
    simpa only [w] using hform p p
  have hxx : Spectral.operatorForm T u u = bilinear A x x := by
    simpa only [u] using hform x x
  have hpx : Spectral.operatorForm T w u = bilinear A p x := by
    simpa only [w, u] using hform p x
  simpa only [hpp, hxx, hpx] using hrcs

end Submission.MatrixHyperbolic
