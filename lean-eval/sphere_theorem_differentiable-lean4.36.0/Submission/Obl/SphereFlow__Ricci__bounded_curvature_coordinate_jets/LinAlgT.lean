import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Ring

/-!
# Linear algebra for the norms of tensors

`inner P S T = Σ_{I,J} (Πₗ P (I l) (J l)) S I T J` (from `Ring.lean`, here with values in `ℝ`)
is the inner product of tensors induced by the inverse `P` of a Gram matrix `G`. It is positive
semidefinite, dominates the squares of the coefficients, does not depend on the basis in which
a multilinear form is written, and is bounded by `nᵏ C²` for forms of operator norm at most `C`.
-/

open Finset

namespace Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
namespace Shi

variable {n : ℕ}

/-! ### Helper lemmas -/

/-- `Σ_I Σ_J Πₗ F l (I l) (J l) = Πₗ Σ_a Σ_b F l a b`. -/
private theorem sum_sum_prod_eq {k : ℕ} (F : Fin k → Fin n → Fin n → ℝ) :
    ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n, ∏ l, F l (I l) (J l) =
      ∏ l, ∑ a, ∑ b, F l a b := by
  conv_rhs => rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Fintype.prod_sum]

/-- Swapping two pairs of sums. -/
private theorem sum4_comm {α : Type*} [Fintype α]
    (F : α → α → α → α → ℝ) :
    ∑ I, ∑ I', ∑ J, ∑ J', F I I' J J' = ∑ J, ∑ J', ∑ I, ∑ I', F I I' J J' := by
  calc ∑ I, ∑ I', ∑ J, ∑ J', F I I' J J' = ∑ I, ∑ J, ∑ I', ∑ J', F I I' J J' :=
        Finset.sum_congr rfl fun I _ => Finset.sum_comm
    _ = ∑ J, ∑ I, ∑ I', ∑ J', F I I' J J' := Finset.sum_comm
    _ = ∑ J, ∑ I, ∑ J', ∑ I', F I I' J J' :=
        Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun I _ => Finset.sum_comm
    _ = ∑ J, ∑ J', ∑ I, ∑ I', F I I' J J' :=
        Finset.sum_congr rfl fun J _ => Finset.sum_comm

/-- Transform each index of a tensor by the matrix `W`. -/
private def trW {k : ℕ} (W : Fin n → Fin n → ℝ) (S : (Fin k → Fin n) → ℝ) :
    (Fin k → Fin n) → ℝ :=
  fun C => ∑ I, (∏ l, W (C l) (I l)) * S I

private theorem inner_trW {k : ℕ} (P W : Fin n → Fin n → ℝ) (X Y : (Fin k → Fin n) → ℝ) :
    inner P (trW W X) (trW W Y) = inner (fun a b => ∑ c, ∑ d, W c a * P c d * W d b) X Y := by
  simp only [inner, trW]
  calc ∑ I : Fin k → Fin n, ∑ I' : Fin k → Fin n, (∏ l, P (I l) (I' l)) *
        (∑ J : Fin k → Fin n, (∏ l, W (I l) (J l)) * X J) *
        (∑ J' : Fin k → Fin n, (∏ l, W (I' l) (J' l)) * Y J')
      = ∑ I : Fin k → Fin n, ∑ I' : Fin k → Fin n, ∑ J : Fin k → Fin n, ∑ J' : Fin k → Fin n,
          (∏ l, (W (I l) (J l) * P (I l) (I' l) * W (I' l) (J' l))) * X J * Y J' := by
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => ?_
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J' _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        ring
    _ = ∑ J : Fin k → Fin n, ∑ J' : Fin k → Fin n, ∑ I : Fin k → Fin n, ∑ I' : Fin k → Fin n,
          (∏ l, (W (I l) (J l) * P (I l) (I' l) * W (I' l) (J' l))) * X J * Y J' := by
        exact sum4_comm _
    _ = ∑ J : Fin k → Fin n, ∑ J' : Fin k → Fin n,
          (∏ l, ∑ c, ∑ d, W c (J l) * P c d * W d (J' l)) * X J * Y J' := by
        refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
        rw [← sum_sum_prod_eq (fun l c d => W c (J l) * P c d * W d (J' l)),
          Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]

private theorem prod_ite_eq_fun {k : ℕ} (I J : Fin k → Fin n) :
    (∏ l, (if I l = J l then (1 : ℝ) else 0)) = if I = J then 1 else 0 := by
  by_cases h : I = J
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨l, hl⟩ : ∃ l, I l ≠ J l := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ l) (ite_eq_right hl)

private theorem inner_one {k : ℕ} (X Y : (Fin k → Fin n) → ℝ) :
    inner (fun a b => if a = b then (1 : ℝ) else 0) X Y = ∑ I, X I * Y I := by
  simp only [inner]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [prod_ite_eq_fun, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

private theorem inner_eq_sum_mul {k : ℕ} (P W : Fin n → Fin n → ℝ)
    (hW : ∀ a b, P a b = ∑ c, W c a * W c b) (X Y : (Fin k → Fin n) → ℝ) :
    inner P X Y = ∑ C, trW W X C * trW W Y C := by
  rw [← inner_one, inner_trW]
  congr 1
  funext a b
  rw [hW]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

private theorem inner_self_eq_sum_sq {k : ℕ} (P W : Fin n → Fin n → ℝ)
    (hW : ∀ a b, P a b = ∑ c, W c a * W c b) (X : (Fin k → Fin n) → ℝ) :
    inner P X X = ∑ C, trW W X C ^ 2 := by
  rw [inner_eq_sum_mul P W hW]
  simp only [sq]

private theorem inner_sq_le {k : ℕ} (P W : Fin n → Fin n → ℝ)
    (hW : ∀ a b, P a b = ∑ c, W c a * W c b) (X Y : (Fin k → Fin n) → ℝ) :
    inner P X Y ^ 2 ≤ inner P X X * inner P Y Y := by
  rw [inner_eq_sum_mul P W hW X Y, inner_self_eq_sum_sq P W hW X, inner_self_eq_sum_sq P W hW Y]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- A positive semidefinite real matrix is a sum of `n` squares (spectral theorem). -/
private theorem exists_sq_decomp' (P : Fin n → Fin n → ℝ) (hP : (Matrix.of P).PosSemidef) :
    ∃ W : Fin n → Fin n → ℝ, ∀ a b, P a b = ∑ c, W c a * W c b := by
  classical
  have hs := hP.1.spectral_theorem
  set U : Matrix (Fin n) (Fin n) ℝ := (hP.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    with hU
  refine ⟨fun k a => Real.sqrt (hP.1.eigenvalues k) * U a k, fun a b => ?_⟩
  have h1 : P a b = ∑ k, U a k * hP.1.eigenvalues k * U b k := by
    have h2 : P a b = Matrix.of P a b := rfl
    rw [h2]
    conv_lhs => rw [hs]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, U]
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := Real.mul_self_sqrt (hP.eigenvalues_nonneg k)
  calc U a k * hP.1.eigenvalues k * U b k
      = U a k * (Real.sqrt (hP.1.eigenvalues k) * Real.sqrt (hP.1.eigenvalues k)) * U b k := by
        rw [this]
    _ = _ := by ring

/-- The inner product of tensors is positive semidefinite. -/
theorem inner_self_nonneg {k : ℕ} (P : Fin n → Fin n → ℝ) (hP : (Matrix.of P).PosDef)
    (S : (Fin k → Fin n) → ℝ) : 0 ≤ inner P S S := by
  obtain ⟨W, hW⟩ := exists_sq_decomp' P hP.posSemidef
  rw [inner_self_eq_sum_sq P W hW]
  exact Finset.sum_nonneg fun C _ => sq_nonneg _

/-- Each coefficient is bounded by the norm: `S_J² ≤ |S|² Πₗ G_{J_l J_l}`. -/
theorem sq_le_inner {k : ℕ} (G P : Fin n → Fin n → ℝ) (hG : (Matrix.of G).PosDef)
    (hGP : ∀ i j, ∑ a, G i a * P a j = if i = j then 1 else 0)
    (S : (Fin k → Fin n) → ℝ) (J : Fin k → Fin n) :
    S J ^ 2 ≤ inner P S S * ∏ l, G (J l) (J l) := by
  classical
  have hGs : ∀ i j, G i j = G j i := fun i j => by
    have h := hG.1.apply j i
    simpa using h
  have hGPm : Matrix.of G * Matrix.of P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa using hGP i j
  have hPGm : Matrix.of P * Matrix.of G = 1 := mul_eq_one_comm.mp hGPm
  have hPinv : (Matrix.of G)⁻¹ = Matrix.of P := Matrix.inv_eq_right_inv hGPm
  have hPpos : (Matrix.of P).PosDef := hPinv ▸ hG.inv
  have hPG : ∀ i j, ∑ a, P i a * G a j = if i = j then 1 else 0 := fun i j => by
    have h := congrFun (congrFun hPGm i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa using h
  have hPGs : ∀ i j, ∑ a, P i a * G j a = if i = j then 1 else 0 := fun i j => by
    rw [← hPG i j]
    exact Finset.sum_congr rfl fun a _ => by rw [hGs j a]
  obtain ⟨W, hW⟩ := exists_sq_decomp' P hPpos.posSemidef
  have h1 : inner P S (fun I => ∏ l, G (J l) (I l)) = S J := by
    simp only [inner]
    have : ∀ I : Fin k → Fin n, ∑ I' : Fin k → Fin n, (∏ l, P (I l) (I' l)) * S I *
        (∏ l, G (J l) (I' l)) = S I * (if I = J then 1 else 0) := by
      intro I
      calc ∑ I' : Fin k → Fin n, (∏ l, P (I l) (I' l)) * S I * (∏ l, G (J l) (I' l))
          = S I * ∑ I' : Fin k → Fin n, ∏ l, (P (I l) (I' l) * G (J l) (I' l)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun I' _ => ?_
            rw [Finset.prod_mul_distrib]
            ring
        _ = S I * ∏ l, ∑ a, P (I l) a * G (J l) a := by
            rw [Fintype.prod_sum]
        _ = S I * (if I = J then 1 else 0) := by
            simp only [hPGs, prod_ite_eq_fun]
    rw [Finset.sum_congr rfl fun I _ => this I]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hG1 : ∀ j, ∑ a, ∑ b, P a b * G j a * G j b = G j j := fun j => by
    calc ∑ a, ∑ b, P a b * G j a * G j b = ∑ a, G j a * ∑ b, P a b * G b j := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hGs j b]; ring
      _ = ∑ a, G j a * (if a = j then 1 else 0) := by simp only [hPG]
      _ = G j j := by simp
  have h2 : inner P (fun I => ∏ l, G (J l) (I l)) (fun I => ∏ l, G (J l) (I l)) =
      ∏ l, G (J l) (J l) := by
    simp only [inner]
    calc ∑ I : Fin k → Fin n, ∑ I' : Fin k → Fin n, (∏ l, P (I l) (I' l)) *
          (∏ l, G (J l) (I l)) * (∏ l, G (J l) (I' l))
        = ∑ I : Fin k → Fin n, ∑ I' : Fin k → Fin n,
            ∏ l, (P (I l) (I' l) * G (J l) (I l) * G (J l) (I' l)) := by
          refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => ?_
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = ∏ l, ∑ a, ∑ b, P a b * G (J l) a * G (J l) b :=
          sum_sum_prod_eq (fun l a b => P a b * G (J l) a * G (J l) b)
      _ = ∏ l, G (J l) (J l) := by simp only [hG1]
  have h3 := inner_sq_le P W hW S (fun I => ∏ l, G (J l) (I l))
  rw [h1, h2] at h3
  exact h3

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The inverse Gram matrix of a basis with respect to a bilinear form. -/
noncomputable def gramInv (gf : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (f : Module.Basis (Fin n) ℝ E) :
    Fin n → Fin n → ℝ :=
  fun a b => (Matrix.of fun i j => gf (f i) (f j))⁻¹ a b

private theorem multilinear_expand {k : ℕ} (S : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => E) ℝ)
    (f : Fin n → E) (M : Fin n → Fin n → ℝ) (C : Fin k → Fin n) :
    S (fun l => ∑ a, M (C l) a • f a) =
      ∑ I : Fin k → Fin n, (∏ l, M (C l) (I l)) * S (fun l => f (I l)) := by
  rw [S.map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [S.map_smul_univ, smul_eq_mul]
  simp only [RingHom.id_apply]

private theorem gf_sum_smul (gf : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (f : Fin n → E) (c d : Fin n → ℝ) :
    gf (∑ a, c a • f a) (∑ b, d b • f b) = ∑ a, ∑ b, c a * d b * gf (f a) (f b) := by
  rw [LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.map_smul₂, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

private theorem gram_posDef' (gf : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsymm : ∀ v w, gf v w = gf w v)
    (hpos : ∀ v, v ≠ 0 → 0 < gf v v) (f : Module.Basis (Fin n) ℝ E) :
    (Matrix.of fun i j => gf (f i) (f j)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, hsymm]
  · have hne : (∑ i, x i • f i) ≠ 0 := by
      intro h
      apply hx
      funext i
      exact Fintype.linearIndependent_iff.mp f.linearIndependent x h i
    have h := hpos _ hne
    rw [gf_sum_smul] at h
    have e1 : dotProduct (star x) ((Matrix.of fun i j => gf (f i) (f j)).mulVec x) =
        ∑ i, ∑ j, x i * x j * gf (f i) (f j) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e1]
    exact h

private theorem sum_sum_eq_mul_apply (A M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    ∑ c, ∑ d, A a c * M c d * A b d = (A * M * A.transpose) a b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- The norm of a multilinear form does not depend on the basis. -/
theorem inner_basis_indep {k : ℕ} (gf : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsymm : ∀ v w, gf v w = gf w v)
    (hpos : ∀ v, v ≠ 0 → 0 < gf v v) (S : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => E) ℝ)
    (f f' : Module.Basis (Fin n) ℝ E) :
    inner (gramInv gf f) (fun I => S (fun l => f (I l))) (fun I => S (fun l => f (I l))) =
      inner (gramInv gf f') (fun I => S (fun l => f' (I l))) (fun I => S (fun l => f' (I l))) := by
  classical
  set A : Matrix (Fin n) (Fin n) ℝ := f.toMatrix f' with hA
  set B : Matrix (Fin n) (Fin n) ℝ := f'.toMatrix f with hB
  have hAB : A * B = 1 := f.toMatrix_mul_toMatrix_flip f'
  have hBA : B * A = 1 := f'.toMatrix_mul_toMatrix_flip f
  have hf' : ∀ c, f' c = ∑ a, A a c • f a := fun c => (f.sum_toMatrix_smul_self f' c).symm
  have hS : (fun I : Fin k → Fin n => S (fun l => f' (I l))) =
      trW (fun c a => A a c) (fun I => S (fun l => f (I l))) := by
    funext I
    simp only [hf']
    rw [multilinear_expand S f (fun c a => A a c) I]
    rfl
  rw [hS, inner_trW]
  congr 1
  funext a b
  set Gm : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => gf (f i) (f j) with hGm
  have hGm' : (Matrix.of fun i j => gf (f' i) (f' j)) = A.transpose * Gm * A := by
    ext i j
    rw [Matrix.of_apply, hf' i, hf' j, gf_sum_smul]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, hGm, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  have hinvA : A⁻¹ = B := Matrix.inv_eq_right_inv hAB
  have hinvAt : (A.transpose)⁻¹ = B.transpose := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.transpose_mul, hBA, Matrix.transpose_one]
  have hinv : (A.transpose * Gm * A)⁻¹ = B * Gm⁻¹ * B.transpose := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinvA, hinvAt, Matrix.mul_assoc]
  have hkey : A * (B * Gm⁻¹ * B.transpose) * A.transpose = Gm⁻¹ := by
    calc A * (B * Gm⁻¹ * B.transpose) * A.transpose
        = (A * B) * Gm⁻¹ * (A * B).transpose := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Gm⁻¹ := by rw [hAB, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  show Gm⁻¹ a b = ∑ c, ∑ d, A a c * (Matrix.of fun i j => gf (f' i) (f' j))⁻¹ c d * A b d
  rw [hGm', hinv, sum_sum_eq_mul_apply, hkey]

/-- A multilinear form of operator norm at most `C` has norm at most `nᵏ C²`. -/
theorem inner_le_of_bound {k : ℕ} (gf : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsymm : ∀ v w, gf v w = gf w v)
    (hpos : ∀ v, v ≠ 0 → 0 < gf v v) (S : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => E) ℝ)
    (f : Module.Basis (Fin n) ℝ E) (C : ℝ)
    (hS : ∀ v : Fin k → E, |S v| ≤ C * ∏ l, Real.sqrt (gf (v l) (v l))) :
    inner (gramInv gf f) (fun I => S (fun l => f (I l))) (fun I => S (fun l => f (I l))) ≤
      (n : ℝ) ^ k * C ^ 2 := by
  classical
  have hGpos := gram_posDef' gf hsymm hpos f
  set Gm : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => gf (f i) (f j) with hGm
  have hPm : Matrix.of (gramInv gf f) = Gm⁻¹ := by
    ext i j
    rfl
  have hPpos : (Matrix.of (gramInv gf f)).PosDef := by
    rw [hPm]; exact hGpos.inv
  obtain ⟨W, hW⟩ := exists_sq_decomp' (gramInv gf f) hPpos.posSemidef
  rw [inner_self_eq_sum_sq _ W hW]
  have htr : ∀ K : Fin k → Fin n, trW W (fun I => S (fun l => f (I l))) K =
      S (fun l => ∑ a, W (K l) a • f a) := by
    intro K
    rw [multilinear_expand S f W K]
    rfl
  have hdet : IsUnit Gm.det := (Matrix.isUnit_iff_isUnit_det Gm).mp hGpos.isUnit
  have hWm : Matrix.of W * Gm * (Matrix.of W).transpose = 1 := by
    have h1 : (Matrix.of W).transpose * Matrix.of W = Gm⁻¹ := by
      rw [← hPm]
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      rw [hW]
    have h2 : (Matrix.of W).transpose * (Matrix.of W * Gm) = 1 := by
      rw [← Matrix.mul_assoc, h1]
      exact Matrix.nonsing_inv_mul Gm hdet
    exact mul_eq_one_comm.mp h2
  have hu1 : ∀ c, gf (∑ a, W c a • f a) (∑ a, W c a • f a) = 1 := by
    intro c
    have h := congrFun (congrFun hWm c) c
    rw [Matrix.one_apply_eq] at h
    rw [← h, gf_sum_smul, ← sum_sum_eq_mul_apply]
    simp only [Matrix.of_apply, hGm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hbound : ∀ K : Fin k → Fin n, S (fun l => ∑ a, W (K l) a • f a) ^ 2 ≤ C ^ 2 := by
    intro K
    have h := hS (fun l => ∑ a, W (K l) a • f a)
    simp only [hu1, Real.sqrt_one, Finset.prod_const_one, mul_one] at h
    exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  calc ∑ K, trW W (fun I => S (fun l => f (I l))) K ^ 2
      ≤ ∑ _K : Fin k → Fin n, C ^ 2 :=
        Finset.sum_le_sum fun K _ => by rw [htr]; exact hbound K
    _ = (n : ℝ) ^ k * C ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ]

/-- Entries of the inverse of a uniformly positive matrix are bounded. -/
theorem abs_inv_le {G P : Fin n → Fin n → ℝ} (lam : ℝ) (hlam : 0 < lam)
    (hG : ∀ x : Fin n → ℝ, lam * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * G i j * x j)
    (hGP : ∀ i j, ∑ a, G i a * P a j = if i = j then 1 else 0) (a b : Fin n) :
    |P a b| ≤ 1 / lam := by
  have hq : ∑ i, ∑ j, P i b * G i j * P j b = P b b := by
    calc ∑ i, ∑ j, P i b * G i j * P j b = ∑ i, P i b * ∑ j, G i j * P j b := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ i, P i b * (if i = b then 1 else 0) := by simp only [hGP]
      _ = P b b := by simp
  have h1 := hG (fun i => P i b)
  rw [hq] at h1
  set s := ∑ i, P i b ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsingle : ∀ c, P c b ^ 2 ≤ s := fun c =>
    Finset.single_le_sum (f := fun i => P i b ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ c)
  have hls : 0 ≤ lam * s := mul_nonneg hlam.le hs0
  have h2 : (lam * s) ^ 2 ≤ s := le_trans (pow_le_pow_left₀ hls h1 2) (hsingle b)
  have h3 : lam ^ 2 * s ≤ 1 := by
    rcases hs0.lt_or_eq with hpos | hzero
    · have h4 : lam ^ 2 * s * s ≤ 1 * s := by nlinarith [h2]
      exact le_of_mul_le_mul_right h4 hpos
    · rw [← hzero]; simp
  have h4 : (lam * |P a b|) ^ 2 ≤ 1 := by
    rw [mul_pow, sq_abs]
    calc lam ^ 2 * P a b ^ 2 ≤ lam ^ 2 * s :=
          mul_le_mul_of_nonneg_left (hsingle a) (sq_nonneg lam)
      _ ≤ 1 := h3
  have h5 : lam * |P a b| ≤ 1 := by
    have h0 : 0 ≤ lam * |P a b| := mul_nonneg hlam.le (abs_nonneg _)
    nlinarith [h4]
  rw [le_div_iff₀ hlam]
  linarith [h5]

/-- Entries of a positive semidefinite symmetric matrix are bounded by its diagonal. -/
theorem abs_le_diag {G : Fin n → Fin n → ℝ} (hsymm : ∀ i j, G i j = G j i)
    (hG : ∀ x : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, x i * G i j * x j) (a b : Fin n) :
    |G a b| ≤ (G a a + G b b) / 2 := by
  have key : ∀ s t : ℝ,
      0 ≤ s * s * G a a + s * t * G a b + t * s * G b a + t * t * G b b := by
    intro s t
    have h := hG (fun i => (if i = a then s else 0) + (if i = b then t else 0))
    convert h using 1
    simp only [add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have h1 := key 1 1
  have h2 := key 1 (-1)
  rw [hsymm b a] at h1 h2
  rw [abs_le]
  constructor <;> linarith

end Shi
end Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
