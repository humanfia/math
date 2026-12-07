import Mathlib
import Submission.StandardCircleMoveKit

/-!
# Linear-algebra kit for the standard-circle piece kills

Three self-contained ingredients used by the concrete tube-to-birth-circle
comparison cobordisms:

* `backgroundEquiv_swap_apply` — for the concrete backgrounds actually used
  (the tube/Hopf background `e₀` and the compact-birth background `e_last`),
  the abstract `backgroundEquiv` is literally the transposition of the first
  and last output coordinates;
* `rotToAux_mulVec_ortho` and `rotTo_uPt_mulVec` — the closed action
  formula of the canonical plane rotation between two coordinate directions;
* `normSq_toCLM` — special-orthogonal matrices preserve the polynomial
  squared norm;
* `blockMatrix`/`blockSO` — the signed-cyclic transverse block, with its
  special-orthogonality certified through `Matrix.det_permutation` and
  `sign_finRotate`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace Submission
namespace PieceKill

open Set Function Metric Matrix
open scoped RealInnerProductSpace

/-! ## The background equivalence is a row transposition -/

theorem backgroundEquiv_swap_apply {k : ℕ}
    (c₁ c₂ : EuclideanSpace ℝ (Fin (k + 2)))
    (h₁c : ∀ i, c₁ i = if i = 0 then 1 else 0)
    (h₂c : ∀ i, c₂ i = if i = Fin.last (k + 1) then 1 else 0)
    (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) (y : EuclideanSpace ℝ (Fin (k + 2)))
    (i : Fin (k + 2)) :
    backgroundEquiv c₁ c₂ h₁ h₂ y i =
      if i = 0 then y (Fin.last (k + 1))
      else if i = Fin.last (k + 1) then y 0 else y i := by
  classical
  have hlast0 : (Fin.last (k + 1) : Fin (k + 2)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  -- norms are one
  have hsum₁ : (∑ j, ‖c₁ j‖ ^ 2) = 1 := by
    have hpt : ∀ j : Fin (k + 2), ‖c₁ j‖ ^ 2 =
        (if j = (0 : Fin (k + 2)) then (1 : ℝ) else 0) := by
      intro j
      rw [h₁c j]
      by_cases hj : j = 0
      · simp [hj]
      · simp [hj]
    rw [Finset.sum_congr rfl fun j _ => hpt j]
    simp
  have hsum₂ : (∑ j, ‖c₂ j‖ ^ 2) = 1 := by
    have hpt : ∀ j : Fin (k + 2), ‖c₂ j‖ ^ 2 =
        (if j = Fin.last (k + 1) then (1 : ℝ) else 0) := by
      intro j
      rw [h₂c j]
      by_cases hj : j = Fin.last (k + 1)
      · simp [hj]
      · simp [hj]
    rw [Finset.sum_congr rfl fun j _ => hpt j]
    simp
  have hn₁ : ‖c₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq, hsum₁]
    exact Real.sqrt_one
  have hn₂ : ‖c₂‖ = 1 := by
    rw [EuclideanSpace.norm_eq, hsum₂]
    exact Real.sqrt_one
  have hscale : backgroundScale c₁ c₂ = 1 := by
    rw [backgroundScale, hn₁, hn₂]
    norm_num
  have hfact := backgroundEquiv_eq_scale_trans_reflection c₁ c₂ h₁ h₂
  have hscaleApply : ∀ z : EuclideanSpace ℝ (Fin (k + 2)),
      positiveScaleEquiv (backgroundScale c₁ c₂)
        (backgroundScale_pos_F h₁ h₂) z = z := by
    intro z
    rw [positiveScaleEquiv_apply, hscale, one_smul]
  have hdiff : backgroundDifference c₁ c₂ h₁ h₂ = c₁ - c₂ := by
    rw [backgroundDifference, hscaleApply]
  -- the split of `y`
  set r : EuclideanSpace ℝ (Fin (k + 2)) :=
    y - y 0 • c₁ - y (Fin.last (k + 1)) • c₂ with hrdef
  have hsplit : y = y 0 • c₁ + y (Fin.last (k + 1)) • c₂ + r := by
    rw [hrdef]
    abel
  have hr0 : r 0 = 0 := by
    rw [hrdef]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [h₁c 0, h₂c 0, ite_eq_left rfl, ite_eq_right (Ne.symm hlast0)]
    ring
  have hrlast : r (Fin.last (k + 1)) = 0 := by
    rw [hrdef]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [h₁c (Fin.last (k + 1)), h₂c (Fin.last (k + 1)),
      ite_eq_right hlast0, ite_eq_left rfl]
    ring
  have hrmem : r ∈ (ℝ ∙ (c₁ - c₂))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hexp : (inner ℝ (c₁ - c₂) r : ℝ) =
        ∑ j, (c₁ - c₂) j * r j := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ => by
        simp [RCLike.inner_apply, mul_comm]
    rw [hexp]
    have hterm : ∀ j : Fin (k + 2), (c₁ - c₂) j * r j =
        (if j = (0 : Fin (k + 2)) then r j else 0) -
          (if j = Fin.last (k + 1) then r j else 0) := by
      intro j
      rw [PiLp.sub_apply, h₁c j, h₂c j]
      by_cases hj0 : j = 0
      · subst hj0
        rw [ite_eq_left rfl, ite_eq_right (Ne.symm hlast0), ite_eq_left rfl,
          ite_eq_right (Ne.symm hlast0)]
        ring
      · by_cases hjl : j = Fin.last (k + 1)
        · subst hjl
          rw [ite_eq_right hj0, ite_eq_left rfl, ite_eq_right hj0, ite_eq_left rfl]
          ring
        · rw [ite_eq_right hj0, ite_eq_right hjl, ite_eq_right hj0, ite_eq_right hjl]
          ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib]
    rw [Finset.sum_ite_eq' Finset.univ (0 : Fin (k + 2)) (fun j => r j),
      Finset.sum_ite_eq' Finset.univ (Fin.last (k + 1)) (fun j => r j)]
    simp [hr0, hrlast]
  -- congruence for reflections over propositionally equal subspaces
  have hrefl_congr : ∀ (K K' : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2))))
      [K.HasOrthogonalProjection] [K'.HasOrthogonalProjection], K = K' →
      ∀ z : EuclideanSpace ℝ (Fin (k + 2)),
        K.reflection z = K'.reflection z := by
    intro K K' _ _ hKK z
    subst hKK
    rfl
  have hrefl_eq : ∀ z : EuclideanSpace ℝ (Fin (k + 2)),
      backgroundReflection c₁ c₂ h₁ h₂ z =
        Submodule.reflection (ℝ ∙ (c₁ - c₂))ᗮ z := by
    intro z
    have hKK : (ℝ ∙ (backgroundDifference c₁ c₂ h₁ h₂))ᗮ =
        (ℝ ∙ (c₁ - c₂))ᗮ := by rw [hdiff]
    exact hrefl_congr _ _ hKK z
  -- the three reflection values
  have hreflc₁ : backgroundReflection c₁ c₂ h₁ h₂ c₁ = c₂ := by
    rw [hrefl_eq]
    exact Submodule.reflection_sub (by rw [hn₁, hn₂])
  have hspan : ((ℝ ∙ (c₂ - c₁))ᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2)))) =
      (ℝ ∙ (c₁ - c₂))ᗮ := by
    have hneg : c₂ - c₁ = -(c₁ - c₂) := by abel
    rw [hneg]
    have hset : ({-(c₁ - c₂)} : Set (EuclideanSpace ℝ (Fin (k + 2)))) =
        -({c₁ - c₂} : Set (EuclideanSpace ℝ (Fin (k + 2)))) := by
      simp
    rw [hset, Submodule.span_neg]
  have hreflc₂ : backgroundReflection c₁ c₂ h₁ h₂ c₂ = c₁ := by
    rw [hrefl_eq]
    have h := Submodule.reflection_sub
      (v := c₂) (w := c₁) (by rw [hn₁, hn₂])
    rw [hrefl_congr _ _ hspan c₂] at h
    exact h
  have hreflr : backgroundReflection c₁ c₂ h₁ h₂ r = r := by
    rw [hrefl_eq]
    exact Submodule.reflection_mem_subspace_eq_self hrmem
  -- assemble
  have happ : backgroundEquiv c₁ c₂ h₁ h₂ y =
      y 0 • c₂ + y (Fin.last (k + 1)) • c₁ + r := by
    have h1 : backgroundEquiv c₁ c₂ h₁ h₂ y =
        backgroundReflection c₁ c₂ h₁ h₂ y := by
      rw [hfact, ContinuousLinearEquiv.trans_apply, hscaleApply]
      rfl
    rw [h1]
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, map_smul, map_smul, hreflc₁, hreflc₂, hreflr]
  rw [happ]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [h₁c i, h₂c i]
  by_cases hi0 : i = 0
  · subst hi0
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hlast0), ite_eq_left rfl]
    rw [hr0]
    ring
  · by_cases hil : i = Fin.last (k + 1)
    · subst hil
      rw [ite_eq_right hlast0, ite_eq_left rfl, ite_eq_right hlast0, ite_eq_left rfl]
      rw [hrlast]
      ring
    · rw [ite_eq_right hil, ite_eq_right hi0, ite_eq_right hi0, ite_eq_right hil]
      rw [hrdef]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [h₁c i, h₂c i, ite_eq_right hi0, ite_eq_right hil]
      ring

/-! ## Closed action formula for canonical coordinate-plane rotations -/

theorem rotToAux_mulVec_ortho {n : ℕ} {u v : Fin n → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0)
    (w : Fin n → ℝ) :
    rotToAux u v *ᵥ w =
      w + (u ⬝ᵥ w) • (v - u) - (v ⬝ᵥ w) • (u + v) := by
  have hs : (u + v) ⬝ᵥ (u + v) = 2 := by
    rw [add_dotProduct_add hu hv, huv]
    ring
  rw [rotToAux, ← Matrix.mulVec_mulVec, reflMatrix_mulVec,
    reflMatrix_mulVec, hu, hs]
  have hexp : (u + v) ⬝ᵥ (w - (2 / 1 * (u ⬝ᵥ w)) • u) =
      v ⬝ᵥ w - u ⬝ᵥ w := by
    rw [dotProduct_sub, add_dotProduct, add_dotProduct,
      dotProduct_smul, dotProduct_smul, hu, dotProduct_comm v u, huv]
    simp only [smul_eq_mul]
    ring
  rw [hexp]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ## Special-orthogonal matrices preserve the polynomial squared norm -/

theorem ofLp_toCLM {k : ℕ} (A : SOGroup k) (x : EuclideanSpace ℝ (Fin k)) :
    WithLp.ofLp (SOFrameGauge.toCLM A x) =
      (A : Matrix (Fin k) (Fin k) ℝ) *ᵥ WithLp.ofLp x := by
  funext i
  rw [Matrix.mulVec]
  exact SOFrameGauge.toCLM_apply_coord A x i

theorem normSq_dotProduct {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    CompactBirth.normSq x = WithLp.ofLp x ⬝ᵥ WithLp.ofLp x := by
  rw [CompactBirth.normSq, dotProduct]
  exact Finset.sum_congr rfl fun i _ => sq (x i)

theorem normSq_toCLM {k : ℕ} (A : SOGroup k)
    (x : EuclideanSpace ℝ (Fin k)) :
    CompactBirth.normSq (SOFrameGauge.toCLM A x) = CompactBirth.normSq x := by
  have hmem := A.2
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hmem
  have horth : (A : Matrix (Fin k) (Fin k) ℝ)ᵀ *
      (A : Matrix (Fin k) (Fin k) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hmem.1
  rw [normSq_dotProduct, normSq_dotProduct, ofLp_toCLM]
  set xf := WithLp.ofLp x
  set M := (A : Matrix (Fin k) (Fin k) ℝ) with hM
  have h1 : M *ᵥ xf ⬝ᵥ (M *ᵥ xf) = ((M *ᵥ xf) ᵥ* M) ⬝ᵥ xf :=
    Matrix.dotProduct_mulVec _ _ _
  have h2 : M *ᵥ xf = xf ᵥ* Mᵀ := by
    rw [Matrix.vecMul_transpose]
  have h3 : (M *ᵥ xf) ᵥ* M = xf ᵥ* (Mᵀ * M) := by
    rw [h2, Matrix.vecMul_vecMul]
  rw [h1, h3, horth, Matrix.vecMul_one]

/-! ## Coordinate points on the unit sphere and their rotations -/

/-- The coordinate unit vector as a sphere point. -/
def uPt {N : ℕ} (j : Fin N) : UnitSphere (EuclideanSpace ℝ (Fin N)) :=
  ⟨EuclideanSpace.single j 1, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_single]
    norm_num⟩

theorem coords_uPt {N : ℕ} (j : Fin N) :
    coords (uPt j) = (Pi.single j 1 : Fin N → ℝ) := by
  funext i
  show (EuclideanSpace.single j (1 : ℝ)) i =
    (Pi.single j 1 : Fin N → ℝ) i
  rw [EuclideanSpace.single_apply, Pi.single_apply]

theorem single_dot {N : ℕ} (j : Fin N) (w : Fin N → ℝ) :
    (Pi.single j 1 : Fin N → ℝ) ⬝ᵥ w = w j := by
  rw [dotProduct]
  have hpt : ∀ i : Fin N, (Pi.single j 1 : Fin N → ℝ) i * w i =
      if i = j then w i else 0 := by
    intro i
    rw [Pi.single_apply]
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h, one_mul]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  rw [Finset.sum_congr rfl fun i _ => hpt i]
  rw [Finset.sum_ite_eq' Finset.univ j (fun i => w i)]
  simp

theorem single_dot_single {N : ℕ} (p q : Fin N) :
    (Pi.single p 1 : Fin N → ℝ) ⬝ᵥ (Pi.single q 1 : Fin N → ℝ) =
      if p = q then 1 else 0 := by
  rw [single_dot, Pi.single_apply]

/-- Action of the canonical rotation between two coordinate directions. -/
theorem rotTo_uPt_mulVec {N : ℕ} {p q : Fin N} (hpq : p ≠ q)
    (w : Fin N → ℝ) :
    ((rotTo (uPt p) (uPt q) : SOGroup N) :
        Matrix (Fin N) (Fin N) ℝ) *ᵥ w =
      fun j => if j = p then -w q else if j = q then w p else w j := by
  have hlt : (-1 : ℝ) < coords (uPt p) ⬝ᵥ coords (uPt q) := by
    rw [coords_uPt, coords_uPt, single_dot_single, ite_eq_right hpq]
    norm_num
  rw [rotTo_coe hlt, coords_uPt, coords_uPt]
  rw [rotToAux_mulVec_ortho
    (by rw [single_dot_single, ite_eq_left rfl])
    (by rw [single_dot_single, ite_eq_left rfl])
    (by rw [single_dot_single, ite_eq_right hpq])]
  rw [single_dot, single_dot]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
  by_cases hip : i = p
  · have h1 : (if i = q then (1 : ℝ) else 0) = 0 :=
      ite_eq_right (by rw [hip]; exact hpq)
    have h2 : (if i = p then (1 : ℝ) else 0) = 1 := ite_eq_left hip
    rw [h1, h2, ite_eq_left hip, hip]
    ring
  · by_cases hiq : i = q
    · have h1 : (if i = p then (1 : ℝ) else 0) = 0 := ite_eq_right hip
      have h2 : (if i = q then (1 : ℝ) else 0) = 1 := ite_eq_left hiq
      rw [h1, h2, ite_eq_right hip, ite_eq_left hiq, hiq]
      ring
    · have h1 : (if i = p then (1 : ℝ) else 0) = 0 := ite_eq_right hip
      have h2 : (if i = q then (1 : ℝ) else 0) = 0 := ite_eq_right hiq
      rw [h1, h2, ite_eq_right hip, ite_eq_right hiq]
      ring

/-! ## The signed cyclic transverse block -/

variable (m : ℕ)

/-- Row-sign vector with the determinant-correcting sign folded into row
zero. -/
def blockEta (η : Fin (m + 1) → ℝ) (ε : ℝ) : Fin (m + 1) → ℝ :=
  fun i => if i = 0 then ε * η i else η i

/-- The signed cyclic matrix: row `i` reads entry `finRotate i` with sign
`blockEta i`. -/
def blockMatrix (η : Fin (m + 1) → ℝ) (ε : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j =>
    if j = finRotate (m + 1) i then blockEta m η ε i else 0

theorem blockMatrix_apply (η : Fin (m + 1) → ℝ) (ε : ℝ) (i j : Fin (m + 1)) :
    blockMatrix m η ε i j =
      if j = finRotate (m + 1) i then blockEta m η ε i else 0 := rfl

theorem blockEta_sq {η : Fin (m + 1) → ℝ} {ε : ℝ}
    (hη : ∀ j, η j = 1 ∨ η j = -1) (hε : ε = 1 ∨ ε = -1) (i : Fin (m + 1)) :
    blockEta m η ε i * blockEta m η ε i = 1 := by
  rw [blockEta]
  by_cases hi : i = 0
  · rw [ite_eq_left hi]
    rcases hη i with h | h <;> rcases hε with h' | h' <;>
      rw [h, h'] <;> norm_num
  · rw [ite_eq_right hi]
    rcases hη i with h | h <;> rw [h] <;> norm_num

theorem blockMatrix_mem {η : Fin (m + 1) → ℝ} {ε : ℝ}
    (hη : ∀ j, η j = 1 ∨ η j = -1) (hε : ε = 1 ∨ ε = -1)
    (hprod : ε * ∏ j, η j = (-1) ^ m) :
    blockMatrix m η ε ∈ Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ := by
  classical
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i k
    rw [Matrix.mul_apply]
    have hterm : ∀ j : Fin (m + 1),
        blockMatrix m η ε i j * (blockMatrix m η ε)ᵀ j k =
        if j = finRotate (m + 1) i then
          (blockEta m η ε i *
            (if finRotate (m + 1) i = finRotate (m + 1) k then
              blockEta m η ε k else 0))
        else 0 := by
      intro j
      rw [Matrix.transpose_apply, blockMatrix_apply, blockMatrix_apply]
      by_cases hj : j = finRotate (m + 1) i
      · subst hj
        rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right hj, ite_eq_right hj, zero_mul]
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    rw [Finset.sum_ite_eq' Finset.univ (finRotate (m + 1) i)
      (fun _ => blockEta m η ε i *
        (if finRotate (m + 1) i = finRotate (m + 1) k then
          blockEta m η ε k else 0))]
    simp only [Finset.mem_univ, ite_true]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left rfl, blockEta_sq m hη hε, Matrix.one_apply_eq]
    · rw [ite_eq_right (fun h => hik ((finRotate (m + 1)).injective h)),
        mul_zero, Matrix.one_apply_ne hik]
  · -- determinant
    have hfact : blockMatrix m η ε =
        Matrix.diagonal (blockEta m η ε) *
          Equiv.Perm.permMatrix ℝ (finRotate (m + 1)) := by
      ext i j
      rw [blockMatrix_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single i]
      · rw [Matrix.diagonal_apply_eq]
        rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
          Equiv.toPEquiv_apply]
        by_cases hj : j = finRotate (m + 1) i
        · rw [ite_eq_left hj, ite_eq_left (Option.mem_some_iff.mpr hj.symm), mul_one]
        · rw [ite_eq_right hj,
            ite_eq_right (fun hmem => hj ((Option.mem_some_iff.mp hmem).symm)),
            mul_zero]
      · intro b _ hb
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hbprod : (∏ i, blockEta m η ε i) = ε * ∏ j, η j := by
      rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem
        (Finset.mem_univ (0 : Fin (m + 1))) (blockEta m η ε),
        Finset.prod_eq_mul_prod_sdiff_singleton_of_mem
        (Finset.mem_univ (0 : Fin (m + 1))) η]
      have h0 : blockEta m η ε 0 = ε * η 0 := by
        show (if (0 : Fin (m + 1)) = 0 then ε * η 0 else η 0) = ε * η 0
        rw [ite_eq_left rfl]
      have hrest : ∏ i ∈ Finset.univ \ {(0 : Fin (m + 1))},
          blockEta m η ε i =
          ∏ i ∈ Finset.univ \ {(0 : Fin (m + 1))}, η i := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
        show (if i = 0 then ε * η i else η i) = η i
        rw [ite_eq_right hi.2]
      rw [h0, hrest]
      ring
    have hsign : ((Equiv.Perm.sign (finRotate (m + 1)) : ℤ) : ℝ) =
        (-1) ^ m := by
      rw [sign_finRotate, Nat.add_sub_cancel]
      push_cast
      ring
    rw [hfact, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_permutation, hbprod, hprod, hsign, ← pow_add]
    exact Even.neg_one_pow ⟨m, rfl⟩

/-- The signed cyclic block as a special-orthogonal group element. -/
def blockSO (η : Fin (m + 1) → ℝ) (ε : ℝ)
    (hη : ∀ j, η j = 1 ∨ η j = -1) (hε : ε = 1 ∨ ε = -1)
    (hprod : ε * ∏ j, η j = (-1) ^ m) : SOGroup (m + 1) :=
  ⟨blockMatrix m η ε, blockMatrix_mem m hη hε hprod⟩

end PieceKill
end Submission
