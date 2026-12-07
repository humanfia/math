import Submission.Lib.FramedMonopole

/-! # Smooth spin frames for unit three-dimensional Clifford covectors

Adapted from: here:o008

The Clifford projection and its quadratic identities come from x0017's SpinorLift.lean.
-/

noncomputable section

namespace Submission.Lib.SpinorFrame

open Set Metric
open scoped ContDiff

/-- Transport a nonzero vector through a smooth family of projections on a closed ball.
Uniform continuity makes successive projections injective on the preceding range along
one common radial subdivision. The resulting section is smooth at the boundary too. -/
theorem smooth_section_of_projections
    {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {R : ℝ} (hR : 0 < R)
    (P : X → V →L[ℝ] V) (hs : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ P x)
    (hid : ∀ x ∈ closedBall 0 R, ∀ v, P x (P x v) = P x v)
    {v₀ : V} (hv : v₀ ≠ 0) (hfix : P 0 v₀ = v₀) :
    ∃ s : X → V, ∀ x ∈ closedBall 0 R,
      ContDiffAt ℝ ∞ s x ∧ s x ≠ 0 ∧ P x (s x) = s x := by
  have hc : ContinuousOn P (closedBall 0 R) := fun x hx => (hs x hx).continuousAt.continuousWithinAt
  obtain ⟨δ, hδ, hclose⟩ := uniformContinuousOn_iff.mp
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous hc) 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
  have hNpos : 0 < (N : ℝ) := (div_pos hR hδ).trans hN
  have hstep : R / N < δ := (div_lt_iff₀ hNpos).2 (by linarith [(div_lt_iff₀ hδ).1 hN])
  let t (k : ℕ) : ℝ := k / (N : ℝ)
  have hmem (k : ℕ) (hk : k ≤ N) (x : X) (hx : x ∈ closedBall 0 R) :
      t k • x ∈ closedBall 0 R := by
    have ht : t k ≤ 1 := (div_le_one hNpos).2 (by exact_mod_cast hk)
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ t k by dsimp [t]; positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hx
  have hsec (k : ℕ) (hk : k ≤ N) : ∃ s : X → V, ∀ x ∈ closedBall 0 R,
      ContDiffAt ℝ ∞ s x ∧ s x ≠ 0 ∧ P (t k • x) (s x) = s x := by
    induction k with
    | zero => exact ⟨fun _ => v₀, fun x _ => ⟨contDiffAt_const, hv, by simpa [t] using hfix⟩⟩
    | succ k ih =>
      obtain ⟨s, h⟩ := ih (Nat.le_of_succ_le hk)
      refine ⟨fun x => P (t (k + 1) • x) (s x), ?_⟩
      intro x hx
      obtain ⟨hsx, hn, hf⟩ := h x hx
      have hy := hmem (k + 1) hk x hx
      have hz := hmem k (Nat.le_of_succ_le hk) x hx
      have hd : dist (t (k + 1) • x) (t k • x) < δ := by
        rw [dist_eq_norm, ← sub_smul, norm_smul]
        have ht : t (k + 1) - t k = (N : ℝ)⁻¹ := by push_cast [t]; ring
        rw [ht, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
        calc
          _ ≤ (N : ℝ)⁻¹ * R := by gcongr; exact mem_closedBall_zero_iff.mp hx
          _ = R / N := by ring
          _ < δ := hstep
      have hdist := hclose _ hy _ hz hd
      rw [dist_eq_norm] at hdist
      refine ⟨((hs _ hy).comp x (contDiffAt_const.smul contDiffAt_id)).clm_apply hsx, ?_,
        hid _ hy _⟩
      intro he
      have hb := ((P (t (k + 1) • x) - P (t k • x)).le_opNorm (s x)).trans_lt
        (mul_lt_mul_of_pos_right hdist (norm_pos_iff.mpr hn))
      simp only [sub_apply, he, hf, zero_sub, norm_neg, one_mul] at hb
      exact lt_irrefl _ hb
  simpa [t, div_self hNpos.ne'] using hsec N le_rfl


open Submission.Lib.FramedMonopole

private theorem smooth_ofReal : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) :=
  Complex.ofRealCLM.contDiff

private theorem smooth_star : ContDiff ℝ ∞ (star : ℂ → ℂ) :=
  Complex.conjCLE.contDiff

private theorem smooth_complex_re : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
private theorem smooth_complex_im : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff

attribute [local fun_prop] smooth_ofReal smooth_star smooth_complex_re smooth_complex_im

/-- Identity plus Clifford multiplication by -i times the covector n. For unit n this
is twice the orthogonal projection onto its positive eigenline. -/
def twicePositiveSpinor (n : Fin 3 → ℝ) (s : Spinor) : Spinor :=
  ((1 + (n 0 : ℂ)) * s.1 + ((n 2 : ℂ) + Complex.I * n 1) * s.2,
   ((n 2 : ℂ) - Complex.I * n 1) * s.1 + (1 - (n 0 : ℂ)) * s.2)

theorem projected_norm (n : Fin 3 → ℝ) (s : Spinor) :
    realPair (twicePositiveSpinor n s) (twicePositiveSpinor n s) =
      (1 + ∑ j, n j ^ 2) * realPair s s + 2 * ∑ j, n j * moment j s := by
  norm_num [twicePositiveSpinor, Fin.sum_univ_succ, moment, cliff, realPair,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, smul_eq_mul]
  ring

theorem projected_moment (n : Fin 3 → ℝ) (s : Spinor) (j : Fin 3) :
    moment j (twicePositiveSpinor n s) =
      2 * n j * (realPair s s + ∑ k, n k * moment k s) + (1 - ∑ k, n k ^ 2) * moment j s := by
  fin_cases j <;> norm_num [twicePositiveSpinor, Fin.sum_univ_succ, moment, cliff, realPair,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, smul_eq_mul] <;> ring

theorem realPair_smul_self (t : ℝ) (s : Spinor) :
    realPair (t • s) (t • s) = t ^ 2 * realPair s s := by
  simp [realPair, Complex.add_re, Complex.mul_re]
  ring

theorem moment_real_smul (t : ℝ) (s : Spinor) (j : Fin 3) :
    moment j (t • s) = t ^ 2 * moment j s := by
  fin_cases j <;> norm_num [moment, cliff, realPair, Complex.add_re, Complex.mul_re,
    Complex.mul_im, smul_eq_mul] <;> ring

/-- Positive Clifford projection as an operator, smooth in the covector. -/
def positiveSpinorMap (n : Fin 3 → ℝ) : Spinor →L[ℝ] Spinor :=
  let f := ContinuousLinearMap.fst ℝ ℂ ℂ
  let g := ContinuousLinearMap.snd ℝ ℂ ℂ
  (2 : ℝ)⁻¹ •
    (((1 + (n 0 : ℂ)) • f + ((n 2 : ℂ) + Complex.I * n 1) • g).prod
      (((n 2 : ℂ) - Complex.I * n 1) • f + (1 - (n 0 : ℂ)) • g))

theorem positiveSpinorMap_apply (n : Fin 3 → ℝ) (s : Spinor) :
    positiveSpinorMap n s = (2 : ℝ)⁻¹ • twicePositiveSpinor n s := rfl

theorem contDiff_positiveSpinorMap : ContDiff ℝ ∞ positiveSpinorMap := by
  have h : ContDiff ℝ ∞ (fun p : (Spinor →L[ℝ] ℂ) × (Spinor →L[ℝ] ℂ) => p.1.prod p.2) :=
    (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Spinor) (F := ℂ) (G := ℂ) ℝ).toContinuousLinearEquiv.contDiff
  let f := ContinuousLinearMap.fst ℝ ℂ ℂ
  let g := ContinuousLinearMap.snd ℝ ℂ ℂ
  let rows (n : Fin 3 → ℝ) :=
    ((1 + (n 0 : ℂ)) • f + ((n 2 : ℂ) + Complex.I * n 1) • g,
     ((n 2 : ℂ) - Complex.I * n 1) • f + (1 - (n 0 : ℂ)) • g)
  have hr : ContDiff ℝ ∞ rows := by unfold rows; fun_prop
  exact (h.comp hr).const_smul (2 : ℝ)⁻¹

theorem positiveSpinorMap_idempotent {n : Fin 3 → ℝ} (hn : ∑ j, n j ^ 2 = 1) (s : Spinor) :
    positiveSpinorMap n (positiveSpinorMap n s) = positiveSpinorMap n s := by
  simp [Fin.sum_univ_succ] at hn
  have hc : (n 0 : ℂ) ^ 2 + ((n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2) = 1 := by exact_mod_cast hn
  apply Prod.ext
  · simp [positiveSpinorMap_apply, twicePositiveSpinor, Complex.real_smul]
    linear_combination (norm := (ring_nf; simp [Complex.I_sq])) s.1 / 4 * hc
  · simp [positiveSpinorMap_apply, twicePositiveSpinor, Complex.real_smul]
    linear_combination (norm := (ring_nf; simp [Complex.I_sq])) s.2 / 4 * hc

private theorem positiveSpinorMap_nonzero_vector (n : Fin 3 → ℝ) :
    ∃ s, positiveSpinorMap n s ≠ 0 := by
  by_contra! h
  have h₁ := congrArg Prod.fst (h (1, 0))
  have h₂ := congrArg Prod.snd (h (0, 1))
  simp [positiveSpinorMap_apply, twicePositiveSpinor, Complex.real_smul] at h₁ h₂
  rw [← sub_eq_zero.mp h₂] at h₁
  norm_num at h₁

theorem realPair_self_eq_sq_norms (s : Spinor) : realPair s s = ‖s.1‖ ^ 2 + ‖s.2‖ ^ 2 := by
  simp [realPair, ← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]

private theorem realPair_self_pos {s : Spinor} (hs : s ≠ 0) : 0 < realPair s s := by
  rw [realPair_self_eq_sq_norms]
  by_contra! h
  exact hs (Prod.ext (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖s.2‖]))
    (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖s.1‖])))

private theorem positiveSpinorMap_moment {n : Fin 3 → ℝ} (hn : ∑ j, n j ^ 2 = 1)
    {s : Spinor} (hs : positiveSpinorMap n s = s) (j : Fin 3) :
    moment j s = n j * realPair s s := by
  rw [← hs, positiveSpinorMap_apply, moment_real_smul, realPair_smul_self,
    projected_norm, projected_moment, hn]
  ring

/-- The unit Clifford eigenspinor on the whole ball, with the prescribed Hopf image. -/
theorem smooth_unit_spinor_lift
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] {R : ℝ}
    (hR : 0 < R) (n : X → Fin 3 → ℝ) (hs : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ n x)
    (hn : ∀ x ∈ closedBall 0 R, ∑ j, n x j ^ 2 = 1) :
    ∃ z : X → Spinor, ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ z x ∧
      realPair (z x) (z x) = 1 ∧ ∀ j, moment j (z x) = n x j := by
  have h₀ : (0 : X) ∈ closedBall 0 R := mem_closedBall_self hR.le
  obtain ⟨v, hv⟩ := positiveSpinorMap_nonzero_vector (n 0)
  obtain ⟨s, h⟩ := smooth_section_of_projections hR (fun x => positiveSpinorMap (n x))
    (fun x hx => contDiff_positiveSpinorMap.contDiffAt.comp x (hs x hx))
    (fun x hx => positiveSpinorMap_idempotent (hn x hx)) hv
    (positiveSpinorMap_idempotent (hn 0 h₀) v)
  let L (x : X) := realPair (s x) (s x)
  refine ⟨fun x => (Real.sqrt (L x))⁻¹ • s x, ?_⟩
  intro x hx
  obtain ⟨hsm, hne, hfix⟩ := h x hx
  have hL : 0 < L x := realPair_self_pos hne
  have hsqrt := Real.sqrt_pos.mpr hL
  have hLs : ContDiffAt ℝ ∞ L x := by
    have hc : ContDiffAt ℝ ∞ (fun y => star (s y).1 * (s y).1 + star (s y).2 * (s y).2) x := by
      fun_prop
    exact Complex.reCLM.contDiff.contDiffAt.comp x hc
  have hone : (Real.sqrt (L x))⁻¹ ^ 2 * L x = 1 := by
    rw [inv_pow, Real.sq_sqrt hL.le, inv_mul_cancel₀ hL.ne']
  refine ⟨((hLs.sqrt hL.ne').inv hsqrt.ne').smul hsm, ?_, ?_⟩
  · rw [realPair_smul_self]
    exact hone
  · intro j
    rw [moment_real_smul, positiveSpinorMap_moment (hn x hx) hfix]
    change _ * (n x j * L x) = _
    rw [mul_left_comm, hone, mul_one]



/-- Change from the contact spin frame to the reference frame. Its columns are the
chosen unit spinor and its orthogonal quaternionic partner. -/
def fromContact (z s : Spinor) : Spinor :=
  (z.1 * s.1 - star z.2 * s.2, z.2 * s.1 + star z.1 * s.2)

/-- The adjoint change of spin frame. -/
def toContact (z s : Spinor) : Spinor :=
  (star z.1 * s.1 + star z.2 * s.2, -z.2 * s.1 + z.1 * s.2)

/-- Rows are the three physical directions of the chosen frame written in the
reference frame. The zeroth row is the Hopf image of the first spinor column. -/
def axes (z : Spinor) (i j : Fin 3) : ℝ :=
  if i = 0 then moment j z else
    let t := (toContact z (cliff j z)).2
    if i = 1 then t.re else t.im

theorem smooth_fromContact : ContDiff ℝ ∞ (fun p : Spinor × Spinor => fromContact p.1 p.2) := by
  unfold fromContact
  fun_prop

theorem smooth_toContact : ContDiff ℝ ∞ (fun p : Spinor × Spinor => toContact p.1 p.2) := by
  unfold toContact
  fun_prop

theorem smooth_axes (i j : Fin 3) : ContDiff ℝ ∞ (fun z => axes z i j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [axes, toContact, cliff, moment, realPair, smul_eq_mul] <;> fun_prop

private theorem spinor_sq_norm_C (z : Spinor) :
    star z.1 * z.1 + star z.2 * z.2 = (realPair z z : ℂ) := by
  simp [realPair, ← Complex.normSq_eq_conj_mul_self]

theorem fromContact_toContact {z : Spinor} (hz : realPair z z = 1) (s : Spinor) :
    fromContact z (toContact z s) = s := by
  have h := spinor_sq_norm_C z
  rw [hz, Complex.ofReal_one] at h
  simp only [Complex.star_def] at h
  apply Prod.ext
  · dsimp [fromContact, toContact]
    linear_combination s.1 * h
  · dsimp [fromContact, toContact]
    linear_combination s.2 * h

theorem toContact_fromContact {z : Spinor} (hz : realPair z z = 1) (s : Spinor) :
    toContact z (fromContact z s) = s := by
  have h := spinor_sq_norm_C z
  rw [hz, Complex.ofReal_one] at h
  simp only [Complex.star_def] at h
  apply Prod.ext
  · dsimp [fromContact, toContact]
    linear_combination s.1 * h
  · dsimp [fromContact, toContact]
    linear_combination s.2 * h

/-- The row vectors satisfy the cyclic cross product identities. -/
theorem axes_cross (z : Spinor) (i j : Fin 3) :
    axes z (i+1) (j+1) * axes z (i+2) (j+2) -
      axes z (i+1) (j+2) * axes z (i+2) (j+1) = realPair z z * axes z i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [axes, toContact, moment, cliff, realPair, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, smul_eq_mul,
      Fin.reduceFinMk] <;> ring

/-- The rows become an orthonormal basis when the spinor is normalized. -/
theorem axes_orthogonal (z : Spinor) (i j : Fin 3) :
    ∑ k, axes z i k * axes z j k = if i = j then realPair z z ^ 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, axes, toContact, moment, cliff, realPair, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring

/-- Clifford multiplication in the rotated spin frame. -/
theorem rotate_cliff (z : Spinor) (j : Fin 3) (s : Spinor) :
    toContact z (cliff j (fromContact z s)) =
      ∑ i, axes z i j • cliff i s := by
  fin_cases j <;> apply Prod.ext <;> apply Complex.ext <;>
    norm_num [Fin.sum_univ_succ, axes, toContact, fromContact, moment, cliff, realPair,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring

/-- The physical spin moments in the two frames. -/
theorem rotate_moment (z s : Spinor) (j : Fin 3) :
    moment j (fromContact z s) = ∑ i, axes z i j * moment i s := by
  fin_cases j <;>
    norm_num [Fin.sum_univ_succ, axes, toContact, fromContact, moment, cliff, realPair,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring

/-- The local scalar lengths are recovered from the invariant length and the
contact component of the reference moment. -/
theorem first_length (z s : Spinor) :
    ‖(toContact z s).1‖ ^ 2 = (realPair z z * realPair s s +
      ∑ j, moment j z * moment j s) / 2 := by
  norm_num [Fin.sum_univ_succ, toContact, moment, cliff, realPair, Complex.sq_norm,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, smul_eq_mul]
  ring

theorem second_length (z s : Spinor) :
    ‖(toContact z s).2‖ ^ 2 = (realPair z z * realPair s s -
      ∑ j, moment j z * moment j s) / 2 := by
  norm_num [Fin.sum_univ_succ, toContact, moment, cliff, realPair, Complex.sq_norm,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, smul_eq_mul]
  ring


/-- A complex matrix on the spinor space in the reference basis. -/
def spinMatrix (a b c d : ℂ) : Spinor →L[ℂ] Spinor :=
  let f := ContinuousLinearMap.fst ℂ ℂ ℂ
  let g := ContinuousLinearMap.snd ℂ ℂ ℂ
  (a • f + b • g).prod (c • f + d • g)

def fromContactL (z : Spinor) := spinMatrix z.1 (-star z.2) z.2 (star z.1)
def toContactL (z : Spinor) := spinMatrix (star z.1) (star z.2) (-z.2) z.1

def cliffL (j : Fin 3) := if j = 0 then spinMatrix Complex.I 0 0 (-Complex.I)
  else if j = 1 then spinMatrix 0 (-1) 1 0 else spinMatrix 0 Complex.I Complex.I 0

@[simp] theorem fromContactL_apply (z s : Spinor) : fromContactL z s = fromContact z s := by
  simp [fromContactL, spinMatrix, fromContact, sub_eq_add_neg]

@[simp] theorem toContactL_apply (z s : Spinor) : toContactL z s = toContact z s := rfl

@[simp] theorem cliffL_apply (j : Fin 3) (s : Spinor) : cliffL j s = cliff j s := by
  fin_cases j <;> simp [cliffL, spinMatrix, cliff]

/-- Real linearity in the moving spin frame, for differentiating its change of basis. -/
def fromContactOp : Spinor →L[ℝ] (Spinor →L[ℝ] Spinor) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (fromContactL z).restrictScalars ℝ
    map_add' := by
      intro u v
      apply ContinuousLinearMap.ext
      intro s
      apply Prod.ext <;> simp [fromContact, add_mul, sub_eq_add_neg] <;> ring
    map_smul' := by
      intro t u
      apply ContinuousLinearMap.ext
      intro s
      apply Prod.ext <;> simp [fromContact, Complex.real_smul, mul_sub, mul_assoc]
  }

theorem fromContactOp_apply (z s : Spinor) : fromContactOp z s = fromContact z s :=
  fromContactL_apply z s

/-- Product rule for the moving unitary frame in an arbitrary coordinate direction. -/
theorem fderiv_fromContact {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {z s : X → Spinor} {p : X} (hz : DifferentiableAt ℝ z p) (hs : DifferentiableAt ℝ s p) (v : X) :
    fderiv ℝ (fun y => fromContact (z y) (s y)) p v =
      fromContact (z p) (fderiv ℝ s p v) + fromContact (fderiv ℝ z p v) (s p) := by
  simp_rw [← fromContactOp_apply]
  have hd := (fromContactOp.hasFDerivAt.comp p hz.hasFDerivAt).clm_apply hs.hasFDerivAt
  exact congrArg (fun D : X →L[ℝ] Spinor => D v) hd.fderiv

end Submission.Lib.SpinorFrame
