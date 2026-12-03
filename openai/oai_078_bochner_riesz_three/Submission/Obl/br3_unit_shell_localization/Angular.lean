import Mathlib
import ChallengeDeps

/-!
# Angular decomposition and coordinate isometries for o027

`ConeShell` is the unit-shell estimate of o027's conclusion for amplitudes supported in the
cone `1/8 ≤ z 2` of the annulus (all `L³` inputs). `unitShell_of_coneShell` derives the full
unit-shell estimate (`UnitShell`, o027's conclusion verbatim) from it:

* six smooth cutoffs `chi i`, `i < 6`, sequential products of `phi (± w j)`, sum to one on the
  annulus and are supported where a signed coordinate is at least `1/8`;
* each piece `chi i * a` is moved to the cone `1/8 ≤ z 2` by a coordinate isometry `U`, under
  which the shell operator is equivariant and `L³` norms are invariant;
* the six pieces are summed by the triangle inequality for `eLpNorm`.
-/

noncomputable section

namespace Submission.Obl.br3_unit_shell_localization

open MeasureTheory

/-- The cone estimate: o027's conclusion for amplitudes with `1/8 ≤ z 2` on their support. -/
def ConeShell : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ M : ℕ → ℝ, ∃ C : ℝ, ∀ lam : ℝ, 2 ≤ lam →
    ∀ a : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a →
    tsupport a ⊆ {z : EuclideanSpace ℝ (Fin 3) | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ (1 / 8 : ℝ) ≤ z 2} →
    (∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin 3)), ‖iteratedFDeriv ℝ k a z‖ ≤ M k) →
    ∀ f : EuclideanSpace ℝ (Fin 3) → ℂ, MeasureTheory.MemLp f 3 MeasureTheory.volume →
    MeasureTheory.eLpNorm (fun z : EuclideanSpace ℝ (Fin 3) => ∫ y, Complex.exp (2 * Real.pi *
      Complex.I * ((lam * ‖z - y‖ : ℝ) : ℂ)) * a (z - y) * f y) 3 MeasureTheory.volume ≤
      ENNReal.ofReal (C * lam ^ (-1 + ν)) * MeasureTheory.eLpNorm f 3 MeasureTheory.volume

/-- The conclusion of o027 (the canonical unit-shell estimate), verbatim. -/
def UnitShell : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ M : ℕ → ℝ, ∃ C : ℝ, ∀ lam : ℝ, 2 ≤ lam →
    ∀ a : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a →
    tsupport a ⊆ {z : EuclideanSpace ℝ (Fin 3) | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} →
    (∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin 3)), ‖iteratedFDeriv ℝ k a z‖ ≤ M k) →
    ∀ f : EuclideanSpace ℝ (Fin 3) → ℂ, MeasureTheory.MemLp f 3 MeasureTheory.volume →
    MeasureTheory.eLpNorm (fun z : EuclideanSpace ℝ (Fin 3) => ∫ y, Complex.exp (2 * Real.pi *
      Complex.I * ((lam * ‖z - y‖ : ℝ) : ℂ)) * a (z - y) * f y) 3 MeasureTheory.volume ≤
      ENNReal.ofReal (C * lam ^ (-1 + ν)) * MeasureTheory.eLpNorm f 3 MeasureTheory.volume

/-! ### The cutoffs -/

/-- The scalar transition: `0` up to `1/8` and `1` from `1/4` on. -/
def phi (s : ℝ) : ℝ := Real.smoothTransition (8 * s - 1)

lemma phi_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phi :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma phi_eq_one {s : ℝ} (hs : 1 / 4 ≤ s) : phi s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma phi_pos_of_ne_zero {s : ℝ} (hs : phi s ≠ 0) : 1 / 8 < s := by
  by_contra h
  exact hs (Real.smoothTransition.zero_of_nonpos (by linarith))

/-- The coordinate of the `i`-th cone. -/
def dir (i : ℕ) : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The sign of the `i`-th cone. -/
def sgn (i : ℕ) : ℝ := if i < 3 then 1 else -1

lemma sgn_cases (i : ℕ) : sgn i = 1 ∨ sgn i = -1 := by
  unfold sgn; split_ifs <;> simp

/-- The bump of the `i`-th cone. -/
def psi (i : ℕ) (w : EuclideanSpace ℝ (Fin 3)) : ℝ := phi (sgn i * w (dir i))

/-- The `i`-th cutoff: sequential products of the bumps. -/
def chi (i : ℕ) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  psi i w * ∏ k ∈ Finset.range i, (1 - psi k w)

lemma psi_contDiff (i : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (psi i) :=
  phi_contDiff.comp (contDiff_const.mul
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (dir i)).contDiff)

lemma chi_contDiff (i : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chi i) :=
  (psi_contDiff i).mul (contDiff_prod fun k _ => contDiff_const.sub (psi_contDiff k))

lemma sum_chi (n : ℕ) (w : EuclideanSpace ℝ (Fin 3)) :
    ∑ i ∈ Finset.range n, chi i w = 1 - ∏ k ∈ Finset.range n, (1 - psi k w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.prod_range_succ, chi]
    ring

lemma norm_sq_eq (w : EuclideanSpace ℝ (Fin 3)) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

lemma prod_eq_zero {w : EuclideanSpace ℝ (Fin 3)} (hw : 1 / 2 ≤ ‖w‖) :
    ∏ k ∈ Finset.range 6, (1 - psi k w) = 0 := by
  have h2 : (1 / 2 : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := by gcongr
  rw [norm_sq_eq] at h2
  have key : ∃ k ∈ Finset.range 6, psi k w = 1 := by
    by_contra hcon
    push Not at hcon
    have h : ∀ k ∈ Finset.range 6, sgn k * w (dir k) < 1 / 4 := by
      intro k hk
      by_contra hk'
      exact hcon k hk (phi_eq_one (not_lt.1 hk'))
    have h0 := h 0 (by simp); have h1 := h 1 (by simp); have h2' := h 2 (by simp)
    have h3 := h 3 (by simp); have h4 := h 4 (by simp); have h5 := h 5 (by simp)
    simp only [sgn, dir] at h0 h1 h2' h3 h4 h5
    norm_num at h0 h1 h2' h3 h4 h5
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  obtain ⟨k, hk, hk1⟩ := key
  exact Finset.prod_eq_zero hk (by rw [hk1]; ring)

lemma sum_chi_eq_one {w : EuclideanSpace ℝ (Fin 3)} (hw : 1 / 2 ≤ ‖w‖) :
    ∑ i ∈ Finset.range 6, chi i w = 1 := by
  rw [sum_chi, prod_eq_zero hw, sub_zero]

lemma support_chi_subset (i : ℕ) :
    Function.support (chi i) ⊆ {w | 1 / 8 < sgn i * w (dir i)} := by
  intro w hw
  exact phi_pos_of_ne_zero (left_ne_zero_of_mul hw)

lemma tsupport_chi_subset (i : ℕ) :
    tsupport (chi i) ⊆ {w : EuclideanSpace ℝ (Fin 3) | 1 / 8 ≤ sgn i * w (dir i)} := by
  refine closure_minimal ((support_chi_subset i).trans ?_) ?_
  · intro w hw
    simp only [Set.mem_ofPred_eq] at hw ⊢
    exact hw.le
  exact isClosed_le continuous_const
    (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (dir i)).continuous)


lemma chiC_contDiff (i : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : EuclideanSpace ℝ (Fin 3) => (chi i x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (chi_contDiff i)

lemma tsupport_chiC (i : ℕ) :
    tsupport (fun x : EuclideanSpace ℝ (Fin 3) => (chi i x : ℂ)) = tsupport (chi i) := by
  unfold tsupport
  congr 1
  ext x
  simp

/-- The cutoffs and their derivatives are bounded on the ball of radius `2`. -/
lemma exists_cutoff_bound (m : ℕ) : ∃ b : ℝ, 0 ≤ b ∧ ∀ i ∈ Finset.range 6,
    ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ 2 →
      ‖iteratedFDeriv ℝ m (fun x : EuclideanSpace ℝ (Fin 3) => (chi i x : ℂ)) x‖ ≤ b := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) => ∑ i ∈ Finset.range 6,
      ‖iteratedFDeriv ℝ m (fun x : EuclideanSpace ℝ (Fin 3) => (chi i x : ℂ)) x‖) :=
    continuous_finsetSum _ fun i _ =>
      ((chiC_contDiff i).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max b 0, le_max_right _ _, fun i hi x hx => ?_⟩
  have hx' : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 := by simpa using hx
  have h := hb x hx'
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h
  exact (Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ m
    (fun x : EuclideanSpace ℝ (Fin 3) => (chi j x : ℂ)) x‖) (fun j _ => norm_nonneg _) hi).trans
      (h.trans (le_max_left _ _))

/-- Derivative bounds for a cut-off amplitude, from bounds on the cutoff on the support. -/
lemma norm_iteratedFDeriv_piece_le {c a : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a)
    {B M : ℕ → ℝ} (hB0 : ∀ m, 0 ≤ B m)
    (hB : ∀ m x, x ∈ tsupport a → ‖iteratedFDeriv ℝ m c x‖ ≤ B m)
    (hM : ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin 3)), ‖iteratedFDeriv ℝ k a z‖ ≤ M k)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖iteratedFDeriv ℝ k (fun x => c x * a x) x‖ ≤
      ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * B m * M (k - m) := by
  refine (norm_iteratedFDeriv_mul_le hc ha x (by exact_mod_cast le_top)).trans ?_
  refine Finset.sum_le_sum fun m _ => ?_
  have hM0 : 0 ≤ M (k - m) := (norm_nonneg _).trans (hM (k - m) 0)
  by_cases hx : x ∈ tsupport a
  · have h1 := hB m x hx
    have h2 := hM (k - m) x
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (hB0 m))
  · have h0 : iteratedFDeriv ℝ (k - m) a x = 0 := by
      by_contra hne
      exact hx (support_iteratedFDeriv_subset (k - m) hne)
    rw [h0, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB0 m)) hM0

/-! ### Coordinate isometries -/

lemma exists_coordIso (j : Fin 3) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), ∀ w, U w j = σ * w 2 := by
  rcases hσ with rfl | rfl
  · exact ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j 2), fun w => by simp⟩
  · exact ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j 2)).trans
      (LinearIsometryEquiv.neg ℝ), fun w => by simp⟩

/-- The shell operator of o027's conclusion. -/
def shellOp (lam : ℝ) (a f : EuclideanSpace ℝ (Fin 3) → ℂ) (z : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ y, Complex.exp (2 * Real.pi * Complex.I * ((lam * ‖z - y‖ : ℝ) : ℂ)) * a (z - y) * f y

/-- The shell operator is equivariant under linear isometries. -/
lemma shellOp_comp_iso (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (lam : ℝ)
    (a f : EuclideanSpace ℝ (Fin 3) → ℂ) (z : EuclideanSpace ℝ (Fin 3)) :
    shellOp lam (a ∘ U) (f ∘ U) (U.symm z) = shellOp lam a f z := by
  unfold shellOp
  have hU : MeasurePreserving U.toHomeomorph.toMeasurableEquiv volume volume :=
    U.measurePreserving
  rw [← hU.integral_comp' (fun y => Complex.exp (2 * Real.pi * Complex.I *
    ((lam * ‖z - y‖ : ℝ) : ℂ)) * a (z - y) * f y)]
  congr 1
  ext y
  have h1 : U (U.symm z - y) = z - U y := by simp [map_sub]
  have h2 : ‖U.symm z - y‖ = ‖z - U y‖ := by rw [← h1, U.norm_map]
  simp only [Function.comp_apply, h1, h2]
  rfl

/-- The integrand of the shell operator is integrable for `L³` inputs. -/
lemma integrable_shell_integrand (lam : ℝ) {a : EuclideanSpace ℝ (Fin 3) → ℂ}
    (ha : Continuous a) (has : HasCompactSupport a) {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : MemLp f 3 volume) (z : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun y => Complex.exp (2 * Real.pi * Complex.I * ((lam * ‖z - y‖ : ℝ) : ℂ)) *
      a (z - y) * f y) := by
  have hg : Continuous (fun y : EuclideanSpace ℝ (Fin 3) =>
      Complex.exp (2 * Real.pi * Complex.I * ((lam * ‖z - y‖ : ℝ) : ℂ)) * a (z - y)) := by
    fun_prop
  have hgs : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin 3) =>
      Complex.exp (2 * Real.pi * Complex.I * ((lam * ‖z - y‖ : ℝ) : ℂ)) * a (z - y)) := by
    have : HasCompactSupport (fun y => a (z - y)) :=
      has.comp_isClosedEmbedding (Homeomorph.subLeft z).isClosedEmbedding
    exact this.mul_left
  have := (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hg hgs
  simpa [smul_eq_mul] using this

/-! ### Assembly -/

theorem unitShell_of_coneShell (h : ConeShell) : UnitShell := by
  intro ν hν M
  choose B hB0 hB using exists_cutoff_bound
  obtain ⟨C, hC⟩ := h ν hν
    (fun k => ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * B m * M (k - m))
  refine ⟨6 * C, fun lam hlam a ha hsupp hM f hf => ?_⟩
  have hU : ∀ i : ℕ, ∃ U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ w, U w (dir i) = sgn i * w 2 := fun i => exists_coordIso (dir i) (sgn_cases i)
  choose U hU using hU
  set piece : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ := fun i x => (chi i x : ℂ) * a x with hpiece
  have hpiece_cd : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (piece i) :=
    fun i => (chiC_contDiff i).mul ha
  have hsuppB : ∀ x ∈ tsupport a, ‖x‖ ≤ 2 := fun x hx => (hsupp hx).2
  have has : HasCompactSupport a := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2)
      fun x hx => ?_
    by_contra hne
    exact hx (by simpa using hsuppB x (subset_tsupport _ hne))
  have hbound : ∀ i ∈ Finset.range 6, eLpNorm (shellOp lam (piece i) f) 3 volume ≤
      ENNReal.ofReal (C * lam ^ (-1 + ν)) * eLpNorm f 3 volume := by
    intro i hi
    have hb_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (piece i ∘ U i) :=
      (hpiece_cd i).comp (U i).contDiff
    have hb_supp : tsupport (piece i ∘ U i) ⊆
        {z : EuclideanSpace ℝ (Fin 3) | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ (1 / 8 : ℝ) ≤ z 2} := by
      intro w hw
      have hw' := tsupport_comp_subset_preimage (piece i) (U i).continuous hw
      have h1 : U i w ∈ tsupport (fun x : EuclideanSpace ℝ (Fin 3) => (chi i x : ℂ)) :=
        tsupport_mul_subset_left hw'
      have h2 : U i w ∈ tsupport a := tsupport_mul_subset_right hw'
      rw [tsupport_chiC] at h1
      have h4 := tsupport_chi_subset i h1
      simp only [Set.mem_ofPred_eq, hU] at h4
      have hs : sgn i * sgn i = 1 := by rcases sgn_cases i with h | h <;> rw [h] <;> norm_num
      have hnorm : ‖U i w‖ = ‖w‖ := (U i).norm_map w
      obtain ⟨h5, h6⟩ := hsupp h2
      refine ⟨hnorm ▸ h5, hnorm ▸ h6, ?_⟩
      calc (1 / 8 : ℝ) ≤ sgn i * (sgn i * w 2) := h4
        _ = w 2 := by rw [← mul_assoc, hs, one_mul]
    have hb_M : ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin 3)), ‖iteratedFDeriv ℝ k (piece i ∘ U i) z‖ ≤
        ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * B m * M (k - m) := by
      intro k z
      rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
      exact norm_iteratedFDeriv_piece_le (chiC_contDiff i) ha hB0
        (fun m x hx => hB m i hi x (hsuppB x hx)) hM k (U i z)
    have hfU : MemLp (f ∘ U i) 3 volume := hf.comp_measurePreserving (U i).measurePreserving
    have key := hC lam hlam (piece i ∘ U i) hb_cd hb_supp hb_M (f ∘ U i) hfU
    have hfeq : eLpNorm (f ∘ U i) 3 volume = eLpNorm f 3 volume :=
      eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (U i).measurePreserving
    rw [hfeq] at key
    have hfun : shellOp lam (piece i) f =
        (shellOp lam (piece i ∘ U i) (f ∘ U i)) ∘ (U i).symm := by
      funext z
      simp only [Function.comp_apply]
      rw [shellOp_comp_iso]
    have hmeas : AEStronglyMeasurable (shellOp lam (piece i ∘ U i) (f ∘ U i)) volume := by
      apply aestronglyMeasurable_of_eLpNorm_ne_top (p := 3)
      refine ne_top_of_le_ne_top ?_ key
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top
    rw [hfun, eLpNorm_comp_measurePreserving hmeas (U i).symm.measurePreserving]
    exact key
  have hsum : ∀ x, ∑ i ∈ Finset.range 6, piece i x = a x := by
    intro x
    by_cases hx : 1 / 2 ≤ ‖x‖
    · simp only [hpiece]
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_chi_eq_one hx, Complex.ofReal_one, one_mul]
    · have hax : a x = 0 := by
        by_contra hne
        exact hx (hsupp (subset_tsupport _ hne)).1
      simp [hpiece, hax]
  have hdecomp : (fun z : EuclideanSpace ℝ (Fin 3) => ∫ y, Complex.exp (2 * Real.pi *
      Complex.I * ((lam * ‖z - y‖ : ℝ) : ℂ)) * a (z - y) * f y) =
      ∑ i ∈ Finset.range 6, shellOp lam (piece i) f := by
    funext z
    rw [Finset.sum_apply]
    unfold shellOp
    rw [← integral_finsetSum _ (fun i _ => integrable_shell_integrand lam
      (hpiece_cd i).continuous (has.mul_left) hf z)]
    congr 1
    funext y
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum]
  rw [hdecomp]
  refine (eLpNorm_sum_le (by norm_num)).trans ?_
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc 6 C,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), ← mul_assoc]
  norm_num

end Submission.Obl.br3_unit_shell_localization
