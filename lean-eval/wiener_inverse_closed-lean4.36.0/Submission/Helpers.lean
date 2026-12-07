import ChallengeDeps

open Set MeasureTheory
open scoped ComplexConjugate ENNReal lp Real

noncomputable section

namespace Submission.Helpers.Wiener

/-!
The proof uses the classical Banach-algebra proof of Wiener's lemma.  We
realize the Wiener algebra as `ℓ¹(ℤ, ℂ)`, with convolution multiplication.
-/

/-- Absolutely summable two-sided complex sequences. -/
abbrev Seq := ℓ¹(ℤ, ℂ)

private lemma summable_norm (a : Seq) : Summable fun n : ℤ ↦ ‖a n‖ := by
  simpa using (lp.memℓp a).summable (by norm_num :
    0 < (1 : ℝ≥0∞).toReal)

/-- The underlying complex series of an `ℓ¹` sequence is summable. -/
lemma summable (a : Seq) : Summable fun n : ℤ ↦ a n :=
  (summable_norm a).of_norm

private lemma norm_eq_tsum_norm (a : Seq) : ‖a‖ = ∑' n : ℤ, ‖a n‖ := by
  simpa using lp.norm_eq_tsum_rpow
    (by norm_num : 0 < (1 : ℝ≥0∞).toReal) a

/-- The reindexing `(n, k) ↦ (k, n - k)` used for convolution. -/
private def convolutionEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- The underlying convolution function. -/
private def convolution (a b : Seq) (n : ℤ) : ℂ :=
  ∑' k : ℤ, a k * b (n - k)

private lemma convolution_norm_double_summable (a b : Seq) :
    Summable fun p : ℤ × ℤ ↦ ‖a p.2‖ * ‖b (p.1 - p.2)‖ := by
  have h := (summable_norm a).mul_of_nonneg (summable_norm b)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  simpa [Function.comp_def, convolutionEquiv] using
    h.comp_injective convolutionEquiv.injective

private lemma convolution_inner_norm_summable (a b : Seq) (n : ℤ) :
    Summable fun k : ℤ ↦ ‖a k‖ * ‖b (n - k)‖ :=
  ((summable_prod_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    (convolution_norm_double_summable a b)).1 n

private lemma convolution_inner_summable (a b : Seq) (n : ℤ) :
    Summable fun k : ℤ ↦ a k * b (n - k) := by
  apply Summable.of_norm
  simpa only [norm_mul] using convolution_inner_norm_summable a b n

private lemma convolution_summable_norm (a b : Seq) :
    Summable fun n : ℤ ↦ ‖convolution a b n‖ := by
  have hparts :=
    (summable_prod_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
      (convolution_norm_double_summable a b)
  refine hparts.2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
  simpa only [convolution, norm_mul] using
    norm_tsum_le_tsum_norm
      (f := fun k : ℤ ↦ a k * b (n - k)) (by
        simpa only [norm_mul] using convolution_inner_norm_summable a b n)

/-- Convolution as an element of `ℓ¹(ℤ, ℂ)`. -/
private def convolutionSeq (a b : Seq) : Seq :=
  ⟨convolution a b, by
    apply memℓp_gen
    simpa using convolution_summable_norm a b⟩

instance : Mul Seq := ⟨convolutionSeq⟩

@[simp]
private lemma mul_apply (a b : Seq) (n : ℤ) :
    (a * b) n = ∑' k : ℤ, a k * b (n - k) :=
  rfl

/-- The point mass at an integer. -/
def delta (n : ℤ) : Seq :=
  lp.single 1 n 1

instance : One Seq := ⟨delta 0⟩

@[simp]
lemma delta_apply (m n : ℤ) : delta m n = if n = m then 1 else 0 := by
  simp [delta, Pi.single_apply, eq_comm]

variable {T : ℝ} [Fact (0 < T)]

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma fourierSeries_summable (a : Seq) :
    Summable fun n : ℤ ↦ a n • fourier (T := T) n := by
  apply Summable.of_norm
  simpa [norm_smul, fourier_norm] using summable_norm a

/-- Fourier synthesis of an absolutely summable sequence. -/
def synth (a : Seq) : C(AddCircle T, ℂ) :=
  ∑' n : ℤ, a n • fourier n

lemma hasSum_synth (a : Seq) :
    HasSum (fun n : ℤ ↦ a n • fourier (T := T) n) (synth a) :=
  (fourierSeries_summable a).hasSum

private lemma synth_add (a b : Seq) : synth (T := T) (a + b) = synth a + synth b := by
  apply (hasSum_synth (a + b)).unique
  convert (hasSum_synth (T := T) a).add
    (hasSum_synth (T := T) b) using 1
  ext n x
  simp [add_smul]

private lemma synth_smul (c : ℂ) (a : Seq) : synth (T := T) (c • a) = c • synth a := by
  apply (hasSum_synth (c • a)).unique
  convert (hasSum_synth (T := T) a).const_smul c using 1
  ext n x
  simp [smul_smul]

private lemma norm_synth_le (a : Seq) : ‖synth (T := T) a‖ ≤ ‖a‖ := by
  calc
    ‖synth (T := T) a‖ ≤ ∑' n : ℤ, ‖a n • fourier (T := T) n‖ :=
      norm_tsum_le_tsum_norm (by
        simpa only [norm_smul, fourier_norm, mul_one] using summable_norm a)
    _ = ∑' n : ℤ, ‖a n‖ := by simp [norm_smul, fourier_norm]
    _ = ‖a‖ := (norm_eq_tsum_norm a).symm

/-- Fourier synthesis as a continuous linear map. -/
def synthCLM : Seq →L[ℂ] C(AddCircle T, ℂ) :=
  LinearMap.mkContinuous
    { toFun := synth
      map_add' := synth_add
      map_smul' := synth_smul }
    1 (fun a ↦ by simpa using norm_synth_le (T := T) a)

@[simp]
lemma synthCLM_apply (a : Seq) : synthCLM (T := T) a = synth a :=
  rfl

private lemma synth_zero : synth (T := T) (0 : Seq) = 0 := by
  change synthCLM (T := T) 0 = 0
  exact map_zero _

private lemma continuousMap_integrable (f : C(AddCircle T, ℂ)) :
    Integrable f AddCircle.haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Taking one Fourier coefficient is continuous in the uniform norm. -/
private def coeffCLM (m : ℤ) : C(AddCircle T, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ fourierCoeff f m
      map_add' := fun f g ↦ congrFun
        (fourierCoeff.add (continuousMap_integrable f) (continuousMap_integrable g)) m
      map_smul' := fun c f ↦ fourierCoeff.const_smul f c m }
    1 (fun f ↦ by
      change ‖fourierCoeff f m‖ ≤ 1 * ‖f‖
      rw [one_mul, fourierCoeff]
      calc
        ‖∫ x : AddCircle T, fourier (-m) x • f x ∂AddCircle.haarAddCircle‖
            ≤ ∫ x : AddCircle T, ‖fourier (-m) x • f x‖
                ∂AddCircle.haarAddCircle :=
          norm_integral_le_integral_norm _
        _ = ∫ x : AddCircle T, ‖f x‖ ∂AddCircle.haarAddCircle := by
          congr 1
          funext x
          simp
        _ ≤ ∫ _x : AddCircle T, ‖f‖ ∂AddCircle.haarAddCircle := by
          apply integral_mono (continuousMap_integrable f).norm (integrable_const ‖f‖)
          exact fun x ↦ ContinuousMap.norm_coe_le_norm f x
        _ = ‖f‖ := by simp)

private lemma coeffCLM_apply (m : ℤ) (f : C(AddCircle T, ℂ)) :
    coeffCLM m f = fourierCoeff f m :=
  rfl

/-- Fourier synthesis has the prescribed Fourier coefficients. -/
lemma fourierCoeff_synth (a : Seq) (m : ℤ) :
    fourierCoeff (synth (T := T) a) m = a m := by
  have hs := (coeffCLM (T := T) m).hasSum (hasSum_synth (T := T) a)
  have hs' :
      HasSum (fun n : ℤ ↦ if m = n then a n else 0)
        (fourierCoeff (synth (T := T) a) m) := by
    simpa [coeffCLM_apply, fourierCoeff.const_smul, fourierCoeff_fourier,
      Pi.single_apply, smul_eq_mul] using hs
  exact hs'.unique (by
    refine HasSum.congr_fun (hasSum_ite_eq m (a m)) (fun n ↦ ?_)
    by_cases hmn : m = n
    · subst n
      simp
    · simp [hmn, eq_comm])

lemma synth_injective : Function.Injective (synth (T := T)) := by
  intro a b h
  apply lp.ext
  funext m
  rw [← fourierCoeff_synth (T := T) a m, ← fourierCoeff_synth (T := T) b m, h]

omit [Fact (0 < T)] in
private lemma convolution_term_eq (a b : Seq) (n k : ℤ) (x : AddCircle T) :
    (a k * b (n - k)) * fourier n x =
      (a k * fourier k x) * (b (n - k) * fourier (n - k) x) := by
  calc
    (a k * b (n - k)) * fourier n x =
        (a k * b (n - k)) * fourier (k + (n - k)) x := by
          congr 2
          ring_nf
    _ = (a k * fourier k x) *
        (b (n - k) * fourier (n - k) x) := by
          rw [fourier_add]
          ring

omit [Fact (0 < T)] in
private lemma pointSeries_summable (a : Seq) (x : AddCircle T) :
    Summable fun n : ℤ ↦ a n * fourier n x := by
  apply Summable.of_norm
  simpa only [norm_mul, fourier_apply, Circle.norm_coe, mul_one] using
    summable_norm a

private lemma hasSum_synth_apply (a : Seq) (x : AddCircle T) :
    HasSum (fun n : ℤ ↦ a n * fourier n x) (synth a x) := by
  simpa [smul_eq_mul] using
    (ContinuousMap.evalCLM ℂ x).hasSum (hasSum_synth (T := T) a)

omit [Fact (0 < T)] in
private lemma productSeries_summable (a b : Seq) (x : AddCircle T) :
    Summable fun p : ℤ × ℤ ↦
      (a p.1 * fourier p.1 x) * (b p.2 * fourier p.2 x) := by
  apply Summable.of_norm
  have h := (summable_norm a).mul_of_nonneg (summable_norm b)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  simpa only [norm_mul, fourier_apply, Circle.norm_coe, mul_one] using h

omit [Fact (0 < T)] in
private lemma convolutionSeries_summable (a b : Seq) (x : AddCircle T) :
    Summable fun p : ℤ × ℤ ↦
      (a p.2 * fourier p.2 x) *
        (b (p.1 - p.2) * fourier (p.1 - p.2) x) := by
  simpa [Function.comp_def, convolutionEquiv] using
    (productSeries_summable (T := T) a b x).comp_injective convolutionEquiv.injective

/-- Fourier synthesis turns convolution into pointwise multiplication. -/
lemma synth_mul (a b : Seq) :
    synth (T := T) (a * b) = synth a * synth b := by
  ext x
  change synth (T := T) (a * b) x = synth a x * synth b x
  rw [← (hasSum_synth_apply (T := T) (a * b) x).tsum_eq,
    ← (hasSum_synth_apply (T := T) a x).tsum_eq,
    ← (hasSum_synth_apply (T := T) b x).tsum_eq]
  calc
    (∑' n : ℤ, (a * b) n * fourier n x) =
        ∑' n : ℤ, ∑' k : ℤ,
          (a k * fourier k x) * (b (n - k) * fourier (n - k) x) := by
      congr 1
      funext n
      rw [mul_apply]
      calc
        (∑' k : ℤ, a k * b (n - k)) * fourier n x =
            ∑' k : ℤ, (a k * b (n - k)) * fourier n x :=
          ((convolution_inner_summable a b n).tsum_mul_right _).symm
        _ = ∑' k : ℤ,
            (a k * fourier k x) * (b (n - k) * fourier (n - k) x) := by
          apply tsum_congr
          intro k
          exact convolution_term_eq (T := T) a b n k x
    _ = ∑' p : ℤ × ℤ,
        (a p.2 * fourier p.2 x) *
          (b (p.1 - p.2) * fourier (p.1 - p.2) x) :=
      (convolutionSeries_summable (T := T) a b x).tsum_prod.symm
    _ = ∑' p : ℤ × ℤ,
        (a p.1 * fourier p.1 x) * (b p.2 * fourier p.2 x) :=
      convolutionEquiv.tsum_eq (fun p : ℤ × ℤ ↦
        (a p.1 * fourier p.1 x) * (b p.2 * fourier p.2 x))
    _ = (∑' k : ℤ, a k * fourier k x) *
        (∑' j : ℤ, b j * fourier j x) :=
      ((pointSeries_summable (T := T) a x).tsum_mul_tsum
        (pointSeries_summable (T := T) b x)
        (productSeries_summable (T := T) a b x)).symm

lemma synth_delta (n : ℤ) : synth (T := T) (delta n) = fourier n := by
  rw [synth, tsum_eq_single n]
  · ext x
    simp [delta_apply]
  · intro m hm
    simp [delta_apply, hm]

private lemma synth_delta_zero : synth (T := T) (delta 0) = 1 := by
  rw [synth_delta]
  ext x
  exact fourier_zero

lemma delta_mul_delta (m n : ℤ) : delta m * delta n = delta (m + n) := by
  apply synth_injective (T := 1)
  rw [synth_mul, synth_delta, synth_delta, synth_delta]
  ext x
  exact fourier_add.symm

private lemma norm_mul_le (a b : Seq) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [norm_eq_tsum_norm, norm_eq_tsum_norm, norm_eq_tsum_norm]
  have hparts :=
    (summable_prod_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
      (convolution_norm_double_summable a b)
  calc
    (∑' n : ℤ, ‖(a * b) n‖) ≤
        ∑' n : ℤ, ∑' k : ℤ, ‖a k‖ * ‖b (n - k)‖ := by
      apply (convolution_summable_norm a b).tsum_le_tsum
      intro n
      simpa only [convolution, norm_mul] using
        norm_tsum_le_tsum_norm
          (f := fun k : ℤ ↦ a k * b (n - k)) (by
            simpa only [norm_mul] using convolution_inner_norm_summable a b n)
      exact hparts.2
    _ = ∑' p : ℤ × ℤ, ‖a p.2‖ * ‖b (p.1 - p.2)‖ :=
      (convolution_norm_double_summable a b).tsum_prod.symm
    _ = ∑' p : ℤ × ℤ, ‖a p.1‖ * ‖b p.2‖ :=
      convolutionEquiv.tsum_eq (fun p : ℤ × ℤ ↦ ‖a p.1‖ * ‖b p.2‖)
    _ = (∑' k : ℤ, ‖a k‖) * ∑' j : ℤ, ‖b j‖ :=
      ((summable_norm a).tsum_mul_tsum (summable_norm b)
        ((summable_norm a).mul_of_nonneg (summable_norm b)
          (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))).symm

private abbrev commRingMinimal : CommRing Seq :=
  CommRing.ofMinimalAxioms
    add_assoc zero_add neg_add_cancel
    (fun a b c ↦ by
      apply synth_injective (T := 1)
      simp only [synth_mul, mul_assoc])
    (fun a b ↦ by
      apply synth_injective (T := 1)
      simp only [synth_mul, mul_comm])
    (fun a ↦ by
      apply synth_injective (T := 1)
      rw [synth_mul]
      have hone : synth (T := 1) (1 : Seq) = 1 := by
        change synth (T := 1) (delta 0) = 1
        exact synth_delta_zero
      rw [hone, one_mul])
    (fun a b c ↦ by
      apply synth_injective (T := 1)
      simp only [synth_mul, synth_add, mul_add])

instance : CommRing Seq :=
  { (inferInstance : AddCommGroup Seq), commRingMinimal with }

instance : NormedRing Seq where
  __ : Ring Seq := inferInstance
  __ : NormedAddCommGroup Seq := inferInstance
  norm_mul_le := norm_mul_le

instance : NormedCommRing Seq where
  __ : NormedRing Seq := inferInstance
  __ : CommRing Seq := inferInstance

instance : NormOneClass Seq where
  norm_one := by
    change ‖delta 0‖ = 1
    rw [delta, lp.norm_single (show (0 : ℝ≥0∞) < 1 from zero_lt_one)]
    exact norm_one

@[simp]
lemma delta_zero : delta 0 = (1 : Seq) :=
  rfl

@[simp]
lemma synth_one : synth (T := T) (1 : Seq) = 1 :=
  synth_delta_zero

private def scalarRingHom : ℂ →+* Seq where
  toFun c := c • (1 : Seq)
  map_one' := by
    apply synth_injective (T := 1)
    rw [synth_smul, synth_one]
    simp
  map_mul' c d := by
    apply synth_injective (T := 1)
    rw [synth_smul, synth_mul, synth_smul, synth_smul, synth_one]
    ext x
    simp [mul_comm]
  map_zero' := by
    apply synth_injective (T := 1)
    rw [synth_smul, synth_one, synth_zero]
    simp
  map_add' c d := by
    apply synth_injective (T := 1)
    rw [synth_smul, synth_add, synth_smul, synth_smul, synth_one]
    ext x
    simp

instance : Algebra ℂ Seq where
  algebraMap := scalarRingHom
  commutes' _ _ := mul_comm _ _
  smul_def' c a := by
    change c • a = (c • (1 : Seq)) * a
    apply synth_injective (T := 1)
    rw [synth_smul, synth_mul, synth_smul, synth_one]
    ext x
    simp

instance : NormedAlgebra ℂ Seq where
  __ : Algebra ℂ Seq := inferInstance
  norm_smul_le := norm_smul_le

@[simp]
lemma norm_delta (n : ℤ) : ‖delta n‖ = 1 := by
  rw [delta, lp.norm_single (show (0 : ℝ≥0∞) < 1 from zero_lt_one)]
  exact norm_one

private def deltaUnit (n : ℤ) : Seqˣ where
  val := delta n
  inv := delta (-n)
  val_inv := by simpa using delta_mul_delta n (-n)
  inv_val := by simpa using delta_mul_delta (-n) n

private def deltaUnitHom : Multiplicative ℤ →* Seqˣ where
  toFun n := deltaUnit n.toAdd
  map_one' := by
    apply Units.ext
    simp [deltaUnit]
  map_mul' m n := by
    apply Units.ext
    simp only [deltaUnit, Units.val_mul, toAdd_mul]
    change delta (m.toAdd + n.toAdd) = delta m.toAdd * delta n.toAdd
    exact (delta_mul_delta _ _).symm

/-- Every character of the convolution algebra is evaluation at a point of
the additive circle. -/
theorem character_eq_eval (φ : WeakDual.characterSpace ℂ Seq) :
    ∃ x : AddCircle T, ∀ a : Seq, φ a = synth a x := by
  let lam : ℂ := φ (delta 1)
  let μ : ℂ := φ (delta (-1))
  have hlam_le : ‖lam‖ ≤ 1 := by
    simpa [lam] using AlgHom.norm_apply_le_self φ (delta 1)
  have hμ_le : ‖μ‖ ≤ 1 := by
    simpa [μ] using AlgHom.norm_apply_le_self φ (delta (-1))
  have hmul : lam * μ = 1 := by
    change φ (delta 1) * φ (delta (-1)) = 1
    rw [← map_mul]
    simp [delta_mul_delta]
  have hprod : ‖lam‖ * ‖μ‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  have hlam_ge : 1 ≤ ‖lam‖ := by
    have h := mul_le_mul_of_nonneg_left hμ_le (norm_nonneg lam)
    rw [hprod, mul_one] at h
    exact h
  have hlam_norm : ‖lam‖ = 1 :=
    le_antisymm hlam_le hlam_ge
  let z : Circle := ⟨lam, mem_sphere_zero_iff_norm.mpr hlam_norm⟩
  let x : AddCircle T :=
    (AddCircle.homeomorphCircle (ne_of_gt (Fact.out : 0 < T))).symm z
  have hx : AddCircle.toCircle x = z := by
    rw [← AddCircle.homeomorphCircle_apply (ne_of_gt (Fact.out : 0 < T))]
    exact (AddCircle.homeomorphCircle
      (ne_of_gt (Fact.out : 0 < T))).apply_symm_apply z
  have hx_coe : (AddCircle.toCircle x : ℂ) = lam := by
    simpa [z] using congrArg ((↑) : Circle → ℂ) hx
  have hdelta (n : ℤ) : φ (delta n) = lam ^ n := by
    let ψ : Multiplicative ℤ →* ℂˣ :=
      (Units.map (WeakDual.CharacterSpace.toAlgHom φ).toMonoidHom).comp deltaUnitHom
    have hn : Multiplicative.ofAdd n = Multiplicative.ofAdd (1 : ℤ) ^ n := by
      simpa using Int.ofAdd_mul (1 : ℤ) n
    change ((ψ (Multiplicative.ofAdd n) : ℂˣ) : ℂ) = lam ^ n
    rw [hn, map_zpow, Units.val_zpow_eq_zpow_val]
    congr 1
  refine ⟨x, fun a ↦ ?_⟩
  have ha_single_source :
      HasSum (fun n : ℤ ↦ (lp.single 1 n (a n : ℂ) : Seq)) a :=
    lp.hasSum_single (p := (1 : ℝ≥0∞)) (by norm_num) a
  have ha_single : HasSum (fun n : ℤ ↦ a n • delta n) a := by
    refine HasSum.congr_fun ha_single_source (fun n ↦ ?_)
    change
      a n • lp.single (E := fun _ : ℤ ↦ ℂ) 1 n 1 =
        lp.single (E := fun _ : ℤ ↦ ℂ) 1 n (a n)
    rw [← lp.single_smul]
    simp
  have hφ := (WeakDual.CharacterSpace.toCLM φ).hasSum ha_single
  have hφterms :
      HasSum (fun n : ℤ ↦ a n * lam ^ n)
        (WeakDual.CharacterSpace.toCLM φ a) := by
    refine HasSum.congr_fun hφ (fun n ↦ ?_)
    rw [map_smul]
    change a n * lam ^ n = a n * φ (delta n)
    rw [hdelta]
  have hφ' : HasSum (fun n : ℤ ↦ a n * lam ^ n) (φ a) := by
    rw [← congrFun (WeakDual.CharacterSpace.coe_toCLM φ) a]
    exact hφterms
  have hxsum' : HasSum (fun n : ℤ ↦ a n * lam ^ n) (synth a x) := by
    apply (hasSum_synth_apply (T := T) a x).congr
    intro n
    simp [fourier_apply, AddCircle.toCircle_zsmul, hx_coe]
  exact hφ'.unique hxsum'

end Submission.Helpers.Wiener
