import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskJacobian

open Set Filter
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram)

local instance : IsBoundedSMul ℝ ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) := by
  convert (NormedSpace.toIsBoundedSMul (𝕜 := ℝ)
    (E := ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ))) using 1

noncomputable def planarMetricForm (A B C : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  let f := ContinuousLinearMap.fst ℝ ℝ ℝ
  let s := ContinuousLinearMap.snd ℝ ℝ ℝ
  A • f.smulRight f + B • (f.smulRight s + s.smulRight f) + C • s.smulRight s

set_option synthInstance.maxHeartbeats 400000 in
lemma planarMetricForm_apply (A B C : ℝ) (v w : ℝ × ℝ) :
    planarMetricForm A B C v w = planarMetricPairing A B C v w := by
  simp [planarMetricForm, planarMetricPairing]
  ring

lemma planarMetricForm_symm (A B C : ℝ) (v w : ℝ × ℝ) :
    planarMetricForm A B C v w = planarMetricForm A B C w v := by
  simp only [planarMetricForm_apply, planarMetricPairing]
  ring

lemma contDiff_planarMetricForm
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B C : V → ℝ} {n : WithTop ℕ∞}
    (hA : ContDiff ℝ n A) (hB : ContDiff ℝ n B) (hC : ContDiff ℝ n C) :
    ContDiff ℝ n (fun p => planarMetricForm (A p) (B p) (C p)) := by
  dsimp only [planarMetricForm]
  exact ((hA.smul contDiff_const).add (hB.smul contDiff_const)).add (hC.smul contDiff_const)

lemma contDiffOn_planarMetricForm
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B C : V → ℝ} {U : Set V} {n : WithTop ℕ∞}
    (hA : ContDiffOn ℝ n A U) (hB : ContDiffOn ℝ n B U) (hC : ContDiffOn ℝ n C U) :
    ContDiffOn ℝ n (fun p => planarMetricForm (A p) (B p) (C p)) U := by
  dsimp only [planarMetricForm]
  exact ((hA.smul contDiffOn_const).add (hB.smul contDiffOn_const)).add (hC.smul contDiffOn_const)

theorem hasDerivAt_fderiv_quadraticPerturbation_zero
    {X Y : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) (v : ℝ × ℝ) :
    HasDerivAt (fun r => fderiv ℝ (quadraticPerturbation X Y r) p v)
      (fderiv ℝ X p v) 0 := by
  simp only [fderiv_quadraticPerturbation hX hY]
  have h := (((hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.id ℝ (ℝ × ℝ))).add
    ((hasDerivAt_id 0).smul_const (fderiv ℝ X p))).add
    ((((hasDerivAt_id (0 : ℝ)).pow 2).div_const 2).smul_const (fderiv ℝ Y p))).clm_apply
      (hasDerivAt_const 0 v)
  convert h using 1 <;> simp

set_option backward.isDefEq.respectTransparency false in
/-- Derivative of the squared boundary speed under a parameter perturbation. -/
theorem hasDerivAt_quadratic_speed_sq
    {G : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    {X Y : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (v : ℝ × ℝ)
    (hG : DifferentiableAt ℝ G p) (hX : DifferentiableAt ℝ X p)
    (hY : DifferentiableAt ℝ Y p) (hsymm : ∀ a b, G p a b = G p b a) :
    HasDerivAt (fun r => G (quadraticPerturbation X Y r p)
        (fderiv ℝ (quadraticPerturbation X Y r) p v)
        (fderiv ℝ (quadraticPerturbation X Y r) p v))
      ((fderiv ℝ G p (X p)) v v + 2 * G p (fderiv ℝ X p v) v) 0 := by
  have hGr : HasDerivAt (fun r => G (quadraticPerturbation X Y r p))
      (fderiv ℝ G p (X p)) 0 := by
    have hG' : HasFDerivAt G (fderiv ℝ G p) (quadraticPerturbation X Y 0 p) := by
      simpa [quadraticPerturbation] using hG.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (E := ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ))
      (F := ℝ × ℝ) (l := G) (l' := fderiv ℝ G p) 0 hG'
      (hasDerivAt_quadraticPerturbation_zero X Y p)
  have hvr := hasDerivAt_fderiv_quadraticPerturbation_zero hX hY v
  have h := (hGr.clm_apply hvr).clm_apply hvr
  convert h using 1
  · simp only [quadraticPerturbation, zero_smul, zero_add, add_zero,
      fderiv_quadraticPerturbation hX hY, ContinuousLinearMap.id_apply,
      add_apply, smul_apply, zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
    rw [hsymm v (fderiv ℝ X p v)]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

noncomputable def diskMetricForm
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (F : ℝ × ℝ → M) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  planarMetricForm (diskGram g F p (1, 0) (1, 0)) (diskGram g F p (1, 0) (0, 1))
    (diskGram g F p (0, 1) (0, 1))

lemma diskMetricForm_apply (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (F : ℝ × ℝ → M) (p v w : ℝ × ℝ) :
    diskMetricForm g F p v w = diskGram g F p v w := by
  rw [diskMetricForm, planarMetricForm_apply, diskGram_eq_planarMetricPairing g F p v w]

variable [IsManifold I ∞ M]

theorem contDiffOn_diskMetricForm
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F) :
    ContDiffOn ℝ ∞ (diskMetricForm g F) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} :=
  contDiffOn_planarMetricForm (contMDiffOn_diskGram g hg hF (1, 0) (1, 0)).contDiffOn
    (contMDiffOn_diskGram g hg hF (1, 0) (0, 1)).contDiffOn
    (contMDiffOn_diskGram g hg hF (0, 1) (0, 1)).contDiffOn

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
