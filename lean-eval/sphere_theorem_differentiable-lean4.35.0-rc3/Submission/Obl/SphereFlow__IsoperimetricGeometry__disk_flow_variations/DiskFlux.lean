import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskNormal

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram)

theorem integral_unitDisk_div_of_neighborhood {P Q : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hD : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ U)
    (hP : ContDiffOn ℝ 2 P U) (hQ : ContDiffOn ℝ 2 Q U) :
    (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
      fderiv ℝ P p (1, 0) + fderiv ℝ Q p (0, 1)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        P (Real.cos θ, Real.sin θ) * Real.cos θ +
          Q (Real.cos θ, Real.sin θ) * Real.sin θ := by
  have h := Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.integral_disk_curl_local hU hD hQ.neg hP
  have hneg (p : ℝ × ℝ) : fderiv ℝ (fun x => -Q x) p = -fderiv ℝ Q p := fderiv_neg
  simpa only [Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.parameterDisk,
    hneg, neg_apply, sub_neg_eq_add,
    Pi.neg_apply, neg_mul_neg, add_comm] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

set_option backward.isDefEq.respectTransparency false in
theorem diskGram_smul
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (F : ℝ × ℝ → M) (p v w : ℝ × ℝ) (a b : ℝ) :
    diskGram g F p (a • v) (b • w) = a * b * diskGram g F p v w := by
  unfold diskGram
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

variable [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [IsManifold I ∞ M]

theorem exists_conformal_disk_normal_field
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (hdim : Module.finrank ℝ E = 2) {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {u : M → ℝ} (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u) :
    ∃ X : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ X ∧ ∀ p : ℝ × ℝ,
      p.1 ^ 2 + p.2 ^ 2 = 1 →
      diskGram g F p (X p) (-p.2, p.1) = 0 ∧
      Real.exp (2 * u (F p)) * diskGram g F p (X p) (X p) = 1 ∧
      (Real.exp (2 * u (F p)) * Real.sqrt
        (diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
          diskGram g F p (1, 0) (0, 1) ^ 2)) * ((X p).1 * p.1 + (X p).2 * p.2) =
        Real.exp (u (F p)) * Real.sqrt (diskGram g F p (-p.2, p.1) (-p.2, p.1)) := by
  obtain ⟨N, hN, hNfacts⟩ := exists_disk_normal_field g hg hdim hF
  have ha : ContDiffOn ℝ ∞ (fun p => Real.exp (-u (F p)))
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} :=
    ((hu.comp_contMDiffOn hF.1).contDiffOn.neg).exp
  obtain ⟨a, ha, hae⟩ := exists_contDiff_vector_extension_near_closed
    isCompact_diskDomain.isClosed (isOpen_lt (by fun_prop) continuous_const)
    (fun p hp => lt_of_le_of_lt hp (show (1 : ℝ) < 2 by norm_num)) ha
  refine ⟨fun p => a p • N p, ha.smul hN, ?_⟩
  intro p hp
  obtain ⟨hn0, hn1, hnflux⟩ := hNfacts p hp
  have haeq := (hae p hp.le).self_of_nhds
  dsimp only
  rw [haeq]
  refine ⟨?_, ?_, ?_⟩
  · have h := diskGram_smul g F p (N p) (-p.2, p.1) (Real.exp (-u (F p))) 1
    simpa only [one_smul, hn0, mul_zero] using h
  · rw [diskGram_smul, hn1, mul_one]
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 1 <;> congr 1 <;> ring
  · calc
      _ = (Real.exp (2 * u (F p)) * Real.exp (-u (F p))) *
          (Real.sqrt (diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
            diskGram g F p (1, 0) (0, 1) ^ 2) * ((N p).1 * p.1 + (N p).2 * p.2)) := by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      _ = _ := by rw [hnflux, ← Real.exp_add]; congr 2 <;> ring

theorem conformal_disk_normal_flux_integral
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (hdim : Module.finrank ℝ E = 2) {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {u : M → ℝ} (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u)
    {X : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X)
    (hflux : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 1 →
      (Real.exp (2 * u (F p)) * Real.sqrt
        (diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
          diskGram g F p (1, 0) (0, 1) ^ 2)) * ((X p).1 * p.1 + (X p).2 * p.2) =
        Real.exp (u (F p)) * Real.sqrt (diskGram g F p (-p.2, p.1) (-p.2, p.1))) :
    let ρ := fun p => Real.exp (2 * u (F p)) * Real.sqrt
      (diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
        diskGram g F p (1, 0) (0, 1) ^ 2)
    (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
      fderiv ℝ (fun q => ρ q * (X q).1) p (1, 0) +
        fderiv ℝ (fun q => ρ q * (X q).2) p (0, 1)) = diskLength g u F := by
  intro ρ
  obtain ⟨U, hU, hDU, hU2, _, hdU⟩ := (IsEmbeddedDisk.exists_regular_neighborhood (hF := hF)) g hg hdim
  have hA := (contMDiffOn_diskGram g hg hF (1, 0) (1, 0)).contDiffOn.mono hU2
  have hB := (contMDiffOn_diskGram g hg hF (1, 0) (0, 1)).contDiffOn.mono hU2
  have hC := (contMDiffOn_diskGram g hg hF (0, 1) (0, 1)).contDiffOn.mono hU2
  have huF : ContDiffOn ℝ ∞ (fun p => u (F p)) U :=
    (hu.comp_contMDiffOn hF.1).contDiffOn.mono hU2
  have hρ : ContDiffOn ℝ ∞ ρ U := ((contDiffOn_const.mul huF).exp).mul
    (((hA.mul hC).sub (hB.pow 2)).sqrt
      (fun p hp => (gram_det_pos_of_injective g _ (hdU p hp)).ne'))
  rw [integral_unitDisk_div_of_neighborhood hU hDU
    ((hρ.mul hX.fst.contDiffOn).of_le (by simp))
    ((hρ.mul hX.snd.contDiffOn).of_le (by simp))]
  apply intervalIntegral.integral_congr
  intro θ hθ
  dsimp only
  calc
    _ = ρ (Real.cos θ, Real.sin θ) *
        ((X (Real.cos θ, Real.sin θ)).1 * Real.cos θ +
          (X (Real.cos θ, Real.sin θ)).2 * Real.sin θ) := by ring
    _ = _ := hflux _ (Real.cos_sq_add_sin_sq θ)

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
