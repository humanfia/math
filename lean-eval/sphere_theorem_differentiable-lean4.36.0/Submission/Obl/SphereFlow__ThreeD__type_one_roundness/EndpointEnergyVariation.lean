import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.EnergyVariation
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.EndpointVariation

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace CoordinateVariation
open Set
open scoped ContDiff
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Endpoint corrections with two continuous parameter jets give a coordinate
energy variation. The corrections need not vanish away from the central curve. -/
noncomputable def endpointEnergyVariation
    {U : Set F} {a b δ : ℝ} {y T J W A A' A'' B B' B'' : ℝ → F}
    (hy : ContDiffOn ℝ 1 y (Icc a b)) (hJ : ContDiffOn ℝ 1 J (Icc a b))
    (hT : ContinuousOn T (Icc a b)) (hW : ContinuousOn W (Icc a b))
    (hy' : ∀ t ∈ Icc a b, HasDerivWithinAt y (T t) (Icc a b) t)
    (hJ' : ∀ t ∈ Icc a b, HasDerivWithinAt J (W t) (Icc a b) t)
    (hA : ContinuousOn A (Icc (-δ) δ)) (hAd : ContinuousOn A' (Icc (-δ) δ))
    (hAdd : ContinuousOn A'' (Icc (-δ) δ))
    (hB : ContinuousOn B (Icc (-δ) δ)) (hBd : ContinuousOn B' (Icc (-δ) δ))
    (hBdd : ContinuousOn B'' (Icc (-δ) δ))
    (hA' : ∀ r ∈ Ioo (-δ) δ, HasDerivAt A (A' r) r)
    (hA'' : ∀ r ∈ Ioo (-δ) δ, HasDerivAt A' (A'' r) r)
    (hB' : ∀ r ∈ Ioo (-δ) δ, HasDerivAt B (B' r) r)
    (hB'' : ∀ r ∈ Ioo (-δ) δ, HasDerivAt B' (B'' r) r)
    (hmem : ∀ r ∈ Icc (-δ) δ, ∀ t ∈ Icc a b,
      endpointVariation a b y J A B r t ∈ U) :
    EnergyVariation U a b δ := by
  let S : Set (ℝ × ℝ) := Icc (-δ) δ ×ˢ Icc a b
  have hα : ContDiff ℝ 1 (fun s : ℝ => 1 - (s - a) / (b - a)) := by fun_prop
  have hβ : ContDiff ℝ 1 (fun s : ℝ => (s - a) / (b - a)) := by fun_prop
  have hyc : ContinuousOn (fun z : ℝ × ℝ => y z.2) S :=
    hy.continuousOn.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hJc : ContinuousOn (fun z : ℝ × ℝ => J z.2) S :=
    hJ.continuousOn.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hTc : ContinuousOn (fun z : ℝ × ℝ => T z.2) S :=
    hT.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hWc : ContinuousOn (fun z : ℝ × ℝ => W z.2) S :=
    hW.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hAc : ContinuousOn (fun z : ℝ × ℝ => A z.1) S :=
    hA.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hAdc : ContinuousOn (fun z : ℝ × ℝ => A' z.1) S :=
    hAd.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hAddc : ContinuousOn (fun z : ℝ × ℝ => A'' z.1) S :=
    hAdd.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hBc : ContinuousOn (fun z : ℝ × ℝ => B z.1) S :=
    hB.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hBdc : ContinuousOn (fun z : ℝ × ℝ => B' z.1) S :=
    hBd.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hBddc : ContinuousOn (fun z : ℝ × ℝ => B'' z.1) S :=
    hBdd.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hαc : ContinuousOn (fun z : ℝ × ℝ => 1 - (z.2 - a) / (b - a)) S :=
    (hα.continuous.comp continuous_snd).continuousOn
  have hβc : ContinuousOn (fun z : ℝ × ℝ => (z.2 - a) / (b - a)) S :=
    (hβ.continuous.comp continuous_snd).continuousOn
  refine {
    p := endpointVariation a b y J A B
    q := endpointVelocity a b T W A B
    v := fun r t => J t + (1 - (t - a) / (b - a)) • A' r + ((t - a) / (b - a)) • B' r
    w := fun r t => W t + (b - a)⁻¹ • (B' r - A' r)
    A := fun r t => (1 - (t - a) / (b - a)) • A'' r + ((t - a) / (b - a)) • B'' r
    B := fun r _ => (b - a)⁻¹ • (B'' r - A'' r)
    mem := hmem
    p_cont := ((hyc.add (continuous_fst.continuousOn.smul hJc)).add (hαc.smul hAc)).add (hβc.smul hBc)
    q_cont := (hTc.add (continuous_fst.continuousOn.smul hWc)).add ((hBc.sub hAc).const_smul _)
    v_cont := (hJc.add (hαc.smul hAdc)).add (hβc.smul hBdc)
    w_cont := hWc.add ((hBdc.sub hAdc).const_smul _)
    A_cont := (hαc.smul hAddc).add (hβc.smul hBddc)
    B_cont := (hBddc.sub hAddc).const_smul _
    p_param := fun r hr t _ => hasDerivAt_endpointVariation_parameter (hA' r hr) (hB' r hr)
    q_param := fun r hr t _ => hasDerivAt_endpointVelocity_parameter (hA' r hr) (hB' r hr)
    v_param := ?_
    w_param := ?_
    p_smooth := ?_
    p_time := ?_
    v_time_zero := ?_
    A_time_zero := ?_ }
  · intro r hr t _
    have h := (((hA'' r hr).const_smul (1 - (t - a) / (b - a))).const_add (J t)).add
      ((hB'' r hr).const_smul ((t - a) / (b - a)))
    exact h
  · intro r hr t _
    have h := (((hB'' r hr).sub (hA'' r hr)).const_smul (b - a)⁻¹).const_add (W t)
    exact h
  · intro r _
    exact ((hy.add (hJ.const_smul r)).add (hα.contDiffOn.smul contDiffOn_const)).add
      (hβ.contDiffOn.smul contDiffOn_const)
  · intro r _ t ht
    have hd := (((hasDerivAt_id t).sub_const a).div_const (b - a))
    have h := (((hy' t ht).add ((hJ' t ht).const_smul r)).add
      ((hd.const_sub 1).hasDerivWithinAt.smul_const (A r))).add
      (hd.hasDerivWithinAt.smul_const (B r))
    convert h using 1
    · funext s
      rfl
    · simp only [endpointVelocity, div_eq_mul_inv, one_mul]
      module
  · intro t ht
    have hd := (((hasDerivAt_id t).sub_const a).div_const (b - a))
    have h := ((hJ' t ht).add ((hd.const_sub 1).hasDerivWithinAt.smul_const (A' 0))).add
      (hd.hasDerivWithinAt.smul_const (B' 0))
    convert h using 1
    · funext s
      rfl
    · simp only [div_eq_mul_inv, one_mul]
      module
  · intro t _
    exact (hasDerivAt_endpointAcceleration_time a b t (A'' 0) (B'' 0)).hasDerivWithinAt

end CoordinateVariation
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
