import Mathlib
import ChallengeDeps

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

lemma metric_pairing_smooth
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (J : Set ℝ)
    (hg : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2 ((g p.1).inner p.2))
      (J ×ˢ univ))
    (X Y : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x))) :
    ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
      (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (J ×ˢ univ) := by
  have h : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (I.prod (modelWithCornersSelf ℝ ℝ)) ∞
      (fun p : ℝ × M => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) p.2
        ((g p.1).inner p.2 (X p.2) (Y p.2))) (J ×ˢ univ) :=
    hg.clm_bundle_apply₂ (hX.comp contMDiff_snd).contMDiffOn
      (hY.comp contMDiff_snd).contMDiffOn
  intro p hp
  exact (contMDiffWithinAt_totalSpace.mp (h p hp)).2

lemma metric_slice_smooth
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (J : Set ℝ)
    (hg : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2 ((g p.1).inner p.2))
      (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J) :
    ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x ((g t).inner x)) := by
  apply contMDiffOn_univ.mp
  exact hg.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun x _ => ⟨ht, mem_univ x⟩)

end Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge
