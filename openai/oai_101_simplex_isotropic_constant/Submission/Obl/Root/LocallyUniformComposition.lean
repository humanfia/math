import Mathlib
open Filter Topology
namespace Submission.Obl.Root
lemma locallyUniform_iff_joint {X Y α : Type*} [TopologicalSpace X] [UniformSpace Y]
    {l : Filter α} {f : X → Y} {F : α → X → Y} (hf : Continuous f) :
    TendstoLocallyUniformly F f l ↔
      ∀ x, Tendsto (fun p : α × X => F p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (f x)) := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  constructor
  · intro h x
    exact (hf.continuousAt.tendsto.comp tendsto_snd).congr_uniformity (h x)
  · intro h x
    exact ((hf.continuousAt.tendsto.comp tendsto_snd).prodMk_nhds (h x)).mono_right
      (nhds_le_uniformity _)

lemma locallyUniform_comp_varying {X Y Z α : Type*}
    [TopologicalSpace X] [UniformSpace Y] [UniformSpace Z]
    {l : Filter α} {f : X → Y} {F : α → X → Y} {g : Y → Z} {G : α → Y → Z}
    (hf : Continuous f) (hg : Continuous g)
    (hF : TendstoLocallyUniformly F f l) (hG : TendstoLocallyUniformly G g l) :
    TendstoLocallyUniformly (fun n x => G n (F n x)) (fun x => g (f x)) l := by
  apply (locallyUniform_iff_joint (hg.comp hf)).2
  intro x
  exact ((locallyUniform_iff_joint hg).1 hG (f x)).comp
    (tendsto_fst.prodMk ((locallyUniform_iff_joint hf).1 hF x))
end Submission.Obl.Root
