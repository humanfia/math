import Submission.P2M.Context_76b95a04445c40d09721d54beee9c376
import Submission.Theorems.Thm_Geometry_Equichordal_equalizer_rangeFactorization_isOpenMap
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Topology.IsLocalHomeomorph
                                                                               
                                                                  
                                         

open Geometry.Equichordal Set Filter Topology

theorem _root_.P2M_Sol_75c9f08f7f514f60ad6c7ef3f0432392.solution {X M N E : Type*}
    [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace N]
    (f : M → E) (g : N → E) (P : X → M × N)
    (hP : Continuous P) (hopen : IsOpenMap (fun x => (P x).1))
    (hg : IsLocallyInjective g) (hrel : ∀ x, f (P x).1 = g (P x).2)
    (hsep : Function.Injective (pointedImageGerm P)) :
    IsEmbedding P ∧ IsLocalHomeomorph (fun x => (P x).1) := by
  have ho : IsOpenMap (rangeFactorization P) :=
    equalizer_rangeFactorization_isOpenMap f g P hP hopen hg hrel
  have hc : Continuous (rangeFactorization P) := hP.subtype_mk _
  have hi : Function.Injective P := by
    intro x y hxy
    apply hsep
    apply Prod.ext hxy
    change Filter.map P (𝓝 x) = Filter.map P (𝓝 y)
    have hP' : P = Subtype.val ∘ rangeFactorization P := rfl
    rw [hP', ← Filter.map_map, ← Filter.map_map,
      ho.map_nhds_eq hc.continuousAt, ho.map_nhds_eq hc.continuousAt,
      show rangeFactorization P x = rangeFactorization P y from Subtype.ext hxy]
  have he : IsEmbedding P :=
    IsEmbedding.subtypeVal.comp
      (IsOpenEmbedding.of_continuous_injective_isOpenMap hc
        (fun x y hxy => hi (congrArg Subtype.val hxy)) ho).isEmbedding
  refine ⟨he, isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr ?_⟩
  intro x
  obtain ⟨V, hV, hxV, hiV⟩ := hg (P x).2
  let O := (fun z => (P z).2) ⁻¹' V
  have hO : IsOpen O := hV.preimage hP.snd
  refine ⟨O, hO.mem_nhds hxV,
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hP.fst.comp continuous_subtype_val) ?_ (hopen.comp hO.isOpenMap_subtype_val)⟩
  intro y z hyz
  apply Subtype.ext
  apply hi
  apply Prod.ext hyz
  exact hiV y.property z.property
    ((hrel y.val).symm.trans ((congrArg f hyz).trans (hrel z.val)))

