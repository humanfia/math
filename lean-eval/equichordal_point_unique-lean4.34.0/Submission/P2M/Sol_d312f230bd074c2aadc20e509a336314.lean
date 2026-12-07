import Submission.P2M.Context_61d0664140e14185acc163f18dbbad0f
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
                                                                  

open Geometry.Equichordal Set Filter Topology Function

theorem _root_.P2M_Sol_d312f230bd074c2aadc20e509a336314.solution {I X A : Type*} {U B : I → Type*}
    [TopologicalSpace X] [∀ i, TopologicalSpace (U i)]
    (P : X → A) (e : ∀ i, U i → X) (j : ∀ i, B i → A)
    (p : ∀ i, U i → B i)
    (he : ∀ i, IsOpenEmbedding (e i)) (hj : ∀ i, Injective (j i))
    (hcover : ∀ x y : X, ∃ i a b, e i a = x ∧ e i b = y)
    (hcomm : ∀ i, P ∘ e i = j i ∘ p i)
    (hprimitive : ∀ i, Injective (pointedImageGerm (p i)))
    (hlocal : ∀ i a, ∃ V : Set (U i), IsOpen V ∧ a ∈ V ∧ InjOn (p i) V)
    (hnonconstant : ∀ i a, ¬ ∀ᶠ b in 𝓝 a, p i b = p i a) :
    Injective (pointedImageGerm P) ∧
      (∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ InjOn P V) ∧
      (∀ x, ¬ ∀ᶠ y in 𝓝 x, P y = P x) ∧
      ∀ i a, pointedImageGerm P (e i a) =
        (j i (p i a), Filter.map (j i) (Filter.map (p i) (𝓝 a))) := by
  have hvalue (i : I) (a : U i) : P (e i a) = j i (p i a) :=
    congrFun (hcomm i) a
  have hfilter (i : I) (a : U i) :
      Filter.map P (𝓝 (e i a)) = Filter.map (j i) (Filter.map (p i) (𝓝 a)) := by
    rw [← (he i).map_nhds_eq a, Filter.map_map, hcomm i, ← Filter.map_map]
  have hgerm (i : I) (a : U i) : pointedImageGerm P (e i a) =
      (j i (p i a), Filter.map (j i) (Filter.map (p i) (𝓝 a))) :=
    Prod.ext (hvalue i a) (hfilter i a)
  refine ⟨?_, ?_, ?_, hgerm⟩
  · intro x y h
    obtain ⟨i, a, b, rfl, rfl⟩ := hcover x y
    apply congrArg (e i)
    apply hprimitive i
    change (p i a, Filter.map (p i) (𝓝 a)) = (p i b, Filter.map (p i) (𝓝 b))
    apply Prod.ext
    · exact hj i (by simpa only [hgerm] using congrArg Prod.fst h)
    · exact Filter.map_injective (hj i)
        (by simpa only [hgerm] using congrArg Prod.snd h)
  · intro x
    obtain ⟨i, a, _, rfl, _⟩ := hcover x x
    obtain ⟨V, hVo, haV, hVi⟩ := hlocal i a
    refine ⟨e i '' V, (he i).isOpenMap _ hVo, ⟨a, haV, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    exact congrArg (e i) (hVi hu hv (hj i (by simpa only [hvalue] using huv)))
  · intro x hx
    obtain ⟨i, a, _, rfl, _⟩ := hcover x x
    apply hnonconstant i a
    filter_upwards [(he i).continuous.continuousAt.eventually hx] with b hb
    exact hj i (by simpa only [hvalue] using hb)

