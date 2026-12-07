import Submission.P2M.Context_b51c718c23904c65bada66e118cc92be
import Submission.Theorems.Thm_Geometry_Equichordal_proper_primitive_curves_biholomorphic_of_equal_image
                                                                                             

open Geometry.Equichordal Topology Filter Set Function TopologicalSpace
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_da0ce1d8b29a42d18fc45790cee57037.solution {X Y A B M E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [TopologicalSpace A] [TopologicalSpace B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M]
    (i : A → M) (hi : IsClosedEmbedding i)
    (t : A → B) (ht : IsOpenEmbedding t)
    (p : X → A) (q : Y → B) (hp : IsProperMap p) (hq : IsProperMap q)
    (hpn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, p z = p x)
    (hqn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, q z = q y)
    (hplocal : ∀ x, ∃ W ∈ 𝓝 x, InjOn p W)
    (hqlocal : ∀ y, ∃ W ∈ 𝓝 y, InjOn q W)
    (hpsep : Injective (pointedImageGerm p))
    (hqsep : Injective (pointedImageGerm q))
    (hpa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (i ∘ p))
    (himage : range p = t ⁻¹' range q) :
    let V : Opens Y := ⟨q ⁻¹' range t, ht.isOpen_range.preimage hq.continuous⟩
    ∀ (r : V → A) (_hr : ∀ y, q y.val = t (r y)),
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (i ∘ r) →
      ∃ e : X ≃ₜ V,
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm ∧
        IsOpenEmbedding (fun x => (e x).val) ∧
        r ∘ e = p ∧ (∀ x, q (e x).val = t (p x)) ∧
        range (fun x => (e x).val) = q ⁻¹' range t ∧
        (∀ x, pointedImageGerm q (e x).val = pointedImageGerm (t ∘ p) x) ∧
        (∀ k : X → Y, Continuous k → (∀ x, q (k x) = t (p x)) →
          k = fun x => (e x).val) ∧
        (∀ a : A, ∃ d : {x : X // p x = a} ≃ₜ {y : Y // q y = t a},
          ∀ x, (d x).val = (e x.val).val) ∧
        ∃ d : X ≃ₜ {z : A × Y // t z.1 = q z.2},
          ∀ x, (d x).val = (p x, (e x).val) := by
  classical
  dsimp only
  let V : Opens Y := ⟨q ⁻¹' range t, ht.isOpen_range.preimage hq.continuous⟩
  intro r hr hra
  have hrc : Continuous r := hi.isEmbedding.isInducing.continuous_iff.mpr hra.continuous
  have hrp : IsProperMap r := by
    refine ⟨hrc, ?_⟩
    intro F a ha
    have hm : MapClusterPt (t a) (map (Subtype.val : V → Y) F) q := by
      have hm := ha.map ht.continuous.continuousAt tendsto_map
      simpa only [MapClusterPt, Filter.map_map, Function.comp_def, hr] using hm
    obtain ⟨y, hy, hyc⟩ := hq.clusterPt_of_mapClusterPt hm
    have hyV : y ∈ V := ⟨a, hy.symm⟩
    refine ⟨⟨y, hyV⟩, ht.injective ((hr _).symm.trans hy), ?_⟩
    exact IsEmbedding.subtypeVal.isInducing.mapClusterPt_iff.mp hyc
  have hFn (x : X) : ¬ ∀ᶠ z in 𝓝 x, (i ∘ p) z = (i ∘ p) x := by
    intro he
    exact hpn x (he.mono fun z hz => hi.injective hz)
  have hRn (y : V) : ¬ ∀ᶠ z in 𝓝 y, (i ∘ r) z = (i ∘ r) y := by
    intro he
    apply hqn y.val
    rw [← V.isOpenEmbedding'.map_nhds_eq y]
    change ∀ᶠ z : V in 𝓝 y, q z.val = q y.val
    filter_upwards [he] with z hz
    rw [hr z, hr y, hi.injective hz]
  have hFl (x : X) : ∃ W ∈ 𝓝 x, InjOn (i ∘ p) W := by
    obtain ⟨W, hW, hWi⟩ := hplocal x
    exact ⟨W, hW, fun _ ha _ hb hab => hWi ha hb (hi.injective hab)⟩
  have hRl (y : V) : ∃ W ∈ 𝓝 y, InjOn (i ∘ r) W := by
    obtain ⟨W, hW, hWi⟩ := hqlocal y.val
    refine ⟨Subtype.val ⁻¹' W, continuous_subtype_val.continuousAt.preimage_mem_nhds hW, ?_⟩
    intro a ha b hb hab
    apply Subtype.ext
    apply hWi ha hb
    rw [hr a, hr b, hi.injective hab]
  have hFs : Injective (pointedImageGerm (i ∘ p)) := by
    intro x y hxy
    apply hpsep
    apply Prod.ext
    · exact hi.injective (congrArg Prod.fst hxy)
    apply Filter.map_injective hi.injective
    simpa only [pointedImageGerm, Filter.map_map] using congrArg Prod.snd hxy
  have hRs : Injective (pointedImageGerm (i ∘ r)) := by
    intro x y hxy
    apply Subtype.ext
    apply hqsep
    apply Prod.ext
    · change q x.val = q y.val
      rw [hr x, hr y]
      exact congrArg t (hi.injective (congrArg Prod.fst hxy))
    · have he : map r (𝓝 x) = map r (𝓝 y) := by
        apply Filter.map_injective hi.injective
        simpa only [pointedImageGerm, Filter.map_map] using congrArg Prod.snd hxy
      change map q (𝓝 x.val) = map q (𝓝 y.val)
      rw [← V.isOpenEmbedding'.map_nhds_eq x, ← V.isOpenEmbedding'.map_nhds_eq y,
        Filter.map_map, Filter.map_map]
      simpa only [Filter.map_map, Function.comp_def, hr] using congrArg (map t) he
  have hFR : range (i ∘ p) = range (i ∘ r) := by
    ext m
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := himage.subset ⟨x, rfl⟩
      have hyV : y ∈ V := ⟨p x, hy.symm⟩
      refine ⟨⟨y, hyV⟩, ?_⟩
      exact congrArg i (ht.injective ((hr _).symm.trans hy))
    · rintro ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := himage.symm.subset ⟨y.val, hr y⟩
      exact ⟨x, congrArg i hx⟩
  obtain ⟨e, hea, heia, heq, heg, heu⟩ :=
    proper_primitive_curves_biholomorphic_of_equal_image (i ∘ p) (i ∘ r) hpa hra
      (hi.isProperMap.comp hp) (hi.isProperMap.comp hrp)
      hFn hRn hFl hRl hFs hRs hFR
  have her (x : X) : r (e x) = p x := hi.injective (congrFun heq x)
  have heproj (x : X) : q (e x).val = t (p x) := (hr (e x)).trans (congrArg t (her x))
  have heo : IsOpenEmbedding (fun x => (e x).val) := V.isOpenEmbedding'.comp e.isOpenEmbedding
  refine ⟨e, hea, heia, heo, funext her, heproj, ?_, ?_, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (e x).property
    · intro hy
      exact ⟨e.symm ⟨y, hy⟩, congrArg (Subtype.val : V → Y) (e.apply_symm_apply _)⟩
  · intro x
    apply Prod.ext (heproj x)
    change map q (𝓝 (e x).val) = map (t ∘ p) (𝓝 x)
    rw [← heo.map_nhds_eq x, Filter.map_map]
    exact congrArg (fun f : X → B => map f (𝓝 x)) (funext heproj)
  · intro k hkc hk
    let kV : X → V := fun x => ⟨k x, ⟨p x, (hk x).symm⟩⟩
    have hkR : (i ∘ r) ∘ kV = i ∘ p := by
      funext x
      exact congrArg i (ht.injective ((hr (kV x)).symm.trans (hk x)))
    have he := heu kV (hkc.subtype_mk _) hkR
    exact funext fun x => congrArg (Subtype.val : V → Y) (congrFun he x)
  · intro a
    let d : {x : X // p x = a} ≃ₜ {y : Y // q y = t a} :=
      { toFun := fun x => ⟨(e x.val).val, (heproj x.val).trans (congrArg t x.property)⟩
        invFun := fun y => ⟨e.symm ⟨y.val, ⟨a, y.property.symm⟩⟩, by
          rw [← her, e.apply_symm_apply]
          exact ht.injective ((hr _).symm.trans y.property)⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
        right_inv := fun y => Subtype.ext
          (congrArg (Subtype.val : V → Y) (e.apply_symm_apply _))
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ⟨d, fun _ => rfl⟩
  · let d : X ≃ₜ {z : A × Y // t z.1 = q z.2} :=
      { toFun := fun x => ⟨(p x, (e x).val), (heproj x).symm⟩
        invFun := fun z => e.symm ⟨z.val.2, ⟨z.val.1, z.property⟩⟩
        left_inv := fun x => e.symm_apply_apply x
        right_inv := by
          intro z
          apply Subtype.ext
          apply Prod.ext
          · change p (e.symm ⟨z.val.2, ⟨z.val.1, z.property⟩⟩) = z.val.1
            apply ht.injective
            rw [← heproj, e.apply_symm_apply]
            exact z.property.symm
          · exact congrArg (Subtype.val : V → Y) (e.apply_symm_apply _)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ⟨d, fun _ => rfl⟩

