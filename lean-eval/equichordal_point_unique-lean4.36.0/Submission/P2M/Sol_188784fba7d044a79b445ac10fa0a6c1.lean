import Submission.P2M.Context_284b47f4f38d486bb7421e3037355c0f
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_compatible_fiber_product_proper_normalization
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_local_models_proper_normalization
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_manifold_equalizer_open_discrete_projections
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Homeomorph.Lemmas
                                                                                                  
                                                                                      
                                                                                                     
                                                        
                                                      
                                         

open Geometry.Equichordal Set Filter Topology TopologicalSpace IsManifold
open scoped Manifold ContDiff

private theorem germ_postcomp {A B C D : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    (f : A → C) (g : B → C) (k : C → D) (a : A) (b : B)
    (h : pointedImageGerm f a = pointedImageGerm g b) :
    pointedImageGerm (k ∘ f) a = pointedImageGerm (k ∘ g) b := by
  refine Prod.ext (congrArg k (congrArg Prod.fst h)) ?_
  change Filter.map (k ∘ f) (𝓝 a) = Filter.map (k ∘ g) (𝓝 b)
  rw [← Filter.map_map, ← Filter.map_map]
  exact congrArg (Filter.map k) (congrArg Prod.snd h)

private theorem germ_open_restriction {A B : Type*} [TopologicalSpace A]
    (f : A → B) (U : Opens A) (x : U) :
    pointedImageGerm (f ∘ Subtype.val : U → B) x = pointedImageGerm f x.val := by
  refine Prod.ext rfl ?_
  change Filter.map (f ∘ Subtype.val) (𝓝 x) = Filter.map f (𝓝 x.val)
  rw [← Filter.map_map]
  exact congrArg (Filter.map f) (U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x)

private theorem finite_fibers_nonconstant {X Z : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (p : X → Z) (hfinite : ∀ z, (p ⁻¹' {z}).Finite) (x : X) :
    ¬ ∀ᶠ y in 𝓝 x, p y = p x := by
  intro h
  let e := extChartAt 𝓘(ℂ, ℂ) x
  have he : e '' (p ⁻¹' {p x}) ∈ 𝓝 (e x) := by
    rw [← map_extChartAt_nhds_of_boundaryless (I := 𝓘(ℂ, ℂ)) x]
    exact Filter.image_mem_map h
  exact (infinite_of_mem_nhds (e x) he) ((hfinite (p x)).image e)

theorem _root_.P2M_Sol_188784fba7d044a79b445ac10fa0a6c1.solution {M N : Type} {Y E : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (f : M → Y) (g : N → Y)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y) :
    let S : Set (M × N) := {p | f p.1 = g p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      T2Space X ∧ SecondCountableTopology X ∧
      ∃ c : ChartedSpace ℂ X, letI := c;
        IsManifold 𝓘(ℂ, ℂ) ω X ∧ ∃ π : X → M × N,
          ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π ∧ range π = S ∧
          IsProperMap π ∧ (∀ p : M × N, (π ⁻¹' {p}).Finite) ∧
          (∀ x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ InjOn π W) ∧
          Function.Injective (pointedImageGerm π) ∧
          (IsOpenMap (fun x => (π x).1) ∧
            ∀ a : M, IsDiscrete ((fun x => (π x).1) ⁻¹' {a})) ∧
          (IsOpenMap (fun x => (π x).2) ∧
            ∀ b : N, IsDiscrete ((fun x => (π x).2) ⁻¹' {b})) ∧
          ∀ x,
            (¬ ∀ᶠ z in 𝓝 x, (π z).1 = (π x).1) ∧
            (¬ ∀ᶠ z in 𝓝 x, (π z).2 = (π x).2) ∧
            (¬ ∀ᶠ z in 𝓝 x, f (π z).1 = f (π x).1) := by
  classical
  dsimp only
  let S : Set (M × N) := {p | f p.1 = g p.2 ∧
    Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
  have hlocal (a : M × N) : ∃ W : Opens (M × N), a ∈ W ∧
      ∃ (X : Type) (t : TopologicalSpace X), letI := t;
        SecondCountableTopology X ∧ ∃ c : ChartedSpace ℂ X, letI := c;
          IsManifold 𝓘(ℂ, ℂ) ω X ∧ ∃ p : X → M × N,
            ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω p ∧
            (∀ x, ¬ ∀ᶠ z in 𝓝 x, p z = p x) ∧
            ∃ hm : ∀ x, p x ∈ W,
              IsProperMap (fun x => (⟨p x, hm x⟩ : W)) ∧
              range p = S ∩ (W : Set (M × N)) := by
    by_cases ha : f a.1 = g a.2
    · let e := chartAt E (f a.1)
      let U : Opens M := ⟨f ⁻¹' e.source, e.open_source.preimage hf.continuous⟩
      let V : Opens N := ⟨g ⁻¹' e.source, e.open_source.preimage hg.continuous⟩
      let W : Opens (M × N) := ⟨(U : Set M) ×ˢ (V : Set N), U.isOpen.prod V.isOpen⟩
      let F : U → E := fun x => e (f x.val)
      let G : V → E := fun x => e (g x.val)
      let J : U × V → M × N := Prod.map Subtype.val Subtype.val
      have hFa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω F := fun x =>
        (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas _) x.property).comp x
          ((hf x.val).comp x (contMDiff_subtype_val x))
      have hGa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω G := fun x =>
        (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas _) x.property).comp x
          ((hg x.val).comp x (contMDiff_subtype_val x))
      have hFn (x : U) : ¬ ∀ᶠ z in 𝓝 x, F z = F x := by
        intro h
        have h' : ∀ᶠ z in 𝓝 x, f z.val = f x.val :=
          h.mono fun z hz => e.injOn z.property x.property hz
        have he := U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x
        apply hfn x.val
        rw [← he]
        exact h'
      have hGn (x : V) : ¬ ∀ᶠ z in 𝓝 x, G z = G x := by
        intro h
        have h' : ∀ᶠ z in 𝓝 x, g z.val = g x.val :=
          h.mono fun z hz => e.injOn z.property x.property hz
        have he := V.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x
        apply hgn x.val
        rw [← he]
        exact h'
      have hcompat (u : U) (v : V) :
          (F u = G v ∧ Filter.map F (𝓝 u) = Filter.map G (𝓝 v)) ↔ J (u, v) ∈ S := by
        have hFu : pointedImageGerm F u = pointedImageGerm (e ∘ f) u.val :=
          germ_open_restriction (e ∘ f) U u
        have hGv : pointedImageGerm G v = pointedImageGerm (e ∘ g) v.val :=
          germ_open_restriction (e ∘ g) V v
        have hFi : pointedImageGerm (e.symm ∘ F) u = pointedImageGerm f u.val := by
          have he : e.symm ∘ F = f ∘ Subtype.val := funext fun x => e.left_inv x.property
          rw [he]
          exact germ_open_restriction f U u
        have hGi : pointedImageGerm (e.symm ∘ G) v = pointedImageGerm g v.val := by
          have he : e.symm ∘ G = g ∘ Subtype.val := funext fun x => e.left_inv x.property
          rw [he]
          exact germ_open_restriction g V v
        constructor
        · rintro ⟨he, hm⟩
          have h := hFi.symm.trans ((germ_postcomp F G e.symm u v (Prod.ext he hm)).trans hGi)
          exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        · rintro ⟨he, hm⟩
          have h := hFu.trans ((germ_postcomp f g e u.val v.val (Prod.ext he hm)).trans hGv.symm)
          exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      obtain ⟨X, t, hT2, hSC, c, hM, p, hp, hrange, _, _, hfinite, hproper, _⟩ :=
        holomorphic_compatible_fiber_product_proper_normalization F G hFa hGa hFn hGn
      letI := t
      letI := hSC
      letI := c
      letI := hM
      let P := J ∘ p
      have hJinj : Function.Injective J := by
        intro x y h
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
      have hPa : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω P :=
        (contMDiff_subtype_val.comp hp.fst).prodMk (contMDiff_subtype_val.comp hp.snd)
      have hPf (v : M × N) : (P ⁻¹' {v}).Finite := by
        by_cases hv : ∃ w, J w = v
        · obtain ⟨w, rfl⟩ := hv
          apply (hfinite w).subset
          intro x hx
          exact hJinj hx
        · have he : P ⁻¹' {v} = ∅ := by
            ext x
            simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
            intro hx
            exact hv ⟨p x, hx⟩
          rw [he]
          exact finite_empty
      have hm (x : X) : P x ∈ W := ⟨(p x).1.property, (p x).2.property⟩
      refine ⟨W, ⟨mem_chart_source E _, by change g a.2 ∈ e.source; rw [← ha]; exact mem_chart_source E _⟩,
        X, t, hSC, c, hM, P, hPa, finite_fibers_nonconstant P hPf, hm, ?_, ?_⟩
      · exact (Homeomorph.Set.prod (U : Set M) (V : Set N)).symm.isProperMap.comp hproper
      · ext w
        constructor
        · rintro ⟨x, rfl⟩
          have hx : p x ∈ {z | F z.1 = G z.2 ∧ Filter.map F (𝓝 z.1) = Filter.map G (𝓝 z.2)} := by
            rw [← hrange]
            exact mem_range_self x
          exact ⟨(hcompat _ _).mp hx, hm x⟩
        · rintro ⟨hw, hW⟩
          let u : U := ⟨w.1, hW.1⟩
          let v : V := ⟨w.2, hW.2⟩
          have huv : (u, v) ∈ range p := by
            rw [hrange]
            exact (hcompat u v).mpr hw
          obtain ⟨x, hx⟩ := huv
          exact ⟨x, congrArg J hx⟩
    · let W : Opens (M × N) := ⟨{z | f z.1 ≠ g z.2},
        (isClosed_eq (hf.continuous.comp continuous_fst)
          (hg.continuous.comp continuous_snd)).isOpen_compl⟩
      let O : Opens ℂ := ⟨∅, isOpen_empty⟩
      let p : O → M × N := fun x => False.elim x.property
      have hm (x : O) : p x ∈ W := False.elim x.property
      letI : IsEmpty O := ⟨fun x => x.property⟩
      refine ⟨W, ha, O, inferInstance, inferInstance, inferInstance, inferInstance, p,
        (fun x => False.elim x.property), (fun x => False.elim x.property), hm,
        ?_, ?_⟩
      · exact (show Continuous (fun x : O => (⟨p x, hm x⟩ : W)) from
          continuous_iff_continuousAt.mpr (fun x => False.elim x.property)).isProperMap
      · ext w
        constructor
        · rintro ⟨x, _⟩
          exact False.elim x.property
        · rintro ⟨hS, hW⟩
          exact False.elim (hW hS.1)
  choose W hWa X t hSC c hM p hp hn hm hproper himage using hlocal
  letI (a : M × N) : TopologicalSpace (X a) := t a
  letI (a : M × N) : SecondCountableTopology (X a) := hSC a
  letI (a : M × N) : ChartedSpace ℂ (X a) := c a
  letI (a : M × N) : IsManifold 𝓘(ℂ, ℂ) ω (X a) := hM a
  obtain ⟨A, hAc, hAW⟩ := TopologicalSpace.countable_cover_nhds
    (fun a => (W a).isOpen.mem_nhds (hWa a))
  letI : Countable A := hAc.to_subtype
  have hcover (a : M × N) : ∃ i : A, a ∈ W i.val := by
    have ha : a ∈ ⋃ i ∈ A, (W i : Set (M × N)) := by rw [hAW]; trivial
    obtain ⟨i, hi, ha⟩ := mem_iUnion₂.mp ha
    exact ⟨⟨i, hi⟩, ha⟩
  letI : ChartedSpace (ℂ × ℂ) (M × N) := prodChartedSpace ℂ M ℂ N
  letI : IsManifold 𝓘(ℂ, ℂ × ℂ) ω (M × N) := by
    simpa only [modelWithCornersSelf_prod] using
      (IsManifold.prod (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (n := ω) M N)
  have hp' (a : A) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ω (p a.val) := by
    simpa only [modelWithCornersSelf_prod] using hp a.val
  obtain ⟨hT2, hSCQ, _, hproperQ, hfiniteQ, hrangeQ, _, hlocalQ, hsepQ,
    cQ, hMQ, hpQ, _⟩ := holomorphic_local_models_proper_normalization
      (fun a : A => X a.val) S (fun a : A => W a.val) hcover
      (fun a : A => p a.val) hp' (fun a => hn a.val)
      (fun a => hm a.val) (fun a => hproper a.val) (fun a => himage a.val)
  let F : (Σ a : A, X a.val) → M × N := fun z => p z.1.val z.2
  let Q := CurrentImageGermQuotient F
  let π := currentImageGermProjection F
  letI := cQ
  letI := hMQ
  have hpQ' : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π := by
    simpa only [modelWithCornersSelf_prod] using hpQ
  have hrel (x : Q) : f (π x).1 = g (π x).2 := by
    have hx : π x ∈ S := by rw [← hrangeQ]; exact mem_range_self x
    exact hx.1
  obtain ⟨h1, h2, h3⟩ := mdifferentiable_manifold_equalizer_open_discrete_projections f g π
    (hpQ'.mdifferentiable (by simp)) (finite_fibers_nonconstant π hfiniteQ)
    (fun x => hfn _) (fun x => hgn _) hrel
  exact ⟨Q, inferInstance, hT2, hSCQ, cQ, hMQ, π, hpQ', hrangeQ, hproperQ,
    hfiniteQ, hlocalQ, hsepQ, h1, h2, fun x => ⟨(h3 x).1, (h3 x).2.1, (h3 x).2.2.1⟩⟩

