import Submission.Obl.Weinstein__translatedSecantFiberCount.TranslatedIntersections

/-! # Counting intersections with a small translate -/

open Set Function Filter Module
open scoped Manifold Topology ContDiff

namespace Submission.Obl.Weinstein__translatedSecantFiberCount

variable {E H X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The ordered off-diagonal coincidences of a self-transverse compact immersion into
twice its dimension form a finite set. -/
theorem finite_self_pairs [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]
    [CompactSpace X] (hdim : finrank ℝ (E × E) = finrank ℝ F) {f : X → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, F) f x))
    (htrans : ∀ x y, x ≠ y → f x = f y →
      Surjective (mfderiv (I.prod I) 𝓘(ℝ, F) (surfaceDifference f) (x,y))) :
    {q : X × X | q.1 ≠ q.2 ∧ f q.1 = f q.2}.Finite := by
  let S := {q : X × X | q.1 ≠ q.2 ∧ f q.1 = f q.2}
  suffices IsClosed S ∧ IsDiscrete S from this.1.isCompact.finite this.2
  apply isClosed_and_discrete_iff.mpr
  rintro ⟨x,y⟩
  rw [disjoint_principal_right]
  change ∀ᶠ q in 𝓝[≠] (x,y), q ∉ S
  rw [eventually_nhdsWithin_iff]
  by_cases hxy : x = y
  · subst y
    obtain ⟨P, δ⟩ := exists_graph_projection hf (hi x)
    have hU := δ.localInverse.open_target.mem_nhds δ.localInverse_mem_target
    have h₁ : Tendsto Prod.fst (𝓝 (x,x)) (𝓝 x) := continuousAt_fst
    have h₂ : Tendsto Prod.snd (𝓝 (x,x)) (𝓝 x) := continuousAt_snd
    filter_upwards [h₁ hU, h₂ hU] with q hq₁ hq₂ _ hq
    apply hq.1
    exact (δ.localInverse_left_inv hq₁).symm.trans
      ((congrArg δ.localInverse (congrArg P hq.2)).trans (δ.localInverse_left_inv hq₂))
  by_cases hval : f x = f y
  · have hs := htrans x y hxy hval
    have hG : ContMDiff (I.prod I) 𝓘(ℝ, F) ∞ (surfaceDifference f) :=
      (hf.comp contMDiff_fst).sub (hf.comp contMDiff_snd)
    let δ := localDiffeomorphAt_of_bijective hG
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs, hs⟩
    filter_upwards [δ.localInverse.open_target.mem_nhds δ.localInverse_mem_target] with q hq hne hqS
    apply hne
    have hv : surfaceDifference f q = surfaceDifference f (x,y) :=
      (sub_eq_zero.mpr hqS.2).trans (sub_eq_zero.mpr hval).symm
    exact (δ.localInverse_left_inv hq).symm.trans
      ((congrArg δ.localInverse hv).trans (δ.localInverse_left_inv δ.localInverse_mem_target))
  · have hne : ∀ᶠ q in 𝓝 (x,y), f q.1 ≠ f q.2 :=
      ((hf.continuous.comp continuous_fst).continuousAt.ne_iff_eventually_ne
        (hf.continuous.comp continuous_snd).continuousAt).mp hval
    filter_upwards [hne] with q hq _ hqS
    exact hq hqS.2

omit [IsManifold I ∞ X] in
/-- On a compact space, finitely many distinct local branches parametrize the entire
nearby regular fiber if every other point has a neighborhood free of solutions. -/
theorem eventually_translate_bijection [CompactSpace X] [T2Space X] {G : X → F} (v : F)
    {A : Set X} (hA : A.Finite) (hplus : ∀ q ∈ A, RegularTranslateBranch I G v q)
    (hminus : ∀ q ∉ A, ∀ᶠ z in 𝓝 ((0 : ℝ), q), z.1 ≠ 0 → G z.2 ≠ z.1 • v)
    (U : X → Set X) (hU : ∀ q, U q ∈ 𝓝 q) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → ∃ b : X → X, BijOn b A {q | G q = t • v} ∧
      (∀ q ∈ A, b q ∈ U q) ∧ ∀ q, G q = t • v → Surjective (mfderiv I 𝓘(ℝ, F) G q) := by
  classical
  have chooseBranch (q : X) : ∃ b : ℝ → X, b 0 = q ∧ ContinuousAt b 0 ∧
      (q ∈ A → (∀ᶠ t in 𝓝 0, G (b t) = t • v) ∧
        ∀ᶠ z in 𝓝 ((0 : ℝ), q), z.1 ≠ 0 → G z.2 = z.1 • v →
          z.2 = b z.1 ∧ Surjective (mfderiv I 𝓘(ℝ, F) G z.2)) := by
    by_cases hq : q ∈ A
    · obtain ⟨b, h₀, hc, hval, huniq⟩ := hplus q hq
      exact ⟨b, h₀, hc, fun _ => ⟨hval, huniq⟩⟩
    · exact ⟨fun _ => q, rfl, continuousAt_const, fun h => (hq h).elim⟩
  choose b hb₀ hbc hb using chooseBranch
  let R (t : ℝ) (y : X) : Prop := t ≠ 0 → G y = t • v →
    (∃ q ∈ A, b q t = y) ∧ Surjective (mfderiv I 𝓘(ℝ, F) G y)
  have hR (q : X) (_ : q ∈ (univ : Set X)) : ∀ᶠ z : ℝ × X in 𝓝 (0, q), R z.1 z.2 := by
    by_cases hq : q ∈ A
    · filter_upwards [(hb q hq).2] with z hz ht hsol
      obtain ⟨he, hd⟩ := hz ht hsol
      exact ⟨⟨q, hq, he.symm⟩, hd⟩
    · filter_upwards [hminus q hq] with z hz ht hsol
      exact (hz ht hsol).elim
  have hmap : ∀ᶠ t in 𝓝 0, ∀ q ∈ A, G (b q t) = t • v ∧ b q t ∈ U q := by
    apply hA.eventually_all.mpr
    intro q hq
    have hqt : Tendsto (b q) (𝓝 0) (𝓝 q) := by simpa only [hb₀] using (hbc q).tendsto
    exact ((hb q hq).1).and (hqt (hU q))
  have hsep : ∀ᶠ t in 𝓝 0, ∀ q ∈ A, ∀ y ∈ A, q ≠ y → b q t ≠ b y t := by
    refine hA.eventually_all.mpr fun q _ => hA.eventually_all.mpr fun y _ => ?_
    by_cases hqy : q = y
    · exact Eventually.of_forall fun _ hne => (hne hqy).elim
    · have hn := ((hbc q).ne_iff_eventually_ne (hbc y)).mp (by simpa only [hb₀] using hqy)
      exact hn.mono fun _ h _ => h
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually hR, hmap, hsep]
    with t hall hm hi ht
  refine ⟨fun q => b q t, ⟨fun q hq => (hm q hq).1, ?_, ?_⟩,
    fun q hq => (hm q hq).2, fun y hy => (hall y (mem_univ _) ht hy).2⟩
  · intro q hq y hy he
    exact not_ne_iff.mp (fun hne => hi q hq y hy hne he)
  · intro y hy
    exact (hall y (mem_univ _) ht hy).1

private theorem same_component_membership {x y c : X} (hxy : y ∈ connectedComponent x) :
    y ∈ connectedComponent c ↔ x ∈ connectedComponent c := by
  simp only [← connectedComponent_eq_iff_mem, connectedComponent_eq hxy]

private theorem count_component_of_bijection {D : Set X} {S B : Set (X × X)}
    (hD : D.Finite) (hS : S.Finite) (hne : ∀ p ∈ S, p.1 ≠ p.2)
    (b : X × X → X × X) (c : X)
    (hbij : BijOn b ((fun x : X => (x,x)) '' D ∪ S) B)
    (hcomp : ∀ p ∈ (fun x : X => (x,x)) '' D ∪ S, (b p).1 ∈ connectedComponent p.1 ∧
      (b p).2 ∈ connectedComponent p.2) :
    {p : X × X | p.1 ∈ connectedComponent c ∧ p.2 ∈ connectedComponent c ∧ p ∈ B}.ncard =
      (connectedComponent c ∩ D).ncard +
      {p : X × X | p.1 ∈ connectedComponent c ∧ p.2 ∈ connectedComponent c ∧ p ∈ S}.ncard := by
  let C := connectedComponent c
  let diag (x : X) := (x,x)
  let A := diag '' D ∪ S
  let T := {p : X × X | p.1 ∈ C ∧ p.2 ∈ C ∧ p ∈ S}
  let B' := {p : X × X | p.1 ∈ C ∧ p.2 ∈ C ∧ p ∈ B}
  have hcomp' (p : X × X) (hp : p ∈ A) :
      ((b p).1 ∈ C ∧ (b p).2 ∈ C) ↔ (p.1 ∈ C ∧ p.2 ∈ C) :=
    and_congr (same_component_membership (hcomp p hp).1) (same_component_membership (hcomp p hp).2)
  have part (p : X × X) : p ∈ diag '' (C ∩ D) ∪ T ↔ p ∈ A ∧ p.1 ∈ C ∧ p.2 ∈ C := by
    constructor
    · rintro (⟨x, hx, rfl⟩ | ht)
      · exact ⟨Or.inl ⟨x, hx.2, rfl⟩, hx.1, hx.1⟩
      · exact ⟨Or.inr ht.2.2, ht.1, ht.2.1⟩
    · rintro ⟨(⟨x, hxd, rfl⟩ | hps), h₁, h₂⟩
      · exact Or.inl ⟨x, ⟨h₁, hxd⟩, rfl⟩
      · exact Or.inr ⟨h₁, h₂, hps⟩
  have H : BijOn b (diag '' (C ∩ D) ∪ T) B' := by
    refine ⟨?_, fun p hp q hq => hbij.injOn ((part p).mp hp).1 ((part q).mp hq).1, ?_⟩
    · intro p hp
      obtain ⟨ha, hc⟩ := (part p).mp hp
      obtain ⟨h₁, h₂⟩ := (hcomp' p ha).mpr hc
      exact ⟨h₁, h₂, hbij.mapsTo ha⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := hbij.surjOn hq.2.2
      exact ⟨p, (part p).mpr ⟨hp, (hcomp' p hp).mp ⟨hq.1, hq.2.1⟩⟩, rfl⟩
  have hd : Disjoint (diag '' (C ∩ D)) T := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, _, rfl⟩ ht
    exact hne _ ht.2.2 rfl
  have hinj : Injective diag := fun _ _ he => congrArg Prod.fst he
  change B'.ncard = (C ∩ D).ncard + T.ncard
  rw [← H.ncard_eq, ncard_union_eq hd ((hD.inter_of_right _).image _)
    (hS.subset (fun p hp => hp.2.2)), ncard_image_of_injective _ hinj]

/-- The fiber of a short regular translate counts the regular tangent directions and
the ordered double points within every connected component. -/
theorem translated_fiber_count [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]
    [T2Space X] [CompactSpace X] [LocallyConnectedSpace X] (hdim : finrank ℝ (E × E) = finrank ℝ F)
    {f : X → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, F) f x))
    (htrans : ∀ x y, x ≠ y → f x = f y → Surjective (mfderiv (I.prod I) 𝓘(ℝ, F)
      (surfaceDifference f) (x,y))) (v : F)
    (hreg : ∀ p : TangentBundle I X, mfderiv I 𝓘(ℝ, F) f p.1 p.2 = v →
      Surjective (mfderiv I.tangent 𝓘(ℝ, F)
        (fun q : TangentBundle I X => mfderiv I 𝓘(ℝ, F) f q.1 q.2) p)) :
    let D := {x : X | ∃ u : TangentSpace I x, mfderiv I 𝓘(ℝ, F) f x u = v}
    D.Finite ∧ ∃ t : ℝ, 0 < t ∧
      (∀ q, surfaceDifference f q = t • v → Surjective (mfderiv (I.prod I) 𝓘(ℝ, F)
        (surfaceDifference f) q)) ∧ ∀ c : X, let C := connectedComponent c
        {p : X × X | p.1 ∈ C ∧ p.2 ∈ C ∧ surfaceDifference f p = t • v}.ncard =
          (C ∩ D).ncard + {p : X × X | p.1 ∈ C ∧ p.2 ∈ C ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2}.ncard := by
  let G := surfaceDifference f
  have hG : ContMDiff (I.prod I) 𝓘(ℝ, F) ∞ G := (hf.comp contMDiff_fst).sub (hf.comp contMDiff_snd)
  let D := {x : X | ∃ u : TangentSpace I x, mfderiv I 𝓘(ℝ, F) f x u = v}
  let S := {q : X × X | q.1 ≠ q.2 ∧ f q.1 = f q.2}
  let diag (x : X) := (x,x)
  let A := diag '' D ∪ S
  have hD : D.Finite := finite_regular_velocity hdim hf hi v hreg
  have hS : S.Finite := finite_self_pairs hdim hf hi htrans
  have hA : A.Finite := (hD.image diag).union hS
  have hplus (q : X × X) (hq : q ∈ A) : RegularTranslateBranch (I.prod I) G v q := by
    rcases hq with ⟨x, ⟨u, hu⟩, rfl⟩ | hs
    · exact diagonal_translate_branch hdim hf (hi x) v u hu (hreg ⟨x,u⟩ hu)
    · have hd := htrans q.1 q.2 hs.1 hs.2
      exact regular_zero_translate_branch hG (sub_eq_zero.mpr hs.2)
        ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hd, hd⟩ v
  have hminus (q : X × X) (hq : q ∉ A) :
      ∀ᶠ z in 𝓝 ((0 : ℝ), q), z.1 ≠ 0 → G z.2 ≠ z.1 • v := by
    obtain ⟨x, y⟩ := q
    by_cases he : x = y
    · subst y
      exact diagonal_translate_absent hf (hi x) v fun h => hq (Or.inl ⟨x, h, rfl⟩)
    · have hm : G (x,y) ≠ 0 := fun h => hq (Or.inr ⟨he, sub_eq_zero.mp h⟩)
      have h₁ : Continuous (fun z : ℝ × (X × X) => G z.2) := hG.continuous.comp continuous_snd
      have h₂ : Continuous (fun z : ℝ × (X × X) => z.1 • v) := continuous_fst.smul continuous_const
      have hne := (h₁.continuousAt.ne_iff_eventually_ne (x := ((0 : ℝ), x, y)) h₂.continuousAt).mp
        (by simpa using hm)
      exact hne.mono fun _ h _ => h
  let U (q : X × X) := connectedComponent q.1 ×ˢ connectedComponent q.2
  have hU (q : X × X) : U q ∈ 𝓝 q := (isOpen_connectedComponent.prod isOpen_connectedComponent).mem_nhds
    ⟨mem_connectedComponent, mem_connectedComponent⟩
  have he := eventually_translate_bijection v hA hplus hminus U hU
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hb⟩ := (hpos.and (he.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨b, hbij, hcomp, hsurj⟩ := hb ht.ne'
  refine ⟨hD, t, ht, hsurj, fun c => ?_⟩
  exact count_component_of_bijection hD hS (fun _ h => h.1) b c hbij hcomp

end Submission.Obl.Weinstein__translatedSecantFiberCount
