-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/ConstantAcyclic/ConvexAcyclic.lean.
-- Adapted from this LOT tree, o201/session x0734, commit 2ffd69c,
-- Submission/Lib/HS304ConstantSheafAcyclic/ConvexAcyclic.lean.
-- Accepted o167 helpers are imported rather than copied.
-- Adapted from: here:o201, session x0734, commit f099211;
-- Submission/Obl/hs304_local_point_normalization/ConvexAcyclic.lean.
import Submission.Obl.hs304_compact_source_bounded.SectionDimension
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_point_ball_models.NumericalOrigin.ConstantAcyclic

open Submission.Obl.hs304_compact_source_bounded

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

/-- A compact set can be assembled from thin slabs when the property is
stable under shrinking and under gluing adjacent slabs. The argument is
adapted from the final slab-assembly step of accepted o167,
`Submission/Obl/hs304_compact_source_bounded/SectionDimension.lean`.
The section-level sheaf gluing lemmas from that file are imported below. -/
theorem compact_slab_induction {K : Type} [TopologicalSpace K]
    (Z : Set K) (hZ : IsCompact Z) (x : K → ℝ) (hx : Continuous x)
    (good : Set K → Prop)
    (mono : ∀ T T' : Set K, T' ⊆ T → good T → good T')
    (extend : ∀ T, good T → ∃ V : Set K, IsOpen V ∧ T ⊆ V ∧ good V)
    (slice : ∀ m : ℝ, good (Z ∩ {z | m ≤ x z ∧ x z ≤ m}))
    (glue : ∀ a m b : ℝ, a ≤ m → m ≤ b →
      good (Z ∩ {z | a ≤ x z ∧ x z ≤ m}) →
      good (Z ∩ {z | m ≤ x z ∧ x z ≤ b}) →
      good (Z ∩ {z | a ≤ x z ∧ x z ≤ b})) : good Z := by
  let S : ℝ → ℝ → Set K := fun a b => Z ∩ {z | a ≤ x z ∧ x z ≤ b}
  have loc : ∀ t : ℝ, ∃ δ > 0, good (S (t - δ) (t + δ)) := by
    intro t
    obtain ⟨V, hV, hSV, hgV⟩ := extend _ (slice t)
    have hC : IsCompact (x '' (Z \ V)) := (hZ.diff hV).image hx
    have ht : t ∉ x '' (Z \ V) := by
      rintro ⟨z, ⟨hzZ, hzV⟩, hzt⟩
      exact hzV (hSV ⟨hzZ, hzt.ge, hzt.le⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC.isClosed.isOpen_compl t ht
    refine ⟨ε / 2, half_pos hε, mono V _ ?_ hgV⟩
    intro z hz
    by_contra hzV
    have hmem : x z ∈ x '' (Z \ V) := ⟨z, ⟨hz.1, hzV⟩, rfl⟩
    apply hball _ hmem
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.2.1, hz.2.2]
  obtain ⟨A, hA⟩ := (hZ.image hx).bddBelow
  obtain ⟨B, hB⟩ := (hZ.image hx).bddAbove
  choose δ hδpos hδ using loc
  obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc : IsCompact (Set.Icc A (max A B))) (c := fun t => Metric.ball t (δ t))
    (fun t => Metric.isOpen_ball)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (hδpos y)⟩)
  have step : ∀ y ∈ Set.Icc A (max A B), ∀ c, c - y < ε → good (S y c) := by
    intro y hy c hc
    obtain ⟨t, ht⟩ := hleb y hy
    apply mono _ _ _ (hδ t)
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hzb : x z ∈ Metric.ball t (δ t) := by
      apply ht
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.2.1, hz.2.2]
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hzb
    constructor <;> linarith [hzb.1, hzb.2]
  have main : ∀ n : ℕ, ∀ c ∈ Set.Icc A (max A B), c ≤ A + n * (ε / 2) → good (S A c) := by
    intro n
    induction n with
    | zero =>
      intro c hc hcn
      apply step A ⟨le_rfl, le_max_left _ _⟩ c
      simp only [CharP.cast_eq_zero, zero_mul, add_zero] at hcn
      linarith
    | succ n ihn =>
      intro c hc hcn
      by_cases h : c ≤ A + n * (ε / 2)
      · exact ihn c hc h
      · push Not at h
        have hn0 : (0 : ℝ) ≤ n * (ε / 2) := by positivity
        have hm : A + n * (ε / 2) ∈ Set.Icc A (max A B) :=
          ⟨by linarith, by linarith [hc.2]⟩
        refine glue A (A + n * (ε / 2)) c hm.1 h.le
          (ihn _ hm le_rfl) (step _ hm c ?_)
        push_cast at hcn
        linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((max A B - A) / (ε / 2))
  have hfin : max A B ≤ A + n * (ε / 2) := by
    have := (div_le_iff₀ (half_pos hε)).mp hn
    linarith
  refine mono _ _ ?_ (main n (max A B) ⟨le_max_left _ _, le_rfl⟩ hfin)
  intro z hz
  exact ⟨hz, hA ⟨z, hz, rfl⟩, (hB ⟨z, hz, rfl⟩).trans (le_max_right _ _)⟩


section ConstantKernel

variable {K : TopCat.{0}}
  {I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℝ) K) ℤ}
  (ε : locallyConstantModuleSheaf ℝ K ⟶ I.X 0)

/-- A scalar gives a compatible degree-zero section of an augmented resolution. -/
def constantSection (W : Opens K) (c : ℝ) : (I.X 0).obj.obj (op W) :=
  ε.hom.app (op W) (LocallyConstant.const W c)

theorem constantSection_res {W V : Opens K} (h : V ≤ W) (c : ℝ) :
    (I.X 0).obj.map (homOfLE h).op (constantSection ε W c) =
      constantSection ε V c := by
  exact (congrArg (fun f => f (LocallyConstant.const W c))
    (ε.hom.naturality (homOfLE h).op)).symm

theorem constantSection_cocycle (hε : ε ≫ I.d 0 1 = 0)
    (W : Opens K) (c : ℝ) : IsCocycle I (constantSection ε W c) := by
  intro q
  by_cases hq : (0 : ℤ) + 1 = q
  · subst hq
    have h := congrArg (fun f : locallyConstantModuleSheaf ℝ K ⟶ I.X 1 =>
      f.hom.app (op W) (LocallyConstant.const W c)) hε
    exact h
  · exact d_shape hq _

/-- A zero-cocycle is a constant section near any preconnected subset
when the kernel in degree zero is the constant sheaf. -/
theorem zeroCocycle_constant_near_preconnected
    (hzero : ∀ (W : Opens K) (s : (I.X 0).obj.obj (op W)),
      IsCocycle I s → ∃ f : LocallyConstant W ℝ, ε.hom.app (op W) f = s)
    (Z : Set K) (hZ : IsPreconnected Z) (W : Opens K) (hZW : Z ⊆ W)
    (s : (I.X 0).obj.obj (op W)) (hs : IsCocycle I s) :
    ∃ (c : ℝ) (V : Opens K) (hVW : V ≤ W), Z ⊆ V ∧
      (I.X 0).obj.map (homOfLE hVW).op s = constantSection ε V c := by
  classical
  obtain ⟨f, hf⟩ := hzero W s hs
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · refine ⟨0, ⊥, bot_le, Set.empty_subset _, ?_⟩
    have := bot_subsingleton (I.X 0)
    exact Subsingleton.elim _ _
  · let c : ℝ := f ⟨z₀, hZW hz₀⟩
    let V : Opens K := ⟨Subtype.val '' {z : W | f z = c},
      W.isOpen.isOpenMap_subtype_val _ (f.isLocallyConstant.isOpen_fiber c)⟩
    have hVW : V ≤ W := by rintro _ ⟨z, _, rfl⟩; exact z.property
    have hZV : Z ⊆ V := by
      intro z hz
      refine ⟨⟨z, hZW hz⟩, ?_, rfl⟩
      have : PreconnectedSpace Z := isPreconnected_iff_preconnectedSpace.mp hZ
      let g : LocallyConstant Z ℝ := f.comap
        ⟨fun z => ⟨z.val, hZW z.property⟩, continuous_subtype_val.subtype_mk _⟩
      exact g.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨z₀, hz₀⟩
    refine ⟨c, V, hVW, hZV, ?_⟩
    rw [← hf]
    rw [← ConcreteCategory.comp_apply, ← ε.hom.naturality,
      ConcreteCategory.comp_apply]
    congr 1
    apply LocallyConstant.ext
    intro z
    obtain ⟨w, hw, he⟩ := z.property
    have he' : w = (⟨z.val, hVW z.property⟩ : W) := Subtype.ext he
    change f ⟨z.val, hVW z.property⟩ = c
    rw [← he']
    exact hw

/-- Mayer--Vietoris gluing when the difference of primitives is a
constant degree-zero cycle on a neighborhood of the overlap. -/
theorem mv_glue_constant (hε : ε ≫ I.d 0 1 = 0)
    {W W₁ W₂ W₁₂ W₁' W₂' : Opens K}
    (s : (I.X 1).obj.obj (op W)) (h₁ : W₁ ≤ W) (h₂ : W₂ ≤ W)
    (a₁ : (I.X 0).obj.obj (op W₁)) (a₂ : (I.X 0).obj.obj (op W₂))
    (ha₁ : (I.d 0 1).hom.app (op W₁) a₁ = (I.X 1).obj.map (homOfLE h₁).op s)
    (ha₂ : (I.d 0 1).hom.app (op W₂) a₂ = (I.X 1).obj.map (homOfLE h₂).op s)
    (h₁₂ : W₁₂ ≤ W₁ ⊓ W₂) (c : ℝ)
    (hc : (I.X 0).obj.map (homOfLE (h₁₂.trans inf_le_left)).op a₁ -
      (I.X 0).obj.map (homOfLE (h₁₂.trans inf_le_right)).op a₂ =
        constantSection ε W₁₂ c)
    (h₁' : W₁' ≤ W₁) (h₂' : W₂' ≤ W₂) (h' : W₁' ⊓ W₂' ≤ W₁₂) :
    ∃ t : (I.X 0).obj.obj (op (W₁' ⊔ W₂')), (I.d 0 1).hom.app (op (W₁' ⊔ W₂')) t =
      (I.X 1).obj.map (homOfLE (sup_le (h₁'.trans h₁) (h₂'.trans h₂))).op s := by
  let α₁ : (I.X 0).obj.obj (op W₁') :=
    (I.X 0).obj.map (homOfLE h₁').op a₁ - constantSection ε W₁' c
  let α₂ : (I.X 0).obj.obj (op W₂') := (I.X 0).obj.map (homOfLE h₂').op a₂
  have hcompat : (I.X 0).obj.map (homOfLE (inf_le_left : W₁' ⊓ W₂' ≤ W₁')).op α₁ =
      (I.X 0).obj.map (homOfLE (inf_le_right : W₁' ⊓ W₂' ≤ W₂')).op α₂ := by
    have h := congrArg ((I.X 0).obj.map (homOfLE h').op) hc
    simp only [map_sub, res_res, constantSection_res] at h
    dsimp only [α₁, α₂]
    simp only [map_sub, res_res, constantSection_res]
    rw [← h]
    abel
  obtain ⟨α, hα₁, hα₂⟩ := glue₂ (I.X 0) α₁ α₂ hcompat
  refine ⟨α, ?_⟩
  apply TopCat.Sheaf.eq_of_locally_eq₂ (I.X 1)
    (homOfLE (le_sup_left : W₁' ≤ W₁' ⊔ W₂'))
    (homOfLE (le_sup_right : W₂' ≤ W₁' ⊔ W₂')) le_rfl
  · rw [← d_res (I := I) (p := 0) (q := 1) (le_sup_left : W₁' ≤ W₁' ⊔ W₂') α, hα₁]
    simp only [α₁, map_sub, constantSection_cocycle ε hε W₁' c 1,
      sub_zero, d_res, ha₁, res_res]
  · rw [← d_res (I := I) (p := 0) (q := 1) (le_sup_right : W₂' ≤ W₁' ⊔ W₂') α, hα₂]
    simp only [α₂, d_res, ha₂, res_res]

end ConstantKernel


section ConvexSlicing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℝ) (TopCat.of E)) ℤ}

/-- Positive cocycles lift near compact convex sets lying in a slice of
codimension `k`. -/
def ConvexSliceStatement {N : ℕ} (I : CochainComplex
    (TopCat.Sheaf (ModuleCat.{0} ℝ) (TopCat.of E)) ℤ)
    (φ : E →ₗ[ℝ] (Fin N → ℝ)) (k : ℕ) : Prop :=
  ∀ (Z : Set E), IsCompact Z → Convex ℝ Z →
    (∀ i : Fin N, (i : ℕ) < k → ∀ z ∈ Z, ∀ z' ∈ Z, φ z i = φ z' i) →
    ∀ (p q : ℤ), p + 1 = q → 0 < q →
      ∀ (W : Opens E), Z ⊆ (W : Set E) →
      ∀ s : (I.X q).obj.obj (op W), IsCocycle I s →
        ∃ (W' : Opens E) (h : W' ≤ W), Z ⊆ (W' : Set E) ∧
          IsCoboundaryOn I p s W' h

theorem convex_slice_base {N : ℕ} (φ : E →ₗ[ℝ] (Fin N → ℝ))
    (hinj : Function.Injective φ)
    (hI : ∀ p q : ℤ, p + 1 = q → 1 ≤ q → LocallyExactAt I p q) :
    ConvexSliceStatement I φ N := by
  intro Z hZ _hZc hconst p q hpq hq W hZW s hs
  exact slice_base φ hinj hI Z hZ hconst p q hpq (by omega) W hZW s hs

theorem convex_slice_step
    (ε : locallyConstantModuleSheaf ℝ (TopCat.of E) ⟶ I.X 0)
    (hε : ε ≫ I.d 0 1 = 0)
    (hzero : ∀ (W : Opens E) (s : (I.X 0).obj.obj (op W)),
      IsCocycle I s → ∃ f : LocallyConstant W ℝ, ε.hom.app (op W) f = s)
    (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    {N : ℕ} (φ : E →ₗ[ℝ] (Fin N → ℝ)) (hφ : Continuous φ)
    {k : ℕ} (hk : k < N) (ih : ConvexSliceStatement I φ (k + 1)) :
    ConvexSliceStatement I φ k := by
  intro Z hZ hZc hconst p q hpq hq W hZW s hs
  let i : Fin N := ⟨k, hk⟩
  let x : E →ₗ[ℝ] ℝ := (LinearMap.proj i).comp φ
  have hx : Continuous x := (continuous_apply i).comp hφ
  let S : ℝ → ℝ → Set E := fun a b => Z ∩ {z | a ≤ x z ∧ x z ≤ b}
  let good : Set E → Prop := fun T =>
    ∃ (W' : Opens E) (h : W' ≤ W), T ⊆ (W' : Set E) ∧ IsCoboundaryOn I p s W' h
  have mono : ∀ T T' : Set E, T' ⊆ T → good T → good T' := by
    rintro T T' hT ⟨W', h, hTW, hcob⟩
    exact ⟨W', h, hT.trans hTW, hcob⟩
  have extend : ∀ T, good T → ∃ V : Set E, IsOpen V ∧ T ⊆ V ∧ good V := by
    rintro T ⟨W', h, hTW, hcob⟩
    exact ⟨W', W'.isOpen, hTW, W', h, Set.Subset.rfl, hcob⟩
  have hS_compact : ∀ a b, IsCompact (S a b) := fun a b =>
    hZ.inter_right ((isClosed_le continuous_const hx).inter (isClosed_le hx continuous_const))
  have hS_convex : ∀ a b, Convex ℝ (S a b) := fun a b =>
    hZc.inter ((convex_halfSpace_ge x.isLinear a).inter (convex_halfSpace_le x.isLinear b))
  have hS_const : ∀ m, ∀ j : Fin N, (j : ℕ) < k + 1 → ∀ z ∈ S m m, ∀ z' ∈ S m m,
      φ z j = φ z' j := by
    intro m j hj z hz z' hz'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact hconst j hj z hz.1 z' hz'.1
    · have : j = i := Fin.ext hj
      subst this
      change x z = x z'
      linarith [hz.2.1, hz.2.2, hz'.2.1, hz'.2.2]
  have mv : ∀ a m b : ℝ, a ≤ m → m ≤ b → good (S a m) → good (S m b) → good (S a b) := by
    rintro a m b ham hmb ⟨W₁, h₁, hS₁, a₁, ha₁⟩ ⟨W₂, h₂, hS₂, a₂, ha₂⟩
    let e : (I.X p).obj.obj (op (W₁ ⊓ W₂)) :=
      (I.X p).obj.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op a₁ -
        (I.X p).obj.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op a₂
    have he : IsCocycle I e := by
      intro q'
      by_cases hq' : p + 1 = q'
      · have hq'q : q' = q := hq'.symm.trans hpq
        subst hq'q
        simp only [e, map_sub, d_res (I := I), ha₁, ha₂, res_res (I := I), sub_self]
      · exact d_shape hq' e
    have hmm₁ : S m m ⊆ S a m := fun z hz => ⟨hz.1, ham.trans hz.2.1, hz.2.2⟩
    have hmm₂ : S m m ⊆ S m b := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hmb⟩
    obtain ⟨W₁₂, h₁₂, hS₁₂, hglue⟩ :
        ∃ (W₁₂ : Opens E) (h₁₂ : W₁₂ ≤ W₁ ⊓ W₂), S m m ⊆ (W₁₂ : Set E) ∧
          ∀ (W₁' W₂' : Opens E) (h₁' : W₁' ≤ W₁) (h₂' : W₂' ≤ W₂),
          W₁' ⊓ W₂' ≤ W₁₂ →
          ∃ t : (I.X p).obj.obj (op (W₁' ⊔ W₂')),
            (I.d p q).hom.app (op (W₁' ⊔ W₂')) t =
              (I.X q).obj.map (homOfLE (sup_le (h₁'.trans h₁) (h₂'.trans h₂))).op s := by
      by_cases hp : p = 0
      · subst p
        have hq1 : q = 1 := by omega
        subst q
        obtain ⟨c, W₁₂, h₁₂, hS₁₂, hc⟩ := zeroCocycle_constant_near_preconnected ε hzero
          (S m m) (hS_convex m m).isPreconnected (W₁ ⊓ W₂)
          (fun z hz => ⟨hS₁ (hmm₁ hz), hS₂ (hmm₂ hz)⟩) e he
        have hc' : (I.X 0).obj.map (homOfLE (h₁₂.trans inf_le_left)).op a₁ -
            (I.X 0).obj.map (homOfLE (h₁₂.trans inf_le_right)).op a₂ =
              constantSection ε W₁₂ c := by
          simpa only [e, map_sub, res_res (I := I)] using hc
        exact ⟨W₁₂, h₁₂, hS₁₂, fun W₁' W₂' h₁' h₂' h' =>
          mv_glue_constant ε hε s h₁ h₂ a₁ a₂ ha₁ ha₂ h₁₂ c hc' h₁' h₂' h'⟩
      · obtain ⟨W₁₂, h₁₂, hS₁₂, b, hb⟩ := ih (S m m) (hS_compact m m)
          (hS_convex m m) (hS_const m) (p - 1) p (by ring) (by omega) (W₁ ⊓ W₂)
          (fun z hz => ⟨hS₁ (hmm₁ hz), hS₂ (hmm₂ hz)⟩) e he
        have hb' : (I.d (p - 1) p).hom.app (op W₁₂) b =
            (I.X p).obj.map (homOfLE (h₁₂.trans inf_le_left)).op a₁ -
              (I.X p).obj.map (homOfLE (h₁₂.trans inf_le_right)).op a₂ := by
          rw [hb]
          simp only [e, map_sub, res_res (I := I)]
        exact ⟨W₁₂, h₁₂, hS₁₂, fun W₁' W₂' h₁' h₂' h' =>
          mv_glue hfl s h₁ h₂ a₁ a₂ ha₁ ha₂ h₁₂ b hb' h₁' h₂' h'⟩
    let Lt : Opens E := ⟨{z | x z < m}, isOpen_lt hx continuous_const⟩
    let Gt : Opens E := ⟨{z | m < x z}, isOpen_lt continuous_const hx⟩
    have h' : (W₁ ⊓ (Lt ⊔ W₁₂)) ⊓ (W₂ ⊓ (Gt ⊔ W₁₂)) ≤ W₁₂ := by
      intro z hz
      simp only [Opens.mem_inf, Opens.mem_sup] at hz
      rcases hz with ⟨⟨_, hz1⟩, ⟨_, hz2⟩⟩
      rcases hz1 with hz1 | hz1
      · rcases hz2 with hz2 | hz2
        · exact absurd (lt_trans (show x z < m from hz1) (show m < x z from hz2)) (lt_irrefl _)
        · exact hz2
      · exact hz1
    obtain ⟨t, ht⟩ := hglue _ _ inf_le_left inf_le_left h'
    refine ⟨_, _, ?_, t, ht⟩
    intro z hz
    change z ∈ (W₁ ⊓ (Lt ⊔ W₁₂)) ⊔ (W₂ ⊓ (Gt ⊔ W₁₂))
    simp only [Opens.mem_inf, Opens.mem_sup]
    rcases lt_trichotomy (x z) m with hlt | heq | hgt
    · exact Or.inl ⟨hS₁ ⟨hz.1, hz.2.1, hlt.le⟩, Or.inl hlt⟩
    · have hzm : z ∈ S m m := ⟨hz.1, heq.ge, heq.le⟩
      exact Or.inl ⟨hS₁ (hmm₁ hzm), Or.inr (hS₁₂ hzm)⟩
    · exact Or.inr ⟨hS₂ ⟨hz.1, hgt.le, hz.2.2⟩, Or.inl hgt⟩
  exact compact_slab_induction Z hZ x hx good mono extend
    (fun m => ih (S m m) (hS_compact m m) (hS_convex m m) (hS_const m)
      p q hpq hq W (fun z hz => hZW hz.1) s hs) mv

/-- Every positive-degree cocycle in a flasque constant-sheaf resolution
is a coboundary near any compact convex set. -/
theorem coboundary_near_compact_convex
    (ε : locallyConstantModuleSheaf ℝ (TopCat.of E) ⟶ I.X 0)
    (hε : ε ≫ I.d 0 1 = 0)
    (hzero : ∀ (W : Opens E) (s : (I.X 0).obj.obj (op W)),
      IsCocycle I s → ∃ f : LocallyConstant W ℝ, ε.hom.app (op W) f = s)
    {N : ℕ} (φ : E →ₗ[ℝ] (Fin N → ℝ)) (hφ : Continuous φ)
    (hinj : Function.Injective φ) (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (hI : ∀ p q : ℤ, p + 1 = q → 1 ≤ q → LocallyExactAt I p q)
    (Z : Set E) (hZ : IsCompact Z) (hZc : Convex ℝ Z)
    (p q : ℤ) (hpq : p + 1 = q) (hq : 0 < q)
    (W : Opens E) (hZW : Z ⊆ W) (s : (I.X q).obj.obj (op W)) (hs : IsCocycle I s) :
    ∃ (W' : Opens E) (h : W' ≤ W), Z ⊆ (W' : Set E) ∧ IsCoboundaryOn I p s W' h := by
  have key : ∀ j : ℕ, ∀ k : ℕ, k + j = N → ConvexSliceStatement I φ k := by
    intro j
    induction j with
    | zero =>
      intro k hk
      simp only [add_zero] at hk
      subst hk
      exact convex_slice_base φ hinj hI
    | succ j ihj =>
      intro k hk
      exact convex_slice_step ε hε hzero hfl φ hφ (by omega) (ihj (k + 1) (by omega))
  exact key N 0 (by simp) Z hZ hZc (fun i hi => absurd hi (Nat.not_lt_zero _))
    p q hpq hq W hZW s hs

end ConvexSlicing

end

end Submission.Obl.hs304_local_point_ball_models.NumericalOrigin.ConstantAcyclic
