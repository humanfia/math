import Submission.Obl.hs304_compact_source_bounded.SectionDimension

/-!
# Acyclicity near compact convex sets, in every positive degree

Let `K` embed in `ℝ^N` and let `I` be a `ℤ`-indexed complex of flasque sheaves of real vector
spaces on `K`, locally exact in positive degrees, whose zero-cocycles near a compact preconnected
set agree there with a global zero-cocycle (as for a resolution of the constant sheaf). Then every
cocycle of positive degree on a neighbourhood of a compact set with convex image is a coboundary on
a smaller neighbourhood (`coboundary_near_compact_convex`).

The proof is the slicing induction of o167 (`SectionDimension.lean`), run in all positive degrees:
across a slice, two primitives of a degree-`1` cocycle differ by a zero-cocycle, which is a global
constant near the (connected) slice and is subtracted before gluing.
-/

/-!
Adapted from this LOT tree, o181, session x0663, commit b52fa39,
`Submission/Lib/HS304LocalCohomology/SliceAcyclic.lean`.
The section and gluing helpers are imported from accepted o167 rather than copied.
-/

set_option autoImplicit false

open CategoryTheory TopologicalSpace Opposite

namespace Submission.Obl.hs304_closed_ball_constant_positive_acyclic

open Submission.Obl.hs304_compact_source_bounded

noncomputable section

variable {K : TopCat.{0}} {I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℝ) K) ℤ}

variable (I) in
/-- Zero-cocycles near a compact preconnected set agree, near it, with a global zero-cocycle. -/
def ZeroCocyclesNearConnected : Prop :=
  ∀ (W : Opens K) (e : (I.X 0).obj.obj (op W)), IsCocycle I e →
    ∀ (Z : Set K), IsCompact Z → IsPreconnected Z → Z ⊆ (W : Set K) →
      ∃ (W' : Opens K) (h : W' ≤ W) (c : (I.X 0).obj.obj (op ⊤)), IsCocycle I c ∧
        Z ⊆ (W' : Set K) ∧
        (I.X 0).obj.map (homOfLE (le_top : W' ≤ ⊤)).op c = (I.X 0).obj.map (homOfLE h).op e

variable (I) in
/-- The statement proved by downward induction on the number `k` of coordinates that are
constant on the compact convex set. -/
def AcycSliceStatement {N : ℕ} (φ : K → (Fin N → ℝ)) (k : ℕ) : Prop :=
  ∀ (Z : Set K), IsCompact Z → Convex ℝ (φ '' Z) →
    (∀ i : Fin N, (i : ℕ) < k → ∀ z ∈ Z, ∀ z' ∈ Z, φ z i = φ z' i) →
    ∀ (p q : ℤ), p + 1 = q → 1 ≤ q → ∀ (W : Opens K), Z ⊆ (W : Set K) →
      ∀ s : (I.X q).obj.obj (op W), IsCocycle I s →
        ∃ (W' : Opens K) (h : W' ≤ W), Z ⊆ (W' : Set K) ∧ IsCoboundaryOn I p s W' h

theorem acycSlice_base {N : ℕ} (φ : K → (Fin N → ℝ)) (hinj : Function.Injective φ)
    (hI : ∀ p q : ℤ, p + 1 = q → 1 ≤ q → LocallyExactAt I p q) : AcycSliceStatement I φ N := by
  intro Z hZ _ hconst p q hpq hq W hZW s hs
  have hsub : ∀ z ∈ Z, ∀ z' ∈ Z, z = z' := fun z hz z' hz' =>
    hinj (funext fun j => hconst j j.isLt z hz z' hz')
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · refine ⟨⊥, bot_le, Set.empty_subset _, 0, ?_⟩
    have := bot_subsingleton (I.X q)
    exact Subsingleton.elim _ _
  · obtain ⟨W', h, hz, hcob⟩ := hI p q hpq hq W s hs z₀ (hZW hz₀)
    exact ⟨W', h, fun z hz' => (hsub z hz' z₀ hz₀) ▸ hz, hcob⟩

/-- The image of a slab of `Z` is the slab of the image. -/
lemma image_slab {N : ℕ} (φ : K → (Fin N → ℝ)) (Z : Set K) (i : Fin N) (a b : ℝ) :
    φ '' (Z ∩ {z | a ≤ φ z i ∧ φ z i ≤ b}) = φ '' Z ∩ {y | a ≤ y i ∧ y i ≤ b} := by
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hab⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hab⟩
  · rintro ⟨⟨z, hz, rfl⟩, hab⟩
    exact ⟨z, ⟨hz, hab⟩, rfl⟩

lemma convex_slab {N : ℕ} (i : Fin N) (a b : ℝ) :
    Convex ℝ {y : Fin N → ℝ | a ≤ y i ∧ y i ≤ b} := by
  have h1 : Convex ℝ {y : Fin N → ℝ | a ≤ y i} :=
    convex_halfSpace_ge (f := fun y : Fin N → ℝ => y i)
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).isLinear a
  have h2 : Convex ℝ {y : Fin N → ℝ | y i ≤ b} :=
    convex_halfSpace_le (f := fun y : Fin N → ℝ => y i)
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).isLinear b
  exact h1.inter h2

theorem acycSlice_step (hfl : ∀ n : ℤ, (I.X n).IsFlasque) (h0 : ZeroCocyclesNearConnected I)
    {N : ℕ} (φ : K → (Fin N → ℝ)) (hφ : Topology.IsEmbedding φ) {k : ℕ} (hk : k < N)
    (ih : AcycSliceStatement I φ (k + 1)) :
    AcycSliceStatement I φ k := by
  intro Z hZ hZc hconst p q hpq hq W hZW s hs
  subst hpq
  let i : Fin N := ⟨k, hk⟩
  let x : K → ℝ := fun z => φ z i
  have hx : Continuous x := (continuous_apply i).comp hφ.continuous
  let S : ℝ → ℝ → Set K := fun a b => Z ∩ {z | a ≤ x z ∧ x z ≤ b}
  let good : Set K → Prop := fun T =>
    ∃ (W' : Opens K) (h : W' ≤ W), T ⊆ (W' : Set K) ∧ IsCoboundaryOn I p s W' h
  have mono : ∀ T T' : Set K, T' ⊆ T → good T → good T' := by
    rintro T T' hT ⟨W', h, hTW, hcob⟩
    exact ⟨W', h, hT.trans hTW, hcob⟩
  have hS_compact : ∀ a b, IsCompact (S a b) := fun a b =>
    hZ.inter_right ((isClosed_le continuous_const hx).inter (isClosed_le hx continuous_const))
  have hS_convex : ∀ a b, Convex ℝ (φ '' S a b) := by
    intro a b
    change Convex ℝ (φ '' (Z ∩ {z | a ≤ φ z i ∧ φ z i ≤ b}))
    rw [image_slab]
    exact hZc.inter (convex_slab i a b)
  have hS_conn : ∀ a b, IsPreconnected (S a b) := by
    intro a b
    exact (hφ.isInducing.isPreconnected_image).mp (hS_convex a b).isPreconnected
  have hS_const : ∀ m, ∀ j : Fin N, (j : ℕ) < k + 1 → ∀ z ∈ S m m, ∀ z' ∈ S m m,
      φ z j = φ z' j := by
    intro m j hj z hz z' hz'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact hconst j hj z hz.1 z' hz'.1
    · have : j = i := Fin.ext hj
      subst this
      change x z = x z'
      linarith [hz.2.1, hz.2.2, hz'.2.1, hz'.2.2]
  -- Mayer–Vietoris across the hyperplane `x = m`.
  have mv : ∀ a m b : ℝ, a ≤ m → m ≤ b → good (S a m) → good (S m b) → good (S a b) := by
    rintro a m b ham hmb ⟨W₁, h₁, hS₁, a₁, ha₁⟩ ⟨W₂, h₂, hS₂, a₂, ha₂⟩
    have hmm₁ : S m m ⊆ S a m := fun z hz => ⟨hz.1, ham.trans hz.2.1, hz.2.2⟩
    have hmm₂ : S m m ⊆ S m b := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hmb⟩
    have hSW : S m m ⊆ ((W₁ ⊓ W₂ : Opens K) : Set K) :=
      fun z hz => ⟨hS₁ (hmm₁ hz), hS₂ (hmm₂ hz)⟩
    -- Near the slice, the two primitives differ by a coboundary, after correcting the second
    -- by a global zero-cocycle in degree zero.
    obtain ⟨W₁₂, h₁₂, a₂', hS₁₂, ha₂', b, hb'⟩ : ∃ (W₁₂ : Opens K) (h₁₂ : W₁₂ ≤ W₁ ⊓ W₂)
        (a₂' : (I.X p).obj.obj (op W₂)), S m m ⊆ (W₁₂ : Set K) ∧
        (I.d p (p + 1)).hom.app (op W₂) a₂' = (I.X (p + 1)).obj.map (homOfLE h₂).op s ∧
        ∃ b : (I.X (p - 1)).obj.obj (op W₁₂), (I.d (p - 1) p).hom.app (op W₁₂) b =
          (I.X p).obj.map (homOfLE (h₁₂.trans inf_le_left)).op a₁ -
            (I.X p).obj.map (homOfLE (h₁₂.trans inf_le_right)).op a₂' := by
      let e : (I.X p).obj.obj (op (W₁ ⊓ W₂)) :=
        (I.X p).obj.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op a₁ -
          (I.X p).obj.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op a₂
      have he : IsCocycle I e := by
        intro q'
        by_cases hq' : p + 1 = q'
        · subst hq'
          simp only [e, map_sub, d_res, ha₁, ha₂, res_res, sub_self]
        · exact d_shape hq' e
      rcases (show p = 0 ∨ 1 ≤ p by omega) with hp0 | hp1
      · subst hp0
        obtain ⟨W₁₂, h₁₂, c, hc, hS₁₂, hce⟩ :=
          h0 (W₁ ⊓ W₂) e he (S m m) (hS_compact m m) (hS_conn m m) hSW
        refine ⟨W₁₂, h₁₂, a₂ + (I.X 0).obj.map (homOfLE (le_top : W₂ ≤ ⊤)).op c, hS₁₂, ?_, 0, ?_⟩
        · rw [map_add, ha₂, d_res, hc, map_zero, add_zero]
        · rw [map_zero, map_add, res_res]
          have hce' := hce
          simp only [e, map_sub, res_res] at hce'
          rw [hce']
          abel
      · obtain ⟨W₁₂, h₁₂, hS₁₂, b, hb⟩ := ih (S m m) (hS_compact m m) (hS_convex m m)
          (hS_const m) (p - 1) p (by ring) hp1 (W₁ ⊓ W₂) hSW e he
        refine ⟨W₁₂, h₁₂, a₂, hS₁₂, ha₂, b, ?_⟩
        rw [hb]
        simp only [e, map_sub, res_res]
    let Lt : Opens K := ⟨{z | x z < m}, isOpen_lt hx continuous_const⟩
    let Gt : Opens K := ⟨{z | m < x z}, isOpen_lt continuous_const hx⟩
    have h' : (W₁ ⊓ (Lt ⊔ W₁₂)) ⊓ (W₂ ⊓ (Gt ⊔ W₁₂)) ≤ W₁₂ := by
      intro z hz
      simp only [Opens.mem_inf, Opens.mem_sup] at hz
      rcases hz with ⟨⟨_, hz1⟩, ⟨_, hz2⟩⟩
      rcases hz1 with hz1 | hz1
      · rcases hz2 with hz2 | hz2
        · exact absurd (lt_trans (show x z < m from hz1) (show m < x z from hz2)) (lt_irrefl _)
        · exact hz2
      · exact hz1
    obtain ⟨t, ht⟩ := mv_glue hfl s h₁ h₂ a₁ a₂' ha₁ ha₂' h₁₂ b hb' inf_le_left inf_le_left h'
    refine ⟨_, _, ?_, t, ht⟩
    intro z hz
    change z ∈ (W₁ ⊓ (Lt ⊔ W₁₂)) ⊔ (W₂ ⊓ (Gt ⊔ W₁₂))
    simp only [Opens.mem_inf, Opens.mem_sup]
    rcases lt_trichotomy (x z) m with hlt | heq | hgt
    · exact Or.inl ⟨hS₁ ⟨hz.1, hz.2.1, hlt.le⟩, Or.inl hlt⟩
    · have hzm : z ∈ S m m := ⟨hz.1, heq.ge, heq.le⟩
      exact Or.inl ⟨hS₁ (hmm₁ hzm), Or.inr (hS₁₂ hzm)⟩
    · exact Or.inr ⟨hS₂ ⟨hz.1, hgt.le, hz.2.2⟩, Or.inl hgt⟩
  -- Near each slice the cocycle is a coboundary, by the induction hypothesis.
  have loc : ∀ t : ℝ, ∃ δ > 0, good (S (t - δ) (t + δ)) := by
    intro t
    obtain ⟨W', h, hSW', hcob⟩ := ih (S t t) (hS_compact t t) (hS_convex t t) (hS_const t) p
      (p + 1) rfl hq W (fun z hz => hZW hz.1) s hs
    have hC : IsCompact (x '' (Z \ (W' : Set K))) := (hZ.diff W'.isOpen).image hx
    have ht : t ∉ x '' (Z \ (W' : Set K)) := by
      rintro ⟨z, ⟨hzZ, hzW⟩, hzt⟩
      exact hzW (hSW' ⟨hzZ, hzt.ge, hzt.le⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC.isClosed.isOpen_compl t ht
    refine ⟨ε / 2, half_pos hε, W', h, ?_, hcob⟩
    intro z hz
    by_contra hzW
    have hmem : x z ∈ x '' (Z \ (W' : Set K)) := ⟨z, ⟨hz.1, hzW⟩, rfl⟩
    apply hball _ hmem
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.2.1, hz.2.2]
  -- Cover the range of the coordinate by finitely many such slabs.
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
        have hm : A + n * (ε / 2) ∈ Set.Icc A (max A B) := ⟨by linarith, by linarith [hc.2]⟩
        refine mv A (A + n * (ε / 2)) c hm.1 h.le (ihn _ hm le_rfl) (step _ hm c ?_)
        push_cast at hcn
        linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((max A B - A) / (ε / 2))
  have hfin : max A B ≤ A + n * (ε / 2) := by
    have := (div_le_iff₀ (half_pos hε)).mp hn
    linarith
  refine mono _ _ ?_ (main n (max A B) ⟨le_max_left _ _, le_rfl⟩ hfin)
  intro z hz
  exact ⟨hz, hA ⟨z, hz, rfl⟩, (hB ⟨z, hz, rfl⟩).trans (le_max_right _ _)⟩

/-- **Acyclicity near compact convex sets.** Let `K` embed in `ℝ^N`, and let `I` be a complex of
flasque sheaves of real vector spaces on `K` which is locally exact in positive degrees and whose
zero-cocycles are locally constant in the sense of `ZeroCocyclesNearConnected`. Then every cocycle
of positive degree over an open neighbourhood of a compact set with convex image is a coboundary
over a smaller open neighbourhood. -/
theorem coboundary_near_compact_convex {N : ℕ} (φ : K → (Fin N → ℝ))
    (hφ : Topology.IsEmbedding φ) (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (hI : ∀ p q : ℤ, p + 1 = q → 1 ≤ q → LocallyExactAt I p q)
    (h0 : ZeroCocyclesNearConnected I)
    (Z : Set K) (hZ : IsCompact Z) (hZc : Convex ℝ (φ '' Z)) (p q : ℤ) (hpq : p + 1 = q)
    (hq : 1 ≤ q) (W : Opens K) (hZW : Z ⊆ (W : Set K)) (s : (I.X q).obj.obj (op W))
    (hs : IsCocycle I s) :
    ∃ (W' : Opens K) (h : W' ≤ W), Z ⊆ (W' : Set K) ∧ IsCoboundaryOn I p s W' h := by
  have key : ∀ j : ℕ, ∀ k : ℕ, k + j = N → AcycSliceStatement I φ k := by
    intro j
    induction j with
    | zero =>
      intro k hk
      simp only [add_zero] at hk
      subst hk
      exact acycSlice_base φ hφ.injective hI
    | succ j ihj =>
      intro k hk
      exact acycSlice_step hfl h0 φ hφ (by omega) (ihj (k + 1) (by omega))
  exact key N 0 (by simp) Z hZ hZc (fun i hi => absurd hi (Nat.not_lt_zero _)) p q hpq hq
    W hZW s hs

end

end Submission.Obl.hs304_closed_ball_constant_positive_acyclic
