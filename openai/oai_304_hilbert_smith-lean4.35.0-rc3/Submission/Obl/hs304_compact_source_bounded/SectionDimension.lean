








import Mathlib

/-!
# Section-level cohomological dimension of subspaces of `ℝ^N`

Let `K` be a topological space with a continuous injection `φ : K → ℝ^N`, and let `I` be a
`ℤ`-indexed complex of flasque sheaves of real vector spaces on `K` that is *locally exact*
in positive degrees (every cocycle is, near each point, a coboundary). Then a cocycle of degree
`q > N` over an open neighbourhood of a compact set `Z` is a coboundary over a smaller open
neighbourhood of `Z` (`coboundary_near_compact`).

The proof is by downward induction on the number of coordinates that are constant on `Z`.
Slicing `Z` by a hyperplane `x_k = m`, primitives on the two sides differ by a cocycle of one
degree less near the slice; the induction hypothesis makes that difference a coboundary near
the slice, flasqueness extends the correction, and the sheaf condition glues the corrected
primitives (`mv_glue`). Compactness of the range of the coordinate (Lebesgue number) then
covers `Z` by finitely many good slabs. No tautness or cohomology of closed subsets is used.
-/

set_option autoImplicit false

open CategoryTheory TopologicalSpace Opposite

namespace Submission.Obl.hs304_compact_source_bounded

noncomputable section

variable {K : TopCat.{0}} {I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℝ) K) ℤ}

lemma res_res {q : ℤ} {W W' W'' : Opens K} (h : W' ≤ W) (h' : W'' ≤ W')
    (s : (I.X q).obj.obj (op W)) :
    (I.X q).obj.map (homOfLE h').op ((I.X q).obj.map (homOfLE h).op s) =
      (I.X q).obj.map (homOfLE (h'.trans h)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma d_res {p q : ℤ} {W W' : Opens K} (h : W' ≤ W) (t : (I.X p).obj.obj (op W)) :
    (I.d p q).hom.app (op W') ((I.X p).obj.map (homOfLE h).op t) =
      (I.X q).obj.map (homOfLE h).op ((I.d p q).hom.app (op W) t) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, NatTrans.naturality]

lemma d_d {p q r : ℤ} {W : Opens K} (t : (I.X p).obj.obj (op W)) :
    (I.d q r).hom.app (op W) ((I.d p q).hom.app (op W) t) = 0 := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
  have : (I.d p q).hom ≫ (I.d q r).hom = 0 := by
    change (I.d p q ≫ I.d q r).hom = 0
    rw [I.d_comp_d]; rfl
  rw [this]
  rfl

lemma d_shape {p q : ℤ} (h : p + 1 ≠ q) {W : Opens K} (t : (I.X p).obj.obj (op W)) :
    (I.d p q).hom.app (op W) t = 0 := by
  rw [I.shape p q (by simpa using h)]
  rfl

lemma bot_subsingleton (F : TopCat.Sheaf (ModuleCat.{0} ℝ) K) :
    Subsingleton (F.obj.obj (op ⊥)) := by
  exact ModuleCat.subsingleton_of_isZero
    (Limits.IsZero.of_iso (Limits.isZero_zero _) (F.isTerminalOfEmpty.uniqueUpToIso Limits.HasZeroObject.zeroIsTerminal))


lemma pres_res_res (F : TopCat.Presheaf (ModuleCat.{0} ℝ) K) {W W' W'' : Opens K}
    (h : W' ≤ W) (h' : W'' ≤ W') (s : F.obj (op W)) :
    F.map (homOfLE h').op (F.map (homOfLE h).op s) = F.map (homOfLE (h'.trans h)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma glue₂ (F : TopCat.Sheaf (ModuleCat.{0} ℝ) K) {U₁ U₂ : Opens K}
    (s₁ : F.obj.obj (op U₁)) (s₂ : F.obj.obj (op U₂))
    (h : F.obj.map (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op s₁ =
      F.obj.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op s₂) :
    ∃ s : F.obj.obj (op (U₁ ⊔ U₂)), F.obj.map (homOfLE (le_sup_left : U₁ ≤ U₁ ⊔ U₂)).op s = s₁ ∧
      F.obj.map (homOfLE (le_sup_right : U₂ ≤ U₁ ⊔ U₂)).op s = s₂ := by
  let U : Bool → Opens K := fun b => bif b then U₁ else U₂
  let sf : ∀ b : Bool, F.obj.obj (op (U b)) := fun b => match b with
    | true => s₁
    | false => s₂
  have hc : TopCat.Presheaf.IsCompatible F.obj U sf := by
    intro i j
    cases i <;> cases j
    · rfl
    · have e : U₂ ⊓ U₁ ≤ U₁ ⊓ U₂ := fun x hx => ⟨hx.2, hx.1⟩
      have := congrArg (F.obj.map (homOfLE e).op) h
      rw [pres_res_res, pres_res_res] at this
      exact this.symm
    · exact h
    · rfl
  have hle : ∀ b : Bool, U b ≤ U₁ ⊔ U₂ := by
    intro b; cases b
    · exact le_sup_right
    · exact le_sup_left
  have hcov : U₁ ⊔ U₂ ≤ iSup U := by
    apply sup_le
    · exact le_iSup U true
    · exact le_iSup U false
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' U (U₁ ⊔ U₂) (fun b => homOfLE (hle b)) hcov sf hc
  exact ⟨s, hs true, hs false⟩

lemma mv_glue (hfl : ∀ n : ℤ, (I.X n).IsFlasque) {o p q : ℤ}
    {W W₁ W₂ W₁₂ W₁' W₂' : Opens K}
    (s : (I.X q).obj.obj (op W)) (h₁ : W₁ ≤ W) (h₂ : W₂ ≤ W)
    (a₁ : (I.X p).obj.obj (op W₁)) (a₂ : (I.X p).obj.obj (op W₂))
    (ha₁ : (I.d p q).hom.app (op W₁) a₁ = (I.X q).obj.map (homOfLE h₁).op s)
    (ha₂ : (I.d p q).hom.app (op W₂) a₂ = (I.X q).obj.map (homOfLE h₂).op s)
    (h₁₂ : W₁₂ ≤ W₁ ⊓ W₂) (b : (I.X o).obj.obj (op W₁₂))
    (hb : (I.d o p).hom.app (op W₁₂) b =
      (I.X p).obj.map (homOfLE (h₁₂.trans inf_le_left)).op a₁ -
        (I.X p).obj.map (homOfLE (h₁₂.trans inf_le_right)).op a₂)
    (h₁' : W₁' ≤ W₁) (h₂' : W₂' ≤ W₂) (h' : W₁' ⊓ W₂' ≤ W₁₂) :
    ∃ t : (I.X p).obj.obj (op (W₁' ⊔ W₂')), (I.d p q).hom.app (op (W₁' ⊔ W₂')) t =
      (I.X q).obj.map (homOfLE (sup_le (h₁'.trans h₁) (h₂'.trans h₂))).op s := by
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : (I.X o).obj.obj (op W₁'),
      (I.X o).obj.map (homOfLE (inf_le_left : W₁' ⊓ W₂' ≤ W₁')).op b₁ =
        (I.X o).obj.map (homOfLE h').op b :=
    (ModuleCat.epi_iff_surjective _).mp ((hfl o).epi _) _
  let α₁ : (I.X p).obj.obj (op W₁') :=
    (I.X p).obj.map (homOfLE h₁').op a₁ - (I.d o p).hom.app (op W₁') b₁
  let α₂ : (I.X p).obj.obj (op W₂') := (I.X p).obj.map (homOfLE h₂').op a₂
  have hcompat : (I.X p).obj.map (homOfLE (inf_le_left : W₁' ⊓ W₂' ≤ W₁')).op α₁ =
      (I.X p).obj.map (homOfLE (inf_le_right : W₁' ⊓ W₂' ≤ W₂')).op α₂ := by
    calc (I.X p).obj.map (homOfLE (inf_le_left : W₁' ⊓ W₂' ≤ W₁')).op α₁
        = (I.X p).obj.map (homOfLE ((inf_le_left : W₁' ⊓ W₂' ≤ W₁').trans h₁')).op a₁ -
            (I.d o p).hom.app (op (W₁' ⊓ W₂'))
              ((I.X o).obj.map (homOfLE (inf_le_left : W₁' ⊓ W₂' ≤ W₁')).op b₁) := by
          simp only [α₁, map_sub, res_res, d_res]
      _ = (I.X p).obj.map (homOfLE ((inf_le_left : W₁' ⊓ W₂' ≤ W₁').trans h₁')).op a₁ -
            (I.X p).obj.map (homOfLE h').op ((I.d o p).hom.app (op W₁₂) b) := by
          rw [hb₁, d_res]
      _ = (I.X p).obj.map (homOfLE (inf_le_right : W₁' ⊓ W₂' ≤ W₂')).op α₂ := by
          rw [hb, map_sub, res_res, res_res]
          simp only [α₂, res_res]
          abel
  obtain ⟨α, hα₁, hα₂⟩ := glue₂ (I.X p) α₁ α₂ hcompat
  refine ⟨α, ?_⟩
  apply TopCat.Sheaf.eq_of_locally_eq₂ (I.X q) (homOfLE (le_sup_left : W₁' ≤ W₁' ⊔ W₂'))
    (homOfLE (le_sup_right : W₂' ≤ W₁' ⊔ W₂')) le_rfl
  · rw [← d_res (I := I) (p := p) (q := q) (le_sup_left : W₁' ≤ W₁' ⊔ W₂') α, hα₁]
    simp only [α₁, map_sub, d_d, sub_zero, d_res, ha₁, res_res]
  · rw [← d_res (I := I) (p := p) (q := q) (le_sup_right : W₂' ≤ W₁' ⊔ W₂') α, hα₂]
    simp only [α₂, d_res, ha₂, res_res]


variable (I)

/-- A section of the degree-`q` sheaf is a cocycle: every differential out of it kills it. -/
def IsCocycle {q : ℤ} {W : Opens K} (s : (I.X q).obj.obj (op W)) : Prop :=
  ∀ q' : ℤ, (I.d q q').hom.app (op W) s = 0

/-- The restriction of `s` to `W'` is the differential of a section over `W'`. -/
def IsCoboundaryOn (p : ℤ) {q : ℤ} {W : Opens K} (s : (I.X q).obj.obj (op W)) (W' : Opens K)
    (h : W' ≤ W) : Prop :=
  ∃ t : (I.X p).obj.obj (op W'), (I.d p q).hom.app (op W') t = (I.X q).obj.map (homOfLE h).op s

/-- Local exactness from degree `p` to degree `q`: cocycles are coboundaries near every point. -/
def LocallyExactAt (p q : ℤ) : Prop :=
  ∀ (W : Opens K) (s : (I.X q).obj.obj (op W)), IsCocycle I s → ∀ z ∈ W,
    ∃ (W' : Opens K) (h : W' ≤ W), z ∈ W' ∧ IsCoboundaryOn I p s W' h

/-- The statement proved by downward induction on the number `k` of coordinates that are
constant on the compact set. -/
def SliceStatement {N : ℕ} (φ : K → (Fin N → ℝ)) (k : ℕ) : Prop :=
  ∀ (Z : Set K), IsCompact Z → (∀ i : Fin N, (i : ℕ) < k → ∀ z ∈ Z, ∀ z' ∈ Z, φ z i = φ z' i) →
    ∀ (p q : ℤ), p + 1 = q → (N : ℤ) - k < q → ∀ (W : Opens K), Z ⊆ (W : Set K) →
      ∀ s : (I.X q).obj.obj (op W), IsCocycle I s →
        ∃ (W' : Opens K) (h : W' ≤ W), Z ⊆ (W' : Set K) ∧ IsCoboundaryOn I p s W' h

variable {I}

theorem slice_base {N : ℕ} (φ : K → (Fin N → ℝ)) (hinj : Function.Injective φ)
    (hI : ∀ p q : ℤ, p + 1 = q → 1 ≤ q → LocallyExactAt I p q) : SliceStatement I φ N := by
  intro Z hZ hconst p q hpq hq W hZW s hs
  have hsub : ∀ z ∈ Z, ∀ z' ∈ Z, z = z' := fun z hz z' hz' =>
    hinj (funext fun j => hconst j j.isLt z hz z' hz')
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · refine ⟨⊥, bot_le, Set.empty_subset _, 0, ?_⟩
    have := bot_subsingleton (I.X q)
    exact Subsingleton.elim _ _
  · obtain ⟨W', h, hz, hcob⟩ := hI p q hpq (by omega) W s hs z₀ (hZW hz₀)
    exact ⟨W', h, fun z hz' => (hsub z hz' z₀ hz₀) ▸ hz, hcob⟩

theorem slice_step (hfl : ∀ n : ℤ, (I.X n).IsFlasque) {N : ℕ} (φ : K → (Fin N → ℝ))
    (hφ : Continuous φ) {k : ℕ} (hk : k < N) (ih : SliceStatement I φ (k + 1)) :
    SliceStatement I φ k := by
  intro Z hZ hconst p q hpq hq W hZW s hs
  subst hpq
  let i : Fin N := ⟨k, hk⟩
  let x : K → ℝ := fun z => φ z i
  have hx : Continuous x := (continuous_apply i).comp hφ
  let S : ℝ → ℝ → Set K := fun a b => Z ∩ {z | a ≤ x z ∧ x z ≤ b}
  let good : Set K → Prop := fun T =>
    ∃ (W' : Opens K) (h : W' ≤ W), T ⊆ (W' : Set K) ∧ IsCoboundaryOn I p s W' h
  have mono : ∀ T T' : Set K, T' ⊆ T → good T → good T' := by
    rintro T T' hT ⟨W', h, hTW, hcob⟩
    exact ⟨W', h, hT.trans hTW, hcob⟩
  have hS_compact : ∀ a b, IsCompact (S a b) := fun a b =>
    hZ.inter_right ((isClosed_le continuous_const hx).inter (isClosed_le hx continuous_const))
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
    let e : (I.X p).obj.obj (op (W₁ ⊓ W₂)) :=
      (I.X p).obj.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op a₁ -
        (I.X p).obj.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op a₂
    have he : IsCocycle I e := by
      intro q'
      by_cases hq' : p + 1 = q'
      · subst hq'
        simp only [e, map_sub, d_res, ha₁, ha₂, res_res, sub_self]
      · exact d_shape hq' e
    have hmm₁ : S m m ⊆ S a m := fun z hz => ⟨hz.1, ham.trans hz.2.1, hz.2.2⟩
    have hmm₂ : S m m ⊆ S m b := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hmb⟩
    obtain ⟨W₁₂, h₁₂, hS₁₂, b, hb⟩ := ih (S m m) (hS_compact m m) (hS_const m) (p - 1) p
      (by ring) (by push_cast; omega) (W₁ ⊓ W₂)
      (fun z hz => ⟨hS₁ (hmm₁ hz), hS₂ (hmm₂ hz)⟩) e he
    have hb' : (I.d (p - 1) p).hom.app (op W₁₂) b =
        (I.X p).obj.map (homOfLE (h₁₂.trans inf_le_left)).op a₁ -
          (I.X p).obj.map (homOfLE (h₁₂.trans inf_le_right)).op a₂ := by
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
    obtain ⟨t, ht⟩ := mv_glue hfl s h₁ h₂ a₁ a₂ ha₁ ha₂ h₁₂ b hb' inf_le_left inf_le_left h'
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
    obtain ⟨W', h, hSW', hcob⟩ := ih (S t t) (hS_compact t t) (hS_const t) p (p + 1) rfl
      (by push_cast; omega) W (fun z hz => hZW hz.1) s hs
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

/-- **Section-level cohomological dimension.** Let `K` embed continuously and injectively in
`ℝ^N`, and let `I` be a complex of flasque sheaves of real vector spaces on `K` which is
locally exact in positive degrees. Then every cocycle of degree `q > N` over an open
neighbourhood of a compact set is a coboundary over a smaller open neighbourhood. -/
theorem coboundary_near_compact {N : ℕ} (φ : K → (Fin N → ℝ)) (hφ : Continuous φ)
    (hinj : Function.Injective φ) (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (hI : ∀ p q : ℤ, p + 1 = q → 1 ≤ q → LocallyExactAt I p q)
    (Z : Set K) (hZ : IsCompact Z) (p q : ℤ) (hpq : p + 1 = q) (hq : (N : ℤ) < q)
    (W : Opens K) (hZW : Z ⊆ (W : Set K)) (s : (I.X q).obj.obj (op W)) (hs : IsCocycle I s) :
    ∃ (W' : Opens K) (h : W' ≤ W), Z ⊆ (W' : Set K) ∧ IsCoboundaryOn I p s W' h := by
  have key : ∀ j : ℕ, ∀ k : ℕ, k + j = N → SliceStatement I φ k := by
    intro j
    induction j with
    | zero =>
      intro k hk
      simp only [add_zero] at hk
      subst hk
      exact slice_base φ hinj hI
    | succ j ihj =>
      intro k hk
      exact slice_step hfl φ hφ (by omega) (ihj (k + 1) (by omega))
  exact key N 0 (by simp) Z hZ (fun i hi => absurd hi (Nat.not_lt_zero _)) p q hpq
    (by simpa using hq) W hZW s hs

end

end Submission.Obl.hs304_compact_source_bounded
