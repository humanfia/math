import Mathlib

noncomputable abbrev putnam_2006_b4_solution : ℕ → ℕ := fun k ↦ 2 ^ k
-- fun k ↦ 2 ^ k

private def putnam_2006_b4_coord {n : ℕ} (V : Subspace ℝ (Fin n → ℝ)) (i : Fin n) :
    Module.Dual ℝ V where
  toFun x := (x : Fin n → ℝ) i
  map_add' x y := by simp
  map_smul' c x := by simp

private lemma putnam_2006_b4_coord_span_top {n : ℕ} (V : Subspace ℝ (Fin n → ℝ)) :
    Submodule.span ℝ (Set.range (putnam_2006_b4_coord V)) = ⊤ := by
  classical
  let Φ : Subspace ℝ (Module.Dual ℝ V) :=
    Submodule.span ℝ (Set.range (putnam_2006_b4_coord V))
  have hcoann : Φ.dualCoannihilator = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    intro x hx
    ext i
    have hmem : putnam_2006_b4_coord V i ∈ Φ := by
      exact Submodule.subset_span ⟨i, rfl⟩
    have hzero := (Submodule.mem_dualCoannihilator (Φ := Φ) x).mp hx
      (putnam_2006_b4_coord V i) hmem
    simpa [putnam_2006_b4_coord] using hzero
  have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq Φ
  have hdim' : Module.finrank ℝ Φ = Module.finrank ℝ (Module.Dual ℝ V) := by
    rw [hcoann, finrank_bot, add_zero] at hdim
    rw [Subspace.dual_finrank_eq]
    exact hdim
  exact Submodule.eq_top_of_finrank_eq hdim'

private def putnam_2006_b4_boolPoint {ι : Type*} (b : ι → Bool) : ι → ℝ :=
  fun i ↦ if b i then 1 else 0

private lemma putnam_2006_b4_mem_cube {n : ℕ} {Z : Set (Fin n → ℝ)}
    (hZ : Z = {P : Fin n → ℝ | ∀ j : Fin n, P j = 0 ∨ P j = 1})
    {x : Fin n → ℝ} (hx : x ∈ Z) (j : Fin n) :
    x j = 0 ∨ x j = 1 := by
  have hx01 : ∀ j : Fin n, x j = 0 ∨ x j = 1 := by
    simpa [hZ] using hx
  exact hx01 j

private lemma putnam_2006_b4_cube_finite {n : ℕ} {Z : Set (Fin n → ℝ)}
    (hZ : Z = {P : Fin n → ℝ | ∀ j : Fin n, P j = 0 ∨ P j = 1}) :
    Z.Finite := by
  classical
  refine (Set.finite_range (putnam_2006_b4_boolPoint : (Fin n → Bool) → Fin n → ℝ)).subset ?_
  intro x hx
  refine ⟨fun j ↦ decide (x j = 1), ?_⟩
  ext j
  rcases putnam_2006_b4_mem_cube hZ hx j with h0 | h1
  · simp [putnam_2006_b4_boolPoint, h0]
  · simp [putnam_2006_b4_boolPoint, h1]

private lemma putnam_2006_b4_bool_eq_of_mem_cube {n : ℕ} {Z : Set (Fin n → ℝ)}
    (hZ : Z = {P : Fin n → ℝ | ∀ j : Fin n, P j = 0 ∨ P j = 1})
    {x y : Fin n → ℝ} (hx : x ∈ Z) (hy : y ∈ Z) {j : Fin n}
    (h : decide (x j = 1) = decide (y j = 1)) :
    x j = y j := by
  classical
  have hx01 := putnam_2006_b4_mem_cube hZ hx j
  have hy01 := putnam_2006_b4_mem_cube hZ hy j
  rcases hx01 with hx0 | hx1 <;> rcases hy01 with hy0 | hy1
  · rw [hx0, hy0]
  · simp [hx0, hy1] at h
  · simp [hx1, hy0] at h
  · rw [hx1, hy1]

private lemma putnam_2006_b4_upper {n k : ℕ} {Z : Set (Fin n → ℝ)}
    (hZ : Z = {P : Fin n → ℝ | ∀ j : Fin n, P j = 0 ∨ P j = 1})
    (V : Subspace ℝ (Fin n → ℝ)) (hrank : Module.rank ℝ V = k) :
    (Z ∩ V).ncard ≤ 2 ^ k := by
  classical
  let s : Set (Module.Dual ℝ V) := Set.range (putnam_2006_b4_coord V)
  have hs_top : ⊤ ≤ Submodule.span ℝ s := by
    rw [putnam_2006_b4_coord_span_top V]
  let ι : Set (Module.Dual ℝ V) := (linearIndepOn_empty ℝ id).extend (Set.empty_subset s)
  have hι_subset : ι ⊆ s := by
    simpa [ι] using
      (linearIndepOn_empty ℝ (id : Module.Dual ℝ V → Module.Dual ℝ V)).extend_subset
        (Set.empty_subset s)
  have hι_finite : ι.Finite := (Set.finite_range (putnam_2006_b4_coord V)).subset hι_subset
  letI : Fintype ι := hι_finite.fintype
  let B : Module.Basis ι ℝ (Module.Dual ℝ V) := Module.Basis.ofSpan hs_top
  let pick : ι → Fin n := fun a ↦ Classical.choose (hι_subset a.2)
  have hpick : ∀ a : ι, putnam_2006_b4_coord V (pick a) = (a : Module.Dual ℝ V) := by
    intro a
    exact Classical.choose_spec (hι_subset a.2)
  let code : (Fin n → ℝ) → ι → Bool := fun x a ↦ decide (x (pick a) = 1)
  have hcode_inj : Set.InjOn code (Z ∩ V) := by
    intro x hx y hy hxy
    have hxZ : x ∈ Z := hx.1
    have hyZ : y ∈ Z := hy.1
    let xv : V := ⟨x, hx.2⟩
    let yv : V := ⟨y, hy.2⟩
    have hbasis_zero : ∀ a : ι, (B a) (xv - yv) = 0 := by
      intro a
      have hcoord : x (pick a) = y (pick a) := by
        exact putnam_2006_b4_bool_eq_of_mem_cube hZ hxZ hyZ
          (by simpa [code] using congrFun hxy a)
      have hBa : B a = putnam_2006_b4_coord V (pick a) := by
        have hBa' : B a = (a : Module.Dual ℝ V) := by
          exact Module.Basis.ofSpan_apply_self hs_top a
        rw [hBa']
        exact (hpick a).symm
      rw [hBa]
      simp [putnam_2006_b4_coord, xv, yv, hcoord]
    have heval_zero : Module.Dual.eval ℝ V (xv - yv) = 0 := by
      apply B.ext
      intro a
      simpa [Module.Dual.eval_apply] using hbasis_zero a
    have hsub : xv - yv = 0 := by
      refine (Module.forall_dual_apply_eq_zero_iff ℝ (xv - yv)).mp ?_
      intro φ
      have hφ := congrArg (fun F : Module.Dual ℝ (Module.Dual ℝ V) ↦ F φ) heval_zero
      simpa [Module.Dual.eval_apply] using hφ
    have hxyV : xv = yv := sub_eq_zero.mp hsub
    exact congrArg Subtype.val hxyV
  have hle := Set.ncard_le_ncard_of_injOn code (by intro a ha; simp) hcode_inj
    (Set.finite_univ : (Set.univ : Set (ι → Bool)).Finite)
  calc
    (Z ∩ V).ncard ≤ (Set.univ : Set (ι → Bool)).ncard := hle
    _ = Nat.card (ι → Bool) := Set.ncard_univ (ι → Bool)
    _ = Fintype.card (ι → Bool) := Nat.card_eq_fintype_card
    _ = 2 ^ Fintype.card ι := by
      rw [Fintype.card_fun, Fintype.card_bool]
    _ = 2 ^ k := by
      congr 1
      calc
        Fintype.card ι = Module.finrank ℝ (Module.Dual ℝ V) := (Module.finrank_eq_card_basis B).symm
        _ = Module.finrank ℝ V := Subspace.dual_finrank_eq
        _ = k := Module.finrank_eq_of_rank_eq hrank

private lemma putnam_2006_b4_attained {n k : ℕ} (hk : k ≤ n)
    {Z : Set (Fin n → ℝ)}
    (hZ : Z = {P : Fin n → ℝ | ∀ j : Fin n, P j = 0 ∨ P j = 1}) :
    ∃ V : Subspace ℝ (Fin n → ℝ),
      Module.rank ℝ V = k ∧ (Z ∩ V).ncard = 2 ^ k := by
  classical
  let e : Fin k ↪ Fin n := Fin.castLEEmb hk
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Function.ExtendByZero.linearMap ℝ ℝ e
  let W : Subspace ℝ (Fin n → ℝ) := LinearMap.range L
  have hL_inj : Function.Injective L := by
    intro u v huv
    ext i
    have hcoord := congrFun huv (e i)
    change Function.extend (⇑e) u 0 (e i) = Function.extend (⇑e) v 0 (e i) at hcoord
    rw [show Function.extend (⇑e) u 0 (e i) = u i from e.injective.extend_apply u 0 i] at hcoord
    rw [show Function.extend (⇑e) v 0 (e i) = v i from e.injective.extend_apply v 0 i] at hcoord
    simpa [L, Function.ExtendByZero.linearMap] using hcoord
  have hfinrankW : Module.finrank ℝ W = k := by
    calc
      Module.finrank ℝ W = Module.finrank ℝ (Fin k → ℝ) :=
        LinearMap.finrank_range_of_inj hL_inj
      _ = Fintype.card (Fin k) := Module.finrank_fintype_fun_eq_card ℝ
      _ = k := Fintype.card_fin k
  have hrankW : Module.rank ℝ W = k := by
    rw [← W.finrank_eq_rank, hfinrankW]
  have hupperW : (Z ∩ W).ncard ≤ 2 ^ k := putnam_2006_b4_upper hZ W hrankW
  let embPoint : (Fin k → Bool) → Fin n → ℝ :=
    fun b ↦ L (putnam_2006_b4_boolPoint b)
  have hemb_inj : Function.Injective embPoint := by
    intro b c hbc
    apply funext
    intro i
    have hfun : putnam_2006_b4_boolPoint b = putnam_2006_b4_boolPoint c :=
      hL_inj hbc
    have hi := congrFun hfun i
    by_cases hb : b i <;> by_cases hc : c i <;> simp [putnam_2006_b4_boolPoint, hb, hc] at hi ⊢
  have hemb_mem : ∀ b : Fin k → Bool, embPoint b ∈ Z ∩ W := by
    intro b
    constructor
    · have h01 : ∀ j : Fin n, embPoint b j = 0 ∨ embPoint b j = 1 := by
        intro j
        by_cases hj : ∃ i : Fin k, e i = j
        · obtain ⟨i, rfl⟩ := hj
          by_cases hb : b i
          · right
            simpa [embPoint, L, Function.ExtendByZero.linearMap,
              putnam_2006_b4_boolPoint, hb] using
              (e.injective.extend_apply (putnam_2006_b4_boolPoint b) (0 : Fin n → ℝ) i)
          · left
            simpa [embPoint, L, Function.ExtendByZero.linearMap,
              putnam_2006_b4_boolPoint, hb] using
              (e.injective.extend_apply (putnam_2006_b4_boolPoint b) (0 : Fin n → ℝ) i)
        · left
          simpa [embPoint, L, Function.ExtendByZero.linearMap] using
            (Function.extend_apply' (f := (⇑e : Fin k → Fin n))
              (putnam_2006_b4_boolPoint b) (0 : Fin n → ℝ) j hj)
      simpa [hZ] using h01
    · exact ⟨putnam_2006_b4_boolPoint b, rfl⟩
  have hfiniteZW : (Z ∩ W).Finite := (putnam_2006_b4_cube_finite hZ).inter_of_left W
  have hlowerW : 2 ^ k ≤ (Z ∩ W).ncard := by
    have hle := Set.ncard_le_ncard_of_injOn
      (s := (Set.univ : Set (Fin k → Bool))) (t := Z ∩ W) embPoint
      (by intro b hb; exact hemb_mem b)
      (by intro b hb c hc hbc; exact hemb_inj hbc) hfiniteZW
    calc
      2 ^ k = (Set.univ : Set (Fin k → Bool)).ncard := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
      _ ≤ (Z ∩ W).ncard := hle
  refine ⟨W, hrankW, le_antisymm hupperW hlowerW⟩
/--
Let $Z$ denote the set of points in $\mathbb{R}^n$ whose coordinates are $0$ or $1$. (Thus $Z$ has $2^n$ elements, which are the vertices of a unit hypercube in $\mathbb{R}^n$.) Given a vector subspace $V$ of $\mathbb{R}^n$, let $Z(V)$ denote the number of members of $Z$ that lie in $V$. Let $k$ be given, $0 \leq k \leq n$. Find the maximum, over all vector subspaces $V \subseteq \mathbb{R}^n$ of dimension $k$, of the number of points in $V \cap Z$.
-/
theorem putnam_2006_b4
    (n k : ℕ)
    (npos : n > 0)
    (hk : k ≤ n)
    (Z : Set (Fin n → ℝ))
    (hZ : Z = {P : Fin n → ℝ | ∀ j : Fin n, P j = 0 ∨ P j = 1}) :
    IsGreatest
      {y | ∃ V : Subspace ℝ (Fin n → ℝ), Module.rank ℝ V = k ∧ (Z ∩ V).ncard = y}
      (putnam_2006_b4_solution k) :=
  by
  have _ := npos
  rw [putnam_2006_b4_solution]
  constructor
  · obtain ⟨V, hVrank, hVcard⟩ := putnam_2006_b4_attained hk hZ
    exact ⟨V, hVrank, hVcard⟩
  · intro y hy
    rcases hy with ⟨V, hVrank, hVcard⟩
    rw [← hVcard]
    exact putnam_2006_b4_upper hZ V hVrank
