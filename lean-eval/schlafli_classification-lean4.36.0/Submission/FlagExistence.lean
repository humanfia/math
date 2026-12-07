import Submission.FaceLattice
import Submission.FlagInvariants

noncomputable section

namespace Submission.FlagExistence

open LeanEval.Geometry.SchlafliClassification
open Submission.FaceLattice
open Submission.FaceFiniteness
open Submission.PolytopeFaces

/-- If two faces have a dimension gap of at least two, another face lies
strictly between them.  Starting from an exposer of the smaller face, choose
a second functional that is independent modulo its vector span.  Increasing
the second functional up to the first critical value on the finite vertex set
of the outer face makes a new vertex enter the maximizer set while the
resulting functional is still nonconstant on the outer face. -/
theorem exists_intermediate_face {d : ℕ}
    (P : ConvexPolytope d) {A C : Set (E d)}
    (hA : P.IsFace A) (hC : P.IsFace C)
    (hAC : A ⊂ C)
    (hgap :
      ConvexPolytope.faceDim A + 1 <
        ConvexPolytope.faceDim C) :
    ∃ B : Set (E d),
      P.IsFace B ∧ A ⊂ B ∧ B ⊂ C := by
  classical
  obtain ⟨u, huA⟩ := hA.2
  have huC : u ∈ C := hAC.1 huA
  have hACexposed : IsExposed ℝ C A :=
    hA.1.mono hC.1.subset hAC.1
  obtain ⟨l, hl⟩ := hACexposed ⟨u, huA⟩
  have huL :
      u ∈ {x ∈ C | ∀ y ∈ C, l y ≤ l x} := by
    rw [← hl]
    exact huA
  have hl_le (x : E d) (hxC : x ∈ C) :
      l x ≤ l u :=
    huL.2 x hxC
  have hl_eq (x : E d) (hxA : x ∈ A) :
      l x = l u := by
    have hxL :
        x ∈ {y ∈ C | ∀ z ∈ C, l z ≤ l y} := by
      rw [← hl]
      exact hxA
    exact le_antisymm (hl_le x (hAC.1 hxA))
      (hxL.2 u huC)
  have hl_lt (x : E d) (hxC : x ∈ C) (hxA : x ∉ A) :
      l x < l u := by
    have hle := hl_le x hxC
    apply lt_of_le_of_ne hle
    intro heq
    apply hxA
    rw [hl]
    refine ⟨hxC, ?_⟩
    intro y hy
    simpa [heq] using hl_le y hy

  let W : Submodule ℝ (E d) := vectorSpan ℝ A
  let V : Submodule ℝ (E d) := vectorSpan ℝ C
  have hWV : W ≤ V :=
    vectorSpan_mono ℝ hAC.1
  have hlW : W ≤ LinearMap.ker l.toLinearMap := by
    change vectorSpan ℝ A ≤ LinearMap.ker l.toLinearMap
    rw [vectorSpan_eq_span_vsub_set_right ℝ huA]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hxA, rfl⟩
    change l (x - u) = 0
    rw [map_sub, hl_eq x hxA, sub_self]
  let f : V →ₗ[ℝ] ℝ :=
    l.toLinearMap.domRestrict V
  let WV : Submodule ℝ V :=
    W.comap V.subtype
  have hWVker : WV ≤ LinearMap.ker f := by
    intro x hx
    rw [LinearMap.mem_ker]
    exact hlW hx
  have hfinWV :
      Module.finrank ℝ WV =
        ConvexPolytope.faceDim A := by
    calc
      Module.finrank ℝ WV =
          Module.finrank ℝ W :=
        (Submodule.comapSubtypeEquivOfLe hWV).finrank_eq
      _ = ConvexPolytope.faceDim A := rfl
  have hfinV :
      Module.finrank ℝ V =
        ConvexPolytope.faceDim C :=
    rfl
  have hfinKer :
      Module.finrank ℝ WV <
        Module.finrank ℝ (LinearMap.ker f) := by
    have hgapRank :
        Module.finrank ℝ WV + 1 <
          Module.finrank ℝ V := by
      rw [hfinWV, hfinV]
      exact hgap
    by_cases hf : f = 0
    · have hWVltV :
          Module.finrank ℝ WV <
            Module.finrank ℝ V := by
        omega
      rw [hf, LinearMap.ker_zero, finrank_top]
      exact hWVltV
    · have hk :=
        Module.Dual.finrank_ker_add_one_of_ne_zero
          (f := f) hf
      omega
  have hWVproper : WV < LinearMap.ker f :=
    Submodule.lt_of_le_of_finrank_lt_finrank hWVker hfinKer
  obtain ⟨z, hzker, hzWV⟩ :=
    SetLike.exists_of_lt hWVproper
  have hzW : (z : E d) ∉ W := by
    simpa [WV] using hzWV
  obtain ⟨g, hgW, hgz⟩ :=
    LinearMap.exists_extend_of_notMem
      (0 : W →ₗ[ℝ] ℝ) hzW 1
  have hgW_zero (x : E d) (hxW : x ∈ W) :
      g x = 0 := by
    have hx :=
      LinearMap.congr_fun hgW (⟨x, hxW⟩ : W)
    simpa using hx
  have hg_eq (x : E d) (hxA : x ∈ A) :
      g x = g u := by
    have hxsub : x - u ∈ W := by
      change x - u ∈ vectorSpan ℝ A
      simpa only [vsub_eq_sub] using
        vsub_mem_vectorSpan ℝ hxA huA
    have hxzero := hgW_zero (x - u) hxsub
    rw [map_sub] at hxzero
    linarith
  let gc : StrongDual ℝ (E d) :=
    g.toContinuousLinearMap
  have hvertex_ne :
      ∃ v ∈ faceVertices P C, g v ≠ g u := by
    by_contra h
    push Not at h
    have hgC (x : E d) (hxC : x ∈ C) :
        g x = g u := by
      have hxHull : x ∈
          convexHull ℝ
            (faceVertices P C : Set (E d)) := by
        rwa [← exposedFace_eq_convexHull_faceVertices
          P hC.1 hC.2]
      have hle :
          gc x ≤ gc u :=
        map_le_on_convexHull gc
          (fun v hv => (h v hv).le) x hxHull
      have hneg :
          (-gc) x ≤ (-gc) u :=
        map_le_on_convexHull (-gc)
          (fun v hv => by
            simpa only [gc,
              LinearMap.coe_toContinuousLinearMap',
              neg_apply] using
                neg_le_neg (h v hv).ge) x hxHull
      simp only [gc, LinearMap.coe_toContinuousLinearMap',
        neg_apply] at hle hneg
      linarith
    have hgV : V ≤ LinearMap.ker g := by
      change vectorSpan ℝ C ≤ LinearMap.ker g
      rw [vectorSpan_eq_span_vsub_set_right ℝ huC]
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hxC, rfl⟩
      change g (x - u) = 0
      simp only [map_sub, hgC x hxC, sub_self]
    have hzZero : g z = 0 :=
      hgV z.2
    rw [hgz] at hzZero
    norm_num at hzZero
  obtain ⟨v₀, hv₀, hv₀ne⟩ := hvertex_ne
  let ε : ℝ :=
    if g u < g v₀ then 1 else -1
  let g' : StrongDual ℝ (E d) :=
    ε • gc
  have hεne : ε ≠ 0 := by
    dsimp only [ε]
    split <;> norm_num
  have hpositive₀ : g' u < g' v₀ := by
    simp only [g', gc, smul_apply, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap']
    dsimp only [ε]
    split_ifs with huv
    · simpa using huv
    · have hvu : g v₀ < g u :=
        lt_of_le_of_ne (le_of_not_gt huv) hv₀ne
      linarith
  have hg'_eq (x : E d) (hxA : x ∈ A) :
      g' x = g' u := by
    simp only [g', gc, smul_apply, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap', hg_eq x hxA]

  let positive :=
    (faceVertices P C).filter
      (fun v => g' u < g' v)
  have hpositive : positive.Nonempty := by
    refine ⟨v₀, ?_⟩
    simp [positive, hv₀, hpositive₀]
  let ratio : E d → ℝ :=
    fun v => (l u - l v) / (g' v - g' u)
  obtain ⟨w, hwpositive, hwmin⟩ :=
    Finset.exists_min_image positive ratio hpositive
  have hwdata :
      w ∈ faceVertices P C ∧ g' u < g' w := by
    simpa [positive] using hwpositive
  have hwC : w ∈ C :=
    ((mem_faceVertices P C w).1 hwdata.1).2
  have hwA : w ∉ A := by
    intro hwA
    rw [hg'_eq w hwA] at hwdata
    exact (lt_irrefl _ hwdata.2)
  have hlwGap : 0 < l u - l w :=
    sub_pos.mpr (hl_lt w hwC hwA)
  have hgwGap : 0 < g' w - g' u :=
    sub_pos.mpr hwdata.2
  let t : ℝ := ratio w
  have ht : 0 < t := by
    dsimp [t, ratio]
    positivity
  let q : StrongDual ℝ (E d) :=
    l + t • g'
  have hvertex_le (v : E d) (hv : v ∈ faceVertices P C) :
      q v ≤ q u := by
    have hvC : v ∈ C :=
      ((mem_faceVertices P C v).1 hv).2
    by_cases hvpos : g' u < g' v
    · have hvpositive : v ∈ positive := by
        simp [positive, hv, hvpos]
      have hratio : t ≤ ratio v := by
        simpa [t] using hwmin v hvpositive
      have hgvGap : 0 < g' v - g' u :=
        sub_pos.mpr hvpos
      have hbound :
          t * (g' v - g' u) ≤ l u - l v := by
        apply (le_div_iff₀ hgvGap).mp
        simpa [ratio] using hratio
      simp only [q, add_apply, smul_apply, smul_eq_mul]
      linarith
    · have hgv : g' v ≤ g' u :=
        le_of_not_gt hvpos
      have hlv := hl_le v hvC
      simp only [q, add_apply, smul_apply, smul_eq_mul]
      nlinarith
  have hq_le (x : E d) (hxC : x ∈ C) :
      q x ≤ q u := by
    rw [exposedFace_eq_convexHull_faceVertices
      P hC.1 hC.2] at hxC
    exact map_le_on_convexHull q hvertex_le x hxC
  have htw :
      t * (g' w - g' u) = l u - l w := by
    dsimp [t, ratio]
    exact div_mul_cancel₀ _ hgwGap.ne'
  have hqw : q w = q u := by
    simp only [q, add_apply, smul_apply, smul_eq_mul]
    linarith
  let B : Set (E d) := q.toExposed C
  have huB : u ∈ B := by
    change u ∈ C ∧ ∀ y ∈ C, q y ≤ q u
    exact ⟨huC, hq_le⟩
  have hwB : w ∈ B := by
    change w ∈ C ∧ ∀ y ∈ C, q y ≤ q w
    refine ⟨hwC, ?_⟩
    intro y hy
    rw [hqw]
    exact hq_le y hy
  have hBface : P.IsFace B :=
    isFace_trans P hC
      ⟨ContinuousLinearMap.toExposed.isExposed
          (l := q) (A := C),
        ⟨u, huB⟩⟩
  have hABsub : A ⊆ B := by
    intro x hxA
    have hxC : x ∈ C := hAC.1 hxA
    have hqx : q x = q u := by
      simp only [q, add_apply, smul_apply, smul_eq_mul]
      rw [hl_eq x hxA, hg'_eq x hxA]
    change x ∈ C ∧ ∀ y ∈ C, q y ≤ q x
    refine ⟨hxC, ?_⟩
    intro y hy
    rw [hqx]
    exact hq_le y hy
  have hAB : A ⊂ B := by
    refine ⟨hABsub, ?_⟩
    intro hBA
    exact hwA (hBA hwB)
  have hBCsub : B ⊆ C :=
    (ContinuousLinearMap.toExposed.isExposed
      (l := q) (A := C)).subset
  have hzL : l z = 0 := by
    exact hzker
  have hzg' : g' z = ε := by
    simp only [g', gc, smul_apply, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap', hgz, mul_one]
  have hBC : B ⊂ C := by
    refine ⟨hBCsub, ?_⟩
    intro hCB
    have hqV : V ≤ LinearMap.ker q.toLinearMap := by
      change vectorSpan ℝ C ≤ LinearMap.ker q.toLinearMap
      rw [vectorSpan_eq_span_vsub_set_right ℝ huC]
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hxC, rfl⟩
      change q (x - u) = 0
      simp only [map_sub]
      have hxB : x ∈ B := hCB hxC
      have hqx : q x = q u :=
        le_antisymm (hq_le x hxC) (hxB.2 u huC)
      rw [hqx, sub_self]
    have hzq : q z = 0 :=
      hqV z.2
    simp only [q, add_apply, smul_apply, smul_eq_mul,
      hzL, hzg', zero_add] at hzq
    exact (mul_ne_zero ht.ne' hεne) hzq
  exact ⟨B, hBface, hAB, hBC⟩

/-- The whole polytope, regarded as the greatest member of its face
poset. -/
def topFace {d : ℕ} (P : ConvexPolytope d) :
    Face P :=
  ⟨P.toSet, by
    refine ⟨IsExposed.refl P.toSet, ?_⟩
    obtain ⟨v, hv⟩ := P.vertices_nonempty
    exact
      ⟨v, subset_convexHull ℝ
        (P.vertices : Set (E d)) hv⟩⟩

instance faceOrderTop {d : ℕ} (P : ConvexPolytope d) :
    OrderTop (Face P) where
  top := topFace P
  le_top F := F.2.1.subset

/-- Fix a maximal chain in the finite face poset. -/
noncomputable def maximalFaceChain {d : ℕ}
    (P : ConvexPolytope d) :
    _root_.Flag (Face P) :=
  Classical.choice inferInstance

/-- Affine dimension as a rank function on the face poset. -/
noncomputable def faceRank {d : ℕ}
    {P : ConvexPolytope d} (F : Face P) : ℕ :=
  ConvexPolytope.faceDim F.1

theorem faceRank_lt_of_lt {d : ℕ}
    (P : ConvexPolytope d) {F G : Face P}
    (hFG : F < G) :
    faceRank F < faceRank G := by
  apply faceDim_lt_of_ssubset P F.2 G.2
  exact hFG

@[simp]
theorem faceRank_top {d : ℕ}
    (P : ConvexPolytope d) (hfull : P.IsFullDim) :
    faceRank (⊤ : Face P) = d := by
  change P.dim = d
  exact hfull

/-- A maximal face chain starts at a vertex. -/
theorem exists_rank_zero_in_maximalFaceChain {d : ℕ}
    (P : ConvexPolytope d) :
    ∃ F : Face P,
      F ∈ maximalFaceChain P ∧ faceRank F = 0 := by
  classical
  let s := maximalFaceChain P
  have hsfinite : (s : Set (Face P)).Finite :=
    Set.toFinite _
  have hsnonempty : (s : Set (Face P)).Nonempty :=
    ⟨⊤, _root_.Flag.top_mem s⟩
  obtain ⟨M, hMmin⟩ :=
    hsfinite.exists_minimal hsnonempty
  refine ⟨M, hMmin.1, ?_⟩
  by_contra hMzero
  obtain ⟨v, hv⟩ :=
    faceVertices_nonempty P M.2.1 M.2.2
  have hvP : v ∈ P.vertices :=
    ((mem_faceVertices P M.1 v).1 hv).1
  have hvM : v ∈ M.1 :=
    ((mem_faceVertices P M.1 v).1 hv).2
  let V₀ : Face P :=
    ⟨{v}, vertex_isFace P hvP⟩
  have hV₀M : V₀ ≤ M := by
    intro x hx
    simp [V₀] at hx
    subst x
    exact hvM
  have hV₀rank : faceRank V₀ = 0 := by
    apply
      (Submission.FlagInvariants.faceDim_eq_zero_iff_subsingleton
        V₀.1).2
    simp [V₀]
  have hV₀Mlt : V₀ < M := by
    refine lt_of_le_of_ne hV₀M ?_
    intro h
    have hrank := congrArg faceRank h
    rw [hV₀rank] at hrank
    omega
  have hV₀mem : V₀ ∈ s := by
    apply (_root_.Flag.mem_iff_forall_le_or_ge).2
    intro Z hZ
    rcases s.le_or_le hMmin.1 hZ with hMZ | hZM
    · exact Or.inl (hV₀M.trans hMZ)
    · exact Or.inl (hV₀M.trans (hMmin.2 hZ hZM))
  exact (hMmin.not_lt hV₀mem) hV₀Mlt

/-- In a maximal face chain, the least face strictly above a rank-`k`
face has rank `k + 1`; otherwise the intermediate-face construction
could be inserted into the chain. -/
theorem exists_successor_rank_in_maximalFaceChain {d k : ℕ}
    (P : ConvexPolytope d) (hfull : P.IsFullDim)
    (X : Face P)
    (hXmem : X ∈ maximalFaceChain P)
    (hXrank : faceRank X = k)
    (hk : k < d) :
    ∃ Y : Face P,
      Y ∈ maximalFaceChain P ∧
        faceRank Y = k + 1 := by
  classical
  let s := maximalFaceChain P
  have hXtop : X < (⊤ : Face P) := by
    refine lt_of_le_of_ne (le_top : X ≤ (⊤ : Face P)) ?_
    intro h
    have hrank := congrArg faceRank h
    rw [hXrank, faceRank_top P hfull] at hrank
    omega
  let above : Set (Face P) :=
    {Y | Y ∈ s ∧ X < Y}
  have haboveFinite : above.Finite :=
    Set.toFinite _
  have haboveNonempty : above.Nonempty :=
    ⟨⊤, _root_.Flag.top_mem s, hXtop⟩
  obtain ⟨Y, hYmin⟩ :=
    haboveFinite.exists_minimal haboveNonempty
  have hYmem : Y ∈ s :=
    hYmin.1.1
  have hXY : X < Y :=
    hYmin.1.2
  have hXYrank : faceRank X < faceRank Y :=
    faceRank_lt_of_lt P hXY
  have hYrank : faceRank Y = k + 1 := by
    by_contra hne
    have hgap : faceRank X + 1 < faceRank Y := by
      rw [hXrank]
      omega
    obtain ⟨B, hBface, hXB, hBY⟩ :=
      exists_intermediate_face P X.2 Y.2 hXY hgap
    let BF : Face P := ⟨B, hBface⟩
    have hXBF : X < BF := by
      exact hXB
    have hBFY : BF < Y := by
      exact hBY
    have hBFmem : BF ∈ s := by
      apply (_root_.Flag.mem_iff_forall_le_or_ge).2
      intro Z hZ
      rcases s.le_or_le hXmem hZ with hXZ | hZX
      · by_cases hXZeq : X = Z
        · subst Z
          exact Or.inr hXBF.le
        · have hXZlt : X < Z :=
            lt_of_le_of_ne hXZ hXZeq
          have hZabove : Z ∈ above :=
            ⟨hZ, hXZlt⟩
          rcases s.le_or_le hYmem hZ with hYZ | hZY
          · exact Or.inl (hBFY.le.trans hYZ)
          · have hYZ' : Y ≤ Z :=
              hYmin.2 hZabove hZY
            exact Or.inl (hBFY.le.trans hYZ')
      · exact Or.inr (hZX.trans hXBF.le)
    have hBFabove : BF ∈ above :=
      ⟨hBFmem, hXBF⟩
    exact (hYmin.not_lt hBFabove) hBFY
  exact ⟨Y, hYmem, hYrank⟩

/-- Every rank from zero through the ambient dimension occurs in the
fixed maximal face chain of a full-dimensional polytope. -/
theorem exists_rank_in_maximalFaceChain {d : ℕ}
    (P : ConvexPolytope d) (hfull : P.IsFullDim)
    (k : ℕ) (hk : k ≤ d) :
    ∃ F : Face P,
      F ∈ maximalFaceChain P ∧ faceRank F = k := by
  induction k with
  | zero =>
      exact exists_rank_zero_in_maximalFaceChain P
  | succ k ih =>
      obtain ⟨X, hXmem, hXrank⟩ :=
        ih (by omega)
      exact
        exists_successor_rank_in_maximalFaceChain
          P hfull X hXmem hXrank (by omega)

/-- The rank-`k` member of the fixed maximal face chain. -/
noncomputable def chainFace {d : ℕ}
    (P : ConvexPolytope d) (hfull : P.IsFullDim)
    (k : Fin (d + 1)) :
    Face P :=
  Classical.choose
    (exists_rank_in_maximalFaceChain P hfull k.val
      (by omega))

theorem chainFace_mem {d : ℕ}
    (P : ConvexPolytope d) (hfull : P.IsFullDim)
    (k : Fin (d + 1)) :
    chainFace P hfull k ∈ maximalFaceChain P :=
  (Classical.choose_spec
    (exists_rank_in_maximalFaceChain P hfull k.val
      (by omega))).1

@[simp]
theorem chainFace_rank {d : ℕ}
    (P : ConvexPolytope d) (hfull : P.IsFullDim)
    (k : Fin (d + 1)) :
    faceRank (chainFace P hfull k) = k.val :=
  (Classical.choose_spec
    (exists_rank_in_maximalFaceChain P hfull k.val
      (by omega))).2

theorem chainFace_strictMono {d : ℕ}
    (P : ConvexPolytope d) (hfull : P.IsFullDim)
    {i j : Fin (d + 1)} (hij : i < j) :
    chainFace P hfull i < chainFace P hfull j := by
  let s := maximalFaceChain P
  have hi := chainFace_mem P hfull i
  have hj := chainFace_mem P hfull j
  have hle :
      chainFace P hfull i ≤ chainFace P hfull j := by
    rcases s.le_or_le hi hj with hij' | hji'
    · exact hij'
    · exfalso
      have hrank :=
        Submission.FaceFiniteness.faceDim_mono hji'
      change
        faceRank (chainFace P hfull j) ≤
          faceRank (chainFace P hfull i) at hrank
      rw [chainFace_rank, chainFace_rank] at hrank
      omega
  refine lt_of_le_of_ne hle ?_
  intro h
  have hrank := congrArg faceRank h
  simp only [chainFace_rank] at hrank
  omega

/-- Every full-dimensional finite convex polytope has a complete flag. -/
noncomputable def completeFlag {d : ℕ}
    (P : ConvexPolytope d) (hfull : P.IsFullDim) :
    P.Flag where
  face k := (chainFace P hfull k.castSucc).1
  isFace k := (chainFace P hfull k.castSucc).2
  dim_eq k := by
    exact chainFace_rank P hfull k.castSucc
  strict_mono i j hij := by
    exact chainFace_strictMono P hfull hij

/-- In particular, regularity's flag-transitivity clause is never
vacuous. -/
theorem nonempty_flag_of_fullDim {d : ℕ}
    (P : ConvexPolytope d) (hfull : P.IsFullDim) :
    Nonempty P.Flag :=
  ⟨completeFlag P hfull⟩

end Submission.FlagExistence
