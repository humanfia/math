import Submission.FaceSections

noncomputable section

namespace Submission.FaceLattice

open LeanEval.Geometry.SchlafliClassification
open Submission.PolytopeFaces
open Submission.FaceSections

/-- A linear inequality that holds on a set also holds on its convex
hull. -/
theorem map_le_on_convexHull {d : ℕ} (l : StrongDual ℝ (E d))
    {s : Set (E d)} {u : E d}
    (h : ∀ x ∈ s, l x ≤ l u) :
    ∀ x ∈ convexHull ℝ s, l x ≤ l u := by
  intro x hx
  exact
    (convexHull_min
      (fun y hy => h y hy)
      (convex_halfSpace_le l.toLinearMap.isLinear (l u))) hx

/-- For the convex hull of finitely many points, an exposed face of an
exposed face is itself exposed. The proof perturbs an exposing
functional for the outer face by an exposing functional for the inner
face. -/
theorem isFace_trans {d : ℕ} (P : ConvexPolytope d)
    {F H : Set (E d)} (hF : P.IsFace F)
    (hH : IsExposed ℝ F H ∧ H.Nonempty) :
    P.IsFace H := by
  classical
  rcases hH.2 with ⟨u, huH⟩
  obtain ⟨l, hl⟩ := hF.1 hF.2
  obtain ⟨g, hg⟩ := hH.1 ⟨u, huH⟩
  have huF : u ∈ F := hH.1.subset huH
  have huP : u ∈ P.toSet := hF.1.subset huF
  have hlu (x : E d) (hx : x ∈ P.toSet) :
      l x ≤ l u := by
    rw [hl] at huF
    exact huF.2 x hx
  have hgu (x : E d) (hx : x ∈ F) :
      g x ≤ g u := by
    rw [hg] at huH
    exact huH.2 x hx
  have hl_eq (x : E d) (hx : x ∈ F) :
      l x = l u := by
    apply le_antisymm
    · exact hlu x (hF.1.subset hx)
    · rw [hl] at hx
      exact hx.2 u huP
  have hgap (v : E d) (hv : v ∈ P.vertices) (hvF : v ∉ F) :
      0 < l u - l v := by
    have hvP : v ∈ P.toSet :=
      subset_convexHull ℝ (P.vertices : Set (E d)) hv
    have hle : l v ≤ l u := hlu v hvP
    have hne : l v ≠ l u := by
      intro heq
      apply hvF
      rw [hl]
      refine ⟨hvP, ?_⟩
      intro y hy
      simpa [heq] using hlu y hy
    exact sub_pos.mpr (lt_of_le_of_ne hle hne)
  let outside := P.vertices.filter (fun v => v ∉ F)
  let penalty : E d → ℝ :=
    fun v =>
      (|g v - g u| + 1) / (l u - l v)
  let c : ℝ :=
    1 + ∑ v ∈ outside, penalty v
  have hpenalty_nonneg (v : E d) (hv : v ∈ outside) :
      0 ≤ penalty v := by
    have hvP : v ∈ P.vertices := (Finset.mem_filter.1 hv).1
    have hvF : v ∉ F := (Finset.mem_filter.1 hv).2
    exact div_nonneg (by positivity) (hgap v hvP hvF).le
  have hpenalty_le_c (v : E d) (hv : v ∈ outside) :
      penalty v ≤ c := by
    have hsingle :
        penalty v ≤ ∑ w ∈ outside, penalty w := by
      exact Finset.single_le_sum
        (fun w hw => hpenalty_nonneg w hw) hv
    dsimp [c]
    linarith
  have houtside_strict (v : E d) (hv : v ∈ P.vertices)
      (hvF : v ∉ F) :
      c * l v + g v < c * l u + g u := by
    have hvoutside : v ∈ outside := by
      simp [outside, hv, hvF]
    have hgap_pos : 0 < l u - l v :=
      hgap v hv hvF
    have hbound :
        |g v - g u| + 1 ≤ c * (l u - l v) := by
      calc
        |g v - g u| + 1 =
            penalty v * (l u - l v) := by
          dsimp [penalty]
          rw [div_mul_cancel₀ _ hgap_pos.ne']
        _ ≤ c * (l u - l v) :=
          mul_le_mul_of_nonneg_right
            (hpenalty_le_c v hvoutside) hgap_pos.le
    have hlt :
        g v - g u < c * (l u - l v) := by
      calc
        g v - g u ≤ |g v - g u| := le_abs_self _
        _ < |g v - g u| + 1 := by linarith
        _ ≤ c * (l u - l v) := hbound
    linarith
  let q : StrongDual ℝ (E d) := c • l + g
  have hvertex_le (v : E d) (hv : v ∈ P.vertices) :
      q v ≤ q u := by
    by_cases hvF : v ∈ F
    · have hle := hgu v hvF
      simp only [q, add_apply, smul_apply, smul_eq_mul]
      rw [hl_eq v hvF]
      linarith
    · have hlt := houtside_strict v hv hvF
      simpa only [q, add_apply, smul_apply, smul_eq_mul] using hlt.le
  have hP_le (x : E d) (hx : x ∈ P.toSet) :
      q x ≤ q u := by
    exact map_le_on_convexHull q hvertex_le x hx
  have hvertex_eq_iff (v : E d) (hv : v ∈ P.vertices) :
      q v = q u ↔ v ∈ H := by
    constructor
    · intro heq
      by_cases hvF : v ∈ F
      · rw [hg]
        refine ⟨hvF, ?_⟩
        intro y hy
        have hly := hl_eq y hy
        have hlv := hl_eq v hvF
        have hqy := hgu y hy
        simp only [q, add_apply, smul_apply, smul_eq_mul] at heq
        rw [hlv] at heq
        linarith
      · exact False.elim
          (ne_of_lt (houtside_strict v hv hvF)
            (by
              simpa only [q, add_apply, smul_apply, smul_eq_mul]
                using heq))
    · intro hvH
      have hvF : v ∈ F := hH.1.subset hvH
      have hgv : g v = g u := by
        apply le_antisymm
        · exact hgu v hvF
        · rw [hg] at hvH
          exact hvH.2 u huF
      simp only [q, add_apply, smul_apply, smul_eq_mul]
      rw [hl_eq v hvF, hgv]
  let K : Set (E d) := q.toExposed P.toSet
  have huK : u ∈ K :=
    ⟨huP, hP_le⟩
  have hKface : P.IsFace K :=
    ⟨ContinuousLinearMap.toExposed.isExposed
        (l := q) (A := P.toSet),
      ⟨u, huK⟩⟩
  have hfaceVertices :
      faceVertices P K = faceVertices P H := by
    ext v
    simp only [mem_faceVertices]
    constructor
    · rintro ⟨hv, hvK⟩
      refine ⟨hv, ?_⟩
      have huv : q u ≤ q v := hvK.2 u huP
      have hvu : q v ≤ q u := hvertex_le v hv
      exact (hvertex_eq_iff v hv).1
        (le_antisymm hvu huv)
    · rintro ⟨hv, hvH⟩
      refine ⟨hv, ?_⟩
      change v ∈ q.toExposed P.toSet
      refine ⟨subset_convexHull ℝ
        (P.vertices : Set (E d)) hv, ?_⟩
      intro y hy
      rw [(hvertex_eq_iff v hv).2 hvH]
      exact hP_le y hy
  have hHface :
      (asPolytope P hF).IsFace H := by
    rw [asPolytope_isFace_iff]
    exact hH
  have hsectionVertices :
      faceVertices (asPolytope P hF) H =
        faceVertices P H := by
    ext v
    simp only [mem_faceVertices, asPolytope_vertices]
    constructor
    · rintro ⟨hv, hvH⟩
      exact ⟨hv.1, hvH⟩
    · rintro ⟨hv, hvH⟩
      refine ⟨?_, hvH⟩
      exact ⟨hv, hH.1.subset hvH⟩
  have hHK : H = K := by
    calc
      H = convexHull ℝ
          (faceVertices (asPolytope P hF) H : Set (E d)) :=
        exposedFace_eq_convexHull_faceVertices
          (asPolytope P hF) hHface.1 hHface.2
      _ = convexHull ℝ
          (faceVertices P H : Set (E d)) := by
        rw [hsectionVertices]
      _ = convexHull ℝ
          (faceVertices P K : Set (E d)) := by
        rw [hfaceVertices]
      _ = K :=
        (exposedFace_eq_convexHull_faceVertices
          P hKface.1 hKface.2).symm
  rwa [hHK]

/-- A nonempty intersection of two faces is again a face. -/
theorem isFace_inter {d : ℕ} (P : ConvexPolytope d)
    {F G : Set (E d)} (hF : P.IsFace F) (hG : P.IsFace G)
    (hne : (F ∩ G).Nonempty) :
    P.IsFace (F ∩ G) :=
  ⟨hF.1.inter hG.1, hne⟩

/-- Proper inclusion between nonempty exposed faces strictly increases
affine dimension. -/
theorem faceDim_lt_of_ssubset {d : ℕ} (P : ConvexPolytope d)
    {F G : Set (E d)} (hF : P.IsFace F) (hG : P.IsFace G)
    (hFG : F ⊂ G) :
    ConvexPolytope.faceDim F <
      ConvexPolytope.faceDim G := by
  rcases hF.2 with ⟨u, huF⟩
  rcases Set.exists_of_ssubset hFG with ⟨v, hvG, hvF⟩
  have hFGexposed : IsExposed ℝ G F :=
    hF.1.mono hG.1.subset hFG.1
  obtain ⟨l, hl⟩ := hFGexposed ⟨u, huF⟩
  have hlu (x : E d) (hx : x ∈ G) :
      l x ≤ l u := by
    rw [hl] at huF
    exact huF.2 x hx
  have hl_eq (x : E d) (hx : x ∈ F) :
      l x = l u := by
    apply le_antisymm
    · exact hlu x (hFG.1 hx)
    · rw [hl] at hx
      exact hx.2 u (hFG.1 huF)
  have hv_lt : l v < l u := by
    have hv_le : l v ≤ l u := hlu v hvG
    have hv_ne : l v ≠ l u := by
      intro heq
      apply hvF
      rw [hl]
      refine ⟨hvG, ?_⟩
      intro x hx
      simpa [heq] using hlu x hx
    exact lt_of_le_of_ne hv_le hv_ne
  have hspan_le :
      vectorSpan ℝ F ≤ LinearMap.ker l.toLinearMap := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ huF]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hxF, rfl⟩
    change l (x - u) = 0
    rw [map_sub, hl_eq x hxF, sub_self]
  have hspan_mono :
      vectorSpan ℝ F ≤ vectorSpan ℝ G :=
    vectorSpan_mono ℝ hFG.1
  have hvsubG : v - u ∈ vectorSpan ℝ G := by
    simpa only [vsub_eq_sub] using
      vsub_mem_vectorSpan ℝ hvG (hFG.1 huF)
  have hvsub_not_F : v - u ∉ vectorSpan ℝ F := by
    intro hvspan
    have hker : v - u ∈ LinearMap.ker l.toLinearMap :=
      hspan_le hvspan
    rw [LinearMap.mem_ker] at hker
    simp only [map_sub] at hker
    exact (ne_of_lt hv_lt)
      (sub_eq_zero.mp (by simpa using hker))
  have hspan_ne :
      vectorSpan ℝ F ≠ vectorSpan ℝ G := by
    intro heq
    apply hvsub_not_F
    rw [heq]
    exact hvsubG
  unfold ConvexPolytope.faceDim
  exact
    Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne hspan_mono hspan_ne)

/-- Two faces of equal affine dimension cannot properly contain one
another. -/
theorem face_eq_of_subset_of_faceDim_eq {d : ℕ}
    (P : ConvexPolytope d) {F G : Set (E d)}
    (hF : P.IsFace F) (hG : P.IsFace G)
    (hFG : F ⊆ G)
    (hdim :
      ConvexPolytope.faceDim F =
        ConvexPolytope.faceDim G) :
    F = G := by
  by_contra hne
  have hproper : F ⊂ G :=
    (Set.ssubset_iff_subset_ne.mpr ⟨hFG, hne⟩)
  exact
    (Nat.ne_of_lt
      (faceDim_lt_of_ssubset P hF hG hproper))
      hdim

end Submission.FaceLattice
