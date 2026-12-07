import ChallengeDeps

noncomputable section

namespace Submission.PolytopeFaces

open LeanEval.Geometry.SchlafliClassification

open scoped Topology

/-- The vertices of a convex polytope contained in a given set. -/
noncomputable def faceVertices {d : ℕ} (P : ConvexPolytope d)
    (F : Set (LeanEval.Geometry.SchlafliClassification.E d)) :
    Finset (LeanEval.Geometry.SchlafliClassification.E d) :=
  by
    classical
    exact P.vertices.filter (· ∈ F)

@[simp]
theorem mem_faceVertices {d : ℕ} (P : ConvexPolytope d)
    (F : Set (LeanEval.Geometry.SchlafliClassification.E d))
    (x : LeanEval.Geometry.SchlafliClassification.E d) :
    x ∈ faceVertices P F ↔ x ∈ P.vertices ∧ x ∈ F := by
  classical
  simp [faceVertices]

theorem coe_faceVertices {d : ℕ} (P : ConvexPolytope d)
    (F : Set (LeanEval.Geometry.SchlafliClassification.E d)) :
    (faceVertices P F :
        Set (LeanEval.Geometry.SchlafliClassification.E d)) =
      F ∩ (P.vertices :
        Set (LeanEval.Geometry.SchlafliClassification.E d)) := by
  classical
  ext x
  simp [and_comm]

/-- Every nonempty exposed face of a finite convex polytope is the convex
hull of precisely the polytope vertices it contains. -/
theorem exposedFace_eq_convexHull_faceVertices {d : ℕ}
    (P : ConvexPolytope d)
    {F : Set (LeanEval.Geometry.SchlafliClassification.E d)}
    (hF : IsExposed ℝ P.toSet F) (_hFne : F.Nonempty) :
    F = convexHull ℝ
      (faceVertices P F :
        Set (LeanEval.Geometry.SchlafliClassification.E d)) := by
  have hpolyCompact : IsCompact P.toSet :=
    P.vertices.finite_toSet.isCompact_convexHull ℝ
  have hfaceCompact : IsCompact F :=
    hF.isCompact hpolyCompact
  have hfaceConvex : Convex ℝ F :=
    hF.convex (convex_convexHull ℝ
      (P.vertices :
        Set (LeanEval.Geometry.SchlafliClassification.E d)))
  have hvertices :
      (P.vertices :
          Set (LeanEval.Geometry.SchlafliClassification.E d)) =
        Set.extremePoints ℝ P.toSet :=
    P.vertices_eq_extremePoints
  have hextreme :
      Set.extremePoints ℝ F =
        (faceVertices P F :
          Set (LeanEval.Geometry.SchlafliClassification.E d)) := by
    calc
      Set.extremePoints ℝ F =
          F ∩ Set.extremePoints ℝ P.toSet :=
        hF.isExtreme.extremePoints_eq
      _ = F ∩ (P.vertices :
          Set (LeanEval.Geometry.SchlafliClassification.E d)) := by
        rw [← hvertices]
      _ = (faceVertices P F :
          Set (LeanEval.Geometry.SchlafliClassification.E d)) :=
        (coe_faceVertices P F).symm
  have hKM :=
    closure_convexHull_extremePoints hfaceCompact hfaceConvex
  rw [hextreme] at hKM
  have hclosed :
      IsClosed
        (convexHull ℝ
          (faceVertices P F :
            Set (LeanEval.Geometry.SchlafliClassification.E d))) :=
    (faceVertices P F).finite_toSet.isClosed_convexHull ℝ
  rw [hclosed.closure_eq] at hKM
  exact hKM.symm

theorem faceVertices_nonempty {d : ℕ}
    (P : ConvexPolytope d)
    {F : Set (LeanEval.Geometry.SchlafliClassification.E d)}
    (hF : IsExposed ℝ P.toSet F) (hFne : F.Nonempty) :
    (faceVertices P F).Nonempty := by
  have hconvexNonempty :
      (convexHull ℝ
        (faceVertices P F :
          Set (LeanEval.Geometry.SchlafliClassification.E d))).Nonempty := by
    simpa only [← exposedFace_eq_convexHull_faceVertices P hF hFne]
      using hFne
  exact Finset.coe_nonempty.mp
    ((convexHull_nonempty_iff (𝕜 := ℝ)).mp hconvexNonempty)

/-- Every listed vertex of a finite convex polytope is an exposed point.
This is the finite-dimensional separation argument from the vertex to
the convex hull of all remaining vertices. -/
theorem vertex_isExposed {d : ℕ}
    (P : ConvexPolytope d) {v : E d}
    (hv : v ∈ P.vertices) :
    IsExposed ℝ P.toSet {v} := by
  classical
  by_cases hothers : (P.vertices.erase v).Nonempty
  · let C : Set (E d) :=
      convexHull ℝ
        ((P.vertices.erase v : Finset (E d)) : Set (E d))
    have hvExtreme : v ∈ Set.extremePoints ℝ P.toSet := by
      change
        v ∈ Set.extremePoints ℝ
          (convexHull ℝ (P.vertices : Set (E d)))
      rw [← P.vertices_eq_extremePoints]
      exact hv
    have hvNotC : v ∉ C := by
      have hvNotLarger :
          v ∉ convexHull ℝ (P.toSet \ {v}) :=
        ((convex_convexHull ℝ
          (P.vertices : Set (E d))).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff).1
            hvExtreme |>.2
      intro hvC
      apply hvNotLarger
      apply convexHull_mono ?_ hvC
      intro x hx
      have hxData := Finset.mem_erase.mp hx
      exact
        ⟨subset_convexHull ℝ
            (P.vertices : Set (E d)) hxData.2,
          by simpa using hxData.1⟩
    obtain ⟨l, u, hC, huv⟩ :=
      geometric_hahn_banach_closed_point
        (convex_convexHull ℝ
          ((P.vertices.erase v : Finset (E d)) :
            Set (E d)))
        ((P.vertices.erase v).finite_toSet.isClosed_convexHull ℝ)
        hvNotC
    have hvertices :
        (P.vertices : Set (E d)) =
          insert v
            ((P.vertices.erase v : Finset (E d)) :
              Set (E d)) := by
      ext x
      simp only [Finset.mem_coe, Finset.mem_erase,
        Set.mem_insert_iff]
      constructor
      · intro hx
        by_cases hxv : x = v
        · exact Or.inl hxv
        · exact Or.inr ⟨hxv, hx⟩
      · rintro (rfl | ⟨_, hx⟩)
        · exact hv
        · exact hx
    have hPjoin :
        P.toSet = convexJoin ℝ {v} C := by
      rw [ConvexPolytope.toSet, hvertices,
        convexHull_insert]
      exact Finset.coe_nonempty.mpr hothers
    have hvP : v ∈ P.toSet :=
      subset_convexHull ℝ (P.vertices : Set (E d)) hv
    have hle (x : E d) (hx : x ∈ P.toSet) :
        l x ≤ l v := by
      rw [hPjoin, mem_convexJoin] at hx
      rcases hx with
        ⟨y, ha, z, hz, a, b, ha0, hb0, hab, rfl⟩
      rw [Set.mem_singleton_iff] at ha
      subst y
      have hzlt : l z < l v := (hC z hz).trans huv
      simp only [map_add, map_smul, smul_eq_mul]
      calc
        a * l v + b * l z =
            (a + b) * l v - b * (l v - l z) := by
          ring
        _ = l v - b * (l v - l z) := by rw [hab, one_mul]
        _ ≤ l v :=
          sub_le_self _ (mul_nonneg hb0 (sub_nonneg.mpr hzlt.le))
    intro _hne
    refine ⟨l, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact ⟨hvP, hle⟩
    · rintro x ⟨hxP, hxmax⟩
      rw [Set.mem_singleton_iff]
      have hvlx : l v ≤ l x := hxmax v hvP
      have hxlv : l x ≤ l v := hle x hxP
      rw [hPjoin, mem_convexJoin] at hxP
      rcases hxP with
        ⟨y, ha, z, hz, a, b, ha0, hb0, hab, hxab⟩
      rw [Set.mem_singleton_iff] at ha
      subst y
      have hzlt : l z < l v := (hC z hz).trans huv
      have hb : b = 0 := by
        by_contra hbne
        have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbne)
        have hstrict :
            l (a • v + b • z) < l v := by
          simp only [map_add, map_smul, smul_eq_mul]
          calc
            a * l v + b * l z =
                (a + b) * l v - b * (l v - l z) := by
              ring
            _ = l v - b * (l v - l z) := by
              rw [hab, one_mul]
            _ < l v :=
              sub_lt_self _ (mul_pos hbpos (sub_pos.mpr hzlt))
        rw [hxab] at hstrict
        exact (not_lt_of_ge hvlx) hstrict
      have ha : a = 1 := by
        nlinarith
      simpa [hb, ha] using hxab.symm
  · have herase : P.vertices.erase v = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hothers
    have hvertices : P.vertices = {v} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hv, ?_⟩
      intro x hx
      by_contra hxv
      have : x ∈ P.vertices.erase v :=
        Finset.mem_erase.mpr ⟨hxv, hx⟩
      rw [herase] at this
      exact Finset.notMem_empty x this
    have hP : P.toSet = {v} := by
      simp [ConvexPolytope.toSet, hvertices]
    rw [hP]

/-- Every listed vertex gives a zero-dimensional face in the benchmark
face predicate. -/
theorem vertex_isFace {d : ℕ}
    (P : ConvexPolytope d) {v : E d}
    (hv : v ∈ P.vertices) :
    P.IsFace {v} :=
  ⟨vertex_isExposed P hv, Set.singleton_nonempty v⟩

end Submission.PolytopeFaces
