-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CircleSubfamily.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CylindricalBigonCancellation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SquareCylindricalCancellation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SquareCrosscutCancellation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CurveInclusion
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BranchDeletion
import Submission.DG.Topology.PiecewiseLinear.Section34BigonSideDisk
import Submission.DG.Topology.PiecewiseLinear.Section34SurfaceBigonSlide
import Submission.DG.Topology.PiecewiseLinear.Section34CylindricalFibers
import Submission.DG.Topology.PiecewiseLinear.FourSpokeSquareWitness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CircleSubfamily.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_embedding_of_isPLSphere_one_subfamily {ι κ : Type*} [Finite ι]
    {J : ι → Set E} {C : κ → Set E} (hJ : ∀ i, IsPLSphere 1 (J i))
    (hC : ∀ k, IsPLSphere 1 (C k)) (hJdis : Pairwise fun i j => Disjoint (J i) (J j))
    (hCdis : Pairwise fun i j => Disjoint (C i) (C j))
    (hsub : ∀ k, C k ⊆ ⋃ i, J i) : ∃ a : κ ↪ ι, ∀ k, C k = J (a k) := by
  have hex (k : κ) : ∃ i, C k = J i := by
    obtain ⟨i, hi⟩ := subset_of_isPreconnected_of_iUnion_isClosed
      (fun i => (hJ i).isPolyhedron.isClosed) hJdis (hC k).isConnected.isPreconnected
      (hC k).nonempty (hsub k)
    exact ⟨i, eq_of_subset_of_isPLSphere_one (hC k) (hJ i) hi⟩
  choose a ha using hex
  refine ⟨⟨a, ?_⟩, ha⟩
  intro k l hkl
  by_contra hne
  obtain ⟨x, hx⟩ := (hC k).nonempty
  have heq : C k = C l := (ha k).trans ((congrArg J hkl).trans (ha l).symm)
  exact disjoint_left.mp (hCdis hne) hx (heq ▸ hx)

theorem exists_strict_circle_subfamily_after_local_pair_cancellation
    {ι : Type*} [Finite ι] {J : ι → Set E} {C : Fin 3 → Set E} {S K : Set E}
    (hJ : ∀ i, IsPLSphere 1 (J i)) (hC : ∀ k, IsPLSphere 1 (C k))
    (hJdis : Pairwise fun i j => Disjoint (J i) (J j))
    (hCdis : Pairwise fun i j => Disjoint (C i) (C j))
    (htrace : (⋃ i, J i) ∩ S = ⋃ k, C k) (hKS : K ⊆ S) (hKC : Disjoint K (C 2)) :
    ∃ I : Set ι, I.Nonempty ∧ Nat.card I < Nat.card ι ∧
      (((⋃ i, J i) \ S) ∪ C 2) = ⋃ i : I, J i.1 ∧
      ∀ i : I, Disjoint K (J i.1) := by
  have hCsub (k : Fin 3) : C k ⊆ ⋃ i, J i :=
    (subset_iUnion C k).trans (htrace.symm.subset.trans inter_subset_left)
  obtain ⟨a, ha⟩ := exists_embedding_of_isPLSphere_one_subfamily hJ hC hJdis hCdis hCsub
  let I : Set ι := {i | i ≠ a 0 ∧ i ≠ a 1}
  have h2 : a 2 ∈ I := ⟨fun h => by simpa using a.injective h,
    fun h => by simpa using a.injective h⟩
  have h0 : a 0 ∉ I := fun h => h.1 rfl
  have hcard : Nat.card I < Nat.card ι := Set.ncard_lt_card
    (fun h => h0 (h ▸ mem_univ (a 0)))
  have hindex {i : ι} {k : Fin 3} {x : E} (hx : x ∈ J i) (hxc : x ∈ C k) : i = a k := by
    by_contra hne
    exact disjoint_left.mp (hJdis hne) hx ((ha k).subset hxc)
  have hretained {i : I} {x : E} (hx : x ∈ J i.1) (hxS : x ∈ S) : x ∈ C 2 := by
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (htrace.subset ⟨mem_iUnion.mpr ⟨i.1, hx⟩, hxS⟩)
    have hi := hindex hx hxk
    fin_cases k
    · exact (i.2.1 hi).elim
    · exact (i.2.2 hi).elim
    · exact hxk
  refine ⟨I, ⟨a 2, h2⟩, hcard, Subset.antisymm ?_ ?_, ?_⟩
  · rintro x (⟨hx, hxS⟩ | hx)
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      have hi : i ∈ I := by
        constructor
        · intro hi
          have hxC : x ∈ C 0 := (ha 0).symm ▸ (hi ▸ hxi)
          exact hxS (htrace.superset (mem_iUnion.mpr ⟨0, hxC⟩)).2
        · intro hi
          have hxC : x ∈ C 1 := (ha 1).symm ▸ (hi ▸ hxi)
          exact hxS (htrace.superset (mem_iUnion.mpr ⟨1, hxC⟩)).2
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
    · exact mem_iUnion.mpr ⟨⟨a 2, h2⟩, (ha 2).subset hx⟩
  · intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    by_cases hxS : x ∈ S
    · exact Or.inr (hretained hxi hxS)
    · exact Or.inl ⟨mem_iUnion.mpr ⟨i.1, hxi⟩, hxS⟩
  · intro i
    exact disjoint_left.mpr fun x hxK hxi =>
      disjoint_left.mp hKC hxK (hretained hxi (hKS hxK))


theorem exists_strict_circle_subfamily_after_deleting_region
    {ι κ : Type*} [Finite ι] [Nonempty κ] {J : ι → Set E} {C : κ → Set E} {S : Set E}
    (hJ : ∀ i, IsPLSphere 1 (J i)) (hC : ∀ k, IsPLSphere 1 (C k))
    (hJdis : Pairwise fun i j => Disjoint (J i) (J j))
    (hCdis : Pairwise fun i j => Disjoint (C i) (C j))
    (htrace : (⋃ i, J i) ∩ S = ⋃ k, C k) :
    ∃ I : Set ι, Nat.card I < Nat.card ι ∧
      ((⋃ i, J i) \ S) = ⋃ i : I, J i.1 ∧ ∀ i : I, Disjoint S (J i.1) := by
  have hCsub (k : κ) : C k ⊆ ⋃ i, J i :=
    (subset_iUnion C k).trans (htrace.symm.subset.trans inter_subset_left)
  obtain ⟨a, ha⟩ := exists_embedding_of_isPLSphere_one_subfamily hJ hC hJdis hCdis hCsub
  let I : Set ι := (range a)ᶜ
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have hcard : Nat.card I < Nat.card ι := Set.ncard_lt_card (by
    intro h
    have hm : a k₀ ∈ I := h ▸ mem_univ (a k₀)
    exact hm ⟨k₀, rfl⟩)
  have hkeep (i : I) : Disjoint S (J i.1) := by
    refine disjoint_left.mpr ?_
    intro x hxS hxJ
    obtain ⟨k, hxC⟩ := mem_iUnion.mp (htrace.subset ⟨mem_iUnion.mpr ⟨i.1, hxJ⟩, hxS⟩)
    have hne : i.1 ≠ a k := fun h => i.2 ⟨k, h.symm⟩
    exact disjoint_left.mp (hJdis hne) hxJ ((ha k).subset hxC)
  refine ⟨I, hcard, Subset.antisymm ?_ ?_, hkeep⟩
  · rintro x ⟨hx, hxS⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    have hi : i ∈ I := by
      rintro ⟨k, rfl⟩
      have hxC := (ha k).symm.subset hxi
      exact hxS (htrace.superset (mem_iUnion.mpr ⟨k, hxC⟩)).2
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  · intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact ⟨mem_iUnion.mpr ⟨i.1, hxi⟩, disjoint_right.mp (hkeep i) hxi⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CircleSubfamily.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CylindricalBigonCancellation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_cylindrical_cancellation_of_two_crossing_crosscuts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {N J L : Set (EuclideanSpace ℝ (Fin 2))} (hN : IsPLBall 2 N)
    {γ δ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) J) (hJN : J ⊆ N)
    (hJends : J ∩ frontier N = {γ 0, γ 1})
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) L) (hLN : L ⊆ N)
    (hLends : L ∩ frontier N = {δ 0, δ 1})
    (t : Fin 2 → ℝ) (h₀ : 0 < t 0) (h₀₁ : t 0 < t 1) (h₁ : t 1 < 1)
    (htrace : J ∩ L = {γ (t 0), γ (t 1)})
    (e : Fin 2 → OpenPartialHomeomorph (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2)))
    (ε : Fin 2 → ℝ) (hε : ∀ i, 0 < ε i)
    (hsource : ∀ i, Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i) ⊆ (e i).source)
    (hcenter : ∀ i, e i (0, 0) = γ (t i))
    (hcurve : ∀ i, ∀ p ∈ Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i),
      e i p ∈ L ↔ p.2 = 0)
    (haxis : ∀ i, ∀ s ∈ Ioo (-ε i) (ε i), e i (0, s) ∈ J)
    {f : EuclideanSpace ℝ (Fin 2) × ℝ → E} {S X Y : Set E}
    (hf : IsCylindricalDiagram f N S) (hends : ∀ x ∈ N, f (x, 0) = f (x, 1))
    (hfront : frontier S ⊆ f '' (frontier N ×ˢ Icc (0 : ℝ) 1))
    (hX : X ∩ S = f '' (J ×ˢ Icc (0 : ℝ) 1))
    (hY : Y ∩ S = f '' (L ×ˢ Icc (0 : ℝ) 1)) :
    ∃ H : E ≃ₜ E, IsPLHomeomorphOn H univ univ ∧ EqOn H id Sᶜ ∧
      H '' X ∩ Y = (X ∩ Y) \ S ∧
      ∃ (A J' : Set (EuclideanSpace ℝ (Fin 2))) (γ' : ℝ → EuclideanSpace ℝ (Fin 2)),
        IsPLBall 2 A ∧ A ⊆ N ∧ A ∩ (L ∪ frontier N) ⊆ frontier A ∧
        IsPLHomeomorphOn γ' (Icc 0 1) J' ∧ J' ⊆ A ∧
        γ' 0 = γ 0 ∧ γ' 1 = γ 1 ∧ Disjoint J' L ∧
        H '' (X ∩ S) = f '' (J' ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨A, hA, hAN, hside, hA₀, hA₁, h₀L, h₁L⟩ :=
    exists_bigon_side_disk_of_two_crossing_charts hN hγ hJN hJends hδ hLN hLends
      t h₀ h₀₁ h₁ htrace e ε hε hsource hcenter hcurve haxis
  obtain ⟨r, hr⟩ := hA
  obtain ⟨J', γ', hγ', hJ'A, hγ'₀, hγ'₁, hJ'ends⟩ :=
    hr.exists_crosscut_between_boundary_points
      (hr.image_stdSimplexBoundary.symm ▸ hA₀)
      (hr.image_stdSimplexBoundary.symm ▸ hA₁)
      (fun h => zero_ne_one (hγ.bijOn.injOn (by norm_num) (by norm_num) h))
  rw [hr.image_stdSimplexBoundary] at hJ'ends
  have hJ'N : J' ⊆ N := hJ'A.trans hAN
  have hJ'front : J' ∩ frontier N = {γ' 0, γ' 1} := by
    rw [hγ'₀, hγ'₁]
    apply Subset.antisymm
    · intro x hx
      exact hJ'ends.subset ⟨hx.1, hside ⟨hJ'A hx.1, Or.inr hx.2⟩⟩
    · rintro x (rfl | rfl)
      · exact ⟨(hJ'ends.symm.subset (by simp)).1, (hJends.symm.subset (by simp)).2⟩
      · exact ⟨(hJ'ends.symm.subset (by simp)).1, (hJends.symm.subset (by simp)).2⟩
  have hdis : Disjoint J' L := by
    refine disjoint_left.mpr fun x hx hxL => ?_
    rcases hJ'ends.subset ⟨hx, hside ⟨hJ'A hx, Or.inl hxL⟩⟩ with hx | hx
    · exact h₀L (hx ▸ hxL)
    · exact h₁L (hx ▸ hxL)
  obtain ⟨n, hn⟩ := hN
  obtain ⟨H, hH, hoff, hpatch, hnew⟩ := hf.exists_supported_crosscut_replacement hends hn
    hn.image_stdSimplexBoundary hfront hγ hJN hJends hγ' hJ'N hJ'front
    hγ'₀.symm hγ'₁.symm
  have hlocal : Disjoint (H '' (X ∩ S)) (Y ∩ S) := by
    rw [hX, hY, disjoint_iff_inter_eq_empty, inter_comm]
    rw [hnew L hLN, disjoint_iff_inter_eq_empty.mp hdis.symm, empty_prod, image_empty]
  refine ⟨H, hH, hoff, ?_, A, J', γ', ⟨r, hr⟩, hAN, hside,
    hγ', hJ'A, hγ'₀, hγ'₁, hdis, by simpa only [hX] using hpatch⟩
  ext y
  constructor
  · rintro ⟨⟨x, hx, hxy⟩, hyY⟩
    by_cases hyS : y ∈ S
    · have hxS : x ∈ S := by
        by_contra hxS
        have heq : x = y := (hoff hxS).symm.trans hxy
        exact hxS (heq.symm ▸ hyS)
      exact False.elim (disjoint_left.mp hlocal ⟨x, ⟨hx, hxS⟩, hxy⟩ ⟨hyY, hyS⟩)
    · have hxy' : x = y := H.injective (hxy.trans (hoff hyS).symm)
      exact ⟨⟨hxy' ▸ hx, hyY⟩, hyS⟩
  · rintro ⟨⟨hyX, hyY⟩, hyS⟩
    exact ⟨⟨y, hyX, hoff hyS⟩, hyY⟩

theorem exists_strict_cylindrical_cancellation_of_two_crossing_crosscuts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {N J L : Set (EuclideanSpace ℝ (Fin 2))} (hN : IsPLBall 2 N)
    {γ δ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) J) (hJN : J ⊆ N)
    (hJends : J ∩ frontier N = {γ 0, γ 1})
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) L) (hLN : L ⊆ N)
    (hLends : L ∩ frontier N = {δ 0, δ 1})
    (t : Fin 2 → ℝ) (h₀ : 0 < t 0) (h₀₁ : t 0 < t 1) (h₁ : t 1 < 1)
    (htrace : J ∩ L = {γ (t 0), γ (t 1)})
    (e : Fin 2 → OpenPartialHomeomorph (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2)))
    (ε : Fin 2 → ℝ) (hε : ∀ i, 0 < ε i)
    (hsource : ∀ i, Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i) ⊆ (e i).source)
    (hcenter : ∀ i, e i (0, 0) = γ (t i))
    (hcurve : ∀ i, ∀ p ∈ Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i),
      e i p ∈ L ↔ p.2 = 0)
    (haxis : ∀ i, ∀ s ∈ Ioo (-ε i) (ε i), e i (0, s) ∈ J)
    {f : EuclideanSpace ℝ (Fin 2) × ℝ → E} {S X Y : Set E}
    (hf : IsCylindricalDiagram f N S) (hends : ∀ x ∈ N, f (x, 0) = f (x, 1))
    (hfront : frontier S ⊆ f '' (frontier N ×ˢ Icc (0 : ℝ) 1))
    (hX : X ∩ S = f '' (J ×ˢ Icc (0 : ℝ) 1))
    (hY : Y ∩ S = f '' (L ×ˢ Icc (0 : ℝ) 1))
    {ι : Type*} [Finite ι] {Γ : ι → Set E} (hΓ : ∀ i, IsPLSphere 1 (Γ i))
    (hΓdis : Pairwise fun i j => Disjoint (Γ i) (Γ j)) (hfull : X ∩ Y = ⋃ i, Γ i) :
    ∃ (I : Set ι) (H : E ≃ₜ E), Nat.card I < Nat.card ι ∧
      IsPLHomeomorphOn H univ univ ∧ EqOn H id Sᶜ ∧
      (∀ i : I, Disjoint S (Γ i.1)) ∧
      (∀ i : I, ∀ x ∈ Γ i.1, H =ᶠ[𝓝 x] id) ∧ H '' X ∩ Y = ⋃ i : I, Γ i.1 := by
  obtain ⟨H, hH, hoff, hcancel, -⟩ := exists_cylindrical_cancellation_of_two_crossing_crosscuts
    hN hγ hJN hJends hδ hLN hLends t h₀ h₀₁ h₁ htrace e ε hε hsource hcenter hcurve haxis
    hf hends hfront hX hY
  have ht (k : Fin 2) : t k ∈ Icc (0 : ℝ) 1 := by
    fin_cases k
    · exact ⟨h₀.le, (h₀₁.trans h₁).le⟩
    · exact ⟨(h₀.trans h₀₁).le, h₁.le⟩
  have hpt (k : Fin 2) : γ (t k) ∈ N := hJN (hγ.bijOn.mapsTo (ht k))
  let C : Fin 2 → Set E := fun k => f '' ({γ (t k)} ×ˢ Icc (0 : ℝ) 1)
  have hC (k) : IsPLSphere 1 (C k) := hf.isPLSphere_fiber hends (hpt k)
  have hneq : γ (t 0) ≠ γ (t 1) :=
    fun h => h₀₁.ne (hγ.bijOn.injOn (ht 0) (ht 1) h)
  have hCdis : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hf.disjoint_fibers hends (hpt 0) (hpt 1) hneq
    · exact hf.disjoint_fibers hends (hpt 1) (hpt 0) hneq.symm
    · exact (hij rfl).elim
  have hlocal : (⋃ i, Γ i) ∩ S = ⋃ k, C k := by
    calc
      (⋃ i, Γ i) ∩ S = (X ∩ S) ∩ (Y ∩ S) := by
        rw [← hfull]
        ext x
        simp only [mem_inter_iff]
        tauto
      _ = f '' ((J ∩ L) ×ˢ Icc (0 : ℝ) 1) := by
        rw [hX, hY, hf.inter_images_base_regions hends hJN hLN]
      _ = ⋃ k, C k := by
        rw [htrace, ← singleton_union, union_prod, image_union]
        change C 0 ∪ C 1 = ⋃ k, C k
        ext x
        simp only [mem_union, mem_iUnion]
        constructor
        · rintro (hx | hx)
          · exact ⟨0, hx⟩
          · exact ⟨1, hx⟩
        · rintro ⟨k, hk⟩
          fin_cases k
          · exact Or.inl hk
          · exact Or.inr hk
  obtain ⟨I, hcard, hI, hkeep⟩ :=
    exists_strict_circle_subfamily_after_deleting_region hΓ hC hΓdis hCdis hlocal
  have hSc : IsClosed S := by
    rw [← hf.image_eq]
    exact ((hN.isPolyhedron.isCompact.prod isCompact_Icc).image_of_continuousOn
      hf.isPiecewiseAffineOn.continuousOn).isClosed
  refine ⟨I, H, hcard, hH, hoff, hkeep, ?_, by rwa [hfull, hI] at hcancel⟩
  intro i x hx
  filter_upwards [hSc.isOpen_compl.mem_nhds (disjoint_right.mp (hkeep i) hx)] with y hy
  exact hoff hy

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CylindricalBigonCancellation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SquareCylindricalCancellation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_strict_square_cylindrical_cancellation_of_two_crossing_crosscuts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {N J L : Set (ℝ × ℝ)} (hN : IsPLBall 2 N) {γ δ : ℝ → ℝ × ℝ}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) J) (hJN : J ⊆ N)
    (hJends : J ∩ frontier N = {γ 0, γ 1})
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) L) (hLN : L ⊆ N)
    (hLends : L ∩ frontier N = {δ 0, δ 1})
    (t : Fin 2 → ℝ) (h₀ : 0 < t 0) (h₀₁ : t 0 < t 1) (h₁ : t 1 < 1)
    (htrace : J ∩ L = {γ (t 0), γ (t 1)})
    (e : Fin 2 → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (ε : Fin 2 → ℝ) (hε : ∀ i, 0 < ε i)
    (hsource : ∀ i, Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i) ⊆ (e i).source)
    (hcenter : ∀ i, e i (0, 0) = γ (t i))
    (hcurve : ∀ i, ∀ p ∈ Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i),
      e i p ∈ L ↔ p.2 = 0)
    (haxis : ∀ i, ∀ s ∈ Ioo (-ε i) (ε i), e i (0, s) ∈ J)
    {f : (ℝ × ℝ) × ℝ → E} {S X Y : Set E}
    (hf : IsCylindricalDiagram f N S) (hends : ∀ x ∈ N, f (x, 0) = f (x, 1))
    (hfront : frontier S ⊆ f '' (frontier N ×ˢ Icc (0 : ℝ) 1))
    (hX : X ∩ S = f '' (J ×ˢ Icc (0 : ℝ) 1))
    (hY : Y ∩ S = f '' (L ×ˢ Icc (0 : ℝ) 1))
    {ι : Type*} [Finite ι] {Γ : ι → Set E} (hΓ : ∀ i, IsPLSphere 1 (Γ i))
    (hΓdis : Pairwise fun i j => Disjoint (Γ i) (Γ j)) (hfull : X ∩ Y = ⋃ i, Γ i) :
    ∃ (I : Set ι) (H : E ≃ₜ E), Nat.card I < Nat.card ι ∧
      IsPLHomeomorphOn H univ univ ∧ EqOn H id Sᶜ ∧
      (∀ i : I, Disjoint S (Γ i.1)) ∧
      (∀ i : I, ∀ x ∈ Γ i.1, H =ᶠ[𝓝 x] id) ∧ H '' X ∩ Y = ⋃ i : I, Γ i.1 := by
  let ℓ := fourSpokePlaneEquiv
  have hℓN : IsPLHomeomorphOn ℓ N (ℓ '' N) :=
    isPLHomeomorphOn_fourSpokePlaneEquiv hN.isPolyhedron
  have hℓJ : IsPLHomeomorphOn ℓ J (ℓ '' J) :=
    isPLHomeomorphOn_fourSpokePlaneEquiv
      ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hγ).isPolyhedron
  have hℓL : IsPLHomeomorphOn ℓ L (ℓ '' L) :=
    isPLHomeomorphOn_fourSpokePlaneEquiv
      ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hδ).isPolyhedron
  have hℓinv : IsPLHomeomorphOn ℓ.symm (ℓ '' N) N := by
    apply hℓN.symm.congr
    intro x hx
    have hh := congrArg ℓ.symm (hℓN.bijOn.invOn_invFunOn.2 hx)
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh.symm
  let f' := f ∘ Prod.map ℓ.symm id
  have hf' : IsCylindricalDiagram f' (ℓ '' N) S := hf.precomp_base_equivalence hℓinv
  have hends' (x) (hx : x ∈ ℓ '' N) : f' (x, 0) = f' (x, 1) := by
    obtain ⟨p, hp, rfl⟩ := hx
    simpa only [f', Function.comp_apply, Prod.map_apply, id_eq,
      ContinuousLinearEquiv.symm_apply_apply] using hends p hp
  have hregion (B : Set (ℝ × ℝ)) :
      f' '' ((ℓ '' B) ×ˢ Icc (0 : ℝ) 1) = f '' (B ×ˢ Icc (0 : ℝ) 1) := by
    rw [show f' = f ∘ Prod.map ℓ.symm id from rfl, image_comp,
      prodMap_image_prod, image_id, ℓ.symm_image_image]
  have hℓfront : ℓ '' frontier N = frontier (ℓ '' N) :=
    ℓ.toHomeomorph.image_frontier N
  have hfront' : frontier S ⊆ f' '' (frontier (ℓ '' N) ×ˢ Icc (0 : ℝ) 1) := by
    rw [← hℓfront, hregion]
    exact hfront
  have hJends' : (ℓ '' J) ∩ frontier (ℓ '' N) = {(ℓ ∘ γ) 0, (ℓ ∘ γ) 1} := by
    rw [← hℓfront, ← image_inter ℓ.injective, hJends, image_pair]
    rfl
  have hLends' : (ℓ '' L) ∩ frontier (ℓ '' N) = {(ℓ ∘ δ) 0, (ℓ ∘ δ) 1} := by
    rw [← hℓfront, ← image_inter ℓ.injective, hLends, image_pair]
    rfl
  have htrace' : (ℓ '' J) ∩ (ℓ '' L) = {(ℓ ∘ γ) (t 0), (ℓ ∘ γ) (t 1)} := by
    rw [← image_inter ℓ.injective, htrace, image_pair]
    rfl
  let e' := fun i => (e i).transHomeomorph ℓ.toHomeomorph
  apply exists_strict_cylindrical_cancellation_of_two_crossing_crosscuts
    (hN.of_isPLHomeomorphOn hℓN) (hγ.trans hℓJ) (image_mono hJN) hJends'
    (hδ.trans hℓL) (image_mono hLN) hLends' t h₀ h₀₁ h₁ htrace' e' ε hε
    (fun i => hsource i) (fun i => congrArg ℓ (hcenter i))
    (fun i p hp => ?_) (fun i s hs => ?_) hf' hends' hfront'
    (hX.trans (hregion J).symm) (hY.trans (hregion L).symm) hΓ hΓdis hfull
  · change ℓ (e i p) ∈ ℓ '' L ↔ p.2 = 0
    rw [ℓ.injective.mem_set_image]
    exact hcurve i p hp
  · exact mem_image_of_mem ℓ (haxis i s hs)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SquareCylindricalCancellation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SquareCrosscutCancellation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem ordered_parameters {E : Type*} [TopologicalSpace E] {N J : Set E}
    {γ : ℝ → E} (hγ : SurjOn γ (Icc 0 1) J)
    (hends : {γ 0, γ 1} ⊆ frontier N) (p : Fin 2 → E)
    (hpJ : ∀ i, p i ∈ J) (hpN : ∀ i, p i ∈ interior N) (hpne : p 0 ≠ p 1) :
    ∃ (σ : Fin 2 ≃ Fin 2) (t : Fin 2 → ℝ),
      0 < t 0 ∧ t 0 < t 1 ∧ t 1 < 1 ∧
      (∀ i, γ (t i) = p (σ i)) ∧ ({γ (t 0), γ (t 1)} : Set E) = {p 0, p 1} := by
  classical
  have hex (i : Fin 2) : ∃ s ∈ Ioo (0 : ℝ) 1, γ s = p i := by
    obtain ⟨s, hs, hsp⟩ := hγ (hpJ i)
    have hs0 : s ≠ 0 := by
      intro h
      apply Set.disjoint_left.mp disjoint_interior_frontier (hpN i)
      rw [← hsp, h]
      exact hends (by simp)
    have hs1 : s ≠ 1 := by
      intro h
      apply Set.disjoint_left.mp disjoint_interior_frontier (hpN i)
      rw [← hsp, h]
      exact hends (by simp)
    exact ⟨s, ⟨lt_of_le_of_ne hs.1 hs0.symm, lt_of_le_of_ne hs.2 hs1⟩, hsp⟩
  choose s hs hsp using hex
  have hne : s 0 ≠ s 1 := fun h => hpne ((hsp 0).symm.trans ((congrArg γ h).trans (hsp 1)))
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨Equiv.refl _, s, (hs 0).1, hlt, (hs 1).2, hsp, by rw [hsp 0, hsp 1]⟩
  · refine ⟨Equiv.swap 0 1, s ∘ Equiv.swap 0 1, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using (hs 1).1
    · simpa using hlt
    · simpa using (hs 0).2
    · intro i
      exact hsp _
    · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, hsp]
      exact pair_comm _ _

theorem exists_strict_square_cylindrical_cancellation_of_two_interior_crossings
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {N J L : Set (ℝ × ℝ)} (hN : IsPLBall 2 N) {γ δ : ℝ → ℝ × ℝ}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) J) (hJN : J ⊆ N)
    (hJends : J ∩ frontier N = {γ 0, γ 1})
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) L) (hLN : L ⊆ N)
    (hLends : L ∩ frontier N = {δ 0, δ 1})
    (p : Fin 2 → ℝ × ℝ) (hpN : ∀ i, p i ∈ interior N) (hpne : p 0 ≠ p 1)
    (htrace : J ∩ L = {p 0, p 1})
    (e : Fin 2 → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (ε : Fin 2 → ℝ) (hε : ∀ i, 0 < ε i)
    (hsource : ∀ i, Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i) ⊆ (e i).source)
    (hcenter : ∀ i, e i (0, 0) = p i)
    (hcurve : ∀ i, ∀ z ∈ Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i),
      e i z ∈ L ↔ z.2 = 0)
    (haxis : ∀ i, ∀ s ∈ Ioo (-ε i) (ε i), e i (0, s) ∈ J)
    {f : (ℝ × ℝ) × ℝ → E} {S X Y : Set E}
    (hf : IsCylindricalDiagram f N S) (hends : ∀ x ∈ N, f (x, 0) = f (x, 1))
    (hfront : frontier S ⊆ f '' (frontier N ×ˢ Icc (0 : ℝ) 1))
    (hX : X ∩ S = f '' (J ×ˢ Icc (0 : ℝ) 1))
    (hY : Y ∩ S = f '' (L ×ˢ Icc (0 : ℝ) 1))
    {ι : Type*} [Finite ι] {Γ : ι → Set E} (hΓ : ∀ i, IsPLSphere 1 (Γ i))
    (hΓdis : Pairwise fun i j => Disjoint (Γ i) (Γ j)) (hfull : X ∩ Y = ⋃ i, Γ i) :
    ∃ (I : Set ι) (H : E ≃ₜ E), Nat.card I < Nat.card ι ∧
      IsPLHomeomorphOn H univ univ ∧ EqOn H id Sᶜ ∧
      (∀ i : I, Disjoint S (Γ i.1)) ∧
      (∀ i : I, ∀ x ∈ Γ i.1, H =ᶠ[𝓝 x] id) ∧ H '' X ∩ Y = ⋃ i : I, Γ i.1 := by
  have hpJ (i : Fin 2) : p i ∈ J := by
    have h : p i ∈ ({p 0, p 1} : Set (ℝ × ℝ)) := by fin_cases i <;> simp
    rw [← htrace] at h
    exact h.1
  have hend : {γ 0, γ 1} ⊆ frontier N := by
    rw [← hJends]
    exact inter_subset_right
  obtain ⟨σ, t, ht0, htt, ht1, hmatch, hpair⟩ :=
    ordered_parameters hγ.bijOn.surjOn hend p hpJ hpN hpne
  exact exists_strict_square_cylindrical_cancellation_of_two_crossing_crosscuts
    hN hγ hJN hJends hδ hLN hLends t ht0 htt ht1 (htrace.trans hpair.symm)
    (e ∘ σ) (ε ∘ σ) (fun i => hε (σ i)) (fun i => hsource (σ i))
    (fun i => (hcenter (σ i)).trans (hmatch i).symm)
    (fun i => hcurve (σ i)) (fun i => haxis (σ i))
    hf hends hfront hX hY hΓ hΓdis hfull

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SquareCrosscutCancellation.lean ======
