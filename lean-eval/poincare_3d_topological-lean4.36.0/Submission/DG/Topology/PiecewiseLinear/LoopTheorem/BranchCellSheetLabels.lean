-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Covering/CyclicSections.lean, DifferentialGeometry/Topology/Covering/CyclicSheetLabels.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchSourceSections.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchCellSheetLabels.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BranchCollarSourceCharts

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Covering/CyclicSections.lean ======
section


open Set

namespace DifferentialGeometry.Topology.Covering

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem exists_continuous_section_of_finite_closed_cover
    {ι : Type*} [Finite ι] {p : X → Y} (C : ι → Set Y) (s : ι → Y → X)
    (hclosed : ∀ i, IsClosed (C i)) (hcover : ⋃ i, C i = univ)
    (hcont : ∀ i, ContinuousOn (s i) (C i)) (hsec : ∀ i, ∀ y ∈ C i, p (s i y) = y)
    (hcompat : ∀ i j, EqOn (s i) (s j) (C i ∩ C j)) :
    ∃ σ : C(Y, X), Function.RightInverse σ p := by
  classical
  have hmem : ∀ y : Y, ∃ i, y ∈ C i := by
    intro y
    exact mem_iUnion.mp (hcover.symm ▸ mem_univ y)
  choose index hindex using hmem
  let σ : Y → X := fun y => s (index y) y
  have hσ : ∀ i, EqOn σ (s i) (C i) :=
    fun i y hy => hcompat (index y) i ⟨hindex y, hy⟩
  have hσc : Continuous σ := (locallyFinite_of_finite C).continuous hcover hclosed
    (fun i => (hcont i).congr (hσ i))
  exact ⟨⟨σ, hσc⟩, fun y => hsec (index y) y (hindex y)⟩

theorem ne_at_seam_of_no_section_of_cyclic_closed_cover
    {p : X → Y} (hnosec : ¬∃ σ : C(Y, X), Function.RightInverse σ p)
    {m : ℕ} (C : ℕ → Set Y) (s : ℕ → Y → X)
    (hclosed : ∀ k ≤ m, IsClosed (C k)) (hcover : ⋃ k ≤ m, C k = univ)
    (hcont : ∀ k ≤ m, ContinuousOn (s k) (C k))
    (hsec : ∀ k ≤ m, ∀ y ∈ C k, p (s k y) = y)
    (hadj : ∀ k < m, EqOn (s k) (s (k + 1)) (C k ∩ C (k + 1)))
    (hfar : ∀ j k, j + 1 < k → k ≤ m → (j ≠ 0 ∨ k ≠ m) → Disjoint (C j) (C k))
    {b : Y} (hseam : C 0 ∩ C m ⊆ {b}) : s m b ≠ s 0 b := by
  intro heq
  have hordered : ∀ j k, j ≤ k → k ≤ m → EqOn (s j) (s k) (C j ∩ C k) := by
    intro j k hjk hkm y hy
    by_cases hjkeq : j = k
    · subst k
      rfl
    by_cases hsucc : j + 1 = k
    · subst k
      exact hadj j (by omega) hy
    by_cases hclose : j = 0 ∧ k = m
    · obtain ⟨rfl, rfl⟩ := hclose
      have hyb : y = b := hseam hy
      rw [hyb]
      exact heq.symm
    · exact (disjoint_left.mp (hfar j k (by omega) hkm (by tauto)) hy.1 hy.2).elim
  have hcover' : ⋃ k : Fin (m + 1), C k = univ := by
    ext y
    constructor
    · exact fun _ => mem_univ _
    · intro _
      obtain ⟨k, hkm, hy⟩ := mem_iUnion₂.mp (hcover.symm ▸ mem_univ y)
      exact mem_iUnion.mpr ⟨⟨k, by omega⟩, hy⟩
  apply hnosec
  refine exists_continuous_section_of_finite_closed_cover
    (fun k : Fin (m + 1) => C k) (fun k : Fin (m + 1) => s k)
    (fun k => hclosed k (by omega)) hcover' (fun k => hcont k (by omega))
    (fun k => hsec k (by omega)) ?_
  intro j k y hy
  rcases le_total j.val k.val with hjk | hkj
  · exact hordered j k hjk (by omega) hy
  · exact (hordered k j hkj (by omega) ⟨hy.2, hy.1⟩).symm

end DifferentialGeometry.Topology.Covering
end
-- ====== end DifferentialGeometry/Topology/Covering/CyclicSections.lean ======

-- ====== begin DifferentialGeometry/Topology/Covering/CyclicSheetLabels.lean ======
section


open Set

namespace DifferentialGeometry.Topology.Covering

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem exists_cyclic_two_section_labels
    {p : X → Y} (hnosec : ¬∃ σ : C(Y, X), Function.RightInverse σ p)
    {m : ℕ} (C : ℕ → Set Y) (s : ℕ → Bool → Y → X)
    (hclosed : ∀ k ≤ m, IsClosed (C k)) (hcover : ⋃ k ≤ m, C k = univ)
    (hcont : ∀ k ≤ m, ∀ b, ContinuousOn (s k b) (C k))
    (hsec : ∀ k ≤ m, ∀ b y, y ∈ C k → p (s k b y) = y)
    (hne : ∀ k ≤ m, ∀ y ∈ C k, s k false y ≠ s k true y)
    (hfib : ∀ k ≤ m, ∀ y ∈ C k, ∀ x, p x = y → x = s k false y ∨ x = s k true y)
    (q : ℕ → Y) (hq : ∀ k < m, q k ∈ C k ∩ C (k + 1))
    (hadj : ∀ k < m, C k ∩ C (k + 1) ⊆ {q k})
    (hfar : ∀ j k, j + 1 < k → k ≤ m → (j ≠ 0 ∨ k ≠ m) → Disjoint (C j) (C k))
    {z : Y} (hz : z ∈ C 0 ∩ C m) (hseam : C 0 ∩ C m ⊆ {z}) (b₀ : Bool) :
    ∃ b : ℕ → Bool, b 0 = b₀ ∧
      (∀ k < m, ∀ a : Bool,
        EqOn (s k (Bool.xor a (b k))) (s (k + 1) (Bool.xor a (b (k + 1))))
          (C k ∩ C (k + 1))) ∧
      ∀ a : Bool, s m (Bool.xor a (b m)) z = s 0 (Bool.xor (!a) (b 0)) z := by
  classical
  let b : ℕ → Bool := Nat.rec b₀ (fun k prev =>
    if s k prev (q k) = s (k + 1) false (q k) then false else true)
  have hb0 : b 0 = b₀ := rfl
  have hbnext : ∀ k < m, s k (b k) (q k) = s (k + 1) (b (k + 1)) (q k) := by
    intro k hk
    have hkp : k + 1 ≤ m := hk
    have hchoice := hfib (k + 1) hkp (q k) (hq k hk).2 (s k (b k) (q k))
      (hsec k hk.le (b k) (q k) (hq k hk).1)
    change s k (b k) (q k) = s (k + 1)
      (if s k (b k) (q k) = s (k + 1) false (q k) then false else true) (q k)
    split_ifs with h
    · exact h
    · exact hchoice.resolve_left h
  have hnot : ∀ k ≤ m, ∀ y ∈ C k, ∀ b : Bool, s k (!b) y ≠ s k b y := by
    intro k hk y hy b
    cases b
    · exact (hne k hk y hy).symm
    · exact hne k hk y hy
  have hother : ∀ j k, j ≤ m → k ≤ m → ∀ y ∈ C j ∩ C k, ∀ a b : Bool,
      s j a y = s k b y → s j (!a) y = s k (!b) y := by
    intro j k hj hk y hy a b heq
    have hf := hfib k hk y hy.2 (s j (!a) y) (hsec j hj (!a) y hy.1)
    cases b
    · rcases hf with h | h
      · exact (hnot j hj y hy.1 a (h.trans heq.symm)).elim
      · exact h
    · rcases hf with h | h
      · exact h
      · exact (hnot j hj y hy.1 a (h.trans heq.symm)).elim
  have hmatch : ∀ k < m, EqOn (s k (b k)) (s (k + 1) (b (k + 1)))
      (C k ∩ C (k + 1)) := by
    intro k hk y hy
    have hyq : y = q k := hadj k hk hy
    rw [hyq]
    exact hbnext k hk
  have hclosedne : s m (b m) z ≠ s 0 (b 0) z :=
    ne_at_seam_of_no_section_of_cyclic_closed_cover hnosec C (fun k => s k (b k))
      hclosed hcover (fun k hk => hcont k hk (b k))
      (fun k hk y hy => hsec k hk (b k) y hy) hmatch hfar hseam
  have hclose : s m (b m) z = s 0 (!(b 0)) z := by
    have hf := hfib 0 (Nat.zero_le m) z hz.1 (s m (b m) z)
      (hsec m le_rfl (b m) z hz.2)
    cases hb : b 0
    · simp only [hb, Bool.not_false] at hclosedne ⊢
      exact hf.resolve_left hclosedne
    · simp only [hb, Bool.not_true] at hclosedne ⊢
      exact hf.resolve_right hclosedne
  refine ⟨b, hb0, ?_, ?_⟩
  · intro k hk a y hy
    cases a
    · simpa only [Bool.false_xor] using hmatch k hk hy
    · simpa only [Bool.true_xor] using
        hother k (k + 1) hk.le hk y hy (b k) (b (k + 1)) (hmatch k hk hy)
  · intro a
    cases a
    · simpa only [Bool.false_xor, Bool.not_false, Bool.true_xor] using hclose
    · have h := hother m 0 le_rfl (Nat.zero_le m) z ⟨hz.2, hz.1⟩
        (b m) (!(b 0)) hclose
      simpa only [Bool.true_xor, Bool.not_true, Bool.false_xor, Bool.not_not] using h

end DifferentialGeometry.Topology.Covering
end
-- ====== end DifferentialGeometry/Topology/Covering/CyclicSheetLabels.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchSourceSections.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}
  {E : Type*} [TopologicalSpace E] [T2Space E]

open Classical in
theorem exists_branch_sections_of_compact_source_sheets
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    {ι : M → E} (hιc : Continuous ι) (hι : Function.Injective ι)
    {J : Set (EuclideanSpace ℝ (Fin 2))} (hJ : hD.branchPreimage c = J)
    (a₀ : hD.branchPreimage c) {I : Type*}
    (A : I → Bool → Set (EuclideanSpace ℝ (Fin 2))) (W : I → Set E)
    (hAc : ∀ i b, IsCompact (A i b)) (hAdom : ∀ i b, A i b ⊆ D.domain)
    (hAi : ∀ i b, InjOn D (A i b)) (hAA : ∀ i, Disjoint (A i false) (A i true))
    (hpre : ∀ i, ∀ x ∈ D.domain, ι (D x) ∈ W i → x ∈ A i false ∪ A i true)
    (hcore : ∀ i b, ∀ y ∈ hD.singularSet.branchCarrier c,
      ι y ∈ W i → y ∈ D '' (A i b ∩ J)) :
    ∃ s : I → Bool → (hD.singularSet.branchComplex c).space → hD.branchPreimage c,
      (∀ i b, ContinuousOn (s i b)
        {y | ι ((hD.singularSet.branchPieceIn c).map y) ∈ W i}) ∧
      (∀ i b (y : (hD.singularSet.branchComplex c).space),
      ι ((hD.singularSet.branchPieceIn c).map y) ∈ W i →
        ((s i b y : hD.branchPreimage c) : EuclideanSpace ℝ (Fin 2)) ∈ A i b ∧
          hD.branchProjection c (s i b y) = y) ∧
      (∀ i (y : (hD.singularSet.branchComplex c).space),
      ι ((hD.singularSet.branchPieceIn c).map y) ∈ W i →
        s i false y ≠ s i true y) ∧
      ∀ i (y : (hD.singularSet.branchComplex c).space),
        ι ((hD.singularSet.branchPieceIn c).map y) ∈ W i →
        ∀ x : hD.branchPreimage c, hD.branchProjection c x = y →
          x = s i false y ∨ x = s i true y := by
  let P := hD.singularSet.branchPieceIn c
  let f := ι ∘ D
  let F : (hD.singularSet.branchComplex c).space → E := fun y => ι (P.map y)
  have hFc : Continuous F := hιc.comp P.continuousOn.domRestrict
  have hfi : ∀ i b, InjOn f (A i b) := fun i b x hx y hy hxy => hAi i b hx hy (hι hxy)
  have hf : ∀ i b, ContinuousOn f (A i b) :=
    fun i b => hιc.comp_continuousOn (D.continuousOn.mono (hAdom i b))
  have hsurj : ∀ i b y, F y ∈ W i → F y ∈ f '' A i b := by
    intro i b y hy
    obtain ⟨x, hx, hxy⟩ := hcore i b (P.map y) (P.bijOn.mapsTo y.2) hy
    exact ⟨x, hx.1, congrArg ι hxy⟩
  have hinvmem : ∀ i b y, F y ∈ W i → Function.invFunOn f (A i b) (F y) ∈ hD.branchPreimage c := by
    intro i b y hy
    obtain ⟨x, hx, hxy⟩ := hcore i b (P.map y) (P.bijOn.mapsTo y.2) hy
    have hinv : Function.invFunOn f (A i b) (F y) = x := by
      have heq : f x = F y := congrArg ι hxy
      rw [← heq]
      exact (hfi i b).leftInvOn_invFunOn hx.1
    rw [hinv, hJ]
    exact hx.2
  let s : I → Bool → (hD.singularSet.branchComplex c).space → hD.branchPreimage c :=
    fun i b y => if hy : F y ∈ W i then
      ⟨Function.invFunOn f (A i b) (F y), hinvmem i b y hy⟩ else a₀
  have hsval : ∀ i b y, F y ∈ W i →
      (s i b y : EuclideanSpace ℝ (Fin 2)) = Function.invFunOn f (A i b) (F y) :=
    fun i b y hy => by simp only [s, dite_eq_left hy]
  have hsA : ∀ i b y, F y ∈ W i → (s i b y : EuclideanSpace ℝ (Fin 2)) ∈ A i b := by
    intro i b y hy
    rw [hsval i b y hy]
    exact Function.invFunOn_mem (hsurj i b y hy)
  have hsD : ∀ i b y, F y ∈ W i → D (s i b y : EuclideanSpace ℝ (Fin 2)) = P.map y := by
    intro i b y hy
    apply hι
    rw [hsval i b y hy]
    exact Function.invFunOn_eq (hsurj i b y hy)
  have hpD : ∀ x : hD.branchPreimage c,
      P.map (hD.branchProjection c x) = D (x : EuclideanSpace ℝ (Fin 2)) :=
    fun x => hD.branchPieceIn_map_branchCoordinate c x.2
  have hssec : ∀ i b y, F y ∈ W i → hD.branchProjection c (s i b y) = y := by
    intro i b y hy
    apply Subtype.ext
    exact P.bijOn.injOn (hD.branchProjection c (s i b y)).2 y.2
      ((hpD _).trans (hsD i b y hy))
  refine ⟨s, ?_, fun i b y hy => ⟨hsA i b y hy, hssec i b y hy⟩, ?_, ?_⟩
  · intro i b
    have hinvc : ContinuousOn (Function.invFunOn f (A i b)) (f '' A i b) :=
      continuousOn_invFunOn_of_isCompact_of_forall_eq (hAc i b) (hf i b) (Subset.refl _)
        (fun x hx y hy hxy _ => hfi i b hx hy hxy)
    have hvalc : ContinuousOn (fun y => (s i b y : EuclideanSpace ℝ (Fin 2)))
        {y | F y ∈ W i} :=
      (hinvc.comp hFc.continuousOn (fun y hy => hsurj i b y hy)).congr
        (fun y hy => hsval i b y hy)
    exact continuousOn_iff_continuous_domRestrict.mpr (hvalc.domRestrict.subtype_mk _)
  · intro i y hy heq
    exact disjoint_left.mp (hAA i) (hsA i false y hy)
      (congrArg Subtype.val heq ▸ hsA i true y hy)
  · intro i y hy x hxy
    have hDx : D (x : EuclideanSpace ℝ (Fin 2)) = P.map y := by
      rw [← hpD x, hxy]
    have hFx : f (x : EuclideanSpace ℝ (Fin 2)) = F y := congrArg ι hDx
    have hxW : ι (D x) ∈ W i := by
      change f (x : EuclideanSpace ℝ (Fin 2)) ∈ W i
      rw [hFx]
      exact hy
    rcases hpre i x x.2.1 hxW with hx | hx
    · exact Or.inl (Subtype.ext (hAi i false hx (hsA i false y hy)
        (hDx.trans (hsD i false y hy).symm)))
    · exact Or.inr (Subtype.ext (hAi i true hx (hsA i true y hy)
        (hDx.trans (hsD i true y hy).symm)))

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchSourceSections.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchCellSheetLabels.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] {D : SingularTwoCell M} {BdM B : Set M}
  {E : Type*} [TopologicalSpace E] [T2Space E]

open Classical in
theorem exists_source_sheet_labels_on_cyclic_cells
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    {ι : M → E} (hιc : Continuous ι) (hι : Function.Injective ι)
    {J : Set (EuclideanSpace ℝ (Fin 2))} (hJ : IsPLSphere 1 J)
    (hpreJ : hD.branchPreimage c = J) (a₀ : hD.branchPreimage c)
    {m : ℕ} (H : ℕ → Set E) (A : ℕ → Bool → Set (EuclideanSpace ℝ (Fin 2)))
    (hH : ∀ k ≤ m, IsClosed (H k))
    (hcover : ι '' hD.singularSet.branchCarrier c ⊆ ⋃ k ≤ m, H k)
    (hAc : ∀ k b, IsCompact (A k b)) (hAdom : ∀ k b, A k b ⊆ D.domain)
    (hAi : ∀ k b, InjOn D (A k b)) (hAA : ∀ k, Disjoint (A k false) (A k true))
    (hpre : ∀ k, ∀ x ∈ D.domain, ι (D x) ∈ H k → x ∈ A k false ∪ A k true)
    (hcore : ∀ k b, ∀ y ∈ hD.singularSet.branchCarrier c,
      ι y ∈ H k → y ∈ D '' (A k b ∩ J))
    (y : ℕ → E) (hy : ∀ k < m, y k ∈ ι '' hD.singularSet.branchCarrier c)
    (hadj : ∀ k < m,
      (ι '' hD.singularSet.branchCarrier c) ∩ (H k ∩ H (k + 1)) = {y k})
    {z : E} (hz : z ∈ ι '' hD.singularSet.branchCarrier c)
    (hseam : (ι '' hD.singularSet.branchCarrier c) ∩ (H 0 ∩ H m) = {z})
    (hfar : ∀ j k, j + 1 < k → k ≤ m → (j ≠ 0 ∨ k ≠ m) → Disjoint (H j) (H k))
    (b₀ : Bool) :
    ∃ b : ℕ → Bool, b 0 = b₀ ∧
      (∀ k < m, ∀ u : Bool, ∃ a ∈ J,
        a ∈ A k (Bool.xor u (b k)) ∧ a ∈ A (k + 1) (Bool.xor u (b (k + 1))) ∧
          ι (D a) = y k) ∧
      ∀ u : Bool, ∃ a ∈ J,
        a ∈ A m (Bool.xor u (b m)) ∧ a ∈ A 0 (Bool.xor (!u) (b 0)) ∧ ι (D a) = z := by
  let P := hD.singularSet.branchPieceIn c
  let F : P.complex.space → E := fun x => ι (P.map x)
  have hFc : Continuous F := hιc.comp P.continuousOn.domRestrict
  have hFi : Function.Injective F := fun x y h =>
    Subtype.ext (P.bijOn.injOn x.2 y.2 (hι h))
  have hFG : ∀ x, F x ∈ ι '' hD.singularSet.branchCarrier c :=
    fun x => ⟨P.map x, P.bijOn.mapsTo x.2, rfl⟩
  have hsurj : ∀ x ∈ ι '' hD.singularSet.branchCarrier c, ∃ q, F q = x := by
    rintro x ⟨v, hv, rfl⟩
    obtain ⟨q, hq, hqv⟩ := P.bijOn.surjOn hv
    exact ⟨⟨q, hq⟩, congrArg ι hqv⟩
  obtain ⟨z', hz'⟩ := hsurj z hz
  have hqexist : ∀ k : ℕ, ∃ q : P.complex.space, k < m → F q = y k := by
    intro k
    by_cases hk : k < m
    · obtain ⟨q, hq⟩ := hsurj (y k) (hy k hk)
      exact ⟨q, fun _ => hq⟩
    · exact ⟨z', fun h => (hk h).elim⟩
  choose q hq using hqexist
  let Ck : ℕ → Set P.complex.space := fun k => F ⁻¹' H k
  obtain ⟨s, hsc, hss, hsne, hsfib⟩ :=
    hD.exists_branch_sections_of_compact_source_sheets hιc hι hpreJ a₀ A H hAc hAdom
      hAi hAA hpre hcore
  have hCcover : ⋃ k ≤ m, Ck k = univ := by
    ext x
    constructor
    · exact fun _ => mem_univ _
    · intro _
      obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp (hcover (hFG x))
      exact mem_iUnion₂.mpr ⟨k, hk, hx⟩
  have hqmem : ∀ k < m, q k ∈ Ck k ∩ Ck (k + 1) := by
    intro k hk
    have h := (hadj k hk).symm.subset (mem_singleton (y k))
    change F (q k) ∈ H k ∩ H (k + 1)
    rw [hq k hk]
    exact h.2
  have hcadj : ∀ k < m, Ck k ∩ Ck (k + 1) ⊆ {q k} := by
    intro k hk x hx
    apply hFi
    exact (hadj k hk).subset ⟨hFG x, hx⟩ |>.trans (hq k hk).symm
  have hcz : z' ∈ Ck 0 ∩ Ck m := by
    change F z' ∈ H 0 ∩ H m
    rw [hz']
    exact (hseam.symm.subset (mem_singleton z)).2
  have hcseam : Ck 0 ∩ Ck m ⊆ {z'} := by
    intro x hx
    apply hFi
    exact (hseam.subset ⟨hFG x, hx⟩).trans hz'.symm
  have hcfar : ∀ j k, j + 1 < k → k ≤ m → (j ≠ 0 ∨ k ≠ m) →
      Disjoint (Ck j) (Ck k) :=
    fun j k hjk hk hjm => disjoint_left.mpr fun x hxj hxk =>
      disjoint_left.mp (hfar j k hjk hk hjm) hxj hxk
  obtain ⟨b, hb0, hb, hbc⟩ := Covering.exists_cyclic_two_section_labels
    (hD.not_exists_rightInverse_branchProjection_of_isPLSphere_one c hJ hpreJ) Ck s
    (fun k hk => (hH k hk).preimage hFc) hCcover
    (fun k _ u => hsc k u) (fun k _ u x hx => (hss k u x hx).2)
    (fun k _ x hx => hsne k x hx) (fun k _ x hx => hsfib k x hx)
    q hqmem hcadj hcfar hcz hcseam b₀
  have hpD : ∀ x : hD.branchPreimage c, P.map (hD.branchProjection c x) = D x :=
    fun x => hD.branchPieceIn_map_branchCoordinate c x.2
  refine ⟨b, hb0, ?_, ?_⟩
  · intro k hk u
    let a := s k (Bool.xor u (b k)) (q k)
    have haJ : (a : EuclideanSpace ℝ (Fin 2)) ∈ J := hpreJ ▸ a.2
    have hae := hb k hk u (hqmem k hk)
    refine ⟨a, haJ, (hss k _ _ (hqmem k hk).1).1, ?_, ?_⟩
    · rw [show a = s (k + 1) (Bool.xor u (b (k + 1))) (q k) from hae]
      exact (hss (k + 1) _ _ (hqmem k hk).2).1
    · rw [← hpD a, (hss k _ _ (hqmem k hk).1).2]
      exact hq k hk
  · intro u
    let a := s m (Bool.xor u (b m)) z'
    have haJ : (a : EuclideanSpace ℝ (Fin 2)) ∈ J := hpreJ ▸ a.2
    refine ⟨a, haJ, (hss m _ _ hcz.2).1, ?_, ?_⟩
    · rw [show a = s 0 (Bool.xor (!u) (b 0)) z' from hbc u]
      exact (hss 0 _ _ hcz.1).1
    · rw [← hpD a, (hss m _ _ hcz.2).2]
      exact hz'

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchCellSheetLabels.lean ======
