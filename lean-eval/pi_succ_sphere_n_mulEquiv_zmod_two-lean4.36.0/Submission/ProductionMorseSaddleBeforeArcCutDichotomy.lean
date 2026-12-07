import Submission.ProductionMorseSaddleBeforeArcMarkResidual

/-!
# An embedded arc which leaves a cyclic cut passes through both of its marks

This file proves the purely topological converse of
`ProductionMorseSaddleBeforeArcCircleCut`.

Let `P` be a once-around parametrization of a slice orbit (a circle),
`A : P.CyclicMarking 1` a two-mark marking, and `S` one of the two cyclic cuts
of `A`.  Let `gamma` be an **embedded** arc on the same orbit with

* both endpoints `gamma 0`, `gamma 1` on `S`, and
* **some** point off `S`.

Then `gamma` passes through **both** marks of `A`.

The proof is the parameter dichotomy.  Marking the orbit at the two endpoints
of `gamma` gives a second two-mark marking `B`, and
`range_eq_adjacentSubpath_or_wrap_of_embedded_arc_two` identifies `Set.range
gamma` with one of `B`'s two cuts.  Comparing the four sorted parameters shows
that *one* of `B`'s cuts is contained in `S` while the *other* contains both of
`A`'s marks; the escape hypothesis rules out the first alternative for
`gamma`.

Nothing here mentions a distance: the inputs are membership statements and the
injectivity of the arc.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

namespace SimpleClosedOrbitParam

variable {n : ℕ} {X : FramedLevelSet n} {V : TamedField X}
variable {P : SimpleClosedOrbitParam X V}

/-- Away from the identified terminal parameter the once-around curve is
injective. -/
theorem eq_of_curve_eq_of_ne_one {u v : I} (h : P.curve u = P.curve v)
    (hu : u ≠ 1) (hv : v ≠ 1) : u = v := by
  rcases P.curve_eq_cases h with h1 | ⟨-, h2⟩ | ⟨h1, -⟩
  · exact h1
  · exact absurd h2 hv
  · exact absurd h1 hu

/-- Reading a curve membership back at the level of parameters, for a
parameter set which is closed under the terminal identification. -/
theorem mem_of_curve_mem_image {u : I} (hu : u ≠ 1) {J : Set I}
    (hJ : (1 : I) ∈ J → (0 : I) ∈ J)
    (h : P.curve u ∈ P.curve '' J) : u ∈ J := by
  obtain ⟨t, htJ, hte⟩ := h
  by_cases ht1 : t = 1
  · have hcz : P.curve (0 : I) = P.curve u := by
      rw [P.curve_closed, ← ht1]; exact hte
    have hzu : (0 : I) = u :=
      P.eq_of_curve_eq_of_ne_one hcz (by
        intro hcon
        have := congrArg Subtype.val hcon
        norm_num at this) hu
    rw [← hzu]
    exact hJ (by rw [← ht1]; exact htJ)
  · have htu : t = u := P.eq_of_curve_eq_of_ne_one hte ht1 hu
    rw [← htu]
    exact htJ

end SimpleClosedOrbitParam

namespace SimpleClosedOrbitParam.CyclicMarking

variable {n : ℕ} {X : FramedLevelSet n} {V : TamedField X}
variable {P : SimpleClosedOrbitParam X V}

section TwoMark

variable (A : P.CyclicMarking 1)

/-- The parameter interval of the linear cut of a two-mark marking. -/
def adjParams : Set I := Set.Icc (A.sortedMark 0) (A.sortedMark 1)

/-- The parameter set of the wrap cut of a two-mark marking. -/
def wrapParams : Set I :=
  Set.Icc (A.sortedMark 1) (1 : I) ∪ Set.Icc (0 : I) (A.sortedMark 0)

theorem sortedMark_lt (A : P.CyclicMarking 1) :
    A.sortedMark 0 < A.sortedMark 1 :=
  A.sortedMark_strictMono (by decide)

theorem range_adjacentSubpath_eq (A : P.CyclicMarking 1) :
    Set.range (A.adjacentSubpath 0) = P.curve '' A.adjParams := by
  have hc0 : ((0 : Fin 1).castSucc) = (0 : Fin 2) := by decide
  have hc1 : ((0 : Fin 1).succ) = (1 : Fin 2) := by decide
  rw [A.range_adjacentSubpath 0, hc0, hc1]
  rfl

theorem range_wrapSubpath_eq (A : P.CyclicMarking 1) :
    Set.range A.wrapSubpath = P.curve '' A.wrapParams := by
  have hlast : (Fin.last 1) = (1 : Fin 2) := by decide
  rw [A.range_wrapSubpath, hlast]
  rfl

theorem one_mem_adjParams_imp (A : P.CyclicMarking 1) :
    (1 : I) ∈ A.adjParams → (0 : I) ∈ A.adjParams := by
  intro hmem
  exact absurd (le_antisymm unitInterval.le_one' (Set.mem_Icc.mp hmem).2)
    (A.sortedMark_ne_one 1)

theorem one_mem_wrapParams_imp (A : P.CyclicMarking 1) :
    (1 : I) ∈ A.wrapParams → (0 : I) ∈ A.wrapParams := by
  intro _
  exact Or.inr (Set.mem_Icc.mpr ⟨le_rfl, unitInterval.nonneg'⟩)

/-- Every mark of a two-mark marking is a curve value at one of the two sorted
parameters. -/
theorem exists_sortedMark_point (A : P.CyclicMarking 1) (l : Fin 2) :
    ∃ r : Fin 2, A.point l = P.curve (A.sortedMark r) := by
  refine ⟨A.sortedLabel.symm l, ?_⟩
  have hmark : A.sortedMark (A.sortedLabel.symm l) = A.mark l := by
    show A.mark (A.sortedLabel (A.sortedLabel.symm l)) = A.mark l
    rw [Equiv.apply_symm_apply]
  rw [hmark, A.curve_mark]

end TwoMark

/-! ## The parameter dichotomy of two two-mark markings -/

theorem finTwoCases : ∀ r : Fin 2, r = 0 ∨ r = 1 := by decide

theorem two_mark_dichotomy (A B : P.CyclicMarking 1)
    (hb : ∀ r : Fin 2, B.sortedMark r ∈ A.adjParams) :
    B.adjParams ⊆ A.adjParams ∧ ∀ r : Fin 2, A.sortedMark r ∈ B.wrapParams := by
  have h0 := Set.mem_Icc.mp (hb 0)
  have h1 := Set.mem_Icc.mp (hb 1)
  constructor
  · exact Set.Icc_subset_Icc h0.1 h1.2
  · intro r
    rcases finTwoCases r with rfl | rfl
    · exact Or.inr (Set.mem_Icc.mpr ⟨unitInterval.nonneg', h0.1⟩)
    · exact Or.inl (Set.mem_Icc.mpr ⟨h1.2, unitInterval.le_one'⟩)

theorem two_mark_dichotomy_wrap (A B : P.CyclicMarking 1)
    (hb : ∀ r : Fin 2, B.sortedMark r ∈ A.wrapParams) :
    (B.adjParams ⊆ A.wrapParams ∧
        ∀ r : Fin 2, A.sortedMark r ∈ B.wrapParams) ∨
      (B.wrapParams ⊆ A.wrapParams ∧
        ∀ r : Fin 2, A.sortedMark r ∈ B.adjParams) := by
  have haa : A.sortedMark 0 < A.sortedMark 1 := A.sortedMark_lt
  have hbb : B.sortedMark 0 < B.sortedMark 1 := B.sortedMark_lt
  rcases hb 0 with h0 | h0 <;> rcases hb 1 with h1 | h1
  · -- both sorted marks of `B` are in the upper piece
    have h0' := Set.mem_Icc.mp h0
    have h1' := Set.mem_Icc.mp h1
    refine Or.inl ⟨?_, ?_⟩
    · exact (Set.Icc_subset_Icc h0'.1 h1'.2).trans Set.subset_union_left
    · intro r
      rcases finTwoCases r with rfl | rfl
      · exact Or.inr (Set.mem_Icc.mpr
          ⟨unitInterval.nonneg', le_trans haa.le h0'.1⟩)
      · exact Or.inr (Set.mem_Icc.mpr ⟨unitInterval.nonneg', h0'.1⟩)
  · -- upper then lower: impossible
    exfalso
    have h0' := Set.mem_Icc.mp h0
    have h1' := Set.mem_Icc.mp h1
    exact absurd (lt_of_lt_of_le (lt_of_le_of_lt h0'.1 hbb) h1'.2)
      (not_lt.mpr haa.le)
  · -- lower then upper
    have h0' := Set.mem_Icc.mp h0
    have h1' := Set.mem_Icc.mp h1
    refine Or.inr ⟨?_, ?_⟩
    · exact Set.union_subset_union (Set.Icc_subset_Icc h1'.1 le_rfl)
        (Set.Icc_subset_Icc le_rfl h0'.2)
    · intro r
      rcases finTwoCases r with rfl | rfl
      · exact Set.mem_Icc.mpr ⟨h0'.2, le_trans haa.le h1'.1⟩
      · exact Set.mem_Icc.mpr ⟨le_trans h0'.2 haa.le, h1'.1⟩
  · -- both in the lower piece
    have h0' := Set.mem_Icc.mp h0
    have h1' := Set.mem_Icc.mp h1
    refine Or.inl ⟨?_, ?_⟩
    · exact (Set.Icc_subset_Icc h0'.1 h1'.2).trans Set.subset_union_right
    · intro r
      rcases finTwoCases r with rfl | rfl
      · exact Or.inl (Set.mem_Icc.mpr ⟨h1'.2, unitInterval.le_one'⟩)
      · exact Or.inl (Set.mem_Icc.mpr
          ⟨le_trans h1'.2 haa.le, unitInterval.le_one'⟩)

/-- **The two cuts of a two-mark marking meet only at its two marks.** -/
theorem inter_adjParams_wrapParams (B : P.CyclicMarking 1)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (h1 : x ∈ P.curve '' B.adjParams) (h2 : x ∈ P.curve '' B.wrapParams) :
    x = P.curve (B.sortedMark 0) ∨ x = P.curve (B.sortedMark 1) := by
  obtain ⟨t₁, ht₁, he₁⟩ := h1
  obtain ⟨t₂, ht₂, he₂⟩ := h2
  have ht₁' := Set.mem_Icc.mp ht₁
  have ht₁ne : t₁ ≠ 1 := by
    intro hcon
    exact absurd (le_antisymm unitInterval.le_one' (hcon ▸ ht₁'.2))
      (B.sortedMark_ne_one 1)
  by_cases ht₂one : t₂ = 1
  · have hcz : P.curve (0 : I) = P.curve t₁ := by
      rw [P.curve_closed, he₁, ← he₂, ht₂one]
    have hz : (0 : I) = t₁ :=
      P.eq_of_curve_eq_of_ne_one hcz (by
        intro hcon
        have := congrArg Subtype.val hcon
        norm_num at this) ht₁ne
    left
    rw [← he₁, ← hz]
    exact congrArg P.curve (le_antisymm unitInterval.nonneg' (hz ▸ ht₁'.1))
  · have ht : t₂ = t₁ := by
      refine P.eq_of_curve_eq_of_ne_one ?_ ht₂one ht₁ne
      rw [he₂, he₁]
    rcases ht₂ with hup | hlow
    · right
      rw [← he₁]
      exact congrArg P.curve
        (le_antisymm ht₁'.2 (ht ▸ (Set.mem_Icc.mp hup).1))
    · left
      rw [← he₁]
      exact congrArg P.curve
        (le_antisymm (ht ▸ (Set.mem_Icc.mp hlow).2) ht₁'.1)

/-! ## The cut dichotomy for an embedded arc -/

/-- **The dichotomy for an embedded arc whose endpoints lie on a cyclic
cut.**  Either the arc stays inside the cut — and then it can only meet a mark
at one of its own two endpoints — or it runs through both marks. -/
theorem range_subset_cut_or_marks_mem
    (A : P.CyclicMarking 1)
    (gamma : C(I, EuclideanSpace ℝ (Fin (n + 1))))
    (hgamma : ∀ u : I, gamma u ∈ V.orbit P.p)
    (hinj : Function.Injective gamma)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : S = Set.range (A.adjacentSubpath 0) ∨ S = Set.range A.wrapSubpath)
    (h0 : gamma 0 ∈ S) (h1 : gamma 1 ∈ S) :
    (Set.range gamma ⊆ S ∧ ∀ l : Fin 2, A.point l ∈ Set.range gamma →
        A.point l = gamma 0 ∨ A.point l = gamma 1) ∨
      (∀ l : Fin 2, A.point l ∈ Set.range gamma) := by
  classical
  have hzo : (0 : I) ≠ 1 := by
    intro hcon
    have := congrArg Subtype.val hcon
    norm_num at this
  have hne : gamma 0 ≠ gamma 1 := fun h => hzo (hinj h)
  let B : P.CyclicMarking 1 :=
    { point := ![gamma 0, gamma 1]
      point_injective := by
        intro i j hij
        have hij' : (![gamma 0, gamma 1] : Fin 2 → _) i =
            (![gamma 0, gamma 1] : Fin 2 → _) j := hij
        rcases finTwoCases i with rfl | rfl <;>
          rcases finTwoCases j with rfl | rfl
        · rfl
        · exact absurd hij' hne
        · exact absurd hij'.symm hne
        · rfl
      point_mem_orbit := by
        intro i
        rcases finTwoCases i with rfl | rfl
        · exact hgamma 0
        · exact hgamma 1 }
  have hBpoint0 : B.point 0 = gamma 0 := rfl
  have hBpoint1 : B.point 1 = gamma 1 := rfl
  have hBpointS : ∀ l : Fin 2, B.point l ∈ S := by
    intro l
    rcases finTwoCases l with rfl | rfl
    · rw [hBpoint0]; exact h0
    · rw [hBpoint1]; exact h1
  have havoid : ∀ {u : I}, u ∈ Set.Ioo (0 : I) 1 →
      ∀ l, gamma u ≠ B.point l := by
    intro u hu l hcon
    rcases finTwoCases l with rfl | rfl
    · rw [hBpoint0] at hcon
      exact absurd (hinj hcon) (ne_of_gt hu.1)
    · rw [hBpoint1] at hcon
      exact absurd (hinj hcon) (ne_of_lt hu.2)
  have hcut := B.range_eq_adjacentSubpath_or_wrap_of_embedded_arc_two gamma
    hgamma hinj 0 1 hBpoint0.symm hBpoint1.symm havoid
  rw [B.range_adjacentSubpath_eq, B.range_wrapSubpath_eq] at hcut
  -- the two sorted parameters of `B` lie in the parameter set of `S`
  have hcurveB : ∀ r : Fin 2, P.curve (B.sortedMark r) ∈ S := by
    intro r
    have h : P.curve (B.sortedMark r) = B.point (B.sortedLabel r) :=
      B.curve_mark (B.sortedLabel r)
    rw [h]
    exact hBpointS _
  -- the main dichotomy
  have hmain : (P.curve '' B.adjParams ⊆ S ∧
        ∀ r : Fin 2, A.sortedMark r ∈ B.wrapParams) ∨
      (P.curve '' B.wrapParams ⊆ S ∧
        ∀ r : Fin 2, A.sortedMark r ∈ B.adjParams) := by
    rcases hS with hSA | hSA
    · have hSA' : S = P.curve '' A.adjParams := by
        rw [hSA, A.range_adjacentSubpath_eq]
      have hb : ∀ r : Fin 2, B.sortedMark r ∈ A.adjParams := by
        intro r
        refine P.mem_of_curve_mem_image (B.sortedMark_ne_one r)
          A.one_mem_adjParams_imp ?_
        rw [← hSA']
        exact hcurveB r
      obtain ⟨hsub, hm⟩ := two_mark_dichotomy A B hb
      exact Or.inl ⟨by rw [hSA']; exact Set.image_mono hsub, hm⟩
    · have hSA' : S = P.curve '' A.wrapParams := by
        rw [hSA, A.range_wrapSubpath_eq]
      have hb : ∀ r : Fin 2, B.sortedMark r ∈ A.wrapParams := by
        intro r
        refine P.mem_of_curve_mem_image (B.sortedMark_ne_one r)
          A.one_mem_wrapParams_imp ?_
        rw [← hSA']
        exact hcurveB r
      rcases two_mark_dichotomy_wrap A B hb with ⟨hsub, hm⟩ | ⟨hsub, hm⟩
      · exact Or.inl ⟨by rw [hSA']; exact Set.image_mono hsub, hm⟩
      · exact Or.inr ⟨by rw [hSA']; exact Set.image_mono hsub, hm⟩
  have hBany : ∀ i : Fin 2, B.point i = gamma 0 ∨ B.point i = gamma 1 := by
    intro i
    rcases finTwoCases i with rfl | rfl
    · exact Or.inl hBpoint0
    · exact Or.inr hBpoint1
  have hcm : ∀ r : Fin 2, P.curve (B.sortedMark r) = B.point (B.sortedLabel r) :=
    fun r => B.curve_mark (B.sortedLabel r)
  rcases hcut with hc | hc
  · rcases hmain with ⟨hsub, hm⟩ | ⟨-, hm⟩
    · refine Or.inl ⟨by rw [hc]; exact hsub, ?_⟩
      intro l hl
      obtain ⟨r, hr⟩ := A.exists_sortedMark_point l
      have hin1 : A.point l ∈ P.curve '' B.adjParams := by rw [← hc]; exact hl
      have hin2 : A.point l ∈ P.curve '' B.wrapParams :=
        ⟨A.sortedMark r, hm r, hr.symm⟩
      rcases B.inter_adjParams_wrapParams hin1 hin2 with h | h
      · rw [h, hcm 0]; exact hBany _
      · rw [h, hcm 1]; exact hBany _
    · refine Or.inr ?_
      intro l
      obtain ⟨r, hr⟩ := A.exists_sortedMark_point l
      rw [hr, hc]
      exact ⟨A.sortedMark r, hm r, rfl⟩
  · rcases hmain with ⟨-, hm⟩ | ⟨hsub, hm⟩
    · refine Or.inr ?_
      intro l
      obtain ⟨r, hr⟩ := A.exists_sortedMark_point l
      rw [hr, hc]
      exact ⟨A.sortedMark r, hm r, rfl⟩
    · refine Or.inl ⟨by rw [hc]; exact hsub, ?_⟩
      intro l hl
      obtain ⟨r, hr⟩ := A.exists_sortedMark_point l
      have hin2 : A.point l ∈ P.curve '' B.wrapParams := by rw [← hc]; exact hl
      have hin1 : A.point l ∈ P.curve '' B.adjParams :=
        ⟨A.sortedMark r, hm r, hr.symm⟩
      rcases B.inter_adjParams_wrapParams hin1 hin2 with h | h
      · rw [h, hcm 0]; exact hBany _
      · rw [h, hcm 1]; exact hBany _

/-- **An embedded arc which leaves a cyclic cut passes through both marks.** -/
theorem marks_mem_range_of_escape
    (A : P.CyclicMarking 1)
    (gamma : C(I, EuclideanSpace ℝ (Fin (n + 1))))
    (hgamma : ∀ u : I, gamma u ∈ V.orbit P.p)
    (hinj : Function.Injective gamma)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : S = Set.range (A.adjacentSubpath 0) ∨ S = Set.range A.wrapSubpath)
    (h0 : gamma 0 ∈ S) (h1 : gamma 1 ∈ S)
    (hesc : ∃ q : I, gamma q ∉ S) :
    ∀ l : Fin 2, A.point l ∈ Set.range gamma := by
  rcases A.range_subset_cut_or_marks_mem gamma hgamma hinj hS h0 h1 with
    ⟨hsub, -⟩ | hm
  · obtain ⟨q, hq⟩ := hesc
    exact absurd (hsub ⟨q, rfl⟩) hq
  · exact hm

/-- **An embedded arc whose endpoints are interior points of a cyclic cut and
which passes through *one* mark passes through both.** -/
theorem marks_mem_range_of_one_mark
    (A : P.CyclicMarking 1)
    (gamma : C(I, EuclideanSpace ℝ (Fin (n + 1))))
    (hgamma : ∀ u : I, gamma u ∈ V.orbit P.p)
    (hinj : Function.Injective gamma)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : S = Set.range (A.adjacentSubpath 0) ∨ S = Set.range A.wrapSubpath)
    (h0 : gamma 0 ∈ S) (h1 : gamma 1 ∈ S)
    (hs0 : ∀ l : Fin 2, gamma 0 ≠ A.point l)
    (hs1 : ∀ l : Fin 2, gamma 1 ≠ A.point l)
    {l₀ : Fin 2} (hseed : A.point l₀ ∈ Set.range gamma) :
    ∀ l : Fin 2, A.point l ∈ Set.range gamma := by
  rcases A.range_subset_cut_or_marks_mem gamma hgamma hinj hS h0 h1 with
    ⟨-, hm⟩ | hm
  · rcases hm l₀ hseed with h | h
    · exact absurd h.symm (hs0 l₀)
    · exact absurd h.symm (hs1 l₀)
  · exact hm

end SimpleClosedOrbitParam.CyclicMarking

end Submission
