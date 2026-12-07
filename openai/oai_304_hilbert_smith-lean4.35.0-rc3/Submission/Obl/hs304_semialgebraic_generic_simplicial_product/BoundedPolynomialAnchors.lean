import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.IntervalPolynomialMinimizers
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.OrderedCutRefinement

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set

noncomputable section

namespace BoundedPolynomialAnchors

def Admissible (p : Polynomial ℝ) (d : ℕ) (l u t : ℝ) : Prop :=
  t = l ∨ t = u ∨ ∃ j < d, (Polynomial.derivative^[j] p).eval t = 0

theorem admissible_of_derivative {p : Polynomial ℝ} {d : ℕ} {l u t : ℝ}
    (h : Admissible p.derivative d l u t) : Admissible p (d + 1) l u t := by
  rcases h with h | h | ⟨j, hj, hroot⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨j + 1, by omega, ?_⟩)
    rw [Function.iterate_succ_apply]
    exact hroot

/-- Continuous weak cuts cover all roots in the interval; every cut is an
endpoint or a root of one of the finitely many derivatives. -/
structure Data {B : Type} [TopologicalSpace B]
    (P : B → Polynomial ℝ) (d : ℕ) (l u : C(B, ℝ)) where
  gaps : ℕ
  sections : Fin (gaps + 2) → C(B, ℝ)
  monotone : ∀ b, Monotone (fun i => sections i b)
  first : ∀ b, sections 0 b = l b
  last : ∀ b, sections (Fin.last (gaps + 1)) b = u b
  covers : ∀ b t, l b ≤ t → t ≤ u b → (P b).eval t = 0 → ∃ i, sections i b = t
  admissible : ∀ b i, Admissible (P b) d (l b) (u b) (sections i b)

theorem continuous_family_eval {B : Type} [TopologicalSpace B]
    (P : B → Polynomial ℝ) (d : ℕ) (hd : ∀ b, (P b).natDegree ≤ d)
    (hc : ∀ j, Continuous (fun b => (P b).coeff j)) :
    Continuous (fun z : B × ℝ => (P z.1).eval z.2) := by
  have heq : (fun z : B × ℝ => (P z.1).eval z.2) =
      fun z => ∑ j ∈ Finset.range (d + 1), (P z.1).coeff j * z.2 ^ j := by
    funext z
    exact Polynomial.eval_eq_sum_range' (by have := hd z.1; omega) z.2
  rw [heq]
  exact continuous_finsetSum _ (fun j _ =>
    ((hc j).comp continuous_fst).mul (continuous_snd.pow j))

/-- Every fixed-degree nonzero real polynomial family has globally continuous
weak root anchors on any prescribed moving compact interval. The base need
not be connected, Hausdorff, or compact. -/
theorem exists_data {B : Type} [TopologicalSpace B]
    (d : ℕ) (P : B → Polynomial ℝ) (hne : ∀ b, P b ≠ 0)
    (hd : ∀ b, (P b).natDegree = d)
    (hc : ∀ j, Continuous (fun b => (P b).coeff j))
    (l u : C(B, ℝ)) (hlu : ∀ b, l b ≤ u b) : Nonempty (Data P d l u) := by
  classical
  induction d generalizing P with
  | zero =>
      have hno (b : B) (t : ℝ) : (P b).eval t ≠ 0 := by
        obtain ⟨c, hpc⟩ := Polynomial.natDegree_eq_zero.mp (hd b)
        have hcne : c ≠ 0 := by
          intro hz
          exact hne b (by rw [← hpc, hz, Polynomial.C_0])
        simpa only [← hpc, Polynomial.eval_C] using hcne
      let r : Fin 2 → C(B, ℝ) := Fin.cases l (fun _ => u)
      refine ⟨{
        gaps := 0
        sections := r
        monotone := ?_
        first := ?_
        last := ?_
        covers := ?_
        admissible := ?_ }⟩
      · intro b
        apply Fin.monotone_iff_le_succ.mpr
        intro i
        fin_cases i
        exact hlu b
      · intro b
        rfl
      · intro b
        rfl
      · intro b t _ _ ht
        exact (hno b t ht).elim
      · intro b i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
  | succ d ih =>
      let P' : B → Polynomial ℝ := fun b => (P b).derivative
      have hn' (b : B) : P' b ≠ 0 :=
        Polynomial.derivative_ne_zero.mpr (by rw [hd b]; omega)
      have hd' (b : B) : (P' b).natDegree = d := by
        dsimp [P']
        rw [Polynomial.natDegree_derivative, hd b]
        omega
      have hc' (j : ℕ) : Continuous (fun b => (P' b).coeff j) := by
        simp only [P', Polynomial.coeff_derivative]
        exact (hc (j + 1)).mul continuous_const
      obtain ⟨a⟩ := ih P' hn' hd' hc'
      have hb (b : B) (i : Fin (a.gaps + 2)) :
          a.sections i b ∈ Icc (l b) (u b) := by
        constructor
        · rw [← a.first b]
          exact a.monotone b (Fin.zero_le i)
        · rw [← a.last b]
          exact a.monotone b (Fin.le_last i)
      have hderiv (j : Fin (a.gaps + 1)) (b : B) (t : ℝ)
          (hlt : a.sections j.castSucc b < t) (htu : t < a.sections j.succ b) :
          (P b).derivative.eval t ≠ 0 := by
        intro ht
        obtain ⟨i, hi⟩ := a.covers b t ((hb b j.castSucc).1.trans hlt.le)
          (htu.le.trans (hb b j.succ).2) ht
        rcases le_or_gt i j.castSucc with hij | hji
        · have hle : a.sections i b ≤ a.sections j.castSucc b := a.monotone b hij
          rw [hi] at hle
          exact (not_lt_of_ge hle) hlt
        · have hji' : j.succ ≤ i := by
            change j.val + 1 ≤ i.val
            change j.val < i.val at hji
            omega
          have hle : a.sections j.succ b ≤ a.sections i b := a.monotone b hji'
          rw [hi] at hle
          exact (not_lt_of_ge hle) htu
      have hq (j : Fin (a.gaps + 1)) :=
        IntervalPolynomialMinimizers.exists_continuous_clipped_root P
          (continuous_family_eval P (d + 1) (fun b => (hd b).le) hc)
          (a.sections j.castSucc) (a.sections j.succ)
          (fun b => a.monotone b (by change j.val ≤ j.val + 1; omega)) (hderiv j)
      choose q hq using hq
      have ha (b : B) (i : Fin (a.gaps + 2)) :
          Admissible (P b) (d + 1) (l b) (u b) (a.sections i b) :=
        admissible_of_derivative (a.admissible b i)
      have hqa (b : B) (j : Fin (a.gaps + 1)) :
          Admissible (P b) (d + 1) (l b) (u b) (q j b) := by
        rcases (hq j b).2.1 with hl | hu | hz
        · rw [hl]
          exact ha b j.castSucc
        · rw [hu]
          exact ha b j.succ
        · exact Or.inr (Or.inr ⟨0, by omega, hz⟩)
      let r := OrderedCuts.interleave a.sections q
      have hr (b : B) (i : Fin (2 * a.gaps + 3)) :
          r i b = OrderedCuts.interleave (fun j => a.sections j b) (fun j => q j b) i :=
        OrderedCuts.map_interleave (fun c : C(B, ℝ) => c b) a.sections q i
      refine ⟨{
        gaps := 2 * a.gaps + 1
        sections := r
        monotone := ?_
        first := ?_
        last := ?_
        covers := ?_
        admissible := ?_ }⟩
      · intro b i j hij
        change r i b ≤ r j b
        rw [hr, hr]
        exact OrderedCuts.interleave_monotone _ _
          (fun j => (hq j b).1.1) (fun j => (hq j b).1.2) hij
      · intro b
        change OrderedCuts.interleave a.sections q 0 b = l b
        rw [OrderedCuts.interleave_first]
        exact a.first b
      · intro b
        change OrderedCuts.interleave a.sections q (Fin.last (2 * a.gaps + 2)) b = u b
        rw [OrderedCuts.interleave_last]
        exact a.last b
      · intro b t hlt htu hz
        obtain ⟨j, hj⟩ := OrderedCuts.exists_adjacent_bounds
          (fun i => a.sections i b) (a.monotone b) t
          (by rw [a.first]; exact hlt) (by rw [a.last]; exact htu)
        refine ⟨OrderedCuts.oddIndex j, ?_⟩
        change OrderedCuts.interleave a.sections q (OrderedCuts.oddIndex j) b = t
        rw [OrderedCuts.interleave_odd]
        exact (hq j b).2.2 t hj hz
      · intro b i
        change Admissible (P b) (d + 1) (l b) (u b)
          (OrderedCuts.interleave a.sections q i b)
        unfold OrderedCuts.interleave
        split_ifs with hi
        · exact ha b _
        · exact hqa b _

end BoundedPolynomialAnchors

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
