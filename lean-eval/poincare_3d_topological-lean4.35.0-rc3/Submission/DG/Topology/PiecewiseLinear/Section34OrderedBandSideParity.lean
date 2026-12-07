-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularSideParity.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34OrderedBandSideParity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Submission.DG.Topology.PiecewiseLinear.Section34AlternatingPathMatchings
import Submission.DG.Topology.PiecewiseLinear.Section34OrderedBandAlternation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularSideParity.lean ======
section


namespace Bool

theorem alternating_eq_ite_mod_two {n : ℕ} {s : ℕ → Bool}
    (hstep : ∀ i, i + 1 < n → s (i + 1) = !s i) {i : ℕ} (hi : i < n) :
    s i = if i % 2 = 0 then s 0 else !s 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [hstep i hi, ih (by omega)]
    by_cases h : i % 2 = 0
    · have hnext : (i + 1) % 2 ≠ 0 := by omega
      simp [h, hnext]
    · have hnext : (i + 1) % 2 = 0 := by omega
      simp [h, hnext]

theorem alternating_eq_iff_mod_two_eq {n : ℕ} {s : ℕ → Bool}
    (hstep : ∀ i, i + 1 < n → s (i + 1) = !s i) {i j : ℕ}
    (hi : i < n) (hj : j < n) : s i = s j ↔ i % 2 = j % 2 := by
  rw [alternating_eq_ite_mod_two hstep hi, alternating_eq_ite_mod_two hstep hj]
  by_cases hpar : i % 2 = j % 2
  · simp only [hpar]
  have hcases : (i % 2 = 0 ∧ j % 2 ≠ 0) ∨ (i % 2 ≠ 0 ∧ j % 2 = 0) := by omega
  rcases hcases with ⟨hi₀, hj₀⟩ | ⟨hi₀, hj₀⟩
  · rw [ite_eq_left hi₀, ite_eq_right hj₀]
    exact iff_of_false (not_ne_self (s 0)).symm hpar
  · rw [ite_eq_right hi₀, ite_eq_left hj₀]
    exact iff_of_false (not_ne_self (s 0)) hpar

end Bool

namespace Fin

theorem alternatingNeighbor_lower_index {n : ℕ} (c : Fin 2) (i : Fin n)
    (hi : alternatingNeighbor c i ≠ i) :
    min i.val (alternatingNeighbor c i).val < n - 1 ∧
      min i.val (alternatingNeighbor c i).val % 2 = c.val := by
  have hj := (alternatingNeighbor c i).isLt
  have h := (alternatingNeighbor_eq_and_ne_iff c i (alternatingNeighbor c i)).mp
    ⟨rfl, hi.symm⟩
  rcases h with ⟨hpar, hsucc⟩ | ⟨hpar, hsucc⟩
  · rw [min_eq_left (by omega)]
    exact ⟨by omega, hpar⟩
  · rw [min_eq_right (by omega)]
    exact ⟨by omega, hpar⟩

theorem alternatingNeighbor_sides_eq {n : ℕ} {s : ℕ → Bool}
    (hstep : ∀ i, i + 1 < n - 1 → s (i + 1) = !s i)
    (c : Fin 2) (i j : Fin n) (hi : alternatingNeighbor c i ≠ i)
    (hj : alternatingNeighbor c j ≠ j) :
    s (min i.val (alternatingNeighbor c i).val) =
      s (min j.val (alternatingNeighbor c j).val) := by
  have hi' := alternatingNeighbor_lower_index c i hi
  have hj' := alternatingNeighbor_lower_index c j hj
  exact (Bool.alternating_eq_iff_mod_two_eq hstep hi'.1 hj'.1).mpr (hi'.2.trans hj'.2.symm)

end Fin

namespace Set

theorem same_side_of_local_alternation {X : Type*} {A B : Set X} {O : ℕ → Set X}
    {n : ℕ} (hdis : Disjoint A B) (hne : ∀ i, i < n → (O i).Nonempty)
    (hside : ∀ i, i < n → O i ⊆ A ∨ O i ⊆ B)
    (hstep : ∀ i, i + 1 < n →
      (O i ⊆ A ∧ O (i + 1) ⊆ B) ∨ (O i ⊆ B ∧ O (i + 1) ⊆ A))
    {i j : ℕ} (hi : i < n) (hj : j < n) (hpar : i % 2 = j % 2) :
    (O i ⊆ A ∧ O j ⊆ A) ∨ (O i ⊆ B ∧ O j ⊆ B) := by
  classical
  let s (k : ℕ) : Bool := decide (O k ⊆ A)
  have hnot (k : ℕ) (hk : k < n) (hkB : O k ⊆ B) : ¬ O k ⊆ A := by
    intro hkA
    obtain ⟨x, hx⟩ := hne k hk
    exact disjoint_left.mp hdis (hkA hx) (hkB hx)
  have hnext (k : ℕ) (hk : k + 1 < n) : s (k + 1) = !s k := by
    rcases hstep k hk with ⟨hkA, hkB⟩ | ⟨hkB, hkA⟩
    · simp [s, hkA, hnot (k + 1) hk hkB]
    · simp [s, hkA, hnot k (by omega) hkB]
  have heq := (Bool.alternating_eq_iff_mod_two_eq hnext hi hj).mpr hpar
  by_cases hiA : O i ⊆ A
  · have hjA : O j ⊆ A := by
      have hs : s j = true := heq.symm.trans (by simp [s, hiA])
      simpa [s] using hs
    exact Or.inl ⟨hiA, hjA⟩
  · have hjA : ¬ O j ⊆ A := by
      have hs : s j = false := heq.symm.trans (by simp [s, hiA])
      simpa [s] using hs
    exact Or.inr ⟨(hside i hi).resolve_left hiA, (hside j hj).resolve_left hjA⟩

theorem same_side_alternatingNeighbor {X : Type*} {A B : Set X} {O : ℕ → Set X}
    {n : ℕ} (hdis : Disjoint A B) (hne : ∀ i, i < n - 1 → (O i).Nonempty)
    (hside : ∀ i, i < n - 1 → O i ⊆ A ∨ O i ⊆ B)
    (hstep : ∀ i, i + 1 < n - 1 →
      (O i ⊆ A ∧ O (i + 1) ⊆ B) ∨ (O i ⊆ B ∧ O (i + 1) ⊆ A))
    (c : Fin 2) (i j : Fin n) (hi : Fin.alternatingNeighbor c i ≠ i)
    (hj : Fin.alternatingNeighbor c j ≠ j) :
    (O (min i.val (Fin.alternatingNeighbor c i).val) ⊆ A ∧
        O (min j.val (Fin.alternatingNeighbor c j).val) ⊆ A) ∨
      (O (min i.val (Fin.alternatingNeighbor c i).val) ⊆ B ∧
        O (min j.val (Fin.alternatingNeighbor c j).val) ⊆ B) := by
  have hi' := Fin.alternatingNeighbor_lower_index c i hi
  have hj' := Fin.alternatingNeighbor_lower_index c j hj
  exact same_side_of_local_alternation hdis hne hside hstep hi'.1 hj'.1
    (hi'.2.trans hj'.2.symm)

end Set
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularSideParity.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34OrderedBandSideParity.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem lateral_open_subset_one_side {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsClosed A) {f : (Fin 3 → ℝ) × ℝ → X}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hdis : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) (frontier A)) :
    f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior A ∨
      f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Aᶜ := by
  have hconn := ((isConnected_stdSimplexBoundary 0).prod
    (isConnected_Ioo (zero_lt_one : (0 : ℝ) < 1))).image f
    (hf.mono (prod_mono_right Ioo_subset_Icc_self))
  apply hconn.isPreconnected.subset_or_subset isOpen_interior hA.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset)
  intro x hx
  by_cases hxi : x ∈ interior A
  · exact Or.inl hxi
  · exact Or.inr fun hxA => disjoint_left.mp hdis hx ⟨subset_closure hxA, hxi⟩

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem section34_ordered_band_sides_eq_of_parity
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {σ : Fin (cnt e) → Fin (cnt e)} (hσ : Function.Injective σ)
    {D₀ D₁ : Fin (cnt e) → Set M₂}
    (hcap : ∀ r, IsPLCellOn 2 (D₀ r) (Pg e (σ r)) ∧
      IsPLCellOn 2 (D₁ r) (Pg e (σ r)) ∧
      D₀ r ∪ D₁ r = G (ends e).2 '' CpBd (ends e).2 ∧
      D₀ r ∩ D₁ r = Pg e (σ r))
    (hmono : Monotone D₀) (hanti : Antitone D₁)
    (hdis : ∀ r s, r < s → Disjoint (D₀ r) (D₁ s))
    {f : ℕ → (Fin 3 → ℝ) × ℝ → M₂}
    (hbands : ∀ r (hr : r + 1 < cnt e),
      ContinuousOn (f r) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      InjOn (f r) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      f r '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
        D₁ ⟨r, by omega⟩ ∩ D₀ ⟨r + 1, hr⟩ ∧
      f r '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e (σ ⟨r, by omega⟩) ∧
      f r '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e (σ ⟨r + 1, hr⟩) ∧
      f r '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ G (ends e).2 '' Bb e ∧
      Disjoint (f r '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1))
        (G (ends e).1 '' CpBd (ends e).1))
    {i j : ℕ} (hi : i + 1 < cnt e) (hj : j + 1 < cnt e)
    (hpar : i % 2 = j % 2) :
    (f i '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
        interior (G (ends e).1 '' Cp (ends e).1) ∧
      f j '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
        interior (G (ends e).1 '' Cp (ends e).1)) ∨
    (f i '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
        (G (ends e).1 '' Cp (ends e).1)ᶜ ∧
      f j '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
        (G (ends e).1 '' Cp (ends e).1)ᶜ) := by
  obtain ⟨-, -, -, -, hCp, -⟩ := id hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hGp, -⟩ := id hpack
  have hcell := (hCp (ends e).1).image (hGp (ends e).1)
  apply Set.same_side_of_local_alternation (n := cnt e - 1)
    (disjoint_compl_right.mono_left interior_subset) ?_ ?_ ?_ (by omega) (by omega) hpar
  · intro r _
    exact ((isConnected_stdSimplexBoundary 0).nonempty.prod
      (nonempty_Ioo.mpr (zero_lt_one : (0 : ℝ) < 1))).image (f r)
  · intro r hr
    obtain ⟨hf, -, -, -, -, -, hempty⟩ := hbands r (by omega)
    exact lateral_open_subset_one_side hcell.isCompact.isClosed hf
      (hcell.boundary_eq_frontier ▸ hempty)
  · intro r hr
    obtain ⟨hf, hfi, himagef, hfzero, hfone, hfB, hfempty⟩ := hbands r (by omega)
    obtain ⟨hg, hgi, himageg, hgzero, hgone, hgB, hgempty⟩ := hbands (r + 1) (by omega)
    exact section34_opposite_ordered_band_sides hprep hpack e hσ hcap hmono hanti hdis
      (i := ⟨r, by omega⟩) (j := ⟨r + 1, by omega⟩) (k := ⟨r + 1 + 1, by omega⟩)
      (by exact_mod_cast Nat.lt_succ_self r) (by exact_mod_cast Nat.lt_succ_self (r + 1))
      hf hfi hg hgi himagef himageg hfzero hfone hgzero hgone (union_subset hfB hgB)
      hfempty hgempty

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34OrderedBandSideParity.lean ======
