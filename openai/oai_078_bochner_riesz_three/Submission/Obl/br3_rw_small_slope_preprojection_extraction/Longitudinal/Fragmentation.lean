/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/Fragmentation.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_critical_sparse_of_kt.Finite
import Submission.Obl.br3_isotropic_grid_projections.Counting
import Submission.Obl.br3_heavy_transverse_projection_grid.FiberCore

/-!
# Uniform populations under bounded changes of cells

Original cell populations are equal. Both cell systems fragment into at
most `K` cells of the other system. Removing small new cells retains half
the source mass, and every surviving new cell has population at least
`μ/(2K)`. Thus the number of surviving new cells and their population have
only fixed losses, independent of the original population `μ`.
-/

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- Bounded fragmentation preserves both the number of occupied cells
and a lower population in each retained cell, up to constant factors. -/
theorem heavy_cells_of_bounded_fragmentation {X A B : Type*}
    [DecidableEq A] [DecidableEq B]
    (T : Finset X) (old : X → A) (new : X → B) (K μ : ℕ)
    (hK : 0 < K) (hμ : 0 < μ)
    (huniform : ∀ a ∈ T.image old, (T.filter (fun x => old x = a)).card = μ)
    (hforward : ∀ a, ((T.filter (fun x => old x = a)).image new).card ≤ K)
    (hreverse : ∀ b, ((T.filter (fun x => new x = b)).image old).card ≤ K) :
    ∃ C : Finset B, C ⊆ T.image new ∧
      ((T.image old).card : ℝ) ≤ 2 * K * C.card ∧
      ∀ b ∈ C, (μ : ℝ) ≤ 2 * K * (T.filter (fun x => new x = b)).card := by
  classical
  have hKreal : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hμreal : (0 : ℝ) < μ := Nat.cast_pos.mpr hμ
  have hcard := Submission.Obl.br3_critical_sparse_of_kt.image_card_mul T old μ huniform
  have hcard' : (T.card : ℝ) = (T.image old).card * (μ : ℝ) := by exact_mod_cast hcard
  have hnew : ((T.image new).card : ℝ) ≤ (K : ℝ) * (T.image old).card :=
    Submission.Obl.br3_isotropic_grid_projections.image_card_le_of_fibers T new old
      (fun a => by exact_mod_cast hforward a)
  let t : ℝ := μ / (2 * K)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hbudget : t * (T.image new).card ≤ (T.card : ℝ) / 2 := by
    calc
      t * (T.image new).card ≤ t * ((K : ℝ) * (T.image old).card) :=
        mul_le_mul_of_nonneg_left hnew ht
      _ = (T.card : ℝ) / 2 := by
        rw [hcard']
        dsimp [t]
        field_simp
  obtain ⟨U, hUT, hUsize, hUheavy⟩ :=
    Submission.Obl.br3_heavy_transverse_projection_grid.exists_dense_fiber_refinement
      (I := Fin 1) (Y := fun _ => B) T (fun _ => new) (fun _ => t) (fun _ => ht)
  have hUsize' : (T.card : ℝ) - t * (T.image new).card ≤ U.card := by
    simpa only [Fin.sum_univ_one] using hUsize
  have hhalf : (T.card : ℝ) ≤ 2 * U.card := by linarith
  have hcap (b : B) : ((T.filter (fun x => new x = b)).card : ℝ) ≤ (K : ℝ) * μ := by
    have hcount := Submission.Obl.br3_critical_sparse_of_kt.card_filter_le_image_mul
      T old (fun x => new x = b) μ (fun a ha => (huniform a ha).le)
    have hcount' : ((T.filter (fun x => new x = b)).card : ℝ) ≤
        (((T.filter (fun x => new x = b)).image old).card : ℝ) * μ := by
      exact_mod_cast hcount
    exact hcount'.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hreverse b) hμreal.le)
  have hUcap (b : B) : ((U.filter (fun x => new x = b)).card : ℝ) ≤ (K : ℝ) * μ := by
    refine le_trans ?_ (hcap b)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hUT)
  have hUcount := Submission.Obl.br3_isotropic_grid_projections.card_le_of_fibers U new hUcap
  refine ⟨U.image new, Finset.image_subset_image hUT, ?_, ?_⟩
  · have hmass : ((T.image old).card : ℝ) * μ ≤
        (2 * K * (U.image new).card) * μ := by
      nlinarith [hcard', hhalf, hUcount]
    exact le_of_mul_le_mul_right hmass hμreal
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    have hlow : t ≤ ((U.filter (fun y => new y = new x)).card : ℝ) :=
      hUheavy 0 x hx
    have hlow' : t ≤ ((T.filter (fun y => new y = new x)).card : ℝ) := by
      refine hlow.trans ?_
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hUT)
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mp hlow' |>.trans_eq (mul_comm _ _)

/-- Select one of finitely many colors while retaining a controlled
fraction of a finite cell set. The color may depend on the source fiber. -/
theorem colored_cell_subset {B : Type*} [DecidableEq B] {q : ℕ}
    (_hq : 0 < q) (C : Finset B) (hC : C.Nonempty) (color : B → Fin q) :
    ∃ (D : Finset B) (c : Fin q), D ⊆ C ∧ D.Nonempty ∧
      C.card ≤ q * D.card ∧ ∀ b ∈ D, color b = c := by
  classical
  obtain ⟨b, hb, hsize⟩ := Submission.Obl.br3_rw_regularize.large_fiber C color hC
  have himage : (C.image color).card ≤ q := by
    have hh := Finset.card_le_univ (s := C.image color)
    simpa only [Fintype.card_fin] using hh
  refine ⟨C.filter (fun x => color x = color b), color b, Finset.filter_subset _ _,
    ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩,
    hsize.trans (Nat.mul_le_mul_right _ himage), ?_⟩
  intro x hx
  exact (Finset.mem_filter.mp hx).2

/-- Equalize the number of retained new cells in every source fiber,
select one color in each fiber, and retain a common lower cell population.
The product of the two new populations controls the original one. -/
theorem equal_degree_heavy_cells {I X A B : Type*}
    [DecidableEq A] [DecidableEq B] (P : Finset I) (T : I → Finset X)
    (old : X → A) (new : X → B) (K μ n q : ℕ)
    (hK : 0 < K) (hμ : 0 < μ) (hn : 0 < n) (hq : 0 < q)
    (color : B → Fin q)
    (hdegree : ∀ x ∈ P, ((T x).image old).card = n)
    (huniform : ∀ x ∈ P, ∀ a ∈ (T x).image old,
      ((T x).filter (fun l => old l = a)).card = μ)
    (hforward : ∀ x ∈ P, ∀ a,
      (((T x).filter (fun l => old l = a)).image new).card ≤ K)
    (hreverse : ∀ x ∈ P, ∀ b,
      (((T x).filter (fun l => new l = b)).image old).card ≤ K) :
    ∃ n' μ' : ℕ, 0 < n' ∧ 0 < μ' ∧
      (n : ℝ) * μ ≤ (4 * (K : ℝ) ^ 2 * q) * (n' : ℝ) * μ' ∧
      ∀ x ∈ P, ∃ (S : Finset B) (c : Fin q),
        S ⊆ (T x).image new ∧ S.card = n' ∧
        ∀ b ∈ S, color b = c ∧ μ' ≤ ((T x).filter (fun l => new l = b)).card := by
  classical
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hμr : (0 : ℝ) < μ := Nat.cast_pos.mpr hμ
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let n' : ℕ := ⌈(n : ℝ) / (2 * K * q)⌉₊
  let μ' : ℕ := ⌈(μ : ℝ) / (2 * K)⌉₊
  have hn' : (n : ℝ) / (2 * K * q) ≤ n' := Nat.le_ceil _
  have hμ' : (μ : ℝ) / (2 * K) ≤ μ' := Nat.le_ceil _
  have hn'pos : 0 < n' := by
    have hh : (0 : ℝ) < n' := (by positivity : (0 : ℝ) < n / (2 * K * q)).trans_le hn'
    exact_mod_cast hh
  have hμ'pos : 0 < μ' := by
    have hh : (0 : ℝ) < μ' := (by positivity : (0 : ℝ) < μ / (2 * K)).trans_le hμ'
    exact_mod_cast hh
  have hnmul : (n : ℝ) ≤ 2 * K * q * n' :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K * q)).mp hn' |>.trans_eq (mul_comm _ _)
  have hμmul : (μ : ℝ) ≤ 2 * K * μ' :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mp hμ' |>.trans_eq (mul_comm _ _)
  refine ⟨n', μ', hn'pos, hμ'pos, ?_, ?_⟩
  · calc
      (n : ℝ) * μ ≤ (2 * K * q * n') * (2 * K * μ') :=
        mul_le_mul hnmul hμmul hμr.le (by positivity)
      _ = (4 * (K : ℝ) ^ 2 * q) * n' * μ' := by ring
  intro x hx
  obtain ⟨C, hCT, hCsize, hCheavy⟩ := heavy_cells_of_bounded_fragmentation
    (T x) old new K μ hK hμ (huniform x hx) (hforward x hx) (hreverse x hx)
  rw [hdegree x hx] at hCsize
  have hC : C.Nonempty := by
    by_contra hh
    have he := Finset.not_nonempty_iff_eq_empty.mp hh
    simp only [he, Finset.card_empty, Nat.cast_zero, mul_zero] at hCsize
    linarith
  obtain ⟨D, c, hDC, hD, hDsize, hDcolor⟩ := colored_cell_subset hq C hC color
  have hDsize' : (C.card : ℝ) ≤ (q : ℝ) * D.card := by exact_mod_cast hDsize
  have hnbound : (n : ℝ) / (2 * K * q) ≤ D.card := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K * q)).mpr
    nlinarith
  have hnD : n' ≤ D.card := Nat.ceil_le.mpr hnbound
  obtain ⟨S, hSD, hScard⟩ := Finset.exists_subset_card_eq hnD
  refine ⟨S, c, hSD.trans (hDC.trans hCT), hScard, ?_⟩
  intro b hb
  refine ⟨hDcolor b (hSD hb), Nat.ceil_le.mpr ?_⟩
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mpr
  nlinarith [hCheavy b (hDC (hSD hb))]

/-- Distinct heavy labels have disjoint source fibers. -/
theorem heavy_labels_card_le {X B : Type*} [DecidableEq B]
    (T : Finset X) (f : X → B) (C : Finset B) (μ : ℝ)
    (hheavy : ∀ b ∈ C, μ ≤ ((T.filter (fun x => f x = b)).card : ℝ)) :
    μ * C.card ≤ (T.card : ℝ) := by
  classical
  calc
    μ * C.card = ∑ _b ∈ C, μ := by simp [mul_comm]
    _ ≤ ∑ b ∈ C, ((T.filter (fun x => f x = b)).card : ℝ) :=
      Finset.sum_le_sum hheavy
    _ = ((T.filter (fun x => f x ∈ C)).card : ℝ) := by
      exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter T C f
    _ ≤ T.card := by exact_mod_cast Finset.card_filter_le T _

/-- Heavy labels contained in a source region give the same lower bound
for the population of that region. -/
theorem heavy_labels_region_card {X B : Type*} [DecidableEq B]
    (T : Finset X) (f : X → B) (C : Finset B) (μ : ℝ)
    (R : X → Prop) [DecidablePred R]
    (hheavy : ∀ b ∈ C, μ ≤ ((T.filter (fun x => f x = b)).card : ℝ))
    (hregion : ∀ x ∈ T, f x ∈ C → R x) :
    μ * C.card ≤ ((T.filter R).card : ℝ) := by
  classical
  apply heavy_labels_card_le (T.filter R) f C μ
  intro b hb
  refine (hheavy b hb).trans ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxT, hxb⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨hxT, hregion x hxT (hxb ▸ hb)⟩, hxb⟩

/-- The union of original fibers pays the retained cell multiplicity
once for every distinct label in the union of the new fibers. -/
theorem heavy_label_union_lift {I X B : Type*} [DecidableEq X] [DecidableEq B]
    (P : Finset I) (T : I → Finset X) (S : I → Finset B)
    (f : X → B) (μ : ℝ)
    (hheavy : ∀ x ∈ P, ∀ b ∈ S x,
      μ ≤ (((T x).filter (fun l => f l = b)).card : ℝ)) :
    μ * (P.biUnion S).card ≤ ((P.biUnion T).card : ℝ) := by
  classical
  apply heavy_labels_card_le (P.biUnion T) f (P.biUnion S) μ
  intro b hb
  obtain ⟨x, hx, hbx⟩ := Finset.mem_biUnion.mp hb
  refine (hheavy x hx b hbx).trans ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  exact Finset.subset_biUnion_of_mem T hx

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
