/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/DualSeparation.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.ColoredHighLow
import Submission.Obl.br3_isotropic_uniform_rate_gap.GridPacking

/-!
# A separated actual graph for duality

Fine grid representatives are unweighted on both sides of this finite graph.
The original point separation and the separation in each individual pencil
bound the lost multiplicity by a fixed constant. No global separation of the
original line union is required.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning
namespace Duality

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (residual)

set_option maxRecDepth 4096

noncomputable def roundedEdges (δ : ℝ) (P : Finset Plane) (T : Plane → Finset Plane) :
    Finset (Plane × Plane) := by
  classical
  exact (P.sigma T).image (fun e =>
    (gridRep P δ e.1, gridRep (P.biUnion T) δ e.2))

/-- All endpoints of the rounded graph are actual representatives. -/
theorem roundedEdges_subset (δ : ℝ) (P : Finset Plane) (T : Plane → Finset Plane) :
    roundedEdges δ P T ⊆ (gridReps P δ).product (gridReps (P.biUnion T) δ) := by
  classical
  intro e he
  obtain ⟨f, hf, rfl⟩ := mem_image.mp he
  obtain ⟨hx, hl⟩ := mem_sigma.mp hf
  exact mem_product.mpr ⟨mem_image_of_mem _ hx,
    mem_image_of_mem _ (mem_biUnion.mpr ⟨_, hx, hl⟩)⟩

/-- A fixed representative receives at most 400 entries of any separated
subset, even if the ambient union has arbitrarily large multiplicity. -/
theorem gridRep_fibre_card_le {δ : ℝ} (hδ : 0 < δ) (S U : Finset Plane)
    (hSU : S ⊆ U)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) (r : Plane) :
    ((S.filter (fun x => gridRep U δ x = r)).card : ℝ) ≤ 400 := by
  classical
  have hsub : S.filter (fun x => gridRep U δ x = r) ⊆
      S.filter (fun x => grid δ x = grid δ r) := by
    intro x hx
    obtain ⟨hxS, hxr⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxS, ((gridRep_spec (hSU hxS)).2).symm.trans
      (congrArg (grid δ) hxr)⟩
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    (grid_cell_card_le_of_separated hδ S hsep (grid δ r))

/-- Each pair of rounded endpoints has at most 400*400 original assigned
incidences. This is an actual finite-graph bound, without point weights. -/
theorem roundedEdges_mass {δ : ℝ} (hδ : 0 < δ)
    (P : Finset Plane) (T : Plane → Finset Plane)
    (hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y)
    (hTsep : ∀ x ∈ P, ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → δ ≤ dist l l') :
    (∑ x ∈ P, ((T x).card : ℝ)) ≤ 160000 * (roundedEdges δ P T).card := by
  classical
  let U := P.biUnion T
  let f : (Σ _ : Plane, Plane) → Plane × Plane := fun e =>
    (gridRep P δ e.1, gridRep U δ e.2)
  have hfibre (e : Plane × Plane) :
      (((P.sigma T).filter (fun a => f a = e)).card : ℝ) ≤ 160000 := by
    rcases e with ⟨p, l⟩
    have heq : (P.sigma T).filter (fun a => f a = (p, l)) =
        (P.filter (fun x => gridRep P δ x = p)).sigma
          (fun x => (T x).filter (fun v => gridRep U δ v = l)) := by
      ext a
      simp only [mem_filter, mem_sigma, f, Prod.mk.injEq]
      tauto
    rw [heq, card_sigma, Nat.cast_sum]
    calc
      _ ≤ ∑ _x ∈ P.filter (fun x => gridRep P δ x = p), (400 : ℝ) := by
        apply sum_le_sum
        intro x hx
        exact gridRep_fibre_card_le hδ (T x) U
          (subset_biUnion_of_mem T (mem_filter.mp hx).1)
          (hTsep x (mem_filter.mp hx).1) l
      _ = 400 * ((P.filter (fun x => gridRep P δ x = p)).card : ℝ) := by simp; ring
      _ ≤ 400 * 400 := mul_le_mul_of_nonneg_left
        (gridRep_fibre_card_le hδ P P (fun _ hx => hx) hPsep p) (by norm_num)
      _ = 160000 := by norm_num
  have h := Submission.Obl.br3_isotropic_uniform_rate_gap.card_le_fiber_bound
    (P.sigma T) f (fun e _ => hfibre e)
  simpa only [card_sigma, Nat.cast_sum, roundedEdges, f, U] using h

/-- The rounded edges still represent incidences at five fine meshes. -/
theorem roundedEdges_incident {δ : ℝ} (hδ : 0 < δ)
    (P : Finset Plane) (T : Plane → Finset Plane)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hTbox : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ δ)
    {e : Plane × Plane} (he : e ∈ roundedEdges δ P T) :
    |residual e.1 e.2| ≤ 5 * δ := by
  classical
  obtain ⟨f, hf, rfl⟩ := mem_image.mp he
  obtain ⟨hx, hl⟩ := mem_sigma.mp hf
  exact gridRep_incident hδ hPbox (fun l hlU => by
    obtain ⟨x, hxP, hlT⟩ := mem_biUnion.mp hlU
    exact hTbox x hxP l hlT) hx (mem_biUnion.mpr ⟨_, hx, hl⟩) (hinc _ hx _ hl)

/-- A finite graph has a joint endpoint-colour class carrying at least one
4096th of all its edges. -/
theorem exists_edge_color (δ : ℝ) (H : Finset (Plane × Plane)) :
    ∃ c d : GridColor,
      H.card ≤ 4096 * (H.filter (fun e =>
        gridColor δ e.1 = c ∧ gridColor δ e.2 = d)).card := by
  classical
  let color : Plane × Plane → GridColor × GridColor := fun e =>
    (gridColor δ e.1, gridColor δ e.2)
  let F : GridColor × GridColor → ℕ := fun cd => (H.filter (fun e => color e = cd)).card
  obtain ⟨cd, _, hmax⟩ := (univ : Finset (GridColor × GridColor)).exists_max_image F
    univ_nonempty
  have hsum : H.card = ∑ cd : GridColor × GridColor, F cd := by
    exact card_eq_sum_card_fiberwise (s := H) (f := color)
      (t := (univ : Finset (GridColor × GridColor))) (fun _ _ => mem_univ _)
  refine ⟨cd.1, cd.2, ?_⟩
  calc
    _ = ∑ v : GridColor × GridColor, F v := hsum
    _ ≤ ∑ _v : GridColor × GridColor, F cd := sum_le_sum (fun v _ => hmax v (mem_univ _))
    _ = 4096 * F cd := by norm_num [Fintype.card_prod, GridColor, ZMod.card]
    _ = _ := by simp only [F, color, Prod.ext_iff]

/-- The reverse graph over a chosen point colour. The line colour is imposed
by the finite point set on which this family is used. -/
noncomputable def roundedReverse (δ : ℝ) (P : Finset Plane) (T : Plane → Finset Plane)
    (c : GridColor) (l : Plane) : Finset Plane := by
  classical
  exact (coloredReps P δ c).filter (fun x => (x, l) ∈ roundedEdges δ P T)

/-- Count the same selected actual graph from its reverse fibres. -/
theorem roundedReverse_mass (δ : ℝ) (P : Finset Plane) (T : Plane → Finset Plane)
    (c d : GridColor) :
    (∑ l ∈ coloredReps (P.biUnion T) δ d, (roundedReverse δ P T c l).card) =
      ((roundedEdges δ P T).filter (fun e =>
        gridColor δ e.1 = c ∧ gridColor δ e.2 = d)).card := by
  classical
  let S := coloredReps P δ c
  let L := coloredReps (P.biUnion T) δ d
  let H := roundedEdges δ P T
  have heq : (S.product L).filter (fun e => e ∈ H) =
      H.filter (fun e => gridColor δ e.1 = c ∧ gridColor δ e.2 = d) := by
    ext e
    constructor
    · intro he
      obtain ⟨heprod, heH⟩ := mem_filter.mp he
      obtain ⟨hc, hd⟩ := mem_product.mp heprod
      exact mem_filter.mpr ⟨heH, (mem_filter.mp hc).2, (mem_filter.mp hd).2⟩
    · intro he
      obtain ⟨heH, hc, hd⟩ := mem_filter.mp he
      obtain ⟨hp, hl⟩ := mem_product.mp (roundedEdges_subset δ P T heH)
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨hp, hc⟩, mem_filter.mpr ⟨hl, hd⟩⟩, heH⟩
  calc
    _ = ∑ l ∈ L, ∑ x ∈ S, if (x, l) ∈ H then (1 : ℕ) else 0 := by
      simp only [sum_boole, Nat.cast_id, S, L, H, roundedReverse]
    _ = ∑ x ∈ S, ∑ l ∈ L, if (x, l) ∈ H then (1 : ℕ) else 0 := sum_comm
    _ = ∑ e ∈ S.product L, if e ∈ H then (1 : ℕ) else 0 := (sum_product S L (fun e : Plane × Plane => if e ∈ H then (1 : ℕ) else 0)).symm
    _ = ((S.product L).filter (fun e => e ∈ H)).card := sum_boole _ _
    _ = _ := congrArg card heq

/-- Rounding and choosing a joint colour retains a fixed part of all assigned
incidences as a separated reverse graph. The constant does not depend on N. -/
theorem exists_roundedReverse_mass {δ : ℝ} (hδ : 0 < δ)
    (P : Finset Plane) (T : Plane → Finset Plane)
    (hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y)
    (hTsep : ∀ x ∈ P, ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → δ ≤ dist l l') :
    ∃ c d : GridColor,
      (∑ x ∈ P, ((T x).card : ℝ)) ≤
        655360000 * ∑ l ∈ coloredReps (P.biUnion T) δ d,
          ((roundedReverse δ P T c l).card : ℝ) := by
  obtain ⟨c, d, hcolor⟩ := exists_edge_color δ (roundedEdges δ P T)
  refine ⟨c, d, ?_⟩
  have hc : ((roundedEdges δ P T).card : ℝ) ≤
      4096 * ∑ l ∈ coloredReps (P.biUnion T) δ d,
        ((roundedReverse δ P T c l).card : ℝ) := by
    rw [← Nat.cast_sum, roundedReverse_mass]
    exact_mod_cast hcolor
  calc
    _ ≤ (160000 : ℝ) * ((roundedEdges δ P T).card : ℝ) := roundedEdges_mass hδ P T hPsep hTsep
    _ ≤ 160000 * (4096 * ∑ l ∈ coloredReps (P.biUnion T) δ d,
        ((roundedReverse δ P T c l).card : ℝ)) := mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = _ := by ring

end Duality
end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
