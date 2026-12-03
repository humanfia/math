-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/CanonicalPencils.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.VariableGraph
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.CanonicalMass
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.PointChart

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/CanonicalPencils.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (Nonconcentrated)

namespace CanonicalPencils

open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- Cells with the prescribed minimum ORIGINAL fine population. -/
noncomputable def heavyCells (δ R : ℝ) (q : Plane) (θ : ℝ) (μ : ℕ)
    (T : Finset Plane) : Finset (ℤ × ℤ) := by
  classical
  exact (T.image (canonicalCell δ R q)).filter
    (fun c => θ * μ ≤ ((T.filter (fun l => canonicalCell δ R q l = c)).card : ℝ))

/-- An upper population per label bounds the mass over any selected
labels. The population may be real, as for a power threshold. -/
theorem labels_mass_upper {X J : Type*} [DecidableEq J]
    (T : Finset X) (tag : X → J) (S : Finset J) {p : ℝ}
    (hcap : ∀ c ∈ S, ((T.filter (fun l => tag l = c)).card : ℝ) ≤ p) :
    ((T.filter (fun l => tag l ∈ S)).card : ℝ) ≤ p * S.card := by
  classical
  calc
    _ = ∑ c ∈ S, ((T.filter (fun l => tag l = c)).card : ℝ) := by
      exact_mod_cast (sum_card_fiberwise_eq_card_filter T S tag).symm
    _ ≤ ∑ _c ∈ S, p := sum_le_sum hcap
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- Removing light labels pays threshold times the ACTUAL number of
occupied labels. No separation or equal populations under tag are needed. -/
theorem light_labels_mass_le {X J : Type*} [DecidableEq J]
    (T : Finset X) (tag : X → J) {p : ℝ} (hp : 0 ≤ p) :
    ((T.filter (fun l => ((T.filter (fun z => tag z = tag l)).card : ℝ) < p)).card : ℝ) ≤
      p * (T.image tag).card := by
  classical
  let B := (T.image tag).filter (fun c => ((T.filter (fun z => tag z = c)).card : ℝ) < p)
  have he : T.filter (fun l => ((T.filter (fun z => tag z = tag l)).card : ℝ) < p) =
      T.filter (fun l => tag l ∈ B) := by
    ext l
    simp only [mem_filter, B]
    exact ⟨fun h => ⟨h.1, mem_image_of_mem tag h.1, h.2⟩,
      fun h => ⟨h.1, h.2.2⟩⟩
  rw [he]
  exact (labels_mass_upper T tag B (fun c hc => (mem_filter.mp hc).2.le)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hp)

/-- Pruned coarse cells lift to fine incidences with their actual upper
population. This is valid for variable retained pencils and accounts for
both light cells and the selected bad representatives additively. -/
theorem lift_pruned_labels_mass {I X J Y : Type*}
    [DecidableEq J] [DecidableEq Y]
    (P : Finset I) (T : I → Finset X) (tag : X → J)
    (S : I → Finset J) (rep : J → Y) (hinj : Function.Injective rep)
    (Bad : Finset Y) {p : ℝ}
    (hcap : ∀ x ∈ P, ∀ c ∈ S x,
      (((T x).filter (fun l => tag l = c)).card : ℝ) ≤ p) :
    (∑ x ∈ P, ((T x).card : ℝ)) ≤
      (∑ x ∈ P, (((T x).filter (fun l => tag l ∈ S x ∧ rep (tag l) ∉ Bad)).card : ℝ)) +
      (∑ x ∈ P, (((T x).filter (fun l => tag l ∉ S x)).card : ℝ)) +
      p * ∑ x ∈ P, (((S x).image rep ∩ Bad).card : ℝ) := by
  classical
  have hrow (x : I) (hx : x ∈ P) :
      ((T x).card : ℝ) ≤
        (((T x).filter (fun l => tag l ∈ S x ∧ rep (tag l) ∉ Bad)).card : ℝ) +
        (((T x).filter (fun l => tag l ∉ S x)).card : ℝ) +
        p * (((S x).image rep ∩ Bad).card : ℝ) := by
    let A := (T x).filter (fun l => tag l ∈ S x ∧ rep (tag l) ∉ Bad)
    let L := (T x).filter (fun l => tag l ∉ S x)
    let C := (S x).filter (fun c => rep c ∈ Bad)
    let B := (T x).filter (fun l => tag l ∈ C)
    have hcover : T x ⊆ A ∪ (L ∪ B) := by
      intro l hl
      by_cases hlS : tag l ∈ S x
      · by_cases hlB : rep (tag l) ∈ Bad
        · exact mem_union_right _ (mem_union_right _
            (mem_filter.mpr ⟨hl, mem_filter.mpr ⟨hlS, hlB⟩⟩))
        · exact mem_union_left _ (mem_filter.mpr ⟨hl, hlS, hlB⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hl, hlS⟩))
    have hc := (card_le_card hcover).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have hcR : ((T x).card : ℝ) ≤ (A.card : ℝ) + (L.card : ℝ) + B.card := by
      have hc' : (T x).card ≤ A.card + L.card + B.card := by omega
      exact_mod_cast hc'
    have hB : (B.card : ℝ) ≤ p * C.card := labels_mass_upper (T x) tag C
      (fun c hc => hcap x hx c (mem_filter.mp hc).1)
    have hCcard : C.card = ((S x).image rep ∩ Bad).card := by
      have he : C.image rep = (S x).image rep ∩ Bad := by
        ext y
        simp only [mem_image, mem_filter, mem_inter, C]
        constructor
        · rintro ⟨c, ⟨hc, hb⟩, rfl⟩
          exact ⟨⟨c, hc, rfl⟩, hb⟩
        · rintro ⟨⟨c, hc, rfl⟩, hb⟩
          exact ⟨c, ⟨hc, hb⟩, rfl⟩
      rw [← he, card_image_of_injective _ hinj]
    rw [hCcard] at hB
    dsimp [A, L] at hcR
    linarith only [hcR, hB]
  have hh := sum_le_sum hrow
  simpa only [sum_add_distrib, mul_sum] using hh

/-- An original pencil remains comparable in population to its anisotropic
coarse cells. This uses bounded fragmentation, without assuming regularity
under the shear or discarding any original line. -/
theorem canonical_population_caps {δ R r : ℝ} {q x : Plane}
    (hδ : 0 < δ) (hR : 0 < R) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hscale : R * r = δ) (hq : |q 0| ≤ 1) (hx : |q 0 - x 0| ≤ r)
    (T : Finset Plane) (F μ : ℕ)
    (hinc : ∀ l ∈ T, |Submission.Lib.BR3Incidence.residual x l| ≤ δ)
    (hF : (T.image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R)).card = F)
    (hμ : ∀ c ∈ T.image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R),
      (T.filter (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l = c)).card = μ) :
    ((T.image (canonicalCell δ R q)).card : ℝ) ≤ 7 * F ∧
      ∀ c : ℤ × ℤ, ((T.filter (fun l => canonicalCell δ R q l = c)).card : ℝ) ≤ 7 * μ := by
  classical
  constructor
  · have hc := Submission.Obl.br3_isotropic_grid_projections.image_card_le_of_fibers T
      (canonicalCell δ R q) (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R)
      (K := 7) (fun c => by
        exact_mod_cast original_cell_fragmentation hδ hR hr hscale hx T hinc c)
    rwa [hF] at hc
  · intro c
    have hδR : δ ≤ R := by nlinarith
    have hc := Submission.Obl.br3_critical_sparse_of_kt.card_filter_le_image_mul T
      (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R)
      (fun l => canonicalCell δ R q l = c) μ (fun a ha => (hμ a ha).le)
    calc _ ≤ (((T.filter (fun l => canonicalCell δ R q l = c)).image
          (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R)).card : ℝ) * μ := by
            exact_mod_cast hc
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast canonical_cell_reverse_fragmentation hδ hR hδR hq T c)
        (Nat.cast_nonneg _)

/-- Heavy anisotropic cells inherit an absolute ball law against the
ORIGINAL pencil reference F. Its only population loss is the explicitly
chosen heavy-cell threshold θ. -/
theorem canonical_heavy_ball_count {δ R r s C θ : ℝ} {q : Plane}
    (hδ : 0 < δ) (hR : 0 < R) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hscale : R * r = δ) (hq : |q 0| ≤ 1)
    (hs : 0 ≤ s) (hC : 1 ≤ C) (hθ : 0 < θ)
    (T : Finset Plane) (S : Finset (ℤ × ℤ)) (F μ : ℕ) (hμ : 0 < μ)
    (hcard : T.card = F * μ) (hNC : Nonconcentrated (6 * R) s C T)
    (hheavy : ∀ c ∈ S,
      θ * μ ≤ ((T.filter (fun l => canonicalCell δ R q l = c)).card : ℝ)) :
    ∀ z u, 3 * R / 4 ≤ u → u ≤ 1 →
      (((S.image (canonicalLine R)).filter (fun l => dist l z ≤ u)).card : ℝ) ≤
        (C * (12 : ℝ) ^ s / θ) * u ^ s * F := by
  classical
  have hμr : (0 : ℝ) < μ := Nat.cast_pos.mpr hμ
  intro z u hu hu1
  have hu0 : 0 < u := (by positivity : 0 < 3 * R / 4).trans_le hu
  let B := S.filter (fun c => dist (canonicalLine R c) z ≤ u)
  have hm : (θ * μ) * B.card ≤
      ((T.filter (fun l => dist l (sourceLine r q z) ≤ 12 * u)).card : ℝ) := by
    apply heavy_labels_region_card T (canonicalCell δ R q) B (θ * μ)
      (fun l => dist l (sourceLine r q z) ≤ 12 * u)
    · intro c hc
      exact hheavy c (mem_filter.mp hc).1
    · intro l hl hlB
      exact source_ball_of_canonical_ball hδ hR hr hr1 hscale hq hu l z (mem_filter.mp hlB).2
  have hRu : 6 * R ≤ 12 * u := by linarith
  have hb := hm.trans (hNC.count_le hC hs (sourceLine r q z) (12 * u) hRu)
  have hcardR : (T.card : ℝ) = (F : ℝ) * μ := by exact_mod_cast hcard
  rw [hcardR, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 12) hu0.le] at hb
  have hB : (B.card : ℝ) ≤ (C * (12 : ℝ) ^ s / θ) * u ^ s * F := by
    apply (mul_le_mul_iff_of_pos_left (mul_pos hθ hμr)).mp
    convert hb using 1 <;> field_simp [hθ.ne']
  rw [filter_image, card_image_of_injective _ (canonicalLine_injective hR.ne')]
  exact hB

/-- Canonical line families indexed by the rescaled version of their
ORIGINAL pin. This keeps pencil membership point dependent. -/
noncomputable def chartFamily (R r : ℝ) (q : Plane) (S : Plane → Finset (ℤ × ℤ))
    (z : Plane) : Finset Plane := (S (sourcePoint r q z)).image (canonicalLine R)

theorem chartFamily_localPoint {r : ℝ} (hr : r ≠ 0) (R : ℝ) (q : Plane)
    (S : Plane → Finset (ℤ × ℤ)) (x : Plane) :
    chartFamily R r q S (localPoint r q x) = (S x).image (canonicalLine R) := by
  simp only [chartFamily, sourcePoint_localPoint hr]

/-- Heavy canonical pencils give a reference graph in the local point
chart. All geometric and population assumptions concern the unpruned
original source and original pencils. -/
theorem canonical_reference_graph {δ R r η s d C Cp Cl θ : ℝ}
    {q : Plane} {P : Finset Plane} {T : Plane → Finset Plane}
    {S : Plane → Finset (ℤ × ℤ)} {F μ : ℕ}
    (hδ : 0 < δ) (hR : 0 < R) (hR1 : R ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hscale : R * r = δ) (hq : |q 0| ≤ 1)
    (hs : 0 ≤ s) (hCl : 1 ≤ Cl) (hθ : 0 < θ)
    (hP : P.Nonempty) (hF : 0 < F) (hμ : 0 < μ)
    (hbox : ∀ x ∈ P, |x 0 - q 0| ≤ r ∧ |x 1 - q 1| ≤ r)
    (hcard : ∀ x ∈ P, (T x).card = F * μ)
    (hTbox : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |Submission.Lib.BR3Incidence.residual x l| ≤ δ)
    (hS : ∀ x ∈ P, S x ⊆ (T x).image (canonicalCell δ R q))
    (hScap : ∀ x ∈ P, ((S x).card : ℝ) ≤ 7 * F)
    (hheavy : ∀ x ∈ P, ∀ c ∈ S x,
      θ * μ ≤ (((T x).filter (fun l => canonicalCell δ R q l = c)).card : ℝ))
    (hpoint : Nonconcentrated (3 * R / 4) d Cp (P.image (localPoint r q)))
    (hline : ∀ x ∈ P, Nonconcentrated (6 * R) s Cl (T x))
    (hC : 7 ≤ C) (hCp : Cp ≤ C * (3 * R / 4) ^ (-η))
    (hCline : Cl * (12 : ℝ) ^ s / θ ≤ C * (3 * R / 4) ^ (-η)) :
    ReferenceGraph (3 * R / 4) η s d C (P.image (localPoint r q)) F
      (chartFamily R r q S) := by
  classical
  have hinj := localPoint_injective hr.ne' q
  refine ⟨hP.image _, hF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have hh := localPoint_bound hr (hbox x hx).1 (hbox x hx).2
    exact ⟨hh.1.trans (by norm_num), hh.2.trans (by norm_num)⟩
  · intro z u hu hu1
    have hu0 : 0 < u := (by positivity : 0 < 3 * R / 4).trans_le hu
    exact (hpoint z u hu hu1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCp (Real.rpow_nonneg hu0.le _)) (Nat.cast_nonneg _))
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rw [chartFamily_localPoint hr.ne', card_image_of_injective _ (canonicalLine_injective hR.ne')]
    exact (hScap x hx).trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))
  · intro z hz l hl
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rw [chartFamily_localPoint hr.ne'] at hl
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hl
    obtain ⟨v, hv, rfl⟩ := mem_image.mp (hS x hx hc)
    exact canonicalLine_bound hδ hR hR1 hr hscale (hbox x hx).1 (hbox x hx).2
      (hTbox x hx v hv) (hinc x hx v hv)
  · intro z hz a u hu hu1
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rw [chartFamily_localPoint hr.ne']
    have hu0 : 0 < u := (by positivity : 0 < 3 * R / 4).trans_le hu
    exact (canonical_heavy_ball_count hδ hR hr.le hr1 hscale hq hs hCl hθ
      (T x) (S x) F μ hμ (hcard x hx) (hline x hx) (hheavy x hx) a u hu hu1).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCline (Real.rpow_nonneg hu0.le _)) (Nat.cast_nonneg _))
  · intro z hz l hl
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rw [chartFamily_localPoint hr.ne'] at hl
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hl
    obtain ⟨v, hv, rfl⟩ := mem_image.mp (hS x hx hc)
    exact canonicalLine_incident hδ hR hr hscale (hbox x hx).1 (hinc x hx v hv)

end CanonicalPencils
end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
