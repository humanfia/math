/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/LocalFibers.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.CanonicalMass
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.PointChart

/-!
# Local exact-degree fibers with multiplicity retained

This is the canonical-cell repair of isotropic grid regularity under local
rescaling. It selects a common degree and a common cell-population lower
bound, realizes the selected cells in the bounded chart, and lifts their
union with the multiplicity factor. Every loss is an absolute constant.
-/

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open Submission.Lib.BR3Incidence (Plane Nonconcentrated residual)

/-- A uniform isotropic parameter grid can be replaced by separated,
incident, bounded local fibers. The product of new degree and cell population
loses at most `3136`, and the original union retains the cell population. -/
theorem canonical_fiber_model {δ R r s C : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hR1 : R ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hscale : R * r = δ) (q : Plane) (hq : |q 0| ≤ 1)
    (hs : 0 ≤ s) (hC : 1 ≤ C)
    (P : Finset Plane) (T : Plane → Finset Plane) (n μ : ℕ)
    (hn : 0 < n) (hμ : 0 < μ)
    (hPbox : ∀ x ∈ P, |x 0 - q 0| ≤ r ∧ |x 1 - q 1| ≤ r)
    (hTslope : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1)
    (hTinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ δ)
    (hTnc : ∀ x ∈ P, Nonconcentrated δ s C (T x))
    (hdegree : ∀ x ∈ P,
      ((T x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R)).card = n)
    (huniform : ∀ x ∈ P, ∀ a ∈ (T x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R),
      ((T x).filter (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l = a)).card = μ) :
    ∃ (n' μ' : ℕ) (V : Plane → Finset Plane), 0 < n' ∧ 0 < μ' ∧
      (n : ℝ) * μ ≤ 3136 * (n' : ℝ) * μ' ∧
      (∀ y ∈ P.image (localPoint r q), (V y).card = n' ∧
        (∀ L ∈ V y, |L 0| ≤ 1 ∧ |L 1| ≤ 1) ∧
        (∀ L ∈ V y, ∀ L' ∈ V y, L ≠ L' → 3 * R / 4 ≤ dist L L') ∧
        Nonconcentrated (3 * R / 4) s (3136 * C * (12 : ℝ) ^ s) (V y) ∧
        (∀ L ∈ V y, |residual y L| ≤ 3 * R / 4)) ∧
      (μ' : ℝ) * ((P.image (localPoint r q)).biUnion V).card ≤
        ((P.biUnion T).card : ℝ) := by
  classical
  obtain ⟨n', μ', hn', hμ', hgain, hselect⟩ := equal_degree_heavy_cells
    P T (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R) (canonicalCell δ R q)
    7 μ n 16 (by norm_num) hμ hn (by norm_num) canonicalColor hdegree huniform
    (fun x hx a => original_cell_fragmentation hδ hR hr.le hscale
      (by simpa only [abs_sub_comm] using (hPbox x hx).1) (T x) (hTinc x hx) a)
    (fun x hx c => canonical_cell_reverse_fragmentation hδ hR (by nlinarith) hq (T x) c)
  norm_num at hgain
  choose! S col hSsub hScard hSprop using hselect
  have hheavy : ∀ x ∈ P, ∀ c ∈ S x,
      (μ' : ℝ) ≤ (((T x).filter (fun l => canonicalCell δ R q l = c)).card : ℝ) := by
    intro x hx c hc
    exact_mod_cast (hSprop x hx c hc).2
  let V : Plane → Finset Plane := fun y => (S (sourcePoint r q y)).image (canonicalLine R)
  have hVx (x : Plane) : V (localPoint r q x) = (S x).image (canonicalLine R) := by
    simp only [V, sourcePoint_localPoint hr.ne']
  have hTxcard (x : Plane) (hx : x ∈ P) : ((T x).card : ℝ) = (n : ℝ) * μ := by
    have hcard := Submission.Obl.br3_critical_sparse_of_kt.image_card_mul
      (T x) (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R) μ (huniform x hx)
    rw [hdegree x hx] at hcard
    exact_mod_cast hcard
  refine ⟨n', μ', V, hn', hμ', hgain, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [hVx]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (canonicalLine_injective hR.ne')]
      exact hScard x hx
    · intro L hL
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (hSsub x hx hc)
      exact canonicalLine_bound hδ hR hR1 hr hscale
        (hPbox x hx).1 (hPbox x hx).2 (hTslope x hx l hl) (hTinc x hx l hl)
    · intro L hL L' hL' hne
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hL'
      have hcd : c ≠ d := fun he => hne (by rw [he])
      have hcolor : canonicalColor c = canonicalColor d :=
        (hSprop x hx c hc).1.trans (hSprop x hx d hd).1.symm
      have hsep := canonicalLine_separated hR hcd hcolor
      linarith
    · apply canonical_family_nonconcentrated hδ hR hr.le hr1 hscale hq hs hC
        (Nat.cast_pos.mpr hμ') (T x) (S x) (hTnc x hx) (hheavy x hx)
      rw [hTxcard x hx, hScard x hx]
      nlinarith
    · intro L hL
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (hSsub x hx hc)
      exact canonicalLine_incident hδ hR hr hscale (hPbox x hx).1 (hTinc x hx l hl)
  · have heq : (P.image (localPoint r q)).biUnion V =
        P.biUnion (fun x => (S x).image (canonicalLine R)) := by
      ext L
      constructor
      · intro hL
        obtain ⟨y, hy, hLy⟩ := Finset.mem_biUnion.mp hL
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rw [hVx] at hLy
        exact Finset.mem_biUnion.mpr ⟨x, hx, hLy⟩
      · intro hL
        obtain ⟨x, hx, hLx⟩ := Finset.mem_biUnion.mp hL
        exact Finset.mem_biUnion.mpr
          ⟨localPoint r q x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, by rw [hVx]; exact hLx⟩
    rw [heq]
    exact canonical_union_lift hR P T S q hheavy

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
