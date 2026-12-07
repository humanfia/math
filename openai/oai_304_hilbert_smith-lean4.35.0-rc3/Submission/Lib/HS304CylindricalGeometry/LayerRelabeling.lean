-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304CylindricalGeometry.LayerHeights
import Submission.Lib.HS304CylindricalGeometry.StaircaseBoundary

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

namespace LayeredBand

variable {n k : ℕ}

/-- Put every layer into one finite vertex set, identifying the vertices with
identical base labels and heights. -/
def layerComplex (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Finset (Fin n)) (j : Fin k) :
    PreAbstractSimplicialComplex (HeightVertex H) :=
  (StaircaseBand.complex K A).map (layerLabel H j)

/-- Collapsing unused upper vertices does not alter a single prism. The
relabeling is a homeomorphism on the actual coefficient realization. -/
def layerRelabelHomeomorph (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Finset (Fin n)) (j : Fin k)
    (hgap : ∀ i, H j.succ i = H j.castSucc i + if i ∈ A then 1 else 0) :
    realization (StaircaseBand.complex K A) ≃ₜ realization (layerComplex K H A j) :=
  realizationRetractHomeomorph _ (layerLabel H j) (layerUnlabel H A j) (by
    rintro s hs ⟨i, b⟩ hz
    apply layerUnlabel_label H A j hgap
    intro hb
    dsimp only [Prod.fst, Prod.snd] at hb ⊢
    subst b
    exact hs.2.2.1 i hz)

/-- A relabeled layer still has precisely the original closed-band topology. -/
def layerBandHomeomorph (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Finset (Fin n)) (j : Fin k)
    (hgap : ∀ i, H j.succ i = H j.castSucc i + if i ∈ A then 1 else 0) :
    realization (layerComplex K H A j) ≃ₜ StaircaseBand.band K A :=
  (layerRelabelHomeomorph K H A j hgap).symm.trans (StaircaseBand.homeomorph K A)

/-- Projection to the original vertex labels. -/
def baseLabels (H : Fin (k + 1) → Fin n → ℕ) : HeightVertex H → Fin n :=
  fun v => v.val.1

/-- The common scalar height coordinate on the relabeled coefficient space. -/
def levelLabels (H : Fin (k + 1) → Fin n → ℕ) : HeightVertex H → ℝ :=
  fun v => v.val.2

theorem map_base_layerLabel (H : Fin (k + 1) → Fin n → ℕ) (j : Fin k)
    (w : StdSimplex ℝ (Fin n × Bool)) :
    (w.map (layerLabel H j)).map (baseLabels H) = w.map Prod.fst := by
  rw [StdSimplex.map_map]
  congr 1
  funext ⟨i, b⟩
  cases b <;> rfl

/-- The height of a point in one prism is its lower affine height plus its
ordinary upper-coordinate sum. -/
theorem height_map_layerLabel (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Finset (Fin n)) (j : Fin k)
    (hgap : ∀ i, H j.succ i = H j.castSucc i + if i ∈ A then 1 else 0)
    (w : realization (StaircaseBand.complex K A)) :
    coefficientHeight (levelLabels H) (w.val.map (layerLabel H j)) =
      coefficientHeight (fun i => (H j.castSucc i : ℝ)) (w.val.map Prod.fst) +
        StaircaseBand.upper w.val := by
  rw [coefficientHeight_map]
  have hvertex (i : Fin n) :
      w.val.weights (i, true) * (H j.succ i : ℝ) =
        w.val.weights (i, true) * (H j.castSucc i : ℝ) + w.val.weights (i, true) := by
    by_cases hi : i ∈ A
    · have hh := hgap i
      simp only [hi, ite_true] at hh
      rw [hh, Nat.cast_add, Nat.cast_one]
      ring
    · rw [StaircaseBand.upper_inactive K A w i hi]
      simp
  unfold coefficientHeight StaircaseBand.upper
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Function.comp_apply,
    layerLabel, levelLabels, heightLabel, Bool.false_eq_true, ite_false, ite_true]
  simp_rw [StaircaseBand.map_fst_weights]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hvertex]
  ring

/-- Every vertex of one layer lies between its lower and upper heights. -/
theorem layer_vertex_bounds (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Finset (Fin n)) (j : Fin k)
    (hgap : ∀ i, H j.succ i = H j.castSucc i + if i ∈ A then 1 else 0)
    (w : realization (layerComplex K H A j))
    (v : HeightVertex H) (hv : v ∈ w.val.weights.support) :
    (H j.castSucc (baseLabels H v) : ℝ) ≤ levelLabels H v ∧
      levelLabels H v ≤ (H j.succ (baseLabels H v) : ℝ) := by
  have hm (i : Fin n) : H j.castSucc i ≤ H j.succ i := by
    have h := hgap i
    omega
  obtain ⟨s, hs, hsw⟩ := w.property
  rw [← hsw] at hv
  obtain ⟨⟨i, b⟩, hi, rfl⟩ := Finset.mem_image.mp hv
  cases b
  · change (H j.castSucc i : ℝ) ≤ H j.castSucc i ∧
      (H j.castSucc i : ℝ) ≤ H j.succ i
    exact ⟨le_rfl, by exact_mod_cast hm i⟩
  · change (H j.castSucc i : ℝ) ≤ H j.succ i ∧ (H j.succ i : ℝ) ≤ H j.succ i
    exact ⟨by exact_mod_cast hm i, le_rfl⟩

/-- Bounds on the actual scalar height follow from the support bounds. -/
theorem layer_height_bounds (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Finset (Fin n)) (j : Fin k)
    (hgap : ∀ i, H j.succ i = H j.castSucc i + if i ∈ A then 1 else 0)
    (w : realization (layerComplex K H A j)) :
    coefficientHeight (fun i => (H j.castSucc i : ℝ)) (w.val.map (baseLabels H)) ≤
        coefficientHeight (levelLabels H) w.val ∧
      coefficientHeight (levelLabels H) w.val ≤
        coefficientHeight (fun i => (H j.succ i : ℝ)) (w.val.map (baseLabels H)) := by
  simp only [coefficientHeight_map]
  exact ⟨coefficientHeight_mono_on_support _ _ _
      (fun v hv => (layer_vertex_bounds K H A j hgap w v hv).1),
    coefficientHeight_mono_on_support _ _ _
      (fun v hv => (layer_vertex_bounds K H A j hgap w v hv).2)⟩

/-- On a bottom boundary, all coefficients are the uniquely labeled copy of
the base point. -/
theorem lower_label_reconstruction (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Finset (Fin n)) (j : Fin k)
    (hgap : ∀ i, H j.succ i = H j.castSucc i + if i ∈ A then 1 else 0)
    (w : realization (layerComplex K H A j))
    (heq : coefficientHeight (levelLabels H) w.val =
      coefficientHeight (fun i => (H j.castSucc i : ℝ)) (w.val.map (baseLabels H))) :
    (w.val.map (baseLabels H)).map (heightLabel H j.castSucc) = w.val := by
  have hh := (coefficientHeight_eq_iff_on_support
    (fun v => (H j.castSucc (baseLabels H v) : ℝ)) (levelLabels H) w.val
    (fun v hv => (layer_vertex_bounds K H A j hgap w v hv).1)).mp
      (by simpa only [coefficientHeight_map, Function.comp_def] using heq.symm)
  apply simplex_map_twice_eq
  intro v hv
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · have h := hh v hv
    change (H j.castSucc v.val.1 : ℝ) = (v.val.2 : ℝ) at h
    exact_mod_cast h

/-- The same uniqueness holds on a top boundary. -/
theorem upper_label_reconstruction (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Finset (Fin n)) (j : Fin k)
    (hgap : ∀ i, H j.succ i = H j.castSucc i + if i ∈ A then 1 else 0)
    (w : realization (layerComplex K H A j))
    (heq : coefficientHeight (levelLabels H) w.val =
      coefficientHeight (fun i => (H j.succ i : ℝ)) (w.val.map (baseLabels H))) :
    (w.val.map (baseLabels H)).map (heightLabel H j.succ) = w.val := by
  have hh := (coefficientHeight_eq_iff_on_support (levelLabels H)
    (fun v => (H j.succ (baseLabels H v) : ℝ)) w.val
    (fun v hv => (layer_vertex_bounds K H A j hgap w v hv).2)).mp
      (by simpa only [coefficientHeight_map, Function.comp_def] using heq)
  apply simplex_map_twice_eq
  intro v hv
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · have h := hh v hv
    change (v.val.2 : ℝ) = (H j.succ v.val.1 : ℝ) at h
    exact_mod_cast h.symm

/-- Ordered layers which share their actual coordinates have exactly the same
coefficient point, even when several intermediate layers have collapsed. -/
theorem separated_layer_point_eq (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A B : Finset (Fin n)) (i j : Fin k)
    (hgap : ∀ v, H i.succ v = H i.castSucc v + if v ∈ A then 1 else 0)
    (hgap' : ∀ v, H j.succ v = H j.castSucc v + if v ∈ B then 1 else 0)
    (hsep : ∀ v, H i.succ v ≤ H j.castSucc v)
    (x : realization (layerComplex K H A i)) (y : realization (layerComplex K H B j))
    (hbase : x.val.map (baseLabels H) = y.val.map (baseLabels H))
    (hheight : coefficientHeight (levelLabels H) x.val =
      coefficientHeight (levelLabels H) y.val) : x.val = y.val := by
  have hx := (layer_height_bounds K H A i hgap x).2
  have hy := (layer_height_bounds K H B j hgap' y).1
  rw [← hbase, ← hheight] at hy
  have hm := coefficientHeight_mono (fun v => (show (H i.succ v : ℝ) ≤ H j.castSucc v
    from by exact_mod_cast hsep v)) (x.val.map (baseLabels H))
  have hx' : coefficientHeight (levelLabels H) x.val =
      coefficientHeight (fun v => (H i.succ v : ℝ)) (x.val.map (baseLabels H)) := by linarith
  have hy' : coefficientHeight (levelLabels H) y.val =
      coefficientHeight (fun v => (H j.castSucc v : ℝ)) (y.val.map (baseLabels H)) := by
    rw [← hbase, ← hheight]
    linarith
  have hm' : coefficientHeight (fun v => (H i.succ v : ℝ)) (x.val.map (baseLabels H)) =
      coefficientHeight (fun v => (H j.castSucc v : ℝ)) (x.val.map (baseLabels H)) := by linarith
  rw [← upper_label_reconstruction K H A i hgap x hx',
    ← lower_label_reconstruction K H B j hgap' y hy', ← hbase]
  apply StdSimplex.ext
  rw [StdSimplex.weights_map, StdSimplex.weights_map]
  apply Finsupp.mapDomain_congr
  intro v hv
  have hh := (coefficientHeight_eq_iff (fun v =>
    (show (H i.succ v : ℝ) ≤ H j.castSucc v from by exact_mod_cast hsep v))
      (x.val.map (baseLabels H))).mp hm' v hv
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change H i.succ v = H j.castSucc v
    exact_mod_cast hh

end LayeredBand

end

end Submission.Lib.HS304CylindricalGeometry
