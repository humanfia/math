-- Adapted from this LOT tree, o154/x0452 at ca1c1ba, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/MeasuredLevels.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.LevelSamples
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.MeasuredMesh
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.ScalarApproximation

open Set Metric Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

/-- A common mesh and regular scalar levels in bands measured by the original
continuous function. The coarse forbidden values may be chosen before any
refinement, and the fine forbidden values are all actual vertex heights. -/
structure MeasuredLevels {κ : Type*} (marks : κ → Set R3) (D C : Set R3)
    (f g : R3 → ℝ) (old : Set ℝ) (a b : ℝ) (n : ℕ) where
  K : SimplicialComplex ℝ R3
  marked : κ → SimplicialComplex ℝ R3
  finite : K.faces.Finite
  space : K.space = D
  mark : ∀ j, marked j ≤ K ∧ (marked j).space = D ∩ marks j
  carrier : ∀ s ∈ K.faces, ∃ x ∈ D, ∀ j, x ∈ marks j → convexHull ℝ (s : Set R3) ⊆ marks j
  height : R3 → ℝ
  continuous : Continuous height
  formulas : Formulas height
  affine : ∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] ℝ, EqOn height L (convexHull ℝ (s : Set R3))
  W : Set R3
  isOpen : IsOpen W
  fixed : C ⊆ W
  model : EqOn height g W
  error : ℝ
  pos : 0 < error
  approx : ∀ x ∈ D, dist (height x) (f x) < error
  level : Fin n → ℝ
  window : ∀ i, Icc (level i-error) (level i+error) ⊆ Ioo a b \ old
  regular : ∀ i, ∀ x ∈ K.vertices, height x ≠ level i
  separated : ∀ i j, i < j → level i+error < level j-error
  common_window : ∃ l r, l < r ∧ Icc l r ⊆ Ioo a b \ old ∧
    ∀ i, l < level i-error ∧ level i+error < r

theorem exists_measured_levels {κ : Type*} [Finite κ] (marks : κ → Set R3)
    (cm : ∀ j, HasCutPlanes (marks j)) {D C : Set R3} (cd : IsCompact D) (cut : HasCutPlanes D)
    (cc : IsCompact C) (f g : R3 → ℝ) (cf : ContinuousOn f (D ∪ C)) (cg : Continuous g)
    (fg : Formulas g) (agree : EqOn f g C) {old : Set ℝ} (ho : old.Finite)
    {a b : ℝ} (hab : a < b) (n : ℕ) : Nonempty (MeasuredLevels marks D C f g old a b n) := by
  obtain ⟨l,r,lr,safe⟩ := window_avoiding_finite hab ho
  obtain ⟨δ,hd,pick⟩ := separated_level_bands lr n
  obtain ⟨q,W,cq,fq,ow,cw,eq,small⟩ := approximate_scalar_with_mark cd cc f g cf cg fg agree hd
  obtain ⟨K,J,fin,space,mf,aff,carriers⟩ := triangulate_measured_with_carriers cd cut (fun _ : Unit => q)
    (fun _ => cq) (fun _ => fq) marks cm
  have vf : K.vertices.Finite := by
    rw [SimplicialComplex.vertices_eq]
    exact fin.biUnion fun s _ => s.finite_toSet
  obtain ⟨t,hwin,sep⟩ := pick (q '' K.vertices) (vf.image q)
  exact ⟨⟨K,J,fin,space,mf,carriers,q,cq,fq,fun s hs => aff s hs (),W,ow,cw,eq,δ,hd,small,t,
    fun i _ hx => safe ⟨(hwin i).1.le.trans hx.1,hx.2.trans (hwin i).2.1.le⟩,
    fun i x hx he => (hwin i).2.2 ⟨x,hx,he⟩,sep,
    l,r,lr,safe,fun i => ⟨(hwin i).1,(hwin i).2.1⟩⟩⟩

namespace MeasuredLevels

variable {κ : Type*} {marks : κ → Set R3} {D C : Set R3} {f g : R3 → ℝ}
  {old : Set ℝ} {a b : ℝ} {n : ℕ} (m : MeasuredLevels marks D C f g old a b n)

theorem measured_band (i : Fin n) {x : R3} (hx : x ∈ D) (level : m.height x = m.level i) :
    f x ∈ Ioo (m.level i-m.error) (m.level i+m.error) := by
  have h := m.approx x hx
  rw [level,Real.dist_eq,abs_lt] at h
  exact ⟨by linarith [h.2],by linarith [h.1]⟩

/-- Two ordered polygonal levels lie wholly on opposite sides of one true
level of the continuous measurement. -/
theorem dividing_level {i j : Fin n} (ij : i < j) :
    ∃ r ∈ Ioo a b, (∀ x ∈ D, m.height x = m.level i → f x < r) ∧
      ∀ x ∈ D, m.height x = m.level j → r < f x := by
  let r := ((m.level i+m.error)+(m.level j-m.error))/2
  have sep := m.separated i j ij
  have lo : m.level i+m.error < r := by dsimp [r]; linarith
  have hi : r < m.level j-m.error := by dsimp [r]; linarith
  have ordered (k : Fin n) : m.level k-m.error ≤ m.level k+m.error := by linarith [m.pos]
  have left := (m.window i (right_mem_Icc.mpr (ordered i))).1.1
  have right := (m.window j (left_mem_Icc.mpr (ordered j))).1.2
  exact ⟨r,⟨left.trans lo,hi.trans right⟩,fun x hx ht => (m.measured_band i hx ht).2.trans lo,
    fun x hx ht => hi.trans (m.measured_band j hx ht).1⟩

end MeasuredLevels
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
