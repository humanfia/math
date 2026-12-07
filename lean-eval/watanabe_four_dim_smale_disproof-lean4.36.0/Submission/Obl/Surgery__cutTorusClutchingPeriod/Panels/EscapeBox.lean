import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.EscapeFlux

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, EscapeBox.lean. -/

/-!
# Rectangular charts cover the infinity end

On each compact auxiliary box the exterior inequalities hold on every
face whose coordinate divides the escaping radius. Narrow rectangular
neighborhoods of those faces suffice. The escaping position is bounded on
the compact complement because its denominator there is positive.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open Function Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CylinderSector

variable (s : CylinderSector (Coord 19)) {a f : Fin 4} (af : a ≠ f)
variable {p q : SmoothLoop} (H : SmoothFamily p q)

private theorem exists_face_width {lo hi : Coord 19} {R : ℝ} (slots : Fin 3 ↪ Fin 19)
    (hr : ∀ x l, s.ratios x l = x (slots l)) (hK : ∀ x ∈ Icc lo hi, s.valid x)
    {k : Fin 3} (hk : k ∈ s.radialIndices af) : ∃ ε > (0 : ℝ), ∀ x ∈ Icc lo hi,
    x (slots k) ≤ ε → s.escapeGood af H R x := by
  let G := interior {x | s.escapeGood af H R x}
  let K := Icc lo hi ∩ Gᶜ
  have hcomp : IsCompact K := isCompact_Icc.inter_right isOpen_interior.isClosed_compl
  have hpos (x) (hx : x ∈ K) : 0 < x (slots k) := by
    have hval := hK x hx.1
    have hnn : 0 ≤ x (slots k) := hr x k ▸ hval.2.2 k
    apply hnn.lt_of_ne
    intro hz
    have hzero : s.ratios x k = 0 := (hr x k).trans hz.symm
    have hgood := s.escapeGood_zero af H R hval (s.scale_on_radial_face af hk hzero)
    exact hx.2 (mem_interior_iff_mem_nhds.mpr (s.eventually_escapeGood af H hval hgood))
  obtain ⟨d,hd,hmin⟩ := hcomp.exists_forall_le' (continuous_apply (slots k)).continuousOn hpos
  refine ⟨d/2,half_pos hd,?_⟩
  intro x hx hsmall
  by_contra hbad
  have hnot : x ∉ G := fun h ↦ hbad (interior_subset h)
  linarith [hmin x ⟨hx,hnot⟩]

/-- The widths and bound are uniform on one compact chart. Each width
also controls simultaneous collisions of any other vertices. -/
theorem escape_widths (R : ℝ) {lo hi : Coord 19} (slots : Fin 3 ↪ Fin 19)
    (hr : ∀ x l, s.ratios x l = x (slots l)) (hK : ∀ x ∈ Icc lo hi, s.valid x)
    (hhi : ∀ k, 0 < hi (slots k)) : ∃ (ε : Fin 3 → ℝ) (M : ℝ),
    (∀ k, 0 < ε k ∧ ε k ≤ hi (slots k)) ∧
    (∀ k ∈ s.radialIndices af, ∀ x ∈ Icc lo hi, x (slots k) ≤ ε k → s.escapeGood af H R x) ∧
    ∀ x ∈ Icc lo hi, M < ‖s.escapePoint af x‖ → ∃ k ∈ s.radialIndices af, x (slots k) < ε k := by
  classical
  have hwidth (k : Fin 3) : ∃ d : ℝ, (0 < d ∧ d ≤ hi (slots k)) ∧
      (k ∈ s.radialIndices af → ∀ x ∈ Icc lo hi, x (slots k) ≤ d → s.escapeGood af H R x) := by
    by_cases hk : k ∈ s.radialIndices af
    · obtain ⟨w,hw,hgood⟩ := s.exists_face_width af H (R := R) slots hr hK hk
      exact ⟨min w (hi (slots k)),⟨lt_min hw (hhi k),min_le_right ..⟩,fun _ x hx h ↦ hgood x hx (h.trans (min_le_left ..))⟩
    · exact ⟨hi (slots k),⟨hhi k,le_rfl⟩,fun hm ↦ (hk hm).elim⟩
  choose ε hε hgood using hwidth
  let K : Set (Coord 19) := Icc lo hi ∩ {x | ∀ k ∈ s.radialIndices af, ε k ≤ x (slots k)}
  have hcomp : IsCompact K := by
    apply isCompact_Icc.inter_right
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const (continuous_apply (slots k))
  have hcont : ContinuousOn (s.escapePoint af) K := by
    intro x hx
    have hscale : 0 < s.scale af x := by
      rw [s.scale_product]
      exact Finset.prod_pos fun k hk ↦ (hε k).1.trans_le (hr x k ▸ hx.2 k hk)
    exact (s.smoothAt_escapePoint af (hK x hx.1) hscale).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨ε,M,hε,hgood,?_⟩
  intro x hx hfar
  by_contra hn
  push Not at hn
  exact hfar.not_ge (hM x ⟨hx,hn⟩)

end CylinderSector

/-- Replace just one upper radial bound by a smaller positive width. -/
def narrowUpper (D : ℝ) (k : Fin 3) (d : ℝ) : Coord 19 :=
  update (cylinderUpper D) (cylinderRatioSlots k) d

theorem narrowUpper_le {D d : ℝ} (k : Fin 3) (hd : d ≤ D) : narrowUpper D k d ≤ cylinderUpper D := by
  intro i
  by_cases hi : i = cylinderRatioSlots k
  · simpa [narrowUpper,hi] using hd
  · simp [narrowUpper,hi]

theorem narrow_openBox {D d : ℝ} {k : Fin 3} {x : Coord 19}
    (hx : x ∈ openBox (cylinderLower D) (cylinderUpper D)) (hw : x (cylinderRatioSlots k) < d) :
    x ∈ openBox (cylinderLower D) (narrowUpper D k d) := by
  intro i _
  refine ⟨(hx i trivial).1,?_⟩
  by_cases hi : i = cylinderRatioSlots k
  · simpa [hi,narrowUpper] using hw
  · simpa [narrowUpper,hi] using (hx i trivial).2

theorem narrow_openBox_subset {D d : ℝ} (k : Fin 3) (hd : d ≤ D) :
    openBox (cylinderLower D) (narrowUpper D k d) ⊆ openBox (cylinderLower D) (cylinderUpper D) :=
  fun _ hx i _ ↦ ⟨(hx i trivial).1,(hx i trivial).2.trans_le (narrowUpper_le k hd i)⟩

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
