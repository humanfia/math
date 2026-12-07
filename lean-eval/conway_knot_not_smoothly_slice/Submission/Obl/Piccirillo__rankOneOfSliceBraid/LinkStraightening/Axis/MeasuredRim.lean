-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/MeasuredRim.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SetwiseRim
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.MeasuredShell

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter LeanEval.KnotTheory BallPlaneFrame
open scoped Topology

/-- A regular level cannot hit the original polar connector at any larger
true radius in the measured shell. -/
theorem MeasurableShell.lower_level_avoids_axis {h : R3 ≃ₜ R3} (S : MeasurableShell h) {n : ℕ}
    (m : MeasuredLevels S.marks S.mesh.space (polarMark h S.width) (fun y => ‖h.symm y‖)
      S.radius S.vertexRadii (1-S.width) 1 n) (i : Fin n) {f : ℝ → R3}
    (mf : MapsTo f (Icc 0 1) (m.K.space ∩ m.height ⁻¹' {m.level i}))
    {b : ℝ} (hb : b ≤ 1) :
    Disjoint (f '' Icc 0 1) ((h ∘ axialPoint) '' {t | |t| ∈ Ioc (m.level i) b}) := by
  have win := (m.window i (show m.level i ∈ Icc _ _ from ⟨by linarith [m.pos],by linarith [m.pos]⟩)).1
  apply disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ ⟨s,hs,eq⟩
  have bounds : |s| ∈ Icc (1-S.width) (1+S.width) :=
    ⟨win.1.le.trans hs.1.le,by linarith [hs.2,S.bounds.1]⟩
  have height := measured_axial_height m S.agrees bounds
  change h (axialPoint s) = f u at eq
  rw [eq,show m.height (f u) = m.level i from (mf hu).2] at height
  exact hs.1.ne height

/-- Two ordered levels on the actual measured shell determine a true
separating radius. At that radius a setwise chart of their rim with the
two marked germs gives the requested rectangular comparison. -/
theorem MeasurableShell.radius_of_rim_pair {h : R3 ≃ₜ R3} (S : MeasurableShell h) {n : ℕ}
    (m : MeasuredLevels S.marks S.mesh.space (polarMark h S.width) (fun y => ‖h.symm y‖)
      S.radius S.vertexRadii (1-S.width) 1 n) {i j : Fin n} (ij : i < j)
    (f g : ℝ → R3) (cf : Continuous f) (fi : InjOn f (Icc 0 1)) (poly : TraceFormulasOn f (Icc 0 1))
    (fl : f 0 = h (axialPoint (-(m.level i)))) (fr : f 1 = h (axialPoint (m.level i)))
    (gr : g 1 = h (axialPoint (m.level j)))
    (mf : MapsTo f (Icc 0 1) (m.K.space ∩ m.height ⁻¹' {m.level i}))
    (mg : MapsTo g (Icc 0 1) (m.K.space ∩ m.height ⁻¹' {m.level j}))
    (tails : TraceFormulasOn (h ∘ axialPoint) {t | |t| ∈ Icc (1-S.width) 1}) :
    ∃ r ∈ Ioo (1-S.width) 1, r ∈ Ioo (m.level i) (m.level j) ∧
      ∀ Q : R3 ≃ₜ R3,
        Q '' modelRectangle = polarRim h (m.level i) (m.level j) (f '' Icc 0 1) (g '' Icc 0 1) →
        (⇑Q =ᶠ[𝓝 (axialPoint (-1))] fun x => h (r • x)) →
        (⇑Q =ᶠ[𝓝 (axialPoint 1)] fun x => h (r • x)) →
        Nonempty (MarkedRectangleAt h r) := by
  obtain ⟨r,hr,low,high⟩ := m.dividing_level ij
  have center (k : Fin n) : m.level k ∈ Ioo (1-S.width) 1 :=
    (m.window k (show m.level k ∈ Icc _ _ from ⟨by linarith [m.pos],by linarith [m.pos]⟩)).1
  have pos (k : Fin n) : 0 < m.level k := (sub_pos.mpr S.bounds.2).trans (center k).1
  have inner : ∀ y ∈ f '' Icc 0 1, ‖h.symm y‖ < r := by
    rintro _ ⟨u,hu,rfl⟩
    exact low _ (m.space ▸ (mf hu).1) (mf hu).2
  have outer : ∀ y ∈ g '' Icc 0 1, r < ‖h.symm y‖ := by
    rintro _ ⟨u,hu,rfl⟩
    exact high _ (m.space ▸ (mg hu).1) (mg hu).2
  have ir : m.level i < r := by
    have lt := inner _ (mem_image_of_mem f (right_mem_Icc.mpr zero_le_one))
    rwa [fr,h.symm_apply_apply,axial_norm,abs_of_pos (pos i)] at lt
  have rj : r < m.level j := by
    have lt := outer _ (mem_image_of_mem g (right_mem_Icc.mpr zero_le_one))
    rwa [gr,h.symm_apply_apply,axial_norm,abs_of_pos (pos j)] at lt
  have apart := S.lower_level_avoids_axis m i mf hr.2.le
  obtain ⟨G,F⟩ := tails
  have aff : TraceFormulasOn (h ∘ axialPoint) {s | |s| ∈ Icc (m.level i) r} :=
    ⟨G,fun s hs => F s ⟨(center i).1.le.trans hs.1,hs.2.trans hr.2.le⟩⟩
  exact ⟨r,hr,⟨ir,rj⟩,fun Q rim left right => marked_rectangle_of_setwise_rim h Q (pos i)
    ir rj.le f cf fi poly fl fr apart aff inner outer rim left right⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
