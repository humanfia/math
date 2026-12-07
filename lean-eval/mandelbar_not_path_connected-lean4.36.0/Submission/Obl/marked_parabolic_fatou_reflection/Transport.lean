import Submission.Port.RealIrreducible
import Submission.Obl.marked_parabolic_fatou_reflection.Petal

-- v4.36 port: noncomputable section
noncomputable section


open Complex Filter Topology Set Metric
open scoped ComplexConjugate

namespace Submission.Obl.marked_parabolic_fatou_reflection

open normalized_fatou_coordinates_five

variable {G B : ℂ → ℂ} {e a z s : ℂ} {R1 : ℝ} {D : ℂ → Prop}

theorem differentiableAt_coord (ha : a ≠ 0) {w : ℂ} (hw : w ≠ z) :
    DifferentiableAt ℂ (coord a z s) w := (differentiableAt_kap ha hw).sub_const s

theorem differentiableAt_uncoord {u : ℂ} (hu : u + s ≠ 0) :
    DifferentiableAt ℂ (uncoord a z s) u :=
  (differentiableAt_kapInv hu).comp u (differentiableAt_id.add_const s)

namespace SymmetricPetal

variable (p : SymmetricPetal G B e R1 D) (ha : a ≠ 0)
variable (hp : ∀ u ∈ petal p.R, u + s ≠ 0)

def planeSource : Set ℂ := {w | w ≠ z ∧ coord a z s w ∈ p.source}

include ha in
theorem open_planeSource : IsOpen (p.planeSource (a := a) (z := z) (s := s)) := by
  have hcont : ContinuousOn (coord a z s) {w | w ≠ z} :=
    fun w hw => (differentiableAt_coord ha hw).continuousAt.continuousWithinAt
  exact hcont.isOpen_inter_preimage isOpen_ne p.open_source

include ha in
theorem diff_plane_forward : DifferentiableOn ℂ (fun w => phi G e (coord a z s w))
    (p.planeSource (a := a) (z := z) (s := s)) := by
  intro w hw
  have hφ := p.good.differentiableOn_phi.differentiableAt ((isOpen_petal p.R).mem_nhds hw.2.1)
  exact (hφ.comp w (differentiableAt_coord ha hw.1)).differentiableWithinAt

include hp in
theorem diff_plane_inverse : DifferentiableOn ℂ (fun ξ => uncoord a z s (p.χ ξ))
    {ξ : ℂ | p.H < ξ.re} := by
  intro ξ hξ
  have hχ := p.diff_inverse.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hξ)
  have hne := hp _ (p.inverse ξ hξ).1
  exact ((differentiableAt_uncoord (a := a) (z := z) hne).comp ξ hχ).differentiableWithinAt

/-- Transport the normalized half-plane chart back to the parabolic point. -/
noncomputable def planeChart : OpenPartialHomeomorph ℂ ℂ where
  toFun := fun w => phi G e (coord a z s w)
  invFun := fun ξ => uncoord a z s (p.χ ξ)
  source := p.planeSource
  target := {ξ : ℂ | p.H < ξ.re}
  map_source' := fun _ hw => hw.2.2
  map_target' := by
    intro ξ hξ
    have hne := hp _ (p.inverse ξ hξ).1
    exact ⟨uncoord_ne ha hne, by rw [coord_uncoord ha hne]; exact p.inverse_mem hξ⟩
  left_inv' := by
    intro w hw
    rw [p.left_inverse hw.2, uncoord_coord ha hw.1]
  right_inv' := by
    intro ξ hξ
    rw [coord_uncoord ha (hp _ (p.inverse ξ hξ).1), (p.inverse ξ hξ).2]
  open_source := p.open_planeSource ha
  open_target := isOpen_lt continuous_const Complex.continuous_re
  continuousOn_toFun := (p.diff_plane_forward ha).continuousOn
  continuousOn_invFun := (p.diff_plane_inverse hp).continuousOn

include ha hp in
theorem planeSource_eq_image : p.planeSource (a := a) (z := z) (s := s) =
    uncoord a z s '' p.source := by
  ext w
  constructor
  · intro hw
    exact ⟨coord a z s w, hw.2, uncoord_coord ha hw.1⟩
  · rintro ⟨u, hu, rfl⟩
    have hne := hp u hu.1
    exact ⟨uncoord_ne ha hne, by rw [coord_uncoord ha hne]; exact hu⟩

include ha hp in
theorem connected_planeSource : IsConnected (p.planeSource (a := a) (z := z) (s := s)) := by
  rw [p.planeSource_eq_image ha hp]
  apply p.connected_source.image
  intro u hu
  exact (differentiableAt_uncoord (hp u hu.1)).continuousAt.continuousWithinAt

theorem analytic_planeChart : AnalyticOnNhd ℂ (fun w => p.planeChart (z := z) ha hp w) (p.planeChart (z := z) ha hp).source :=
  (p.diff_plane_forward ha).analyticOnNhd (p.open_planeSource ha)

theorem analytic_planeChart_inverse :
    AnalyticOnNhd ℂ (fun ξ => (p.planeChart (z := z) ha hp).symm ξ) (p.planeChart (z := z) ha hp).target :=
  (p.diff_plane_inverse hp).analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)

include ha hp in
/-- Invariance under a map is preserved by the coordinate change. -/
theorem maps_plane {T : ℂ → ℂ} {L : ℂ → ℂ}
    (hL : ∀ u, L u = coord a z s (T (uncoord a z s u)))
    (hm : MapsTo L p.source p.source) :
    MapsTo T (p.planeSource (a := a) (z := z) (s := s)) (p.planeSource (a := a) (z := z) (s := s)) := by
  intro w hw
  have hmap := hm hw.2
  have heq : L (coord a z s w) = coord a z s (T w) := by
    rw [hL, uncoord_coord ha hw.1]
  have hne : T w ≠ z := by
    intro hbad
    have hh := hp _ hmap.1
    rw [heq, hbad] at hh
    simp only [coord, kap_self, zero_sub, neg_add_cancel, ne_eq, not_true_eq_false] at hh
  exact ⟨hne, heq ▸ hmap⟩

/-- Coordinate conjugacy of the odd return. -/
theorem plane_odd_return {T : ℂ → ℂ}
    (hG : ∀ u, G u = coord a z s (T (uncoord a z s u)))
    {w : ℂ} (hw : w ∈ (p.planeChart (z := z) ha hp).source) :
    p.planeChart (z := z) ha hp (T w) = conj (p.planeChart (z := z) ha hp w) + 1 / 2 := by
  change phi G e (coord a z s (T w)) = conj (phi G e (coord a z s w)) + 1 / 2
  have he := p.good.phi_G hw.2.1
  rwa [hG, uncoord_coord ha hw.1] at he

/-- Coordinate conjugacy of the reflection. -/
theorem plane_reflection {J : ℂ → ℂ}
    (hB : ∀ u, B u = coord a z s (J (uncoord a z s u)))
    {w : ℂ} (hw : w ∈ (p.planeChart (z := z) ha hp).source) :
    p.planeChart (z := z) ha hp (J w) = conj (p.planeChart (z := z) ha hp w) := by
  change phi G e (coord a z s (J w)) = conj (phi G e (coord a z s w))
  have he := p.reflection _ hw.2.1
  rwa [hB, uncoord_coord ha hw.1] at he

end SymmetricPetal

end Submission.Obl.marked_parabolic_fatou_reflection
