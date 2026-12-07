-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/DiffeomorphOrientationDichotomy.lean, DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/OppositeInvariance.lean, DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/OppositeInvarianceObstruction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Submission.DG.Topology.Manifold.OrientationDiffeomorphTransport
import Submission.DG.Topology.ThreeManifold.ConnectedSum.BallChartTransportConnected
import Submission.DG.Topology.ThreeManifold.ConnectedSum.FiniteLaws

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/DiffeomorphOrientationDichotomy.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology

namespace Diffeomorph

theorem preservesOrientation_or_preservesOrientation_opposite {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    [PreconnectedSpace N] (f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    (oM : DifferentialGeometry.ManifoldOrientation (𝓡 n) M n)
    (oN : DifferentialGeometry.ManifoldOrientation (𝓡 n) N n) :
    f.preservesOrientation oM oN ∨ f.preservesOrientation oM oN.opposite := by
  by_cases h : f.preservesOrientation oM oN
  · exact Or.inl h
  · simp only [Diffeomorph.preservesOrientation] at h
    push Not at h
    obtain ⟨x₀, hx₀⟩ := h
    have hcard : Fintype.card (Fin n) = Module.finrank ℝ (TangentSpace (𝓡 n) (f x₀)) := by
      change Fintype.card (Fin n) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
      simp
    have hfin : FiniteDimensional ℝ (TangentSpace (𝓡 n) (f x₀)) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
    have hneg : Orientation.map (Fin n)
        ((f.mfderivToContinuousLinearEquiv (by simp) x₀).toLinearEquiv)
        (oM.orientation x₀) = -oN.orientation (f x₀) :=
      (Orientation.ne_iff_eq_neg _ _ hcard).mp hx₀
    refine Or.inr (Diffeomorph.preservesOrientation_of_eq_at f oM oN.opposite x₀ ?_)
    rw [hneg, DifferentialGeometry.ManifoldOrientation.opposite_orientation]

end Diffeomorph
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/DiffeomorphOrientationDichotomy.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/OppositeInvariance.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u

def connectedSumOppositeInvariance : Prop :=
  (∀ X Y : ConnectedClosedOrientedManifold.{u} 3,
    Nonempty ((connectedSum X.opposite Y).toClosedOrientedManifold.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (connectedSum X Y).toClosedOrientedManifold.Carrier)) ∧
  (∀ X Y : ConnectedClosedOrientedManifold.{u} 3,
    Nonempty ((connectedSum X Y.opposite).toClosedOrientedManifold.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (connectedSum X Y).toClosedOrientedManifold.Carrier))

theorem connectedSumOppositeInvariance_of_transport
    (htransportL : ∀ X X' Y : ConnectedClosedOrientedManifold.{u} 3,
      Nonempty (X.toClosedOrientedManifold.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
        X'.toClosedOrientedManifold.Carrier) →
      Nonempty ((connectedSum X Y).toClosedOrientedManifold.Carrier
        ≃ₘ⟮𝓡 3, 𝓡 3⟯ (connectedSum X' Y).toClosedOrientedManifold.Carrier))
    (htransportR : ∀ X Y Y' : ConnectedClosedOrientedManifold.{u} 3,
      Nonempty (Y.toClosedOrientedManifold.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
        Y'.toClosedOrientedManifold.Carrier) →
      Nonempty ((connectedSum X Y).toClosedOrientedManifold.Carrier
        ≃ₘ⟮𝓡 3, 𝓡 3⟯ (connectedSum X Y').toClosedOrientedManifold.Carrier)) :
    connectedSumOppositeInvariance.{u} :=
  ⟨fun X Y => htransportL X.opposite X Y ⟨Diffeomorph.refl (𝓡 3) X.Carrier ∞⟩,
    fun X Y => htransportR X Y.opposite Y ⟨Diffeomorph.refl (𝓡 3) Y.Carrier ∞⟩⟩

theorem connectedSum_transport_left_of_oppositeInvariance
    (h : connectedSumOppositeInvariance.{u}) :
    ∀ X X' Y : ConnectedClosedOrientedManifold.{u} 3,
      Nonempty (X.toClosedOrientedManifold.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
        X'.toClosedOrientedManifold.Carrier) →
      Nonempty ((connectedSum X Y).toClosedOrientedManifold.Carrier
        ≃ₘ⟮𝓡 3, 𝓡 3⟯ (connectedSum X' Y).toClosedOrientedManifold.Carrier) := by
  intro X X' Y hX
  obtain ⟨Φ⟩ := hX
  rcases Diffeomorph.preservesOrientation_or_preservesOrientation_opposite
    Φ X.orientation X'.orientation with hΦ | hΦ
  · exact connectedSum_transport_left_holds X X' Y Φ hΦ
  · obtain ⟨f⟩ := connectedSum_transport_left_holds X X'.opposite Y Φ hΦ
    obtain ⟨g⟩ := h.1 X' Y
    exact ⟨f.trans g⟩

theorem connectedSum_transport_right_of_oppositeInvariance
    (h : connectedSumOppositeInvariance.{u}) :
    ∀ X Y Y' : ConnectedClosedOrientedManifold.{u} 3,
      Nonempty (Y.toClosedOrientedManifold.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
        Y'.toClosedOrientedManifold.Carrier) →
      Nonempty ((connectedSum X Y).toClosedOrientedManifold.Carrier
        ≃ₘ⟮𝓡 3, 𝓡 3⟯ (connectedSum X Y').toClosedOrientedManifold.Carrier) := by
  intro X Y Y' hY
  obtain ⟨Ψ⟩ := hY
  rcases Diffeomorph.preservesOrientation_or_preservesOrientation_opposite
    Ψ Y.orientation Y'.orientation with hΨ | hΨ
  · exact connectedSum_transport_right_holds X Y Y' Ψ hΨ
  · obtain ⟨f⟩ := connectedSum_transport_right_holds X Y Y'.opposite Ψ hΨ
    obtain ⟨g⟩ := h.2 X Y'
    exact ⟨f.trans g⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/OppositeInvariance.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/OppositeInvarianceObstruction.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u

def connectedSumOppositeSelfInvariance : Prop :=
  ∀ X : ConnectedClosedOrientedManifold.{u} 3,
    Nonempty ((connectedSum X.opposite X).toClosedOrientedManifold.Carrier
      ≃ₘ⟮𝓡 3, 𝓡 3⟯ (connectedSum X X).toClosedOrientedManifold.Carrier)

theorem connectedSumOppositeSelfInvariance_of_oppositeInvariance
    (h : connectedSumOppositeInvariance.{u}) : connectedSumOppositeSelfInvariance.{u} :=
  fun X => h.1 X X

theorem connectedSumOppositeSelfInvariance_of_transport
    (htransportL : ∀ X X' Y : ConnectedClosedOrientedManifold.{u} 3,
      Nonempty (X.toClosedOrientedManifold.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
        X'.toClosedOrientedManifold.Carrier) →
      Nonempty ((connectedSum X Y).toClosedOrientedManifold.Carrier
        ≃ₘ⟮𝓡 3, 𝓡 3⟯ (connectedSum X' Y).toClosedOrientedManifold.Carrier))
    (htransportR : ∀ X Y Y' : ConnectedClosedOrientedManifold.{u} 3,
      Nonempty (Y.toClosedOrientedManifold.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
        Y'.toClosedOrientedManifold.Carrier) →
      Nonempty ((connectedSum X Y).toClosedOrientedManifold.Carrier
        ≃ₘ⟮𝓡 3, 𝓡 3⟯ (connectedSum X Y').toClosedOrientedManifold.Carrier)) :
    connectedSumOppositeSelfInvariance.{u} :=
  connectedSumOppositeSelfInvariance_of_oppositeInvariance
    (connectedSumOppositeInvariance_of_transport htransportL htransportR)

theorem nonempty_diffeomorph_connectedSum_opposite_left_of_orientedDiffeomorph
    (X Y : ConnectedClosedOrientedManifold.{u} 3)
    (Φ : ClosedOrientedManifold.OrientedDiffeomorph
      X.opposite.toClosedOrientedManifold X.toClosedOrientedManifold) :
    Nonempty ((connectedSum X.opposite Y).toClosedOrientedManifold.Carrier
      ≃ₘ⟮𝓡 3, 𝓡 3⟯ (connectedSum X Y).toClosedOrientedManifold.Carrier) :=
  connectedSum_transport_left_holds X.opposite X Y Φ.1 Φ.2

theorem nonempty_diffeomorph_connectedSum_opposite_right_of_orientedDiffeomorph
    (X Y : ConnectedClosedOrientedManifold.{u} 3)
    (Φ : ClosedOrientedManifold.OrientedDiffeomorph
      Y.opposite.toClosedOrientedManifold Y.toClosedOrientedManifold) :
    Nonempty ((connectedSum X Y.opposite).toClosedOrientedManifold.Carrier
      ≃ₘ⟮𝓡 3, 𝓡 3⟯ (connectedSum X Y).toClosedOrientedManifold.Carrier) :=
  connectedSum_transport_right_holds X Y.opposite Y Φ.1 Φ.2

theorem nonempty_orientedDiffeomorph_standardThreeSphere_of_diffeomorph
    (Y : ConnectedClosedOrientedManifold.{u} 3)
    (h : Nonempty (Y.toClosedOrientedManifold.Carrier
      ≃ₘ⟮𝓡 3, 𝓡 3⟯
      standardThreeSphereLift.{u}.toClosedOrientedManifold.Carrier)) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph Y.toClosedOrientedManifold
      standardThreeSphereLift.{u}.toClosedOrientedManifold) := by
  obtain ⟨Φ⟩ := h
  by_cases hΦ : Φ.preservesOrientation Y.orientation standardThreeSphereLift.{u}.orientation
  · exact ⟨Φ, hΦ⟩
  · rcases Diffeomorph.preservesOrientation_or_preservesOrientation_opposite Φ Y.orientation
      standardThreeSphereLift.{u}.orientation with h' | h'
    · exact absurd h' hΦ
    · obtain ⟨τ⟩ := standardThreeSphereLift_orientationReversing_diffeomorph.{u}
      exact ⟨Φ.trans τ.1, Diffeomorph.preservesOrientation_trans h' τ.2⟩

theorem nonempty_diffeomorph_connectedSum_opposite_sphere_left
    (Y : ConnectedClosedOrientedManifold.{u} 3) :
    Nonempty ((connectedSum standardThreeSphereLift.{u}.opposite Y).toClosedOrientedManifold.Carrier
      ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (connectedSum standardThreeSphereLift.{u} Y).toClosedOrientedManifold.Carrier) := by
  obtain ⟨Φ⟩ := standardThreeSphereLift_orientationReversing_diffeomorph.{u}
  exact nonempty_diffeomorph_connectedSum_opposite_left_of_orientedDiffeomorph
    standardThreeSphereLift.{u} Y Φ

theorem nonempty_diffeomorph_connectedSum_opposite_sphere_right
    (X : ConnectedClosedOrientedManifold.{u} 3) :
    Nonempty ((connectedSum X standardThreeSphereLift.{u}.opposite).toClosedOrientedManifold.Carrier
      ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (connectedSum X standardThreeSphereLift.{u}).toClosedOrientedManifold.Carrier) := by
  obtain ⟨Φ⟩ := standardThreeSphereLift_orientationReversing_diffeomorph.{u}
  exact nonempty_diffeomorph_connectedSum_opposite_right_of_orientedDiffeomorph
    X standardThreeSphereLift.{u} Φ

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/OppositeInvarianceObstruction.lean ======
