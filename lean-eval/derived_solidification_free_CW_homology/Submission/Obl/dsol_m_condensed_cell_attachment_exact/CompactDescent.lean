-- Adapted from o003, x0033 commit 0f19d57.
import Mathlib
import ChallengeDeps

/-! Descent for light condensed sets associated to compact metrizable spaces. -/

set_option linter.style.haveILetI false

noncomputable section

namespace Submission.Obl.dsol_m_condensed_cell_attachment_exact

open CategoryTheory CategoryTheory.Limits Topology

/-- Every compact metrizable space, including the empty space, admits a
surjection from a light profinite space. -/
theorem exists_lightProfinite_cover (X : Type) [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] :
    ∃ (S : LightProfinite.{0}) (p : C(S, X)), Function.Surjective p := by
  classical
  by_cases hX : Nonempty X
  · letI := hX
    letI := TopologicalSpace.metrizableSpaceMetric X
    obtain ⟨p, hp, hs⟩ := exists_nat_bool_continuous_surjective_of_compact X
    exact ⟨LightProfinite.of (ℕ → Bool), ⟨p, hp⟩, hs⟩
  · haveI : IsEmpty X := not_nonempty_iff.mp hX
    exact ⟨LightProfinite.of PEmpty.{1}, ⟨PEmpty.elim, continuous_of_discreteTopology⟩,
      fun x ↦ isEmptyElim x⟩

/-- A map from a light profinite space has a lift through a compact metrizable
map after a light profinite cover of its pullback. -/
theorem exists_lightProfinite_pullback_cover {X Y : TopCat.{0}}
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [T2Space Y]
    (p : X ⟶ Y) (S : LightProfinite.{0}) (y : C(S, Y)) :
    ∃ (T : LightProfinite.{0}) (φ : T ⟶ S) (x : C(T, X)),
      (∀ t, p (x t) = y (φ t)) ∧
      (∀ (a : X) (s : S), p a = y s → ∃ t, φ t = s) := by
  let P := {z : X × S | p z.1 = y z.2}
  have hP : IsClosed {z : X × S | p z.1 = y z.2} :=
    isClosed_eq (p.hom.continuous.comp continuous_fst) (y.continuous.comp continuous_snd)
  haveI : CompactSpace P := isCompact_iff_compactSpace.mp hP.isCompact
  obtain ⟨T, q, hq⟩ := exists_lightProfinite_cover P
  let φ : T ⟶ S := CompHausLike.ofHom _
    ⟨fun t ↦ (q t).1.2, continuous_snd.comp (continuous_subtype_val.comp q.continuous)⟩
  let x : C(T, X) :=
    ⟨fun t ↦ (q t).1.1, continuous_fst.comp (continuous_subtype_val.comp q.continuous)⟩
  refine ⟨T, φ, x, fun t ↦ (q t).2, ?_⟩
  · intro a s ha
    obtain ⟨t, ht⟩ := hq ⟨(a, s), ha⟩
    exact ⟨t, congrArg (fun z : P ↦ z.1.2) ht⟩

/-- A surjection from a compact metrizable space to a Hausdorff space induces
an epimorphism of light condensed sets. -/
theorem epi_toLightCondSet_of_surjective {X Y : TopCat.{0}}
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [T2Space Y]
    (p : X ⟶ Y) (hp : Function.Surjective p) :
    Epi (topCatToLightCondSet.map p) := by
  rw [LightCondSet.epi_iff_locallySurjective_on_lightProfinite]
  intro S y
  change C(S, Y) at y
  obtain ⟨T, φ, x, hw, hφ⟩ := exists_lightProfinite_pullback_cover p S y
  refine ⟨T, φ, ?_, x, ?_⟩
  · intro s
    obtain ⟨a, ha⟩ := hp (y s)
    exact hφ a s ha
  · apply ContinuousMap.ext
    intro t
    exact hw t

end Submission.Obl.dsol_m_condensed_cell_attachment_exact
