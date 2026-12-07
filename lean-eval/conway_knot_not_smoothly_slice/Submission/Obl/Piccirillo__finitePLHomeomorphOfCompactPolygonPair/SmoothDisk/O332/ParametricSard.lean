import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.LocalSard
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SubmersionChart
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.ZeroProjection

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Module
open scoped Topology ContDiff
variable {A X F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_parametric_exceptional_set, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ParametricSard.lean:17-64, lib 73afa41051ce.
/-- Nonregular fibers lie in an exceptional set of strictly smaller Hausdorff
dimension, unless this exceptional set is empty. -/
theorem exists_parametric_exceptional_set {f : (A × X) → F} {W : Set (A × X)}
    (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    (hsub : ∀ x ∈ W, f x = 0 → Surjective (fderiv ℝ f x)) :
    ∃ B : Set A, (B = ∅ ∨ dimH B < finrank ℝ A) ∧
      Bᶜ ⊆ {a : A | ∀ u : X, (a, u) ∈ W → f (a, u) = 0 →
        Surjective (fderiv ℝ (fun v : X => f (a, v)) u)} := by
  classical
  let Z : Set (A × X) := {x | x ∈ W ∧ f x = 0}
  have hc (z : Z) := exists_submersion_chart hW hf z.property.1
    (hsub z z.property.1 z.property.2)
  choose p e he heW heq hes hei using hc
  have hcover : Z ⊆ ⋃ z : Z, (e z).source := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, he ⟨x, hx⟩⟩
  obtain ⟨r, hr, hrc⟩ := (HereditarilyLindelofSpace.isLindelof Z).elim_countable_subcover
    (fun z : Z => (e z).source) (fun z => (e z).open_source) hcover
  letI : Countable r := hr.to_subtype
  let G : r → (A × X) → A := fun i => zeroProjection (p i.val) (e i.val)
  let S : r → Set (A × X) := fun i => {v | (p i.val v, (0 : F)) ∈ (e i.val).target ∧
    ¬ Surjective (fderiv ℝ (G i) v)}
  have hdim : finrank ℝ A ≤ finrank ℝ (A × X) := by
    rw [finrank_prod]
    omega
  have hGc : ∀ i v, v ∈ S i → ContDiffAt ℝ ∞ (G i) v := by
    intro i v hv
    exact contDiffAt_zeroProjection (hei i.val) hv.1
  refine ⟨⋃ i, G i '' S i, ?_, ?_⟩
  · rcases (⋃ i, G i '' S i).eq_empty_or_nonempty with he | hn
    · exact Or.inl he
    · exact Or.inr (dimH_iUnion_critical_images_lt_local hdim hGc (fun i v hv => hv.2) hn)
  intro a ha u hu hfu
  by_contra hbad
  have hxZ : (a, u) ∈ Z := ⟨hu, hfu⟩
  obtain ⟨z, hz, hxe⟩ := mem_iUnion₂.mp (hrc hxZ)
  let i : r := ⟨z, hz⟩
  let v : A × X := (a, u) - z.val
  have hex : e z (a, u) = (p z v, 0) := by
    rw [heq, map_sub, hfu]
  have hvt : (p z v, (0 : F)) ∈ (e z).target := hex ▸ (e z).map_source hxe
  have hcrit : ¬ Surjective (fderiv ℝ (G i) v) :=
    zeroProjection_not_surjective hW hf (heW z) (heq z) (hei z) hxe hfu
      (hsub (a, u) hu hfu) hbad
  have hGv : G i v = a := by
    change ((e z).symm (p z v, (0 : F))).1 = a
    rw [← hex, (e z).left_inv hxe]
  exact ha (mem_iUnion.mpr ⟨i, v, ⟨hvt, hcrit⟩, hGv⟩)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
