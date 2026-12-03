import Submission.Obl.hs304_simply_connected_one_degree_torsion_hurewicz.CoverInduction
import Submission.Obl.hs304_simply_connected_cw_comparison
import Submission.Obl.hs304_cw_first_postnikov_stage
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy
import Submission.Obl.hs304_torsion_em_rational_acyclic
import Submission.Obl.hs304_acyclic_base_mapping_fiber_homology

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.hs304_simply_connected_one_degree_torsion_hurewicz

open Submission.Obl.hs304_rational_homology_flat_comparison
open Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.BasepointPath.HomotopyGroup
  (piMulEquiv)

private theorem torsion_along_equiv {G H : Type} [Group G] [Group H]
    (e : G ≃* H) (h : ∀ a : G, IsOfFinOrder a) (b : H) : IsOfFinOrder b := by
  exact (Function.Injective.isOfFinOrder_iff (f := e.symm.toMonoidHom)
    e.symm.injective).mp (h (e.symm b))

/-- An abstract integral homology equivalence also compares rational homology. -/
def rationalEquivOfIntegralEquiv (X Y : Type) [TopologicalSpace X]
    [TopologicalSpace Y] (n : ℕ)
    (e : IntegralHomology X n ≃ₗ[ℤ] IntegralHomology Y n) :
    RationalHomology X n ≃ₗ[ℚ] RationalHomology Y n :=
  (rationalHomologyEquiv X n).symm.trans
    (((rationalize.mapIso e.toModuleIso).toLinearEquiv).trans
      (rationalHomologyEquiv Y n))

/-- CW approximation and the first Postnikov stage remove one torsion group.
The two rational homology inputs ensure that this operation preserves rational
homology, while the accepted mapping-fiber theorem preserves higher homotopy. -/
theorem torsion_cover_step : TorsionCoverStep := by
  intro Z r hZ hlow ht
  letI := hZ
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Z)
  obtain ⟨W, cW, hT2, hW, hH, hP⟩ :=
    Submission.hs304_simply_connected_cw_comparison Z hZ
  letI := cW
  letI := hT2
  letI := hW
  have hWP : ∀ (k : ℕ) (w : W),
      Nonempty (HomotopyGroup.Pi (k + 2) W w ≃*
        HomotopyGroup.Pi (k + 2) Z z₀) := by
    intro k w
    obtain ⟨v, ⟨e⟩⟩ := hP k z₀
    exact ⟨(piMulEquiv (k + 1) (PathConnectedSpace.somePath w v)).trans e⟩
  have hWlow : ∀ (w : W) (i : ℕ), i < r →
      Subsingleton (HomotopyGroup.Pi (i + 2) W w) := by
    intro w i hi
    obtain ⟨e⟩ := hWP i w
    letI := hlow z₀ i hi
    exact e.injective.subsingleton
  have hWt : ∀ (w : W) (a : HomotopyGroup.Pi (r + 2) W w), IsOfFinOrder a := by
    intro w
    obtain ⟨e⟩ := hWP r w
    exact torsion_along_equiv e.symm (ht z₀)
  have hWH : ∀ q : ℕ, Nonempty
      (RationalHomology W (q + 1) ≃ₗ[ℚ] RationalHomology Z (q + 1)) := by
    intro q
    obtain ⟨e⟩ := hH (q + 1) (by omega)
    exact ⟨rationalEquivOfIntegralEquiv W Z (q + 1) e⟩
  obtain ⟨w₀, _⟩ := hP r z₀
  obtain ⟨B, f, hB, hBpi, hf⟩ :=
    Submission.hs304_cw_first_postnikov_stage W w₀ r hT2 ⟨cW⟩ hW hWlow
  letI := hB
  have hBt : ∀ (b : B) (a : HomotopyGroup.Pi (r + 2) B b), IsOfFinOrder a := by
    intro b
    let e := (MulEquiv.ofBijective
      (Submission.Lib.HS304HomotopyMaps.inducedMapHom (r + 1) w₀ f) hf).trans
      (piMulEquiv (r + 1) (PathConnectedSpace.somePath (f w₀) b))
    exact torsion_along_equiv e (hWt w₀)
  have hBQ := Submission.hs304_torsion_em_rational_acyclic B r hB hBpi hBt
  obtain ⟨y, hF, hFlow, hFP⟩ :=
    Submission.hs304_postnikov_mapping_fiber_homotopy W B w₀ r f
      hW hWlow hB hBpi hf
  refine ⟨{
    space := TopCat.of {p : W × ContinuousMap ↥unitInterval B //
      p.2 0 = f p.1 ∧ p.2 1 = f w₀}
    simplyConnected := hF
    lower := hFlow
    homology := ?_
    homotopy := ?_ }⟩
  · intro q
    obtain ⟨eF⟩ := Submission.hs304_acyclic_base_mapping_fiber_homology
      W B hW hB f w₀ hBQ q
    obtain ⟨eW⟩ := hWH q
    exact ⟨eF.trans eW⟩
  · intro k hk z
    obtain ⟨w, ⟨eW⟩⟩ := hP k z
    obtain ⟨eF⟩ := hFP (k + 1) w (by omega)
    exact ⟨y, ⟨eF.trans eW⟩⟩

end Submission.Obl.hs304_simply_connected_one_degree_torsion_hurewicz
