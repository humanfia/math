-- Adapted from: here:o019
import Submission.Lib.FloerMinmax

/-! Support and filtration of a continued class. A label can have several lifts
in a free chain module, including infinitely many lifts under deck translations.
Their action is measured on the finite set of geometric labels. -/

noncomputable section

namespace Submission.Lib.FloerChainAlgebra

open Submission.Lib.FloerMinmax Set

variable {R ι κ G H : Type*} [Ring R] [Finite G] [Finite H]

/-- The supports of all cycles homologous to `z`, after recording the geometric
label of every basis vector occurring in a cycle. -/
def classOfChains (label : ι → G) (B : Submodule R (ι →₀ R)) (z : ι →₀ R)
    (hz : z ∉ B) (action : G → ℝ) : FilteredClass G := by
  classical
  exact {
    action := action
    supports := (fun v : ι →₀ R => v.support.image label) '' {v | v - z ∈ B}
    represented := ⟨_, z, by simp, rfl⟩
    nonzero := by
      rintro _ ⟨v, hv, rfl⟩
      apply Finset.Nonempty.image
      apply Finsupp.support_nonempty_iff.mpr
      rintro rfl
      exact hz (by simpa using hv)
    finiteSpectrum := toFinite _
  }

private theorem exists_source_of_mem_support (L : (ι →₀ R) →ₗ[R] (κ →₀ R))
    (v : ι →₀ R) {j : κ} (hj : j ∈ (L v).support) :
    ∃ i ∈ v.support, j ∈ (L (Finsupp.single i 1)).support := by
  classical
  by_contra! h
  have hv : v = ∑ i ∈ v.support, v i • Finsupp.single i (1 : R) := by
    simpa only [Finsupp.sum, Finsupp.smul_single', mul_one] using (Finsupp.sum_single v).symm
  apply Finsupp.mem_support_iff.mp hj
  conv_lhs => rw [hv, map_sum]
  simp only [map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  exact Finset.sum_eq_zero fun i hi => by simp [Finsupp.notMem_support_iff.mp (h i hi)]

/-- A chain map carrying one class to another, with each nonzero matrix entry
increasing action by at most `η`, gives filtration-small continuation. -/
theorem continuesTo_of_chainMap {source : ι → G} {target : κ → H}
    {B : Submodule R (ι →₀ R)} {B' : Submodule R (κ →₀ R)}
    {z : ι →₀ R} {z' : κ →₀ R} (hz : z ∉ B) (hz' : z' ∉ B')
    (a : G → ℝ) (a' : H → ℝ) (L : (ι →₀ R) →ₗ[R] (κ →₀ R))
    (hB : B ≤ B'.comap L) (hzL : L z - z' ∈ B') {η : ℝ}
    (hc : ∀ i j, j ∈ (L (Finsupp.single i 1)).support →
      a' (target j) ≤ a (source i) + η) :
    (classOfChains source B z hz a).ContinuesTo (classOfChains target B' z' hz' a') η := by
  classical
  rintro ⟨_, v, hv, rfl⟩
  have hLv : L v - z' ∈ B' := by
    have h₁ : L (v - z) ∈ B' := hB hv
    rw [map_sub] at h₁
    simpa only [sub_add_sub_cancel] using B'.add_mem h₁ hzL
  let w := (L v).support.image target
  have hw : w ∈ (classOfChains target B' z' hz' a').supports := ⟨L v, hLv, rfl⟩
  refine ⟨⟨w, hw⟩, Finset.sup'_le _ _ ?_⟩
  intro point hp
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨i, hi, hij⟩ := exists_source_of_mem_support L v hj
  exact (hc i j hij).trans (add_le_add_left
    (Finset.le_sup' a (Finset.mem_image_of_mem source hi)) η)

end Submission.Lib.FloerChainAlgebra
