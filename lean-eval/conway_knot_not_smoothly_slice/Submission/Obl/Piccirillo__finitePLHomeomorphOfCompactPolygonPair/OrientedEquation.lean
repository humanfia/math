import Mathlib

open Set Function Filter Topology
open scoped ContDiff Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A positively oriented local equation contributes a nonnegative normal
derivative everywhere on the mark after multiplying it by a smooth cutoff. -/
private theorem positive_summand {S : Set E} {n : S → E} (cn : Continuous n)
    (x : S) {U : Set E} (oU : IsOpen U) (xu : x.val ∈ U) {f : E → ℝ}
    (sf : ContDiffOn ℝ ∞ f U) (zero : ∀ y ∈ S ∩ U, f y = 0)
    (pos : 0 < fderiv ℝ f x (n x)) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ y ∈ S, g y = 0) ∧
      (∀ y : S, 0 ≤ fderiv ℝ g y (n y)) ∧ 0 < fderiv ℝ g x (n x) := by
  have cp : ContinuousAt (fun y : S => fderiv ℝ f y (n y)) x :=
    (((sf.contDiffAt (oU.mem_nhds xu)).continuousAt_fderiv (by simp)).comp
      continuous_subtype_val.continuousAt).clm_apply cn.continuousAt
  obtain ⟨V,hV,sub⟩ := (mem_nhds_subtype S x {y : S | 0 < fderiv ℝ f y (n y)}).mp
    (cp (Ioi_mem_nhds pos))
  obtain ⟨β,supp,_,sβ,rangeβ,one⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (inter_mem (oU.mem_nhds xu) hV)
  let g (y : E) := β y * f y
  have off {y : E} (hy : y ∉ tsupport β) : g =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hy] with z hz
    have bz := image_eq_zero_of_notMem_tsupport hz
    simp [g,bz]
  have derivative (y : S) (hy : y.val ∈ tsupport β) :
      fderiv ℝ g y = β y • fderiv ℝ f y := by
    have yu := (supp hy).1
    have df := ((sf.contDiffAt (oU.mem_nhds yu)).differentiableAt (by simp)).hasFDerivAt
    have eq := (((sβ.differentiable (by simp)) y).hasFDerivAt.mul df).fderiv
    change fderiv ℝ (β * f) y = _
    simpa only [zero y ⟨y.2,yu⟩,zero_smul,add_zero,zero_add] using eq
  have supportX : x.val ∈ tsupport β := subset_tsupport β (by simpa only [mem_support,one] using one_ne_zero)
  refine ⟨g,contDiff_iff_contDiffAt.mpr (fun y => ?_),fun y ys => ?_,fun y => ?_,?_⟩
  · by_cases hy : y ∈ tsupport β
    · exact sβ.contDiffAt.mul (sf.contDiffAt (oU.mem_nhds (supp hy).1))
    · exact contDiffAt_const.congr_of_eventuallyEq (off hy)
  · by_cases hy : y ∈ tsupport β
    · simp [g,zero y ⟨ys,(supp hy).1⟩]
    · exact (off hy).self_of_nhds
  · by_cases hy : y.val ∈ tsupport β
    · rw [derivative y hy]
      exact mul_nonneg (rangeβ (mem_range_self y.val)).1 (le_of_lt (sub (show y ∈ _ from (supp hy).2)))
    · rw [(off hy).fderiv_eq]
      simp
  · simpa only [derivative x supportX,one,one_smul] using pos

/-- Consistently oriented local regular equations patch to a global smooth
function vanishing on the compact mark and regular at every point of it. -/
theorem patch_oriented_equations {S : Set E} (cs : IsCompact S) (n : S → E) (cn : Continuous n)
    (loc : ∀ x : S, ∃ (U : Set E) (f : E → ℝ), IsOpen U ∧ x.val ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      (∀ y ∈ S ∩ U, f y = 0) ∧ 0 < fderiv ℝ f x (n x)) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ y ∈ S, f y = 0) ∧ ∀ x : S, 0 < fderiv ℝ f x (n x) := by
  classical
  let : CompactSpace S := isCompact_iff_compactSpace.mp cs
  have piece (x : S) : ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ y ∈ S, g y = 0) ∧
      (∀ y : S, 0 ≤ fderiv ℝ g y (n y)) ∧ 0 < fderiv ℝ g x (n x) := by
    obtain ⟨U,f,oU,xu,sf,zero,pos⟩ := loc x
    exact positive_summand cn x oU xu sf zero pos
  choose g smooth zero nonneg positive using piece
  let V (i : S) := {y : S | 0 < fderiv ℝ (g i) y (n y)}
  have opened (i : S) : IsOpen (V i) := isOpen_lt continuous_const <|
    (((smooth i).continuous_fderiv (by simp)).comp continuous_subtype_val).clm_apply cn
  obtain ⟨T,cover⟩ := isCompact_univ.elim_finite_subcover V opened
    (fun y _ => mem_iUnion.mpr ⟨y,positive y⟩)
  refine ⟨fun y => ∑ i ∈ T, g i y, ContDiff.sum (fun i _ => smooth i),
    fun y hy => Finset.sum_eq_zero (fun i _ => zero i y hy),fun y => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (mem_univ y))
  obtain ⟨hiT,hi⟩ := mem_iUnion.mp hi
  rw [fderiv_fun_sum (fun i _ => (smooth i).differentiable (by simp) _)]
  simp only [sum_apply]
  exact Finset.sum_pos' (fun j _ => nonneg j y) ⟨i,hiT,hi⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
