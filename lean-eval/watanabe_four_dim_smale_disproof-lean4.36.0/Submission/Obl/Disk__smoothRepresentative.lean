import Submission.Obl.Disk__smoothRepresentative.Displacement
import Submission.Lib.DiffeomorphismLoops
import Submission.Lib.FixedDisk
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Topology.Homotopy.Path

/-!
# Smooth representatives of based loops

Approximate the displacement path by a smooth partition of unity times
finitely many of its values. Compactness supplies one convex neighborhood of
zero in which the straight-line homotopy stays in the diffeomorphism space.
-/

namespace Submission.Obl.Disk__smoothRepresentative

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Distributions
open Submission.Lib.FixedDisk Submission.Lib.DiffeomorphismLoops

local notation "V₄" => V 4
local notation "D" => 𝓓_{ball 4}(V₄, V₄)
local notation "I" => unitInterval

private theorem approximate_displacement (p : I → D) (hp : Continuous p)
    {S : Set D} (ho : IsOpen S) (hS : ∀ x, p x ∈ S) :
    ∃ g : ℝ → D, Continuous g ∧ ContDiff ℝ ∞ (fun z : ℝ × V₄ ↦ g z.1 z.2) ∧
      (∀ t, p (projIcc 0 1 zero_le_one t) = 0 → g t = 0) ∧
      ∀ (t : ℝ) (s : I), p (projIcc 0 1 zero_le_one t) +
        (s : ℝ) • (g t - p (projIcc 0 1 zero_le_one t)) ∈ S := by
  classical
  have small : ∀ᶠ d in 𝓝 (0 : D), ∀ u ∈ range p, u + d ∈ S :=
    (isCompact_range hp).eventually_forall_of_forall_eventually fun u ⟨x, hx⟩ ↦ by
      apply (continuous_snd.add continuous_fst).continuousAt.preimage_mem_nhds
      apply ho.mem_nhds
      simpa [← hx] using hS x
  obtain ⟨W, ⟨hW, hconv⟩, hWS⟩ :=
    (LocallyConvexSpace.convex_basis (𝕜 := ℝ) (0 : D)).mem_iff.mp small
  have h0 : (0 : D) ∈ interior W := mem_interior_iff_mem_nhds.mpr hW
  let U (i : I) := {x : I | p i - p x ∈ interior W} ∩ {x : I | p i ≠ 0 → p x ≠ 0}
  have hUo (i : I) : IsOpen (U i) := by
    apply IsOpen.inter (isOpen_interior.preimage (continuous_const.sub hp))
    by_cases h : p i = 0
    · simp [h]
    · have heq : {x : I | p i ≠ 0 → p x ≠ 0} = p ⁻¹' ({0} : Set D)ᶜ := by
        ext x
        simp [h]
      rw [heq]
      exact isClosed_singleton.isOpen_compl.preimage hp
  have hUc : (univ : Set I) ⊆ ⋃ i, U i := by
    intro x _
    exact mem_iUnion.mpr ⟨x, by simp [U, h0]⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hUo hUc
  let π := projIcc (0 : ℝ) 1 zero_le_one
  have hπ : Continuous π := continuous_projIcc
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ) isClosed_univ
    (fun i : T ↦ π ⁻¹' U i) (fun i ↦ (hUo i).preimage hπ) (by
      intro t _
      obtain ⟨i, hi, hit⟩ := mem_iUnion₂.mp (hT (mem_univ (π t)))
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hit⟩)
  have active (i : T) (t : ℝ) (ht : ρ i t ≠ 0) : π t ∈ U i :=
    hρ i (subset_tsupport (ρ i) ht)
  let g (t : ℝ) : D := ∑ i : T, ρ i t • p i
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · exact continuous_finsetSum _ fun i _ ↦ (ρ i).contMDiff.continuous.smul continuous_const
  · have heval (t : ℝ) (y : V₄) : g t y = ∑ i : T, ρ i t • p i y := by
      simp [g]
    simp_rw [heval]
    apply ContDiff.sum
    intro i _
    exact (((ρ i).contMDiff.contDiff).comp contDiff_fst).smul ((p i).contDiff.comp contDiff_snd)
  · intro t hp0
    apply Finset.sum_eq_zero
    intro i _
    by_cases ht : ρ i t = 0
    · rw [ht, zero_smul]
    · rw [not_ne_iff.mp (fun h ↦ (active i t ht).2 h hp0), smul_zero]
  · intro t s
    apply hWS (hconv.smul_mem_of_zero_mem (interior_subset h0) _ s.2) _ (mem_range_self (π t))
    have weights : ∑ i : T, ρ i t = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ t)
    have avg := hconv.finsum_mem (z := fun i : T ↦ p i - p (π t)) (fun i ↦ ρ.nonneg i t)
      (ρ.sum_eq_one (mem_univ t)) (fun i hi ↦ interior_subset (active i t hi).1)
    simpa only [finsum_eq_sum_of_fintype, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      weights, one_smul, g] using avg

/-- Represent any continuous based loop in the fixed disk by a smooth family,
up to homotopy preserving its endpoints. -/
theorem smoothRepresentative (p : Path (identity 4) (identity 4)) :
    ∃ (q : Path (identity 4) (identity 4)) (f : EuclideanLoop),
      p.Homotopic q ∧ ∀ t x, f.perm t x = eval (q t) x := by
  classical
  let u (t : I) := (p t).val
  have hu : Continuous u := continuous_subtype_val.comp p.continuous
  let S := range (Subtype.val : Space 4 → D)
  obtain ⟨g, hg, hgs, heq, hline⟩ := approximate_displacement u hu isOpen_diffeomorphismDisplacements
    (fun t ↦ show u t ∈ S from mem_range_self (p t))
  have hu0 : u 0 = 0 := congrArg Subtype.val p.source
  have hu1 : u 1 = 0 := congrArg Subtype.val p.target
  have endpoints : g 0 = 0 ∧ g 1 = 0 := by
    constructor
    · apply heq
      simpa using hu0
    · apply heq
      simpa using hu1
  have hadd (t : ℝ) : g t ∈ S := by simpa [S] using hline t 1
  have he (t : ℝ) : ∃ e : V₄ ≃ₘ[ℝ] V₄, ∀ x, e x = x + g t x := by
    obtain ⟨k, hk⟩ := hadd t
    rw [← hk]
    exact k.property
  choose e he using he
  have hforward : ContDiff ℝ ∞ (fun z : ℝ × V₄ ↦ e z.1 z.2) := by
    simpa only [he] using contDiff_snd.add hgs
  have hinverse := smooth_inverse_evaluation e hforward
  have restrict_smooth (F : ℝ × V₄ → V₄) (hF : ContDiff ℝ ∞ F) :
      ContMDiff ((𝓡∂ 1).prod (𝓡 4)) (𝓡 4) ∞
        (fun z : I × V₄ ↦ F ((z.1 : ℝ), z.2)) := by
    apply hF.contMDiff.comp
    exact ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space contMDiff_snd)
  let f : EuclideanLoop := {
    perm := fun t ↦ (e t).toEquiv
    smooth := restrict_smooth _ hforward
    smooth_inv := restrict_smooth _ hinverse
    at_zero := by ext y : 1; change e 0 y = y; simp [he, endpoints.1]
    at_one := by ext y : 1; change e 1 y = y; simp [he, endpoints.2] }
  let q : Path (identity 4) (identity 4) := {
    toFun := fun t ↦ ⟨g t, e t, he t⟩
    continuous_toFun := (hg.comp continuous_subtype_val).subtype_mk _
    source' := Subtype.ext endpoints.1
    target' := Subtype.ext endpoints.2 }
  refine ⟨q, f, ?_, fun t x ↦ he t x⟩
  let H (b : I × I) := u b.2 + (b.1 : ℝ) • (g b.2 - u b.2)
  have hH (b : I × I) : H b ∈ S := by simpa [H, S] using hline b.2 b.1
  have hcont : Continuous H := (hu.comp continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).smul
      ((hg.comp (continuous_subtype_val.comp continuous_snd)).sub (hu.comp continuous_snd)))
  have liftMem (b : I × I) : ∃ e : V₄ ≃ₘ[ℝ] V₄, ∀ y, e y = y + H b y := by
    obtain ⟨k, hk⟩ := hH b
    rw [← hk]
    exact k.property
  let G : C(I × I, Space 4) := ⟨fun b ↦ ⟨H b, liftMem b⟩, hcont.subtype_mk liftMem⟩
  refine ⟨{ toContinuousMap := G
            map_zero_left := fun t ↦ Subtype.ext (by change H (0, t) = u t; simp [H])
            map_one_left := fun t ↦ Subtype.ext (by change H (1, t) = g t; simp [H])
            prop' := ?_ }⟩
  intro t x hx
  rcases (show x = 0 ∨ x = 1 from hx) with rfl | rfl
  · apply Subtype.ext
    change u 0 + (t : ℝ) • (g 0 - u 0) = u 0
    simp [hu0, endpoints.1]
  · apply Subtype.ext
    change u 1 + (t : ℝ) • (g 1 - u 1) = u 1
    simp [hu1, endpoints.2]

end
end Submission.Obl.Disk__smoothRepresentative

theorem Submission.Disk.smoothRepresentative :
    ∀ p : Path (Submission.Lib.FixedDisk.identity 4) (Submission.Lib.FixedDisk.identity 4),
    ∃ (q : Path (Submission.Lib.FixedDisk.identity 4) (Submission.Lib.FixedDisk.identity 4))
      (f : Submission.Lib.DiffeomorphismLoops.EuclideanLoop),
      p.Homotopic q ∧ ∀ t x, f.perm t x = Submission.Lib.FixedDisk.eval (q t) x :=
  Submission.Obl.Disk__smoothRepresentative.smoothRepresentative
