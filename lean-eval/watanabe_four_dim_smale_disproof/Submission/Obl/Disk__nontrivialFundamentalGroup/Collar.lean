import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Tactic
import Submission.Lib.FixedDisk

/-!
# Passing between closed-disk support and a boundary collar

The fixed-disk displacement topology can be tested by joint continuity of every
spatial derivative, because all the displacements have the same compact support.
Thus conjugation by a positive scalar dilation varies continuously with both
the scalar and the diffeomorphism.
-/

namespace Submission.Obl.Disk__nontrivialFundamentalGroup

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff Distributions BoundedContinuousFunction
open Submission.Lib.FixedDisk

/-- With a fixed compact support, joint continuity of the spatial derivatives
is equivalent to continuity of the family in the smooth displacement topology. -/
theorem continuous_iff_joint_iteratedFDeriv
    {P E F : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : TopologicalSpace.Compacts E}
    (u : P → 𝓓_{K}(E, F)) :
    Continuous u ↔ ∀ j : ℕ, Continuous (fun z : P × E ↦ iteratedFDeriv ℝ j (u z.1) z.2) := by
  rw [ContDiffMapSupportedIn.continuous_iff_comp]
  apply forall_congr'
  intro j
  let d := ContDiffMapSupportedIn.structureMapCLM (E := E) (F := F) (K := K) ℝ ⊤ j ∘ u
  have hd (p : P) (x : E) : d p x = iteratedFDeriv ℝ j (u p) x :=
    congrFun (ContDiffMapSupportedIn.structureMapCLM_top_apply ℝ (u p)) x
  change Continuous d ↔ _
  simp_rw [← hd]
  constructor
  · intro h
    exact (h.comp continuous_fst).eval continuous_snd
  · intro h
    rw [continuous_iff_continuousAt]
    intro p
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let W := {z : P × E | dist (d z.1 z.2) (d p z.2) < ε / 2}
    have hW : IsOpen W :=
      isOpen_lt (h.dist ((d p).continuous.comp continuous_snd)) continuous_const
    have hsub : {p} ×ˢ (K : Set E) ⊆ W := by
      rintro ⟨q, x⟩ ⟨(rfl : q = p), _⟩
      change dist (d q x) (d q x) < ε / 2
      simpa using half_pos hε
    obtain ⟨U, V, hU, _, hpU, hKV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton K.isCompact hW hsub
    filter_upwards [hU.mem_nhds (singleton_subset_iff.mp hpU)] with q hq
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply (BoundedContinuousFunction.dist_le (half_pos hε).le).2
    intro x
    by_cases hx : x ∈ K
    · exact (hUV (Set.mk_mem_prod hq (hKV hx)) : dist _ _ < _).le
    · simp only [hd, (u q).iteratedFDeriv_zero_on_compl hx,
        (u p).iteratedFDeriv_zero_on_compl hx, dist_self]
      exact (half_pos hε).le

/-- Conjugation by the dilation of factor `s`. The upper bound on `s` keeps
the support inside the closed unit disk. -/
def dilate {n : ℕ} (s : Ioc (0 : ℝ) 1) (g : Space n) : Space n := by
  let u : 𝓓_{ball n}(V n, V n) :=
    ⟨fun x ↦ (s : ℝ) • g.val ((s : ℝ)⁻¹ • x),
      (g.val.contDiff.comp (contDiff_id.const_smul _)).const_smul _, by
        intro x hx
        have hx' : 1 < ‖x‖ := by simpa [ball, dist_zero_right] using hx
        have hbig : 1 < ‖(s : ℝ)⁻¹ • x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr s.2.1), ← div_eq_inv_mul]
          exact (one_lt_div s.2.1).mpr (s.2.2.trans_lt hx')
        have hout : (s : ℝ)⁻¹ • x ∉ ball n := by
          change _ ∉ Metric.closedBall 0 1
          simpa [dist_zero_right] using hbig
        simp [g.val.zero_on_compl hout]⟩
  refine ⟨u, ?_⟩
  obtain ⟨e, he⟩ := g.property
  let a : V n ≃ₘ[ℝ] V n :=
    ((LinearEquiv.smulOfUnit (M := V n) (Units.mk0 (s : ℝ) s.2.1.ne')).toContinuousLinearEquiv).toDiffeomorph
  refine ⟨(a.symm.trans e).trans a, fun x ↦ ?_⟩
  change (s : ℝ) • e ((s : ℝ)⁻¹ • x) = x + (s : ℝ) • g.val ((s : ℝ)⁻¹ • x)
  rw [he, smul_add, smul_smul, mul_inv_cancel₀ s.2.1.ne', one_smul]

theorem dilate_apply {n : ℕ} (s : Ioc (0 : ℝ) 1) (g : Space n) (x : V n) :
    (dilate s g).val x = (s : ℝ) • g.val ((s : ℝ)⁻¹ • x) := rfl

/-- Positive dilation is jointly continuous in the fixed-support smooth topology. -/
theorem continuous_dilate (n : ℕ) :
    Continuous (fun z : Ioc (0 : ℝ) 1 × Space n ↦ dilate z.1 z.2) := by
  rw [continuous_induced_rng]
  change Continuous (fun z : Ioc (0 : ℝ) 1 × Space n ↦ (dilate z.1 z.2).val)
  apply (continuous_iff_joint_iteratedFDeriv _).2
  intro j
  have hD := (continuous_iff_joint_iteratedFDeriv (fun g : Space n ↦ g.val)).1
    continuous_subtype_val j
  have hder (s : Ioc (0 : ℝ) 1) (g : Space n) (x : V n) :
      iteratedFDeriv ℝ j (dilate s g).val x =
      (s : ℝ) • ((s : ℝ)⁻¹ ^ j • iteratedFDeriv ℝ j g.val ((s : ℝ)⁻¹ • x)) := by
    have hg : ContDiff ℝ j g.val := g.val.contDiff.of_le (by simp)
    change iteratedFDeriv ℝ j (fun y ↦ (s : ℝ) • g.val ((s : ℝ)⁻¹ • y)) x = _
    have hg' : ContDiff ℝ j (fun y ↦ g.val ((s : ℝ)⁻¹ • y)) :=
      hg.comp (contDiff_id.const_smul _)
    rw [iteratedFDeriv_const_smul_apply' hg'.contDiffAt,
      iteratedFDeriv_comp_const_smul _ hg]
  simp only [hder]
  have hs : Continuous (fun z : (Ioc (0 : ℝ) 1 × Space n) × V n ↦ (z.1.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hi := hs.inv₀ (fun z ↦ z.1.1.2.1.ne')
  exact hs.smul ((hi.pow j).smul (hD.comp ((continuous_snd.comp continuous_fst).prodMk
    (hi.smul continuous_snd))))

/-- Disk diffeomorphisms equal to the identity on some boundary collar.
Each displacement vanishes outside a disk of radius strictly less than one. -/
abbrev Collared (n : ℕ) :=
  {g : Space n // ∃ r < (1 : ℝ), ∀ x : V n, r < ‖x‖ → g.val x = 0}

def collaredIdentity (n : ℕ) : Collared n :=
  ⟨identity n, 0, zero_lt_one, fun _ _ ↦ rfl⟩

private def scale (t : unitInterval) : Ioc (0 : ℝ) 1 :=
  ⟨(1 + (t : ℝ)) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩

private theorem continuous_scale : Continuous scale := by
  apply Continuous.subtype_mk
  fun_prop

private theorem scaled_support {n : ℕ} (s : Ioc (0 : ℝ) 1) (g : Space n) (x : V n)
    (hx : s.val < ‖x‖) : (dilate s g).val x = 0 := by
  have h : (s : ℝ)⁻¹ • x ∉ ball n := by
    change _ ∉ Metric.closedBall 0 1
    simpa [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr s.2.1),
      abs_of_pos s.2.1, ← div_eq_inv_mul, one_lt_div s.2.1] using hx
  simp [dilate_apply, g.val.zero_on_compl h]

private theorem dilate_preserves_collar {n : ℕ} (s : Ioc (0 : ℝ) 1) (g : Collared n) :
    ∃ r < (1 : ℝ), ∀ x : V n, r < ‖x‖ → (dilate s g.val).val x = 0 := by
  obtain ⟨r, hr, h⟩ := g.property
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  have hincr : ‖x‖ ≤ ‖(s : ℝ)⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr s.2.1)]
    exact le_mul_of_one_le_left (norm_nonneg x) ((one_le_inv₀ s.2.1).mpr s.2.2)
  simp [dilate_apply, h _ (hx.trans_le hincr)]

private theorem dilate_scale_one {n : ℕ} (g : Space n) : dilate (scale 1) g = g := by
  apply Subtype.ext
  ext x : 1
  simp [dilate_apply, scale]

open scoped ContinuousMap

/-- Inclusion of collared displacements is a homotopy equivalence. Half-size
dilation gives its homotopy inverse and preserves the identity basepoint. -/
def collarEquiv (n : ℕ) : Collared n ≃ₕ Space n where
  toFun := ⟨Subtype.val, continuous_subtype_val⟩
  invFun :=
    ⟨fun g ↦ ⟨dilate (scale 0) g,
         (scale 0).val, by norm_num [scale], scaled_support (scale 0) g⟩,
      ((continuous_dilate n).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  left_inv := ⟨{
    toFun := fun z ↦ ⟨dilate (scale z.1) z.2.val, dilate_preserves_collar _ _⟩
    continuous_toFun := ((continuous_dilate n).comp ((continuous_scale.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun _ ↦ rfl
    map_one_left := fun g ↦ Subtype.ext (dilate_scale_one g.val) }⟩
  right_inv := ⟨{
    toFun := fun z ↦ dilate (scale z.1) z.2
    continuous_toFun := (continuous_dilate n).comp ((continuous_scale.comp continuous_fst).prodMk
      continuous_snd)
    map_zero_left := fun _ ↦ rfl
    map_one_left := dilate_scale_one }⟩

/-- The closed-support and collared models have isomorphic fundamental groups
at the identity, via inclusion. -/
def collarFundamentalGroupEquiv (n : ℕ) :
    FundamentalGroup (Collared n) (collaredIdentity n) ≃*
      FundamentalGroup (Space n) (identity n) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv (collarEquiv n)).fullyFaithfulFunctor.mulEquivEnd
    (FundamentalGroupoid.mk (collaredIdentity n))

end

end Submission.Obl.Disk__nontrivialFundamentalGroup
