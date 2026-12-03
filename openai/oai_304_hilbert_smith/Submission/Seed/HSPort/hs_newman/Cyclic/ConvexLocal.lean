-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
   Namespace/import paths are changed; legacy files use public module exports. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.Restrict
public import Submission.Seed.HSPort.hs_newman.Cyclic.Local
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology3
import all LeanPool.HopfProblem.Recognition.Smale9
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3

/-!
# Local homology of compact convex sets in three-space

For a nonempty compact convex `K ⊆ ℝ³` and `x ∈ K`, the restriction
`H(ℝ³ | K) → H(ℝ³ | x)` is an isomorphism (both complements deformation retract onto a large
sphere around `x`), and `H_n(ℝ³ | x) = 0` for `n ≠ 3`.

* In degrees `0` and `1` both pairs have trivial homology: the ambient space is contractible
  and the inclusions of `ℝ³ ∖ x` and `ℝ³ ∖ K` are bijective on `H₀`
  (`homology_low_subsingleton`).
* In degrees `n + 2` the relative boundary identifies `H_{n+2}(ℝ³, U)` with `H_{n+1}(U)`
  (`boundary_bijective`), naturally in `U`. The inclusion `ℝ³ ∖ K → ℝ³ ∖ x` is a homotopy
  equivalence, with inverse the radial projection onto a sphere about `x` of radius larger
  than `K` (`compl_inclusion_bijective`), and `ℝ³ ∖ x` is homotopy equivalent to `S²`.

The `H₀` comparison uses `PeriodTorusHigherHomology.connectedHomologyZeroEquiv_natural`
(`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
`SphereHomology.unitSphere_homology_subsingleton`
(`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).

(Root session x0003, for o008.)
-/

public section

set_option autoImplicit false

open CategoryTheory Mathoverflow1973 Set Function

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

section Pairs

variable {X : Type} [TopologicalSpace X]

/-- If the inclusion of `U` is surjective on `H₀`, then `H₀(X, U) = 0`. -/
theorem homology_zero_subsingleton (U : Set X)
    (h : Surjective (SingularMayerVietoris.singularHomologyMap (subtypeMap U) 0)) :
    Subsingleton (homology U 0) := by
  have hsurj : Surjective (toRelative U 0) :=
    SingularMayerVietoris.homologyLinearMap_second_zero_surjective (sequence_shortExact U)
  have hzero : ∀ c, toRelative U 0 c = 0 := by
    intro c
    have hc : c ∈ LinearMap.ker (toRelative U 0) := by
      rw [toRelative_ker]
      exact LinearMap.mem_range.mpr (h c)
    exact hc
  constructor
  intro a b
  obtain ⟨a', rfl⟩ := hsurj a
  obtain ⟨b', rfl⟩ := hsurj b
  rw [hzero, hzero]

/-- If `X` is contractible and the inclusion of `U` is injective on `H₀`, then
`H₁(X, U) = 0`. -/
theorem homology_one_subsingleton [ContractibleSpace X] (U : Set X)
    (h : Injective (SingularMayerVietoris.singularHomologyMap (subtypeMap U) 0)) :
    Subsingleton (homology U 1) := by
  have hX := PeriodTorusHigherHomology.contractible_homology_subsingleton X 1 one_ne_zero
  have hz : ∀ a : homology U 1, a = 0 := by
    intro a
    have h1 : boundary U 0 a = 0 := by
      have hmem : boundary U 0 a ∈
          LinearMap.ker (SingularMayerVietoris.singularHomologyMap (subtypeMap U) 0) := by
        rw [← boundary_range]
        exact LinearMap.mem_range_self _ a
      rw [LinearMap.mem_ker] at hmem
      exact h (hmem.trans (map_zero _).symm)
    have h2 : a ∈ LinearMap.range (toRelative U (0 + 1)) := by
      rw [toRelative_range]
      exact h1
    obtain ⟨b, rfl⟩ := h2
    rw [Subsingleton.elim b 0, map_zero]
  constructor
  intro a b
  rw [hz a, hz b]

/-- For a path-connected subspace of a path-connected space, the inclusion is bijective on
`H₀`. -/
theorem subtypeMap_zero_bijective [PathConnectedSpace X] (U : Set X) [PathConnectedSpace U] :
    Bijective (SingularMayerVietoris.singularHomologyMap (subtypeMap U) 0) := by
  rw [← (PeriodTorusHigherHomology.connectedHomologyZeroEquiv X).bijective.of_comp_iff']
  have h : (PeriodTorusHigherHomology.connectedHomologyZeroEquiv X) ∘
      (SingularMayerVietoris.singularHomologyMap (subtypeMap U) 0) =
      PeriodTorusHigherHomology.connectedHomologyZeroEquiv U :=
    funext (PeriodTorusHigherHomology.connectedHomologyZeroEquiv_natural (subtypeMap U))
  rw [h]
  exact LinearEquiv.bijective _

/-- Relative homology of a contractible space vanishes in degrees `0` and `1` when the
inclusion of the subspace is bijective on `H₀`. -/
theorem homology_low_subsingleton [ContractibleSpace X] (U : Set X)
    (h : Bijective (SingularMayerVietoris.singularHomologyMap (subtypeMap U) 0)) {n : ℕ}
    (hn : n ≤ 1) : Subsingleton (homology U n) := by
  rcases n with _ | _ | n
  · exact homology_zero_subsingleton U h.2
  · exact homology_one_subsingleton U h.1
  · omega

end Pairs

section Radial

/-! ### Radial deformation of the complement of a bounded convex set -/

private theorem norm_sub_pos_of_mem_compl {E : Type} [NormedAddCommGroup E] {x : E}
    (y : ({x}ᶜ : Set E)) : 0 < ‖(y : E) - x‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr y.2)

/-- The coefficient of the straight-line blend at time `t` between the identity and the radial
projection to the sphere of radius `R` about `x`. -/
private def radialCoeff {E : Type} [NormedAddCommGroup E] (x : E) (R : ℝ) (t : ℝ) (y : E) :
    ℝ :=
  (1 - t) + t * (R / ‖y - x‖)

private theorem radialCoeff_pos {E : Type} [NormedAddCommGroup E] {x : E} {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y : E} (hy : y ≠ x) : 0 < radialCoeff x R t y := by
  have hd : 0 < R / ‖y - x‖ := div_pos hR (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
  unfold radialCoeff
  rcases eq_or_lt_of_le ht.2 with h | h
  · rw [h]
    linarith
  · have := mul_nonneg ht.1 hd.le
    linarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem radialBlend_ne {x : E} {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {y : E} (hy : y ≠ x) : x + radialCoeff x R t y • (y - x) ≠ x := by
  intro h
  have h' : radialCoeff x R t y • (y - x) = 0 := by
    simpa using h
  rcases smul_eq_zero.mp h' with h0 | h0
  · exact (radialCoeff_pos hR ht hy).ne' h0
  · exact hy (sub_eq_zero.mp h0)

/-- The blend never enters a convex set `K ∋ x` lying in the open ball of radius `R` about `x`,
when it starts outside `K`: if the blend coefficient is at least one, the starting point lies
on the segment from `x` to the blended point; otherwise the blended point is at distance at
least `R` from `x`. -/
private theorem radialBlend_not_mem {K : Set E} (hK : Convex ℝ K) {x : E} (hx : x ∈ K) {R : ℝ}
    (hKR : K ⊆ Metric.ball x R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y : E} (hy : y ∉ K) :
    x + radialCoeff x R t y • (y - x) ∉ K := by
  intro hz
  have hyx : y ≠ x := fun h => hy (h ▸ hx)
  have hd : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  have hR : 0 < R := by
    have h := hKR hx
    rwa [Metric.mem_ball, dist_self] at h
  have hc := radialCoeff_pos hR ht hyx
  by_cases hdR : ‖y - x‖ < R
  · have hc1 : 1 ≤ radialCoeff x R t y := by
      have h1 : 1 < R / ‖y - x‖ := (one_lt_div hd).mpr hdR
      unfold radialCoeff
      nlinarith [ht.1]
    apply hy
    have hmem := hK.add_smul_sub_mem hx hz (t := (radialCoeff x R t y)⁻¹)
      ⟨inv_nonneg.mpr hc.le, inv_le_one_of_one_le₀ hc1⟩
    convert hmem using 1
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, add_sub_cancel]
  · have hRd : R ≤ ‖y - x‖ := not_lt.mp hdR
    have hzR := hKR hz
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc] at hzR
    have heq : radialCoeff x R t y * ‖y - x‖ = (1 - t) * ‖y - x‖ + t * R := by
      unfold radialCoeff
      field_simp
    have : (1 - t) * R ≤ (1 - t) * ‖y - x‖ := mul_le_mul_of_nonneg_left hRd (by linarith [ht.2])
    linarith

private theorem continuous_radialBlend (x : E) (R : ℝ) :
    Continuous (fun q : unitInterval × ({x}ᶜ : Set E) =>
      x + radialCoeff x R (q.1 : ℝ) (q.2 : E) • ((q.2 : E) - x)) := by
  have ht : Continuous (fun q : unitInterval × ({x}ᶜ : Set E) => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hy : Continuous (fun q : unitInterval × ({x}ᶜ : Set E) => (q.2 : E) - x) :=
    (continuous_subtype_val.comp continuous_snd).sub continuous_const
  refine continuous_const.add (Continuous.smul ?_ hy)
  unfold radialCoeff
  exact (continuous_const.sub ht).add (ht.mul (continuous_const.div hy.norm
    (fun q => (norm_sub_pos_of_mem_compl q.2).ne')))

/-- The end of the blend lies on the sphere of radius `R` about `x`, so it avoids every set
inside the open ball of radius `R`. -/
private theorem radialRetract_not_mem {K : Set E} {x : E} {R : ℝ}
    (hKR : K ⊆ Metric.ball x R) {y : E} (hy : y ≠ x) :
    x + radialCoeff x R 1 y • (y - x) ∉ K := by
  intro hz
  have h := hKR hz
  have hd : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] at h
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) h
  have hc : radialCoeff x R 1 y = R / ‖y - x‖ := by
    unfold radialCoeff
    ring
  rw [norm_smul, Real.norm_eq_abs, hc, abs_of_pos (div_pos hR hd), div_mul_cancel₀ _ hd.ne'] at h
  exact lt_irrefl _ h

/-- Radial projection of the punctured space onto the sphere of radius `R` about `x`, landing
outside every `K` inside the open ball of radius `R`. -/
private def radialRetract {K : Set E} {x : E} {R : ℝ} (hKR : K ⊆ Metric.ball x R) :
    C(({x}ᶜ : Set E), (Kᶜ : Set E)) where
  toFun y := ⟨x + radialCoeff x R 1 (y : E) • ((y : E) - x), radialRetract_not_mem hKR y.2⟩
  continuous_toFun :=
    ((continuous_radialBlend x R).comp
      ((continuous_const : Continuous fun _ : ({x}ᶜ : Set E) => (1 : unitInterval)).prodMk
        continuous_id)).subtype_mk _

variable {K : Set E} {x : E} {R : ℝ}

/-- The radial deformation of the punctured space onto the sphere of radius `R`. -/
private def radialHomotopyPunctured (hR : 0 < R) (hKR : K ⊆ Metric.ball x R)
    (hf : MapsTo (ContinuousMap.id E) Kᶜ {x}ᶜ) :
    (ContinuousMap.id ({x}ᶜ : Set E)).Homotopy
      ((restrict (ContinuousMap.id E) Kᶜ {x}ᶜ hf).comp (radialRetract hKR)) where
  toFun q := ⟨x + radialCoeff x R (q.1 : ℝ) (q.2 : E) • ((q.2 : E) - x),
    radialBlend_ne hR q.1.2 q.2.2⟩
  continuous_toFun := (continuous_radialBlend x R).subtype_mk _
  map_zero_left y := by
    apply Subtype.ext
    simp [radialCoeff]
  map_one_left y := by
    apply Subtype.ext
    simp [radialRetract, restrict]

/-- The same radial deformation, which preserves the complement of a convex `K ∋ x`. -/
private def radialHomotopyCompl (hK : Convex ℝ K) (hx : x ∈ K) (hKR : K ⊆ Metric.ball x R)
    (hf : MapsTo (ContinuousMap.id E) Kᶜ {x}ᶜ) :
    (ContinuousMap.id (Kᶜ : Set E)).Homotopy
      ((radialRetract hKR).comp (restrict (ContinuousMap.id E) Kᶜ {x}ᶜ hf)) where
  toFun q := ⟨x + radialCoeff x R (q.1 : ℝ) (q.2 : E) • ((q.2 : E) - x),
    radialBlend_not_mem hK hx hKR q.1.2 q.2.2⟩
  continuous_toFun := ((continuous_radialBlend x R).comp
    (continuous_id.prodMap (restrict (ContinuousMap.id E) Kᶜ {x}ᶜ hf).continuous)).subtype_mk _
  map_zero_left y := by
    apply Subtype.ext
    simp [radialCoeff]
  map_one_left y := by
    apply Subtype.ext
    simp [radialRetract, restrict]

/-- For a bounded convex `K ∋ x`, the inclusion `Kᶜ → {x}ᶜ` is a homotopy equivalence, hence
bijective on singular homology. -/
theorem compl_inclusion_bijective (hK : Convex ℝ K) (hKb : Bornology.IsBounded K) (hx : x ∈ K)
    (hf : MapsTo (ContinuousMap.id E) Kᶜ {x}ᶜ) (n : ℕ) :
    Bijective (SingularMayerVietoris.singularHomologyMap
      (restrict (ContinuousMap.id E) Kᶜ {x}ᶜ hf) n) := by
  obtain ⟨R, hR, hKR⟩ := hKb.subset_ball_lt 0 x
  exact (PeriodTorusHigherHomology.homotopyInverseHomologyEquiv _ (radialRetract hKR)
    ⟨(radialHomotopyCompl hK hx hKR hf).symm⟩ ⟨(radialHomotopyPunctured hR hKR hf).symm⟩
    n).bijective

end Radial

/-- Three-space minus a point is path-connected. -/
theorem compl_singleton_pathConnectedSpace (x : EuclideanSpace ℝ (Fin 3)) :
    PathConnectedSpace ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
  have h : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank h x)

theorem point_subtypeMap_zero_bijective (x : EuclideanSpace ℝ (Fin 3)) :
    Bijective (SingularMayerVietoris.singularHomologyMap
      (subtypeMap ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) 0) := by
  have := compl_singleton_pathConnectedSpace x
  exact subtypeMap_zero_bijective _

/-- Local homology of three-space vanishes outside degree three. -/
theorem point_homology_subsingleton (x : EuclideanSpace ℝ (Fin 3)) {n : ℕ} (hn : n ≠ 3) :
    Subsingleton (homology ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) n) := by
  rcases n with _ | _ | m
  · exact homology_low_subsingleton _ (point_subtypeMap_zero_bijective x) (Nat.zero_le 1)
  · exact homology_low_subsingleton _ (point_subtypeMap_zero_bijective x) le_rfl
  · -- `H_{m+2}(ℝ³, ℝ³ ∖ x) ≅ H_{m+1}(ℝ³ ∖ x) ≅ H_{m+1}(S²) = 0` since `m + 1 ≠ 2`
    have hm : m + 1 ≠ 1 + 1 := by omega
    have hs := SphereHomology.unitSphere_homology_subsingleton 1 (m + 1) (Nat.succ_ne_zero m) hm
    let e := (boundaryEquiv ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) (m + 1)
      (Nat.succ_pos m)).trans
      ((PeriodTorusHigherHomology.homeomorphHomologyEquiv (punctureCenter x) (m + 1)).trans
        (PeriodTorusHigherHomology.homotopyEquivHomologyEquiv
          (Smale.PuncturedRadial.sphereHomotopyEquiv (N := EuclideanSpace ℝ (Fin 3)) 1
            zero_lt_one) (m + 1)).symm)
    exact e.injective.subsingleton

/-- **Convex excision to a point.** For compact convex `K ∋ x`, restriction
`H(ℝ³ | K) → H(ℝ³ | x)` is bijective in every degree. -/
theorem convex_toPoint_bijective {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : Convex ℝ K)
    (hKc : IsCompact K) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ K) (n : ℕ) :
    Bijective (toPoint hx n : homology (Kᶜ : Set (EuclideanSpace ℝ (Fin 3))) n →ₗ[ℤ]
      homology ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) n) := by
  have hf : MapsTo (ContinuousMap.id (EuclideanSpace ℝ (Fin 3))) Kᶜ {x}ᶜ :=
    fun _ hy => compl_subset_compl.mpr (singleton_subset_iff.mpr hx) hy
  have hS := compl_inclusion_bijective hK hKc.isBounded hx hf
  -- degrees `0` and `1`: both sides vanish
  have hlow : ∀ {k : ℕ}, k ≤ 1 → Bijective (toPoint hx k) := by
    intro k hk
    have hKbij : Bijective (SingularMayerVietoris.singularHomologyMap
        (subtypeMap (Kᶜ : Set (EuclideanSpace ℝ (Fin 3)))) 0) := by
      have hcomp : subtypeMap (Kᶜ : Set (EuclideanSpace ℝ (Fin 3))) =
          (subtypeMap ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))).comp
            (restrict (ContinuousMap.id _) Kᶜ {x}ᶜ hf) := rfl
      rw [hcomp, PeriodTorusHigherHomology.singularHomologyMap_comp]
      exact (point_subtypeMap_zero_bijective x).comp (hS 0)
    have h1 := homology_low_subsingleton (Kᶜ : Set (EuclideanSpace ℝ (Fin 3))) hKbij hk
    have h2 := homology_low_subsingleton ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))
      (point_subtypeMap_zero_bijective x) hk
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩
  rcases n with _ | _ | m
  · exact hlow (Nat.zero_le 1)
  · exact hlow le_rfl
  · -- degree `m + 2`: compare the boundary isomorphisms onto `H_{m+1}` of the complements
    have hnat := boundary_naturality (ContinuousMap.id _) Kᶜ {x}ᶜ hf (m + 1)
    have hbK := boundary_bijective (Kᶜ : Set (EuclideanSpace ℝ (Fin 3))) (m + 1)
      (Nat.succ_pos m)
    have hbx := boundary_bijective ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) (m + 1)
      (Nat.succ_pos m)
    rw [← hbx.of_comp_iff']
    have h : (boundary ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) (m + 1)) ∘
        (toPoint hx (m + 1 + 1)) =
        (SingularMayerVietoris.singularHomologyMap
          (restrict (ContinuousMap.id _) Kᶜ {x}ᶜ hf) (m + 1)) ∘ (boundary Kᶜ (m + 1)) :=
      funext fun a => (LinearMap.congr_fun hnat a).symm
    rw [h]
    exact (hS (m + 1)).comp hbK

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
