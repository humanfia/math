-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/BallComplementCylinder.lean, DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/CapAnnulus.lean, DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/CapCylinder.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CapCoreCylinderAbsorption.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.PartialDiffeomorph.BallComplement
import Submission.DG.Topology.Manifold.SpherePolarCoordinates
import Submission.DG.Topology.Manifold.PartialDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Submission.DG.Topology.Manifold.PartialDiffeomorph.CompactGluing
import Submission.DG.Topology.Manifold.PartialDiffeomorph.CylinderBoundary
import Submission.DG.Topology.Diffeomorph.SphereGermExtension
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapRegionStructure
import Submission.DG.Topology.OpenPartialHomeomorph.CapFilling
import Submission.DG.Topology.Diffeomorph.FiberwiseAffine

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/BallComplementCylinder.lean ======
section


noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "Cylinder" => S2 × ℝ

private instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

private def inwardRadius : PartialDiffeomorph IC IC Cylinder Cylinder ∞ where
  toPartialEquiv := {
    toFun := fun q => (q.1, 2 * (1 - q.2))
    invFun := fun q => (q.1, 1 - q.2 / 2)
    source := univ
    target := univ
    map_source' := fun _ _ => trivial
    map_target' := fun _ _ => trivial
    left_inv' := fun q _ => Prod.ext rfl (by dsimp; ring)
    right_inv' := fun q _ => Prod.ext rfl (by dsimp; ring) }
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := (contMDiff_fst.prodMk
    (contMDiff_const.mul (contMDiff_const.sub contMDiff_snd))).contMDiffOn
  contMDiffOn_invFun := (contMDiff_fst.prodMk
    (contMDiff_const.sub (contMDiff_snd.div_const 2))).contMDiffOn

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]

private def inwardRadialChart (T : PartialDiffeomorph IC (𝓡 3) Cylinder M ∞)
    (v : S2) : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 M ∞ :=
  ((spherePolarChart (n := 2) v).symm.trans inwardRadius).trans T

private theorem inwardRadialChart_apply
    (T : PartialDiffeomorph IC (𝓡 3) Cylinder M ∞) (v q : S2) (r : ℝ) (hr : 0 < r) :
    inwardRadialChart T v (r • (q : E3)) = T (q, 2 * (1 - r)) := by
  change T ((sphereDirection v (r • (q : E3))), 2 * (1 - ‖r • (q : E3)‖)) = _
  rw [sphereDirection_pos_smul v q hr, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, norm_eq_of_mem_sphere, mul_one]

private theorem inwardRadialChart_source
    (T : PartialDiffeomorph IC (𝓡 3) Cylinder M ∞) (v : S2)
    (hT : univ ×ˢ Icc (0 : ℝ) 1 ⊆ T.source) :
    closedBall (0 : E3) 1 \ ball (0 : E3) (1 / 2) ⊆ (inwardRadialChart T v).source := by
  intro z hz
  have hlo : 1 / 2 ≤ ‖z‖ := le_of_not_gt (by simpa only [mem_ball_zero_iff] using hz.2)
  have hhi : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.1
  refine ⟨⟨?_, mem_univ _⟩, ?_⟩
  · exact norm_ne_zero_iff.mp (by linarith)
  · change (sphereDirection v z, 2 * (1 - ‖z‖)) ∈ T.source
    exact hT ⟨mem_univ _, by constructor <;> linarith⟩

private theorem inwardRadialChart_sphere
    (T : PartialDiffeomorph IC (𝓡 3) Cylinder M ∞) (v q : S2) :
    inwardRadialChart T v (q : E3) = T (q, 0) := by
  simpa only [one_smul, sub_self, mul_zero] using inwardRadialChart_apply T v q 1 zero_lt_one

private theorem image_ball_of_image_closedBall
    (F : E3 ≃ₘ[ℝ] E3) (hF : F '' closedBall (0 : E3) 1 = closedBall (0 : E3) 1) :
    F '' ball (0 : E3) 1 = ball (0 : E3) 1 := by
  have h := congrArg interior hF
  change interior (F.toHomeomorph '' closedBall (0 : E3) 1) = interior (closedBall (0 : E3) 1) at h
  rw [← F.toHomeomorph.image_interior, interior_closedBall _ one_ne_zero] at h
  exact h

private theorem image_sphere_of_image_closedBall
    (F : E3 ≃ₘ[ℝ] E3) (hF : F '' closedBall (0 : E3) 1 = closedBall (0 : E3) 1) :
    F '' sphere (0 : E3) 1 = sphere (0 : E3) 1 := by
  have h := congrArg frontier hF
  change frontier (F.toHomeomorph '' closedBall (0 : E3) 1) = frontier (closedBall (0 : E3) 1) at h
  rw [← F.toHomeomorph.image_frontier, frontier_closedBall _ one_ne_zero] at h
  exact h

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace E3 Z] [T2Space Z] [CompactSpace Z]
  [T2Space M]

theorem exists_ball_complement_chart_of_ball_complement_and_cylinder
    (b : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 Z ∞)
    (P : PartialDiffeomorph (𝓡 3) (𝓡 3) Z M ∞)
    (T : PartialDiffeomorph IC (𝓡 3) Cylinder M ∞)
    (hb : closedBall (0 : E3) 1 ⊆ b.source)
    (hP : (b '' ball (0 : E3) 1)ᶜ ⊆ P.source)
    (hT : univ ×ˢ Icc (0 : ℝ) 1 ⊆ T.source)
    (hboundary : P '' (b '' sphere (0 : E3) 1) = range (fun q : S2 => T (q, 0)))
    (hside : ∀ q : S2, ∀ a ∈ Icc (0 : ℝ) 1,
      T (q, a) ∈ P '' (b '' ball (0 : E3) 1)ᶜ → a = 0) :
    ∃ B : PartialDiffeomorph (𝓡 3) (𝓡 3) Z M ∞,
      ∃ F : E3 ≃ₘ[ℝ] E3,
        F '' closedBall (0 : E3) 1 = closedBall (0 : E3) 1 ∧
        ((b ∘ F) '' ball (0 : E3) (1 / 2))ᶜ ⊆ B.source ∧
        B '' ((b ∘ F) '' ball (0 : E3) (1 / 2))ᶜ =
          P '' (b '' ball (0 : E3) 1)ᶜ ∪ T '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
        EqOn B P (b '' ball (0 : E3) 1)ᶜ ∧
        (∀ q : S2, ∀ a ∈ Icc (0 : ℝ) 1,
          B (b (F ((1 - a / 2) • (q : E3)))) = T (q, a)) ∧
        ∃ V : Set Cylinder, IsOpen V ∧ univ ×ˢ Icc (0 : ℝ) 1 ⊆ V ∧
          EqOn (fun q => B (b (F ((1 - q.2 / 2) • (q.1 : E3))))) T V := by
  let K : Set Z := (b '' ball (0 : E3) 1)ᶜ
  have hKc : IsCompact K :=
    (b.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans hb)).isClosed_compl.isCompact
  have hbs : sphere (0 : E3) 1 ⊆ b.source := sphere_subset_closedBall.trans hb
  have hbsK : b '' sphere (0 : E3) 1 ⊆ K := by
    rintro y ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
    have hwz := b.injOn (hb (ball_subset_closedBall hw)) (hbs hz) heq
    subst w
    exact (ne_of_lt hw) hz
  let v : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let R := inwardRadialChart T v
  let L : Set E3 := closedBall (0 : E3) 1 \ ball (0 : E3) (1 / 2)
  have hLc : IsCompact L := (isCompact_closedBall _ _).diff isOpen_ball
  have hRL : L ⊆ R.source := inwardRadialChart_source T v hT
  have hLs : sphere (0 : E3) 1 ⊆ L := by
    intro z hz
    refine ⟨sphere_subset_closedBall hz, ?_⟩
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]
    norm_num
  have hRsource : sphere (0 : E3) 1 ⊆ R.source := hLs.trans hRL
  have hRs (q : S2) : R q = T (q, 0) := inwardRadialChart_sphere T v q
  have hboundaryR : R '' sphere (0 : E3) 1 = P '' (b '' sphere (0 : E3) 1) := by
    rw [hboundary]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hRs ⟨z, hz⟩).symm⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q, q.property, hRs q⟩
  let H₀ := (R.trans P.symm).trans b.symm
  let H := DifferentialGeometry.Topology.PartialDiffeomorph.restrict H₀
    {z | (1 / 2 : ℝ) < ‖z‖} (isOpen_lt continuous_const continuous_norm)
  have hHs : sphere (0 : E3) 1 ⊆ H.source := by
    intro z hz
    obtain ⟨_, ⟨w, hw, rfl⟩, heq⟩ := hboundaryR ▸ mem_image_of_mem R hz
    have hbsP := hP (hbsK (mem_image_of_mem b hw))
    refine ⟨⟨⟨hRsource hz, ?_⟩, ?_⟩, ?_⟩
    · change R z ∈ P.target
      exact heq ▸ P.map_source hbsP
    · change P.symm (R z) ∈ b.target
      rw [← heq]
      have hp : P.symm (P (b w)) = b w := P.left_inv' hbsP
      rw [hp]
      exact b.map_source (hbs hw)
    · change 1 / 2 < ‖z‖
      rw [mem_sphere_zero_iff_norm.mp hz]
      norm_num
  have hHimage : H '' sphere (0 : E3) 1 = sphere (0 : E3) 1 := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨_, ⟨w, hw, rfl⟩, heq⟩ := hboundaryR ▸ mem_image_of_mem R hz
      have hp : P.symm (P (b w)) = b w := P.left_inv' (hP (hbsK (mem_image_of_mem b hw)))
      have hb' : b.symm (b w) = w := b.left_inv' (hbs hw)
      change b.symm (P.symm (R z)) ∈ sphere 0 1
      rw [← heq, hp, hb']
      exact hw
    · intro hy
      obtain ⟨z, hz, heq⟩ := hboundaryR.symm ▸ mem_image_of_mem P (mem_image_of_mem b hy)
      refine ⟨z, hz, ?_⟩
      change b.symm (P.symm (R z)) = y
      rw [heq]
      have hp : P.symm (P (b y)) = b y := P.left_inv' (hP (hbsK (mem_image_of_mem b hy)))
      rw [hp]
      exact b.left_inv' (hbs hy)
  have hHmap : MapsTo H (closedBall (0 : E3) 1 ∩ H.source) (closedBall (0 : E3) 1) := by
    intro z hz
    have htP : R z ∈ P.target := hz.2.1.1.2
    have htb : P.symm (R z) ∈ b.target := hz.2.1.2
    have hHs' : H z ∈ b.source := b.map_target htb
    have heq : P (b (H z)) = R z := by
      change P (b (b.symm (P.symm (R z)))) = R z
      have hb' : b (b.symm (P.symm (R z))) = P.symm (R z) := b.right_inv' htb
      rw [hb']
      exact P.right_inv' htP
    rw [mem_closedBall_zero_iff]
    by_contra! hgt
    have hnot : b (H z) ∈ K := by
      rintro ⟨w, hw, heq'⟩
      have hwz := b.injOn (hb (ball_subset_closedBall hw)) hHs' heq'
      have hn := mem_ball_zero_iff.mp hw
      rw [hwz] at hn
      linarith
    have hr : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.1
    have hl : 1 / 2 < ‖z‖ := hz.2.2
    have ha : 2 * (1 - ‖z‖) ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith
    have hcore : T (sphereDirection v z, 2 * (1 - ‖z‖)) ∈ P '' K :=
      ⟨b (H z), hnot, heq⟩
    have hzero := hside (sphereDirection v z) (2 * (1 - ‖z‖)) ha hcore
    have hzs : z ∈ sphere (0 : E3) 1 := mem_sphere_zero_iff_norm.mpr (by linarith)
    have hHsz : H z ∈ sphere (0 : E3) 1 := hHimage ▸ mem_image_of_mem H hzs
    rw [mem_sphere_zero_iff_norm] at hHsz
    linarith
  obtain ⟨F, hFball, V, hVo, hSV, hVH, hFH⟩ :=
    exists_diffeomorph_eqOn_neighborhood_of_sphere_preserving_partialDiffeomorph H hHs hHimage hHmap
  have hFopen := image_ball_of_image_closedBall F hFball
  have hFsphere := image_sphere_of_image_closedBall F hFball
  let Q := (b.symm.trans F.symm.toPartialDiffeomorph).trans R
  let J : Set Z := (b ∘ F) '' L
  have hJc : IsCompact J := by
    apply hLc.image_of_continuousOn
    exact (b.contMDiffOn_toFun.comp (s := L) F.contMDiff.contMDiffOn
      (fun z hz => hb (hFball ▸ mem_image_of_mem F hz.1))).continuousOn
  have hJs : J ⊆ Q.source := by
    rintro y ⟨z, hz, rfl⟩
    have hFb : F z ∈ b.source := hb (hFball ▸ mem_image_of_mem F hz.1)
    have hb' : b.symm (b (F z)) = F z := b.left_inv' hFb
    refine ⟨⟨b.map_source hFb, mem_univ _⟩, ?_⟩
    change F.symm (b.symm (b (F z))) ∈ R.source
    rw [hb', F.symm_apply_apply]
    exact hRL hz
  have hQ (z : E3) (hz : z ∈ L) : Q (b (F z)) = R z := by
    change R (F.symm (b.symm (b (F z)))) = R z
    have hb' : b.symm (b (F z)) = F z := b.left_inv' (hb (hFball ▸ mem_image_of_mem F hz.1))
    rw [hb', F.symm_apply_apply]
  have hseam : K ∩ J = b '' sphere (0 : E3) 1 := by
    ext y
    constructor
    · rintro ⟨hy, z, hz, rfl⟩
      refine ⟨F z, ?_, rfl⟩
      have hFz : F z ∈ closedBall (0 : E3) 1 := hFball ▸ mem_image_of_mem F hz.1
      exact le_antisymm hFz (not_lt.mp fun hh => hy ⟨F z, hh, rfl⟩)
    · rintro ⟨z, hz, rfl⟩
      refine ⟨hbsK (mem_image_of_mem b hz), ?_⟩
      obtain ⟨w, hw, rfl⟩ := hFsphere.symm ▸ hz
      exact ⟨w, hLs hw, rfl⟩
  let O : Set Z := b '' (F '' V)
  have hFbV : F '' V ⊆ b.source := by
    rintro z ⟨w, hw, rfl⟩
    rw [hFH hw]
    exact b.map_target (hVH hw).1.2
  have hOo : IsOpen O := b.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (F.toHomeomorph.isOpenMap V hVo) hFbV
  have hSO : b '' sphere (0 : E3) 1 ⊆ O := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hFsphere.symm ▸ hz
    exact ⟨F w, ⟨w, hSV hw, rfl⟩, rfl⟩
  have hPQ : EqOn P Q O := by
    rintro y ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hb' : b.symm (b (F z)) = F z := b.left_inv' (hFbV ⟨z, hz, rfl⟩)
    change P (b (F z)) = R (F.symm (b.symm (b (F z))))
    rw [hb', F.symm_apply_apply, hFH hz]
    change P (b (b.symm (P.symm (R z)))) = R z
    have hbb : b (b.symm (P.symm (R z))) = P.symm (R z) := b.right_inv' (hVH hz).1.2
    rw [hbb]
    exact P.right_inv' (hVH hz).1.1.2
  have hinter : P '' K ∩ Q '' J ⊆ P '' (K ∩ J) := by
    rintro y ⟨hy, _, ⟨z, hz, rfl⟩, rfl⟩
    change Q (b (F z)) ∈ P '' K at hy
    change Q (b (F z)) ∈ P '' (K ∩ J)
    rw [hQ z hz] at hy ⊢
    have hlo : 1 / 2 ≤ ‖z‖ := le_of_not_gt (by simpa only [mem_ball_zero_iff] using hz.2)
    have hhi : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.1
    have ha : 2 * (1 - ‖z‖) ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith
    have hzero := hside (sphereDirection v z) (2 * (1 - ‖z‖)) ha hy
    have hzs : z ∈ sphere (0 : E3) 1 := mem_sphere_zero_iff_norm.mpr (by linarith)
    rw [hseam]
    exact hboundaryR ▸ mem_image_of_mem R hzs
  obtain ⟨B, O₀, O₁, _, hO₁o, hKO, hJO, hBO, hBP, hBQ⟩ :=
    PartialDiffeomorph.exists_eqOn_neighborhoods_of_isCompact P Q hKc hJc hP hJs
      hOo (hseam ▸ hSO) hPQ hinter
  have hcover : K ∪ J = ((b ∘ F) '' ball (0 : E3) (1 / 2))ᶜ := by
    ext y
    constructor
    · rintro (hy | ⟨z, hz, rfl⟩) ⟨w, hw, heq⟩
      · exact hy ⟨F w, hFopen ▸ mem_image_of_mem F (ball_subset_ball (by norm_num) hw), heq⟩
      · have hwb : F w ∈ b.source := hb (hFball ▸ mem_image_of_mem F
          (ball_subset_closedBall (ball_subset_ball (by norm_num) hw)))
        have hzb : F z ∈ b.source := hb (hFball ▸ mem_image_of_mem F hz.1)
        have hwz : w = z := F.injective (b.injOn hwb hzb heq)
        exact hz.2 (hwz ▸ hw)
    · intro hy
      by_cases hyK : y ∈ K
      · exact Or.inl hyK
      · have hymem : y ∈ b '' ball (0 : E3) 1 := not_not.mp hyK
        obtain ⟨z, hz, rfl⟩ := hymem
        obtain ⟨w, hw, rfl⟩ := hFopen.symm ▸ hz
        refine Or.inr ⟨w, ⟨ball_subset_closedBall hw, ?_⟩, rfl⟩
        exact fun hh => hy ⟨w, hh, rfl⟩
  have hBsource : ((b ∘ F) '' ball (0 : E3) (1 / 2))ᶜ ⊆ B.source := by
    rw [← hcover]
    exact (union_subset_union hKO hJO).trans hBO
  have hBT (q : S2) (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
      B (b (F ((1 - a / 2) • (q : E3)))) = T (q, a) := by
    have hr : 0 < 1 - a / 2 := by linarith [ha.2]
    have hn : ‖(1 - a / 2) • (q : E3)‖ = 1 - a / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere, mul_one]
    have hzL : (1 - a / 2) • (q : E3) ∈ L := by
      constructor
      · rw [mem_closedBall_zero_iff, hn]; linarith [ha.1]
      · rw [mem_ball_zero_iff, hn]; linarith [ha.2]
    have hm : b (F ((1 - a / 2) • (q : E3))) ∈ O₁ := hJO ⟨_, hzL, rfl⟩
    rw [hBQ hm, hQ _ hzL]
    have he := inwardRadialChart_apply T v q (1 - a / 2) hr
    have hh : 2 * (1 - (1 - a / 2)) = a := by ring
    simpa only [hh] using he
  have hBimage : B '' ((b ∘ F) '' ball (0 : E3) (1 / 2))ᶜ =
      P '' K ∪ T '' (univ ×ˢ Icc (0 : ℝ) 1) := by
    rw [← hcover, image_union]
    have hBiK : B '' K = P '' K := image_congr (fun z hz => hBP (hKO hz))
    rw [hBiK]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      change B (b (F z)) ∈ _
      have hm : b (F z) ∈ O₁ := hJO ⟨z, hz, rfl⟩
      rw [hBQ hm, hQ z hz]
      have hlo : 1 / 2 ≤ ‖z‖ := le_of_not_gt (by simpa only [mem_ball_zero_iff] using hz.2)
      have hhi : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.1
      exact ⟨(sphereDirection v z, 2 * (1 - ‖z‖)),
        ⟨mem_univ _, by constructor <;> linarith⟩, rfl⟩
    · rintro ⟨⟨q, a⟩, ha, rfl⟩
      have hr : 0 < 1 - a / 2 := by linarith [ha.2.2]
      have hn : ‖(1 - a / 2) • (q : E3)‖ = 1 - a / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere, mul_one]
      refine ⟨b (F ((1 - a / 2) • (q : E3))), ⟨_, ?_, rfl⟩, hBT q a ha.2⟩
      constructor
      · rw [mem_closedBall_zero_iff, hn]; linarith [ha.2.1]
      · rw [mem_ball_zero_iff, hn]; linarith [ha.2.2]
  refine ⟨B, F, hFball, hBsource, hBimage, fun z hz => hBP (hKO hz), hBT, ?_⟩
  let f : Cylinder → Z := fun q => b (F ((1 - q.2 / 2) • (q.1 : E3)))
  let A₀ : Set Cylinder := {q | F ((1 - q.2 / 2) • (q.1 : E3)) ∈ b.source}
  have hc : ContinuousOn f A₀ := by
    exact b.contMDiffOn_toFun.continuousOn.comp
      (F.continuous.comp ((continuous_const.sub (continuous_snd.div_const 2)).smul
        (continuous_subtype_val.comp continuous_fst))).continuousOn (fun _ h => h)
  have hA₀o : IsOpen A₀ :=
    b.open_source.preimage (F.continuous.comp
      ((continuous_const.sub (continuous_snd.div_const 2)).smul
        (continuous_subtype_val.comp continuous_fst)))
  let W : Set Cylinder := {q | q.2 < 2} ∩ (A₀ ∩ f ⁻¹' O₁)
  have hWo : IsOpen W :=
    (isOpen_lt continuous_snd continuous_const).inter (hc.isOpen_inter_preimage hA₀o hO₁o)
  have hW : univ ×ˢ Icc (0 : ℝ) 1 ⊆ W := by
    intro q hq
    have hr : 0 < 1 - q.2 / 2 := by linarith [hq.2.2]
    have hn : ‖(1 - q.2 / 2) • (q.1 : E3)‖ = 1 - q.2 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere, mul_one]
    have hzL : (1 - q.2 / 2) • (q.1 : E3) ∈ L := by
      constructor
      · rw [mem_closedBall_zero_iff, hn]; linarith [hq.2.1]
      · rw [mem_ball_zero_iff, hn]; linarith [hq.2.2]
    have hm : b (F ((1 - q.2 / 2) • (q.1 : E3))) ∈ J := ⟨_, hzL, rfl⟩
    exact ⟨by change q.2 < 2; linarith [hq.2.2],
      hb (hFball ▸ mem_image_of_mem F hzL.1), hJO hm⟩
  refine ⟨W, hWo, hW, ?_⟩
  intro q hq
  have hr : 0 < 1 - q.2 / 2 := by have h := hq.1; change q.2 < 2 at h; linarith
  have hbb : b.symm (b (F ((1 - q.2 / 2) • (q.1 : E3)))) =
      F ((1 - q.2 / 2) • (q.1 : E3)) := b.left_inv' hq.2.1
  have hm : b (F ((1 - q.2 / 2) • (q.1 : E3))) ∈ O₁ := hq.2.2
  change B (b (F ((1 - q.2 / 2) • (q.1 : E3)))) = T q
  rw [hBQ hm]
  change R (F.symm (b.symm (b (F ((1 - q.2 / 2) • (q.1 : E3)))))) = T q
  rw [hbb, F.symm_apply_apply]
  have he := inwardRadialChart_apply T v q.1 (1 - q.2 / 2) hr
  have hh : 2 * (1 - (1 - q.2 / 2)) = q.2 := by ring
  simpa only [hh] using he

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/BallComplementCylinder.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/CapAnnulus.lean ======
section


noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_ball_chart_of_cap_and_annulus_eqOn_neighborhoods
    {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [T2Space M]
    (C T : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 M ∞)
    {L R : ℝ} (hL : 0 < L) (hLR : L < R)
    (hC : closedBall (0 : E3) L ⊆ C.source)
    (hT : closedBall (0 : E3) R \ ball (0 : E3) L ⊆ T.source)
    {O : Set E3} (hO : IsOpen O) (hSO : sphere (0 : E3) L ⊆ O)
    (heq : EqOn C T O)
    (hinter : C '' closedBall (0 : E3) L ∩ T '' (closedBall (0 : E3) R \ ball (0 : E3) L) ⊆
      C '' sphere (0 : E3) L) :
    ∃ B : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 M ∞,
      closedBall (0 : E3) 1 ⊆ B.source ∧
      (∀ z ∈ closedBall (0 : E3) L, B (R⁻¹ • z) = C z) ∧
      (∀ z ∈ closedBall (0 : E3) R \ ball (0 : E3) L, B (R⁻¹ • z) = T z) ∧
      B '' ball (0 : E3) 1 = C '' closedBall (0 : E3) L ∪
        T '' (ball (0 : E3) R \ ball (0 : E3) L) ∧
      ∃ V₀ V₁ : Set E3, IsOpen V₀ ∧ IsOpen V₁ ∧
        closedBall (0 : E3) L ⊆ V₀ ∧
        closedBall (0 : E3) R \ ball (0 : E3) L ⊆ V₁ ∧
        EqOn (fun z => B (R⁻¹ • z)) C V₀ ∧ EqOn (fun z => B (R⁻¹ • z)) T V₁ := by
  have hR : 0 < R := hL.trans hLR
  let K₀ := closedBall (0 : E3) L
  let K₁ := closedBall (0 : E3) R \ ball (0 : E3) L
  have hK₁ : IsCompact K₁ := (isCompact_closedBall (0 : E3) R).inter_right isOpen_ball.isClosed_compl
  have hseam : K₀ ∩ K₁ = sphere (0 : E3) L := by
    ext z
    simp only [K₀, K₁, mem_inter_iff, mem_sdiff, mem_closedBall_zero_iff,
      mem_ball_zero_iff, mem_sphere_zero_iff_norm, not_lt]
    constructor
    · rintro ⟨hl, _, hg⟩
      exact le_antisymm hl hg
    · intro hz
      exact ⟨hz.le, hz.le.trans hLR.le, hz.ge⟩
  have hcover : K₀ ∪ K₁ = closedBall (0 : E3) R := by
    apply subset_antisymm
    · exact union_subset (closedBall_subset_closedBall hLR.le) sdiff_subset
    · intro z hz
      by_cases h : z ∈ ball (0 : E3) L
      · exact Or.inl (ball_subset_closedBall h)
      · exact Or.inr ⟨hz, h⟩
  obtain ⟨F, U₀, U₁, hU₀o, hU₁o, hK₀U, hK₁U, hU, hFC, hFT⟩ :=
    PartialDiffeomorph.exists_eqOn_neighborhoods_of_isCompact C T
      (isCompact_closedBall (0 : E3) L) hK₁ hC hT hO
      (hseam ▸ hSO) heq (hseam ▸ hinter)
  have hRF : closedBall (0 : E3) R ⊆ F.source := by
    rw [← hcover]
    exact (union_subset_union hK₀U hK₁U).trans hU
  let D : E3 ≃ₘ[ℝ] E3 :=
    (LinearEquiv.smulOfNeZero ℝ E3 R hR.ne').toContinuousLinearEquiv.toDiffeomorph
  let B := D.toPartialDiffeomorph.trans F
  have hB (z : E3) : B z = F (R • z) := rfl
  have hBinv (z : E3) : B (R⁻¹ • z) = F z := by
    rw [hB, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hBsrc : closedBall (0 : E3) 1 ⊆ B.source := by
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    apply hRF
    rw [mem_closedBall_zero_iff]
    change ‖R • z‖ ≤ R
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hR.le).trans_eq (mul_one R)
  refine ⟨B, hBsrc, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [hBinv]
    exact hFC (hK₀U hz)
  · intro z hz
    rw [hBinv]
    exact hFT (hK₁U hz)
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hRz : R • z ∈ ball (0 : E3) R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
        exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hR).trans_eq (mul_one R)
      by_cases hzL : R • z ∈ closedBall (0 : E3) L
      · exact Or.inl ⟨R • z, hzL, (hFC (hK₀U hzL)).symm⟩
      · have hznot : R • z ∉ ball (0 : E3) L := fun h => hzL (ball_subset_closedBall h)
        exact Or.inr ⟨R • z, ⟨hRz, hznot⟩,
          (hFT (hK₁U ⟨ball_subset_closedBall hRz, hznot⟩)).symm⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · refine ⟨R⁻¹ • z, ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le]
          exact (inv_mul_lt_iff₀ hR).mpr (by simpa only [mul_one] using
            (mem_closedBall_zero_iff.mp hz).trans_lt hLR)
        · rw [hBinv]
          exact hFC (hK₀U hz)
      · refine ⟨R⁻¹ • z, ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le]
          exact (inv_mul_lt_iff₀ hR).mpr (by simpa only [mul_one] using mem_ball_zero_iff.mp hz.1)
        · rw [hBinv]
          exact hFT (hK₁U ⟨ball_subset_closedBall hz.1, hz.2⟩)
  · exact ⟨U₀, U₁, hU₀o, hU₁o, hK₀U, hK₁U,
      fun z hz => (hBinv z).trans (hFC hz), fun z hz => (hBinv z).trans (hFT hz)⟩

theorem exists_ball_chart_of_cap_and_annulus
    {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [T2Space M]
    (C T : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 M ∞)
    {L R : ℝ} (hL : 0 < L) (hLR : L < R)
    (hC : closedBall (0 : E3) L ⊆ C.source)
    (hT : closedBall (0 : E3) R \ ball (0 : E3) L ⊆ T.source)
    {O : Set E3} (hO : IsOpen O) (hSO : sphere (0 : E3) L ⊆ O)
    (heq : EqOn C T O)
    (hinter : C '' closedBall (0 : E3) L ∩ T '' (closedBall (0 : E3) R \ ball (0 : E3) L) ⊆
      C '' sphere (0 : E3) L) :
    ∃ B : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 M ∞,
      closedBall (0 : E3) 1 ⊆ B.source ∧
      (∀ z ∈ closedBall (0 : E3) L, B (R⁻¹ • z) = C z) ∧
      (∀ z ∈ closedBall (0 : E3) R \ ball (0 : E3) L, B (R⁻¹ • z) = T z) ∧
      B '' ball (0 : E3) 1 = C '' closedBall (0 : E3) L ∪
        T '' (ball (0 : E3) R \ ball (0 : E3) L) := by
  obtain ⟨B, hBs, hBC, hBT, hBi, _⟩ :=
    exists_ball_chart_of_cap_and_annulus_eqOn_neighborhoods C T hL hLR hC hT hO hSO heq hinter
  exact ⟨B, hBs, hBC, hBT, hBi⟩

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/CapAnnulus.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/CapCylinder.lean ======
section


noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "Cylinder" => S2 × ℝ

private instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]

private def axialTranslate (L : ℝ) :
    PartialDiffeomorph IC IC Cylinder Cylinder ∞ where
  toPartialEquiv := {
    toFun := fun q => (q.1, q.2 - L)
    invFun := fun q => (q.1, q.2 + L)
    source := univ
    target := univ
    map_source' := fun _ _ => trivial
    map_target' := fun _ _ => trivial
    left_inv' := fun _ _ => by simp
    right_inv' := fun _ _ => by simp }
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := (contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const)).contMDiffOn
  contMDiffOn_invFun := (contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)).contMDiffOn

@[simp] private theorem axialTranslate_apply (L : ℝ) (q : Cylinder) :
    axialTranslate L q = (q.1, q.2 - L) := rfl

private def capTubeRadialAnnulusChart (T : PartialDiffeomorph IC (𝓡 3) Cylinder M ∞)
    (v : S2) (L : ℝ) :
    PartialDiffeomorph 𝓘(ℝ, E3) (𝓡 3) E3 M ∞ :=
  ((spherePolarChart (n := 2) v).symm.trans (axialTranslate L)).trans T

private theorem capTubeRadialAnnulusChart_source_mem
    (T : PartialDiffeomorph IC (𝓡 3) Cylinder M ∞) (v : S2) (L r : ℝ) (z : S2)
    (hr : 0 < r) (hT : (z, r - L) ∈ T.source) :
    r • (z : E3) ∈ (capTubeRadialAnnulusChart T v L).source := by
  refine ⟨⟨smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere z), mem_univ _⟩, ?_⟩
  change (axialTranslate L) ((spherePolarChart (n := 2) v).symm (r • (z : E3))) ∈ T.source
  rw [spherePolarChart_symm_apply, sphereDirection_pos_smul v z hr,
    axialTranslate_apply]
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere, mul_one] using hT

private theorem capTubeRadialAnnulusChart_apply
    (T : PartialDiffeomorph IC (𝓡 3) Cylinder M ∞) (v : S2) (L r : ℝ) (z : S2)
    (hr : 0 < r) :
    capTubeRadialAnnulusChart T v L (r • (z : E3)) = T (z, r - L) := by
  change T ((axialTranslate L) ((spherePolarChart (n := 2) v).symm (r • (z : E3)))) = _
  rw [spherePolarChart_symm_apply, sphereDirection_pos_smul v z hr,
    axialTranslate_apply]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere, mul_one]

theorem exists_ball_chart_of_ball_and_cylinder_eqOn_neighborhoods [T2Space M]
    (A : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 M ∞)
    (T : PartialDiffeomorph IC (𝓡 3) Cylinder M ∞)
    (hA : Metric.closedBall (0 : E3) 1 ⊆ A.source)
    (hT : univ ×ˢ Icc (0 : ℝ) 1 ⊆ T.source)
    (hboundary : A '' Metric.sphere (0 : E3) 1 = range (fun q : S2 => T (q, 0)))
    (hside : ∀ q : S2, ∀ a ∈ Icc (0 : ℝ) 1,
      T (q, a) ∈ A '' Metric.closedBall (0 : E3) 1 → a = 0) :
    ∃ B : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 M ∞,
      Metric.closedBall (0 : E3) 1 ⊆ B.source ∧
      B '' Metric.closedBall (0 : E3) 1 = A '' Metric.closedBall (0 : E3) 1 ∪ T '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
      ∃ F : E3 ≃ₘ⟮(𝓡 3), (𝓡 3)⟯ E3,
        F '' Metric.closedBall (0 : E3) 1 = Metric.closedBall (0 : E3) 1 ∧
        (∀ z ∈ Metric.closedBall (0 : E3) 1, B ((1 / 2 : ℝ) • z) = A (F z)) ∧
        (∀ q : S2, ∀ a ∈ Icc (0 : ℝ) 1,
          B (((a + 1) / 2) • (q : E3)) = T (q, a)) ∧
        ∃ V : Set Cylinder, IsOpen V ∧ univ ×ˢ Icc (0 : ℝ) 1 ⊆ V ∧
          EqOn (fun q => B (((q.2 + 1) / 2) • (q.1 : E3))) T V := by
  let _ : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  let v : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let R := capTubeRadialAnnulusChart T v 1
  have hRformula (z : E3) : R z = T (sphereDirection v z, ‖z‖ - 1) := rfl
  have hRsphere (q : S2) : R (q : E3) = T (q, 0) := by
    have he := capTubeRadialAnnulusChart_apply T v 1 1 q zero_lt_one
    simpa only [one_smul, sub_self] using he
  have hRsource : Metric.closedBall (0 : E3) 2 \ Metric.ball (0 : E3) 1 ⊆ R.source := by
    intro z hz
    have hlo : 1 ≤ ‖z‖ := le_of_not_gt (by simpa only [mem_ball_zero_iff] using hz.2)
    have hhi : ‖z‖ ≤ 2 := mem_closedBall_zero_iff.mp hz.1
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (by linarith : ‖z‖ ≠ 0)
    have he := capTubeRadialAnnulusChart_source_mem T v 1 ‖z‖
      (sphereDirection v z) (by linarith) (hT ⟨mem_univ _, by constructor <;> linarith⟩)
    simpa only [norm_smul_sphereDirection v hn] using he
  have hRsrcS : Metric.sphere (0 : E3) 1 ⊆ R.source := by
    intro z hz
    exact hRsource ⟨Metric.closedBall_subset_closedBall (by norm_num) (Metric.sphere_subset_closedBall hz),
      by simp only [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz, lt_self_iff_false, not_false_eq_true]⟩
  obtain ⟨η, hη, hηi⟩ := exists_sphere_diffeomorph_of_sphere_chart_and_cylinder_boundary
    A T (Metric.sphere_subset_closedBall.trans hA)
    (fun q => hT ⟨mem_univ _, le_rfl, zero_le_one⟩) hboundary
  have himages : A '' Metric.sphere (0 : E3) 1 = R '' Metric.sphere (0 : E3) 1 := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨η.symm ⟨z, hz⟩, (η.symm ⟨z, hz⟩).property,
        (hRsphere _).trans (hηi ⟨z, hz⟩)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨η ⟨z, hz⟩, (η ⟨z, hz⟩).property,
        (hη ⟨z, hz⟩).trans (hRsphere ⟨z, hz⟩).symm⟩
  let R₀ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict R
    (Metric.ball (0 : E3) 2) Metric.isOpen_ball
  let H := A.trans R₀.symm
  have hRs0 (z : E3) (hz : z ∈ Metric.sphere (0 : E3) 1) : z ∈ R₀.source :=
    ⟨hRsrcS hz, by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; norm_num⟩
  have hHs : Metric.sphere (0 : E3) 1 ⊆ H.source := by
    intro z hz
    refine ⟨hA (Metric.sphere_subset_closedBall hz), ?_⟩
    obtain ⟨w, hw, heq⟩ := himages ▸ mem_image_of_mem A hz
    change A z ∈ R₀.target
    have ht : R w ∈ R₀.target := R₀.map_source (hRs0 w hw)
    exact heq ▸ ht
  have hHimage : H '' Metric.sphere (0 : E3) 1 = Metric.sphere (0 : E3) 1 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨q, hq, heq⟩ := himages ▸ mem_image_of_mem A hw
      change R₀.symm (A w) ∈ Metric.sphere 0 1
      have hleft : R₀.symm (R q) = q := R₀.left_inv' (hRs0 q hq)
      rw [← heq, hleft]
      exact hq
    · intro hz
      obtain ⟨w, hw, heq⟩ := himages.symm ▸ mem_image_of_mem R hz
      refine ⟨w, hw, ?_⟩
      change R₀.symm (A w) = z
      rw [heq]
      exact R₀.left_inv' (hRs0 z hz)
  have hHmap : MapsTo H (Metric.closedBall (0 : E3) 1 ∩ H.source)
      (Metric.closedBall (0 : E3) 1) := by
    intro z hz
    have ht : A z ∈ R₀.target := hz.2.2
    have htarget := R₀.map_target ht
    have hnorm : ‖R₀.symm (A z)‖ < 2 := mem_ball_zero_iff.mp htarget.2
    rw [mem_closedBall_zero_iff]
    change ‖R₀.symm (A z)‖ ≤ 1
    by_contra! hgt
    let q := sphereDirection v (R₀.symm (A z))
    let a := ‖R₀.symm (A z)‖ - 1
    have ha : a ∈ Icc (0 : ℝ) 1 := by dsimp only [a]; constructor <;> linarith
    have heq : T (q, a) = A z := by
      exact (hRformula (R₀.symm (A z))).symm.trans (R₀.right_inv' ht)
    have hmem : T (q, a) ∈ A '' Metric.closedBall (0 : E3) 1 := by
      rw [heq]
      exact mem_image_of_mem A hz.1
    have ha0 := hside q a ha hmem
    dsimp only [a] at ha0
    linarith
  obtain ⟨F, hFball, V, hVo, hSV, hVH, hFH⟩ :=
    exists_diffeomorph_eqOn_neighborhood_of_sphere_preserving_partialDiffeomorph H hHs hHimage hHmap
  let C := F.symm.toPartialDiffeomorph.trans A
  have hFinvball : F.symm '' Metric.closedBall (0 : E3) 1 = Metric.closedBall (0 : E3) 1 := by
    calc
      F.symm '' Metric.closedBall (0 : E3) 1 =
          F.symm '' (F '' Metric.closedBall (0 : E3) 1) := congrArg (Set.image F.symm) hFball.symm
      _ = Metric.closedBall (0 : E3) 1 := by
        rw [Set.image_image]
        simp only [F.symm_apply_apply, image_id']
  have hCs : Metric.closedBall (0 : E3) 1 ⊆ C.source := by
    intro z hz
    refine ⟨mem_univ _, hA ?_⟩
    exact hFinvball ▸ mem_image_of_mem F.symm hz
  let O := F '' V
  have hOo : IsOpen O := F.toHomeomorph.isOpenMap V hVo
  have hSO : Metric.sphere (0 : E3) 1 ⊆ O := by
    intro z hz
    obtain ⟨w, hw, heq⟩ := hHimage.symm ▸ hz
    exact ⟨w, hSV hw, (hFH (hSV hw)).trans heq⟩
  have hCR : EqOn C R O := by
    rintro z ⟨w, hw, rfl⟩
    change A (F.symm (F w)) = R (F w)
    rw [F.symm_apply_apply, hFH hw]
    exact (R₀.right_inv' (hVH hw).2).symm
  have hCimage : C '' Metric.closedBall (0 : E3) 1 = A '' Metric.closedBall (0 : E3) 1 := by
    change (A ∘ F.symm) '' Metric.closedBall (0 : E3) 1 = _
    rw [Set.image_comp, hFinvball]
  have hinter : C '' Metric.closedBall (0 : E3) 1 ∩
      R '' (Metric.closedBall (0 : E3) 2 \ Metric.ball (0 : E3) 1) ⊆
      C '' Metric.sphere (0 : E3) 1 := by
    rintro y ⟨hy, z, hz, rfl⟩
    have hlo : 1 ≤ ‖z‖ := le_of_not_gt (by simpa only [mem_ball_zero_iff] using hz.2)
    have hhi : ‖z‖ ≤ 2 := mem_closedBall_zero_iff.mp hz.1
    have ha : ‖z‖ - 1 ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith
    have hz0 := hside (sphereDirection v z) (‖z‖ - 1) ha (by
      rw [← hRformula, ← hCimage]
      exact hy)
    have hzs : z ∈ Metric.sphere (0 : E3) 1 := mem_sphere_zero_iff_norm.mpr (by linarith)
    exact ⟨z, hzs, hCR (hSO hzs)⟩
  obtain ⟨B, hBs, hBC, hBR, _, V₀, V₁, _, hV₁o, _, hKV₁, _, hBV₁⟩ :=
    exists_ball_chart_of_cap_and_annulus_eqOn_neighborhoods C R
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    hCs hRsource hOo hSO hCR hinter
  have hcap (z : E3) (hz : z ∈ Metric.closedBall (0 : E3) 1) :
      B ((1 / 2 : ℝ) • z) = A (F.symm z) := by
    have he := hBC z hz
    change B ((2 : ℝ)⁻¹ • z) = A (F.symm z) at he
    simpa using he
  have htube (q : S2) (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
      B (((a + 1) / 2) • (q : E3)) = T (q, a) := by
    have hn : ‖(a + 1) • (q : E3)‖ = a + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ha.1]), norm_eq_of_mem_sphere, mul_one]
    have he := hBR ((a + 1) • (q : E3)) ⟨by rw [mem_closedBall_zero_iff, hn]; linarith [ha.2],
      by rw [mem_ball_zero_iff, hn]; linarith [ha.1]⟩
    have hscale : (2 : ℝ)⁻¹ • ((a + 1) • (q : E3)) = ((a + 1) / 2) • (q : E3) := by
      rw [smul_smul]; congr 1; ring
    rw [hscale] at he
    exact he.trans (by simpa only [add_sub_cancel_right] using
      capTubeRadialAnnulusChart_apply T v 1 (a + 1) q (by linarith [ha.1]))
  have hneighborhood : ∃ V : Set Cylinder, IsOpen V ∧ univ ×ˢ Icc (0 : ℝ) 1 ⊆ V ∧
      EqOn (fun q => B (((q.2 + 1) / 2) • (q.1 : E3))) T V := by
    let V : Set Cylinder := {q | -1 < q.2} ∩
      (fun q : Cylinder => (q.2 + 1) • (q.1 : E3)) ⁻¹' V₁
    have hVo : IsOpen V :=
      (isOpen_lt continuous_const continuous_snd).inter
        (hV₁o.preimage ((continuous_snd.add continuous_const).smul
          (continuous_subtype_val.comp continuous_fst)))
    have hcontains : univ ×ˢ Icc (0 : ℝ) 1 ⊆ V := by
      intro q hq
      refine ⟨by change -1 < q.2; linarith [hq.2.1], hKV₁ ?_⟩
      have hn : ‖(q.2 + 1) • (q.1 : E3)‖ = q.2 + 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hq.2.1]),
          norm_eq_of_mem_sphere, mul_one]
      constructor
      · rw [mem_closedBall_zero_iff, hn]; linarith [hq.2.2]
      · rw [mem_ball_zero_iff, hn]; linarith [hq.2.1]
    refine ⟨V, hVo, hcontains, ?_⟩
    intro q hq
    have he := hBV₁ hq.2
    change B (2⁻¹ • ((q.2 + 1) • (q.1 : E3))) = R ((q.2 + 1) • (q.1 : E3)) at he
    have hscale : (2 : ℝ)⁻¹ • ((q.2 + 1) • (q.1 : E3)) =
        ((q.2 + 1) / 2) • (q.1 : E3) := by rw [smul_smul]; congr 1; ring
    rw [hscale] at he
    exact he.trans (by
      simpa only [add_sub_cancel_right] using
        capTubeRadialAnnulusChart_apply T v 1 (q.2 + 1) q.1 (by have h := hq.1; change -1 < q.2 at h; linarith))
  refine ⟨B, hBs, ?_, F.symm, hFinvball, hcap, htube, hneighborhood⟩
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    by_cases hsmall : ‖z‖ ≤ 1 / 2
    · left
      have h2z : (2 : ℝ) • z ∈ Metric.closedBall (0 : E3) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul]; norm_num; linarith
      have hval := hcap ((2 : ℝ) • z) h2z
      simp only [smul_smul] at hval
      norm_num at hval
      rw [hval]
      exact mem_image_of_mem A (hFinvball ▸ mem_image_of_mem F.symm h2z)
    · right
      have hpos : 0 < ‖z‖ := by linarith
      let a := 2 * ‖z‖ - 1
      have ha : a ∈ Icc (0 : ℝ) 1 := by dsimp only [a]; constructor <;> linarith
      have he := htube (sphereDirection v z) a ha
      have hs : ((a + 1) / 2) • (sphereDirection v z : E3) = z := by
        have hh : (a + 1) / 2 = ‖z‖ := by dsimp only [a]; ring
        rw [hh, norm_smul_sphereDirection v (norm_ne_zero_iff.mp hpos.ne')]
      rw [hs] at he
      rw [he]
      exact ⟨(sphereDirection v z, a), ⟨mem_univ _, ha⟩, rfl⟩
  · rintro (hy | hy)
    · obtain ⟨z, hz, rfl⟩ := hy
      refine ⟨(1 / 2 : ℝ) • F z, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul]
        have hfz : ‖F z‖ ≤ 1 := mem_closedBall_zero_iff.mp (hFball ▸ mem_image_of_mem F hz)
        norm_num
        linarith
      · rw [hcap _ (hFball ▸ mem_image_of_mem F hz), F.symm_apply_apply]
    · obtain ⟨⟨q, a⟩, ha, rfl⟩ := hy
      refine ⟨((a + 1) / 2) • (q : E3), ?_, htube q a ha.2⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [ha.2.1] : (0 : ℝ) ≤ (a + 1) / 2), norm_eq_of_mem_sphere, mul_one]
      linarith [ha.2.2]

theorem exists_ball_chart_of_ball_and_cylinder [T2Space M]
    (A : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 M ∞)
    (T : PartialDiffeomorph IC (𝓡 3) Cylinder M ∞)
    (hA : Metric.closedBall (0 : E3) 1 ⊆ A.source)
    (hT : univ ×ˢ Icc (0 : ℝ) 1 ⊆ T.source)
    (hboundary : A '' Metric.sphere (0 : E3) 1 = range (fun q : S2 => T (q, 0)))
    (hside : ∀ q : S2, ∀ a ∈ Icc (0 : ℝ) 1,
      T (q, a) ∈ A '' Metric.closedBall (0 : E3) 1 → a = 0) :
    ∃ B : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 M ∞,
      Metric.closedBall (0 : E3) 1 ⊆ B.source ∧
      B '' Metric.closedBall (0 : E3) 1 = A '' Metric.closedBall (0 : E3) 1 ∪ T '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
      ∃ F : E3 ≃ₘ⟮(𝓡 3), (𝓡 3)⟯ E3,
        F '' Metric.closedBall (0 : E3) 1 = Metric.closedBall (0 : E3) 1 ∧
        (∀ z ∈ Metric.closedBall (0 : E3) 1, B ((1 / 2 : ℝ) • z) = A (F z)) ∧
        ∀ q : S2, ∀ a ∈ Icc (0 : ℝ) 1,
          B (((a + 1) / 2) • (q : E3)) = T (q, a) := by
  obtain ⟨B, hBs, hBU, F, hF, hcore, htube, _⟩ :=
    exists_ball_chart_of_ball_and_cylinder_eqOn_neighborhoods A T hA hT hboundary hside
  exact ⟨B, hBs, hBU, F, hF, hcore, htube⟩

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/CapCylinder.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CapCoreCylinderAbsorption.lean ======
section


noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [T2Space M]

theorem CapCore.nonempty_union_cylinder
    {X : Set M} (cap : CapCore X) (T : PartialDiffeomorph IC I3 Cylinder M ∞)
    (hT : univ ×ˢ Icc (0 : ℝ) 1 ⊆ T.source)
    (hfront : frontier X = range (fun q : Sphere 2 => T (q, 0)))
    (hside : ∀ q : Sphere 2, ∀ a ∈ Icc (0 : ℝ) 1, T (q, a) ∈ X → a = 0) :
    Nonempty (CapCore (X ∪ T '' (univ ×ˢ Icc (0 : ℝ) 1))) := by
  cases cap with
  | ball C hC hX =>
    have hboundary : C '' sphere (0 : ThreeSpace) 1 = range (fun q : Sphere 2 => T (q, 0)) := by
      rw [← hX] at hfront
      rw [← C.image_frontier_of_isCompact (isCompact_closedBall _ _) hC,
        frontier_closedBall _ one_ne_zero] at hfront
      exact hfront
    obtain ⟨B, hB, hBi, _⟩ :=
      DifferentialGeometry.Topology.Manifold.exists_ball_chart_of_ball_and_cylinder_eqOn_neighborhoods
        C T hC hT hboundary (fun q a ha h => hside q a ha (hX ▸ h))
    exact ⟨CapCore.ball B hB (hX ▸ hBi)⟩
  | projective Z pr b hb P hP hX =>
    have hb1 : closedBall (0 : ThreeSpace) 1 ⊆ b.source :=
      (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)).trans hb
    have hK : IsCompact (b '' Metric.ball (0 : ThreeSpace) 1)ᶜ :=
      (b.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
        (ball_subset_closedBall.trans hb1)).isClosed_compl.isCompact
    have hboundary : P '' (b '' sphere (0 : ThreeSpace) 1) = range (fun q : Sphere 2 => T (q, 0)) := by
      rw [DifferentialGeometry.Topology.Manifold.image_sphere_eq_frontier_of_ball_complement
        b P hb1 hK hP, hX, hfront]
    obtain ⟨B, F, hF, hBs, hBi, _, _, _⟩ :=
      DifferentialGeometry.Topology.Manifold.exists_ball_complement_chart_of_ball_complement_and_cylinder
        b P T hb1 hP hT hboundary (fun q a ha h => hside q a ha (hX ▸ h))
    let D : ThreeSpace ≃ₘ[ℝ] ThreeSpace :=
      (LinearEquiv.smulOfNeZero ℝ ThreeSpace (1 / 2 : ℝ) (by norm_num)).toContinuousLinearEquiv.toDiffeomorph
    let b' := (D.toPartialDiffeomorph.trans F.toPartialDiffeomorph).trans b
    have hb' : closedBall (0 : ThreeSpace) 2 ⊆ b'.source := by
      intro z hz
      refine ⟨⟨mem_univ _, mem_univ _⟩, hb1 ?_⟩
      apply hF.subset
      refine ⟨(1 / 2 : ℝ) • z, ?_, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul]
      have hn := mem_closedBall_zero_iff.mp hz
      norm_num
      linarith
    have hball : b' '' Metric.ball (0 : ThreeSpace) 1 =
        (b ∘ F) '' Metric.ball (0 : ThreeSpace) (1 / 2) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(1 / 2 : ℝ) • z, ?_, rfl⟩
        rw [mem_ball_zero_iff, norm_smul]
        have hn := mem_ball_zero_iff.mp hz
        norm_num
        linarith
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(2 : ℝ) • z, ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_smul]
          have hn := mem_ball_zero_iff.mp hz
          norm_num
          linarith
        · change b (F ((1 / 2 : ℝ) • ((2 : ℝ) • z))) = b (F z)
          rw [smul_smul]
          norm_num
    exact ⟨CapCore.projective Z pr b' hb' B (hball.symm ▸ hBs) (hball.symm ▸ hX ▸ hBi)⟩

theorem CapCore.subset_or_nonempty_union_cylinder_of_frontier
    {K : Set M} (cap : CapCore K)
    (A : PartialDiffeomorph IC I3 Cylinder M ∞)
    (hA : univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source)
    (hfront : frontier K = range (fun q : Sphere 2 => A (q,1))) :
    A '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ K ∨
      Nonempty (CapCore (K ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1))) ∧
        K ∩ A '' (univ ×ˢ Icc (0 : ℝ) 1) = range (fun q : Sphere 2 => A (q,1)) ∧
        frontier (K ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1)) =
          range (fun q : Sphere 2 => A (q,0)) := by
  let L := A '' (univ ×ˢ Icc (0 : ℝ) 1)
  have hLc : IsCompact L := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (A.contMDiffOn_toFun.continuousOn.mono hA)
  have hLr : closure (interior L) = L := by
    apply A.toOpenPartialHomeomorph.closure_interior_image_of_subset_source hA _ hLc.isClosed
    rw [interior_prod_eq,interior_univ,interior_Icc,closure_prod_eq,closure_univ,closure_Ioo zero_ne_one]
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) zero_le_one)
  have hLint : IsPreconnected (interior L) := by
    have hi : interior L = A '' (univ ×ˢ Ioo (0 : ℝ) 1) := by
      have hh := A.toOpenPartialHomeomorph.image_interior_of_subset_source hA
      change A '' interior (univ ×ˢ Icc (0 : ℝ) 1) = interior L at hh
      rw [interior_prod_eq, interior_univ, interior_Icc] at hh
      exact hh.symm
    rw [hi]
    exact (isPreconnected_univ.prod isPreconnected_Ioo).image _
      (A.contMDiffOn_toFun.continuousOn.mono ((prod_mono subset_rfl Ioo_subset_Icc_self).trans hA))
  have hends : frontier L = range (fun q : Sphere 2 => A (q,1)) ∪
      range (fun q : Sphere 2 => A (q,0)) := by
    have h := A.toOpenPartialHomeomorph.image_frontier_of_subset_source hA
      (isClosed_univ.prod isClosed_Icc) hLc.isClosed
    change A '' frontier (univ ×ˢ Icc (0 : ℝ) 1) = frontier L at h
    rw [frontier_univ_prod_eq,frontier_Icc zero_le_one] at h
    rw [← h]
    ext y
    constructor
    · rintro ⟨⟨q,t⟩,⟨_,ht⟩,rfl⟩
      rcases ht with ht | ht
      · have ht : t = 0 := ht
        subst t
        exact Or.inr (mem_range_self q)
      · have ht : t = 1 := ht
        subst t
        exact Or.inl (mem_range_self q)
    · rintro (⟨q,rfl⟩ | ⟨q,rfl⟩)
      · exact ⟨(q,1),⟨mem_univ _,Or.inr rfl⟩,rfl⟩
      · exact ⟨(q,0),⟨mem_univ _,Or.inl rfl⟩,rfl⟩
  have hdis : Disjoint (range (fun q : Sphere 2 => A (q,1)))
      (range (fun q : Sphere 2 => A (q,0))) := by
    rw [disjoint_left]
    rintro y ⟨q,hq⟩ ⟨r,hr⟩
    have hh := congrArg Prod.snd (A.injOn (hA ⟨mem_univ _,by norm_num⟩)
      (hA ⟨mem_univ _,by norm_num⟩) (hq.trans hr.symm))
    norm_num at hh
  have hclosed : IsClosed (range (fun q : Sphere 2 => A (q,0))) :=
    (isCompact_range (A.contMDiffOn_toFun.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) (fun q => hA ⟨mem_univ _,by norm_num⟩))).isClosed
  let shift : Cylinder ≃ₜ Cylinder :=
    { toFun := fun q => (q.1,1+q.2)
      invFun := fun q => (q.1,q.2-1)
      left_inv := by intro q; ext <;> simp
      right_inv := by intro q; ext <;> simp
      continuous_toFun := continuous_fst.prodMk (continuous_const.add continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_const) }
  let T := shift.transOpenPartialHomeomorph A.toOpenPartialHomeomorph
  have hT0 (q : Sphere 2) : T (q,0) = A (q,1) := by change A (q,1+0)=_; rw [add_zero]
  have hTs (q : Sphere 2) : (q,0) ∈ T.source := by
    change (q,1+0) ∈ A.source
    rw [add_zero]
    exact hA ⟨mem_univ _,by norm_num⟩
  rcases DifferentialGeometry.Topology.subset_or_fill_of_shared_cylinder_boundary T hTs
      hLr cap.closure_interior_carrier hLint hclosed
      (by simpa only [hT0] using hends)
      (by simpa only [hT0] using hfront)
      (by simpa only [hT0] using hdis) with hsub | ⟨hinter,_,hunion,_⟩
  · exact Or.inl hsub
  · right
    let D : Cylinder ≃ₘ⟮IC,IC⟯ Cylinder :=
      Diffeomorph.fiberwiseAffine (fun _ => (1:ℝ)) (fun _ => (-1:ℝ))
        contMDiff_const contMDiff_const (fun _ => by norm_num)
    let B := D.toPartialDiffeomorph.trans A
    have hB (q : Sphere 2) (t : ℝ) : B (q,t) = A (q,1-t) := by
      change A (q,1+(-1)*t) = A (q,1-t)
      have he : (1 : ℝ) + (-1) * t = 1 - t := by ring
      rw [he]
    have hBs : univ ×ˢ Icc (0 : ℝ) 1 ⊆ B.source := by
      rintro ⟨q,t⟩ ⟨_,ht⟩
      refine ⟨mem_univ _, hA ?_⟩
      change (q, 1 + (-1) * t) ∈ univ ×ˢ Icc (0 : ℝ) 1
      exact ⟨mem_univ _, by constructor <;> linarith [ht.1, ht.2]⟩
    have hBi : B '' (univ ×ˢ Icc (0 : ℝ) 1) = L := by
      ext y
      constructor
      · rintro ⟨⟨q,t⟩,⟨_,ht⟩,rfl⟩
        exact ⟨(q,1-t),⟨mem_univ _,by constructor <;> linarith [ht.1,ht.2]⟩,(hB q t).symm⟩
      · rintro ⟨⟨q,t⟩,⟨_,ht⟩,rfl⟩
        refine ⟨(q,1-t),⟨mem_univ _,by constructor <;> linarith [ht.1,ht.2]⟩,?_⟩
        rw [hB,sub_sub_cancel]
    have hfrontB : frontier K = range (fun q : Sphere 2 => B (q,0)) := by
      simpa only [hB,sub_zero] using hfront
    have hside (q : Sphere 2) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hq : B (q,t) ∈ K) : t = 0 := by
      have hmem : B (q,t) ∈ K ∩ L := ⟨hq,hBi ▸ mem_image_of_mem B ⟨mem_univ _,ht⟩⟩
      have hf := hinter ▸ hmem
      obtain ⟨z,hz⟩ := hf
      change T (z,0) = B (q,t) at hz
      rw [hT0] at hz
      have he : A (z,1) = A (q,1-t) := hz.trans (hB q t)
      have hh := congrArg Prod.snd (A.injOn (hA ⟨mem_univ _,by norm_num⟩)
        (hA ⟨mem_univ _,by constructor <;> linarith [ht.1,ht.2]⟩) he)
      linarith
    have hc := cap.nonempty_union_cylinder B hBs hfrontB hside
    rw [hBi] at hc
    refine ⟨hc, ?_, ?_⟩
    · simpa only [hT0] using hinter
    · simpa only [union_comm] using hunion


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CapCoreCylinderAbsorption.lean ======
