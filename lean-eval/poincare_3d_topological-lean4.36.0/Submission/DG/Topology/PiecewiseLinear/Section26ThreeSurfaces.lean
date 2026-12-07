-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/FoldCrossing.lean, DifferentialGeometry/Topology/PiecewiseLinear/TwoFoldCrossing.lean, DifferentialGeometry/Topology/PiecewiseLinear/ExistsTriodChartAtCommonBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/TriodFrontierWitnesses.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceInteriorFrontierContact.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section26ThreeSurfaces.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Submission.DG.Topology.PiecewiseLinear.ManifoldSubdivision
import Submission.DG.Topology.PiecewiseLinear.BoundaryOfBall
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphOpen
import Submission.DG.Topology.PiecewiseLinear.VertexChartTransport
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Submission.DG.Topology.PiecewiseLinear.BoundedSurfaceComponent
import Submission.DG.Topology.PiecewiseLinear.SurfaceComplement
import Submission.DG.Topology.PiecewiseLinear.BoundaryGluing
import Submission.DG.Topology.PiecewiseLinear.ManifoldInteriorDensity
import Submission.DG.Topology.PiecewiseLinear.ManifoldInteriorConnected
import Submission.DG.Topology.PiecewiseLinear.MoiseChain
import Submission.DG.Topology.PiecewiseLinear.SurfaceInteriorFrontierOpen

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/FoldCrossing.lean ======
section


open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_isPLHomeomorphOn_straighten_fold [FiniteDimensional ℝ E]
    {S T : Submodule ℝ E} (hcompl : IsCompl S T) {u v : E}
    (hu : u ∉ S) (hv : v ∉ S) (hnot : ∀ c : ℝ, 0 < c → v - c • u ∉ S) :
    ∃ (w : E) (h : E → E), w ∈ T ∧ w ≠ 0 ∧ u - w ∈ S ∧
      IsPLHomeomorphOn h univ univ ∧ EqOn h id (S : Set E) ∧
      h '' (T : Set E) = (T : Set E) ∧
      h '' ({y | ∃ s ∈ S, ∃ r : ℝ, 0 ≤ r ∧ y = s + r • u} ∪
        {y | ∃ s ∈ S, ∃ r : ℝ, 0 ≤ r ∧ y = s + r • v}) =
          (S ⊔ Submodule.span ℝ {w} : Submodule ℝ E) := by
  have hdecomp : ∀ z : E, ∃ s ∈ S, ∃ t ∈ T, s + t = z := by
    intro z
    apply Submodule.mem_sup.mp
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨s, hs, w, hwT, hsw⟩ := hdecomp u
  obtain ⟨t, ht, z, hzT, htz⟩ := hdecomp v
  have huw : u - w ∈ S := by simpa only [← hsw, add_sub_cancel_right] using hs
  have hvz : v - z ∈ S := by simpa only [← htz, add_sub_cancel_right] using ht
  have hw : w ≠ 0 := by
    intro hw0
    apply hu
    simpa only [hw0, sub_zero] using huw
  have hz : z ≠ 0 := by
    intro hz0
    apply hv
    simpa only [hz0, sub_zero] using hvz
  have hn : ∀ c : ℝ, 0 < c → z ≠ c • w := by
    intro c hc hzw
    apply hnot c hc
    have heq : v - c • u = (v - z) - c • (u - w) := by
      rw [hzw]
      module
    rw [heq]
    exact S.sub_mem hvz (S.smul_mem c huw)
  obtain ⟨h, hh, hfix, hT, hfold⟩ :=
    exists_isPLHomeomorphOn_straighten_two_halfSpaces hcompl.disjoint hwT hzT hw hz hn
  refine ⟨w, h, hwT, hw, huw, hh, hfix, hT, ?_⟩
  rw [halfSpace_eq_of_sub_mem S huw, halfSpace_eq_of_sub_mem S hvz]
  exact hfold

theorem hasPLCrossingAt_of_fold [FiniteDimensional ℝ E]
    {S T : Submodule ℝ E} (hSdim : Module.finrank ℝ S = 1)
    (hTdim : Module.finrank ℝ T = 2) (hcompl : IsCompl S T) {u v x : E}
    (hu : u ∉ S) (hv : v ∉ S) (hnot : ∀ c : ℝ, 0 < c → v - c • u ∉ S)
    {A B : Set E}
    (hA : ∀ᶠ y in 𝓝 x, y ∈ A ↔
      (∃ s ∈ S, ∃ r : ℝ, 0 ≤ r ∧ y - x = s + r • u) ∨
        ∃ s ∈ S, ∃ r : ℝ, 0 ≤ r ∧ y - x = s + r • v)
    (hB : ∀ᶠ y in 𝓝 x, y ∈ B ↔ y - x ∈ T) :
    HasPLCrossingAt A B x := by
  obtain ⟨w, f, hwT, hw, _, hf, hfix, hT, hfold⟩ :=
    exists_isPLHomeomorphOn_straighten_fold hcompl hu hv hnot
  let P : Submodule ℝ E := S ⊔ Submodule.span ℝ {w}
  have hwS : w ∉ S := fun hwS => hw (Submodule.disjoint_def.mp hcompl.disjoint _ hwS hwT)
  have hspan : Module.finrank ℝ (Submodule.span ℝ ({w} : Set E)) = 1 :=
    finrank_span_singleton hw
  have hI0 : Module.finrank ℝ (S ⊓ Submodule.span ℝ {w} : Submodule ℝ E) = 0 :=
    Submodule.finrank_eq_zero.mpr (disjoint_iff.mp (Submodule.disjoint_span_singleton_of_notMem
        hwS))
  have hPdim : Module.finrank ℝ P = 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span ℝ {w})
    change Module.finrank ℝ P + _ = _ at h
    omega
  have hPT : P ⊔ T = ⊤ := by
    apply top_unique
    rw [← hcompl.sup_eq_top]
    exact sup_le_sup le_sup_left le_rfl
  have hdim : Module.finrank ℝ E = 3 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S T
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot] at h
    omega
  have hIdim : Module.finrank ℝ (P ⊓ T : Submodule ℝ E) = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq P T
    rw [hPT, finrank_top] at h
    omega
  have hfinj : Function.Injective f := fun a b hab =>
    hf.bijOn.injOn (mem_univ a) (mem_univ b) hab
  have hmem : ∀ (C : Set E) (y : E), f y ∈ f '' C ↔ y ∈ C := by
    intro C y
    exact hfinj.mem_set_image
  let h : E → E := fun y => f (y - x)
  have hh : IsPLHomeomorphOn h univ univ := by
    have hcomp := (isPLHomeomorphOn_add_const (-x)).trans hf
    apply hcomp.congr
    intro y _
    change f (y - x) = f (y + -x)
    rw [sub_eq_add_neg]
  have hhx : h x = 0 := by
    change f (x - x) = 0
    rw [sub_self]
    exact hfix S.zero_mem
  refine ⟨univ, univ, h, P, T, 0, 0, isOpen_univ, isOpen_univ, mem_univ x,
    hh, hhx, hPdim, hTdim, hIdim, hPT, Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_⟩
  filter_upwards [hA, hB] with y hyA hyB
  simp only [LinearMap.zero_apply, le_refl, and_true]
  constructor
  · have hm := hmem ({z | ∃ s ∈ S, ∃ r : ℝ, 0 ≤ r ∧ z = s + r • u} ∪
        {z | ∃ s ∈ S, ∃ r : ℝ, 0 ≤ r ∧ z = s + r • v}) (y - x)
    rw [hfold] at hm
    exact hyA.trans hm.symm
  · have hm := hmem (T : Set E) (y - x)
    rw [hT] at hm
    exact hyB.trans hm.symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/FoldCrossing.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TwoFoldCrossing.lean ======
section


open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def linearHalfSpace (S : Submodule ℝ E) (u : E) : Set E :=
  {x | ∃ s ∈ S, ∃ r : ℝ, 0 ≤ r ∧ x = s + r • u}

def foldedPlane (S : Submodule ℝ E) (u v : E) : Set E :=
  linearHalfSpace S u ∪ linearHalfSpace S v

theorem linearHalfSpace_smul_of_pos (S : Submodule ℝ E) (u : E) {c : ℝ} (hc : 0 < c) :
    linearHalfSpace S (c • u) = linearHalfSpace S u := by
  ext x
  constructor
  · rintro ⟨s, hs, r, hr, rfl⟩
    refine ⟨s, hs, r * c, mul_nonneg hr hc.le, ?_⟩
    rw [smul_smul]
  · rintro ⟨s, hs, r, hr, rfl⟩
    refine ⟨s, hs, r / c, div_nonneg hr hc.le, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ hc.ne']

theorem linearHalfSpace_eq_of_sub_mem (S : Submodule ℝ E) {u v : E}
    (huv : u - v ∈ S) : linearHalfSpace S u = linearHalfSpace S v :=
  halfSpace_eq_of_sub_mem S huv

theorem exists_common_direction_of_eq_apply {S T : Submodule ℝ E}
    (ℓ : E →ₗ[ℝ] ℝ) (hST : S ⊔ T = LinearMap.ker ℓ) {u v : E}
    (huv : ℓ u = ℓ v) :
    ∃ w : E, u - w ∈ S ∧ v - w ∈ T ∧ ℓ w = ℓ u := by
  have hd : u - v ∈ S ⊔ T := by
    rw [hST, LinearMap.mem_ker, map_sub, huv, sub_self]
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp hd
  refine ⟨u - s, ?_, ?_, ?_⟩
  · have heq : u - (u - s) = s := by abel
    rw [heq]
    exact hs
  · have heq : v - (u - s) = -t := by
      calc
        v - (u - s) = -(u - v) + s := by abel
        _ = -(s + t) + s := by rw [← hst]
        _ = -t := by abel
    rw [heq]
    exact T.neg_mem ht
  · have hsKer : s ∈ LinearMap.ker ℓ := by
      rw [← hST]
      exact Submodule.mem_sup_left hs
    rw [map_sub, LinearMap.mem_ker.mp hsKer, sub_zero]

theorem exists_isPLHomeomorphOn_straighten_two_folds [FiniteDimensional ℝ E]
    (ℓ : E →ₗ[ℝ] ℝ) {S T : Submodule ℝ E}
    (hST : S ⊔ T = LinearMap.ker ℓ) {aPos aNeg bPos bNeg : E}
    (haPos : 0 < ℓ aPos) (haNeg : ℓ aNeg < 0)
    (hbPos : 0 < ℓ bPos) (hbNeg : ℓ bNeg < 0) :
    ∃ (w : E) (h : E → E), ℓ w = 1 ∧ IsPLHomeomorphOn h univ univ ∧
      EqOn h id (LinearMap.ker ℓ : Set E) ∧
        h '' foldedPlane S aPos aNeg = (S ⊔ Submodule.span ℝ {w} : Submodule ℝ E) ∧
          h '' foldedPlane T bPos bNeg = (T ⊔ Submodule.span ℝ {w} : Submodule ℝ E) := by
  let a₁ := (ℓ aPos)⁻¹ • aPos
  let b₁ := (ℓ bPos)⁻¹ • bPos
  let a₂ := (-ℓ aNeg)⁻¹ • aNeg
  let b₂ := (-ℓ bNeg)⁻¹ • bNeg
  have ha₁ : ℓ a₁ = 1 := by
    simp only [a₁, map_smul, smul_eq_mul, inv_mul_cancel₀ haPos.ne']
  have hb₁ : ℓ b₁ = 1 := by
    simp only [b₁, map_smul, smul_eq_mul, inv_mul_cancel₀ hbPos.ne']
  have ha₂ : ℓ a₂ = -1 := by
    simp only [a₂, map_smul, smul_eq_mul, inv_neg, neg_mul,
      inv_mul_cancel₀ haNeg.ne]
  have hb₂ : ℓ b₂ = -1 := by
    simp only [b₂, map_smul, smul_eq_mul, inv_neg, neg_mul,
      inv_mul_cancel₀ hbNeg.ne]
  obtain ⟨w, hawS, hbwT, hw⟩ :=
    exists_common_direction_of_eq_apply ℓ hST (ha₁.trans hb₁.symm)
  obtain ⟨z, hazS, hbzT, hz⟩ :=
    exists_common_direction_of_eq_apply ℓ hST (ha₂.trans hb₂.symm)
  have hw1 : ℓ w = 1 := hw.trans ha₁
  have hzm1 : ℓ z = -1 := hz.trans ha₂
  have hwpos : 0 < ℓ w := by rw [hw1]; norm_num
  have hzneg : ℓ z < 0 := by rw [hzm1]; norm_num
  obtain ⟨h, hh, hfix, hru, hrv, hadd, _⟩ :=
    exists_isPLHomeomorphOn_straighten_rays ℓ hwpos hzneg
  have hSker : S ≤ LinearMap.ker ℓ := by
    intro s hs
    rw [← hST]
    exact Submodule.mem_sup_left hs
  have hTker : T ≤ LinearMap.ker ℓ := by
    intro t ht
    rw [← hST]
    exact Submodule.mem_sup_right ht
  have himage : ∀ R : Submodule ℝ E, R ≤ LinearMap.ker ℓ →
      h '' foldedPlane R w z = (R ⊔ Submodule.span ℝ {w} : Submodule ℝ E) := by
    intro R hR
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      rcases hx with ⟨s, hs, r, hr, rfl⟩ | ⟨s, hs, r, hr, rfl⟩
      · rw [hadd s (r • w) (LinearMap.mem_ker.mp (hR hs)), hru r hr]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hs)
          (Submodule.mem_sup_right (Submodule.smul_mem _ r
            (Submodule.subset_span (Set.mem_singleton w))))
      · rw [hadd s (r • z) (LinearMap.mem_ker.mp (hR hs)), hrv r hr]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hs)
          (Submodule.mem_sup_right (Submodule.smul_mem _ _
            (Submodule.subset_span (Set.mem_singleton w))))
    · intro y hy
      obtain ⟨s, hs, p, hp, hsp⟩ := Submodule.mem_sup.mp hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hp
      by_cases hc : 0 ≤ c
      · refine ⟨s + c • w, Or.inl ⟨s, hs, c, hc, rfl⟩, ?_⟩
        rw [hadd s (c • w) (LinearMap.mem_ker.mp (hR hs)), hru c hc]
        exact hsp
      · have hc' : 0 ≤ -c := neg_nonneg.mpr (le_of_not_ge hc)
        refine ⟨s + (-c) • z, Or.inr ⟨s, hs, -c, hc', rfl⟩, ?_⟩
        calc
          h (s + (-c) • z) = s + h ((-c) • z) :=
            hadd s ((-c) • z) (LinearMap.mem_ker.mp (hR hs))
          _ = s + ((-c) * (ℓ z / ℓ w)) • w := by rw [hrv (-c) hc']
          _ = s + c • w := by rw [hzm1, hw1]; module
          _ = y := hsp
  have hSaPos : linearHalfSpace S aPos = linearHalfSpace S w := by
    calc
      linearHalfSpace S aPos = linearHalfSpace S a₁ :=
        (linearHalfSpace_smul_of_pos S aPos (inv_pos.mpr haPos)).symm
      _ = linearHalfSpace S w := linearHalfSpace_eq_of_sub_mem S hawS
  have hSaNeg : linearHalfSpace S aNeg = linearHalfSpace S z := by
    calc
      linearHalfSpace S aNeg = linearHalfSpace S a₂ :=
        (linearHalfSpace_smul_of_pos S aNeg (inv_pos.mpr (neg_pos.mpr haNeg))).symm
      _ = linearHalfSpace S z := linearHalfSpace_eq_of_sub_mem S hazS
  have hTbPos : linearHalfSpace T bPos = linearHalfSpace T w := by
    calc
      linearHalfSpace T bPos = linearHalfSpace T b₁ :=
        (linearHalfSpace_smul_of_pos T bPos (inv_pos.mpr hbPos)).symm
      _ = linearHalfSpace T w := linearHalfSpace_eq_of_sub_mem T hbwT
  have hTbNeg : linearHalfSpace T bNeg = linearHalfSpace T z := by
    calc
      linearHalfSpace T bNeg = linearHalfSpace T b₂ :=
        (linearHalfSpace_smul_of_pos T bNeg (inv_pos.mpr (neg_pos.mpr hbNeg))).symm
      _ = linearHalfSpace T z := linearHalfSpace_eq_of_sub_mem T hbzT
  refine ⟨w, h, hw1, hh, hfix, ?_, ?_⟩
  · rw [foldedPlane, hSaPos, hSaNeg]
    exact himage S hSker
  · rw [foldedPlane, hTbPos, hTbNeg]
    exact himage T hTker

theorem hasPLCrossingAt_of_two_folds [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) {S T : Submodule ℝ E}
    (hSdim : Module.finrank ℝ S = 1) (hTdim : Module.finrank ℝ T = 1)
    (ℓ : E →ₗ[ℝ] ℝ) (hST : S ⊔ T = LinearMap.ker ℓ)
    {aPos aNeg bPos bNeg x : E}
    (haPos : 0 < ℓ aPos) (haNeg : ℓ aNeg < 0)
    (hbPos : 0 < ℓ bPos) (hbNeg : ℓ bNeg < 0) {A B : Set E}
    (hA : ∀ᶠ y in 𝓝 x, y ∈ A ↔ y - x ∈ foldedPlane S aPos aNeg)
    (hB : ∀ᶠ y in 𝓝 x, y ∈ B ↔ y - x ∈ foldedPlane T bPos bNeg) :
    HasPLCrossingAt A B x := by
  obtain ⟨w, f, hw, hf, hfix, hfoldA, hfoldB⟩ :=
    exists_isPLHomeomorphOn_straighten_two_folds ℓ hST haPos haNeg hbPos hbNeg
  let W : Submodule ℝ E := Submodule.span ℝ {w}
  let P : Submodule ℝ E := S ⊔ W
  let Q : Submodule ℝ E := T ⊔ W
  have hw0 : w ≠ 0 := by
    intro hw0
    rw [hw0, map_zero] at hw
    norm_num at hw
  have hwS : w ∉ S := by
    intro hwS
    have hwker : w ∈ LinearMap.ker ℓ := by
      rw [← hST]
      exact Submodule.mem_sup_left hwS
    rw [LinearMap.mem_ker, hw] at hwker
    norm_num at hwker
  have hwT : w ∉ T := by
    intro hwT
    have hwker : w ∈ LinearMap.ker ℓ := by
      rw [← hST]
      exact Submodule.mem_sup_right hwT
    rw [LinearMap.mem_ker, hw] at hwker
    norm_num at hwker
  have hWdim : Module.finrank ℝ W = 1 := finrank_span_singleton hw0
  have hSW0 : Module.finrank ℝ (S ⊓ W : Submodule ℝ E) = 0 :=
    Submodule.finrank_eq_zero.mpr
      (disjoint_iff.mp (Submodule.disjoint_span_singleton_of_notMem hwS))
  have hTW0 : Module.finrank ℝ (T ⊓ W : Submodule ℝ E) = 0 :=
    Submodule.finrank_eq_zero.mpr
      (disjoint_iff.mp (Submodule.disjoint_span_singleton_of_notMem hwT))
  have hPdim : Module.finrank ℝ P = 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S W
    change Module.finrank ℝ P + Module.finrank ℝ (S ⊓ W : Submodule ℝ E) =
      Module.finrank ℝ S + Module.finrank ℝ W at h
    omega
  have hQdim : Module.finrank ℝ Q = 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq T W
    change Module.finrank ℝ Q + Module.finrank ℝ (T ⊓ W : Submodule ℝ E) =
      Module.finrank ℝ T + Module.finrank ℝ W at h
    omega
  have hWker : W ⊔ LinearMap.ker ℓ = ⊤ :=
    sup_ker_eq_top_of_apply_ne_zero W ℓ
      (Submodule.subset_span (Set.mem_singleton w)) (by rw [hw]; norm_num)
  have hPQ : P ⊔ Q = ⊤ := by
    change (S ⊔ W) ⊔ (T ⊔ W) = ⊤
    rw [show (S ⊔ W) ⊔ (T ⊔ W) = (S ⊔ T) ⊔ W by ac_rfl, hST]
    simpa only [sup_comm] using hWker
  have hIdim : Module.finrank ℝ (P ⊓ Q : Submodule ℝ E) = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq P Q
    rw [hPQ, finrank_top, hdim, hPdim, hQdim] at h
    omega
  have hfinj : Function.Injective f := fun a b hab =>
    hf.bijOn.injOn (mem_univ a) (mem_univ b) hab
  have hmem : ∀ (C : Set E) (y : E), f y ∈ f '' C ↔ y ∈ C := by
    intro C y
    exact hfinj.mem_set_image
  let h : E → E := fun y => f (y - x)
  have hh : IsPLHomeomorphOn h univ univ := by
    have hcomp := (isPLHomeomorphOn_add_const (-x)).trans hf
    apply hcomp.congr
    intro y _
    change f (y - x) = f (y + -x)
    rw [sub_eq_add_neg]
  have hhx : h x = 0 := by
    change f (x - x) = 0
    rw [sub_self]
    exact hfix (LinearMap.ker ℓ).zero_mem
  refine ⟨univ, univ, h, P, Q, 0, 0, isOpen_univ, isOpen_univ, mem_univ x,
    hh, hhx, hPdim, hQdim, hIdim, hPQ, Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_⟩
  filter_upwards [hA, hB] with y hyA hyB
  simp only [LinearMap.zero_apply, le_refl, and_true]
  constructor
  · have hm := hmem (foldedPlane S aPos aNeg) (y - x)
    rw [hfoldA] at hm
    exact hyA.trans hm.symm
  · have hm := hmem (foldedPlane T bPos bNeg) (y - x)
    rw [hfoldB] at hm
    exact hyB.trans hm.symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TwoFoldCrossing.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ExistsTriodChartAtCommonBoundary.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Germs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smul_mem_linearHalfSpace {S : Submodule ℝ E} {u x : E} (hx : x ∈ linearHalfSpace S u)
    {t : ℝ} (ht : 0 ≤ t) : t • x ∈ linearHalfSpace S u := by
  obtain ⟨s, hs, r, hr, rfl⟩ := hx
  exact ⟨t • s, S.smul_mem t hs, t * r, mul_nonneg ht hr, by rw [smul_add, mul_smul]⟩

theorem eq_of_eventually_sub_mem_iff {D D' : Submodule ℝ E} {p : E}
    (h : ∀ᶠ y in 𝓝 p, (y - p ∈ D ↔ y - p ∈ D')) : D = D' := by
  ext v
  have hcont : Filter.Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
    have hc : Continuous (fun t : ℝ => p + t • v) := by fun_prop
    simpa using hc.tendsto 0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually h)
  have hmem : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have key := hball hmem
  simp only [add_sub_cancel_left] at key
  rwa [Submodule.smul_mem_iff _ (by positivity : ε / 2 ≠ 0),
    Submodule.smul_mem_iff _ (by positivity : ε / 2 ≠ 0)] at key

theorem linearHalfSpace_inter_subset_of_eventually {D : Submodule ℝ E} {u u' p : E}
    (h : ∀ᶠ y in 𝓝 p, y - p ∈ linearHalfSpace D u → y - p ∈ linearHalfSpace D u' →
      y - p ∈ D) :
    linearHalfSpace D u ∩ linearHalfSpace D u' ⊆ D := by
  rintro v ⟨hv, hv'⟩
  have hcont : Filter.Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
    have hc : Continuous (fun t : ℝ => p + t • v) := by fun_prop
    simpa using hc.tendsto 0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually h)
  have hmem : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have key := hball hmem
  simp only [add_sub_cancel_left] at key
  have hpos : (0 : ℝ) ≤ ε / 2 := by positivity
  exact (Submodule.smul_mem_iff _ (by positivity : ε / 2 ≠ 0)).mp
    (key (smul_mem_linearHalfSpace hv hpos) (smul_mem_linearHalfSpace hv' hpos))

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_mem_boundaryComplex_space_notMem
    [FiniteDimensional ℝ E] [inst : DecidableEq E] {K : Geometry.SimplicialComplex ℝ E}
    [Finite K.faces] (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hne : (boundaryComplex 2 K).space.Nonempty) {V : Set E} (hV : V.Finite) :
    ∃ p ∈ (boundaryComplex 2 K).space, p ∉ V := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨s, hs, -⟩ := (boundaryComplex 2 K).mem_space_iff.mp hp₀
  obtain ⟨v, hv⟩ := (boundaryComplex 2 K).nonempty_of_mem_faces hs
  have hvB : {v} ∈ (boundaryComplex 2 K).faces := (boundaryComplex 2 K).down_closed hs
    (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  obtain ⟨x, hx⟩ := (isCombinatorialManifold_boundaryComplex K hK v hvB).nonempty
  obtain ⟨t, ht, -⟩ :=
    (SimplicialComplex.geometricLink (boundaryComplex 2 K) {v}).mem_space_iff.mp hx
  obtain ⟨⟨w, hw⟩, hvt, hins⟩ :=
    (SimplicialComplex.mem_geometricLink_singleton (boundaryComplex 2 K) v t).mp ht
  have hvw : v ≠ w := fun h => hvt (by rw [h]; exact hw)
  have hedge : ({v, w} : Finset E) ∈ (boundaryComplex 2 K).faces :=
    (boundaryComplex 2 K).down_closed hins
      (Finset.insert_subset_insert v (Finset.singleton_subset_iff.mpr hw))
      (Finset.insert_nonempty v {w})
  have hseg : segment ℝ v w ⊆ (boundaryComplex 2 K).space :=
    (segment_subset_convexHull (by simp) (by simp)).trans
      ((boundaryComplex 2 K).convexHull_subset_space hedge)
  have hinj : Function.Injective (fun θ : ℝ => v + θ • (w - v)) := fun a b hab =>
    smul_left_injective ℝ (sub_ne_zero.mpr hvw.symm) (add_left_cancel hab)
  have hinf : (segment ℝ v w).Infinite := by
    rw [segment_eq_image']
    exact (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).image hinj.injOn
  obtain ⟨p, hp, hpV⟩ := (hinf.sdiff hV).nonempty
  exact ⟨p, hseg hp, hpV⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_halfSpace_germ_of_mem_boundaryComplex
    [FiniteDimensional ℝ E] [inst : DecidableEq E] {K : Geometry.SimplicialComplex ℝ E}
    [Finite K.faces] (hK : IsCombinatorialManifoldWithBoundary 2 K) {p : E}
    (hp : p ∈ (boundaryComplex 2 K).space) (hpv : ∀ v, {v} ∈ K.faces → v ≠ p) :
    ∃ d u : E, d ≠ 0 ∧ u ∉ Submodule.span ℝ {d} ∧ ∀ᶠ y in 𝓝 p,
      (y ∈ K.space ↔ y - p ∈ linearHalfSpace (Submodule.span ℝ {d}) u) ∧
        (y ∈ (boundaryComplex 2 K).space ↔ y - p ∈ Submodule.span ℝ {d}) := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have hpK : p ∈ K.space := boundaryComplex_space_subset 2 K hp
  obtain ⟨σ, hσ, hpσ⟩ := exists_face_mem_openSimplex K hpK
  obtain ⟨t, ht, hpt⟩ := (boundaryComplex 2 K).mem_space_iff.mp hp
  have hσB : σ ∈ (boundaryComplex 2 K).faces := (boundaryComplex 2 K).down_closed ht
    (face_subset_of_mem_openSimplex_of_mem_convexHull K hσ (boundaryComplex_faces_subset 2 K ht)
      hpσ hpt) (K.nonempty_of_mem_faces hσ)
  obtain ⟨-, hσle, hball⟩ := (hK.mem_boundaryComplex_faces_iff K).mp hσB
  have hcard : σ.card = 2 := by
    rcases Nat.lt_or_ge σ.card 2 with hlt | hge
    · have hpos := (K.nonempty_of_mem_faces hσ).card_pos
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (show σ.card = 1 by omega)
      obtain ⟨w, -, hw1, hwp⟩ := hpσ
      rw [Finset.sum_singleton] at hw1 hwp
      rw [hw1, one_smul] at hwp
      exact absurd hwp (hpv v hσ)
    · omega
  have hbound : ∀ u ∈ K.faces, σ ⊆ u → u.card ≤ σ.card + 1 := by
    intro u hu _
    have := hK.card_le K hu
    omega
  rw [geometricLink_space_eq_coface_vertices_of_card_le K σ hbound, hcard] at hball
  obtain ⟨a, ha⟩ := isPLBall_zero_iff.mp hball
  have hac : a ∉ σ ∧ insert a σ ∈ K.faces := by
    have hmem : a ∈ ({a} : Set E) := rfl
    rw [← ha] at hmem
    exact hmem
  have hlocal := eventually_mem_space_iff_mem_codimension_one_cone K hσ hbound ⟨a, hac⟩ hpσ
  let _ : Finite (boundaryComplex 2 K).faces := (boundaryComplex_faces_finite 2 K).to_subtype
  have hmax : ∀ u ∈ (boundaryComplex 2 K).faces, σ ⊆ u → u.card ≤ σ.card := by
    intro u hu _
    rw [hcard]
    exact ((hK.mem_boundaryComplex_faces_iff K).mp hu).2.1
  have hlocalB := eventually_mem_space_iff_sub_mem_vectorSpan (boundaryComplex 2 K) hσB hmax hpσ
  obtain ⟨v₀, v₁, hv01, hσeq⟩ := Finset.card_eq_two.mp hcard
  have hspan : vectorSpan ℝ (σ : Set E) = Submodule.span ℝ {v₀ - v₁} := by
    rw [hσeq, Finset.coe_pair, vectorSpan_pair, vsub_eq_sub]
  have haff : a ∉ affineSpan ℝ (σ : Set E) :=
    notMem_affineSpan_of_affineIndependent_insert hac.1 (K.indep hac.2)
  have hpaff : p ∈ affineSpan ℝ (σ : Set E) :=
    convexHull_subset_affineSpan _ (openSimplex_subset_convexHull σ hpσ)
  have hu : a - p ∉ vectorSpan ℝ (σ : Set E) := by
    intro h
    apply haff
    have hdir : a - p ∈ (affineSpan ℝ (σ : Set E)).direction := by
      rw [direction_affineSpan]
      exact h
    have hmem := AffineSubspace.vadd_mem_of_mem_direction hdir hpaff
    rwa [vadd_eq_add, sub_add_cancel] at hmem
  refine ⟨v₀ - v₁, a - p, sub_ne_zero.mpr hv01, hspan ▸ hu, ?_⟩
  filter_upwards [hlocal, hlocalB] with y hy hyB
  rw [← hspan]
  refine ⟨hy.trans ⟨?_, ?_⟩, hyB⟩
  · rintro ⟨w, hw, hwface, hcone⟩
    have hwa : w ∈ ({a} : Set E) := by
      rw [← ha]
      exact ⟨hw, hwface⟩
    rw [mem_singleton_iff] at hwa
    subst hwa
    exact hcone
  · intro hcone
    exact ⟨a, hac.1, hac.2, hcone⟩

end Germs

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_isPLHomeomorphOn_triod_straightening {d : E3} (hd : d ≠ 0) (u : Fin 3 → E3)
    (hu : ∀ i, u i ∉ Submodule.span ℝ {d})
    (hcone : ∀ i j, i ≠ j → linearHalfSpace (Submodule.span ℝ {d}) (u i) ∩
      linearHalfSpace (Submodule.span ℝ {d}) (u j) ⊆ Submodule.span ℝ {d}) :
    ∃ Φ : E3 → E3, IsPLHomeomorphOn Φ univ univ ∧ Φ 0 = 0 ∧ ∀ i y,
      y ∈ linearHalfSpace (Submodule.span ℝ {d}) (u i) ↔
        Φ y ∈ (![{w : E3 | w 1 = 0 ∧ 0 ≤ w 0},
          {w : E3 | w 1 = 0 ∧ w 0 ≤ 0},
          {w : E3 | w 0 = 0 ∧ 0 ≤ w 1}] : Fin 3 → Set E3) i := by
  set D : Submodule ℝ E3 := Submodule.span ℝ {d} with hDdef
  have hdD : d ∈ D := Submodule.mem_span_singleton_self d
  obtain ⟨T, hDT⟩ := Submodule.exists_isCompl D
  have hsplit : ∀ i, ∃ t ∈ T, u i - t ∈ D := by
    intro i
    have hmem : u i ∈ D ⊔ T := by
      rw [hDT.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
    refine ⟨z, hz, ?_⟩
    rw [← hyz, add_sub_cancel_right]
    exact hy
  choose t htT htD using hsplit
  have hCt : ∀ i, linearHalfSpace D (u i) = linearHalfSpace D (t i) :=
    fun i => linearHalfSpace_eq_of_sub_mem D (htD i)
  have htDnot : ∀ i, t i ∉ D := by
    intro i hti
    apply hu i
    have hsum := D.add_mem (htD i) hti
    rwa [sub_add_cancel] at hsum
  have ht0 : ∀ i, t i ≠ 0 := fun i h => htDnot i (h ▸ D.zero_mem)
  have hself : ∀ v : E3, v ∈ linearHalfSpace D v :=
    fun v => ⟨0, D.zero_mem, 1, zero_le_one, by rw [zero_add, one_smul]⟩
  have hcone' : ∀ i j, i ≠ j → ∀ y, y ∈ linearHalfSpace D (t i) →
      y ∈ linearHalfSpace D (t j) → y ∈ D := by
    intro i j hij y hi hj
    rw [← hCt] at hi hj
    exact hcone i j hij ⟨hi, hj⟩
  have hnot : ∀ c : ℝ, 0 < c → t 1 ≠ c • t 0 := by
    intro c hc h
    apply htDnot 0
    refine hcone' 0 1 (by decide) (t 0) (hself _) ?_
    rw [h, linearHalfSpace_smul_of_pos D (t 0) hc]
    exact hself _
  obtain ⟨ℓ, hℓD, hℓ0, hℓ1⟩ :=
    exists_linearMap_eq_one_neg_of_disjoint hDT.disjoint (htT 0) (htT 1) (ht0 0) (ht0 1) hnot
  have hℓpos : 0 < ℓ (t 0) := by
    rw [hℓ0]
    exact one_pos
  obtain ⟨h, hh, hfix, hru, hrv, hadd, -⟩ := exists_isPLHomeomorphOn_straighten_rays ℓ hℓpos hℓ1
  have hkerD : ∀ z ∈ D, ℓ z = 0 := fun z hz => LinearMap.mem_ker.mp (hℓD hz)
  have hformula : ∀ y, h y = y + min (ℓ y) 0 • (t 0 - (ℓ (t 1))⁻¹ • t 1) := by
    intro y
    rcases le_or_gt 0 (ℓ y) with hy | hy
    · rw [min_eq_right hy, zero_smul, add_zero]
      have hk : ℓ (y - ℓ y • t 0) = 0 := by
        rw [map_sub, map_smul, hℓ0, smul_eq_mul, mul_one, sub_self]
      calc h y = h ((y - ℓ y • t 0) + ℓ y • t 0) := by rw [sub_add_cancel]
        _ = (y - ℓ y • t 0) + h (ℓ y • t 0) := hadd _ _ hk
        _ = (y - ℓ y • t 0) + ℓ y • t 0 := by rw [hru _ hy]
        _ = y := sub_add_cancel _ _
    · rw [min_eq_left hy.le]
      have hne : ℓ (t 1) ≠ 0 := hℓ1.ne
      have hc : 0 ≤ ℓ y / ℓ (t 1) := div_nonneg_of_nonpos hy.le hℓ1.le
      have hk : ℓ (y - (ℓ y / ℓ (t 1)) • t 1) = 0 := by
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, sub_self]
      calc h y = h ((y - (ℓ y / ℓ (t 1)) • t 1) + (ℓ y / ℓ (t 1)) • t 1) := by
            rw [sub_add_cancel]
        _ = (y - (ℓ y / ℓ (t 1)) • t 1) + h ((ℓ y / ℓ (t 1)) • t 1) := hadd _ _ hk
        _ = (y - (ℓ y / ℓ (t 1)) • t 1) + ((ℓ y / ℓ (t 1)) * (ℓ (t 1) / ℓ (t 0))) • t 0 := by
            rw [hrv _ hc]
        _ = y + ℓ y • (t 0 - (ℓ (t 1))⁻¹ • t 1) := by
            rw [hℓ0, div_one, div_mul_cancel₀ _ hne, smul_sub, smul_smul, ← div_eq_mul_inv]
            abel
  have hhom : ∀ (y : E3) (r : ℝ), 0 ≤ r → h (r • y) = r • h y := by
    intro y r hr
    have hmin : min (r * ℓ y) 0 = r * min (ℓ y) 0 := by
      rw [mul_min_of_nonneg _ _ hr, mul_zero]
    rw [hformula, hformula, map_smul, smul_eq_mul, hmin, mul_smul, smul_add]
  have hinj : Function.Injective h := fun a b hab =>
    hh.bijOn.injOn (mem_univ a) (mem_univ b) hab
  have hmemiff : ∀ (C : Set E3) (y : E3), y ∈ C ↔ h y ∈ h '' C :=
    fun C y => hinj.mem_set_image.symm
  have himage : ∀ v v' : E3, (∀ r : ℝ, 0 ≤ r → h (r • v) = r • v') →
      h '' linearHalfSpace D v = linearHalfSpace D v' := by
    intro v v' hv
    ext x
    constructor
    · rintro ⟨_, ⟨z, hz, r, hr, rfl⟩, rfl⟩
      exact ⟨z, hz, r, hr, by rw [hadd z (r • v) (hkerD z hz), hv r hr]⟩
    · rintro ⟨z, hz, r, hr, rfl⟩
      exact ⟨z + r • v, ⟨z, hz, r, hr, rfl⟩, by rw [hadd z (r • v) (hkerD z hz), hv r hr]⟩
  have hC0 : h '' linearHalfSpace D (t 0) = linearHalfSpace D (t 0) := himage _ _ hru
  have hC1 : h '' linearHalfSpace D (t 1) = linearHalfSpace D (-t 0) := by
    have hneg : ℓ (t 1) • t 0 = (-ℓ (t 1)) • -t 0 := (neg_smul_neg _ _).symm
    rw [himage (t 1) (ℓ (t 1) • t 0) (fun r hr => by rw [hrv r hr, hℓ0, div_one, mul_smul]),
      hneg, linearHalfSpace_smul_of_pos D (-t 0) (neg_pos.mpr hℓ1)]
  have hC2 : h '' linearHalfSpace D (t 2) = linearHalfSpace D (h (t 2)) :=
    himage _ _ fun r hr => hhom (t 2) r hr
  have hw : h (t 2) ∉ D ⊔ Submodule.span ℝ {t 0} := by
    intro hmem
    obtain ⟨z, hz, x, hx, hzx⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rcases le_or_gt 0 c with hc | hc
    · have h2 : t 2 ∈ linearHalfSpace D (t 0) := by
        refine (hmemiff _ _).mpr ?_
        rw [hC0]
        exact ⟨z, hz, c, hc, hzx.symm⟩
      exact htDnot 2 (hcone' 2 0 (by decide) (t 2) (hself _) h2)
    · have h2 : t 2 ∈ linearHalfSpace D (t 1) := by
        refine (hmemiff _ _).mpr ?_
        rw [hC1]
        exact ⟨z, hz, -c, by linarith, by rw [← hzx, neg_smul_neg]⟩
      exact htDnot 2 (hcone' 2 1 (by decide) (t 2) (hself _) h2)
  have hli : LinearIndependent ℝ (![t 0, h (t 2), d] : Fin 3 → E3) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • t 0 + g 1 • h (t 2) + g 2 • d = 0 := by
      simpa [Fin.sum_univ_three] using hg
    have hg1 : g 1 = 0 := by
      by_contra hne
      apply hw
      have heq : g 1 • h (t 2) = -(g 2 • d) - g 0 • t 0 :=
        eq_sub_of_add_eq' (eq_neg_of_add_eq_zero_left hg')
      have hmem : g 1 • h (t 2) ∈ D ⊔ Submodule.span ℝ {t 0} := by
        rw [heq]
        exact Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.mem_sup_left (D.smul_mem _ hdD)))
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      exact (Submodule.smul_mem_iff _ hne).mp hmem
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hg'
      by_contra hne
      apply htDnot 0
      have heq : g 0 • t 0 = -(g 2 • d) := eq_neg_of_add_eq_zero_left hg'
      have hmem : g 0 • t 0 ∈ D := by
        rw [heq]
        exact D.neg_mem (D.smul_mem _ hdD)
      exact (Submodule.smul_mem_iff _ hne).mp hmem
    have hg2 : g 2 = 0 := by
      simp only [hg0, hg1, zero_smul, zero_add] at hg'
      exact (smul_eq_zero.mp hg').resolve_right hd
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  let bas := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hbas : ∀ c : Fin 3 → ℝ, bas.equivFun.symm c = c 0 • t 0 + c 1 • h (t 2) + c 2 • d := by
    intro c
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three]
    simp [bas]
  let L : E3 ≃ₗ[ℝ] E3 := bas.equivFun.trans (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearEquiv
  have hLx : ∀ (x : E3) (i : Fin 3), L x i = bas.equivFun x i := fun _ _ => rfl
  have hLc : ∀ (c : Fin 3 → ℝ) (i : Fin 3), L (bas.equivFun.symm c) i = c i := by
    intro c i
    rw [hLx, LinearEquiv.apply_symm_apply]
  have hLeq : ∀ (a b c : ℝ) (i : Fin 3), L (a • t 0 + b • h (t 2) + c • d) i = ![a, b, c] i := by
    intro a b c i
    have hi := hLc ![a, b, c] i
    rw [hbas] at hi
    simpa using hi
  have hcoord : ∀ x : E3, x = L x 0 • t 0 + L x 1 • h (t 2) + L x 2 • d := by
    intro x
    have hx := hbas (bas.equivFun x)
    rw [LinearEquiv.symm_apply_apply] at hx
    rw [hLx, hLx, hLx]
    exact hx
  have hH0 : ∀ x : E3, x ∈ linearHalfSpace D (t 0) ↔ L x 1 = 0 ∧ 0 ≤ L x 0 := by
    intro x
    constructor
    · rintro ⟨z, hz, r, hr, rfl⟩
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have e : s • d + r • t 0 = r • t 0 + (0 : ℝ) • h (t 2) + s • d := by
        rw [zero_smul, add_zero, add_comm]
      rw [e, hLeq, hLeq]
      exact ⟨by simp, by simpa using hr⟩
    · rintro ⟨h1, h0⟩
      refine ⟨L x 2 • d, D.smul_mem _ hdD, L x 0, h0, ?_⟩
      conv_lhs => rw [hcoord x]
      rw [h1, zero_smul, add_zero]
      exact add_comm _ _
  have hH1 : ∀ x : E3, x ∈ linearHalfSpace D (-t 0) ↔ L x 1 = 0 ∧ L x 0 ≤ 0 := by
    intro x
    constructor
    · rintro ⟨z, hz, r, hr, rfl⟩
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have e : s • d + r • -t 0 = (-r) • t 0 + (0 : ℝ) • h (t 2) + s • d := by
        rw [zero_smul, add_zero, smul_neg, neg_smul, add_comm]
      rw [e, hLeq, hLeq]
      exact ⟨by simp, by simpa using hr⟩
    · rintro ⟨h1, h0⟩
      refine ⟨L x 2 • d, D.smul_mem _ hdD, -L x 0, by linarith, ?_⟩
      conv_lhs => rw [hcoord x]
      rw [h1, zero_smul, add_zero, neg_smul_neg]
      exact add_comm _ _
  have hH2 : ∀ x : E3, x ∈ linearHalfSpace D (h (t 2)) ↔ L x 0 = 0 ∧ 0 ≤ L x 1 := by
    intro x
    constructor
    · rintro ⟨z, hz, r, hr, rfl⟩
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have e : s • d + r • h (t 2) = (0 : ℝ) • t 0 + r • h (t 2) + s • d := by
        rw [zero_smul, zero_add, add_comm]
      rw [e, hLeq, hLeq]
      exact ⟨by simp, by simpa using hr⟩
    · rintro ⟨h0, h1⟩
      refine ⟨L x 2 • d, D.smul_mem _ hdD, L x 1, h1, ?_⟩
      conv_lhs => rw [hcoord x]
      rw [h0, zero_smul, zero_add]
      exact add_comm _ _
  have hL : IsPLHomeomorphOn L univ univ := by
    refine ⟨Set.bijOn_univ.mpr L.bijective, ?_, ?_⟩
    · exact (isPiecewiseAffineOn_of_affine L.toLinearMap.toAffineMap isOpen_univ).congr
        fun _ _ => rfl
    · refine (isPiecewiseAffineOn_of_affine L.symm.toLinearMap.toAffineMap isOpen_univ).congr
        fun y _ => ?_
      apply L.injective
      rw [Function.invFunOn_eq ⟨L.symm y, mem_univ _, L.apply_symm_apply y⟩]
      exact (L.apply_symm_apply y).symm
  have hfin0 : ∀ y, y ∈ linearHalfSpace D (u 0) ↔
      (L ∘ h) y ∈ {w : E3 | w 1 = 0 ∧ 0 ≤ w 0} := by
    intro y
    rw [hCt 0, hmemiff _ y, hC0]
    exact hH0 (h y)
  have hfin1 : ∀ y, y ∈ linearHalfSpace D (u 1) ↔
      (L ∘ h) y ∈ {w : E3 | w 1 = 0 ∧ w 0 ≤ 0} := by
    intro y
    rw [hCt 1, hmemiff _ y, hC1]
    exact hH1 (h y)
  have hfin2 : ∀ y, y ∈ linearHalfSpace D (u 2) ↔
      (L ∘ h) y ∈ {w : E3 | w 0 = 0 ∧ 0 ≤ w 1} := by
    intro y
    rw [hCt 2, hmemiff _ y, hC2]
    exact hH2 (h y)
  refine ⟨L ∘ h, hh.trans hL, ?_, ?_⟩
  · change L (h 0) = 0
    rw [show h 0 = 0 from hfix (LinearMap.ker ℓ).zero_mem, map_zero]
  · intro i y
    fin_cases i
    · exact hfin0 y
    · exact hfin1 y
    · exact hfin2 y

open Classical in
theorem exists_triod_chart_at_common_boundary
    (M : Fin 3 → Geometry.SimplicialComplex ℝ E3)
    (hfin : ∀ i, (M i).faces.Finite)
    (hM : ∀ i, IsCombinatorialManifoldWithBoundary 2 (M i))
    (hboundary : ∀ i j, (boundaryComplex 2 (M i)).space =
      (boundaryComplex 2 (M j)).space)
    (hne : (boundaryComplex 2 (M 0)).space.Nonempty)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ((M i).space \ (boundaryComplex 2 (M i)).space)
        ((M j).space \ (boundaryComplex 2 (M j)).space)) :
    ∃ (p : E3) (e : OpenPartialHomeomorph E3 E3),
      p ∈ (boundaryComplex 2 (M 0)).space ∧ p ∈ e.source ∧ e p = 0 ∧
        IsPLHomeomorphOn e e.source e.target ∧
        ∀ i, ∀ z ∈ e.source, z ∈ (M i).space ↔
          e z ∈ (![{w : E3 | w 1 = 0 ∧ 0 ≤ w 0},
            {w : E3 | w 1 = 0 ∧ w 0 ≤ 0},
            {w : E3 | w 0 = 0 ∧ 0 ≤ w 1}] : Fin 3 → Set E3) i := by
  let V : Set E3 := ⋃ i, ⋃ s ∈ (M i).faces, (s : Set E3)
  have hV : V.Finite := Set.finite_iUnion fun i => (hfin i).biUnion fun s _ => s.finite_toSet
  let _ : Finite (M 0).faces := (hfin 0).to_subtype
  obtain ⟨p, hpB, hpV⟩ := (hM 0).exists_mem_boundaryComplex_space_notMem hne hV
  have hpv : ∀ i v, {v} ∈ (M i).faces → v ≠ p := by
    intro i v hv hvp
    apply hpV
    refine mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨{v}, hv, ?_⟩⟩
    rw [hvp]
    simp
  have hpBi : ∀ i, p ∈ (boundaryComplex 2 (M i)).space := fun i => (hboundary 0 i) ▸ hpB
  have hgerm : ∀ i, ∃ d u : E3, d ≠ 0 ∧ u ∉ Submodule.span ℝ {d} ∧ ∀ᶠ y in 𝓝 p,
      (y ∈ (M i).space ↔ y - p ∈ linearHalfSpace (Submodule.span ℝ {d}) u) ∧
        (y ∈ (boundaryComplex 2 (M i)).space ↔ y - p ∈ Submodule.span ℝ {d}) := by
    intro i
    let _ : Finite (M i).faces := (hfin i).to_subtype
    exact (hM i).exists_halfSpace_germ_of_mem_boundaryComplex (hpBi i) (hpv i)
  choose d u hd hu hev using hgerm
  have hspan : ∀ i, Submodule.span ℝ {d i} = Submodule.span ℝ {d 0} := by
    intro i
    apply eq_of_eventually_sub_mem_iff (p := p)
    filter_upwards [hev i, hev 0] with y hyi hy0
    rw [← hyi.2, ← hy0.2, hboundary i 0]
  have hu0 : ∀ i, u i ∉ Submodule.span ℝ {d 0} := fun i => by
    rw [← hspan i]
    exact hu i
  have hev' : ∀ i, ∀ᶠ y in 𝓝 p,
      (y ∈ (M i).space ↔ y - p ∈ linearHalfSpace (Submodule.span ℝ {d 0}) (u i)) ∧
        (y ∈ (boundaryComplex 2 (M i)).space ↔ y - p ∈ Submodule.span ℝ {d 0}) := fun i => by
    rw [← hspan i]
    exact hev i
  have hcone : ∀ i j, i ≠ j → linearHalfSpace (Submodule.span ℝ {d 0}) (u i) ∩
      linearHalfSpace (Submodule.span ℝ {d 0}) (u j) ⊆ Submodule.span ℝ {d 0} := by
    intro i j hij
    apply linearHalfSpace_inter_subset_of_eventually (p := p)
    filter_upwards [hev' i, hev' j] with y hyi hyj hi hj
    by_contra hyD
    exact disjoint_left.mp (hdisjoint i j hij) ⟨hyi.1.mpr hi, fun hB => hyD (hyi.2.mp hB)⟩
      ⟨hyj.1.mpr hj, fun hB => hyD (hyj.2.mp hB)⟩
  obtain ⟨Φ, hΦ, hΦ0, hΦmem⟩ := exists_isPLHomeomorphOn_triod_straightening (hd 0) u hu0 hcone
  have hΨ : IsPLHomeomorphOn (fun y => Φ (y - p)) univ univ := by
    have hcomp := (isPLHomeomorphOn_add_const (-p)).trans hΦ
    refine hcomp.congr fun y _ => ?_
    change Φ (y - p) = Φ (y + -p)
    rw [sub_eq_add_neg]
  have hN : {y | ∀ i,
      (y ∈ (M i).space ↔ y - p ∈ linearHalfSpace (Submodule.span ℝ {d 0}) (u i))} ∈ 𝓝 p :=
    Filter.eventually_all.mpr fun i => (hev' i).mono fun y hy => hy.1
  obtain ⟨O, hOsub, hO, hpO⟩ := mem_nhds_iff.mp hN
  have hO' : IsOpen ((fun y => Φ (y - p)) '' O) :=
    hΨ.isOpen_image_of_isOpen isOpen_univ hO (subset_univ O)
  have hΨO := hΨ.restrict_isOpen hO (subset_univ O) hO'
  refine ⟨p, hΨO.toOpenPartialHomeomorph hO hO', hpB, hpO, ?_, hΨO, ?_⟩
  · change Φ (p - p) = 0
    rw [sub_self, hΦ0]
  · intro i z hz
    have hzO : ∀ i, (z ∈ (M i).space ↔
        z - p ∈ linearHalfSpace (Submodule.span ℝ {d 0}) (u i)) := hOsub hz
    exact (hzO i).trans (hΦmem i (z - p))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ExistsTriodChartAtCommonBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TriodFrontierWitnesses.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def triodHalfPlane (i : Fin 3) : Set E3 :=
  (![{w : E3 | w 1 = 0 ∧ 0 ≤ w 0},
    {w : E3 | w 1 = 0 ∧ w 0 ≤ 0},
    {w : E3 | w 0 = 0 ∧ 0 ≤ w 1}] : Fin 3 → Set E3) i

@[simp] lemma triodHalfPlane_zero :
    triodHalfPlane 0 = {w : E3 | w 1 = 0 ∧ 0 ≤ w 0} := rfl

@[simp] lemma triodHalfPlane_one :
    triodHalfPlane 1 = {w : E3 | w 1 = 0 ∧ w 0 ≤ 0} := rfl

@[simp] lemma triodHalfPlane_two :
    triodHalfPlane 2 = {w : E3 | w 0 = 0 ∧ 0 ≤ w 1} := rfl

lemma convex_setOf_coord_lt (i : Fin 3) (c : ℝ) :
    Convex ℝ {w : E3 | w i < c} := by
  intro x (hx : x i < c) y (hy : y i < c) a b ha hb hab
  change (a • x + b • y) i < c
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_add] at hab
    subst hab
    rw [zero_smul, zero_add, one_smul]
    exact hy
  · by_cases hb0 : b = 0
    · subst hb0
      simp only [add_zero] at hab
      subst hab
      rw [zero_smul, add_zero, one_smul]
      exact hx
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have h1 : a * x i < a * c := mul_lt_mul_of_pos_left hx ha_pos
      have h2 : b * y i < b * c := mul_lt_mul_of_pos_left hy hb_pos
      have h3 : (a • x + b • y) i = a * x i + b * y i := rfl
      rw [h3]
      calc a * x i + b * y i < a * c + b * c := add_lt_add h1 h2
      _ = (a + b) * c := (add_mul a b c).symm
      _ = c := by rw [hab, one_mul]

lemma convex_setOf_coord_gt (i : Fin 3) (c : ℝ) :
    Convex ℝ {w : E3 | c < w i} := by
  intro x (hx : c < x i) y (hy : c < y i) a b ha hb hab
  change c < (a • x + b • y) i
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_add] at hab
    subst hab
    rw [zero_smul, zero_add, one_smul]
    exact hy
  · by_cases hb0 : b = 0
    · subst hb0
      simp only [add_zero] at hab
      subst hab
      rw [zero_smul, add_zero, one_smul]
      exact hx
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have h1 : a * c < a * x i := mul_lt_mul_of_pos_left hx ha_pos
      have h2 : b * c < b * y i := mul_lt_mul_of_pos_left hy hb_pos
      have h3 : (a • x + b • y) i = a * x i + b * y i := rfl
      rw [h3]
      calc c = (a + b) * c := by rw [hab, one_mul]
      _ = a * c + b * c := add_mul a b c
      _ < a * x i + b * y i := add_lt_add h1 h2

lemma isConnected_ball_inter_halfspace_lt (i : Fin 3) (c : ℝ) {r : ℝ}
    (w : E3) (hw_ball : w ∈ Metric.ball (0 : E3) r) (hw_coord : w i < c) :
    IsConnected (Metric.ball (0 : E3) r ∩ {w : E3 | w i < c}) := by
  have hconv : Convex ℝ (Metric.ball (0 : E3) r ∩ {w : E3 | w i < c}) :=
    (convex_ball (0 : E3) r).inter (convex_setOf_coord_lt i c)
  exact ⟨⟨w, hw_ball, hw_coord⟩, hconv.isPreconnected⟩

lemma isConnected_ball_inter_halfspace_gt (i : Fin 3) (c : ℝ) {r : ℝ}
    (w : E3) (hw_ball : w ∈ Metric.ball (0 : E3) r) (hw_coord : c < w i) :
    IsConnected (Metric.ball (0 : E3) r ∩ {w : E3 | c < w i}) := by
  have hconv : Convex ℝ (Metric.ball (0 : E3) r ∩ {w : E3 | c < w i}) :=
    (convex_ball (0 : E3) r).inter (convex_setOf_coord_gt i c)
  exact ⟨⟨w, hw_ball, hw_coord⟩, hconv.isPreconnected⟩

lemma norm_vec_zero (a : ℝ) (ha : 0 ≤ a) : ‖(!₂[a, 0, 0] : E3)‖ = a := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin 3, ‖(!₂[a, 0, 0] : E3) i‖ ^ 2) = a ^ 2 := by
    rw [Fin.sum_univ_three]
    simp
  rw [hsum, Real.sqrt_sq ha]

lemma norm_vec_one (a : ℝ) (ha : 0 ≤ a) : ‖(!₂[0, a, 0] : E3)‖ = a := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin 3, ‖(!₂[0, a, 0] : E3) i‖ ^ 2) = a ^ 2 := by
    rw [Fin.sum_univ_three]
    simp
  rw [hsum, Real.sqrt_sq ha]

lemma norm_vec_neg_zero (a : ℝ) (ha : 0 ≤ a) : ‖(!₂[-a, 0, 0] : E3)‖ = a := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin 3, ‖(!₂[-a, 0, 0] : E3) i‖ ^ 2) = a ^ 2 := by
    rw [Fin.sum_univ_three]
    simp
  rw [hsum, Real.sqrt_sq ha]

lemma norm_vec_neg_one (a : ℝ) (ha : 0 ≤ a) : ‖(!₂[0, -a, 0] : E3)‖ = a := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin 3, ‖(!₂[0, -a, 0] : E3) i‖ ^ 2) = a ^ 2 := by
    rw [Fin.sum_univ_three]
    simp
  rw [hsum, Real.sqrt_sq ha]

lemma mem_closure_symm_of_mem_closure {e : OpenPartialHomeomorph E3 E3}
    {s : Set E3} {w : E3} (hw : w ∈ closure s) (hw_target : w ∈ e.target) :
    e.symm w ∈ closure (e.symm '' s) := by
  have hcont : ContinuousAt e.symm w :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hw_target)
  exact mem_closure_image hcont hw

lemma mem_closure_ball_inter_coord_lt_one {r : ℝ} (w : E3)
    (hw_ball : w ∈ Metric.ball (0 : E3) r) (hw1 : w 1 = 0) :
    w ∈ closure (Metric.ball (0 : E3) r ∩ {y : E3 | y 1 < 0}) := by
  rw [_root_.mem_closure_iff]
  intro t ht hwt
  have htopen : IsOpen (Metric.ball (0 : E3) r ∩ t) := isOpen_ball.inter ht
  have hwt_in : w ∈ Metric.ball (0 : E3) r ∩ t := ⟨hw_ball, hwt⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp htopen w hwt_in
  let y : E3 := w - (ε / 2) • !₂[0, 1, 0]
  have hdist : dist y w < ε := by
    rw [dist_eq_norm]
    have : y - w = (- (ε / 2)) • !₂[0, 1, 0] := by
      simp [y]
    rw [this, norm_smul, norm_vec_one 1 (by norm_num), mul_one,
      Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hy_in_t : y ∈ Metric.ball (0 : E3) r ∩ t := hεsub (Metric.mem_ball.mpr hdist)
  have hy1 : y 1 < 0 := by
    have : y 1 = w 1 - ε / 2 := by simp [y]
    rw [this, hw1, zero_sub]
    linarith
  exact ⟨y, hy_in_t.2, hy_in_t.1, hy1⟩

lemma mem_closure_ball_inter_quadrant_first_y {r : ℝ} (w : E3)
    (hw_ball : w ∈ Metric.ball (0 : E3) r) (hw0 : 0 < w 0) (hw1 : w 1 = 0) :
    w ∈ closure (Metric.ball (0 : E3) r ∩ {y : E3 | 0 < y 0 ∧ 0 < y 1}) := by
  rw [_root_.mem_closure_iff]
  intro t ht hwt
  have htopen : IsOpen (Metric.ball (0 : E3) r ∩ t) := isOpen_ball.inter ht
  have hwt_in : w ∈ Metric.ball (0 : E3) r ∩ t := ⟨hw_ball, hwt⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp htopen w hwt_in
  let y : E3 := w + (ε / 2) • !₂[0, 1, 0]
  have hdist : dist y w < ε := by
    rw [dist_eq_norm]
    have : y - w = (ε / 2) • !₂[0, 1, 0] := by simp [y]
    rw [this, norm_smul, norm_vec_one 1 (by norm_num), mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hy_in_t : y ∈ Metric.ball (0 : E3) r ∩ t := hεsub (Metric.mem_ball.mpr hdist)
  have hy0 : 0 < y 0 := by
    have : y 0 = w 0 := by simp [y]
    rw [this]
    exact hw0
  have hy1 : 0 < y 1 := by
    have : y 1 = w 1 + ε / 2 := by simp [y]
    rw [this, hw1, zero_add]
    linarith
  exact ⟨y, hy_in_t.2, hy_in_t.1, hy0, hy1⟩

lemma mem_closure_ball_inter_quadrant_first_x {r : ℝ} (w : E3)
    (hw_ball : w ∈ Metric.ball (0 : E3) r) (hw0 : w 0 = 0) (hw1 : 0 < w 1) :
    w ∈ closure (Metric.ball (0 : E3) r ∩ {y : E3 | 0 < y 0 ∧ 0 < y 1}) := by
  rw [_root_.mem_closure_iff]
  intro t ht hwt
  have htopen : IsOpen (Metric.ball (0 : E3) r ∩ t) := isOpen_ball.inter ht
  have hwt_in : w ∈ Metric.ball (0 : E3) r ∩ t := ⟨hw_ball, hwt⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp htopen w hwt_in
  let y : E3 := w + (ε / 2) • !₂[1, 0, 0]
  have hdist : dist y w < ε := by
    rw [dist_eq_norm]
    have : y - w = (ε / 2) • !₂[1, 0, 0] := by simp [y]
    rw [this, norm_smul, norm_vec_zero 1 (by norm_num), mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hy_in_t : y ∈ Metric.ball (0 : E3) r ∩ t := hεsub (Metric.mem_ball.mpr hdist)
  have hy0 : 0 < y 0 := by
    have : y 0 = w 0 + ε / 2 := by simp [y]
    rw [this, hw0, zero_add]
    linarith
  have hy1 : 0 < y 1 := by
    have : y 1 = w 1 := by simp [y]
    rw [this]
    exact hw1
  exact ⟨y, hy_in_t.2, hy_in_t.1, hy0, hy1⟩

lemma mem_closure_ball_inter_quadrant_second_y {r : ℝ} (w : E3)
    (hw_ball : w ∈ Metric.ball (0 : E3) r) (hw0 : w 0 < 0) (hw1 : w 1 = 0) :
    w ∈ closure (Metric.ball (0 : E3) r ∩ {y : E3 | y 0 < 0 ∧ 0 < y 1}) := by
  rw [_root_.mem_closure_iff]
  intro t ht hwt
  have htopen : IsOpen (Metric.ball (0 : E3) r ∩ t) := isOpen_ball.inter ht
  have hwt_in : w ∈ Metric.ball (0 : E3) r ∩ t := ⟨hw_ball, hwt⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp htopen w hwt_in
  let y : E3 := w + (ε / 2) • !₂[0, 1, 0]
  have hdist : dist y w < ε := by
    rw [dist_eq_norm]
    have : y - w = (ε / 2) • !₂[0, 1, 0] := by simp [y]
    rw [this, norm_smul, norm_vec_one 1 (by norm_num), mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hy_in_t : y ∈ Metric.ball (0 : E3) r ∩ t := hεsub (Metric.mem_ball.mpr hdist)
  have hy0 : y 0 < 0 := by
    have : y 0 = w 0 := by simp [y]
    rw [this]
    exact hw0
  have hy1 : 0 < y 1 := by
    have : y 1 = w 1 + ε / 2 := by simp [y]
    rw [this, hw1, zero_add]
    linarith
  exact ⟨y, hy_in_t.2, hy_in_t.1, hy0, hy1⟩

lemma mem_closure_ball_inter_quadrant_second_x {r : ℝ} (w : E3)
    (hw_ball : w ∈ Metric.ball (0 : E3) r) (hw0 : w 0 = 0) (hw1 : 0 < w 1) :
    w ∈ closure (Metric.ball (0 : E3) r ∩ {y : E3 | y 0 < 0 ∧ 0 < y 1}) := by
  rw [_root_.mem_closure_iff]
  intro t ht hwt
  have htopen : IsOpen (Metric.ball (0 : E3) r ∩ t) := isOpen_ball.inter ht
  have hwt_in : w ∈ Metric.ball (0 : E3) r ∩ t := ⟨hw_ball, hwt⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp htopen w hwt_in
  let y : E3 := w - (ε / 2) • !₂[1, 0, 0]
  have hdist : dist y w < ε := by
    rw [dist_eq_norm]
    have : y - w = (- (ε / 2)) • !₂[1, 0, 0] := by simp [y]
    rw [this, norm_smul, norm_vec_zero 1 (by norm_num), mul_one,
      Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hy_in_t : y ∈ Metric.ball (0 : E3) r ∩ t := hεsub (Metric.mem_ball.mpr hdist)
  have hy0 : y 0 < 0 := by
    have : y 0 = w 0 - ε / 2 := by simp [y]
    rw [this, hw0, zero_sub]
    linarith
  have hy1 : 0 < y 1 := by
    have : y 1 = w 1 := by simp [y]
    rw [this]
    exact hw1
  exact ⟨y, hy_in_t.2, hy_in_t.1, hy0, hy1⟩

lemma exists_frontier_pair_witnesses_of_sector
    (S : Fin 3 → Set E3) (B : Set E3)
    (hinter : ∀ i j, i ≠ j → S i ∩ S j = B)
    (hpair : ∀ i j, i ≠ j → ∃ K : Geometry.SimplicialComplex ℝ E3,
      K.faces.Finite ∧ IsCombinatorialManifold 2 K ∧ IsConnected K.space ∧
        K.space = S i ∪ S j)
    (e : OpenPartialHomeomorph E3 E3) {p x : E3}
    (hp : p ∈ B) (hpsource : p ∈ e.source) (hep : e p = 0)
    (htrace : ∀ i, ∀ z ∈ e.source, z ∈ S i ↔ e z ∈ triodHalfPlane i)
    {r : ℝ} (hr : 0 < r) (hrsub : Metric.ball (0 : E3) r ⊆ e.target)
    (hx : x ∉ ⋃ i, S i)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (_hjk : j ≠ k)
    (Sec Out : Set E3)
    (hSecConn : IsConnected Sec)
    (hOutConn : IsConnected Out)
    (hSecSub : Sec ⊆ (triodHalfPlane 0 ∪ triodHalfPlane 1 ∪ triodHalfPlane 2)ᶜ)
    (hSecBall : Sec ⊆ Metric.ball (0 : E3) r)
    (hOutBall : Out ⊆ Metric.ball (0 : E3) r)
    (hPart : (triodHalfPlane i ∪ triodHalfPlane j)ᶜ ∩ Metric.ball (0 : E3) r = Sec ∪ Out)
    {w_u w_v w_w : E3}
    (hu_clos : w_u ∈ closure Sec)
    (hu_ball : w_u ∈ Metric.ball (0 : E3) r)
    (hu_i : w_u ∈ triodHalfPlane i)
    (hu_not_j : w_u ∉ triodHalfPlane j)
    (hv_clos : w_v ∈ closure Sec)
    (hv_ball : w_v ∈ Metric.ball (0 : E3) r)
    (hv_j : w_v ∈ triodHalfPlane j)
    (hv_not_i : w_v ∉ triodHalfPlane i)
    (hw_out : w_w ∈ Out)
    (hw_k : w_w ∈ triodHalfPlane k)
    (hw_not_ij : w_w ∉ triodHalfPlane i ∪ triodHalfPlane j)
    (hSecMeet : (e '' (connectedComponentIn (⋃ l, S l)ᶜ x ∩ e.source) ∩ Sec).Nonempty) :
    (∃ u ∈ S i \ B, u ∈ frontier (connectedComponentIn (⋃ l, S l)ᶜ x)) ∧
    (∃ v ∈ S j \ B, v ∈ frontier (connectedComponentIn (⋃ l, S l)ᶜ x)) ∧
    ∃ w ∈ S k \ B, w ∉ connectedComponentIn (S i ∪ S j)ᶜ x := by
  let U := connectedComponentIn (⋃ l, S l)ᶜ x
  have hSec_sub_target : Sec ⊆ e.target := hSecBall.trans hrsub
  have hSec_compl : e.symm '' Sec ⊆ (⋃ l, S l)ᶜ := by
    rintro z ⟨w, hwSec, rfl⟩
    rw [mem_compl_iff, mem_iUnion]
    rintro ⟨l, hl⟩
    have hw_source : e.symm w ∈ e.source := e.map_target (hSec_sub_target hwSec)
    have htrace_l := (htrace l (e.symm w) hw_source).mp hl
    rw [e.right_inv (hSec_sub_target hwSec)] at htrace_l
    have hnot := hSecSub hwSec
    rw [mem_compl_iff, mem_union, mem_union] at hnot
    fin_cases l
    · exact hnot (Or.inl (Or.inl htrace_l))
    · exact hnot (Or.inl (Or.inr htrace_l))
    · exact hnot (Or.inr htrace_l)
  have hSec_conn_image : IsConnected (e.symm '' Sec) :=
    ⟨hSecConn.nonempty.image _,
      hSecConn.isPreconnected.image _ (e.continuousOn_symm.mono hSec_sub_target)⟩
  obtain ⟨w_meet, ⟨⟨z_meet, ⟨hzU, hzs⟩, rfl⟩, hwSec_meet⟩⟩ := hSecMeet
  have hzSec : z_meet ∈ e.symm '' Sec := ⟨e z_meet, hwSec_meet, e.left_inv hzs⟩
  have hSecU : e.symm '' Sec ⊆ U := by
    have heq : U = connectedComponentIn (⋃ l, S l)ᶜ z_meet := connectedComponentIn_eq hzU
    rw [heq]
    exact hSec_conn_image.isPreconnected.subset_connectedComponentIn hzSec hSec_compl
  have hu_target : w_u ∈ e.target := hrsub hu_ball
  let u := e.symm w_u
  have hu_source : u ∈ e.source := e.map_target hu_target
  have heu : e u = w_u := e.right_inv hu_target
  have hu_Si : u ∈ S i := (htrace i u hu_source).mpr (heu.symm ▸ hu_i)
  have hu_not_B : u ∉ B := by
    intro huB
    have hu_Sj : u ∈ S j := by
      have : u ∈ S i ∩ S j := (hinter i j hij).symm ▸ huB
      exact this.2
    have hw_j : w_u ∈ triodHalfPlane j := by
      rw [← heu]
      exact (htrace j u hu_source).mp hu_Sj
    exact hu_not_j hw_j
  have hu_in_clos : u ∈ closure U := by
    have h1 : u ∈ closure (e.symm '' Sec) :=
      mem_closure_symm_of_mem_closure hu_clos hu_target
    exact closure_mono hSecU h1
  have hu_not_U : u ∉ U := by
    intro huU
    have : u ∈ (⋃ l, S l)ᶜ := connectedComponentIn_subset _ _ huU
    exact this (mem_iUnion.mpr ⟨i, hu_Si⟩)
  have hu_front : u ∈ frontier U := ⟨hu_in_clos, fun h => hu_not_U (interior_subset h)⟩
  have hv_target : w_v ∈ e.target := hrsub hv_ball
  let v := e.symm w_v
  have hv_source : v ∈ e.source := e.map_target hv_target
  have hev : e v = w_v := e.right_inv hv_target
  have hv_Sj : v ∈ S j := (htrace j v hv_source).mpr (hev.symm ▸ hv_j)
  have hv_not_B : v ∉ B := by
    intro hvB
    have hv_Si : v ∈ S i := by
      have : v ∈ S i ∩ S j := (hinter i j hij).symm ▸ hvB
      exact this.1
    have hw_i : w_v ∈ triodHalfPlane i := by
      rw [← hev]
      exact (htrace i v hv_source).mp hv_Si
    exact hv_not_i hw_i
  have hv_in_clos : v ∈ closure U := by
    have h1 : v ∈ closure (e.symm '' Sec) :=
      mem_closure_symm_of_mem_closure hv_clos hv_target
    exact closure_mono hSecU h1
  have hv_not_U : v ∉ U := by
    intro hvU
    have : v ∈ (⋃ l, S l)ᶜ := connectedComponentIn_subset _ _ hvU
    exact this (mem_iUnion.mpr ⟨j, hv_Sj⟩)
  have hv_front : v ∈ frontier U := ⟨hv_in_clos, fun h => hv_not_U (interior_subset h)⟩
  refine ⟨⟨u, ⟨hu_Si, hu_not_B⟩, hu_front⟩, ⟨v, ⟨hv_Sj, hv_not_B⟩, hv_front⟩, ?_⟩
  have hw_target : w_w ∈ e.target := hrsub (hOutBall hw_out)
  let w := e.symm w_w
  have hw_source : w ∈ e.source := e.map_target hw_target
  have hew : e w = w_w := e.right_inv hw_target
  have hw_Sk : w ∈ S k := (htrace k w hw_source).mpr (hew.symm ▸ hw_k)
  have hw_not_B : w ∉ B := by
    intro hwB
    have hw_Si : w ∈ S i := by
      have : w ∈ S k ∩ S i := (hinter k i hik.symm).symm ▸ hwB
      exact this.2
    have : w_w ∈ triodHalfPlane i := by
      rw [← hew]
      exact (htrace i w hw_source).mp hw_Si
    exact hw_not_ij (Or.inl this)
  refine ⟨w, ⟨hw_Sk, hw_not_B⟩, ?_⟩
  obtain ⟨K, hKfin, hK, hKconn, hKspace⟩ := hpair i j hij
  let _ : Finite K.faces := hKfin.to_subtype
  obtain ⟨a, ha, b, hb, -, hdis, hcover, -, hfrontA, hfrontB⟩ :=
    hK.exists_bounded_connectedComponentIn_pair_compl K (by simp) hKconn
  let A := connectedComponentIn K.spaceᶜ a
  let B' := connectedComponentIn K.spaceᶜ b
  have hKcomp : K.spaceᶜ = (S i ∪ S j)ᶜ := by rw [hKspace]
  have hx_compl : x ∈ K.spaceᶜ := by
    rw [hKspace]
    intro h
    rcases h with hi | hj
    · exact hx (mem_iUnion.mpr ⟨i, hi⟩)
    · exact hx (mem_iUnion.mpr ⟨j, hj⟩)
  have hx_cases : x ∈ A ∨ x ∈ B' := hcover.symm.subset hx_compl
  have hOut_sub_target : Out ⊆ e.target := hOutBall.trans hrsub
  have hOut_compl_plane : Out ⊆ (triodHalfPlane i ∪ triodHalfPlane j)ᶜ := by
    intro w' hw'
    have : w' ∈ Sec ∪ Out := Or.inr hw'
    rw [← hPart] at this
    exact this.1
  have hOut_compl : e.symm '' Out ⊆ K.spaceᶜ := by
    rw [hKspace]
    rintro z ⟨w', hw'Out, rfl⟩ (hzi | hzj)
    · have hw'_target : w' ∈ e.target := hOut_sub_target hw'Out
      have hw'_i : w' ∈ triodHalfPlane i := by
        rw [← e.right_inv hw'_target]
        exact (htrace i (e.symm w') (e.map_target hw'_target)).mp hzi
      exact (hOut_compl_plane hw'Out) (Or.inl hw'_i)
    · have hw'_target : w' ∈ e.target := hOut_sub_target hw'Out
      have hw'_j : w' ∈ triodHalfPlane j := by
        rw [← e.right_inv hw'_target]
        exact (htrace j (e.symm w') (e.map_target hw'_target)).mp hzj
      exact (hOut_compl_plane hw'Out) (Or.inr hw'_j)
  have hOut_conn_image : IsConnected (e.symm '' Out) :=
    ⟨hOutConn.nonempty.image _,
      hOutConn.isPreconnected.image _ (e.continuousOn_symm.mono hOut_sub_target)⟩
  have hV_open : IsOpen (e.source ∩ e ⁻¹' (Metric.ball (0 : E3) r)) :=
    e.isOpen_inter_preimage isOpen_ball
  have hp_in_V : p ∈ e.source ∩ e ⁻¹' (Metric.ball (0 : E3) r) := by
    refine ⟨hpsource, ?_⟩
    simp only [mem_preimage, hep, mem_ball_self hr]
  rcases hx_cases with hxA | hxB
  · have hX_eq : connectedComponentIn (S i ∪ S j)ᶜ x = A := by
      rw [← hKcomp]
      exact (connectedComponentIn_eq hxA).symm
    have hUA : U ⊆ A := by
      have hsub : (⋃ l, S l)ᶜ ⊆ (S i ∪ S j)ᶜ := by
        rintro y hy (hyi | hyj)
        · exact hy (mem_iUnion.mpr ⟨i, hyi⟩)
        · exact hy (mem_iUnion.mpr ⟨j, hyj⟩)
      exact hX_eq ▸ connectedComponentIn_mono x hsub
    have hSecA : e.symm '' Sec ⊆ A := hSecU.trans hUA
    have hSec_disj_B' : Disjoint (e.symm '' Sec) B' := Disjoint.mono_left hSecA hdis
    have hp_frontB : p ∈ frontier B' := by
      rw [hfrontB, hKspace]
      have : p ∈ S i ∩ S j := hinter i j hij ▸ hp
      exact Or.inl this.1
    have hp_closB : p ∈ closure B' := frontier_subset_closure hp_frontB
    obtain ⟨y, hy_B', hy_source, hy_ball⟩ :=
      (closure_inter_open_nonempty_iff hV_open).mp ⟨p, hp_closB, hp_in_V⟩
    have hy_K : y ∈ K.spaceᶜ := connectedComponentIn_subset _ _ hy_B'
    rw [hKspace] at hy_K
    have hey_not_i : e y ∉ triodHalfPlane i :=
      fun h => hy_K (Or.inl ((htrace i y hy_source).mpr h))
    have hey_not_j : e y ∉ triodHalfPlane j :=
      fun h => hy_K (Or.inr ((htrace j y hy_source).mpr h))
    have hey_part : e y ∈ (triodHalfPlane i ∪ triodHalfPlane j)ᶜ ∩ Metric.ball (0 : E3) r :=
      ⟨fun h => h.elim hey_not_i hey_not_j, hy_ball⟩
    rw [hPart] at hey_part
    have hey_Out : e y ∈ Out := by
      rcases hey_part with hey_Sec | hey_Out
      · have hy_Sec : y ∈ e.symm '' Sec := ⟨e y, hey_Sec, e.left_inv hy_source⟩
        exact (disjoint_left.mp hSec_disj_B' hy_Sec hy_B').elim
      · exact hey_Out
    have hy_in_Out : y ∈ e.symm '' Out := ⟨e y, hey_Out, e.left_inv hy_source⟩
    have hOut_sub_B' : e.symm '' Out ⊆ B' := by
      have heq : B' = connectedComponentIn K.spaceᶜ y := connectedComponentIn_eq hy_B'
      rw [heq]
      exact hOut_conn_image.isPreconnected.subset_connectedComponentIn hy_in_Out hOut_compl
    have hw_in_B' : w ∈ B' := hOut_sub_B' ⟨w_w, hw_out, rfl⟩
    intro hwA
    rw [hX_eq] at hwA
    exact disjoint_left.mp hdis hwA hw_in_B'
  · have hX_eq : connectedComponentIn (S i ∪ S j)ᶜ x = B' := by
      rw [← hKcomp]
      exact (connectedComponentIn_eq hxB).symm
    have hUB : U ⊆ B' := by
      have hsub : (⋃ l, S l)ᶜ ⊆ (S i ∪ S j)ᶜ := by
        rintro y hy (hyi | hyj)
        · exact hy (mem_iUnion.mpr ⟨i, hyi⟩)
        · exact hy (mem_iUnion.mpr ⟨j, hyj⟩)
      exact hX_eq ▸ connectedComponentIn_mono x hsub
    have hSecB : e.symm '' Sec ⊆ B' := hSecU.trans hUB
    have hSec_disj_A : Disjoint (e.symm '' Sec) A :=
      Disjoint.mono_left hSecB (Disjoint.symm hdis)
    have hp_frontA : p ∈ frontier A := by
      rw [hfrontA, hKspace]
      have : p ∈ S i ∩ S j := hinter i j hij ▸ hp
      exact Or.inl this.1
    have hp_closA : p ∈ closure A := frontier_subset_closure hp_frontA
    obtain ⟨y, hy_A, hy_source, hy_ball⟩ :=
      (closure_inter_open_nonempty_iff hV_open).mp ⟨p, hp_closA, hp_in_V⟩
    have hy_K : y ∈ K.spaceᶜ := connectedComponentIn_subset _ _ hy_A
    rw [hKspace] at hy_K
    have hey_not_i : e y ∉ triodHalfPlane i :=
      fun h => hy_K (Or.inl ((htrace i y hy_source).mpr h))
    have hey_not_j : e y ∉ triodHalfPlane j :=
      fun h => hy_K (Or.inr ((htrace j y hy_source).mpr h))
    have hey_part : e y ∈ (triodHalfPlane i ∪ triodHalfPlane j)ᶜ ∩ Metric.ball (0 : E3) r :=
      ⟨fun h => h.elim hey_not_i hey_not_j, hy_ball⟩
    rw [hPart] at hey_part
    have hey_Out : e y ∈ Out := by
      rcases hey_part with hey_Sec | hey_Out
      · have hy_Sec : y ∈ e.symm '' Sec := ⟨e y, hey_Sec, e.left_inv hy_source⟩
        exact (disjoint_left.mp hSec_disj_A hy_Sec hy_A).elim
      · exact hey_Out
    have hy_in_Out : y ∈ e.symm '' Out := ⟨e y, hey_Out, e.left_inv hy_source⟩
    have hOut_sub_A : e.symm '' Out ⊆ A := by
      have heq : A = connectedComponentIn K.spaceᶜ y := connectedComponentIn_eq hy_A
      rw [heq]
      exact hOut_conn_image.isPreconnected.subset_connectedComponentIn hy_in_Out hOut_compl
    have hw_in_A : w ∈ A := hOut_sub_A ⟨w_w, hw_out, rfl⟩
    intro hwB'
    rw [hX_eq] at hwB'
    exact disjoint_left.mp hdis hw_in_A hwB'

lemma exists_frontier_pair_witnesses_of_sector_C
    (S : Fin 3 → Set E3) (B : Set E3)
    (hinter : ∀ i j, i ≠ j → S i ∩ S j = B)
    (hpair : ∀ i j, i ≠ j → ∃ K : Geometry.SimplicialComplex ℝ E3,
      K.faces.Finite ∧ IsCombinatorialManifold 2 K ∧ IsConnected K.space ∧
        K.space = S i ∪ S j)
    (e : OpenPartialHomeomorph E3 E3) {p x : E3}
    (hp : p ∈ B) (hpsource : p ∈ e.source) (hep : e p = 0)
    (htrace : ∀ i, ∀ z ∈ e.source, z ∈ S i ↔ e z ∈ triodHalfPlane i)
    {r : ℝ} (hr : 0 < r) (hrsub : Metric.ball (0 : E3) r ⊆ e.target)
    (hx : x ∉ ⋃ i, S i)
    {z : E3} (hzU : z ∈ connectedComponentIn (⋃ l, S l)ᶜ x)
    (hzs : z ∈ e.source) (hzball : e z ∈ Metric.ball (0 : E3) r)
    (hz_neg : e z 1 < 0) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (∃ u ∈ S i \ B, u ∈ frontier (connectedComponentIn (⋃ l, S l)ᶜ x)) ∧
      (∃ v ∈ S j \ B, v ∈ frontier (connectedComponentIn (⋃ l, S l)ᶜ x)) ∧
      ∃ w ∈ S k \ B, w ∉ connectedComponentIn (S i ∪ S j)ᶜ x := by
  let Sec : Set E3 := Metric.ball (0 : E3) r ∩ {w : E3 | w 1 < 0}
  let Out : Set E3 := Metric.ball (0 : E3) r ∩ {w : E3 | 0 < w 1}
  have hSecConn : IsConnected Sec :=
    isConnected_ball_inter_halfspace_lt 1 0 (!₂[0, - (r / 2), 0])
      (Metric.mem_ball.mpr
        (by rw [dist_zero_right, norm_vec_neg_one (r / 2) (by linarith)]; linarith))
      (by simp; linarith)
  have hOutConn : IsConnected Out :=
    isConnected_ball_inter_halfspace_gt 1 0 (!₂[0, r / 2, 0])
      (Metric.mem_ball.mpr
        (by rw [dist_zero_right, norm_vec_one (r / 2) (by linarith)]; linarith))
      (by simp; linarith)
  have hSecSub : Sec ⊆ (triodHalfPlane 0 ∪ triodHalfPlane 1 ∪ triodHalfPlane 2)ᶜ := by
    rintro w ⟨-, (hw1 : w 1 < 0)⟩
    simp only [mem_compl_iff, mem_union, triodHalfPlane_zero, triodHalfPlane_one,
      triodHalfPlane_two]
    rintro ((⟨h0, -⟩ | ⟨h1, -⟩) | ⟨-, h2⟩)
    · linarith
    · linarith
    · linarith
  have hSecBall : Sec ⊆ Metric.ball (0 : E3) r := inter_subset_left
  have hOutBall : Out ⊆ Metric.ball (0 : E3) r := inter_subset_left
  have hPart : (triodHalfPlane 0 ∪ triodHalfPlane 1)ᶜ ∩ Metric.ball (0 : E3) r = Sec ∪ Out := by
    ext w
    simp only [mem_inter_iff, mem_union, mem_compl_iff, triodHalfPlane_zero, triodHalfPlane_one,
      Sec, Out]
    constructor
    · rintro ⟨hnot, hball⟩
      have h1ne : w 1 ≠ 0 := by
        intro hw10
        rcases le_total 0 (w 0) with h0 | h0
        · exact hnot (Or.inl ⟨hw10, h0⟩)
        · exact hnot (Or.inr ⟨hw10, h0⟩)
      rcases lt_or_gt_of_ne h1ne with hlt | hgt
      · exact Or.inl ⟨hball, hlt⟩
      · exact Or.inr ⟨hball, hgt⟩
    · rintro (⟨hball, hw1⟩ | ⟨hball, hw1⟩)
      · dsimp at hw1
        refine ⟨?_, hball⟩
        rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> linarith
      · dsimp at hw1
        refine ⟨?_, hball⟩
        rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> linarith
  let w_u : E3 := !₂[r / 2, 0, 0]
  have hu_ball : w_u ∈ Metric.ball (0 : E3) r :=
    Metric.mem_ball.mpr
      (by rw [dist_zero_right, norm_vec_zero (r / 2) (by linarith)]; linarith)
  have hu_clos : w_u ∈ closure Sec :=
    mem_closure_ball_inter_coord_lt_one w_u hu_ball (by simp [w_u])
  have hu_i : w_u ∈ triodHalfPlane 0 := ⟨by simp [w_u], by simp [w_u]; linarith⟩
  have hu_not_j : w_u ∉ triodHalfPlane 1 := by
    intro h
    have : w_u 0 ≤ 0 := h.2
    simp [w_u] at this
    linarith
  let w_v : E3 := !₂[- (r / 2), 0, 0]
  have hv_ball : w_v ∈ Metric.ball (0 : E3) r :=
    Metric.mem_ball.mpr
      (by rw [dist_zero_right, norm_vec_neg_zero (r / 2) (by linarith)]; linarith)
  have hv_clos : w_v ∈ closure Sec :=
    mem_closure_ball_inter_coord_lt_one w_v hv_ball (by simp [w_v])
  have hv_j : w_v ∈ triodHalfPlane 1 := ⟨by simp [w_v], by simp [w_v]; linarith⟩
  have hv_not_i : w_v ∉ triodHalfPlane 0 := by
    intro h
    have : 0 ≤ w_v 0 := h.2
    simp [w_v] at this
    linarith
  let w_w : E3 := !₂[0, r / 2, 0]
  have hw_out : w_w ∈ Out :=
    ⟨Metric.mem_ball.mpr
      (by rw [dist_zero_right, norm_vec_one (r / 2) (by linarith)]; linarith),
      by simp [w_w]; linarith⟩
  have hw_k : w_w ∈ triodHalfPlane 2 := ⟨by simp [w_w], by simp [w_w]; linarith⟩
  have hw_not_ij : w_w ∉ triodHalfPlane 0 ∪ triodHalfPlane 1 := by
    rintro (⟨h, -⟩ | ⟨h, -⟩) <;> { simp [w_w] at h; linarith }
  have hSecMeet : (e '' (connectedComponentIn (⋃ l, S l)ᶜ x ∩ e.source) ∩ Sec).Nonempty :=
    ⟨e z, ⟨z, ⟨hzU, hzs⟩, rfl⟩, ⟨hzball, hz_neg⟩⟩
  obtain ⟨hu, hv, hw⟩ :=
    exists_frontier_pair_witnesses_of_sector S B hinter hpair e hp hpsource hep htrace hr hrsub
      hx 0 1 2 (by decide) (by decide) (by decide) Sec Out hSecConn hOutConn hSecSub hSecBall
      hOutBall hPart hu_clos hu_ball hu_i hu_not_j hv_clos hv_ball hv_j hv_not_i hw_out hw_k
      hw_not_ij hSecMeet
  exact ⟨0, 1, 2, by decide, by decide, by decide, hu, hv, hw⟩

lemma exists_frontier_pair_witnesses_of_sector_A
    (S : Fin 3 → Set E3) (B : Set E3)
    (hinter : ∀ i j, i ≠ j → S i ∩ S j = B)
    (hpair : ∀ i j, i ≠ j → ∃ K : Geometry.SimplicialComplex ℝ E3,
      K.faces.Finite ∧ IsCombinatorialManifold 2 K ∧ IsConnected K.space ∧
        K.space = S i ∪ S j)
    (e : OpenPartialHomeomorph E3 E3) {p x : E3}
    (hp : p ∈ B) (hpsource : p ∈ e.source) (hep : e p = 0)
    (htrace : ∀ i, ∀ z ∈ e.source, z ∈ S i ↔ e z ∈ triodHalfPlane i)
    {r : ℝ} (hr : 0 < r) (hrsub : Metric.ball (0 : E3) r ⊆ e.target)
    (hx : x ∉ ⋃ i, S i)
    {z : E3} (hzU : z ∈ connectedComponentIn (⋃ l, S l)ᶜ x)
    (hzs : z ∈ e.source) (hzball : e z ∈ Metric.ball (0 : E3) r)
    (hz_pos1 : 0 < e z 1) (hz_pos0 : 0 < e z 0) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (∃ u ∈ S i \ B, u ∈ frontier (connectedComponentIn (⋃ l, S l)ᶜ x)) ∧
      (∃ v ∈ S j \ B, v ∈ frontier (connectedComponentIn (⋃ l, S l)ᶜ x)) ∧
      ∃ w ∈ S k \ B, w ∉ connectedComponentIn (S i ∪ S j)ᶜ x := by
  let Sec : Set E3 := Metric.ball (0 : E3) r ∩ {w : E3 | 0 < w 0 ∧ 0 < w 1}
  let Out : Set E3 := Metric.ball (0 : E3) r ∩ ({w : E3 | w 0 < 0} ∪ {w : E3 | w 1 < 0})
  have hSecConn : IsConnected Sec := by
    have hconv : Convex ℝ Sec := by
      have h1 : Convex ℝ {w : E3 | 0 < w 0 ∧ 0 < w 1} :=
        (convex_setOf_coord_gt 0 0).inter (convex_setOf_coord_gt 1 0)
      exact (convex_ball (0 : E3) r).inter h1
    exact ⟨⟨e z, hzball, hz_pos0, hz_pos1⟩, hconv.isPreconnected⟩
  have hOutConn : IsConnected Out := by
    have hO1 : IsConnected (Metric.ball (0 : E3) r ∩ {w : E3 | w 0 < 0}) :=
      isConnected_ball_inter_halfspace_lt 0 0 (!₂[- (r / 2), 0, 0])
        (Metric.mem_ball.mpr
          (by rw [dist_zero_right, norm_vec_neg_zero (r / 2) (by linarith)]; linarith))
        (by simp; linarith)
    have hO2 : IsConnected (Metric.ball (0 : E3) r ∩ {w : E3 | w 1 < 0}) :=
      isConnected_ball_inter_halfspace_lt 1 0 (!₂[0, - (r / 2), 0])
        (Metric.mem_ball.mpr
          (by rw [dist_zero_right, norm_vec_neg_one (r / 2) (by linarith)]; linarith))
        (by simp; linarith)
    have hm1 : (!₂[- (r / 2), 0, 0] : E3) ∈ Metric.ball 0 r :=
      Metric.mem_ball.mpr
        (by rw [dist_zero_right, norm_vec_neg_zero (r / 2) (by linarith)]; linarith)
    have hm2 : (!₂[0, - (r / 2), 0] : E3) ∈ Metric.ball 0 r :=
      Metric.mem_ball.mpr
        (by rw [dist_zero_right, norm_vec_neg_one (r / 2) (by linarith)]; linarith)
    let m : E3 := (1/2 : ℝ) • !₂[- (r / 2), 0, 0] + (1/2 : ℝ) • !₂[0, - (r / 2), 0]
    have hm_ball : m ∈ Metric.ball (0 : E3) r :=
      convex_ball (0 : E3) r hm1 hm2 (by linarith) (by linarith) (by norm_num)
    have hm0 : m 0 < 0 := by
      have : m 0 = - (r / 4) := by simp [m]; ring
      rw [this]; linarith
    have hm1' : m 1 < 0 := by
      have : m 1 = - (r / 4) := by simp [m]; ring
      rw [this]; linarith
    have hmeet : ((Metric.ball (0 : E3) r ∩ {w : E3 | w 0 < 0}) ∩
        (Metric.ball (0 : E3) r ∩ {w : E3 | w 1 < 0})).Nonempty :=
      ⟨m, ⟨hm_ball, hm0⟩, ⟨hm_ball, hm1'⟩⟩
    have hunion : IsConnected ((Metric.ball (0 : E3) r ∩ {w : E3 | w 0 < 0}) ∪
        (Metric.ball (0 : E3) r ∩ {w : E3 | w 1 < 0})) :=
      IsConnected.union hmeet hO1 hO2
    have heq : Out = (Metric.ball (0 : E3) r ∩ {w : E3 | w 0 < 0}) ∪
        (Metric.ball (0 : E3) r ∩ {w : E3 | w 1 < 0}) :=
      inter_union_distrib_left (Metric.ball (0 : E3) r) {w : E3 | w 0 < 0} {w : E3 | w 1 < 0}
    exact heq ▸ hunion
  have hSecSub : Sec ⊆ (triodHalfPlane 0 ∪ triodHalfPlane 1 ∪ triodHalfPlane 2)ᶜ := by
    rintro w ⟨-, (hw0 : 0 < w 0), (hw1 : 0 < w 1)⟩
    simp only [mem_compl_iff, mem_union, triodHalfPlane_zero, triodHalfPlane_one,
      triodHalfPlane_two]
    rintro ((⟨h0, -⟩ | ⟨h1, -⟩) | ⟨h2, -⟩)
    · linarith
    · linarith
    · linarith
  have hSecBall : Sec ⊆ Metric.ball (0 : E3) r := inter_subset_left
  have hOutBall : Out ⊆ Metric.ball (0 : E3) r := inter_subset_left
  have hPart : (triodHalfPlane 0 ∪ triodHalfPlane 2)ᶜ ∩ Metric.ball (0 : E3) r = Sec ∪ Out := by
    ext w
    simp only [mem_inter_iff, mem_union, mem_compl_iff, triodHalfPlane_zero, triodHalfPlane_two,
      Sec, Out]
    constructor
    · rintro ⟨hnot, hball⟩
      by_cases h0 : 0 < w 0
      · by_cases h1 : 0 < w 1
        · exact Or.inl ⟨hball, h0, h1⟩
        · have h1le : w 1 ≤ 0 := le_of_not_gt h1
          rcases lt_or_eq_of_le h1le with hlt | heq
          · exact Or.inr ⟨hball, Or.inr hlt⟩
          · exfalso; exact hnot (Or.inl ⟨heq, le_of_lt h0⟩)
      · have h0le : w 0 ≤ 0 := le_of_not_gt h0
        rcases lt_or_eq_of_le h0le with hlt | heq
        · exact Or.inr ⟨hball, Or.inl hlt⟩
        · have hw1 : w 1 < 0 := by
            by_contra! hge
            exact hnot (Or.inr ⟨heq, hge⟩)
          exact Or.inr ⟨hball, Or.inr hw1⟩
    · rintro (⟨hball, hw0, hw1⟩ | ⟨hball, hw0 | hw1⟩)
      · refine ⟨?_, hball⟩
        rintro (⟨h0, -⟩ | ⟨h2, -⟩) <;> linarith
      · dsimp at hw0
        refine ⟨?_, hball⟩
        rintro (⟨-, h0⟩ | ⟨h2, -⟩) <;> linarith
      · dsimp at hw1
        refine ⟨?_, hball⟩
        rintro (⟨h0, -⟩ | ⟨-, h2⟩) <;> linarith
  let w_u : E3 := !₂[r / 2, 0, 0]
  have hu_ball : w_u ∈ Metric.ball (0 : E3) r :=
    Metric.mem_ball.mpr
      (by rw [dist_zero_right, norm_vec_zero (r / 2) (by linarith)]; linarith)
  have hu_clos : w_u ∈ closure Sec :=
    mem_closure_ball_inter_quadrant_first_y w_u hu_ball (by simp [w_u]; linarith) (by simp [w_u])
  have hu_i : w_u ∈ triodHalfPlane 0 := ⟨by simp [w_u], by simp [w_u]; linarith⟩
  have hu_not_j : w_u ∉ triodHalfPlane 2 := by
    intro h
    have : w_u 0 = 0 := h.1
    simp [w_u] at this
    linarith
  let w_v : E3 := !₂[0, r / 2, 0]
  have hv_ball : w_v ∈ Metric.ball (0 : E3) r :=
    Metric.mem_ball.mpr
      (by rw [dist_zero_right, norm_vec_one (r / 2) (by linarith)]; linarith)
  have hv_clos : w_v ∈ closure Sec :=
    mem_closure_ball_inter_quadrant_first_x w_v hv_ball (by simp [w_v]) (by simp [w_v]; linarith)
  have hv_j : w_v ∈ triodHalfPlane 2 := ⟨by simp [w_v], by simp [w_v]; linarith⟩
  have hv_not_i : w_v ∉ triodHalfPlane 0 := by
    intro h
    have : w_v 1 = 0 := h.1
    simp [w_v] at this
    linarith
  let w_w : E3 := !₂[- (r / 2), 0, 0]
  have hw_out : w_w ∈ Out :=
    ⟨Metric.mem_ball.mpr
      (by rw [dist_zero_right, norm_vec_neg_zero (r / 2) (by linarith)]; linarith),
      Or.inl (by simp [w_w]; linarith)⟩
  have hw_k : w_w ∈ triodHalfPlane 1 := ⟨by simp [w_w], by simp [w_w]; linarith⟩
  have hw_not_ij : w_w ∉ triodHalfPlane 0 ∪ triodHalfPlane 2 := by
    rintro (⟨-, h0⟩ | ⟨h2, -⟩) <;> { simp [w_w] at *; linarith }
  have hSecMeet : (e '' (connectedComponentIn (⋃ l, S l)ᶜ x ∩ e.source) ∩ Sec).Nonempty :=
    ⟨e z, ⟨z, ⟨hzU, hzs⟩, rfl⟩, ⟨hzball, hz_pos0, hz_pos1⟩⟩
  obtain ⟨hu, hv, hw⟩ :=
    exists_frontier_pair_witnesses_of_sector S B hinter hpair e hp hpsource hep htrace hr hrsub
      hx 0 2 1 (by decide) (by decide) (by decide) Sec Out hSecConn hOutConn hSecSub hSecBall
      hOutBall hPart hu_clos hu_ball hu_i hu_not_j hv_clos hv_ball hv_j hv_not_i hw_out hw_k
      hw_not_ij hSecMeet
  exact ⟨0, 2, 1, by decide, by decide, by decide, hu, hv, hw⟩

lemma exists_frontier_pair_witnesses_of_sector_B
    (S : Fin 3 → Set E3) (B : Set E3)
    (hinter : ∀ i j, i ≠ j → S i ∩ S j = B)
    (hpair : ∀ i j, i ≠ j → ∃ K : Geometry.SimplicialComplex ℝ E3,
      K.faces.Finite ∧ IsCombinatorialManifold 2 K ∧ IsConnected K.space ∧
        K.space = S i ∪ S j)
    (e : OpenPartialHomeomorph E3 E3) {p x : E3}
    (hp : p ∈ B) (hpsource : p ∈ e.source) (hep : e p = 0)
    (htrace : ∀ i, ∀ z ∈ e.source, z ∈ S i ↔ e z ∈ triodHalfPlane i)
    {r : ℝ} (hr : 0 < r) (hrsub : Metric.ball (0 : E3) r ⊆ e.target)
    (hx : x ∉ ⋃ i, S i)
    {z : E3} (hzU : z ∈ connectedComponentIn (⋃ l, S l)ᶜ x)
    (hzs : z ∈ e.source) (hzball : e z ∈ Metric.ball (0 : E3) r)
    (hz_pos1 : 0 < e z 1) (hz_neg0 : e z 0 < 0) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (∃ u ∈ S i \ B, u ∈ frontier (connectedComponentIn (⋃ l, S l)ᶜ x)) ∧
      (∃ v ∈ S j \ B, v ∈ frontier (connectedComponentIn (⋃ l, S l)ᶜ x)) ∧
      ∃ w ∈ S k \ B, w ∉ connectedComponentIn (S i ∪ S j)ᶜ x := by
  let Sec : Set E3 := Metric.ball (0 : E3) r ∩ {w : E3 | w 0 < 0 ∧ 0 < w 1}
  let Out : Set E3 := Metric.ball (0 : E3) r ∩ ({w : E3 | 0 < w 0} ∪ {w : E3 | w 1 < 0})
  have hSecConn : IsConnected Sec := by
    have hconv : Convex ℝ Sec := by
      have h1 : Convex ℝ {w : E3 | w 0 < 0 ∧ 0 < w 1} :=
        (convex_setOf_coord_lt 0 0).inter (convex_setOf_coord_gt 1 0)
      exact (convex_ball (0 : E3) r).inter h1
    exact ⟨⟨e z, hzball, hz_neg0, hz_pos1⟩, hconv.isPreconnected⟩
  have hOutConn : IsConnected Out := by
    have hO1 : IsConnected (Metric.ball (0 : E3) r ∩ {w : E3 | 0 < w 0}) :=
      isConnected_ball_inter_halfspace_gt 0 0 (!₂[r / 2, 0, 0])
        (Metric.mem_ball.mpr
          (by rw [dist_zero_right, norm_vec_zero (r / 2) (by linarith)]; linarith))
        (by simp; linarith)
    have hO2 : IsConnected (Metric.ball (0 : E3) r ∩ {w : E3 | w 1 < 0}) :=
      isConnected_ball_inter_halfspace_lt 1 0 (!₂[0, - (r / 2), 0])
        (Metric.mem_ball.mpr
          (by rw [dist_zero_right, norm_vec_neg_one (r / 2) (by linarith)]; linarith))
        (by simp; linarith)
    have hm1 : (!₂[r / 2, 0, 0] : E3) ∈ Metric.ball 0 r :=
      Metric.mem_ball.mpr
        (by rw [dist_zero_right, norm_vec_zero (r / 2) (by linarith)]; linarith)
    have hm2 : (!₂[0, - (r / 2), 0] : E3) ∈ Metric.ball 0 r :=
      Metric.mem_ball.mpr
        (by rw [dist_zero_right, norm_vec_neg_one (r / 2) (by linarith)]; linarith)
    let m : E3 := (1/2 : ℝ) • !₂[r / 2, 0, 0] + (1/2 : ℝ) • !₂[0, - (r / 2), 0]
    have hm_ball : m ∈ Metric.ball (0 : E3) r :=
      convex_ball (0 : E3) r hm1 hm2 (by linarith) (by linarith) (by norm_num)
    have hm0 : 0 < m 0 := by
      have : m 0 = r / 4 := by simp [m]; ring
      rw [this]; linarith
    have hm1' : m 1 < 0 := by
      have : m 1 = - (r / 4) := by simp [m]; ring
      rw [this]; linarith
    have hmeet : ((Metric.ball (0 : E3) r ∩ {w : E3 | 0 < w 0}) ∩
        (Metric.ball (0 : E3) r ∩ {w : E3 | w 1 < 0})).Nonempty :=
      ⟨m, ⟨hm_ball, hm0⟩, ⟨hm_ball, hm1'⟩⟩
    have hunion : IsConnected ((Metric.ball (0 : E3) r ∩ {w : E3 | 0 < w 0}) ∪
        (Metric.ball (0 : E3) r ∩ {w : E3 | w 1 < 0})) :=
      IsConnected.union hmeet hO1 hO2
    have heq : Out = (Metric.ball (0 : E3) r ∩ {w : E3 | 0 < w 0}) ∪
        (Metric.ball (0 : E3) r ∩ {w : E3 | w 1 < 0}) :=
      inter_union_distrib_left (Metric.ball (0 : E3) r) {w : E3 | 0 < w 0} {w : E3 | w 1 < 0}
    exact heq ▸ hunion
  have hSecSub : Sec ⊆ (triodHalfPlane 0 ∪ triodHalfPlane 1 ∪ triodHalfPlane 2)ᶜ := by
    rintro w ⟨-, (hw0 : w 0 < 0), (hw1 : 0 < w 1)⟩
    simp only [mem_compl_iff, mem_union, triodHalfPlane_zero, triodHalfPlane_one,
      triodHalfPlane_two]
    rintro ((⟨h0, -⟩ | ⟨h1, -⟩) | ⟨h2, -⟩)
    · linarith
    · linarith
    · linarith
  have hSecBall : Sec ⊆ Metric.ball (0 : E3) r := inter_subset_left
  have hOutBall : Out ⊆ Metric.ball (0 : E3) r := inter_subset_left
  have hPart : (triodHalfPlane 1 ∪ triodHalfPlane 2)ᶜ ∩ Metric.ball (0 : E3) r = Sec ∪ Out := by
    ext w
    simp only [mem_inter_iff, mem_union, mem_compl_iff, triodHalfPlane_one, triodHalfPlane_two,
      Sec, Out]
    constructor
    · rintro ⟨hnot, hball⟩
      by_cases h0 : w 0 < 0
      · by_cases h1 : 0 < w 1
        · exact Or.inl ⟨hball, h0, h1⟩
        · have h1le : w 1 ≤ 0 := le_of_not_gt h1
          rcases lt_or_eq_of_le h1le with hlt | heq
          · exact Or.inr ⟨hball, Or.inr hlt⟩
          · exfalso; exact hnot (Or.inl ⟨heq, le_of_lt h0⟩)
      · have h0ge : 0 ≤ w 0 := le_of_not_gt h0
        rcases h0ge.lt_or_eq with hgt | heq
        · exact Or.inr ⟨hball, Or.inl hgt⟩
        · have hw1 : w 1 < 0 := by
            by_contra! hge
            exact hnot (Or.inr ⟨heq.symm, hge⟩)
          exact Or.inr ⟨hball, Or.inr hw1⟩
    · rintro (⟨hball, hw0, hw1⟩ | ⟨hball, hw0 | hw1⟩)
      · refine ⟨?_, hball⟩
        rintro (⟨h1, -⟩ | ⟨h2, -⟩) <;> linarith
      · dsimp at hw0
        refine ⟨?_, hball⟩
        rintro (⟨-, h1⟩ | ⟨h2, -⟩) <;> linarith
      · dsimp at hw1
        refine ⟨?_, hball⟩
        rintro (⟨h1, -⟩ | ⟨-, h2⟩) <;> linarith
  let w_u : E3 := !₂[- (r / 2), 0, 0]
  have hu_ball : w_u ∈ Metric.ball (0 : E3) r :=
    Metric.mem_ball.mpr
      (by rw [dist_zero_right, norm_vec_neg_zero (r / 2) (by linarith)]; linarith)
  have hu_clos : w_u ∈ closure Sec :=
    mem_closure_ball_inter_quadrant_second_y w_u hu_ball (by simp [w_u]; linarith) (by simp [w_u])
  have hu_i : w_u ∈ triodHalfPlane 1 := ⟨by simp [w_u], by simp [w_u]; linarith⟩
  have hu_not_j : w_u ∉ triodHalfPlane 2 := by
    intro h
    have : w_u 0 = 0 := h.1
    simp [w_u] at this
    linarith
  let w_v : E3 := !₂[0, r / 2, 0]
  have hv_ball : w_v ∈ Metric.ball (0 : E3) r :=
    Metric.mem_ball.mpr
      (by rw [dist_zero_right, norm_vec_one (r / 2) (by linarith)]; linarith)
  have hv_clos : w_v ∈ closure Sec :=
    mem_closure_ball_inter_quadrant_second_x w_v hv_ball (by simp [w_v]) (by simp [w_v]; linarith)
  have hv_j : w_v ∈ triodHalfPlane 2 := ⟨by simp [w_v], by simp [w_v]; linarith⟩
  have hv_not_i : w_v ∉ triodHalfPlane 1 := by
    intro h
    have : w_v 1 = 0 := h.1
    simp [w_v] at this
    linarith
  let w_w : E3 := !₂[r / 2, 0, 0]
  have hw_out : w_w ∈ Out :=
    ⟨Metric.mem_ball.mpr
      (by rw [dist_zero_right, norm_vec_zero (r / 2) (by linarith)]; linarith),
      Or.inl (by simp [w_w]; linarith)⟩
  have hw_k : w_w ∈ triodHalfPlane 0 := ⟨by simp [w_w], by simp [w_w]; linarith⟩
  have hw_not_ij : w_w ∉ triodHalfPlane 1 ∪ triodHalfPlane 2 := by
    rintro (⟨-, h1⟩ | ⟨h2, -⟩) <;> { simp [w_w] at *; linarith }
  have hSecMeet : (e '' (connectedComponentIn (⋃ l, S l)ᶜ x ∩ e.source) ∩ Sec).Nonempty :=
    ⟨e z, ⟨z, ⟨hzU, hzs⟩, rfl⟩, ⟨hzball, hz_neg0, hz_pos1⟩⟩
  obtain ⟨hu, hv, hw⟩ :=
    exists_frontier_pair_witnesses_of_sector S B hinter hpair e hp hpsource hep htrace hr hrsub
      hx 1 2 0 (by decide) (by decide) (by decide) Sec Out hSecConn hOutConn hSecSub hSecBall
      hOutBall hPart hu_clos hu_ball hu_i hu_not_j hv_clos hv_ball hv_j hv_not_i hw_out hw_k
      hw_not_ij hSecMeet
  exact ⟨1, 2, 0, by decide, by decide, by decide, hu, hv, hw⟩

theorem exists_frontier_pair_witnesses_of_triod_chart
    (S : Fin 3 → Set E3) (B : Set E3)
    (hinter : ∀ i j, i ≠ j → S i ∩ S j = B)
    (hpair : ∀ i j, i ≠ j → ∃ K : Geometry.SimplicialComplex ℝ E3,
      K.faces.Finite ∧ IsCombinatorialManifold 2 K ∧ IsConnected K.space ∧
        K.space = S i ∪ S j)
    (e : OpenPartialHomeomorph E3 E3) {p x : E3}
    (hp : p ∈ B) (hpsource : p ∈ e.source) (hep : e p = 0)
    (he : IsPLHomeomorphOn e e.source e.target)
    (htrace : ∀ i, ∀ z ∈ e.source, z ∈ S i ↔
      e z ∈ (![{w : E3 | w 1 = 0 ∧ 0 ≤ w 0},
        {w : E3 | w 1 = 0 ∧ w 0 ≤ 0},
        {w : E3 | w 0 = 0 ∧ 0 ≤ w 1}] : Fin 3 → Set E3) i)
    (hx : x ∉ ⋃ i, S i)
    (hpfront : p ∈ frontier (connectedComponentIn (⋃ i, S i)ᶜ x)) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (∃ u ∈ S i \ B, u ∈ frontier (connectedComponentIn (⋃ l, S l)ᶜ x)) ∧
      (∃ v ∈ S j \ B, v ∈ frontier (connectedComponentIn (⋃ l, S l)ᶜ x)) ∧
      ∃ w ∈ S k \ B, w ∉ connectedComponentIn (S i ∪ S j)ᶜ x := by
  let _ := he
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp e.open_target 0 (hep ▸ e.map_source hpsource)
  have hV_open : IsOpen (e.source ∩ e ⁻¹' (Metric.ball (0 : E3) r)) :=
    e.isOpen_inter_preimage isOpen_ball
  have hp_in_V : p ∈ e.source ∩ e ⁻¹' (Metric.ball (0 : E3) r) := by
    refine ⟨hpsource, ?_⟩
    simp only [mem_preimage, hep, Metric.mem_ball_self hr]
  have hp_clos : p ∈ closure (connectedComponentIn (⋃ i, S i)ᶜ x) :=
    frontier_subset_closure hpfront
  obtain ⟨z, hz_U, hzs, hz_ball⟩ :=
    (closure_inter_open_nonempty_iff hV_open).mp ⟨p, hp_clos, hp_in_V⟩
  have htrace' : ∀ i, ∀ z' ∈ e.source, z' ∈ S i ↔ e z' ∈ triodHalfPlane i := by
    intro i z' hz'
    exact htrace i z' hz'
  have hz_not_S : ∀ i, z ∉ S i := by
    intro i hi
    have : z ∈ (⋃ l, S l)ᶜ := connectedComponentIn_subset _ _ hz_U
    exact this (mem_iUnion.mpr ⟨i, hi⟩)
  have hz_not_plane : ∀ i, e z ∉ triodHalfPlane i := by
    intro i hi
    exact hz_not_S i ((htrace' i z hzs).mpr hi)
  have hz1_ne : e z 1 ≠ 0 := by
    intro h0
    rcases le_total 0 (e z 0) with hge | hle
    · exact hz_not_plane 0 ⟨h0, hge⟩
    · exact hz_not_plane 1 ⟨h0, hle⟩
  rcases lt_or_gt_of_ne hz1_ne with hlt1 | hgt1
  · exact exists_frontier_pair_witnesses_of_sector_C S B hinter hpair e hp hpsource hep
      htrace' hr hrsub hx hz_U hzs hz_ball hlt1
  · have hz0_ne : e z 0 ≠ 0 := by
      intro h0
      exact hz_not_plane 2 ⟨h0, le_of_lt hgt1⟩
    rcases lt_or_gt_of_ne hz0_ne with hlt0 | hgt0
    · exact exists_frontier_pair_witnesses_of_sector_B S B hinter hpair e hp hpsource hep
        htrace' hr hrsub hx hz_U hzs hz_ball hgt1 hlt0
    · exact exists_frontier_pair_witnesses_of_sector_A S B hinter hpair e hp hpsource hep
        htrace' hr hrsub hx hz_U hzs hz_ball hgt1 hgt0

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TriodFrontierWitnesses.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceInteriorFrontierContact.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem exists_surface_interior_frontier_contact
    (M : Fin 3 → Geometry.SimplicialComplex ℝ E3)
    (hfin : ∀ i, (M i).faces.Finite)
    (hM : ∀ i, IsCombinatorialManifoldWithBoundary 2 (M i))
    (hconn : ∀ i, IsConnected (M i).space)
    (hboundary : ∀ i j, (boundaryComplex 2 (M i)).space =
      (boundaryComplex 2 (M j)).space)
    (hne : (boundaryComplex 2 (M 0)).space.Nonempty)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ((M i).space \ (boundaryComplex 2 (M i)).space)
        ((M j).space \ (boundaryComplex 2 (M j)).space))
    {x : E3} (hx : x ∉ ⋃ i, (M i).space) :
    ∃ i, ∃ z ∈ (M i).space \ (boundaryComplex 2 (M i)).space,
      z ∈ frontier (connectedComponentIn (⋃ i, (M i).space)ᶜ x) := by
  have hd : (inferInstance : DecidableEq E3) = (fun a b => Classical.propDecidable (a = b)) := by
    ext a b
    exact Subsingleton.elim _ _
  have hB (i : Fin 3) : (boundaryComplex 2 (M i)).space =
      (@boundaryComplex E3 _ _ (fun a b => Classical.propDecidable (a = b)) 2 (M i)).space :=
    congrArg (fun d : DecidableEq E3 => (@boundaryComplex E3 _ _ d 2 (M i)).space) hd
  let _ : ∀ i, Finite (M i).faces := fun i => (hfin i).to_subtype
  have hpoly (i : Fin 3) : IsPolyhedron (M i).space := isPolyhedron_space (M i)
  have hclosed : IsClosed (⋃ i, (M i).space) :=
    isClosed_iUnion_of_finite fun i => (hpoly i).isClosed
  let U := (⋃ i, (M i).space)ᶜ
  have hUopen : IsOpen U := hclosed.isOpen_compl
  let C := connectedComponentIn U x
  have hCopen : IsOpen C := hUopen.connectedComponentIn
  have hxU : x ∈ U := hx
  have hxC : x ∈ C := mem_connectedComponentIn hxU
  have hCsubU : C ⊆ U := connectedComponentIn_subset U x
  have hfront_sub_S : frontier C ⊆ ⋃ i, (M i).space := by
    rw [frontier, hCopen.interior_eq]
    intro z ⟨hzcl, hznotC⟩
    by_contra hzS
    have hzU : z ∈ U := hzS
    have hmeet : (C ∩ connectedComponentIn U z).Nonempty := by
      have h := mem_closure_iff_nhds.mp hzcl (connectedComponentIn U z)
        (hUopen.connectedComponentIn.mem_nhds (mem_connectedComponentIn hzU))
      rwa [inter_comm] at h
    obtain ⟨y, hyC, hyz⟩ := hmeet
    have heq : connectedComponentIn U z = C :=
      (connectedComponentIn_eq hyz).trans (connectedComponentIn_eq hyC).symm
    exact hznotC (heq ▸ mem_connectedComponentIn hzU)
  have hBS (i : Fin 3) : (boundaryComplex 2 (M i)).space ⊆ (M i).space :=
    boundaryComplex_space_subset 2 (M i)
  have hinter (i j : Fin 3) (hij : i ≠ j) :
      (M i).space ∩ (M j).space = (boundaryComplex 2 (M i)).space := by
    apply Subset.antisymm _ (subset_inter (hBS i) ((hboundary i j).symm ▸ hBS j))
    rintro z ⟨hzi, hzj⟩
    by_contra hzB
    exact disjoint_left.mp (hdisjoint i j hij) ⟨hzi, hzB⟩ ⟨hzj, (hboundary i j) ▸ hzB⟩
  have h01 : (0 : Fin 3) ≠ (1 : Fin 3) := by decide
  have hbd0 : (M 0).space ∩ (M 1).space = (boundaryComplex 2 (M 0)).space := hinter 0 1 h01
  have hbd1 : (M 0).space ∩ (M 1).space = (boundaryComplex 2 (M 1)).space := by
    rw [hbd0, hboundary 0 1]
  have hbd0_class : (M 0).space ∩ (M 1).space =
      (@boundaryComplex E3 _ _ (fun a b => Classical.propDecidable (a = b)) 2 (M 0)).space := by
    rw [← hB 0]
    exact hbd0
  have hbd1_class : (M 0).space ∩ (M 1).space =
      (@boundaryComplex E3 _ _ (fun a b => Classical.propDecidable (a = b)) 2 (M 1)).space := by
    rw [← hB 1]
    exact hbd1
  obtain ⟨K01, hK01fin, hK01, hK01space⟩ :=
    exists_isCombinatorialManifold_space_union (M 0) (M 1) (hM 0) (hM 1) hbd0_class hbd1_class
  let _ : Finite K01.faces := hK01fin.to_subtype
  have hmeet01 : ((M 0).space ∩ (M 1).space).Nonempty := by
    rw [hbd0]
    exact hne
  have hK01conn : IsConnected K01.space := by
    rw [hK01space]
    exact IsConnected.union hmeet01 (hconn 0) (hconn 1)
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have hx01 : x ∈ K01.spaceᶜ := by
    rw [hK01space]
    intro hxmem
    rcases hxmem with h0 | h1
    · exact hx (mem_iUnion.mpr ⟨0, h0⟩)
    · exact hx (mem_iUnion.mpr ⟨1, h1⟩)
  let X := connectedComponentIn K01.spaceᶜ x
  have hXconn : IsConnected X := isConnected_connectedComponentIn_iff.mpr hx01
  have hxX : x ∈ X := mem_connectedComponentIn hx01
  obtain ⟨a, -, b, -, -, hunion, -, -, hfrontA, hfrontB⟩ :=
    hK01.exists_connectedComponentIn_pair_compl K01 hdim hK01conn
  have hfrontX : frontier X = K01.space := by
    rcases hunion.symm.subset hx01 with hxA | hxB
    · have heq : connectedComponentIn K01.spaceᶜ a = X := connectedComponentIn_eq hxA
      rw [← heq]
      exact hfrontA
    · have heq : connectedComponentIn K01.spaceᶜ b = X := connectedComponentIn_eq hxB
      rw [← heq]
      exact hfrontB
  have hUX : U ⊆ K01.spaceᶜ := by
    intro y hy
    rw [hK01space]
    intro hy01
    rcases hy01 with hy0 | hy1
    · exact hy (mem_iUnion.mpr ⟨0, hy0⟩)
    · exact hy (mem_iUnion.mpr ⟨1, hy1⟩)
  have hCX : C ⊆ X := connectedComponentIn_mono x hUX
  by_cases hX2 : (X ∩ (M 2).space).Nonempty
  · have hCneX : C ≠ X := by
      obtain ⟨y, hyX, hy2⟩ := hX2
      intro heq
      have hyC : y ∈ C := heq ▸ hyX
      exact (hCsubU hyC) (mem_iUnion.mpr ⟨2, hy2⟩)
    have hCclopenX : ¬ (closure C ∩ X ⊆ C) := by
      intro hclosedX
      let S_sub : Set ↥X := Subtype.val ⁻¹' C
      have hS_open : IsOpen S_sub := hCopen.preimage continuous_subtype_val
      have hcl_sub : closure S_sub ⊆ Subtype.val ⁻¹' (closure C) :=
        closure_minimal (preimage_mono subset_closure)
          (isClosed_closure.preimage continuous_subtype_val)
      have hS_closed : IsClosed S_sub := by
        rw [← closure_eq_iff_isClosed]
        apply Subset.antisymm _ subset_closure
        rintro ⟨w, hwX⟩ hwcl
        exact hclosedX ⟨hcl_sub hwcl, hwX⟩
      let _ : PreconnectedSpace ↥X := Subtype.preconnectedSpace hXconn.isPreconnected
      have hS_univ : S_sub = univ :=
        (show IsClopen S_sub from ⟨hS_closed, hS_open⟩).eq_univ ⟨⟨x, hxX⟩, hxC⟩
      have hXsubC : X ⊆ C := by
        intro w hw
        have : (⟨w, hw⟩ : ↥X) ∈ S_sub := by rw [hS_univ]; exact mem_univ _
        exact this
      exact hCneX (Subset.antisymm hCX hXsubC)
    obtain ⟨z, ⟨hzcl, hzX⟩, hznotC⟩ := not_subset.mp hCclopenX
    have hzfront : z ∈ frontier C := ⟨hzcl, fun hzint => hznotC (hCopen.interior_eq.symm ▸ hzint)⟩
    have hzS : z ∈ ⋃ i, (M i).space := hfront_sub_S hzfront
    obtain ⟨i, hzi⟩ := mem_iUnion.mp hzS
    have hzi2 : i = 2 := by
      by_contra hne2
      have hzK : z ∈ K01.space := by
        rw [hK01space]
        rcases i with ⟨_ | _ | _ | n, hn⟩
        · exact Or.inl hzi
        · exact Or.inr hzi
        · have hi2 : (⟨2, hn⟩ : Fin 3) = 2 := Fin.ext rfl
          exact (hne2 hi2).elim
        · omega
      exact (connectedComponentIn_subset K01.spaceᶜ x hzX) hzK
    subst hzi2
    have hznotB : z ∉ (boundaryComplex 2 (M 2)).space := by
      intro hzB
      have hzB0 : z ∈ (boundaryComplex 2 (M 0)).space := by rwa [← hboundary 2 0]
      have hzK : z ∈ K01.space := by
        rw [hK01space]
        exact Or.inl (hBS 0 hzB0)
      exact (connectedComponentIn_subset K01.spaceᶜ x hzX) hzK
    refine ⟨2, z, ⟨hzi, hznotB⟩, hzfront⟩
  · have hXsub2c : X ⊆ ((M 2).space)ᶜ := by
      intro y hyX hy2
      exact hX2 ⟨y, hyX, hy2⟩
    have hXsubU : X ⊆ U := by
      intro y hyX hyS
      obtain ⟨i, hyi⟩ := mem_iUnion.mp hyS
      rcases i with ⟨_ | _ | _ | n, hn⟩
      · have hyK : y ∈ K01.space := hK01space.symm ▸ Or.inl hyi
        exact (connectedComponentIn_subset K01.spaceᶜ x hyX) hyK
      · have hyK : y ∈ K01.space := hK01space.symm ▸ Or.inr hyi
        exact (connectedComponentIn_subset K01.spaceᶜ x hyX) hyK
      · exact hXsub2c hyX hyi
      · omega
    have hXC : X ⊆ C := hXconn.isPreconnected.subset_connectedComponentIn hxX hXsubU
    have hCEqX : C = X := Subset.antisymm hCX hXC
    have hfrontC : frontier C = K01.space := by rw [hCEqX, hfrontX]
    have h0ne : ((M 0).space \ (boundaryComplex 2 (M 0)).space).Nonempty := by
      by_contra he
      rw [nonempty_iff_ne_empty, not_not] at he
      have hsub := (hM 0).space_subset_closure_sdiff_boundaryComplex_space (K := M 0)
      rw [he, closure_empty] at hsub
      have hBne : ((boundaryComplex 2 (M 0)).space).Nonempty := hne
      obtain ⟨p, hp⟩ := hBne
      exact (hsub (hBS 0 hp)).elim
    obtain ⟨z, hz0, hznotB⟩ := h0ne
    refine ⟨0, z, ⟨hz0, hznotB⟩, ?_⟩
    rw [hfrontC, hK01space]
    exact Or.inl hz0

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceInteriorFrontierContact.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section26ThreeSurfaces.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem isBounded_component_of_not_mem_unbounded_component
    (K : Geometry.SimplicialComplex ℝ E3) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hconn : IsConnected K.space)
    {x y : E3} (hx : x ∈ K.spaceᶜ) (hy : y ∈ K.spaceᶜ)
    (hunbounded : ¬ Bornology.IsBounded (connectedComponentIn K.spaceᶜ x))
    (hyx : y ∉ connectedComponentIn K.spaceᶜ x) :
    Bornology.IsBounded (connectedComponentIn K.spaceᶜ y) := by
  obtain ⟨a, ha, b, hb, hbounded, _, hcover, _, _, _⟩ :=
    hK.exists_bounded_connectedComponentIn_pair_compl K (by simp) hconn
  have hxB : x ∈ connectedComponentIn K.spaceᶜ b := by
    rcases hcover.symm.subset hx with hxA | hxB
    · exact (hunbounded ((connectedComponentIn_eq hxA) ▸ hbounded)).elim
    · exact hxB
  have hyA : y ∈ connectedComponentIn K.spaceᶜ a := by
    rcases hcover.symm.subset hy with hyA | hyB
    · exact hyA
    · exact (hyx ((connectedComponentIn_eq hxB).subset hyB)).elim
  exact (connectedComponentIn_eq hyA) ▸ hbounded

theorem moise267 : Moise267 := by
  classical
  intro M hfin hM hconn hboundary hne hdisjoint x hx hunbounded
  let d : DecidableEq E3 := inferInstance
  have hd : d = Classical.decEq E3 := Subsingleton.elim _ _
  let B := (boundaryComplex 2 (M 0)).space
  let I : Fin 3 → Set E3 := fun i => (M i).space \ B
  let U := connectedComponentIn (⋃ i, (M i).space)ᶜ x
  have hB (i : Fin 3) : B = (boundaryComplex 2 (M i)).space := hboundary 0 i
  have hBc (i : Fin 3) :
      B = (@boundaryComplex E3 _ _ (Classical.decEq E3) 2 (M i)).space := by
    have h := hB i
    change B = (@boundaryComplex E3 _ _ d 2 (M i)).space at h
    rwa [hd] at h
  have hBS (i : Fin 3) : B ⊆ (M i).space :=
    (hB i).subset.trans (boundaryComplex_space_subset 2 (M i))
  have hpoly (i : Fin 3) : IsPolyhedron (M i).space := by
    let _ : Finite (M i).faces := (hfin i).to_subtype
    exact isPolyhedron_space (M i)
  have hclosed : IsClosed (⋃ i, (M i).space) :=
    isClosed_iUnion_of_finite fun i => (hpoly i).isClosed
  have hUopen : IsOpen U := hclosed.isOpen_compl.connectedComponentIn
  have hinter (i j : Fin 3) (hij : i ≠ j) : (M i).space ∩ (M j).space = B := by
    apply Subset.antisymm _ (subset_inter (hBS i) (hBS j))
    rintro z ⟨hzi, hzj⟩
    by_contra hzB
    exact disjoint_left.mp (hdisjoint i j hij)
      ⟨hzi, fun h => hzB ((hB i).symm ▸ h)⟩
      ⟨hzj, fun h => hzB ((hB j).symm ▸ h)⟩
  have hpair (i j : Fin 3) (hij : i ≠ j) :
      ∃ K : Geometry.SimplicialComplex ℝ E3,
        K.faces.Finite ∧ IsCombinatorialManifold 2 K ∧ IsConnected K.space ∧
          K.space = (M i).space ∪ (M j).space := by
    let _ : Finite (M i).faces := (hfin i).to_subtype
    let _ : Finite (M j).faces := (hfin j).to_subtype
    obtain ⟨K, hKfin, hK, hKspace⟩ := exists_isCombinatorialManifold_space_union
      (M i) (M j) (hM i) (hM j)
      ((hinter i j hij).trans (hBc i)) ((hinter i j hij).trans (hBc j))
    have hmeet : ((M i).space ∩ (M j).space).Nonempty := by
      rw [hinter i j hij]
      exact hne
    exact ⟨K, hKfin, hK, hKspace.symm ▸ IsConnected.union hmeet (hconn i) (hconn j), hKspace⟩
  have hIconn (i : Fin 3) : IsConnected (I i) := by
    let _ : Finite (M i).faces := (hfin i).to_subtype
    have h := (hM i).isConnected_sdiff_boundaryComplex_space (hconn i)
    change IsConnected ((M i).space \
      (@boundaryComplex E3 _ _ (Classical.decEq E3) 2 (M i)).space) at h
    rw [← hd] at h
    simpa only [I, hB i] using h
  have hIdense (i : Fin 3) : (M i).space ⊆ closure (I i) := by
    let _ : Finite (M i).faces := (hfin i).to_subtype
    simpa only [I, hB i] using (hM i).space_subset_closure_sdiff_boundaryComplex_space
  have hpropagate (i : Fin 3) {z : E3} (hzI : z ∈ I i) (hzfront : z ∈ frontier U) :
      (M i).space ⊆ frontier U := by
    let _ : Finite (M i).faces := (hfin i).to_subtype
    let T := ⋃ j : {j : Fin 3 // j ≠ i}, (M j).space
    have hT : IsClosed T := isClosed_iUnion_of_finite fun j => (hpoly j).isClosed
    have hTinter : (M i).space ∩ T ⊆ (boundaryComplex 2 (M i)).space := by
      rintro y ⟨hyi, hyT⟩
      obtain ⟨j, hyj⟩ := mem_iUnion.mp hyT
      exact (hB i).subset ((hinter i j j.property.symm).subset ⟨hyi, hyj⟩)
    have htotal : (M i).space ∪ T = ⋃ j, (M j).space := by
      ext y
      constructor
      · rintro (hyi | hyT)
        · exact mem_iUnion.mpr ⟨i, hyi⟩
        · obtain ⟨j, hyj⟩ := mem_iUnion.mp hyT
          exact mem_iUnion.mpr ⟨j, hyj⟩
      · intro hy
        obtain ⟨j, hyj⟩ := mem_iUnion.mp hy
        by_cases hji : j = i
        · exact Or.inl (hji ▸ hyj)
        · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hyj⟩)
    have hopen : IsOpen (((↑) : I i → E3) ⁻¹' frontier U) := by
      change IsOpen (((↑) : ↥((M i).space \ B) → E3) ⁻¹'
        frontier (connectedComponentIn (⋃ j, (M j).space)ᶜ x))
      rw [hB i]
      simpa only [htotal] using
        isOpen_preimage_frontier_component_surface_interior (M i) (hM i) hT hTinter x
    let _ : PreconnectedSpace (I i) := Subtype.preconnectedSpace (hIconn i).isPreconnected
    have hall := (show IsClopen (((↑) : I i → E3) ⁻¹' frontier U) from
      ⟨isClosed_frontier.preimage continuous_subtype_val, hopen⟩).eq_univ
        ⟨⟨z, hzI⟩, hzfront⟩
    have hIsub : I i ⊆ frontier U := by
      intro y hy
      have : (⟨y, hy⟩ : I i) ∈ (((↑) : I i → E3) ⁻¹' frontier U) := by
        rw [hall]
        exact mem_univ _
      exact this
    exact (hIdense i).trans (closure_minimal hIsub isClosed_frontier)
  obtain ⟨p, e, hpB, hpsource, hep, he, htrace⟩ :=
    exists_triod_chart_at_common_boundary M hfin hM hboundary hne hdisjoint
  obtain ⟨l, z, hzI, hzfront⟩ :=
    exists_surface_interior_frontier_contact M hfin hM hconn hboundary hne hdisjoint hx
  have hpfront : p ∈ frontier U :=
    hpropagate l (by simpa only [I, hB l] using hzI) hzfront (hBS l hpB)
  obtain ⟨i, j, k, hij, hik, hjk, ⟨u, huI, hufront⟩, ⟨v, hvI, hvfront⟩, w, hwI, hwX⟩ :=
    exists_frontier_pair_witnesses_of_triod_chart (fun i => (M i).space) B
      hinter hpair e hpB hpsource hep he htrace hx hpfront
  have hfrontPair : (M i).space ∪ (M j).space ⊆ frontier U :=
    union_subset (hpropagate i huI hufront) (hpropagate j hvI hvfront)
  have hIpair : I k ⊆ ((M i).space ∪ (M j).space)ᶜ := by
    rintro y ⟨hyk, hyB⟩ (hyi | hyj)
    · exact hyB ((hinter i k hik).subset ⟨hyi, hyk⟩)
    · exact hyB ((hinter j k hjk).subset ⟨hyj, hyk⟩)
  let X := connectedComponentIn ((M i).space ∪ (M j).space)ᶜ x
  have hUX : U ⊆ X := connectedComponentIn_mono x (by
    intro y hy hpairmem
    exact hy (hpairmem.elim (fun h => mem_iUnion.mpr ⟨i, h⟩)
      (fun h => mem_iUnion.mpr ⟨j, h⟩)))
  have hIcomponent := (hIconn k).isPreconnected.subset_connectedComponentIn hwI hIpair
  have hInotX : ∀ y ∈ I k, y ∉ X := by
    intro y hy hyX
    have heq := (connectedComponentIn_eq hyX).trans
      (connectedComponentIn_eq (hIcomponent hy)).symm
    exact hwX (heq.symm ▸ mem_connectedComponentIn (hIpair hwI))
  have hfrontTotal : frontier U ⊆ ⋃ i, (M i).space := by
    intro y hy
    by_contra hyTotal
    have hyU : y ∈ U :=
      (DifferentialGeometry.Topology.closure_connectedComponentIn_inter _ x).subset
        ⟨hy.1, hyTotal⟩
    exact hy.2 (hUopen.interior_eq.symm ▸ hyU)
  have hfront : frontier U = (M i).space ∪ (M j).space := by
    apply Subset.antisymm _ hfrontPair
    intro y hy
    by_contra hyPair
    obtain ⟨a, hya⟩ := mem_iUnion.mp (hfrontTotal hy)
    have hak : a = k := by
      have hai : a ≠ i := fun h => hyPair (Or.inl (h ▸ hya))
      have haj : a ≠ j := fun h => hyPair (Or.inr (h ▸ hya))
      omega
    have hyk : y ∈ I k :=
      ⟨hak ▸ hya, fun hyB => hyPair (Or.inl (hBS i hyB))⟩
    exact hInotX y hyk
      ((DifferentialGeometry.Topology.closure_connectedComponentIn_inter _ x).subset
        ⟨closure_mono hUX hy.1, hyPair⟩)
  refine ⟨i, j, k, hij, hik, hjk, hfront, ?_⟩
  intro y hy
  have hyI : y ∈ I k := by simpa only [I, hB k] using hy
  obtain ⟨K, hKfin, hK, hKconn, hKspace⟩ := hpair i j hij
  let _ : Finite K.faces := hKfin.to_subtype
  have hxK : x ∈ K.spaceᶜ := by
    rw [hKspace]
    exact fun h => hx (h.elim (fun hi => mem_iUnion.mpr ⟨i, hi⟩)
      (fun hj => mem_iUnion.mpr ⟨j, hj⟩))
  have hyK : y ∈ K.spaceᶜ := by rw [hKspace]; exact hIpair hyI
  have hXunbounded : ¬ Bornology.IsBounded (connectedComponentIn K.spaceᶜ x) := by
    rw [hKspace]
    exact fun h => hunbounded (h.subset hUX)
  have hyX : y ∉ connectedComponentIn K.spaceᶜ x := by rw [hKspace]; exact hInotX y hyI
  simpa only [hKspace] using
    isBounded_component_of_not_mem_unbounded_component K hK hKconn hxK hyK hXunbounded hyX

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section26ThreeSurfaces.lean ======
