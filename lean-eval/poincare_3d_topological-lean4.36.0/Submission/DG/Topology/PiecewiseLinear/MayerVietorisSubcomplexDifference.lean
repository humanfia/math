-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/SmallChains/BettiBound.lean, DifferentialGeometry/Topology/PiecewiseLinear/SubcomplexNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/MayerVietorisSubcomplex.lean, DifferentialGeometry/Topology/PiecewiseLinear/MayerVietorisSubcomplexDifference.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Submission.DG.Topology.Homology.BettiNumber
import Submission.DG.Topology.Homology.SmallChains.FiniteType
import Submission.DG.Topology.Homology.SmallChains.QuasiIso
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodRetraction
import Submission.DG.Topology.PiecewiseLinear.EulerPolyhedra
import Submission.DG.Topology.Homology.SmallChains.Exactness
import Submission.DG.Topology.Homology.SmallChains.IntersectionPreimage

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/SmallChains/BettiBound.lean ======
section


open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DifferentialGeometry.Homology

universe u

theorem bettiNumber_union_le (k : Type u) [Field k] (X : TopCat.{u}) (s t : Set X)
    (hs : IsOpen s) (ht : IsOpen t) (hcover : s ∪ t = Set.univ)
    (hfs : finiteHomologyType k (TopCat.of s)) (hft : finiteHomologyType k (TopCat.of t))
    (hfI : finiteHomologyType k (TopCat.of (s ∩ t : Set X))) (n : ℕ) :
    bettiNumber k X (n + 1) ≤ bettiNumber k (TopCat.of s) (n + 1) +
      bettiNumber k (TopCat.of t) (n + 1) + bettiNumber k (TopCat.of (s ∩ t : Set X)) n := by
  let S := subspaceSmallShortComplex X s t (ModuleCat.of k k)
  have hS := subspaceSmallShortExact X s t (ModuleCat.of k k)
  have hB := DifferentialGeometry.HomologicalComplex.finiteHomologyType_biprod _ _ hfs hft
  have hU := finiteHomologyType_twoSetSmall X s t k hfs hft hfI
  let _ : FiniteDimensional k (S.X₁.homology n) := hfI.1 n
  let _ : FiniteDimensional k (S.X₂.homology (n + 1)) := hB.1 (n + 1)
  let _ : FiniteDimensional k (S.X₃.homology (n + 1)) := hU.1 (n + 1)
  let _ : FiniteDimensional k
      (((TopCat.toSSet.obj (TopCat.of s)).chainComplex (ModuleCat.of k k)).homology (n + 1)) :=
    hfs.1 (n + 1)
  let _ : FiniteDimensional k
      (((TopCat.toSSet.obj (TopCat.of t)).chainComplex (ModuleCat.of k k)).homology (n + 1)) :=
    hft.1 (n + 1)
  have hopen : ∀ b, IsOpen (twoSetFamily X s t b) := by
    intro b
    cases b
    · exact ht
    · exact hs
  have hcov : ∀ x : X, ∃ b, x ∈ twoSetFamily X s t b := by
    intro x
    have hx : x ∈ s ∪ t := hcover.symm ▸ Set.mem_univ x
    rcases hx with hx | hx
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩
  have he := (smallChainHomologyIso X (twoSetFamily X s t) (ModuleCat.of k k)
    hopen hcov (n + 1)).toLinearEquiv.finrank_eq
  change Module.finrank k (S.X₃.homology (n + 1)) = bettiNumber k X (n + 1) at he
  have hr := DifferentialGeometry.ShortComplex.finrank_eq_range_add_range _
    (hS.homology_exact₃ (n + 1) n rfl)
  have hle : Module.finrank k (S.X₃.homology (n + 1)) ≤
      Module.finrank k (S.X₂.homology (n + 1)) + Module.finrank k (S.X₁.homology n) := by
    rw [hr]
    exact add_le_add (LinearMap.finrank_range_le _) (Submodule.finrank_le _)
  have hb := ((DifferentialGeometry.HomologicalComplex.homologyBiprodIso
    ((TopCat.toSSet.obj (TopCat.of s)).chainComplex (ModuleCat.of k k))
    ((TopCat.toSSet.obj (TopCat.of t)).chainComplex (ModuleCat.of k k)) (n + 1)) ≪≫
      ModuleCat.biprodIsoProd _ _).toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at hb
  change Module.finrank k (S.X₂.homology (n + 1)) =
    bettiNumber k (TopCat.of s) (n + 1) + bettiNumber k (TopCat.of t) (n + 1) at hb
  rwa [he, hb] at hle

end DifferentialGeometry.Homology
end
-- ====== end DifferentialGeometry/Topology/Homology/SmallChains/BettiBound.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SubcomplexNeighborhood.lean ======
section


open Set Topology unitInterval

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def subcomplexInclusion {K L : Geometry.SimplicialComplex ℝ E} (hL : L.faces ⊆ K.faces) :
    C(L.space, K.space) :=
  (SimplicialComplex.geometricInclusion (K := L) (L := K) hL).hom

theorem subcomplexBarycentricMass_eq_one
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) {x : E} (hx : x ∈ L.space) :
    subcomplexBarycentricMass K L x = 1 := by
  classical
  obtain ⟨e, he, hxe⟩ := L.mem_space_iff.mp hx
  have hf : e.filter (· ∈ L.vertices) = e := by
    apply Finset.filter_eq_self.mpr
    intro v hv
    exact L.down_closed he (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  rw [subcomplexBarycentricMass_eq_sum_filter K L (hL he) hxe, hf, sum_weights hxe]

theorem subcomplexBarycentricMass_combo
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {e : Finset E} (he : e ∈ K.faces) {x y : E}
    (hx : x ∈ convexHull ℝ (e : Set E)) (hy : y ∈ convexHull ℝ (e : Set E))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    subcomplexBarycentricMass K L (a • x + b • y) =
      a * subcomplexBarycentricMass K L x + b * subcomplexBarycentricMass K L y := by
  classical
  rw [subcomplexBarycentricMass_eq_sum_filter K L he
      ((convex_convexHull ℝ _) hx hy ha hb hab),
    subcomplexBarycentricMass_eq_sum_filter K L he hx,
    subcomplexBarycentricMass_eq_sum_filter K L he hy,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v hv =>
    weights_combo (K.indep he) hx hy ha hb hab v (Finset.mem_filter.mp hv).1

theorem subcomplexBarycentricMass_pos_iff
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {e : Finset E} (he : e ∈ K.faces) {x : E} (hx : x ∈ convexHull ℝ (e : Set E)) :
    0 < subcomplexBarycentricMass K L x ↔
      ∃ v ∈ e, v ∈ L.vertices ∧ 0 < weights e x v := by
  classical
  rw [subcomplexBarycentricMass_eq_sum_filter K L he hx,
    Finset.sum_pos_iff_of_nonneg (fun v hv => weights_nonneg hx (Finset.mem_filter.mp hv).1)]
  simp only [Finset.mem_filter, and_assoc]

open Classical in
def subcomplexOpenNeighborhood (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    Set K.space :=
  {x | 0 < subcomplexBarycentricMass (barycentricSubdivision K) (barycentricSubdivision L) x}

theorem isOpen_subcomplexOpenNeighborhood [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    IsOpen (subcomplexOpenNeighborhood K L) := by
  classical
  have hc := continuousOn_subcomplexBarycentricMass
    (barycentricSubdivision K) (barycentricSubdivision L)
  rw [(barycentricSubdivision_isSubdivision K).space_eq] at hc
  exact isOpen_lt continuous_const (continuousOn_iff_continuous_domRestrict.mp hc)

theorem mem_subcomplexOpenNeighborhood
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) (x : K.space) (hx : (x : E) ∈ L.space) :
    x ∈ subcomplexOpenNeighborhood K L := by
  classical
  change 0 < subcomplexBarycentricMass (barycentricSubdivision K) (barycentricSubdivision L) x
  rw [subcomplexBarycentricMass_eq_one (barycentricSubdivision_faces_subset hL)
    (by rwa [(barycentricSubdivision_isSubdivision L).space_eq])]
  exact zero_lt_one

open Classical in
theorem subcomplexBarycentricProjection_mem_of_mass_pos
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) {x : E} (hx : x ∈ K.space)
    (hm : 0 < subcomplexBarycentricMass (barycentricSubdivision K) (barycentricSubdivision L) x) :
    subcomplexBarycentricProjection (barycentricSubdivision K) (barycentricSubdivision L) x ∈
      L.space := by
  classical
  have hx' : x ∈ (barycentricSubdivision K).space := by
    rwa [(barycentricSubdivision_isSubdivision K).space_eq]
  obtain ⟨e, he, hxe⟩ := (barycentricSubdivision K).mem_space_iff.mp hx'
  have hp := subcomplexBarycentricProjection_mem_convexHull_filter
    (barycentricSubdivision K) (barycentricSubdivision L) he hxe hm
  have hf : (e.filter (· ∈ (barycentricSubdivision L).vertices)).Nonempty := by
    obtain ⟨v, hv, hvL, _⟩ := (subcomplexBarycentricMass_pos_iff _ _ he hxe).mp hm
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvL⟩⟩
  have hpL := (barycentricSubdivision L).convexHull_subset_space
    (barycentricSubdivision_filter_mem hL he hf) hp
  rwa [(barycentricSubdivision_isSubdivision L).space_eq] at hpL

open Classical in
theorem subcomplexBarycentricHomotopy_mem_openNeighborhood
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) {x : K.space} (hx : x ∈ subcomplexOpenNeighborhood K L) (t : I) :
    ∃ hy : subcomplexBarycentricHomotopy (barycentricSubdivision K)
        (barycentricSubdivision L) t x ∈ K.space,
      ⟨subcomplexBarycentricHomotopy (barycentricSubdivision K)
        (barycentricSubdivision L) t x, hy⟩ ∈ subcomplexOpenNeighborhood K L := by
  classical
  have hxK : (x : E) ∈ (barycentricSubdivision K).space := by
    rw [(barycentricSubdivision_isSubdivision K).space_eq]
    exact x.2
  obtain ⟨e, he, hxe⟩ := (barycentricSubdivision K).mem_space_iff.mp hxK
  have hp := subcomplexBarycentricProjection_mem_convexHull_filter
    (barycentricSubdivision K) (barycentricSubdivision L) he hxe hx
  have hpe := convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hp
  have ht : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have hsum : (1 - (t : ℝ)) + (t : ℝ) = 1 := sub_add_cancel _ _
  have hye := (convex_convexHull ℝ _) hxe hpe ht t.2.1 hsum
  have hy := (barycentricSubdivision K).convexHull_subset_space he hye
  rw [(barycentricSubdivision_isSubdivision K).space_eq] at hy
  refine ⟨hy, ?_⟩
  change 0 < subcomplexBarycentricMass (barycentricSubdivision K) (barycentricSubdivision L)
    ((1 - (t : ℝ)) • (x : E) + (t : ℝ) •
      subcomplexBarycentricProjection (barycentricSubdivision K) (barycentricSubdivision L) x)
  rw [subcomplexBarycentricMass_combo _ _ he hxe hpe ht t.2.1 hsum,
    subcomplexBarycentricMass_eq_one (barycentricSubdivision_faces_subset hL)
      (x := subcomplexBarycentricProjection (barycentricSubdivision K) (barycentricSubdivision L) x)
      (by rw [(barycentricSubdivision_isSubdivision L).space_eq]
          exact subcomplexBarycentricProjection_mem_of_mass_pos hL x.2 hx), mul_one]
  by_cases ht0 : (t : ℝ) = 0
  · rw [ht0]
    simpa only [sub_zero, one_mul, add_zero] using
      (show 0 < subcomplexBarycentricMass (barycentricSubdivision K)
        (barycentricSubdivision L) x from hx)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ht (le_of_lt hx)) (lt_of_le_of_ne t.2.1 (Ne.symm
      ht0))

open Classical in
noncomputable def subcomplexOpenNeighborhoodInclusion
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) : C(L.space, subcomplexOpenNeighborhood K L) where
  toFun x := ⟨⟨x, space_mono_of_faces_subset hL x.2⟩,
    mem_subcomplexOpenNeighborhood hL _ x.2⟩
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

open Classical in
theorem continuous_subcomplexBarycentricProjection_openNeighborhood
    [FiniteDimensional ℝ E] (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    Continuous (fun x : subcomplexOpenNeighborhood K L =>
      subcomplexBarycentricProjection (barycentricSubdivision K) (barycentricSubdivision L) x.1) :=
          by
  have hm := continuousOn_subcomplexBarycentricMass
    (barycentricSubdivision K) (barycentricSubdivision L)
  have hv := continuousOn_subcomplexBarycentricMoment
    (barycentricSubdivision K) (barycentricSubdivision L)
  rw [(barycentricSubdivision_isSubdivision K).space_eq] at hm hv
  have hm' : Continuous (fun x : subcomplexOpenNeighborhood K L =>
      subcomplexBarycentricMass (barycentricSubdivision K) (barycentricSubdivision L) x.1) :=
    (continuousOn_iff_continuous_domRestrict.mp hm).comp continuous_subtype_val
  have hv' : Continuous (fun x : subcomplexOpenNeighborhood K L =>
      subcomplexBarycentricMoment (barycentricSubdivision K) (barycentricSubdivision L) x.1) :=
    (continuousOn_iff_continuous_domRestrict.mp hv).comp continuous_subtype_val
  exact (hm'.inv₀ fun x => ne_of_gt x.2).smul hv'

open Classical in
noncomputable def subcomplexOpenNeighborhoodRetraction
    [FiniteDimensional ℝ E] {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) : C(subcomplexOpenNeighborhood K L, L.space) where
  toFun x := ⟨subcomplexBarycentricProjection (barycentricSubdivision K)
    (barycentricSubdivision L) x.1, subcomplexBarycentricProjection_mem_of_mass_pos hL x.1.2 x.2⟩
  continuous_toFun := (continuous_subcomplexBarycentricProjection_openNeighborhood K L).subtype_mk _

open Classical in
noncomputable def subcomplexOpenNeighborhoodHomotopy
    [FiniteDimensional ℝ E] {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) :
    ContinuousMap.Homotopy (ContinuousMap.id (subcomplexOpenNeighborhood K L))
      ((subcomplexOpenNeighborhoodInclusion hL).comp (subcomplexOpenNeighborhoodRetraction hL))
          where
  toFun z := ⟨⟨subcomplexBarycentricHomotopy (barycentricSubdivision K)
    (barycentricSubdivision L) z.1 z.2.1,
    (subcomplexBarycentricHomotopy_mem_openNeighborhood hL z.2.2 z.1).choose⟩,
    (subcomplexBarycentricHomotopy_mem_openNeighborhood hL z.2.2 z.1).choose_spec⟩
  continuous_toFun := by
    have ht : Continuous (fun z : I × subcomplexOpenNeighborhood K L => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun z : I × subcomplexOpenNeighborhood K L => (z.2.1 : E)) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have hp : Continuous (fun z : I × subcomplexOpenNeighborhood K L =>
        subcomplexBarycentricProjection (barycentricSubdivision K) (barycentricSubdivision L) z.2.1)
            :=
      (continuous_subcomplexBarycentricProjection_openNeighborhood K L).comp continuous_snd
    exact (((continuous_const.sub ht).smul hx |>.add (ht.smul hp)).subtype_mk _).subtype_mk _
  map_zero_left x := by
    apply Subtype.ext
    apply Subtype.ext
    simp [subcomplexBarycentricHomotopy]
  map_one_left x := by
    apply Subtype.ext
    apply Subtype.ext
    simp [subcomplexBarycentricHomotopy, subcomplexOpenNeighborhoodRetraction,
      subcomplexOpenNeighborhoodInclusion]

theorem subcomplexOpenNeighborhoodRetraction_comp_inclusion
    [FiniteDimensional ℝ E] {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) :
    (subcomplexOpenNeighborhoodRetraction hL).comp (subcomplexOpenNeighborhoodInclusion hL) =
      ContinuousMap.id L.space := by
  ext x
  exact subcomplexBarycentricProjection_eq_self_on_subcomplex hL x.2

theorem subcomplexOpenNeighborhoodHomotopy_fixed_on
    [FiniteDimensional ℝ E] {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) (t : I) (x : L.space) :
    subcomplexOpenNeighborhoodHomotopy hL (t, subcomplexOpenNeighborhoodInclusion hL x) =
      subcomplexOpenNeighborhoodInclusion hL x := by
  classical
  apply Subtype.ext
  apply Subtype.ext
  change (1 - (t : ℝ)) • (x : E) + (t : ℝ) •
    subcomplexBarycentricProjection (barycentricSubdivision K) (barycentricSubdivision L) x = x
  rw [subcomplexBarycentricProjection_eq_self_on_subcomplex hL x.2,
    ← add_smul, sub_add_cancel, one_smul]

noncomputable def subcomplexOpenNeighborhoodHomotopyEquiv
    [FiniteDimensional ℝ E] {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) :
    ContinuousMap.HomotopyEquiv (subcomplexOpenNeighborhood K L) L.space where
  toFun := subcomplexOpenNeighborhoodRetraction hL
  invFun := subcomplexOpenNeighborhoodInclusion hL
  left_inv := ⟨(subcomplexOpenNeighborhoodHomotopy hL).symm⟩
  right_inv := by
    rw [subcomplexOpenNeighborhoodRetraction_comp_inclusion hL]

noncomputable def subcomplexOpenNeighborhoodStrongDeformationRetract
    [FiniteDimensional ℝ E] {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) :
    DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract
      {x : subcomplexOpenNeighborhood K L | (x.1 : E) ∈ L.space} where
  retraction := {
    toFun x := ⟨subcomplexOpenNeighborhoodInclusion hL (subcomplexOpenNeighborhoodRetraction hL x),
      (subcomplexOpenNeighborhoodRetraction hL x).2⟩
    continuous_toFun := ((subcomplexOpenNeighborhoodInclusion hL).continuous.comp
      (subcomplexOpenNeighborhoodRetraction hL).continuous).subtype_mk _
  }
  homotopy := {
    toHomotopy := subcomplexOpenNeighborhoodHomotopy hL
    prop' := by
      classical
      intro t x hx
      apply Subtype.ext
      apply Subtype.ext
      change (1 - (t : ℝ)) • (x.1 : E) + (t : ℝ) •
        subcomplexBarycentricProjection (barycentricSubdivision K) (barycentricSubdivision L) x.1 =
            x.1
      rw [subcomplexBarycentricProjection_eq_self_on_subcomplex hL hx,
        ← add_smul, sub_add_cancel, one_smul]
  }

theorem subcomplexOpenNeighborhood_mono
    {K L M : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hLM : L.faces ⊆ M.faces) :
    subcomplexOpenNeighborhood K L ⊆ subcomplexOpenNeighborhood K M := by
  classical
  intro x hx
  have hxK : (x : E) ∈ (barycentricSubdivision K).space := by
    rw [(barycentricSubdivision_isSubdivision K).space_eq]
    exact x.2
  obtain ⟨e, he, hxe⟩ := (barycentricSubdivision K).mem_space_iff.mp hxK
  obtain ⟨v, hv, hvL, hvpos⟩ := (subcomplexBarycentricMass_pos_iff _ _ he hxe).mp hx
  exact (subcomplexBarycentricMass_pos_iff _ _ he hxe).mpr
    ⟨v, hv, barycentricSubdivision_faces_subset hLM hvL, hvpos⟩

theorem subcomplexOpenNeighborhood_inter
    {K L M : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces) :
    subcomplexOpenNeighborhood K (intersectionComplex L M) =
      subcomplexOpenNeighborhood K L ∩ subcomplexOpenNeighborhood K M := by
  classical
  apply Set.Subset.antisymm
  · exact fun _ hx => ⟨subcomplexOpenNeighborhood_mono
      (L := intersectionComplex L M) (M := L) (fun _ hs => hs.1) hx,
      subcomplexOpenNeighborhood_mono
        (L := intersectionComplex L M) (M := M) (fun _ hs => hs.2) hx⟩
  · rintro x ⟨hxL, hxM⟩
    have hxK : (x : E) ∈ (barycentricSubdivision K).space := by
      rw [(barycentricSubdivision_isSubdivision K).space_eq]
      exact x.2
    obtain ⟨e, he, hxe⟩ := (barycentricSubdivision K).mem_space_iff.mp hxK
    obtain ⟨v, hv, hvL, hvpos⟩ := (subcomplexBarycentricMass_pos_iff _ _ he hxe).mp hxL
    obtain ⟨w, hw, hwM, hwpos⟩ := (subcomplexBarycentricMass_pos_iff _ _ he hxe).mp hxM
    obtain ⟨d, hd, hdne, hde⟩ := he
    have he : e ∈ (barycentricSubdivision K).faces := ⟨d, hd, hdne, hde⟩
    obtain ⟨s, hs, hsv⟩ := Finset.mem_image.mp (hde ▸ hv)
    obtain ⟨t, ht, htw⟩ := Finset.mem_image.mp (hde ▸ hw)
    have hsL : s ∈ L.faces := by
      obtain ⟨s', hs', hs'v⟩ := exists_eq_centroid_of_singleton_mem_barycentricSubdivision L hvL
      have hss' := injOn_faces_of_mem_openSimplex K (centroid_mem_openSimplex_of_mem_faces K)
        (hd.mem_faces hs) (hL hs') (hsv.trans hs'v.symm)
      exact hss' ▸ hs'
    have htM : t ∈ M.faces := by
      obtain ⟨t', ht', ht'w⟩ := exists_eq_centroid_of_singleton_mem_barycentricSubdivision M hwM
      have htt' := injOn_faces_of_mem_openSimplex K (centroid_mem_openSimplex_of_mem_faces K)
        (hd.mem_faces ht) (hM ht') (htw.trans ht'w.symm)
      exact htt' ▸ ht'
    apply (subcomplexBarycentricMass_pos_iff _ _ he hxe).mpr
    rcases hd.subset_or_subset hs ht with hst | hts
    · refine ⟨v, hv, ?_, hvpos⟩
      rw [← hsv]
      exact singleton_centroid_mem_barycentricSubdivision (intersectionComplex L M)
        ⟨hsL, M.down_closed htM hst (L.nonempty_of_mem_faces hsL)⟩
    · refine ⟨w, hw, ?_, hwpos⟩
      rw [← htw]
      exact singleton_centroid_mem_barycentricSubdivision (intersectionComplex L M)
        ⟨L.down_closed hsL hts (M.nonempty_of_mem_faces htM), htM⟩

theorem subcomplexOpenNeighborhood_union
    {K L M : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces)
    (hcover : K.faces ⊆ L.faces ∪ M.faces) :
    subcomplexOpenNeighborhood K L ∪ subcomplexOpenNeighborhood K M = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨e, he, hxe⟩ := K.mem_space_iff.mp x.2
  rcases hcover he with heL | heM
  · exact Or.inl (mem_subcomplexOpenNeighborhood hL x (L.convexHull_subset_space heL hxe))
  · exact Or.inr (mem_subcomplexOpenNeighborhood hM x (M.convexHull_subset_space heM hxe))

noncomputable def subcomplexOpenNeighborhoodInterInclusion
    {K L M : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces) :
    C((intersectionComplex L M).space,
      (subcomplexOpenNeighborhood K L ∩ subcomplexOpenNeighborhood K M : Set K.space)) where
  toFun x := ⟨⟨x, space_mono_of_faces_subset
    (L := intersectionComplex L M) (fun _ hs => hL hs.1) x.2⟩,
    mem_subcomplexOpenNeighborhood hL _ (space_mono_of_faces_subset
      (K := L) (L := intersectionComplex L M) (fun _ hs => hs.1) x.2),
    mem_subcomplexOpenNeighborhood hM _ (space_mono_of_faces_subset
      (K := M) (L := intersectionComplex L M) (fun _ hs => hs.2) x.2)⟩
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

noncomputable def subcomplexOpenNeighborhoodInterHomotopyEquiv
    [FiniteDimensional ℝ E] {K L M : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces) :
    ContinuousMap.HomotopyEquiv
      (subcomplexOpenNeighborhood K L ∩ subcomplexOpenNeighborhood K M : Set K.space)
      (intersectionComplex L M).space :=
  (Homeomorph.setCongr (subcomplexOpenNeighborhood_inter hL hM).symm).toHomotopyEquiv.trans
    (subcomplexOpenNeighborhoodHomotopyEquiv
      (K := K) (L := intersectionComplex L M) (fun _ hs => hL hs.1))

theorem subcomplexOpenNeighborhoodInterHomotopyEquiv_invFun
    [FiniteDimensional ℝ E] {K L M : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces) :
    (subcomplexOpenNeighborhoodInterHomotopyEquiv hL hM).invFun =
      subcomplexOpenNeighborhoodInterInclusion hL hM := by
  ext x
  rfl

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SubcomplexNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MayerVietorisSubcomplex.lean ======
section


open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K L M : Geometry.SimplicialComplex ℝ E} [Finite K.faces]

theorem isIso_subcomplexOpenNeighborhoodInclusion_map
    {k : Type} [Ring k] (R : ModuleCat k) (hL : L.faces ⊆ K.faces) (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat k) n).obj R).map
      (TopCat.ofHom (subcomplexOpenNeighborhoodInclusion hL))) :=
  Homology.isIso_singularHomologyMap_of_homotopyEquiv R
    (X := TopCat.of L.space) (Y := TopCat.of (subcomplexOpenNeighborhood K L))
    (subcomplexOpenNeighborhoodHomotopyEquiv hL).symm n

theorem isIso_subcomplexOpenNeighborhoodInterInclusion_map
    {k : Type} [Ring k] (R : ModuleCat k)
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces) (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat k) n).obj R).map
      (TopCat.ofHom (subcomplexOpenNeighborhoodInterInclusion hL hM))) := by
  rw [← subcomplexOpenNeighborhoodInterHomotopyEquiv_invFun hL hM]
  exact Homology.isIso_singularHomologyMap_of_homotopyEquiv R
    (X := TopCat.of (intersectionComplex L M).space)
    (Y := TopCat.of (subcomplexOpenNeighborhood K L ∩ subcomplexOpenNeighborhood K M : Set K.space))
    (subcomplexOpenNeighborhoodInterHomotopyEquiv hL hM).symm n

theorem exists_mem_inter_of_map_eq_zero {k : Type} [Ring k] (R : ModuleCat k)
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces)
    (hcover : K.faces ⊆ L.faces ∪ M.faces) (n : ℕ)
    (z : (((singularHomologyFunctor (ModuleCat k) n).obj R).obj (TopCat.of L.space)))
    (hz : (((singularHomologyFunctor (ModuleCat k) n).obj R).map
      (TopCat.ofHom (subcomplexInclusion hL))) z = 0) :
    ∃ y : (((singularHomologyFunctor (ModuleCat k) n).obj R).obj
        (TopCat.of (intersectionComplex L M).space)),
      (((singularHomologyFunctor (ModuleCat k) n).obj R).map
        (TopCat.ofHom (subcomplexInclusion (K := L) (L := intersectionComplex L M)
          (fun _ hs => hs.1)))) y = z ∧
      (((singularHomologyFunctor (ModuleCat k) n).obj R).map
        (TopCat.ofHom (subcomplexInclusion (K := M) (L := intersectionComplex L M)
          (fun _ hs => hs.2)))) y = 0 := by
  let H := (singularHomologyFunctor (ModuleCat k) n).obj R
  let U := subcomplexOpenNeighborhood K L
  let V := subcomplexOpenNeighborhood K M
  let A := intersectionComplex L M
  let jL : TopCat.of L.space ⟶ TopCat.of U := TopCat.ofHom (subcomplexOpenNeighborhoodInclusion hL)
  let jM : TopCat.of M.space ⟶ TopCat.of V := TopCat.ofHom (subcomplexOpenNeighborhoodInclusion hM)
  let jA : TopCat.of A.space ⟶ TopCat.of (U ∩ V : Set K.space) :=
    TopCat.ofHom (subcomplexOpenNeighborhoodInterInclusion hL hM)
  let iL : TopCat.of U ⟶ TopCat.of K.space := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let iIL := Homology.subspaceInclusion (TopCat.of K.space)
    (show U ∩ V ⊆ U from Set.inter_subset_left)
  let iIM := Homology.subspaceInclusion (TopCat.of K.space)
    (show U ∩ V ⊆ V from Set.inter_subset_right)
  let iAL := TopCat.ofHom (subcomplexInclusion (K := L) (L := A) (fun _ hs => hs.1))
  let iAM := TopCat.ofHom (subcomplexInclusion (K := M) (L := A) (fun _ hs => hs.2))
  let _ : IsIso (H.map jL) := isIso_subcomplexOpenNeighborhoodInclusion_map R hL n
  let _ : IsIso (H.map jM) := isIso_subcomplexOpenNeighborhoodInclusion_map R hM n
  let _ : IsIso (H.map jA) := isIso_subcomplexOpenNeighborhoodInterInclusion_map R hL hM n
  have hLK : jL ≫ iL = TopCat.ofHom (subcomplexInclusion hL) := by
    ext x
    rfl
  have hAL : iAL ≫ jL = jA ≫ iIL := by
    ext x
    rfl
  have hAM : iAM ≫ jM = jA ≫ iIM := by
    ext x
    rfl
  have hzU : H.map iL (H.map jL z) = 0 := by
    change (H.map jL ≫ H.map iL) z = 0
    rw [← H.map_comp, hLK]
    exact hz
  obtain ⟨v, hvL, hvM⟩ := Homology.exists_intersection_preimage_of_inclusion_map_eq_zero
    (TopCat.of K.space) U V R (isOpen_subcomplexOpenNeighborhood K L)
      (isOpen_subcomplexOpenNeighborhood K M) (subcomplexOpenNeighborhood_union hL hM hcover)
      n (H.map jL z) hzU
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective (H.map jA)).mp inferInstance v
  refine ⟨y, ?_, ?_⟩
  · apply (ModuleCat.mono_iff_injective (H.map jL)).mp inferInstance
    change (H.map iAL ≫ H.map jL) y = H.map jL z
    rw [← H.map_comp, hAL, H.map_comp]
    change H.map iIL (H.map jA y) = H.map jL z
    rw [hy]
    exact hvL
  · apply (ModuleCat.mono_iff_injective (H.map jM)).mp inferInstance
    rw [map_zero]
    change (H.map iAM ≫ H.map jM) y = 0
    rw [← H.map_comp, hAM, H.map_comp]
    change H.map iIM (H.map jA y) = 0
    rw [hy]
    exact hvM

theorem finiteHomologyType_subcomplexOpenNeighborhood (k : Type) [Field k]
    (hL : L.faces ⊆ K.faces) :
    Homology.finiteHomologyType k (TopCat.of (subcomplexOpenNeighborhood K L)) := by
  let _ : Finite L.faces := ((Set.toFinite K.faces).subset hL).to_subtype
  exact (Homology.finiteHomologyType_iff_of_homotopyEquiv k
    (X := TopCat.of (subcomplexOpenNeighborhood K L)) (Y := TopCat.of L.space)
    (subcomplexOpenNeighborhoodHomotopyEquiv hL)).mpr
    (SimplicialComplex.finiteHomologyType_geometricSpace L k)

theorem finiteHomologyType_subcomplexOpenNeighborhood_inter (k : Type) [Field k]
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces) :
    Homology.finiteHomologyType k
      (TopCat.of (subcomplexOpenNeighborhood K L ∩ subcomplexOpenNeighborhood K M : Set K.space)) :=
          by
  let _ : Finite L.faces := ((Set.toFinite K.faces).subset hL).to_subtype
  exact (Homology.finiteHomologyType_iff_of_homotopyEquiv k
    (X := TopCat.of (subcomplexOpenNeighborhood K L ∩ subcomplexOpenNeighborhood K M : Set K.space))
    (Y := TopCat.of (intersectionComplex L M).space)
    (subcomplexOpenNeighborhoodInterHomotopyEquiv hL hM)).mpr
    (SimplicialComplex.finiteHomologyType_geometricSpace (intersectionComplex L M) k)

theorem bettiNumber_union_le (k : Type) [Field k]
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces)
    (hcover : K.faces ⊆ L.faces ∪ M.faces) (n : ℕ) :
    Homology.bettiNumber k (TopCat.of K.space) (n + 1) ≤
      Homology.bettiNumber k (TopCat.of L.space) (n + 1) +
      Homology.bettiNumber k (TopCat.of M.space) (n + 1) +
      Homology.bettiNumber k (TopCat.of (intersectionComplex L M).space) n := by
  have h := Homology.bettiNumber_union_le k (TopCat.of K.space)
    (subcomplexOpenNeighborhood K L) (subcomplexOpenNeighborhood K M)
    (isOpen_subcomplexOpenNeighborhood K L) (isOpen_subcomplexOpenNeighborhood K M)
    (subcomplexOpenNeighborhood_union hL hM hcover)
    (finiteHomologyType_subcomplexOpenNeighborhood k hL)
    (finiteHomologyType_subcomplexOpenNeighborhood k hM)
    (finiteHomologyType_subcomplexOpenNeighborhood_inter k hL hM) n
  rw [Homology.bettiNumber_eq_of_homotopyEquiv k
      (X := TopCat.of (subcomplexOpenNeighborhood K L)) (Y := TopCat.of L.space)
      (subcomplexOpenNeighborhoodHomotopyEquiv hL),
    Homology.bettiNumber_eq_of_homotopyEquiv k
      (X := TopCat.of (subcomplexOpenNeighborhood K M)) (Y := TopCat.of M.space)
      (subcomplexOpenNeighborhoodHomotopyEquiv hM),
    Homology.bettiNumber_eq_of_homotopyEquiv k
      (X := TopCat.of (subcomplexOpenNeighborhood K L ∩ subcomplexOpenNeighborhood K M : Set
          K.space))
      (Y := TopCat.of (intersectionComplex L M).space)
      (subcomplexOpenNeighborhoodInterHomotopyEquiv hL hM)] at h
  exact h

theorem bettiOne_union_le (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces)
    (hcover : K.faces ⊆ L.faces ∪ M.faces) :
    Homology.bettiOne K.space ≤ Homology.bettiOne L.space + Homology.bettiOne M.space +
      Homology.bettiNumber ℚ (TopCat.of (intersectionComplex L M).space) 0 :=
  bettiNumber_union_le ℚ hL hM hcover 0

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MayerVietorisSubcomplex.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MayerVietorisSubcomplexDifference.lean ======
section


open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K L M : Geometry.SimplicialComplex ℝ E} [Finite K.faces]

theorem exists_mem_inter_of_maps_eq {k : Type} [Ring k] (R : ModuleCat k)
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces)
    (hcover : K.faces ⊆ L.faces ∪ M.faces) (n : ℕ)
    (z : (((singularHomologyFunctor (ModuleCat k) n).obj R).obj (TopCat.of L.space)))
    (w : (((singularHomologyFunctor (ModuleCat k) n).obj R).obj (TopCat.of M.space)))
    (hzw : (((singularHomologyFunctor (ModuleCat k) n).obj R).map
      (TopCat.ofHom (subcomplexInclusion hL))) z =
      (((singularHomologyFunctor (ModuleCat k) n).obj R).map
        (TopCat.ofHom (subcomplexInclusion hM))) w) :
    ∃ y : (((singularHomologyFunctor (ModuleCat k) n).obj R).obj
        (TopCat.of (intersectionComplex L M).space)),
      (((singularHomologyFunctor (ModuleCat k) n).obj R).map
        (TopCat.ofHom (subcomplexInclusion (K := L) (L := intersectionComplex L M)
          (fun _ hs => hs.1)))) y = z ∧
      (((singularHomologyFunctor (ModuleCat k) n).obj R).map
        (TopCat.ofHom (subcomplexInclusion (K := M) (L := intersectionComplex L M)
          (fun _ hs => hs.2)))) y = w := by
  let H := (singularHomologyFunctor (ModuleCat k) n).obj R
  let U := subcomplexOpenNeighborhood K L
  let V := subcomplexOpenNeighborhood K M
  let A := intersectionComplex L M
  let jL : TopCat.of L.space ⟶ TopCat.of U :=
    TopCat.ofHom (subcomplexOpenNeighborhoodInclusion hL)
  let jM : TopCat.of M.space ⟶ TopCat.of V :=
    TopCat.ofHom (subcomplexOpenNeighborhoodInclusion hM)
  let jA : TopCat.of A.space ⟶ TopCat.of (U ∩ V : Set K.space) :=
    TopCat.ofHom (subcomplexOpenNeighborhoodInterInclusion hL hM)
  let iL : TopCat.of U ⟶ TopCat.of K.space :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let iM : TopCat.of V ⟶ TopCat.of K.space :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let iIL := Homology.subspaceInclusion (TopCat.of K.space)
    (show U ∩ V ⊆ U from Set.inter_subset_left)
  let iIM := Homology.subspaceInclusion (TopCat.of K.space)
    (show U ∩ V ⊆ V from Set.inter_subset_right)
  let iAL := TopCat.ofHom (subcomplexInclusion (K := L) (L := A) (fun _ hs => hs.1))
  let iAM := TopCat.ofHom (subcomplexInclusion (K := M) (L := A) (fun _ hs => hs.2))
  let _ : IsIso (H.map jL) := isIso_subcomplexOpenNeighborhoodInclusion_map R hL n
  let _ : IsIso (H.map jM) := isIso_subcomplexOpenNeighborhoodInclusion_map R hM n
  let _ : IsIso (H.map jA) :=
    isIso_subcomplexOpenNeighborhoodInterInclusion_map R hL hM n
  have hLK : jL ≫ iL = TopCat.ofHom (subcomplexInclusion hL) := by
    ext x
    rfl
  have hMK : jM ≫ iM = TopCat.ofHom (subcomplexInclusion hM) := by
    ext x
    rfl
  have hAL : iAL ≫ jL = jA ≫ iIL := by
    ext x
    rfl
  have hAM : iAM ≫ jM = jA ≫ iIM := by
    ext x
    rfl
  have hzwUV : H.map iL (H.map jL z) = H.map iM (H.map jM w) := by
    change (H.map jL ≫ H.map iL) z = (H.map jM ≫ H.map iM) w
    rw [← H.map_comp, ← H.map_comp, hLK, hMK]
    exact hzw
  obtain ⟨v, hvL, hvM⟩ := Homology.exists_intersection_preimage_of_inclusion_maps_eq
    (TopCat.of K.space) U V R (isOpen_subcomplexOpenNeighborhood K L)
      (isOpen_subcomplexOpenNeighborhood K M) (subcomplexOpenNeighborhood_union hL hM hcover)
      n (H.map jL z) (H.map jM w) hzwUV
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective (H.map jA)).mp inferInstance v
  refine ⟨y, ?_, ?_⟩
  · apply (ModuleCat.mono_iff_injective (H.map jL)).mp inferInstance
    change (H.map iAL ≫ H.map jL) y = H.map jL z
    rw [← H.map_comp, hAL, H.map_comp]
    change H.map iIL (H.map jA y) = H.map jL z
    rw [hy]
    exact hvL
  · apply (ModuleCat.mono_iff_injective (H.map jM)).mp inferInstance
    change (H.map iAM ≫ H.map jM) y = H.map jM w
    rw [← H.map_comp, hAM, H.map_comp]
    change H.map iIM (H.map jA y) = H.map jM w
    rw [hy]
    exact hvM

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MayerVietorisSubcomplexDifference.lean ======
