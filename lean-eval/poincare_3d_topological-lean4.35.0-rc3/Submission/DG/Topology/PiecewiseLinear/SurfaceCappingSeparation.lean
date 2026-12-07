-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ClosedBall/AnnulusImage.lean, DifferentialGeometry/Topology/Connected/BoundaryReplacement.lean, DifferentialGeometry/Topology/PiecewiseLinear/SphericalShell.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCappingSeparation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.UnitInterval
import Submission.DG.Topology.ClosedBall.AnnulusHomeomorph
import Submission.DG.Topology.OpenEmbeddingFrontier
import Submission.DG.Topology.PiecewiseLinear.SeparatingSurface
import Submission.DG.Topology.FundamentalGroup.Sphere
import Submission.DG.Topology.Homotopy.ConvexProduct
import Submission.DG.Topology.PiecewiseLinear.MoiseChain
import Submission.DG.Topology.PiecewiseLinear.SurfaceComplement
import Submission.DG.Topology.PiecewiseLinear.BallRegularClosed

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ClosedBall/AnnulusImage.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem interior_range_sphere_prod_unitInterval
    (g : sphere (0 : E) 1 × unitInterval → E)
    (hg : Continuous g) (hinj : Function.Injective g) :
    interior (range g) = g '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1} := by
  let e : (sphere (0 : E) 1 × unitInterval) ≃ₜ {x : E | ‖x‖ ∈ Icc (1 : ℝ) 2} :=
    ((Homeomorph.refl _).prodCongr (iccHomeoI (1 : ℝ) 2 (by norm_num)).symm).trans
      (sphereProdIccHomeomorphAnnulus 1 2 (by norm_num))
  have hnorm (p : sphere (0 : E) 1 × unitInterval) : ‖(e p : E)‖ = (p.2 : ℝ) + 1 := by
    change ‖(((iccHomeoI (1 : ℝ) 2 (by norm_num)).symm p.2 : ℝ)) • (p.1 : E)‖ = _
    rw [iccHomeoI_symm_apply_coe]
    have hpos : 0 < (p.2 : ℝ) + 1 := by linarith [p.2.property.1]
    simp only [one_mul, norm_smul, Real.norm_eq_abs,
      show (2 : ℝ) - 1 = 1 from by norm_num,
      abs_of_pos hpos, mem_sphere_zero_iff_norm.mp p.1.property, mul_one]
  have hrange : range (g ∘ e.symm) = range g := by
    rw [range_comp, e.symm.surjective.range_eq, image_univ]
  have h := interior_range_eq_image_preimage_interior (isCompact_norm_band (E := E) 1 2)
    (g ∘ e.symm) (hg.comp e.symm.continuous) (hinj.comp e.symm.injective)
  rw [hrange, interior_norm_band (by norm_num) (by norm_num)] at h
  rw [h]
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    refine ⟨e.symm x, ?_, rfl⟩
    have heq := hnorm (e.symm x)
    rw [e.apply_symm_apply] at heq
    change (1 : ℝ) < ‖(x : E)‖ ∧ ‖(x : E)‖ < 2 at hx
    change 0 < ((e.symm x).2 : ℝ) ∧ ((e.symm x).2 : ℝ) < 1
    constructor <;> linarith [hx.1, hx.2]
  · rintro y ⟨p, hp, rfl⟩
    refine ⟨e p, ?_, by simp⟩
    change (1 : ℝ) < ‖(e p : E)‖ ∧ ‖(e p : E)‖ < 2
    rw [hnorm]
    constructor <;> linarith [hp.1, hp.2]

theorem frontier_range_sphere_prod_unitInterval
    (g : sphere (0 : E) 1 × unitInterval → E)
    (hg : Continuous g) (hinj : Function.Injective g) :
    frontier (range g) =
      g '' {p | (p.2 : ℝ) = 0} ∪ g '' {p | (p.2 : ℝ) = 1} := by
  have heq : (univ : Set (sphere (0 : E) 1 × unitInterval)) \
      {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1} =
      {p | (p.2 : ℝ) = 0} ∪ {p | (p.2 : ℝ) = 1} := by
    ext p
    simp only [mem_sdiff, mem_univ, true_and, mem_ofPred_eq, mem_Ioo, mem_union]
    constructor
    · intro h
      rcases le_or_gt (p.2 : ℝ) 0 with h₀ | h₀
      · exact Or.inl (le_antisymm h₀ p.2.property.1)
      · exact Or.inr (le_antisymm p.2.property.2 (not_lt.mp (fun h₁ => h ⟨h₀, h₁⟩)))
    · rintro (h | h) <;> simp [h]
  rw [(isCompact_range hg).isClosed.frontier_eq,
    interior_range_sphere_prod_unitInterval g hg hinj,
    ← image_univ, ← image_sdiff hinj, heq, image_union]

noncomputable def sphereProdIooHomeomorphInteriorRange
    (g : sphere (0 : E) 1 × unitInterval → E)
    (hg : Continuous g) (hinj : Function.Injective g) :
    (sphere (0 : E) 1 × Ioo (0 : ℝ) 1) ≃ₜ interior (range g) := by
  let j : (sphere (0 : E) 1 × Ioo (0 : ℝ) 1) → sphere (0 : E) 1 × unitInterval :=
    Prod.map id (Set.inclusion Ioo_subset_Icc_self)
  have hj : _root_.Topology.IsEmbedding j :=
    _root_.Topology.IsEmbedding.id.prodMap (_root_.Topology.IsEmbedding.inclusion _)
  have hemb : _root_.Topology.IsEmbedding g := (hg.isClosedEmbedding hinj).isEmbedding
  have hrange : range (g ∘ j) = interior (range g) := by
    rw [interior_range_sphere_prod_unitInterval g hg hinj]
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨j p, p.2.property, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨(p.2 : ℝ), hp⟩), rfl⟩
  exact (hemb.comp hj).toHomeomorph.trans (Homeomorph.setCongr hrange)

@[simp]
theorem sphereProdIooHomeomorphInteriorRange_apply_coe
    (g : sphere (0 : E) 1 × unitInterval → E)
    (hg : Continuous g) (hinj : Function.Injective g)
    (p : sphere (0 : E) 1 × Ioo (0 : ℝ) 1) :
    (sphereProdIooHomeomorphInteriorRange g hg hinj p : E) =
      g (p.1, ⟨(p.2 : ℝ), Ioo_subset_Icc_self p.2.property⟩) := rfl

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/ClosedBall/AnnulusImage.lean ======

-- ====== begin DifferentialGeometry/Topology/Connected/BoundaryReplacement.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X]

theorem frontier_sdiff_subset_of_local_separation {S C N U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hdis : Disjoint U V) (hcover : U ∪ V = Sᶜ)
    (hSV : S ∩ N ⊆ closure V) (hN : closure (interior N) = N)
    (hNU : interior N ⊆ U) (hC : IsClosed C) (hout : S \ N ⊆ C)
    (hfront : frontier N ⊆ S ∪ C)
    (hlocal : ∀ x ∈ S ∩ N, ∀ W ∈ 𝓝 x, ∃ O ∈ 𝓝 x, O ⊆ W ∧
      ∃ A B : Set X, IsPreconnected A ∧ IsPreconnected B ∧ A ∪ B = O \ S) :
    frontier (U \ N) ⊆ C := by
  have hNclosed : IsClosed N := hN ▸ isClosed_closure
  have hWopen : IsOpen (U \ N) := hU.sdiff hNclosed
  have hUS : U ⊆ Sᶜ := subset_union_left.trans hcover.subset
  have hVS : V ⊆ Sᶜ := subset_union_right.trans hcover.subset
  have hUV : closure U ⊆ Vᶜ :=
    closure_minimal (disjoint_left.mp hdis) hV.isClosed_compl
  have hWN : closure (U \ N) ⊆ (interior N)ᶜ :=
    closure_minimal (fun _ hx hy => hx.2 (interior_subset hy))
      isOpen_interior.isClosed_compl
  intro x hx
  by_contra hxC
  have hxcl : x ∈ closure (U \ N) := hx.1
  have hxUcl : x ∈ closure U := closure_mono sdiff_subset hxcl
  have hxnot : x ∉ U \ N := by simpa only [hWopen.interior_eq] using hx.2
  by_cases hxN : x ∈ N
  · have hxS : x ∈ S := (hfront ⟨subset_closure hxN, hWN hxcl⟩).resolve_right hxC
    obtain ⟨O, hO, hOC, A, B, hA, hB, hAB⟩ :=
      hlocal x ⟨hxS, hxN⟩ Cᶜ (hC.isOpen_compl.mem_nhds hxC)
    obtain ⟨u, huO, huN⟩ :=
      (mem_closure_iff_nhds.mp (hN.symm ▸ hxN)) O hO
    obtain ⟨v, hvO, hvV⟩ := (mem_closure_iff_nhds.mp (hSV ⟨hxS, hxN⟩)) O hO
    have huU : u ∈ U := hNU huN
    have huAB : u ∈ A ∪ B := hAB.symm.subset ⟨huO, hUS huU⟩
    have finish (A B : Set X) (hA : IsPreconnected A) (hB : IsPreconnected B)
        (hAB : A ∪ B = O \ S) (huA : u ∈ A) : False := by
      have hAS : A ⊆ O \ S := subset_union_left.trans hAB.subset
      have hBS : B ⊆ O \ S := subset_union_right.trans hAB.subset
      have hAU : A ⊆ U := hA.subset_left_of_subset_union hU hV hdis
        (fun y hy => hcover.symm.subset (hAS hy).2) ⟨u, huA, huU⟩
      have hvB : v ∈ B := (hAB.symm.subset ⟨hvO, hVS hvV⟩).resolve_left
        (fun hvA => disjoint_left.mp hdis (hAU hvA) hvV)
      have hBV : B ⊆ V := hB.subset_left_of_subset_union hV hU hdis.symm
        (fun y hy => by simpa only [union_comm] using hcover.symm.subset (hBS hy).2)
        ⟨v, hvB, hvV⟩
      have hAN : A ⊆ interior N := hA.subset_left_of_subset_union isOpen_interior
        hNclosed.isOpen_compl (disjoint_compl_right.mono interior_subset (Subset.refl _))
        (by
          intro y hy
          by_cases hyN : y ∈ N
          · left
            apply (mem_interior_iff_notMem_frontier hyN).2
            intro hyfront
            rcases hfront hyfront with hyS | hyC
            · exact (hAS hy).2 hyS
            · exact hOC (hAS hy).1 hyC
          · exact Or.inr hyN) ⟨u, huA, huN⟩
      obtain ⟨y, hyO, hyU, hyN⟩ := (mem_closure_iff_nhds.mp hxcl) O hO
      rcases hAB.symm.subset ⟨hyO, hUS hyU⟩ with hyA | hyB
      · exact hyN (interior_subset (hAN hyA))
      · exact disjoint_left.mp hdis hyU (hBV hyB)
    rcases huAB with huA | huB
    · exact finish A B hA hB hAB huA
    · exact finish B A hB hA (by simpa only [union_comm] using hAB) huB
  · have hxnotU : x ∉ U := fun hxU => hxnot ⟨hxU, hxN⟩
    have hxS : x ∈ S := by
      by_contra hxS
      rcases hcover.symm.subset hxS with hxU | hxV
      · exact hxnotU hxU
      · exact hUV hxUcl hxV
    exact hxC (hout ⟨hxS, hxN⟩)

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Connected/BoundaryReplacement.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SphericalShell.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [TopologicalSpace E] {X B₀ B₁ : Set E}

private theorem image_shell_slice
    (φ : (SphereTwo × unitInterval) ≃ₜ X) (t : unitInterval) :
    Subtype.val '' (φ '' {p | (p.2 : ℝ) = t}) =
      range (fun s : SphereTwo => (φ (s, t) : E)) := by
  ext x
  constructor
  · rintro ⟨y, ⟨⟨s, u⟩, hu, rfl⟩, rfl⟩
    have hut : u = t := Subtype.ext hu
    subst u
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨φ (s, t), ⟨(s, t), rfl, rfl⟩, rfl⟩

theorem IsSphericalShell.isCompact (h : IsSphericalShell X B₀ B₁) : IsCompact X := by
  obtain ⟨φ, -, -⟩ := h
  let _ : CompactSpace X := φ.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

theorem IsSphericalShell.isConnected (h : IsSphericalShell X B₀ B₁) : IsConnected X := by
  obtain ⟨φ, -, -⟩ := h
  have hrange : range (fun p : SphereTwo × unitInterval => (φ p : E)) = X := by
    rw [← Function.comp_def, range_comp, φ.surjective.range_eq, image_univ, Subtype.range_val]
  rw [← hrange]
  exact isConnected_range (continuous_subtype_val.comp φ.continuous)

theorem IsSphericalShell.isCompact_left (h : IsSphericalShell X B₀ B₁) : IsCompact B₀ := by
  obtain ⟨φ, rfl, -⟩ := h
  rw [show {p : SphereTwo × unitInterval | (p.2 : ℝ) = 0} =
    {p | (p.2 : ℝ) = (0 : unitInterval)} from rfl, image_shell_slice]
  exact isCompact_range (continuous_subtype_val.comp
    (φ.continuous.comp (continuous_id.prodMk continuous_const)))

theorem IsSphericalShell.isCompact_right (h : IsSphericalShell X B₀ B₁) : IsCompact B₁ := by
  obtain ⟨φ, -, rfl⟩ := h
  rw [show {p : SphereTwo × unitInterval | (p.2 : ℝ) = 1} =
    {p | (p.2 : ℝ) = (1 : unitInterval)} from rfl, image_shell_slice]
  exact isCompact_range (continuous_subtype_val.comp
    (φ.continuous.comp (continuous_id.prodMk continuous_const)))

theorem IsSphericalShell.isConnected_left (h : IsSphericalShell X B₀ B₁) :
    IsConnected B₀ := by
  obtain ⟨φ, rfl, -⟩ := h
  rw [show {p : SphereTwo × unitInterval | (p.2 : ℝ) = 0} =
    {p | (p.2 : ℝ) = (0 : unitInterval)} from rfl, image_shell_slice]
  exact isConnected_range (continuous_subtype_val.comp
    (φ.continuous.comp (continuous_id.prodMk continuous_const)))

theorem IsSphericalShell.isConnected_right (h : IsSphericalShell X B₀ B₁) :
    IsConnected B₁ := by
  obtain ⟨φ, -, rfl⟩ := h
  rw [show {p : SphereTwo × unitInterval | (p.2 : ℝ) = 1} =
    {p | (p.2 : ℝ) = (1 : unitInterval)} from rfl, image_shell_slice]
  exact isConnected_range (continuous_subtype_val.comp
    (φ.continuous.comp (continuous_id.prodMk continuous_const)))

theorem IsSphericalShell.left_subset (h : IsSphericalShell X B₀ B₁) : B₀ ⊆ X := by
  obtain ⟨φ, rfl, -⟩ := h
  rintro x ⟨y, -, rfl⟩
  exact y.property

theorem IsSphericalShell.right_subset (h : IsSphericalShell X B₀ B₁) : B₁ ⊆ X := by
  obtain ⟨φ, -, rfl⟩ := h
  rintro x ⟨y, -, rfl⟩
  exact y.property

theorem IsSphericalShell.disjoint (h : IsSphericalShell X B₀ B₁) : Disjoint B₀ B₁ := by
  obtain ⟨φ, rfl, rfl⟩ := h
  apply disjoint_left.mpr
  rintro x ⟨y, ⟨p, hp, rfl⟩, hpx⟩ ⟨z, ⟨q, hq, rfl⟩, hqx⟩
  have hpq : p = q := φ.injective (Subtype.ext (hpx.trans hqx.symm))
  subst q
  have : (0 : ℝ) = 1 := hp.symm.trans hq
  exact zero_ne_one this

theorem IsSphericalShell.frontier_eq
    {X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))} (h : IsSphericalShell X B₀ B₁) :
    frontier X = B₀ ∪ B₁ := by
  obtain ⟨φ, rfl, rfl⟩ := h
  let g : SphereTwo × unitInterval → EuclideanSpace ℝ (Fin 3) :=
    fun p => (φ p : EuclideanSpace ℝ (Fin 3))
  have hrange : range g = X := by
    change range (Subtype.val ∘ φ) = X
    rw [range_comp, φ.surjective.range_eq, image_univ, Subtype.range_val]
  have hi : Function.Injective g := Subtype.val_injective.comp φ.injective
  have hc : Continuous g := continuous_subtype_val.comp φ.continuous
  have hf := frontier_range_sphere_prod_unitInterval g hc hi
  rw [hrange] at hf
  simpa only [← image_comp, g, Function.comp_def] using hf

theorem IsSphericalShell.simplyConnectedSpace_interior
    {X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))} (h : IsSphericalShell X B₀ B₁) :
    SimplyConnectedSpace (interior X) := by
  obtain ⟨φ, -, -⟩ := h
  let g : SphereTwo × unitInterval → EuclideanSpace ℝ (Fin 3) :=
    fun p => (φ p : EuclideanSpace ℝ (Fin 3))
  have hrange : range g = X := by
    change range (Subtype.val ∘ φ) = X
    rw [range_comp, φ.surjective.range_eq, image_univ, Subtype.range_val]
  have hi : Function.Injective g := Subtype.val_injective.comp φ.injective
  have hc : Continuous g := continuous_subtype_val.comp φ.continuous
  let e := (sphereProdIooHomeomorphInteriorRange g hc hi).trans
    (Homeomorph.setCongr (congrArg interior hrange))
  let c : Ioo (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
  exact ContinuousMap.HomotopyEquiv.simplyConnectedSpace (e.symm.toHomotopyEquiv.trans
    (DifferentialGeometry.HomotopyEquiv.productConvex SphereTwo (convex_Ioo 0 1) c))

theorem isSphericalShell_norm_band {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsSphericalShell {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ∈ Icc a b}
      (Metric.sphere 0 a) (Metric.sphere 0 b) := by
  let φ : (SphereTwo × unitInterval) ≃ₜ
      {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ∈ Icc a b} :=
    ((Homeomorph.refl _).prodCongr (iccHomeoI a b hab).symm).trans
      (sphereProdIccHomeomorphAnnulus a b ha)
  refine ⟨φ, ?_, ?_⟩
  · apply Set.ext
    intro x
    constructor
    · intro hx
      have hn : ‖x‖ = a := mem_sphere_zero_iff_norm.mp hx
      let y : {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ∈ Icc a b} :=
        ⟨x, by change a ≤ ‖x‖ ∧ ‖x‖ ≤ b; rw [hn]; exact ⟨le_rfl, hab.le⟩⟩
      refine ⟨y, ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩, rfl⟩
      change ((iccHomeoI a b hab) ((sphereProdIccHomeomorphAnnulus a b ha).symm y).2 : ℝ) = 0
      rw [iccHomeoI_apply_coe, sphereProdIccHomeomorphAnnulus_symm_apply_snd_coe]
      change (‖x‖ - a) / (b - a) = 0
      rw [hn, sub_self, zero_div]
    · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm]
      change ‖((b - a) * (p.2 : ℝ) + a) • (p.1 : EuclideanSpace ℝ (Fin 3))‖ = a
      rw [hp, mul_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
        mem_sphere_zero_iff_norm.mp p.1.property, mul_one]
  · apply Set.ext
    intro x
    constructor
    · intro hx
      have hn : ‖x‖ = b := mem_sphere_zero_iff_norm.mp hx
      let y : {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ∈ Icc a b} :=
        ⟨x, by change a ≤ ‖x‖ ∧ ‖x‖ ≤ b; rw [hn]; exact ⟨hab.le, le_rfl⟩⟩
      refine ⟨y, ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩, rfl⟩
      change ((iccHomeoI a b hab) ((sphereProdIccHomeomorphAnnulus a b ha).symm y).2 : ℝ) = 1
      rw [iccHomeoI_apply_coe, sphereProdIccHomeomorphAnnulus_symm_apply_snd_coe]
      change (‖x‖ - a) / (b - a) = 1
      rw [hn, div_self (sub_pos.mpr hab).ne']
    · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm]
      change ‖((b - a) * (p.2 : ℝ) + a) • (p.1 : EuclideanSpace ℝ (Fin 3))‖ = b
      rw [hp, mul_one, sub_add_cancel, norm_smul, Real.norm_eq_abs,
        abs_of_pos (ha.trans hab), mem_sphere_zero_iff_norm.mp p.1.property, mul_one]

theorem IsSphericalShell.subset_interior_of_separates
    {X B₀ B₁ C : Set (EuclideanSpace ℝ (Fin 3))} (h : IsSphericalShell X B₀ B₁)
    (hC : IsPreconnected C) (hsep : Separates C B₀ B₁) : C ⊆ interior X := by
  apply hsep.subset_interior_of_disjoint_frontier hC h.isConnected.isPreconnected
  · obtain ⟨x, hx⟩ := h.isConnected_left.nonempty
    exact ⟨x, hx, h.left_subset hx⟩
  · obtain ⟨x, hx⟩ := h.isConnected_right.nonempty
    exact ⟨x, hx, h.right_subset hx⟩
  · rw [h.frontier_eq]
    exact disjoint_left.mpr fun x hx hxB => hxB.elim
      (fun hx₀ => hsep.left_subset_compl hx₀ hx)
      (fun hx₁ => hsep.right_subset_compl hx₁ hx)

open Classical in
theorem IsSphericalShell.exists_connected_separating_surface
    {X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))} (h : IsSphericalShell X B₀ B₁) :
    ∃ (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hLfin : L.faces.Finite),
      letI := hLfin.to_subtype
      IsCombinatorialManifold 2 L ∧ IsConnected L.space ∧ IsOrientable 2 L ∧
      IsTwoSided L.space ∧ L.space ⊆ interior X ∧ Separates L.space B₀ B₁ := by
  obtain ⟨L, hfin, hL, hc, ho, ht, -, hsep⟩ :=
    PiecewiseLinear.exists_connected_separating_surface (by simp :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
      h.isCompact_left h.isConnected_left h.isCompact_right.isClosed h.isConnected_right
      h.disjoint isOpen_univ (subset_univ _)
  let _ := hfin.to_subtype
  refine ⟨L, hfin, hL, hc, ho, ht, ?_, hsep⟩
  exact h.subset_interior_of_separates hc.isPreconnected hsep

open Classical in
theorem IsSphericalShell.exists_connected_separating_surface_bettiOne_min
    {X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))} (h : IsSphericalShell X B₀ B₁) :
    ∃ (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hLfin : L.faces.Finite),
      letI := hLfin.to_subtype
      IsCombinatorialManifold 2 L ∧ IsConnected L.space ∧ IsOrientable 2 L ∧
      IsTwoSided L.space ∧ L.space ⊆ interior X ∧ Separates L.space B₀ B₁ ∧
      ∀ (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))), M.faces.Finite →
        IsCombinatorialManifold 2 M → IsConnected M.space → Separates M.space B₀ B₁ →
        Homology.bettiOne L.space ≤ Homology.bettiOne M.space := by
  obtain ⟨L, hfin, hL, hc, ho, ht, -, hsep, hmin⟩ :=
    PiecewiseLinear.exists_connected_separating_surface_bettiOne_min (by simp :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
      h.isCompact_left h.isConnected_left h.isCompact_right.isClosed h.isConnected_right
      h.disjoint isOpen_univ (subset_univ _)
  let _ : Finite L.faces := hfin.to_subtype
  refine ⟨L, hfin, hL, hc, ho, ht, h.subset_interior_of_separates hc.isPreconnected hsep,
    hsep, ?_⟩
  intro M hMfin hM hMc hMsep
  exact hmin M hMfin hM hMc (subset_univ _) hMsep

theorem IsSphericalShell.image_of_isEmbedding {F : Type*} [TopologicalSpace F]
    (h : IsSphericalShell X B₀ B₁) {f : E → F} (hf : _root_.Topology.IsEmbedding f) :
    IsSphericalShell (f '' X) (f '' B₀) (f '' B₁) := by
  obtain ⟨φ, rfl, rfl⟩ := h
  have heq (A : Set (SphereTwo × unitInterval)) :
      f '' (Subtype.val '' (φ '' A)) =
        Subtype.val '' ((φ.trans (hf.homeomorphImage X)) '' A) := by
    ext y
    constructor
    · rintro ⟨x, ⟨x', ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨y', ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
  exact ⟨φ.trans (hf.homeomorphImage X), heq _, heq _⟩

theorem isSphericalShell_dist_band (q : EuclideanSpace ℝ (Fin 3))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsSphericalShell {x : EuclideanSpace ℝ (Fin 3) | dist x q ∈ Icc a b}
      (Metric.sphere q a) (Metric.sphere q b) := by
  let e := Homeomorph.addRight q
  have h := (isSphericalShell_norm_band ha hab).image_of_isEmbedding e.isEmbedding
  have hX : e '' {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ∈ Icc a b} =
      {x | dist x q ∈ Icc a b} := by
    rw [e.image_eq_preimage_symm]
    ext x
    change ‖x - q‖ ∈ Icc a b ↔ dist x q ∈ Icc a b
    rw [dist_eq_norm]
  have hS (r : ℝ) : e '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r =
      Metric.sphere q r := by
    rw [e.image_eq_preimage_symm]
    ext x
    change dist (x - q) 0 = r ↔ dist x q = r
    rw [dist_zero_right, dist_eq_norm]
  rwa [hX, hS a, hS b] at h

theorem exists_isSphericalShell_separating_frontiers
    {B N : Set (EuclideanSpace ℝ (Fin 3))} (hN : IsCompact N)
    (hBN : B ⊆ N) (hB : (interior B).Nonempty) :
    ∃ (q : EuclideanSpace ℝ (Fin 3)) (a b : ℝ), 0 < a ∧ a < b ∧
      let X := {x : EuclideanSpace ℝ (Fin 3) | dist x q ∈ Icc a b}
      IsSphericalShell X (Metric.sphere q a) (Metric.sphere q b) ∧
      Metric.closedBall q a ⊆ interior B ∧ N ⊆ Metric.ball q b ∧
      N \ interior B ⊆ interior X ∧ frontier N ⊆ interior X ∧ frontier B ⊆ interior X ∧
      Separates (frontier N) (Metric.sphere q a) (Metric.sphere q b) ∧
      Separates (frontier B) (Metric.sphere q a) (Metric.sphere q b) := by
  obtain ⟨q, hq⟩ := hB
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hq)
  let a := δ / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have haδ : a < δ := by dsimp [a]; linarith
  have hsmall : Metric.closedBall q a ⊆ interior B :=
    (Metric.closedBall_subset_ball haδ).trans hδsub
  obtain ⟨b, hab, hlarge⟩ := hN.isBounded.subset_ball_lt a q
  let X := {x : EuclideanSpace ℝ (Fin 3) | dist x q ∈ Icc a b}
  have hd : Continuous (fun x : EuclideanSpace ℝ (Fin 3) => dist x q) :=
    continuous_id.dist continuous_const
  have hband : {x : EuclideanSpace ℝ (Fin 3) | a < dist x q ∧ dist x q < b} ⊆
      interior X := interior_maximal (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
        ((isOpen_lt continuous_const hd).inter (isOpen_lt hd continuous_const))
  have hremaining : N \ interior B ⊆ interior X := by
    intro x hx
    exact hband ⟨lt_of_not_ge (fun h => hx.2 (hsmall h)), hlarge hx.1⟩
  have hNfront : frontier N ⊆ interior X := by
    intro x hx
    exact hremaining ⟨hN.isClosed.closure_eq ▸ hx.1,
      fun hxB => hx.2 (interior_mono hBN hxB)⟩
  have hBfront : frontier B ⊆ interior X := by
    intro x hx
    exact hremaining ⟨closure_minimal hBN hN.isClosed hx.1, hx.2⟩
  have hinner : Metric.sphere q a ⊆ interior B :=
    Metric.sphere_subset_closedBall.trans hsmall
  have houter : Metric.sphere q b ⊆ interior Nᶜ := by
    rw [hN.isClosed.isOpen_compl.interior_eq]
    intro x hx hxN
    exact (hlarge hxN).ne hx
  exact ⟨q, a, b, ha, hab, isSphericalShell_dist_band q ha hab, hsmall, hlarge,
    hremaining, hNfront, hBfront, separates_frontier (hinner.trans (interior_mono hBN)) houter,
    separates_frontier hinner (houter.trans (interior_mono (compl_subset_compl.mpr hBN)))⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SphericalShell.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCappingSeparation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifold.separates_of_boundary_replacement
    (S : Geometry.SimplicialComplex ℝ E) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hdim : Module.finrank ℝ E = 3)
    (hconn : IsConnected S.space) {C N H T : Set E} (hsep : Separates S.space H T)
    (hC : IsClosed C) (hN : closure (interior N) = N)
    (hNconn : IsPreconnected (interior N)) (htrace : S.space ∩ N ⊆ frontier N)
    (hout : S.space \ N = C \ N) (hfront : frontier N ⊆ S.space ∪ C)
    (hHN : H ⊆ Nᶜ) (hTN : T ⊆ Nᶜ) : Separates C H T := by
  have hHC : H ⊆ Cᶜ := fun x hx hxC =>
    hsep.left_subset_compl hx (hout.symm.subset ⟨hxC, hHN hx⟩).1
  have hTC : T ⊆ Cᶜ := fun x hx hxC =>
    hsep.right_subset_compl hx (hout.symm.subset ⟨hxC, hTN hx⟩).1
  by_cases hHne : H.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hHne]
    exact separates_empty_left hC hTC
  by_cases hTne : T.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hTne]
    exact (separates_empty_left hC hHC).symm
  obtain ⟨a, ha, b, hb, _, hcomp, _, hcl, _, _⟩ :=
    hS.exists_connectedComponentIn_pair_compl S hdim hconn
  have hside {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
      (hUV : U ∪ V = S.spaceᶜ) (hVne : V.Nonempty) : S.space ⊆ closure V := by
    obtain ⟨v, hv⟩ := hVne
    have hvS : v ∈ S.spaceᶜ := hUV.subset (Or.inr hv)
    have finish {c : E} (hc : c ∈ S.spaceᶜ)
        (hvcomp : v ∈ connectedComponentIn S.spaceᶜ c)
        (hScl : S.space ⊆ closure (connectedComponentIn S.spaceᶜ c)) :
        S.space ⊆ closure V := by
      apply hScl.trans (closure_mono ?_)
      have hpre := (isConnected_connectedComponentIn_iff.mpr hc).isPreconnected
      exact hpre.subset_left_of_subset_union hV hU hd.symm
          (fun x hx => by
            simpa only [union_comm] using hUV.symm.subset (connectedComponentIn_subset _ _ hx))
          ⟨v, hvcomp, hv⟩
    rcases hcomp.symm.subset hvS with hvA | hvB
    · exact finish ha hvA (hcl.symm.subset.trans inter_subset_left)
    · exact finish hb hvB (hcl.symm.subset.trans inter_subset_right)
  have hlocal : ∀ x ∈ S.space, ∀ W ∈ 𝓝 x, ∃ O ∈ 𝓝 x, O ⊆ W ∧
      ∃ A B : Set E, IsPreconnected A ∧ IsPreconnected B ∧ A ∪ B = O \ S.space := by
    intro x hx W hW
    obtain ⟨O, hO, hOW, A, B, hA, hB, hAB, _, _⟩ :=
      hS.exists_connected_neighborhood_pair_sdiff S hdim hx hW
    exact ⟨O, hO, hOW, A, B, hA.isPreconnected, hB.isPreconnected, hAB⟩
  have hNclosed : IsClosed N := hN ▸ isClosed_closure
  have finish {U V H T : Set E} (hU : IsOpen U) (hV : IsOpen V)
      (hd : Disjoint U V) (hUV : U ∪ V = S.spaceᶜ)
      (hHU : H ⊆ U) (hTV : T ⊆ V) (hTne : T.Nonempty)
      (hNU : interior N ⊆ U) (hHN : H ⊆ Nᶜ)
      (hHC : H ⊆ Cᶜ) (hTC : T ⊆ Cᶜ) : Separates C H T := by
    have hfrontW : frontier (U \ N) ⊆ C :=
      frontier_sdiff_subset_of_local_separation hU hV hd hUV
        (inter_subset_left.trans (hside hU hV hd hUV (hTne.mono hTV))) hN hNU hC
        (hout.subset.trans sdiff_subset) hfront (fun x hx => hlocal x hx.1)
    have hH : H ⊆ interior (U \ N) := by
      rw [(hU.sdiff hNclosed).interior_eq]
      exact fun x hx => ⟨hHU hx, hHN hx⟩
    have hT : T ⊆ interior (U \ N)ᶜ := hTV.trans
      (interior_maximal (fun _ hxV hxU => disjoint_left.mp hd hxU.1 hxV) hV)
    exact (separates_frontier hH hT).mono hC hfrontW hHC hTC
  obtain ⟨U, V, hU, hV, hd, hUV, hHU, hTV⟩ := hsep
  have hNsub : interior N ⊆ U ∪ V := by
    intro x hx
    apply hUV.symm.subset
    intro hxS
    exact (htrace ⟨hxS, interior_subset hx⟩).2 hx
  rcases hNconn.subset_or_subset hU hV hd hNsub with hNU | hNV
  · exact finish hU hV hd hUV hHU hTV hTne hNU hHN hHC hTC
  · exact (finish hV hU hd.symm (by rwa [union_comm]) hTV hHU hHne hNV hTN hTC hHC).symm

theorem IsCombinatorialManifold.separates_of_ball_boundary_replacement
    (S : Geometry.SimplicialComplex ℝ E) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hdim : Module.finrank ℝ E = 3)
    (hconn : IsConnected S.space) {C N H T : Set E} (hsep : Separates S.space H T)
    (hC : IsClosed C) (hN : IsPLBall 3 N) (htrace : S.space ∩ N ⊆ frontier N)
    (hout : S.space \ N = C \ N) (hfront : frontier N ⊆ S.space ∪ C)
    (hHN : H ⊆ Nᶜ) (hTN : T ⊆ Nᶜ) : Separates C H T :=
  hS.separates_of_boundary_replacement S hdim hconn hsep hC
    (hN.closure_interior_of_finrank hdim)
    (hN.isConnected_interior_of_finrank hdim).isPreconnected htrace hout hfront hHN hTN

theorem IsCombinatorialManifold.separates_capped_surface
    (S R : Geometry.SimplicialComplex ℝ E) [Finite S.faces] [Finite R.faces]
    (hS : IsCombinatorialManifold 2 S) (hdim : Module.finrank ℝ E = 3)
    (hconn : IsConnected S.space) {N W D₀ D₁ H T : Set E}
    (hsep : Separates S.space H T) (hN : IsPLBall 3 N)
    (hD₀ : IsPLBall 2 D₀) (hD₁ : IsPLBall 2 D₁)
    (htrace : S.space ∩ N = W) (hcover : W ∪ R.space = S.space)
    (hfront : frontier N = W ∪ D₀ ∪ D₁) (hHN : H ⊆ Nᶜ) (hTN : T ⊆ Nᶜ) :
    Separates (R.space ∪ D₀ ∪ D₁) H T := by
  have hW : W ⊆ S.space ∩ N := htrace.symm.subset
  have hD₀N : D₀ ⊆ N :=
    (subset_union_right.trans (subset_union_left.trans hfront.symm.subset)).trans
      hN.isPolyhedron.isClosed.frontier_subset
  have hD₁N : D₁ ⊆ N :=
    (subset_union_right.trans hfront.symm.subset).trans hN.isPolyhedron.isClosed.frontier_subset
  apply hS.separates_of_ball_boundary_replacement S hdim hconn hsep
    (((isPolyhedron_space R).isClosed.union hD₀.isPolyhedron.isClosed).union
      hD₁.isPolyhedron.isClosed) hN
  · rw [htrace, hfront]
    exact subset_union_left.trans subset_union_left
  · ext x
    constructor
    · rintro ⟨hxS, hxN⟩
      refine ⟨Or.inl (Or.inl ?_), hxN⟩
      exact (hcover.symm.subset hxS).resolve_left (fun hxW => hxN (hW hxW).2)
    · rintro ⟨(hxR | hxD₀) | hxD₁, hxN⟩
      · exact ⟨hcover.subset (Or.inr hxR), hxN⟩
      · exact (hxN (hD₀N hxD₀)).elim
      · exact (hxN (hD₁N hxD₁)).elim
  · rw [hfront]
    rintro x ((hxW | hxD₀) | hxD₁)
    · exact Or.inl (hW hxW).1
    · exact Or.inr (Or.inl (Or.inr hxD₀))
    · exact Or.inr (Or.inr hxD₁)
  · exact hHN
  · exact hTN

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem IsSphericalShell.separates_capped_surface
    {X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))} (hX : IsSphericalShell X B₀ B₁)
    (S R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite S.faces] [Finite R.faces]
    (hS : IsCombinatorialManifold 2 S) (hconn : IsConnected S.space)
    {N W D₀ D₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hsep : Separates S.space B₀ B₁) (hN : IsPLBall 3 N) (hNX : N ⊆ interior X)
    (hD₀ : IsPLBall 2 D₀) (hD₁ : IsPLBall 2 D₁)
    (htrace : S.space ∩ N = W) (hcover : W ∪ R.space = S.space)
    (hfront : frontier N = W ∪ D₀ ∪ D₁) :
    Separates (R.space ∪ D₀ ∪ D₁) B₀ B₁ ∧
      R.space ∪ D₀ ∪ D₁ ⊆ interior X ∧
      (R.space ∪ D₀ ∪ D₁) \ N = S.space \ N := by
  have hSX := hX.subset_interior_of_separates hconn.isPreconnected hsep
  have havoid : B₀ ∪ B₁ ⊆ Nᶜ :=
    fun _ hx hxN => (hX.frontier_eq.symm.subset hx).2 (hNX hxN)
  have hcap : D₀ ∪ D₁ ⊆ N := by
    apply Subset.trans _ hN.isPolyhedron.isClosed.frontier_subset
    rw [hfront]
    rintro x (hx | hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  refine ⟨hS.separates_capped_surface S R (by simp) hconn hsep hN hD₀ hD₁
    htrace hcover hfront (subset_union_left.trans havoid) (subset_union_right.trans havoid),
    ?_, ?_⟩
  · rintro x ((hxR | hxD₀) | hxD₁)
    · exact hSX (hcover.subset (Or.inr hxR))
    · exact hNX (hcap (Or.inl hxD₀))
    · exact hNX (hcap (Or.inr hxD₁))
  · ext x
    constructor
    · rintro ⟨(hxR | hxD₀) | hxD₁, hxN⟩
      · exact ⟨hcover.subset (Or.inr hxR), hxN⟩
      · exact (hxN (hcap (Or.inl hxD₀))).elim
      · exact (hxN (hcap (Or.inr hxD₁))).elim
    · rintro ⟨hxS, hxN⟩
      refine ⟨Or.inl (Or.inl ?_), hxN⟩
      exact (hcover.symm.subset hxS).resolve_left
        (fun hxW => hxN (htrace.symm.subset hxW).2)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCappingSeparation.lean ======
