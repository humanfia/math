-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/SupportedCrossingRemoval.lean, DifferentialGeometry/Topology/PiecewiseLinear/DiskMapHalfspaceHomotopy.lean, DifferentialGeometry/Topology/PiecewiseLinear/PrismBoundaryExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/DiskMapHalfspaceExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/DiskMapHalfspaceScaling.lean, DifferentialGeometry/Topology/PiecewiseLinear/ChartDiskMove.lean, DifferentialGeometry/Topology/PiecewiseLinear/ChartDiskCrossings.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Data.Set.Card
import Mathlib.Topology.Piecewise
import Mathlib.Topology.UnitInterval
import Submission.DG.Topology.PiecewiseLinear.PLImage
import Submission.DG.Topology.PiecewiseLinear.BoundaryExtension
import Submission.DG.Topology.PiecewiseLinear.CylinderEndMap
import Submission.DG.Topology.PiecewiseLinear.PrismBoundary
import Submission.DG.Topology.PiecewiseLinear.AmbientExtension
import Submission.DG.Topology.PiecewiseLinear.BallFrontier
import Submission.DG.Topology.PiecewiseLinear.StableCrossingDoubleCrossing
import Submission.DG.Topology.Homeomorph.ConjugateFamily
import Submission.DG.Topology.PiecewiseLinear.ChartConjugate

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SupportedCrossingRemoval.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem image_inter_eq_sdiff_of_supported_disjoint {X : Type*} {f : X → X}
    (hf : Function.Injective f) {K A C : Set X} (hfix : EqOn f id Kᶜ)
    (hdisj : Disjoint (f '' (A ∩ K)) (C ∩ K)) :
    f '' A ∩ C = (A ∩ C) \ K := by
  have hmaps : MapsTo f K K := by
    intro x hx
    by_contra hfx
    exact hfx ((hf (hfix hfx)).symm ▸ hx)
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hxc⟩
    have hxK : x ∉ K := fun hxK =>
      disjoint_left.mp hdisj ⟨x, ⟨hx, hxK⟩, rfl⟩ ⟨hxc, hmaps hxK⟩
    rw [hfix hxK] at hxc ⊢
    exact ⟨⟨hx, hxc⟩, hxK⟩
  · rintro ⟨⟨hyA, hyC⟩, hyK⟩
    exact ⟨⟨y, hyA, hfix hyK⟩, hyC⟩

theorem ncard_image_inter_add_two_of_supported_disjoint {X : Type*} {f : X → X}
    (hf : Function.Injective f) {K A C : Set X} (hfix : EqOn f id Kᶜ)
    (hdisj : Disjoint (f '' (A ∩ K)) (C ∩ K))
    {p q : X} (hpq : p ≠ q) (hcross : (A ∩ C) ∩ K = {p, q})
    (hfin : (A ∩ C).Finite) : (f '' A ∩ C).ncard + 2 = (A ∩ C).ncard := by
  rw [image_inter_eq_sdiff_of_supported_disjoint hf hfix hdisj]
  have hcard := ncard_inter_add_ncard_sdiff_eq_ncard (A ∩ C) K hfin
  rw [hcross, ncard_pair hpq] at hcard
  omega

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SupportedCrossingRemoval.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DiskMapHalfspaceHomotopy.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem exists_diskMap_halfspace_homotopy {P : Set Plane} (hP : IsPLBall 2 P)
    {Φ : Plane × ℝ → Plane × ℝ} (hΦ : Continuous Φ)
    (hfix : EqOn Φ id (P ×ˢ Icc (-1 : ℝ) 1)ᶜ)
    (hbox : MapsTo Φ (P ×ˢ Icc (-1 : ℝ) 1) (P ×ˢ Icc (-1 : ℝ) 1))
    (hside : ∀ z, 0 ≤ z.2 → 0 ≤ (Φ z).2) :
    ∃ H : (Plane × ℝ) × unitInterval → Plane × ℝ, Continuous H ∧
      (∀ z, H (z, 0) = z) ∧ (∀ z, H (z, 1) = Φ z) ∧
      (∀ t, EqOn (fun z => H (z, t)) id (P ×ˢ Icc (-1 : ℝ) 1)ᶜ) ∧
      (∀ t, MapsTo (fun z => H (z, t)) (P ×ˢ Icc (-1 : ℝ) 1)
        (P ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ z t, 0 ≤ z.2 → 0 ≤ (H (z, t)).2) ∧
      ((∀ z, z.2 = 0 → (Φ z).2 = 0) → ∀ z t, z.2 = 0 → (H (z, t)).2 = 0) := by
  classical
  obtain ⟨q, hq⟩ := id hP
  let Δ := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
  let r := Function.invFunOn q Δ
  let B := P ×ˢ Icc (-1 : ℝ) 1
  let S : Set ((Plane × ℝ) × unitInterval) := {w | w.1 ∈ B}
  have hrmem : ∀ x ∈ P, r x ∈ Δ := hq.bijOn.surjOn.mapsTo_invFunOn
  have hqr : ∀ x ∈ P, q (r x) = x := hq.bijOn.invOn_invFunOn.2
  let a : (Plane × ℝ) × unitInterval → Fin 3 → ℝ := fun w =>
    (1 - (w.2 : ℝ)) • r w.1.1 + (w.2 : ℝ) • r (Φ w.1).1
  let F : (Plane × ℝ) × unitInterval → Plane × ℝ := fun w =>
    (q (a w), (1 - (w.2 : ℝ)) * w.1.2 + (w.2 : ℝ) * (Φ w.1).2)
  have hamem : MapsTo a S Δ := by
    intro w hw
    exact (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin 3)) (hrmem _ hw.1)
      (hrmem _ (hbox hw).1) (sub_nonneg.mpr w.2.2.2) w.2.2.1 (sub_add_cancel _ _)
  have ht : Continuous (fun w : (Plane × ℝ) × unitInterval => (w.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hrx : ContinuousOn (fun w : (Plane × ℝ) × unitInterval => r w.1.1) S :=
    hq.isPiecewiseAffineOn_invFunOn.continuousOn.comp continuous_fst.fst.continuousOn
      (fun _ hw => hw.1)
  have hry : ContinuousOn (fun w : (Plane × ℝ) × unitInterval => r (Φ w.1).1) S :=
    hq.isPiecewiseAffineOn_invFunOn.continuousOn.comp
      (hΦ.fst.comp continuous_fst).continuousOn (fun _ hw => (hbox hw).1)
  have hac : ContinuousOn a S :=
    ((continuous_const.sub ht).continuousOn.smul hrx).add (ht.continuousOn.smul hry)
  have hFc : ContinuousOn F S :=
    (hq.isPiecewiseAffineOn.continuousOn.comp hac hamem).prodMk
      (((continuous_const.sub ht).mul continuous_fst.snd).add
        (ht.mul (hΦ.snd.comp continuous_fst))).continuousOn
  have hBclosed : IsClosed B := hP.isPolyhedron.isClosed.prod isClosed_Icc
  have hSclosed : IsClosed S := hBclosed.preimage continuous_fst
  have hfront : EqOn Φ id (frontier B) := (hfix.closure hΦ continuous_id).mono (by
    rw [← frontier_compl]
    exact frontier_subset_closure)
  have hFfix : ∀ w ∈ S, Φ w.1 = w.1 → F w = w.1 := by
    intro w hw heq
    dsimp only [F, a]
    rw [heq, ← add_smul, sub_add_cancel, one_smul, hqr _ hw.1]
    congr 1
    ring
  let H : (Plane × ℝ) × unitInterval → Plane × ℝ := S.piecewise F Prod.fst
  have hHc : Continuous H := by
    apply continuous_piecewise
    · intro w hw
      exact hFfix w (hSclosed.frontier_subset hw)
        (hfront (continuous_fst.frontier_preimage_subset B hw))
    · rwa [hSclosed.closure_eq]
    · exact continuous_fst.continuousOn
  refine ⟨H, hHc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ B
    · rw [show H (z, 0) = F (z, 0) from ite_eq_left hz]
      change (q ((1 - (0 : ℝ)) • r z.1 + (0 : ℝ) • r (Φ z).1),
        (1 - (0 : ℝ)) * z.2 + (0 : ℝ) * (Φ z).2) = z
      simp only [sub_zero, one_smul, zero_smul, add_zero, one_mul, zero_mul, hqr _ hz.1]
    · exact ite_eq_right hz
  · intro z
    by_cases hz : z ∈ B
    · rw [show H (z, 1) = F (z, 1) from ite_eq_left hz]
      change (q ((1 - (1 : ℝ)) • r z.1 + (1 : ℝ) • r (Φ z).1),
        (1 - (1 : ℝ)) * z.2 + (1 : ℝ) * (Φ z).2) = Φ z
      simp only [sub_self, zero_smul, one_smul, zero_add, zero_mul, one_mul,
        hqr _ (hbox hz).1]
    · exact (ite_eq_right hz).trans (hfix hz).symm
  · intro t z hz
    exact ite_eq_right hz
  · intro t z hz
    change H (z, t) ∈ B
    rw [show H (z, t) = F (z, t) from ite_eq_left hz]
    refine ⟨hq.bijOn.mapsTo (hamem hz), ?_⟩
    exact (convex_Icc (-1 : ℝ) 1) hz.2 (hbox hz).2
      (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
  · intro z t hz
    by_cases hzB : z ∈ B
    · rw [show H (z, t) = F (z, t) from ite_eq_left hzB]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) hz)
        (mul_nonneg t.2.1 (hside z hz))
    · rw [show H (z, t) = z from ite_eq_right hzB]
      exact hz
  · intro hplane z t hz
    by_cases hzB : z ∈ B
    · rw [show H (z, t) = F (z, t) from ite_eq_left hzB]
      change (1 - (t : ℝ)) * z.2 + (t : ℝ) * (Φ z).2 = 0
      rw [hz, hplane z hz, mul_zero, mul_zero, zero_add]
    · rw [show H (z, t) = z from ite_eq_right hzB]
      exact hz

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DiskMapHalfspaceHomotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PrismBoundaryExtension.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isPLHomeomorphOn_prism_eqOn_top_and_side {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {q : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    {u : E → E} (hu : IsPLHomeomorphOn u P P)
    (hfix : EqOn u id (q '' stdSimplexBoundary 2)) :
    ∃ Φ : E × ℝ → E × ℝ,
      IsPLHomeomorphOn Φ (P ×ˢ Icc (0 : ℝ) 1) (P ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ P, Φ (x, 0) = (u x, 0)) ∧
      EqOn Φ id (P ×ˢ ({1} : Set ℝ) ∪ (q '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1) := by
  classical
  have hP : IsPLBall 2 P := ⟨q, hq⟩
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  let _ : Finite (boundaryComplex 2 K).faces := (boundaryComplex_faces_finite 2 K).to_subtype
  have hK : IsPLBall 2 K.space := hKP.symm ▸ hP
  have hbdK : (boundaryComplex 2 K).space = q '' stdSimplexBoundary 2 := by
    have h := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex K (hKP.symm ▸ hq)
    rwa [simplexBoundary_stdVertices_space] at h
  have hQ : IsPLBall 3 (P ×ˢ Icc (0 : ℝ) 1) :=
    isPLBall_three_prod hP (isPLBall_Icc zero_lt_one)
  obtain ⟨A, hAfin, hAQ⟩ := hQ.isPolyhedron.exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  have hA : IsPLBall 3 A.space := hAQ.symm ▸ hQ
  have hbdA : (boundaryComplex 3 A).space = P ×ˢ ({0} : Set ℝ) ∪
      (P ×ˢ ({1} : Set ℝ) ∪ (q '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1) := by
    rw [boundaryComplex_space_prism K hK zero_lt_one A (hKP.symm ▸ hAQ), hKP, hbdK]
    ext z
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  let θ : E × ℝ → E × ℝ := fun z => if z.2 = 0 then (u z.1, z.2) else z
  have hbottom : IsPolyhedron (P ×ˢ ({0} : Set ℝ)) := isPolyhedron_prod_singleton
    hP.isPolyhedron 0
  have hrest : IsPolyhedron
      (P ×ˢ ({1} : Set ℝ) ∪ (q '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1) :=
    (isPolyhedron_prod_singleton hP.isPolyhedron 1).union
      ((hbdK ▸ isPolyhedron_space (boundaryComplex 2 K)).prod isHPolytope_Icc.isPolyhedron)
  have hθ0 : IsPLHomeomorphOn θ (P ×ˢ ({0} : Set ℝ)) (P ×ˢ ({0} : Set ℝ)) := by
    have hs : IsPolyhedron ({0} : Set ℝ) := by
      rw [← Icc_self (0 : ℝ)]
      exact isHPolytope_Icc.isPolyhedron
    refine (hu.prodMap hs.isPLHomeomorphOn_id).congr ?_
    rintro z ⟨_, hz⟩
    simp only [θ, ite_eq_left (show z.2 = 0 from hz)]
    rfl
  have hθfix : EqOn θ id
      (P ×ˢ ({1} : Set ℝ) ∪ (q '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1) := by
    rintro z (hz | hz)
    · have hz1 : z.2 = 1 := hz.2
      simp only [θ, hz1, one_ne_zero, ↓reduceIte, id_eq]
    · by_cases hz0 : z.2 = 0
      · simp only [θ, ite_eq_left hz0, hfix hz.1, id_eq]
      · exact ite_eq_right hz0
  have hθrest := hrest.isPLHomeomorphOn_id.congr hθfix
  have hmeet : θ '' ((P ×ˢ ({0} : Set ℝ)) ∩
      (P ×ˢ ({1} : Set ℝ) ∪ (q '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1)) =
      (P ×ˢ ({0} : Set ℝ)) ∩
        (P ×ˢ ({1} : Set ℝ) ∪ (q '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1) :=
    (hθfix.mono inter_subset_right).image_eq.trans (image_id _)
  have hθ := hθ0.union hθrest hbottom hrest hmeet
  rw [← hbdA] at hθ
  obtain ⟨Φ, hΦ, hΦθ⟩ := exists_isPLHomeomorphOn_of_boundaryComplex A A hA hA hθ
  refine ⟨Φ, hAQ ▸ hΦ, ?_, ?_⟩
  · intro x hx
    have hm : (x, (0 : ℝ)) ∈ (boundaryComplex 3 A).space := by
      rw [hbdA]
      exact Or.inl ⟨hx, rfl⟩
    rw [hΦθ hm]
    exact ite_eq_left rfl
  · intro z hz
    exact (hΦθ (hbdA.symm ▸ Or.inr hz)).trans (hθfix hz)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PrismBoundaryExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DiskMapHalfspaceExtension.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem exists_isPLHomeomorphOn_extension_halfspaces {P : Set Plane} (hP : IsPLBall 2 P)
    {u : Plane → Plane} (hu : IsPLHomeomorphOn u P P) (hfix : EqOn u id (frontier P)) :
    ∃ Φ : (Plane × ℝ) ≃ₜ (Plane × ℝ), IsPLHomeomorphOn Φ univ univ ∧
      (∀ x ∈ P, Φ (x, 0) = (u x, 0)) ∧ EqOn Φ id (P ×ˢ Icc (-1 : ℝ) 1)ᶜ ∧
      (∀ z, 0 ≤ (Φ z).2 ↔ 0 ≤ z.2) ∧ (∀ z, (Φ z).2 = 0 ↔ z.2 = 0) := by
  classical
  obtain ⟨q, hq⟩ := id hP
  obtain ⟨F, hF, hF0, hFfix⟩ := exists_isPLHomeomorphOn_prism_eqOn_top_and_side hq hu
    (hq.image_stdSimplexBoundary.symm ▸ hfix)
  rw [hq.image_stdSimplexBoundary] at hFfix
  let R : Plane × ℝ →ᵃ[ℝ] Plane × ℝ :=
    ((LinearMap.fst ℝ Plane ℝ).prod (-(LinearMap.snd ℝ Plane ℝ))).toAffineMap
  have hRapp : ∀ z, R z = (z.1, -z.2) := fun _ => rfl
  have hRR : Function.Involutive R := fun z => by simp only [hRapp, neg_neg]
  have hR : ∀ a b : ℝ, IsPLHomeomorphOn R (P ×ˢ Icc a b) (P ×ˢ Icc (-b) (-a)) := by
    intro a b
    have hp : IsPolyhedron (P ×ˢ Icc a b) := hP.isPolyhedron.prod isHPolytope_Icc.isPolyhedron
    refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hp
      ((isPiecewiseAffineOn_of_affine R isOpen_univ).mono_of_isPolyhedron hp (subset_univ _))
      ⟨?_, hRR.injective.injOn, ?_⟩
    · rintro z ⟨hzP, hzlo, hzhi⟩
      exact ⟨hzP, neg_le_neg hzhi, neg_le_neg hzlo⟩
    · rintro z ⟨hzP, hzlo, hzhi⟩
      refine ⟨R z, ⟨hzP, ?_, ?_⟩, hRR z⟩
      · change a ≤ -z.2
        linarith
      · change -z.2 ≤ b
        linarith
  have hRm : IsPLHomeomorphOn R (P ×ˢ Icc (-1 : ℝ) 0) (P ×ˢ Icc (0 : ℝ) 1) := by
    simpa only [neg_zero, neg_neg] using hR (-1) 0
  have hRp : IsPLHomeomorphOn R (P ×ˢ Icc (0 : ℝ) 1) (P ×ˢ Icc (-1 : ℝ) 0) := by
    simpa only [neg_zero] using hR 0 1
  let G := R ∘ F ∘ R
  have hG : IsPLHomeomorphOn G (P ×ˢ Icc (-1 : ℝ) 0) (P ×ˢ Icc (-1 : ℝ) 0) :=
    (hRm.trans hF).trans hRp
  have hG0 : ∀ x ∈ P, G (x, 0) = (u x, 0) := by
    intro x hx
    simp only [G, Function.comp_apply, hRapp, neg_zero, hF0 x hx]
  have hinter : (P ×ˢ Icc (-1 : ℝ) 0) ∩ (P ×ˢ Icc (0 : ℝ) 1) =
      P ×ˢ ({0} : Set ℝ) := by
    ext z
    simp only [mem_inter_iff, mem_prod, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx, _, ht⟩, _, ht', _⟩
      exact ⟨hx, le_antisymm ht ht'⟩
    · rintro ⟨hx, ht⟩
      rw [ht]
      exact ⟨⟨hx, by norm_num, le_rfl⟩, hx, le_rfl, by norm_num⟩
  have hagree : EqOn G F ((P ×ˢ Icc (-1 : ℝ) 0) ∩ (P ×ˢ Icc (0 : ℝ) 1)) := by
    rw [hinter]
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have ht0 : t = 0 := ht
    subst t
    exact (hG0 x hx).trans (hF0 x hx).symm
  have hsurj : SurjOn G ((P ×ˢ Icc (-1 : ℝ) 0) ∩ (P ×ˢ Icc (0 : ℝ) 1))
      ((P ×ˢ Icc (-1 : ℝ) 0) ∩ (P ×ˢ Icc (0 : ℝ) 1)) := by
    rw [hinter]
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    have ht0 : t = 0 := ht
    subst t
    obtain ⟨x, hx, hxy⟩ := hu.bijOn.surjOn hy
    exact ⟨(x, 0), ⟨hx, rfl⟩, (hG0 x hx).trans (by rw [hxy])⟩
  have hm : IsPolyhedron (P ×ˢ Icc (-1 : ℝ) 0) :=
    hP.isPolyhedron.prod isHPolytope_Icc.isPolyhedron
  have hp : IsPolyhedron (P ×ˢ Icc (0 : ℝ) 1) :=
    hP.isPolyhedron.prod isHPolytope_Icc.isPolyhedron
  obtain ⟨H, hH, hHG, hHF⟩ := exists_isPLHomeomorphOn_union hm hp hG hF hagree hsurj
  have hunion : (P ×ˢ Icc (-1 : ℝ) 0) ∪ (P ×ˢ Icc (0 : ℝ) 1) =
      P ×ˢ Icc (-1 : ℝ) 1 := by
    rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [hunion] at hH
  have hH0 : ∀ x ∈ P, H (x, 0) = (u x, 0) := fun x hx =>
    (hHF ⟨hx, by norm_num⟩).trans (hF0 x hx)
  have hHfix : EqOn H id (frontier (P ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [frontier_prod_eq, hP.isPolyhedron.isClosed.closure_eq,
      isClosed_Icc.closure_eq, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
    rintro ⟨x, t⟩ (⟨hx, ht | ht⟩ | ⟨hx, ht⟩)
    · have ht1 : t = -1 := ht
      subst t
      rw [hHG ⟨hx, by norm_num⟩]
      change R (F (R (x, -1))) = (x, -1)
      have hR1 : R (x, -1) = (x, 1) := Prod.ext rfl (by change -(-1 : ℝ) = 1; norm_num)
      rw [hR1, hFfix (show (x, (1 : ℝ)) ∈
        P ×ˢ {1} ∪ frontier P ×ˢ Icc (0 : ℝ) 1 from Or.inl ⟨hx, rfl⟩), id_eq, hRapp]
    · have ht1 : t = 1 := ht
      subst t
      exact (hHF ⟨hx, by norm_num⟩).trans (hFfix (Or.inl ⟨hx, rfl⟩))
    · have hxP := hP.isPolyhedron.isClosed.frontier_subset hx
      by_cases ht0 : 0 ≤ t
      · exact (hHF ⟨hxP, ht0, ht.2⟩).trans (hFfix (Or.inr ⟨hx, ht0, ht.2⟩))
      · rw [hHG ⟨hxP, ht.1, le_of_lt (lt_of_not_ge ht0)⟩]
        change R (F (R (x, t))) = (x, t)
        have hRt : (R (x, t)).2 ∈ Icc (0 : ℝ) 1 := by
          change 0 ≤ -t ∧ -t ≤ 1
          constructor <;> linarith [ht.1]
        have hfixR : F (R (x, t)) = R (x, t) := hFfix
          (show R (x, t) ∈ P ×ˢ {1} ∪ frontier P ×ˢ Icc (0 : ℝ) 1 from
            Or.inr ⟨hx, hRt⟩)
        rw [hfixR, hRR]
  have hbox : IsPolyhedron (P ×ˢ Icc (-1 : ℝ) 1) :=
    hP.isPolyhedron.prod isHPolytope_Icc.isPolyhedron
  obtain ⟨Φ, hΦ, hΦH, hΦfix⟩ := hH.exists_extension_of_eqOn_frontier hbox hHfix
  have hΦ0 : ∀ x ∈ P, Φ (x, 0) = (u x, 0) := fun x hx =>
    (hΦH ⟨hx, by norm_num⟩).trans (hH0 x hx)
  have hmid : ∀ z, (Φ z).2 = 0 ↔ z.2 = 0 := by
    intro z
    by_cases hz : z ∈ P ×ˢ Icc (-1 : ℝ) 1
    · have hzmap := hH.bijOn.mapsTo hz
      rw [← hΦH hz] at hzmap
      constructor
      · intro ht
        obtain ⟨x, hx, hux⟩ := hu.bijOn.surjOn hzmap.1
        have heq : Φ (x, 0) = Φ z := by rw [hΦ0 x hx, hux]; exact Prod.ext rfl ht.symm
        exact (congrArg Prod.snd (Φ.injective heq)).symm
      · intro ht
        have heq : z = (z.1, 0) := Prod.ext rfl ht
        rw [heq, hΦ0 z.1 hz.1]
    · rw [hΦfix hz]
      rfl
  refine ⟨Φ, hΦ, hΦ0, hΦfix, ?_, hmid⟩
  intro z
  by_cases hz : z ∈ P ×ˢ Icc (-1 : ℝ) 1
  · by_cases ht : 0 ≤ z.2
    · have hzplus : z ∈ P ×ˢ Icc (0 : ℝ) 1 := ⟨hz.1, ht, hz.2.2⟩
      have heq := (hΦH hz).trans (hHF hzplus)
      exact iff_of_true (heq.symm ▸ (hF.bijOn.mapsTo hzplus).2.1) ht
    · have hzminus : z ∈ P ×ˢ Icc (-1 : ℝ) 0 := ⟨hz.1, hz.2.1, le_of_not_ge ht⟩
      have heq := (hΦH hz).trans (hHG hzminus)
      have hle : (Φ z).2 ≤ 0 := heq.symm ▸ (hG.bijOn.mapsTo hzminus).2.2
      have hne : (Φ z).2 ≠ 0 := fun h => ht (le_of_eq ((hmid z).mp h).symm)
      exact iff_of_false (not_le_of_gt (lt_of_le_of_ne hle hne)) ht
  · rw [hΦfix hz]
    rfl

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DiskMapHalfspaceExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DiskMapHalfspaceScaling.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem exists_isPLHomeomorphOn_extension_halfspaces_thickness
    {P : Set Plane} (hP : IsPLBall 2 P) {u : Plane → Plane}
    (hu : IsPLHomeomorphOn u P P) (hfix : EqOn u id (frontier P))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : (Plane × ℝ) ≃ₜ (Plane × ℝ), IsPLHomeomorphOn Φ univ univ ∧
      (∀ x ∈ P, Φ (x, 0) = (u x, 0)) ∧ EqOn Φ id (P ×ˢ Icc (-δ) δ)ᶜ ∧
      (∀ z, 0 ≤ (Φ z).2 ↔ 0 ≤ z.2) ∧ (∀ z, (Φ z).2 = 0 ↔ z.2 = 0) ∧
      ∃ H : (Plane × ℝ) × unitInterval → Plane × ℝ, Continuous H ∧
        (∀ z, H (z, 0) = z) ∧ (∀ z, H (z, 1) = Φ z) ∧
        (∀ t, EqOn (fun z => H (z, t)) id (P ×ˢ Icc (-δ) δ)ᶜ) ∧
        (∀ t, MapsTo (fun z => H (z, t)) (P ×ˢ Icc (-δ) δ) (P ×ˢ Icc (-δ) δ)) ∧
        (∀ z t, 0 ≤ z.2 → 0 ≤ (H (z, t)).2) ∧
        (∀ z t, z.2 = 0 → (H (z, t)).2 = 0) := by
  obtain ⟨f, hf, hf0, hffix, hfside, hfplane⟩ :=
    exists_isPLHomeomorphOn_extension_halfspaces hP hu hfix
  have hfbox : MapsTo f (P ×ˢ Icc (-1 : ℝ) 1) (P ×ˢ Icc (-1 : ℝ) 1) := by
    intro z hz
    by_contra hn
    have heq : f z = z := f.injective (hffix hn)
    exact hn (heq.symm ▸ hz)
  obtain ⟨H, hH, hH0, hH1, hHfix, hHbox, hHside, hHplane⟩ :=
    exists_diskMap_halfspace_homotopy hP f.continuous hffix hfbox
      (fun z => (hfside z).mpr)
  have hHplane' : ∀ z t, z.2 = 0 → (H (z, t)).2 = 0 :=
    hHplane (fun z => (hfplane z).mpr)
  let A : (Plane × ℝ) ≃ₗ[ℝ] (Plane × ℝ) :=
    (LinearEquiv.refl ℝ Plane).prodCongr (LinearEquiv.smulOfNeZero ℝ ℝ δ hδ.ne')
  let R := A.toContinuousLinearEquiv.toHomeomorph
  have hRapp : ∀ z, R z = (z.1, δ * z.2) := fun _ => rfl
  have hR0 : ∀ x, R (x, 0) = (x, 0) := fun x => by rw [hRapp, mul_zero]
  have hRi0 : ∀ x, R.symm (x, 0) = (x, 0) := fun x => by
    apply R.injective
    rw [R.apply_symm_apply, hR0]
  have hRpl : IsPLHomeomorphOn R univ univ :=
    isPLHomeomorphOn_univ_of_affineEquiv A.toAffineEquiv
  have hRbox : ∀ z, R z ∈ P ×ˢ Icc (-δ) δ ↔ z ∈ P ×ˢ Icc (-1 : ℝ) 1 := by
    intro z
    change (z.1 ∈ P ∧ -δ ≤ δ * z.2 ∧ δ * z.2 ≤ δ) ↔
      z.1 ∈ P ∧ (-1 : ℝ) ≤ z.2 ∧ z.2 ≤ 1
    have hlo : -δ ≤ δ * z.2 ↔ (-1 : ℝ) ≤ z.2 := by
      simpa only [mul_neg_one] using (mul_le_mul_iff_right₀ hδ (b := -1) (c := z.2))
    have hhi : δ * z.2 ≤ δ ↔ z.2 ≤ 1 := by
      simpa only [mul_one] using (mul_le_mul_iff_right₀ hδ (b := z.2) (c := 1))
    rw [hlo, hhi]
  have hRibox : ∀ z, R.symm z ∈ P ×ˢ Icc (-1 : ℝ) 1 ↔ z ∈ P ×ˢ Icc (-δ) δ := by
    intro z
    rw [← hRbox, R.apply_symm_apply]
  have hRside : ∀ z, 0 ≤ (R z).2 ↔ 0 ≤ z.2 := fun z =>
    mul_nonneg_iff_of_pos_left hδ
  have hRiside : ∀ z, 0 ≤ (R.symm z).2 ↔ 0 ≤ z.2 := fun z => by
    rw [← hRside, R.apply_symm_apply]
  have hRplane : ∀ z, (R z).2 = 0 ↔ z.2 = 0 := fun z => by
    change δ * z.2 = 0 ↔ z.2 = 0
    exact mul_eq_zero_iff_left hδ.ne'
  have hRiplane : ∀ z, (R.symm z).2 = 0 ↔ z.2 = 0 := fun z => by
    rw [← hRplane, R.apply_symm_apply]
  let Φ := (R.symm.trans f).trans R
  let G : (Plane × ℝ) × unitInterval → Plane × ℝ := fun w => R (H (R.symm w.1, w.2))
  refine ⟨Φ, (hRpl.homeomorph_symm.trans hf).trans hRpl, ?_, ?_, ?_, ?_,
    G, R.continuous.comp (hH.comp ((R.symm.continuous.comp continuous_fst).prodMk
      continuous_snd)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change R (f (R.symm (x, 0))) = (u x, 0)
    rw [hRi0, hf0 x hx, hR0]
  · intro z hz
    change R (f (R.symm z)) = z
    rw [hffix (mt (hRibox z).mp hz), id_eq, R.apply_symm_apply]
  · intro z
    exact (hRside _).trans ((hfside _).trans (hRiside z))
  · intro z
    exact (hRplane _).trans ((hfplane _).trans (hRiplane z))
  · intro z
    change R (H (R.symm z, 0)) = z
    rw [hH0, R.apply_symm_apply]
  · intro z
    change R (H (R.symm z, 1)) = R (f (R.symm z))
    rw [hH1]
  · intro t z hz
    change R (H (R.symm z, t)) = z
    have heq : H (R.symm z, t) = R.symm z := hHfix t (mt (hRibox z).mp hz)
    rw [heq, R.apply_symm_apply]
  · intro t z hz
    exact (hRbox _).mpr (hHbox t ((hRibox z).mpr hz))
  · intro z t hz
    exact (hRside _).mpr (hHside _ t ((hRiside z).mpr hz))
  · intro z t hz
    exact (hRplane _).mpr (hHplane' _ t ((hRiplane z).mpr hz))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DiskMapHalfspaceScaling.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ChartDiskMove.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_isPLHomeomorphOn_chart_disk_move
    (e : OpenPartialHomeomorph E (Plane × ℝ))
    (he : IsPiecewiseAffineOn e e.source) (hei : IsPiecewiseAffineOn e.symm e.target)
    {P : Set Plane} (hP : IsPLBall 2 P) (hPt : P ×ˢ {0} ⊆ e.target)
    {u : Plane → Plane} (hu : IsPLHomeomorphOn u P P) (huf : EqOn u id (frontier P))
    {S Y : Set E} (hS : ∀ x ∈ e.source, x ∈ S ↔ (e x).2 = 0)
    (hY : ∀ x ∈ e.source, x ∈ Y ↔ 0 ≤ (e x).2) :
    ∃ δ : ℝ, 0 < δ ∧ P ×ˢ Icc (-δ) δ ⊆ e.target ∧
      ∃ Φ : E ≃ₜ E, IsPLHomeomorphOn Φ univ univ ∧
        EqOn Φ id (e.symm '' (P ×ˢ Icc (-δ) δ))ᶜ ∧
        (∀ x ∈ P, Φ (e.symm (x, 0)) = e.symm (u x, 0)) ∧
        (∀ x, Φ x ∈ S ↔ x ∈ S) ∧ (∀ x, Φ x ∈ Y ↔ x ∈ Y) ∧
        ∃ H : E × unitInterval → E, Continuous H ∧
          (∀ x, H (x, 0) = x) ∧ (∀ x, H (x, 1) = Φ x) ∧
          (∀ t, EqOn (fun x => H (x, t)) id (e.symm '' (P ×ˢ Icc (-δ) δ))ᶜ) ∧
          (∀ t, MapsTo (fun x => H (x, t)) (e.symm '' (P ×ˢ Icc (-δ) δ))
            (e.symm '' (P ×ˢ Icc (-δ) δ))) ∧
          (∀ x t, x ∈ Y → H (x, t) ∈ Y) := by
  obtain ⟨W, V, _, hV, hPW, h0V, hWV⟩ :=
    generalized_tube_lemma hP.isPolyhedron.isCompact isCompact_singleton e.open_target hPt
  obtain ⟨δ, hδ, hδV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hV.mem_nhds (h0V (mem_singleton 0)))
  have hbox : P ×ˢ Icc (-δ) δ ⊆ e.target := by
    apply (prod_mono hPW ?_).trans hWV
    simpa only [Real.closedBall_eq_Icc, zero_sub, zero_add] using hδV
  obtain ⟨f, hf, hf0, hfix, hside, hplane, J, hJ, hJ0, hJ1, hJfix, hJbox, hJside, _⟩ :=
    exists_isPLHomeomorphOn_extension_halfspaces_thickness hP hu huf hδ
  have hcompact : IsCompact (P ×ˢ Icc (-δ) δ) := hP.isPolyhedron.isCompact.prod isCompact_Icc
  have hft : MapsTo f e.target e.target := by
    intro z hz
    by_contra hn
    have heq : f z = z := f.injective (hfix (fun h => hn (hbox h)))
    exact hn (heq.symm ▸ hz)
  have hJt : ∀ t, MapsTo (fun z => J (z, t)) e.target e.target := by
    intro t z hz
    by_cases hzb : z ∈ P ×ˢ Icc (-δ) δ
    · exact hbox (hJbox t hzb)
    · rw [hJfix t hzb]
      exact hz
  let Φ := e.conjugateHomeomorph f hcompact hbox hfix
  have hΦ : IsPLHomeomorphOn Φ univ univ := by
    apply isPLHomeomorphOn_openPartialHomeomorph Φ.toOpenPartialHomeomorph
    exact isPiecewiseAffineOn_conjugateMap e he hei
      (hf.isPiecewiseAffineOn.mono e.open_target (subset_univ _)) hft hcompact hbox hfix
  let H : E × unitInterval → E := fun z => e.conjugateMap (fun y => J (y, z.2)) z.1
  have hH : Continuous H := by
    exact (e.continuous_conjugateMap_family
      (hJ.comp (continuous_snd.prodMk continuous_fst)) hJt hcompact hbox hJfix).comp
        (continuous_snd.prodMk continuous_fst)
  refine ⟨δ, hδ, hbox, Φ, hΦ, e.conjugateMap_eqOn_compl hfix, ?_, ?_, ?_,
    H, hH, ?_, ?_, fun t => e.conjugateMap_eqOn_compl (hJfix t), ?_, ?_⟩
  · intro x hx
    change e.conjugateMap f (e.symm (x, 0)) = _
    have ht := hPt (show (x, (0 : ℝ)) ∈ P ×ˢ {0} from ⟨hx, rfl⟩)
    rw [e.conjugateMap_of_mem _ (e.map_target ht), e.right_inv ht, hf0 x hx]
  · exact fun x => e.conjugateMap_mem_iff (B := {z : Plane × ℝ | z.2 = 0})
      hft hS (fun z _ => hplane z) x
  · exact fun x => e.conjugateMap_mem_iff (B := {z : Plane × ℝ | 0 ≤ z.2})
      hft hY (fun z _ => hside z) x
  · intro x
    by_cases hx : x ∈ e.source
    · change e.conjugateMap (fun y => J (y, 0)) x = x
      rw [e.conjugateMap_of_mem _ hx, hJ0, e.left_inv hx]
    · exact e.conjugateMap_of_notMem _ hx
  · intro x
    change e.conjugateMap (fun y => J (y, 1)) x = e.conjugateMap f x
    exact congrArg (fun g => e.conjugateMap g x) (funext hJ1)
  · rintro t _ ⟨z, hz, rfl⟩
    change e.conjugateMap (fun y => J (y, t)) (e.symm z) ∈ _
    rw [e.conjugateMap_of_mem _ (e.map_target (hbox hz)), e.right_inv (hbox hz)]
    exact ⟨J (z, t), hJbox t hz, rfl⟩
  · intro x t hxY
    by_cases hx : x ∈ e.source
    · rw [show H (x, t) = e.symm (J (e x, t)) from e.conjugateMap_of_mem _ hx]
      apply (hY _ (e.map_target (hJt t (e.map_source hx)))).mpr
      rw [e.right_inv (hJt t (e.map_source hx))]
      exact hJside (e x) t ((hY x hx).mp hxY)
    · rw [show H (x, t) = x from e.conjugateMap_of_notMem _ hx]
      exact hxY

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ChartDiskMove.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ChartDiskCrossings.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {X : Type*} [TopologicalSpace X]

theorem disjoint_image_inter_of_chart_disk_move (e : OpenPartialHomeomorph X (Plane × ℝ))
    {P A C : Set Plane} {δ : ℝ} (hδ : 0 ≤ δ)
    (hbox : P ×ˢ Icc (-δ) δ ⊆ e.target) {u : Plane → Plane} (hu : MapsTo u P P)
    {Φ : X → X} {B D : Set X}
    (hplane : ∀ x ∈ e.symm '' (P ×ˢ Icc (-δ) δ),
      (e (Φ x)).2 = 0 ↔ (e x).2 = 0)
    (hmodel : ∀ x ∈ P, Φ (e.symm (x, 0)) = e.symm (u x, 0))
    (hB : ∀ x ∈ P, e.symm (x, 0) ∈ B ↔ x ∈ A)
    (hD : ∀ z ∈ P ×ˢ Icc (-δ) δ, e.symm z ∈ D ↔ z.2 = 0 ∧ z.1 ∈ C)
    (hdisj : Disjoint (u '' (A ∩ P)) (C ∩ P)) :
    Disjoint (Φ '' (B ∩ e.symm '' (P ×ˢ Icc (-δ) δ)))
      (D ∩ e.symm '' (P ×ˢ Icc (-δ) δ)) := by
  refine disjoint_left.mpr ?_
  rintro y ⟨x, ⟨hxB, w, hw, rfl⟩, rfl⟩ ⟨hxD, z, hz, hzx⟩
  have hzD : e.symm z ∈ D := hzx.symm ▸ hxD
  have hz0 : z.2 = 0 := ((hD z hz).mp hzD).1
  have hw0 : w.2 = 0 := by
    have hp := (hplane (e.symm w) ⟨w, hw, rfl⟩).mp
      (show (e (Φ (e.symm w))).2 = 0 from by rw [← hzx, e.right_inv (hbox hz)]; exact hz0)
    rwa [e.right_inv (hbox hw)] at hp
  have hew : w = (w.1, 0) := Prod.ext rfl hw0
  have hwA : w.1 ∈ A := (hB w.1 hw.1).mp (hew ▸ hxB)
  have huw : (u w.1, (0 : ℝ)) ∈ P ×ˢ Icc (-δ) δ :=
    ⟨hu hw.1, neg_nonpos.mpr hδ, hδ⟩
  have heq : z = (u w.1, 0) := by
    apply e.symm.injOn (hbox hz) (hbox huw)
    rw [hzx, hew, hmodel w.1 hw.1]
  have huC : u w.1 ∈ C := by
    have hzC := ((hD z hz).mp hzD).2
    simpa only [heq] using hzC
  exact disjoint_left.mp hdisj ⟨w.1, ⟨hwA, hw.1⟩, rfl⟩ ⟨huC, hu hw.1⟩

theorem crossings_inter_chart_prism (e : OpenPartialHomeomorph X (Plane × ℝ))
    {P A C : Set Plane} {δ : ℝ} (hδ : 0 ≤ δ) {B D : Set X}
    (hB : ∀ x ∈ P, e.symm (x, 0) ∈ B ↔ x ∈ A)
    (hD : ∀ z ∈ P ×ˢ Icc (-δ) δ, e.symm z ∈ D ↔ z.2 = 0 ∧ z.1 ∈ C) :
    (B ∩ D) ∩ e.symm '' (P ×ˢ Icc (-δ) δ) =
      (fun x => e.symm (x, 0)) '' ((A ∩ C) ∩ P) := by
  ext y
  constructor
  · rintro ⟨⟨hyB, hyD⟩, z, hz, rfl⟩
    obtain ⟨hz0, hzC⟩ := (hD z hz).mp hyD
    have heq : z = (z.1, 0) := Prod.ext rfl hz0
    have hzA : z.1 ∈ A := (hB z.1 hz.1).mp (heq ▸ hyB)
    exact ⟨z.1, ⟨⟨hzA, hzC⟩, hz.1⟩, congrArg e.symm heq.symm⟩
  · rintro ⟨x, ⟨⟨hxA, hxC⟩, hxP⟩, rfl⟩
    have hxbox : (x, (0 : ℝ)) ∈ P ×ˢ Icc (-δ) δ :=
      ⟨hxP, neg_nonpos.mpr hδ, hδ⟩
    exact ⟨⟨(hB x hxP).mpr hxA, (hD (x, 0) hxbox).mpr ⟨rfl, hxC⟩⟩,
      (x, 0), hxbox, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ChartDiskCrossings.lean ======
