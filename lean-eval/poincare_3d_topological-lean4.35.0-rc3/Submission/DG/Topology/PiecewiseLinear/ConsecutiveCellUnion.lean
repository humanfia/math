-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/TopologicalCellInterior.lean, DifferentialGeometry/Topology/PiecewiseLinear/PlanarCellUnion.lean, DifferentialGeometry/Topology/PiecewiseLinear/IntervalOrderExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/JordanRelativeMatching.lean, DifferentialGeometry/Topology/PiecewiseLinear/ConsecutiveCellUnion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ClosedBallImage
import Submission.DG.Topology.PiecewiseLinear.CanonicalConfiguration
import Submission.DG.Topology.PlanarJordan.DiskUnion
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneContinuity
import Submission.DG.Topology.PiecewiseLinear.InteriorAccess
import Submission.DG.Topology.Homeomorph.JordanDiskMove
import Submission.DG.Topology.PlanarJordan.Crosscut
import Submission.DG.External.Schoenflies.TwoArcs
import Submission.DG.Topology.PlanarJordan.RegionRecognition

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TopologicalCellInterior.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsTopologicalCellWithInterior.interior_eq
    {n : ℕ} {C I : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsTopologicalCellWithInterior n C I) : interior C = I := by
  rcases h with ⟨φ, hφ⟩
  rw [DifferentialGeometry.Topology.interior_eq_image_of_homeomorphClosedBall φ.symm, hφ,
    image_image]
  congr 1
  ext q
  simp only [mem_preimage, mem_ball, dist_zero_right, mem_ofPred_eq]

theorem IsTopologicalCellWithInterior.interior_mono
    {n : ℕ} {X : Type*} [TopologicalSpace X] {C I D J : Set X}
    (hC : IsTopologicalCellWithInterior n C I)
    (hD : IsTopologicalCellWithInterior n D J) (hCD : C ⊆ D) : I ⊆ J := by
  rcases hC with ⟨φC, hI⟩
  rcases hD with ⟨φD, hJ⟩
  let g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      EuclideanSpace ℝ (Fin n) := fun q => φD.symm (inclusion hCD (φC q))
  have hgcont : Continuous g := continuous_subtype_val.comp
    (φD.symm.continuous.comp ((continuous_inclusion hCD).comp φC.continuous))
  have hginj : Function.Injective g :=
    Subtype.val_injective.comp
      (φD.symm.injective.comp ((inclusion_injective hCD).comp φC.injective))
  have hrange : range g ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rintro _ ⟨q, rfl⟩
    exact (φD.symm (inclusion hCD (φC q))).property
  have hmain := DifferentialGeometry.Topology.interior_range_eq_image_preimage_interior
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) g hgcont hginj
  have hgball : ∀ q : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖(q : EuclideanSpace ℝ (Fin n))‖ < 1 → ‖g q‖ < 1 := by
    intro q hq
    have hqint : g q ∈ interior (range g) := by
      rw [hmain]
      refine ⟨q, ?_, rfl⟩
      simpa only [mem_preimage, interior_closedBall _ one_ne_zero, mem_ball,
        dist_zero_right] using hq
    have hqball := _root_.interior_mono hrange hqint
    simpa only [interior_closedBall _ one_ne_zero, mem_ball, dist_zero_right] using hqball
  rw [hI, hJ]
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  exact ⟨inclusion hCD (φC q),
    ⟨φD.symm (inclusion hCD (φC q)), hgball q hq,
      φD.apply_symm_apply (inclusion hCD (φC q))⟩, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TopologicalCellInterior.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PlanarCellUnion.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def planarProjection (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (p 0) + EuclideanSpace.single 1 (p 1)

@[simp] theorem planarProjection_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    planarProjection p 0 = p 0 := by
  simp [planarProjection, PiLp.add_apply]

@[simp] theorem planarProjection_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    planarProjection p 1 = p 1 := by
  simp [planarProjection, PiLp.add_apply]

theorem continuous_planarProjection : Continuous planarProjection := by
  have h : planarProjection = fun p : EuclideanSpace ℝ (Fin 3) =>
      WithLp.toLp 2 (fun i : Fin 2 => p i.castSucc) := by
    funext p
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [planarProjection, PiLp.add_apply]
  rw [h]
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 => ℝ)).comp
    (continuous_pi fun i => continuous_euclideanApply i.castSucc)

@[simp] theorem planarProjection_planarPoint (x : EuclideanSpace ℝ (Fin 2)) :
    planarProjection (planarPoint x) = x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp

theorem planarPoint_planarProjection {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 = 0) :
    planarPoint (planarProjection p) = p := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [hp]

theorem planarPoint_image_planarProjection_image {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hhalf : ∀ p ∈ D, p 2 = 0) :
    planarPoint '' (planarProjection '' D) = D := by
  ext p
  constructor
  · rintro ⟨x, ⟨q, hq, rfl⟩, rfl⟩
    rw [planarPoint_planarProjection (hhalf q hq)]
    exact hq
  · intro hp
    exact ⟨planarProjection p, ⟨p, hp, rfl⟩, planarPoint_planarProjection (hhalf p hp)⟩

theorem planarProjection_image_inter {A B : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : ∀ p ∈ A, p 2 = 0) (hB : ∀ p ∈ B, p 2 = 0) :
    planarProjection '' (A ∩ B) = planarProjection '' A ∩ planarProjection '' B := by
  apply image_inter_on
  intro p hp q hq hpq
  have h := congrArg planarPoint hpq
  rwa [planarPoint_planarProjection (hB p hp), planarPoint_planarProjection (hA q hq)] at h

theorem isTopologicalCellWithInterior_planarPoint_image {K I : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsTopologicalCellWithInterior 2 K I) :
    IsTopologicalCellWithInterior 2 (planarPoint '' K) (planarPoint '' I) := by
  rcases h with ⟨φ, hI⟩
  let e : K ≃ₜ (planarPoint '' K) :=
    isometry_planarPoint.isEmbedding.homeomorphImage K
  let ψ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ (planarPoint '' K) :=
    φ.trans e
  have hcomp : (fun x => (ψ x : EuclideanSpace ℝ (Fin 3))) =
      (fun x => planarPoint (φ x : EuclideanSpace ℝ (Fin 2))) := by
    funext q
    rfl
  have hset : ∀ S : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      (Subtype.val : (planarPoint '' K) → EuclideanSpace ℝ (Fin 3)) '' (ψ '' S) =
        planarPoint '' ((Subtype.val : K → EuclideanSpace ℝ (Fin 2)) '' (φ '' S)) := by
    intro S
    rw [image_image, image_image, image_image, hcomp]
  refine ⟨ψ, ?_⟩
  rw [hI, hset]

theorem isTopologicalCell_planarPoint_image {K : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsTopologicalCell 2 K) : IsTopologicalCell 2 (planarPoint '' K) := by
  rcases h with ⟨φ⟩
  let e : K ≃ₜ (planarPoint '' K) :=
    isometry_planarPoint.isEmbedding.homeomorphImage K
  exact ⟨e.symm.trans φ⟩

theorem isTopologicalCellWithInterior_of_planarProjection
    {D Dint : Set (EuclideanSpace ℝ (Fin 3))}
    (hhalf : ∀ p ∈ D, p 2 = 0) (h : IsTopologicalCellWithInterior 2 D Dint) :
    IsTopologicalCellWithInterior 2 (planarProjection '' D) (planarProjection '' Dint) := by
  rcases h with ⟨φ, hDint⟩
  let K := planarProjection '' D
  have hKD : planarPoint '' K = D := planarPoint_image_planarProjection_image hhalf
  let eK : K ≃ₜ D :=
    (isometry_planarPoint.isEmbedding.homeomorphImage K).trans (Homeomorph.setCongr hKD)
  let ψ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ K := φ.trans eK.symm
  have hval : ∀ p : D,
      (eK.symm p : EuclideanSpace ℝ (Fin 2)) =
        planarProjection (p : EuclideanSpace ℝ (Fin 3)) := by
    intro p
    have heq := congrArg Subtype.val (eK.apply_symm_apply p)
    have heq' : (eK (eK.symm p) : EuclideanSpace ℝ (Fin 3)) =
        (p : EuclideanSpace ℝ (Fin 3)) := heq
    have hpp : planarPoint (eK.symm p : EuclideanSpace ℝ (Fin 2)) =
        (p : EuclideanSpace ℝ (Fin 3)) :=
      heq'
    rw [← hpp, planarProjection_planarPoint]
  have hcomp : (fun x => (ψ x : EuclideanSpace ℝ (Fin 2))) =
      (fun x => planarProjection (φ x : EuclideanSpace ℝ (Fin 3))) := by
    funext q
    exact hval (φ q)
  have hset : ∀ S : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      (Subtype.val : K → EuclideanSpace ℝ (Fin 2)) '' (ψ '' S) =
        planarProjection '' ((Subtype.val : D → EuclideanSpace ℝ (Fin 3)) '' (φ '' S)) := by
    intro S
    rw [image_image, image_image, image_image, hcomp]
  refine ⟨ψ, ?_⟩
  rw [hDint, hset]

theorem isTopologicalCell_of_planarProjection {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hhalf : ∀ p ∈ D, p 2 = 0) (h : IsTopologicalCell 2 D) :
    IsTopologicalCell 2 (planarProjection '' D) := by
  rcases h with ⟨φ⟩
  have hcell : IsTopologicalCellWithInterior 2 D
      (Subtype.val '' (φ.symm '' {q | ‖(q : EuclideanSpace ℝ (Fin 2))‖ < 1})) :=
    ⟨φ.symm, rfl⟩
  exact (isTopologicalCellWithInterior_of_planarProjection hhalf hcell).isTopologicalCell

theorem exists_isTopologicalCellWithInterior_union_consecutive_standard (j : Fin 2) :
    ∃ Eint : Set (EuclideanSpace ℝ (Fin 3)),
      IsTopologicalCellWithInterior 2
          (standardChainCell j.castSucc ∪ standardChainCell j.succ) Eint ∧
        standardChainCellInterior j.castSucc ⊆ Eint ∧
        standardChainCellInterior j.succ ⊆ Eint := by
  have hcast : ((j.castSucc : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by rw [Fin.val_castSucc]
  have hsucc : ((j.succ : ℕ) : ℝ) = ((j : ℕ) : ℝ) + 1 := by
    rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]
  have hab : ((j : ℕ) : ℝ) + 3 / 5 ≤ ((j : ℕ) : ℝ) + 1 + 3 / 5 := by linarith
  have ha'b : ((j : ℕ) : ℝ) + 1 + 3 / 5 ≤ ((j : ℕ) : ℝ) + 12 / 5 := by linarith
  have hbb' : ((j : ℕ) : ℝ) + 12 / 5 ≤ ((j : ℕ) : ℝ) + 1 + 12 / 5 := by linarith
  have hrect_union : standardChainRect j.castSucc ∪ standardChainRect j.succ =
      rectTwo (((j : ℕ) : ℝ) + 3 / 5) (((j : ℕ) : ℝ) + 1 + 12 / 5) (-1) 1 := by
    ext x
    rw [standardChainRect, standardChainRect, hcast, hsucc]
    simp only [mem_union, mem_rectTwo]
    constructor
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · refine ⟨⟨h1, h2.trans hbb'⟩, h3⟩
      · refine ⟨⟨hab.trans h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hx : x 0 ≤ ((j : ℕ) : ℝ) + 12 / 5
      · exact Or.inl ⟨⟨h1, hx⟩, h3⟩
      · have hx' : ((j : ℕ) : ℝ) + 12 / 5 < x 0 := lt_of_not_ge hx
        exact Or.inr ⟨⟨ha'b.trans hx'.le, h2⟩, h3⟩
  have hconv : Convex ℝ
      (rectTwo (((j : ℕ) : ℝ) + 3 / 5) (((j : ℕ) : ℝ) + 1 + 12 / 5) (-1) 1) :=
    convex_rectTwo _ _ _ _
  have hcl : IsClosed
      (rectTwo (((j : ℕ) : ℝ) + 3 / 5) (((j : ℕ) : ℝ) + 1 + 12 / 5) (-1) 1) :=
    isClosed_rectTwo _ _ _ _
  have hbnd : Bornology.IsBounded
      (rectTwo (((j : ℕ) : ℝ) + 3 / 5) (((j : ℕ) : ℝ) + 1 + 12 / 5) (-1) 1) :=
    isBounded_rectTwo _ _ _ _
  have hne : (interior
      (rectTwo (((j : ℕ) : ℝ) + 3 / 5) (((j : ℕ) : ℝ) + 1 + 12 / 5) (-1) 1)).Nonempty := by
    refine ⟨EuclideanSpace.single 0 (((j : ℕ) : ℝ) + 1), ?_⟩
    refine single_mem_interior_rectTwo (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hcell := isTopologicalCellWithInterior_planarImage hconv hcl hbnd hne
  have hU_eq : standardChainCell j.castSucc ∪ standardChainCell j.succ =
      planarPoint ''
        rectTwo (((j : ℕ) : ℝ) + 3 / 5) (((j : ℕ) : ℝ) + 1 + 12 / 5) (-1) 1 := by
    rw [standardChainCell, standardChainCell, ← image_union, hrect_union]
  rw [← hU_eq] at hcell
  exact ⟨_, hcell,
    (isPlanarCellChain_standard.cell j.castSucc).interior_mono hcell subset_union_left,
    (isPlanarCellChain_standard.cell j.succ).interior_mono hcell subset_union_right⟩

theorem exists_isTopologicalCellWithInterior_union_consecutive_of_diskUnion
    (hdiskUnion : ∀ {A B : Set (EuclideanSpace ℝ (Fin 2))},
      IsTopologicalCell 2 A → IsTopologicalCell 2 B → IsTopologicalCell 2 (A ∩ B) →
      IsTopologicalCell 2 (A ∪ B))
    {P : Fin 4 → EuclideanSpace ℝ (Fin 3)} {D Dint : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))}
    (hc : IsPlanarCellChain P D Dint) (j : Fin 2) :
    ∃ Eint : Set (EuclideanSpace ℝ (Fin 3)),
      IsTopologicalCellWithInterior 2 (D j.castSucc ∪ D j.succ) Eint ∧
        Dint j.castSucc ⊆ Eint ∧ Dint j.succ ⊆ Eint := by
  have hhalf0 : ∀ p ∈ D j.castSucc, p 2 = 0 := fun p hp => (hc.halfPlane j.castSucc p hp).1
  have hhalf1 : ∀ p ∈ D j.succ, p 2 = 0 := fun p hp => (hc.halfPlane j.succ p hp).1
  have hcell0 := isTopologicalCellWithInterior_of_planarProjection hhalf0 (hc.cell j.castSucc)
  have hcell1 := isTopologicalCellWithInterior_of_planarProjection hhalf1 (hc.cell j.succ)
  have hA : IsTopologicalCell 2 (planarProjection '' D j.castSucc) := hcell0.isTopologicalCell
  have hB : IsTopologicalCell 2 (planarProjection '' D j.succ) := hcell1.isTopologicalCell
  have hhalf_inter : ∀ p ∈ D j.castSucc ∩ D j.succ, p 2 = 0 :=
    fun p hp => hhalf0 p hp.1
  have hoverlap := isTopologicalCell_of_planarProjection hhalf_inter (hc.overlap j)
  rw [planarProjection_image_inter hhalf0 hhalf1] at hoverlap
  have hunion_proj : IsTopologicalCell 2
      (planarProjection '' D j.castSucc ∪ planarProjection '' D j.succ) :=
    hdiskUnion hA hB hoverlap
  have hcell_union : IsTopologicalCell 2 (D j.castSucc ∪ D j.succ) := by
    have heq : planarPoint ''
        (planarProjection '' D j.castSucc ∪ planarProjection '' D j.succ) =
        D j.castSucc ∪ D j.succ := by
      rw [image_union, planarPoint_image_planarProjection_image hhalf0,
        planarPoint_image_planarProjection_image hhalf1]
    rw [← heq]
    exact isTopologicalCell_planarPoint_image hunion_proj
  rcases hcell_union with ⟨φ⟩
  let Eint := Subtype.val '' (φ.symm '' {q | ‖(q : EuclideanSpace ℝ (Fin 2))‖ < 1})
  have hEcell : IsTopologicalCellWithInterior 2 (D j.castSucc ∪ D j.succ) Eint :=
    ⟨φ.symm, rfl⟩
  refine ⟨Eint, hEcell, ?_, ?_⟩
  · exact (hc.cell j.castSucc).interior_mono hEcell subset_union_left
  · exact (hc.cell j.succ).interior_mono hEcell subset_union_right

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PlanarCellUnion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/IntervalOrderExtension.lean ======
section


open Set

namespace DifferentialGeometry.Topology

theorem exists_strictMonoOn_Icc_extension {G : Set ℝ} (hG : IsClosed G) (hGI : G ⊆ Icc 0 1)
    (h0 : (0 : ℝ) ∈ G) (h1 : (1 : ℝ) ∈ G) {h : ℝ → ℝ} (hmono : StrictMonoOn h G)
    (hh0 : h 0 = 0) (hh1 : h 1 = 1) (hcl : IsClosed (h '' G)) :
    ∃ H : ℝ → ℝ, StrictMonoOn H (Icc 0 1) ∧ H '' Icc 0 1 = Icc 0 1 ∧ EqOn H h G ∧
      ContinuousOn H (Icc 0 1) := by
  set lo : ℝ → ℝ := fun t => sSup (G ∩ Iic t) with hlo_def
  set hi : ℝ → ℝ := fun t => sInf (G ∩ Ici t) with hhi_def
  set H : ℝ → ℝ := fun t =>
    h (lo t) + (t - lo t) * (h (hi t) - h (lo t)) / (hi t - lo t) with hH_def
  have hmonoG : MonotoneOn h G := hmono.monotoneOn
  have hbddA : ∀ t : ℝ, BddAbove (G ∩ Iic t) := fun t => ⟨t, fun _ hs => hs.2⟩
  have hbddB : ∀ t : ℝ, BddBelow (G ∩ Ici t) := fun t => ⟨t, fun _ hs => hs.2⟩
  have hlo_mem : ∀ t ∈ Icc (0 : ℝ) 1, lo t ∈ G ∧ lo t ≤ t := fun t ht =>
    (hG.inter isClosed_Iic).csSup_mem ⟨0, h0, ht.1⟩ (hbddA t)
  have hhi_mem : ∀ t ∈ Icc (0 : ℝ) 1, hi t ∈ G ∧ t ≤ hi t := fun t ht =>
    (hG.inter isClosed_Ici).csInf_mem ⟨1, h1, ht.2⟩ (hbddB t)
  have hlo_ge : ∀ t : ℝ, ∀ s ∈ G, s ≤ t → s ≤ lo t := fun t s hs hst =>
    le_csSup (hbddA t) ⟨hs, hst⟩
  have hhi_le : ∀ t : ℝ, ∀ s ∈ G, t ≤ s → hi t ≤ s := fun t s hs hst =>
    csInf_le (hbddB t) ⟨hs, hst⟩
  have hH_of_mem : ∀ t ∈ G, H t = h t := by
    intro t ht
    have htI := hGI ht
    have hl : lo t = t := le_antisymm (hlo_mem t htI).2 (hlo_ge t t ht le_rfl)
    have hr : hi t = t := le_antisymm (hhi_le t t ht le_rfl) (hhi_mem t htI).2
    simp only [hH_def, hl, hr, sub_self, zero_mul, zero_div, add_zero]
  have hgap : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ G →
      lo t < t ∧ t < hi t ∧ ∀ s ∈ G, s ≤ lo t ∨ hi t ≤ s := by
    intro t ht htG
    have hl := hlo_mem t ht
    have hr := hhi_mem t ht
    refine ⟨lt_of_le_of_ne hl.2 fun he => htG (he ▸ hl.1),
      lt_of_le_of_ne hr.2 fun he => htG (he.symm ▸ hr.1), fun s hs => ?_⟩
    rcases le_total s t with hst | hst
    · exact Or.inl (hlo_ge t s hs hst)
    · exact Or.inr (hhi_le t s hs hst)
  have hH_between : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ G → h (lo t) < H t ∧ H t < h (hi t) := by
    intro t ht htG
    obtain ⟨hlt, hth, -⟩ := hgap t ht htG
    have hd : 0 < hi t - lo t := by linarith
    have hc : 0 < h (hi t) - h (lo t) :=
      sub_pos.mpr (hmono (hlo_mem t ht).1 (hhi_mem t ht).1 (hlt.trans hth))
    have hpos : 0 < (t - lo t) * (h (hi t) - h (lo t)) / (hi t - lo t) :=
      div_pos (mul_pos (by linarith) hc) hd
    have hlt1 : (t - lo t) * (h (hi t) - h (lo t)) / (hi t - lo t) < h (hi t) - h (lo t) := by
      rw [div_lt_iff₀ hd]
      nlinarith
    constructor
    · change h (lo t) < h (lo t) + _
      linarith
    · change h (lo t) + _ < h (hi t)
      linarith
  have hsame : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ G → ∀ t' ∈ Ioo (lo t) (hi t),
      lo t' = lo t ∧ hi t' = hi t := by
    intro t ht htG t' ht'
    obtain ⟨-, -, hsep⟩ := hgap t ht htG
    have hloG := (hlo_mem t ht).1
    have hhiG := (hhi_mem t ht).1
    have ht'I : t' ∈ Icc (0 : ℝ) 1 :=
      ⟨(hGI hloG).1.trans ht'.1.le, ht'.2.le.trans (hGI hhiG).2⟩
    have h1 := hlo_mem t' ht'I
    have h2 := hhi_mem t' ht'I
    constructor
    · rcases hsep (lo t') h1.1 with h3 | h3
      · exact le_antisymm h3 (hlo_ge t' (lo t) hloG ht'.1.le)
      · exact absurd (h3.trans h1.2) (not_le.mpr ht'.2)
    · rcases hsep (hi t') h2.1 with h3 | h3
      · exact absurd (h3.trans_lt ht'.1) (not_lt.mpr h2.2)
      · exact le_antisymm (hhi_le t' (hi t) hhiG ht'.2.le) h3
  have hstrict : StrictMonoOn H (Icc 0 1) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    by_cases g₁ : t₁ ∈ G <;> by_cases g₂ : t₂ ∈ G
    · rw [hH_of_mem t₁ g₁, hH_of_mem t₂ g₂]
      exact hmono g₁ g₂ hlt
    · calc H t₁ = h t₁ := hH_of_mem t₁ g₁
        _ ≤ h (lo t₂) := hmonoG g₁ (hlo_mem t₂ ht₂).1 (hlo_ge t₂ t₁ g₁ hlt.le)
        _ < H t₂ := (hH_between t₂ ht₂ g₂).1
    · calc H t₁ < h (hi t₁) := (hH_between t₁ ht₁ g₁).2
        _ ≤ h t₂ := hmonoG (hhi_mem t₁ ht₁).1 g₂ (hhi_le t₁ t₂ g₂ hlt.le)
        _ = H t₂ := (hH_of_mem t₂ g₂).symm
    · by_cases hin : t₂ < hi t₁
      · obtain ⟨hlt₁, hth₁, -⟩ := hgap t₁ ht₁ g₁
        obtain ⟨hl, hh⟩ := hsame t₁ ht₁ g₁ t₂ ⟨hlt₁.trans hlt, hin⟩
        have hd : 0 < hi t₁ - lo t₁ := by linarith
        have hc : 0 < h (hi t₁) - h (lo t₁) :=
          sub_pos.mpr (hmono (hlo_mem t₁ ht₁).1 (hhi_mem t₁ ht₁).1 (hlt₁.trans hth₁))
        change h (lo t₁) + (t₁ - lo t₁) * (h (hi t₁) - h (lo t₁)) / (hi t₁ - lo t₁) <
          h (lo t₂) + (t₂ - lo t₂) * (h (hi t₂) - h (lo t₂)) / (hi t₂ - lo t₂)
        rw [hl, hh]
        have hmul : (t₁ - lo t₁) * (h (hi t₁) - h (lo t₁)) <
            (t₂ - lo t₁) * (h (hi t₁) - h (lo t₁)) :=
          mul_lt_mul_of_pos_right (by linarith) hc
        have := div_lt_div_of_pos_right hmul hd
        linarith
      · rw [not_lt] at hin
        calc H t₁ < h (hi t₁) := (hH_between t₁ ht₁ g₁).2
          _ ≤ h (lo t₂) := hmonoG (hhi_mem t₁ ht₁).1 (hlo_mem t₂ ht₂).1
              (hlo_ge t₂ (hi t₁) (hhi_mem t₁ ht₁).1 hin)
          _ < H t₂ := (hH_between t₂ ht₂ g₂).1
  have hmaps : MapsTo H (Icc 0 1) (Icc 0 1) := by
    intro t ht
    by_cases htG : t ∈ G
    · rw [hH_of_mem t htG]
      exact ⟨hh0 ▸ hmonoG h0 htG (hGI htG).1, hh1 ▸ hmonoG htG h1 (hGI htG).2⟩
    · obtain ⟨hlow, hup⟩ := hH_between t ht htG
      have hloG := (hlo_mem t ht).1
      have hhiG := (hhi_mem t ht).1
      have e1 : 0 ≤ h (lo t) := hh0 ▸ hmonoG h0 hloG (hGI hloG).1
      have e2 : h (hi t) ≤ 1 := hh1 ▸ hmonoG hhiG h1 (hGI hhiG).2
      exact ⟨by linarith, by linarith⟩
  have hsurj : SurjOn H (Icc 0 1) (Icc 0 1) := by
    intro y hy
    have hbA : BddAbove (h '' G ∩ Iic y) := ⟨y, fun _ hs => hs.2⟩
    have hbB : BddBelow (h '' G ∩ Ici y) := ⟨y, fun _ hs => hs.2⟩
    have hc := (hcl.inter isClosed_Iic).csSup_mem ⟨0, ⟨0, h0, hh0⟩, hy.1⟩ hbA
    have hd := (hcl.inter isClosed_Ici).csInf_mem ⟨1, ⟨1, h1, hh1⟩, hy.2⟩ hbB
    set c := sSup (h '' G ∩ Iic y) with hc_def
    set d := sInf (h '' G ∩ Ici y) with hd_def
    have hcge : ∀ z ∈ h '' G, z ≤ y → z ≤ c := fun z hz hzy => le_csSup hbA ⟨hz, hzy⟩
    have hdle : ∀ z ∈ h '' G, y ≤ z → d ≤ z := fun z hz hzy => csInf_le hbB ⟨hz, hzy⟩
    obtain ⟨α, hαG, hαc⟩ := hc.1
    obtain ⟨β, hβG, hβd⟩ := hd.1
    by_cases hyc : c = y
    · exact ⟨α, hGI hαG, by rw [hH_of_mem α hαG, hαc, hyc]⟩
    by_cases hyd : d = y
    · exact ⟨β, hGI hβG, by rw [hH_of_mem β hβG, hβd, hyd]⟩
    have hcy : c < y := lt_of_le_of_ne hc.2 hyc
    have hyd' : y < d := lt_of_le_of_ne hd.2 (Ne.symm hyd)
    have hαβ : α < β := (hmono.lt_iff_lt hαG hβG).mp (by rw [hαc, hβd]; linarith)
    have hnone : ∀ s ∈ G, s ≤ α ∨ β ≤ s := by
      intro s hs
      by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      have e1 : c < h s := hαc ▸ hmono hαG hs hcon.1
      have e2 : h s < d := hβd ▸ hmono hs hβG hcon.2
      rcases le_total (h s) y with hsy | hsy
      · exact absurd (hcge (h s) ⟨s, hs, rfl⟩ hsy) (not_le.mpr e1)
      · exact absurd (hdle (h s) ⟨s, hs, rfl⟩ hsy) (not_le.mpr e2)
    have hdc : 0 < d - c := by linarith
    have hβα : 0 < β - α := by linarith
    set t := α + (y - c) * (β - α) / (d - c) with ht_def
    have hfrac : 0 < (y - c) * (β - α) / (d - c) :=
      div_pos (mul_pos (by linarith) hβα) hdc
    have hfrac' : (y - c) * (β - α) / (d - c) < β - α := by
      rw [div_lt_iff₀ hdc]
      nlinarith
    have hαt : α < t := by linarith
    have htβ : t < β := by linarith
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨(hGI hαG).1.trans hαt.le, htβ.le.trans (hGI hβG).2⟩
    have htG : t ∉ G := fun htG => (hnone t htG).elim (fun e => absurd e (not_le.mpr hαt))
      (fun e => absurd e (not_le.mpr htβ))
    have hlo : lo t = α := by
      have e1 : α ≤ lo t := hlo_ge t α hαG hαt.le
      have e2 := hlo_mem t htI
      rcases hnone (lo t) e2.1 with e3 | e3
      · exact le_antisymm e3 e1
      · exact absurd (e3.trans e2.2) (not_le.mpr htβ)
    have hhi : hi t = β := by
      have e1 : hi t ≤ β := hhi_le t β hβG htβ.le
      have e2 := hhi_mem t htI
      rcases hnone (hi t) e2.1 with e3 | e3
      · exact absurd (e2.2.trans e3) (not_le.mpr hαt)
      · exact le_antisymm e1 e3
    refine ⟨t, htI, ?_⟩
    change h (lo t) + (t - lo t) * (h (hi t) - h (lo t)) / (hi t - lo t) = y
    rw [hlo, hhi, hαc, hβd]
    have hta : t - α = (y - c) * (β - α) / (d - c) := by rw [ht_def]; ring
    rw [hta]
    field_simp
    ring
  have himage : H '' Icc 0 1 = Icc 0 1 := Subset.antisymm hmaps.image_subset hsurj
  refine ⟨H, hstrict, himage, hH_of_mem, ?_⟩
  let Hs : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun t => ⟨H t, hmaps t.2⟩
  have hHs : StrictMono Hs := fun a b hab => hstrict a.2 b.2 hab
  have hHsurj : Function.Surjective Hs := by
    intro y
    obtain ⟨t, ht, hty⟩ := hsurj y.2
    exact ⟨⟨t, ht⟩, Subtype.ext hty⟩
  have hcont : Continuous Hs := (StrictMono.orderIsoOfSurjective Hs hHs hHsurj).continuous
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp hcont

theorem strictMonoOn_or_strictAntiOn_of_between {T : Set ℝ} {g : ℝ → ℝ} (hinj : InjOn g T)
    (hbtw : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a < b → b < c →
      (g a < g b ∧ g b < g c) ∨ (g c < g b ∧ g b < g a)) :
    StrictMonoOn g T ∨ StrictAntiOn g T := by
  have tri : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u < v → v < w →
      (g u < g v ↔ g u < g w) ∧ (g v < g w ↔ g u < g w) := by
    intro u hu v hv w hw huv hvw
    rcases hbtw u hu v hv w hw huv hvw with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨iff_of_true e1 (e1.trans e2), iff_of_true e2 (e1.trans e2)⟩
    · exact ⟨iff_of_false (not_lt.mpr e2.le) (not_lt.mpr (e1.trans e2).le),
        iff_of_false (not_lt.mpr e1.le) (not_lt.mpr (e1.trans e2).le)⟩
  have extL : ∀ u ∈ T, ∀ v ∈ T, ∀ u' ∈ T, u' ≤ u → u < v → (g u < g v ↔ g u' < g v) := by
    intro u hu v hv u' hu' hle hlt
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · exact Iff.rfl
    · exact (tri u' hu' u hu v hv hlt' hlt).2
  have extR : ∀ u ∈ T, ∀ v ∈ T, ∀ v' ∈ T, v ≤ v' → u < v → (g u < g v ↔ g u < g v') := by
    intro u hu v hv v' hv' hle hlt
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · exact Iff.rfl
    · exact (tri u hu v hv v' hv' hlt hlt').1
  have key : ∀ a ∈ T, ∀ b ∈ T, ∀ x ∈ T, ∀ y ∈ T, a < b → x < y →
      (g a < g b ↔ g x < g y) := by
    intro a ha b hb x hx y hy hab hxy
    have hL : min a x ∈ T := by
      rcases min_choice a x with e | e <;> rw [e] <;> assumption
    have hR : max b y ∈ T := by
      rcases max_choice b y with e | e <;> rw [e] <;> assumption
    have e1 := extL a ha b hb (min a x) hL (min_le_left a x) hab
    have e2 := extR (min a x) hL b hb (max b y) hR (le_max_left b y)
      ((min_le_left a x).trans_lt hab)
    have e3 := extL x hx y hy (min a x) hL (min_le_right a x) hxy
    have e4 := extR (min a x) hL y hy (max b y) hR (le_max_right b y)
      ((min_le_right a x).trans_lt hxy)
    exact (e1.trans e2).trans (e3.trans e4).symm
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnm, hna⟩ := hcon
  simp only [StrictMonoOn, StrictAntiOn, not_forall, not_lt] at hnm hna
  obtain ⟨a, ha, b, hb, hab, hba⟩ := hnm
  obtain ⟨x, hx, y, hy, hxy, hxy'⟩ := hna
  have hba' : g b < g a := lt_of_le_of_ne hba fun e => (ne_of_lt hab) (hinj ha hb e.symm)
  have hxy'' : g x < g y := lt_of_le_of_ne hxy' fun e => (ne_of_lt hxy) (hinj hx hy e)
  exact (not_lt.mpr hba'.le) ((key a ha b hb x hx y hy hab hxy).mpr hxy'')

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/IntervalOrderExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/JordanRelativeMatching.lean ======
section


open Set Topology Schoenflies unitInterval

namespace DifferentialGeometry.Topology.PlanarJordan

theorem exists_isArcBetween_sdiff_subset_inside {K : Set Plane} (hK : IsJordanCurve K)
    {p q : Plane} (hp : p ∈ K) (hq : q ∈ K) (hpq : p ≠ q) :
    ∃ P : Set Plane, IsArcBetween P p q ∧ P \ {p, q} ⊆ inside K := by
  obtain ⟨e, he, -⟩ := Homeomorph.exists_isPLSphere_image_eqOn_compl_of_isJordanCurve hK
    isOpen_univ (subset_univ K)
  have hD := PiecewiseLinear.isPLBall_closure_inside_of_isPLSphere_one he
  have hfr : frontier (closure (inside (e '' K))) = e '' K :=
    frontier_closure_inside (isJordanCurve_image e hK)
  have hep : e p ∈ frontier (closure (inside (e '' K))) := by
    rw [hfr]
    exact mem_image_of_mem e hp
  have heq : e q ∈ frontier (closure (inside (e '' K))) := by
    rw [hfr]
    exact mem_image_of_mem e hq
  obtain ⟨A, hA⟩ := hD.exists_isCrosscut hep heq (e.injective.ne hpq)
  refine ⟨e.symm '' A, ?_, ?_⟩
  · simpa only [Homeomorph.symm_apply_apply] using isArcBetween_image e.symm hA.arc
  · rintro _ ⟨⟨z, hz, rfl⟩, hzpq⟩
    have hz' : z ∈ A \ {e p, e q} := by
      refine ⟨hz, ?_⟩
      rintro (h | h)
      · exact hzpq (Or.inl (by rw [h, Homeomorph.symm_apply_apply]))
      · exact hzpq (Or.inr (mem_singleton_iff.mpr
          (by rw [mem_singleton_iff.mp h, Homeomorph.symm_apply_apply])))
    have hin := hA.sdiff_subset hz'
    rw [hfr, ← image_inside] at hin
    obtain ⟨w, hw, hwz⟩ := hin
    rw [← hwz, Homeomorph.symm_apply_apply]
    exact hw

theorem isCutPair_of_isLoop {f : ℝ → Plane} (hf : IsLoop f) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) :
    IsCutPair (f '' I) (f 0) (f q) (f '' Icc 0 q) (f '' Icc 0 0 ∪ f '' Icc q 1) := by
  have hqI : q ∈ I := ⟨hq0.le, hq1.le⟩
  exact ⟨hf.middle_IsArcBetween zero_mem_I hqI hq1.ne hq0,
    (hf.outside_IsArcBetween zero_mem_I hqI zero_ne_one hq1.ne hq0).reverse,
    IsLoop.pieces_cover zero_mem_I hqI,
    hf.pieces_meet_at_ends zero_mem_I hqI zero_ne_one hq1.ne hq0⟩

theorem false_of_isCutPair_of_inside_subset {S J S₁ S₂ A₁ A₂ : Set Plane}
    {y₁ y₂ y₃ y₄ : Plane} (hS : IsJordanCurve S) (hJ : IsJordanCurve J)
    (hSJ : inside S ⊆ inside J) (hcutS : IsCutPair S y₁ y₂ S₁ S₂)
    (hcutJ : IsCutPair J y₁ y₂ A₁ A₂) (h₃S : y₃ ∈ S₁) (h₄S : y₄ ∈ S₁)
    (h₃ : y₃ ∈ A₁ \ {y₁, y₂}) (h₄ : y₄ ∈ A₂ \ {y₁, y₂}) : False := by
  have h₁₂ : y₁ ≠ y₂ := by
    obtain ⟨f, -, hi, -, hf0, hf1⟩ := hcutS.fst
    intro h
    exact zero_ne_one (hi zero_mem_I one_mem_I (hf0.trans (h.trans hf1.symm)))
  have h₃₄ : y₃ ≠ y₄ := by
    rintro rfl
    exact h₃.2 (hcutJ.inter_eq.subset ⟨h₃.1, h₄.1⟩)
  obtain ⟨P, hP, hPS⟩ := exists_isArcBetween_sdiff_subset_inside hS
    (hcutS.fst_subset hcutS.fst.left_mem) (hcutS.fst_subset hcutS.fst.right_mem) h₁₂
  obtain ⟨hcover, -, -, -⟩ := crosscut_regions hS hP hcutS hPS
  obtain ⟨Q, hQ, hQK⟩ := exists_isArcBetween_sdiff_subset_inside
    (isJordanCurve_cut_arc_union hP hcutS hPS) (Or.inl h₃S) (Or.inl h₄S) h₃₄
  have hQS : Q \ {y₃, y₄} ⊆ inside S \ P := fun z hz => by
    rw [hcover]
    exact Or.inl (hQK hz)
  have hQJ : Q \ {y₃, y₄} ⊆ inside J \ P := fun z hz => ⟨hSJ (hQS hz).1, (hQS hz).2⟩
  have hPJ : P \ {y₁, y₂} ⊆ inside J := hPS.trans hSJ
  have hside₂ := arc_diff_subset_crosscut_side hJ hP hcutJ.symm hPJ hQ hQJ h₄
  have hQJ' : Q \ {y₄, y₃} ⊆ inside J \ P := by
    rw [pair_comm]
    exact hQJ
  have hside₁ := arc_diff_subset_crosscut_side hJ hP hcutJ hPJ hQ.reverse hQJ' h₃
  obtain ⟨-, hdis, -, -⟩ := crosscut_regions hJ hP hcutJ hPJ
  obtain ⟨z, hzQ, hz⟩ := not_subset.mp hQ.not_subset_pair
  have hz' : z ∉ ({y₄, y₃} : Set Plane) := by
    rw [pair_comm]
    exact hz
  exact disjoint_left.mp hdis (hside₁ ⟨hzQ, hz'⟩) (hside₂ ⟨hzQ, hz⟩)

theorem not_lt_lt_of_isLoop_of_inside_subset {γ τ : ℝ → Plane} (hγ : IsLoop γ)
    (hτ : IsLoop τ) (hSJ : inside (γ '' I) ⊆ inside (τ '' I)) (h0 : γ 0 = τ 0)
    {q c d q' c' d' : ℝ} (hc : 0 < c) (hcq : c < q) (hqd : q < d) (hd : d < 1)
    (hq' : q' ∈ Ioo (0 : ℝ) 1) (hc' : c' ∈ Ioo (0 : ℝ) 1) (hd' : d' ∈ Ioo (0 : ℝ) 1)
    (heq : γ q' = τ q) (hec : γ c' = τ c) (hed : γ d' = τ d) :
    ¬ (c' < q' ∧ d' < q') ∧ ¬ (q' < c' ∧ q' < d') := by
  have hS : IsJordanCurve (γ '' I) := ⟨γ, hγ, rfl⟩
  have hJ : IsJordanCurve (τ '' I) := ⟨τ, hτ, rfl⟩
  have hcutJ := isCutPair_of_isLoop hτ (hc.trans hcq) (hqd.trans hd)
  have hcutS := isCutPair_of_isLoop hγ hq'.1 hq'.2
  rw [h0, heq] at hcutS
  have hne : ∀ {x y : ℝ}, x ∈ Ico (0 : ℝ) 1 → y ∈ Ico (0 : ℝ) 1 → x ≠ y → τ x ≠ τ y :=
    fun hx hy hxy h => hxy (hτ.injOn hx hy h)
  have h₃ : τ c ∈ τ '' Icc 0 q \ {τ 0, τ q} := by
    refine ⟨⟨c, ⟨hc.le, hcq.le⟩, rfl⟩, ?_⟩
    rintro (h | h)
    · exact hne ⟨hc.le, by linarith⟩ ⟨le_rfl, zero_lt_one⟩ hc.ne' h
    · exact hne ⟨hc.le, by linarith⟩ ⟨by linarith, by linarith⟩ hcq.ne (mem_singleton_iff.mp h)
  have h₄ : τ d ∈ (τ '' Icc 0 0 ∪ τ '' Icc q 1) \ {τ 0, τ q} := by
    refine ⟨Or.inr ⟨d, ⟨hqd.le, hd.le⟩, rfl⟩, ?_⟩
    rintro (h | h)
    · exact hne ⟨by linarith, hd⟩ ⟨le_rfl, zero_lt_one⟩ (show (0 : ℝ) < d by linarith).ne' h
    · exact hne ⟨by linarith, hd⟩ ⟨by linarith, by linarith⟩ hqd.ne' (mem_singleton_iff.mp h)
  constructor
  · rintro ⟨h1, h2⟩
    have e3 : τ c ∈ γ '' Icc 0 q' := by
      rw [← hec]
      exact ⟨c', ⟨hc'.1.le, h1.le⟩, rfl⟩
    have e4 : τ d ∈ γ '' Icc 0 q' := by
      rw [← hed]
      exact ⟨d', ⟨hd'.1.le, h2.le⟩, rfl⟩
    exact false_of_isCutPair_of_inside_subset hS hJ hSJ hcutS hcutJ e3 e4 h₃ h₄
  · rintro ⟨h1, h2⟩
    have e3 : τ c ∈ γ '' Icc 0 0 ∪ γ '' Icc q' 1 := by
      rw [← hec]
      exact Or.inr ⟨c', ⟨h1.le, hc'.2.le⟩, rfl⟩
    have e4 : τ d ∈ γ '' Icc 0 0 ∪ γ '' Icc q' 1 := by
      rw [← hed]
      exact Or.inr ⟨d', ⟨h2.le, hd'.2.le⟩, rfl⟩
    exact false_of_isCutPair_of_inside_subset hS hJ hSJ hcutS.symm hcutJ e3 e4 h₃ h₄

theorem invFunOn_isLoop {τ : ℝ → Plane} (hτ : IsLoop τ) {x : Plane} (hx : x ∈ τ '' I) :
    Function.invFunOn τ (Ico 0 1) x ∈ Ico (0 : ℝ) 1 ∧
      τ (Function.invFunOn τ (Ico 0 1) x) = x := by
  obtain ⟨u, hu, hu1, rfl⟩ := hτ.parameter_before_finish hx
  have hex : ∃ a ∈ Ico (0 : ℝ) 1, τ a = τ u := ⟨u, ⟨hu.1, hu.2.lt_of_ne hu1⟩, rfl⟩
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

theorem invFunOn_isLoop_apply {τ : ℝ → Plane} (hτ : IsLoop τ) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : Function.invFunOn τ (Ico 0 1) (τ t) = t := by
  have h := invFunOn_isLoop hτ ⟨t, Ico_subset_Icc_self ht, rfl⟩
  exact hτ.injOn h.1 ht h.2

theorem continuousOn_image_of_continuousOn_comp {X : Type*} [TopologicalSpace X]
    {γ : ℝ → Plane} (hγ : ContinuousOn γ I) {g : Plane → X} (hg : ContinuousOn (g ∘ γ) I) :
    ContinuousOn g (γ '' I) := by
  rw [continuousOn_iff_isClosed]
  intro K hK
  refine ⟨γ '' (I ∩ (g ∘ γ) ⁻¹' K), ?_, ?_⟩
  · have hc : IsCompact (I ∩ (g ∘ γ) ⁻¹' K) :=
      isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc hK)
        inter_subset_left
    exact (hc.image_of_continuousOn (hγ.mono inter_subset_left)).isClosed
  · ext x
    constructor
    · rintro ⟨hxK, t, ht, rfl⟩
      exact ⟨⟨t, ⟨ht, hxK⟩, rfl⟩, ⟨t, ht, rfl⟩⟩
    · rintro ⟨⟨t, ⟨ht, htK⟩, rfl⟩, -⟩
      exact ⟨htK, t, ht, rfl⟩

theorem isLoop_comp_one_sub {τ : ℝ → Plane} (hτ : IsLoop τ) : IsLoop fun s => τ (1 - s) where
  continuousOn := by
    have hmaps : MapsTo (fun s : ℝ => 1 - s) I I := by
      intro s hs
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact hτ.continuousOn.comp (by fun_prop : ContinuousOn (fun s : ℝ => 1 - s) I) hmaps
  closes := by
    simp only [sub_zero, sub_self]
    exact hτ.closes.symm
  injOn := by
    intro s hs t ht hst'
    have hst : τ (1 - s) = τ (1 - t) := hst'
    have key : ∀ u ∈ Ico (0 : ℝ) 1, 0 < u → τ (1 - u) ≠ τ 1 := by
      intro u hu hu0 h
      have h' : 1 - u = 0 :=
        hτ.injOn ⟨by linarith [hu.2], by linarith⟩ ⟨le_rfl, zero_lt_one⟩ (h.trans hτ.closes.symm)
      linarith [hu.2]
    rcases eq_or_lt_of_le hs.1 with e | hs0 <;> rcases eq_or_lt_of_le ht.1 with e' | ht0
    · rw [← e, ← e']
    · rw [← e, sub_zero] at hst
      exact absurd hst.symm (key t ht ht0)
    · rw [← e', sub_zero] at hst
      exact absurd hst (key s hs hs0)
    · have h := hτ.injOn ⟨by linarith [hs.2], by linarith⟩ ⟨by linarith [ht.2], by linarith⟩ hst
      linarith

theorem image_comp_one_sub (τ : ℝ → Plane) : (fun s => τ (1 - s)) '' I = τ '' I := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp only [sub_sub_cancel]⟩

theorem exists_isLoop_image_eq_zero {J : Set Plane} (hJ : IsJordanCurve J) {x : Plane}
    (hx : x ∈ J) : ∃ τ : ℝ → Plane, IsLoop τ ∧ τ '' I = J ∧ τ 0 = x := by
  obtain ⟨u, hu, v, hv, huv⟩ := hJ.exists_ne
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ J, x ≠ y := by
    by_cases hxu : x = u
    · refine ⟨v, hv, ?_⟩
      rw [hxu]
      exact huv
    · exact ⟨u, hu, hxu⟩
  obtain ⟨A, B, hcut⟩ := exists_isCutPair hJ hx hy hxy
  obtain ⟨a, hac, hai, ha, ha0, ha1⟩ := hcut.fst
  obtain ⟨b, hbc, hbi, hb, hb0, hb1⟩ := hcut.snd.reverse
  have hmid : a 1 = b 0 := by rw [ha1, hb0]
  refine ⟨concatenate a b, IsLoop.concatenate hac hai hbc hbi hmid (by rw [hb1, ha0]) ?_,
    ?_, ?_⟩
  · intro z hza hzb
    rw [ha] at hza
    rw [hb] at hzb
    have hz := hcut.inter_eq.subset ⟨hza, hzb⟩
    rw [ha0, ha1]
    exact hz
  · rw [image_concatenate hmid, ha, hb, hcut.union_eq]
  · rw [concatenate_zero, ha0]

theorem continuousOn_injOn_image_of_isLoop_of_strictMonoOn {γ τ : ℝ → Plane} (hγ : IsLoop γ)
    (hτ : IsLoop τ) {H : ℝ → ℝ} (hHc : ContinuousOn H I) (hHm : StrictMonoOn H I)
    (hHI : H '' I = I) (hH0 : H 0 = 0) (hH1 : H 1 = 1) :
    ContinuousOn (fun x => τ (H (Function.invFunOn γ (Ico 0 1) x))) (γ '' I) ∧
      InjOn (fun x => τ (H (Function.invFunOn γ (Ico 0 1) x))) (γ '' I) ∧
      (fun x => τ (H (Function.invFunOn γ (Ico 0 1) x))) '' (γ '' I) = τ '' I := by
  have hmapsH : MapsTo H I I := fun t ht => hHI ▸ mem_image_of_mem H ht
  have hcomp : EqOn ((fun x => τ (H (Function.invFunOn γ (Ico 0 1) x))) ∘ γ) (τ ∘ H) I := by
    intro t ht
    rcases eq_or_ne t 1 with rfl | ht1
    · change τ (H (Function.invFunOn γ (Ico 0 1) (γ 1))) = τ (H 1)
      rw [← hγ.closes, invFunOn_isLoop_apply hγ ⟨le_rfl, zero_lt_one⟩, hH0, hH1, hτ.closes]
    · change τ (H (Function.invFunOn γ (Ico 0 1) (γ t))) = τ (H t)
      rw [invFunOn_isLoop_apply hγ ⟨ht.1, ht.2.lt_of_ne ht1⟩]
  have hlt1 : ∀ t ∈ Ico (0 : ℝ) 1, H t ∈ Ico (0 : ℝ) 1 := by
    intro t ht
    have h := hHm (Ico_subset_Icc_self ht) one_mem_I ht.2
    rw [hH1] at h
    exact ⟨(hmapsH (Ico_subset_Icc_self ht)).1, h⟩
  refine ⟨?_, ?_, ?_⟩
  · exact continuousOn_image_of_continuousOn_comp hγ.continuousOn
      ((hτ.continuousOn.comp hHc hmapsH).congr hcomp)
  · intro x hx y hy hxy
    obtain ⟨t, ht, ht1, rfl⟩ := hγ.parameter_before_finish hx
    obtain ⟨s, hs, hs1, rfl⟩ := hγ.parameter_before_finish hy
    have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.lt_of_ne ht1⟩
    have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, hs.2.lt_of_ne hs1⟩
    simp only [invFunOn_isLoop_apply hγ ht', invFunOn_isLoop_apply hγ hs'] at hxy
    have h := hτ.injOn (hlt1 t ht') (hlt1 s hs') hxy
    rw [hHm.injOn.eq_iff ht hs] at h
    rw [h]
  · rw [← image_comp, hcomp.image_eq, image_comp, hHI]

theorem exists_matching_of_isLoop_of_strictMono {γ τ : ℝ → Plane} (hγ : IsLoop γ)
    (hτ : IsLoop τ) (h0 : γ 0 = τ 0)
    (hmono : ∀ t₁ ∈ Ioo (0 : ℝ) 1, γ t₁ ∈ τ '' I → ∀ t₂ ∈ Ioo (0 : ℝ) 1, γ t₂ ∈ τ '' I →
      t₁ < t₂ → Function.invFunOn τ (Ico 0 1) (γ t₁) < Function.invFunOn τ (Ico 0 1) (γ t₂)) :
    ∃ f : Plane → Plane, ContinuousOn f (γ '' I) ∧ InjOn f (γ '' I) ∧
      f '' (γ '' I) = τ '' I ∧ ∀ x ∈ γ '' I ∩ τ '' I, f x = x := by
  set k := Function.invFunOn τ (Ico 0 1) with hk
  set G : Set ℝ := I ∩ γ ⁻¹' (τ '' I) with hG
  set hh : ℝ → ℝ := fun t => if t = 1 then 1 else k (γ t) with hhh
  have hJc : IsClosed (τ '' I) := (isCompact_Icc.image_of_continuousOn hτ.continuousOn).isClosed
  have hSc : IsClosed (γ '' I) := (isCompact_Icc.image_of_continuousOn hγ.continuousOn).isClosed
  have hGc : IsClosed G := hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hJc
  have hGI : G ⊆ Icc 0 1 := inter_subset_left
  have hγ1 : γ 1 = γ 0 := hγ.closes.symm
  have hτ1 : τ 1 = τ 0 := hτ.closes.symm
  have h0G : (0 : ℝ) ∈ G :=
    ⟨zero_mem_I, by rw [mem_preimage, h0]; exact mem_image_of_mem τ zero_mem_I⟩
  have h1G : (1 : ℝ) ∈ G :=
    ⟨one_mem_I, by rw [mem_preimage, hγ1, h0]; exact mem_image_of_mem τ zero_mem_I⟩
  have hkey : ∀ t ∈ G, t ≠ 1 → hh t ∈ Ico (0 : ℝ) 1 ∧ τ (hh t) = γ t := by
    intro t ht ht1
    simp only [hhh, ite_eq_right ht1]
    exact invFunOn_isLoop hτ ht.2
  have hh0 : hh 0 = 0 := by
    have e := hkey 0 h0G zero_ne_one
    exact hτ.injOn e.1 ⟨le_rfl, zero_lt_one⟩ (e.2.trans h0)
  have hh1 : hh 1 = 1 := by simp [hhh]
  have hinner : ∀ t ∈ G, t ∈ Ioo (0 : ℝ) 1 → hh t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht ht'
    obtain ⟨e1, e2⟩ := hkey t ht ht'.2.ne
    refine ⟨lt_of_le_of_ne e1.1 fun e => ?_, e1.2⟩
    have h : γ t = γ 0 := by rw [← e2, ← e, h0]
    exact ht'.1.ne' (hγ.injOn ⟨ht'.1.le, ht'.2⟩ ⟨le_rfl, zero_lt_one⟩ h)
  have hstrict : StrictMonoOn hh G := by
    intro t₁ ht₁ t₂ ht₂ hlt
    rcases eq_or_lt_of_le ht₁.1.1 with e | hpos₁
    · subst e
      rw [hh0]
      rcases eq_or_lt_of_le ht₂.1.2 with e' | hlt₂
      · rw [e', hh1]
        exact zero_lt_one
      · exact (hinner t₂ ht₂ ⟨hlt, hlt₂⟩).1
    · rcases eq_or_lt_of_le ht₂.1.2 with e' | hlt₂
      · rw [e', hh1]
        exact (hinner t₁ ht₁ ⟨hpos₁, hlt.trans_le ht₂.1.2⟩).2
      · have ht₁' : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨hpos₁, hlt.trans hlt₂⟩
        have ht₂' : t₂ ∈ Ioo (0 : ℝ) 1 := ⟨hpos₁.trans hlt, hlt₂⟩
        simp only [hhh, ite_eq_right ht₁'.2.ne, ite_eq_right hlt₂.ne]
        exact hmono t₁ ht₁' ht₁.2 t₂ ht₂' ht₂.2 hlt
  have himage : hh '' G = I ∩ τ ⁻¹' (γ '' I) := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases eq_or_ne t 1 with rfl | ht1
      · rw [hh1]
        refine ⟨one_mem_I, ?_⟩
        rw [mem_preimage, hτ1, ← h0]
        exact mem_image_of_mem γ zero_mem_I
      · obtain ⟨e1, e2⟩ := hkey t ht ht1
        refine ⟨Ico_subset_Icc_self e1, ?_⟩
        rw [mem_preimage, e2]
        exact mem_image_of_mem γ ht.1
    · rintro ⟨hs, hsS⟩
      rcases eq_or_ne s 1 with rfl | hs1
      · exact ⟨1, h1G, hh1⟩
      · have hsS' : τ s ∈ γ '' I := hsS
        obtain ⟨t, ht, ht1, hts⟩ := hγ.parameter_before_finish hsS'
        have htG : t ∈ G := ⟨ht, by rw [mem_preimage, hts]; exact mem_image_of_mem τ hs⟩
        obtain ⟨e1, e2⟩ := hkey t htG ht1
        exact ⟨t, htG, hτ.injOn e1 ⟨hs.1, hs.2.lt_of_ne hs1⟩ (e2.trans hts)⟩
  have hGc' : IsClosed (hh '' G) := by
    rw [himage]
    exact hτ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hSc
  obtain ⟨H, hHm, hHI, hHeq, hHc⟩ :=
    exists_strictMonoOn_Icc_extension hGc hGI h0G h1G hstrict hh0 hh1 hGc'
  have hH0 : H 0 = 0 := (hHeq h0G).trans hh0
  have hH1 : H 1 = 1 := (hHeq h1G).trans hh1
  obtain ⟨hc, hi, himg⟩ :=
    continuousOn_injOn_image_of_isLoop_of_strictMonoOn hγ hτ hHc hHm hHI hH0 hH1
  refine ⟨_, hc, hi, himg, ?_⟩
  rintro x ⟨hxS, hxJ⟩
  obtain ⟨t, ht, ht1, rfl⟩ := hγ.parameter_before_finish hxS
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.lt_of_ne ht1⟩
  have htG : t ∈ G := ⟨ht, hxJ⟩
  change τ (H (Function.invFunOn γ (Ico 0 1) (γ t))) = γ t
  rw [invFunOn_isLoop_apply hγ ht', hHeq htG]
  exact (hkey t htG ht1).2

theorem exists_matching_of_inside_subset {S J : Set Plane} (hS : IsJordanCurve S)
    (hJ : IsJordanCurve J) (hSJ : inside S ⊆ inside J) :
    ∃ f : Plane → Plane, ContinuousOn f S ∧ InjOn f S ∧ f '' S = J ∧
      ∀ x ∈ S ∩ J, f x = x := by
  by_cases hF : (S ∩ J).Nonempty
  · obtain ⟨x₀, hx₀S, hx₀J⟩ := hF
    obtain ⟨γ, hγ, hγS, hγ0⟩ := exists_isLoop_image_eq_zero hS hx₀S
    obtain ⟨τ, hτ, hτJ, hτ0⟩ := exists_isLoop_image_eq_zero hJ hx₀J
    subst hγS hτJ
    have h0 : γ 0 = τ 0 := hγ0.trans hτ0.symm
    set k := Function.invFunOn τ (Ico 0 1) with hk
    set T : Set ℝ := Ioo 0 1 ∩ γ ⁻¹' (τ '' I) with hT
    have hparam : ∀ t ∈ T, k (γ t) ∈ Ioo (0 : ℝ) 1 ∧ τ (k (γ t)) = γ t := by
      intro t ht
      obtain ⟨e1, e2⟩ := invFunOn_isLoop hτ ht.2
      refine ⟨⟨lt_of_le_of_ne e1.1 fun e => ?_, e1.2⟩, e2⟩
      have h : γ t = γ 0 := e2.symm.trans ((congrArg τ e.symm).trans h0.symm)
      exact ht.1.1.ne' (hγ.injOn ⟨ht.1.1.le, ht.1.2⟩ ⟨le_rfl, zero_lt_one⟩ h)
    have hinj : InjOn (fun t => k (γ t)) T := by
      intro t₁ h₁ t₂ h₂ he
      have h : γ t₁ = γ t₂ :=
        (hparam t₁ h₁).2.symm.trans ((congrArg τ he).trans (hparam t₂ h₂).2)
      exact hγ.injOn ⟨h₁.1.1.le, h₁.1.2⟩ ⟨h₂.1.1.le, h₂.1.2⟩ h
    have P4 : ∀ {q c d q' c' d' : ℝ}, 0 < c → c < q → q < d → d < 1 →
        q' ∈ Ioo (0 : ℝ) 1 → c' ∈ Ioo (0 : ℝ) 1 → d' ∈ Ioo (0 : ℝ) 1 → γ q' = τ q →
          γ c' = τ c → γ d' = τ d → ¬ (c' < q' ∧ d' < q') ∧ ¬ (q' < c' ∧ q' < d') :=
      fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
        not_lt_lt_of_isLoop_of_inside_subset hγ hτ hSJ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    have hbtw : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a < b → b < c →
        (k (γ a) < k (γ b) ∧ k (γ b) < k (γ c)) ∨
          (k (γ c) < k (γ b) ∧ k (γ b) < k (γ a)) := by
      intro a ha b hb c hc hab hbc
      obtain ⟨pa, ea⟩ := hparam a ha
      obtain ⟨pb, eb⟩ := hparam b hb
      obtain ⟨pc, ec⟩ := hparam c hc
      have hne_ab : k (γ a) ≠ k (γ b) := fun e => hab.ne (hinj ha hb e)
      have hne_bc : k (γ b) ≠ k (γ c) := fun e => hbc.ne (hinj hb hc e)
      have hne_ac : k (γ a) ≠ k (γ c) := fun e => (hab.trans hbc).ne (hinj ha hc e)
      have hx1 : ¬ (k (γ b) < k (γ a) ∧ k (γ b) < k (γ c)) := by
        rintro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hne_ac with h3 | h3
        · exact (P4 pb.1 h1 h3 pc.2 ha.1 hb.1 hc.1 ea.symm eb.symm ec.symm).2
            ⟨hab, hab.trans hbc⟩
        · exact (P4 pb.1 h2 h3 pa.2 hc.1 hb.1 ha.1 ec.symm eb.symm ea.symm).1
            ⟨hbc, hab.trans hbc⟩
      have hx2 : ¬ (k (γ a) < k (γ b) ∧ k (γ c) < k (γ b)) := by
        rintro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hne_ac with h3 | h3
        · exact (P4 pa.1 h3 h2 pb.2 hc.1 ha.1 hb.1 ec.symm ea.symm eb.symm).1
            ⟨hab.trans hbc, hbc⟩
        · exact (P4 pc.1 h3 h1 pb.2 ha.1 hc.1 hb.1 ea.symm ec.symm eb.symm).2
            ⟨hab.trans hbc, hab⟩
      rcases lt_or_gt_of_ne hne_ab with h1 | h1 <;> rcases lt_or_gt_of_ne hne_bc with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact absurd ⟨h1, h2⟩ hx2
      · exact absurd ⟨h1, h2⟩ hx1
      · exact Or.inr ⟨h2, h1⟩
    rcases strictMonoOn_or_strictAntiOn_of_between hinj hbtw with hmono | hanti
    · exact exists_matching_of_isLoop_of_strictMono hγ hτ h0
        fun t₁ h₁ h₁' t₂ h₂ h₂' hlt => hmono ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ hlt
    · have hτ' : IsLoop fun s => τ (1 - s) := isLoop_comp_one_sub hτ
      have hτ'I : (fun s => τ (1 - s)) '' I = τ '' I := image_comp_one_sub τ
      have hk' : ∀ t ∈ T,
          Function.invFunOn (fun s => τ (1 - s)) (Ico 0 1) (γ t) = 1 - k (γ t) := by
        intro t ht
        obtain ⟨p, e⟩ := hparam t ht
        have hmem : γ t ∈ (fun s => τ (1 - s)) '' I := by
          rw [hτ'I]
          exact ht.2
        obtain ⟨e1, e2⟩ := invFunOn_isLoop hτ' hmem
        refine hτ'.injOn e1 ⟨by linarith [p.2], by linarith [p.1]⟩ (e2.trans ?_)
        show γ t = τ (1 - (1 - k (γ t)))
        rw [sub_sub_cancel, e]
      have h0' : γ 0 = (fun s => τ (1 - s)) 0 := by
        change γ 0 = τ (1 - 0)
        rw [sub_zero, h0, hτ.closes]
      obtain ⟨f, hf⟩ := exists_matching_of_isLoop_of_strictMono hγ hτ' h0'
        (by
          intro t₁ h₁ h₁' t₂ h₂ h₂' hlt
          rw [hτ'I] at h₁' h₂'
          rw [hk' t₁ ⟨h₁, h₁'⟩, hk' t₂ ⟨h₂, h₂'⟩]
          have h : k (γ t₂) < k (γ t₁) := hanti ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ hlt
          linarith)
      rw [hτ'I] at hf
      exact ⟨f, hf⟩
  · rw [not_nonempty_iff_eq_empty] at hF
    obtain ⟨γ, hγ, rfl⟩ := hS
    obtain ⟨τ, hτ, rfl⟩ := hJ
    obtain ⟨hc, hi, himg⟩ := continuousOn_injOn_image_of_isLoop_of_strictMonoOn hγ hτ (H := id)
      continuousOn_id strictMonoOn_id (image_id I) rfl rfl
    refine ⟨_, hc, hi, himg, ?_⟩
    intro x hx
    rw [hF] at hx
    simp at hx

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/JordanRelativeMatching.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ConsecutiveCellUnion.lean ======
section


open Set Topology

section PlanarUnion

open Metric Schoenflies unitInterval

namespace DifferentialGeometry.Topology.PlanarJordan

theorem nonempty_homeomorph_closure_inside {Γ : Set Plane} (hΓ : IsJordanCurve Γ) :
    Nonempty (closure (inside Γ) ≃ₜ closedBall (0 : Plane) 1) := by
  have hs : IsJordanCurve (sphere (0 : Plane) 1) := by
    simpa only [Subtype.range_coe] using isJordanCurve_range_of_isEmbedding_circle
      (Topology.IsEmbedding.subtypeVal :
        Topology.IsEmbedding (Subtype.val : sphere (0 : Plane) 1 → Plane))
  have hfr := frontier_closedBall (0 : Plane) one_ne_zero
  have hi : (interior (closedBall (0 : Plane) 1)).Nonempty := by
    rw [interior_closedBall (0 : Plane) one_ne_zero]
    exact nonempty_ball.mpr one_pos
  have hreg : closure (inside (sphere (0 : Plane) 1)) = closedBall 0 1 := by
    simpa only [hfr] using closure_inside_frontier_eq_of_isCompact
      (isCompact_closedBall (0 : Plane) 1) (hfr.symm ▸ hs) hi
  obtain ⟨e, he, -⟩ := Homeomorph.exists_image_closed_region_eqOn_compl hΓ hs isOpen_univ
    isPreconnected_univ (subset_univ _) (subset_univ _)
  rw [hreg] at he
  exact ⟨(e.image _).trans (Homeomorph.setCongr he)⟩

theorem isTopologicalCell_union_of_isTopologicalCell_inter {A B : Set Plane}
    (hA : Nonempty (A ≃ₜ closedBall (0 : Plane) 1))
    (hB : Nonempty (B ≃ₜ closedBall (0 : Plane) 1))
    (hAB : Nonempty ((A ∩ B : Set Plane) ≃ₜ closedBall (0 : Plane) 1)) :
    Nonempty ((A ∪ B : Set Plane) ≃ₜ closedBall (0 : Plane) 1) := by
  classical
  obtain ⟨φA⟩ := hA
  obtain ⟨φB⟩ := hB
  obtain ⟨φC⟩ := hAB
  have hAc := isCompact_of_homeomorphClosedBall φA
  have hBc := isCompact_of_homeomorphClosedBall φB
  have hCcl := (isCompact_of_homeomorphClosedBall φC).isClosed
  have hAcl := hAc.isClosed
  have hBcl := hBc.isClosed
  have hJA := isJordanCurve_frontier_of_homeomorphClosedBall φA
  have hJB := isJordanCurve_frontier_of_homeomorphClosedBall φB
  have hJC := isJordanCurve_frontier_of_homeomorphClosedBall φC
  have hiA := interior_eq_inside_frontier_of_homeomorphClosedBall φA
  have hiB := interior_eq_inside_frontier_of_homeomorphClosedBall φB
  have hiC := interior_eq_inside_frontier_of_homeomorphClosedBall φC
  have hclA : closure (interior A) = A := by
    rw [hiA]
    exact closure_inside_frontier_eq_of_homeomorphClosedBall φA
  have hclB : closure (interior B) = B := by
    rw [hiB]
    exact closure_inside_frontier_eq_of_homeomorphClosedBall φB
  have hintC : interior (A ∩ B) = interior A ∩ interior B := interior_inter
  obtain ⟨f, hfc, hfi, hfim, hffix⟩ := exists_matching_of_inside_subset hJC hJA (by
    rw [← hiC, ← hiA]
    exact interior_mono inter_subset_left)
  obtain ⟨g, hgc, hgi, hgim, hgfix⟩ := exists_matching_of_inside_subset hJC hJB (by
    rw [← hiC, ← hiB]
    exact interior_mono inter_subset_right)
  have hScover : ∀ x ∈ frontier (A ∩ B), x ∈ frontier A ∨ x ∈ frontier B := by
    intro x hx
    have hxC : x ∈ A ∩ B := hCcl.frontier_subset hx
    by_contra hcon
    rw [not_or] at hcon
    have hxA : x ∈ interior A := (mem_interior_iff_notMem_frontier hxC.1).mpr hcon.1
    have hxB : x ∈ interior B := (mem_interior_iff_notMem_frontier hxC.2).mpr hcon.2
    apply hx.2
    rw [hintC]
    exact ⟨hxA, hxB⟩
  have hJAC : ∀ z ∈ frontier A, z ∈ A ∩ B → z ∈ frontier (A ∩ B) := by
    intro z hzA hzC
    refine ⟨subset_closure hzC, fun hzi => hzA.2 ?_⟩
    rw [hintC] at hzi
    exact hzi.1
  have hJBC : ∀ z ∈ frontier B, z ∈ A ∩ B → z ∈ frontier (A ∩ B) := by
    intro z hzB hzC
    refine ⟨subset_closure hzC, fun hzi => hzB.2 ?_⟩
    rw [hintC] at hzi
    exact hzi.2
  have hfA : ∀ x ∈ frontier (A ∩ B), f x ∈ frontier A := fun x hx => by
    rw [← hfim]
    exact mem_image_of_mem f hx
  have hgB : ∀ x ∈ frontier (A ∩ B), g x ∈ frontier B := fun x hx => by
    rw [← hgim]
    exact mem_image_of_mem g hx
  set S := frontier (A ∩ B) with hS
  set η : Plane → Plane := fun x => if x ∈ frontier A then g x else f x with hη
  have hηA : ∀ x, x ∈ frontier A → η x = g x := fun x hx => ite_eq_left hx
  have hηB : ∀ x ∈ S, x ∈ frontier B → η x = f x := by
    intro x hxS hxB
    by_cases hxA : x ∈ frontier A
    · rw [hηA x hxA, hgfix x ⟨hxS, hxB⟩, hffix x ⟨hxS, hxA⟩]
    · exact ite_eq_right hxA
  have hcov : S ∩ frontier A ∪ S ∩ frontier B = S := by
    apply Subset.antisymm
    · rintro x (hx | hx) <;> exact hx.1
    · intro x hx
      rcases hScover x hx with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hηc : ContinuousOn η S := by
    rw [← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_frontier.inter isClosed_frontier)
      (isClosed_frontier.inter isClosed_frontier)
    · exact (hgc.mono inter_subset_left).congr fun x hx => hηA x hx.2
    · exact (hfc.mono inter_subset_left).congr fun x hx => hηB x hx.1 hx.2
  have hcross : ∀ x ∈ S, ∀ y ∈ S, y ∉ frontier A → g x ≠ f y := by
    intro x hx y hy hyA hxy
    have hzB : f y ∈ frontier B := by
      rw [← hxy]
      exact hgB x hx
    have hzC : f y ∈ A ∩ B := ⟨hAcl.frontier_subset (hfA y hy), hBcl.frontier_subset hzB⟩
    have hzS : f y ∈ S := hJAC _ (hfA y hy) hzC
    have hyz : f y = y := hfi hzS hy (hffix _ ⟨hzS, hfA y hy⟩)
    apply hyA
    rw [← hyz]
    exact hfA y hy
  have hηi : InjOn η S := by
    intro x hx y hy hxy
    by_cases hxA : x ∈ frontier A <;> by_cases hyA : y ∈ frontier A
    · rw [hηA x hxA, hηA y hyA] at hxy
      exact hgi hx hy hxy
    · rw [hηA x hxA, hηB y hy ((hScover y hy).resolve_left hyA)] at hxy
      exact absurd hxy (hcross x hx y hy hyA)
    · rw [hηB x hx ((hScover x hx).resolve_left hxA), hηA y hyA] at hxy
      exact absurd hxy.symm (hcross y hy x hx hxA)
    · rw [hηB x hx ((hScover x hx).resolve_left hxA),
        hηB y hy ((hScover y hy).resolve_left hyA)] at hxy
      exact hfi hx hy hxy
  have hηim : η '' S = (A ∪ B) \ (interior A ∪ interior B) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxA : x ∈ frontier A
      · rw [hηA x hxA]
        have hgx := hgB x hx
        refine ⟨Or.inr (hBcl.frontier_subset hgx), ?_⟩
        rintro (hi | hi)
        · have hgC : g x ∈ A ∩ B := ⟨interior_subset hi, hBcl.frontier_subset hgx⟩
          have hgS := hJBC _ hgx hgC
          have hgxx : g x = x := hgi hgS hx (hgfix _ ⟨hgS, hgx⟩)
          rw [hgxx] at hi
          exact hxA.2 hi
        · exact hgx.2 hi
      · have hxB := (hScover x hx).resolve_left hxA
        rw [hηB x hx hxB]
        have hfx := hfA x hx
        refine ⟨Or.inl (hAcl.frontier_subset hfx), ?_⟩
        rintro (hi | hi)
        · exact hfx.2 hi
        · have hfC : f x ∈ A ∩ B := ⟨hAcl.frontier_subset hfx, interior_subset hi⟩
          have hfS := hJAC _ hfx hfC
          have hfxx : f x = x := hfi hfS hx (hffix _ ⟨hfS, hfx⟩)
          rw [hfxx] at hfx
          exact hxA hfx
    · rintro ⟨hzAB, hzint⟩
      obtain ⟨hzA', hzB'⟩ : z ∉ interior A ∧ z ∉ interior B := not_or.mp hzint
      by_cases hzA : z ∈ A
      · have hzJA : z ∈ frontier A := ⟨subset_closure hzA, hzA'⟩
        by_cases hzB : z ∈ B
        · have hzS := hJAC z hzJA ⟨hzA, hzB⟩
          have hzJB : z ∈ frontier B := ⟨subset_closure hzB, hzB'⟩
          refine ⟨z, hzS, ?_⟩
          rw [hηA z hzJA]
          exact hgfix z ⟨hzS, hzJB⟩
        · rw [← hfim] at hzJA
          obtain ⟨y, hy, hyz⟩ := hzJA
          by_cases hyA : y ∈ frontier A
          · have hyz' : y = z := (hffix y ⟨hy, hyA⟩).symm.trans hyz
            exact absurd (hyz' ▸ (hCcl.frontier_subset hy).2) hzB
          · refine ⟨y, hy, ?_⟩
            rw [hηB y hy ((hScover y hy).resolve_left hyA), hyz]
      · have hzB : z ∈ B := Or.resolve_left hzAB hzA
        have hzJB : z ∈ frontier B := ⟨subset_closure hzB, hzB'⟩
        rw [← hgim] at hzJB
        obtain ⟨y, hy, hyz⟩ := hzJB
        by_cases hyA : y ∈ frontier A
        · refine ⟨y, hy, ?_⟩
          rw [hηA y hyA, hyz]
        · have hyB := (hScover y hy).resolve_left hyA
          have hyz' : y = z := (hgfix y ⟨hy, hyB⟩).symm.trans hyz
          exact absurd (hyz' ▸ (hCcl.frontier_subset hy).1) hzA
  set U := interior A ∪ interior B with hU
  have hUo : IsOpen U := isOpen_interior.union isOpen_interior
  have hclU : closure U = A ∪ B := by rw [closure_union, hclA, hclB]
  have hfrU : frontier U = (A ∪ B) \ U := by rw [hUo.frontier_eq, hclU]
  have hUb : Bornology.IsBounded U :=
    (hAc.union hBc).isBounded.subset (union_subset_union interior_subset interior_subset)
  have hUne : U.Nonempty :=
    (interior_nonempty_of_homeomorphClosedBall φA).mono subset_union_left
  obtain ⟨γ, hγ, hγS⟩ := hJC
  have hmaps : MapsTo γ I S := fun t ht => by
    rw [← hγS]
    exact mem_image_of_mem γ ht
  have hloop : IsLoop (η ∘ γ) :=
    ⟨hηc.comp hγ.continuousOn hmaps, congrArg η hγ.closes, fun s hs t ht h =>
      hγ.injOn hs ht (hηi (hmaps (Ico_subset_Icc_self hs)) (hmaps (Ico_subset_Icc_self ht)) h)⟩
  have hΓ : IsJordanCurve ((A ∪ B) \ U) := ⟨η ∘ γ, hloop, by rw [image_comp, hγS, hηim]⟩
  have hUin : U = inside ((A ∪ B) \ U) :=
    eq_inside_of_isOpen_isBounded_frontier_subset hΓ hUo hUb hUne hfrU.subset disjoint_sdiff_right
  obtain ⟨e⟩ := nonempty_homeomorph_closure_inside hΓ
  have heq : closure (inside ((A ∪ B) \ U)) = A ∪ B := by rw [← hUin, hclU]
  exact ⟨(Homeomorph.setCongr heq).symm.trans e⟩

end DifferentialGeometry.Topology.PlanarJordan

end PlanarUnion

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Leaves

theorem exists_isTopologicalCellWithInterior_union_consecutive
    {P : Fin 4 → EuclideanSpace ℝ (Fin 3)} {D Dint : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))}
    (hc : IsPlanarCellChain P D Dint) (j : Fin 2) :
    ∃ Eint : Set (EuclideanSpace ℝ (Fin 3)),
      IsTopologicalCellWithInterior 2 (D j.castSucc ∪ D j.succ) Eint ∧
        Dint j.castSucc ⊆ Eint ∧ Dint j.succ ⊆ Eint := by
  exact exists_isTopologicalCellWithInterior_union_consecutive_of_diskUnion
    (fun hA hB hAB => PlanarJordan.isTopologicalCell_union_of_isTopologicalCell_inter hA hB hAB)
    hc j

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ConsecutiveCellUnion.lean ======
