-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/ChamberCoordinates.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.LabelledSites
import Submission.Obl.Surgery__localizedTetrahedronTori.LabelledVertices
import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalRegions
import Submission.Obl.Surgery__localizedTetrahedronTori.ConfigurationOrientation
import Submission.Obl.Surgery__localizedTetrahedronTori.VertexFactors

/-! Smooth global Cartesian charts carrying the four local product
domains onto the exact labelled chambers. Their Jacobians have one
common orientation over both stationary switches. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.ChamberCoordinates
open Set Filter Topology Function
open Submission.Lib TetrahedronIntegral SurgeryVertex TetrahedronLocalization
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open ConfigurationOrientation PhysicalKernels LabelledSites VertexFactors
open scoped Manifold ContDiff
noncomputable section

variable (S : PhysicalSurgerySystem.System)

def total (a b : Bool) : Total ≃ₘ[ℝ] Total := diffeoFour (spatial S a b)

theorem base_total (a b : Bool) (z : Total) : parameter (total S a b z) = parameter z := rfl

theorem vertex_total (a b : Bool) (z : Total) (i : Fin 4) :
    vertex (total S a b z) i = spatial S a b i (vertex z i) :=
  vertex_packConfiguration (parameter z) (fun k ↦ spatial S a b k (vertex z k)) i

theorem room_spatial (a b : Bool) (i : Fin 4) (x : E) :
    spatial S a b i x ∈ roomAt S a b i ↔ S.disk.chart i x ∈ S.disk.room i := by
  constructor
  · rintro ⟨u,hu,h⟩
    have he := (image_point S a b i hu).trans h
    have ex : readSite S a b i u = S.disk.chart i x := (gauge S a b i).map.injective he
    exact ex ▸ (read_room S a b i u).mpr hu
  · intro h
    obtain ⟨hm,he⟩ := preimage_point S a b i h
    exact ⟨_,hm,he.symm⟩

private theorem abs_jacobian {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : X ≃ₘ[ℝ] X) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {x₀ : X} (h₀ : 0 < ε * (fderiv ℝ e x₀).det)
    (x : X) : |(fderiv ℝ e x).det| = ε * (fderiv ℝ e x).det := by
  let f (p : X) := ε * (fderiv ℝ e p).det
  have hf : Continuous f := continuous_const.mul (ContinuousLinearMap.continuous_det.comp
    (e.contDiff.continuous_fderiv (by simp)))
  have pos : 0 < f x := by
    by_contra! hn
    obtain ⟨v,hv⟩ := intermediate_value_univ x x₀ hf (show (0:ℝ) ∈ Icc (f x) (f x₀) from ⟨hn,h₀.le⟩)
    apply (mul_ne_zero (show ε ≠ 0 by rcases hε with rfl | rfl <;> norm_num) (det_ne_zero e v)) hv
  change 0 < ε * _ at pos
  rcases hε with rfl | rfl
  · simpa only [one_mul] using abs_of_pos (by simpa only [one_mul] using pos)
  · rw [neg_one_mul] at pos ⊢
    exact abs_of_neg (neg_pos.mp pos)

/-- A single orientation works for every one of the four switched
product charts, including at configurations outside the product domain. -/
theorem common_orientation : ∃ ε : ℝ, |ε| = 1 ∧ ∀ a b x,
    |(fderiv ℝ (total S a b) x).det| = ε * (fderiv ℝ (total S a b) x).det := by
  obtain ⟨v,hv⟩ := NormedSpace.exists_lt_norm ℝ E (1/2:ℝ)
  let z := packConfiguration 0 (fun i ↦ (S.disk.chart i).symm v)
  have common (a b : Bool) : (total S a b : Total → Total) =ᶠ[𝓝 z] total S false false := by
    change applyFour (fun k ↦ (spatial S a b k : E → E)) =ᶠ[𝓝 z]
      applyFour (fun k ↦ (spatial S false false k : E → E))
    apply four_germ
    intro i
    simp only [z,vertex_packConfiguration]
    let e := S.disk.chart i
    have ho : IsOpen {u : E | 1/2 < ‖e u‖} := isOpen_lt continuous_const e.continuous.norm
    have hm : e.symm v ∈ {u : E | 1/2 < ‖e u‖} := by change 1/2 < ‖e (e.symm v)‖; rwa [e.apply_symm_apply]
    filter_upwards [ho.mem_nhds hm] with u hu
    change (gauge S a b i).map (e u) = (gauge S false false i).map (e u)
    rw [(gauge S a b i).fixed _ hu,(gauge S false false i).fixed _ hu]
  let D := (fderiv ℝ (total S false false) z).det
  by_cases h : 0 < D
  · refine ⟨1,abs_one,fun a b ↦ abs_jacobian (total S a b) (Or.inl rfl) (x₀ := z) ?_⟩
    rwa [one_mul,(common a b).fderiv_eq]
  · refine ⟨-1,by norm_num,fun a b ↦ abs_jacobian (total S a b) (Or.inr rfl) (x₀ := z) ?_⟩
    rw [neg_one_mul,neg_pos,(common a b).fderiv_eq]
    exact lt_of_le_of_ne (le_of_not_gt h) (det_ne_zero (total S false false) z)

variable (P : Stationary) (M : Moving)

def localBody (i : Fin 4) : Set Page :=
  if i.val ≤ 1 then body false P.push.r P.push.R else body true M.r M.R

theorem original_body (i : Fin 4) (p : Page) :
    p ∈ PhysicalSurgerySystem.original (VertexSystem.push P.push) (VertexSystem.stationary P)
      (VertexSystem.moving M) i ↔ p ∈ localBody P M i := by
  by_cases h : i.val ≤ 1
  · simp only [PhysicalSurgerySystem.original,localBody,h,ite_true,StaticDeletions.Family.body,
      TypeIPush.Model.region,body,slab,mem_prod,mem_ofPred_eq,mem_closedBall_zero_iff]
    constructor
    · rintro ⟨ht,hR,hp,hn,hm⟩
      exact ⟨⟨ht,hR⟩,fun c ↦ by cases c <;> assumption⟩
    · rintro ⟨⟨ht,hR⟩,hh⟩
      exact ⟨ht,hR,hh .peg,hh .tunnel,hh .mark⟩
  · simp only [PhysicalSurgerySystem.original,localBody,h,ite_false,CoherentDeletions.Motion.body,
      body,slab,mem_prod,mem_ofPred_eq,mem_closedBall_zero_iff]
    constructor
    · rintro ⟨ht,hR,htun,hp,hm⟩
      exact ⟨⟨ht,hR⟩,fun c ↦ by cases c <;> assumption⟩
    · rintro ⟨⟨ht,hR⟩,hh⟩
      exact ⟨ht,hR,hh .tunnel,hh .peg,hh .mark⟩

theorem room_local (i : Fin 4) (v : E) :
    (VertexSystem.system P M).disk.chart i v ∈ (VertexSystem.system P M).disk.room i ↔
      pagePoint v.ofLp ∈ localBody P M i := by
  let T := VertexSystem.system P M
  let u := PhysicalPageCoordinates.coordinates.symm v
  have he : PhysicalPageCoordinates.coordinates u = v := PhysicalPageCoordinates.coordinates.apply_symm_apply v
  change T.disk.chart i v ∈ T.disk.chart i '' _ ↔ _
  have hi : Injective (T.disk.chart i : E → E) := (T.disk.chart i).injective
  refine hi.mem_set_image.trans ?_
  have h := (PhysicalSurgerySystem.membership (VertexSystem.push P.push) (VertexSystem.stationary P)
    (VertexSystem.moving M) i u).trans (original_body P M i u)
  have hu : u = pagePoint v.ofLp := by
    apply PhysicalPageCoordinates.coordinates.injective
    rw [he]
    ext k
    fin_cases k <;> rfl
  rw [he,hu] at h
  exact h

open private coordinates from Submission.Obl.Surgery__localizedTetrahedronTori.LabelledVertices

theorem mem_domain (z : Total) : z ∈ domain P M ↔
    parameter z ∈ square ∧ ∀ i, pagePoint (vertex z i).ofLp ∈ localBody P M i := by
  obtain ⟨p₀,p₁,p₂,p₃⟩ := coordinates z
  change ((_ ∈ staticDomain P ∧ _ ∈ staticDomain P) ∧ _ ∈ movingDomain M ∧ _ ∈ movingDomain M) ↔ _
  rw [p₀,p₁,p₂,p₃]
  have ht (t : ℝ) (v : E) : MovingVertices.timeFiber t v ∈ movingDomain M ↔
      t ∈ Icc 0 1 ∧ pagePoint v.ofLp ∈ body true M.r M.R := by
    simp only [movingDomain,MovingVertices.timeFiber,movingPage,mem_ofPred_eq,Fin.cons_zero,Fin.tail_cons]
  rw [ht,ht]
  constructor
  · rintro ⟨⟨v₀,v₁⟩,⟨s,v₂⟩,t,v₃⟩
    refine ⟨⟨s,t⟩,fun i ↦ ?_⟩
    fin_cases i <;> assumption
  · rintro ⟨⟨s,t⟩,v⟩
    exact ⟨⟨v 0,v 1⟩,⟨s,v 2⟩,t,v 3⟩

theorem image_domain (a b : Bool) :
    total (VertexSystem.system P M) a b '' domain P M =
      chamber (regions (VertexSystem.system P M) a b).piece 1 := by
  let T := VertexSystem.system P M
  let Z := total T a b
  ext y
  obtain ⟨x,rfl⟩ := Z.surjective y
  change (Z : Total → Total) x ∈ (Z : Total → Total) '' domain P M ↔ _
  have hi : Injective (Z : Total → Total) := Z.injective
  rw [hi.mem_set_image,mem_domain]
  have piece (i : Fin 4) : (parameter (Z x),vertex (Z x) i) ∈ (regions T a b).piece i ↔
      pagePoint (vertex x i).ofLp ∈ localBody P M i := by
    change (_ ∈ (Set.univ : Set Base) ∧ vertex (Z x) i ∈ roomAt T a b i) ↔ _
    simp only [Set.mem_univ,true_and,vertex_total,Z,room_spatial,room_local,T]
  change (_ ∧ _) ↔ ((parameter (Z x) ∈ square ∧ Injective (vertex (Z x))) ∧
    ∀ i, (parameter (Z x),vertex (Z x) i) ∈ (regions T a b).piece i)
  constructor
  · rintro ⟨h,v⟩
    have all (i) := (piece i).mpr (v i)
    refine ⟨⟨h,?_⟩,all⟩
    intro i j e
    by_contra neq
    exact disjoint_left.mp ((regions T a b).disjoint i j neq) (all i) (e ▸ all j)
  · exact fun h ↦ ⟨h.1.1,fun i ↦ (piece i).mp (h.2 i)⟩

end
end Submission.Obl.Surgery__localizedTetrahedronTori.ChamberCoordinates
