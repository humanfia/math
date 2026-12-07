import Submission.Obl.Surgery__localizedTetrahedronTori.CylinderMaps
import Submission.Obl.Surgery__localizedTetrahedronTori.WrappedPeriod

/-! The exact correction on the marked cylinder. The expression includes
the derivative of each ordered pair map in the actual cylinder variables.
Its support is uniformly separated from each spatial diagonal fiber. -/
namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalCylinder

open PhysicalSurgerySystem PhysicalKernels PhysicalKernels.Selection PairMapPolar LinkedSpines
open Submission.Lib TetrahedronIntegral Set Filter Function Topology
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open scoped ContDiff Manifold

noncomputable section

set_option maxRecDepth 2200

variable {S : System} (F : Selection S) (W : Weights S) (a b : Bool)

def coefficient (l : Leaf) (z : PairChart) :=
  weight W a b (owner l) (z.1,z.2.1) * weight W a b (owner (other l)) (z.1,z.2.2)

def potential := cylinderPotential S (pair F a b) (coefficient W a b)

theorem smooth_coefficient (l : Leaf) : ContDiff ℝ ∞ (coefficient W a b l) :=
  ((smooth_weight W a b (owner l)).comp (f := fun z : PairChart ↦ (z.1,z.2.1))
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).mul
  ((smooth_weight W a b (owner (other l))).comp (f := fun z : PairChart ↦ (z.1,z.2.2))
    (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))

private theorem smooth_reorient {H : PairChart → E × E} (hs : ContDiff ℝ ∞ H) (l : Leaf) :
    ContDiff ℝ ∞ (reorient H l) := by
  cases l with
  | mk o e =>
    cases o
    · exact ((contDiff_snd.prodMk contDiff_fst) : ContDiff ℝ ∞ (Prod.swap : E × E → E × E)).comp hs
    · exact hs

theorem smooth_potential : ContDiff ℝ ∞ (potential F W a b) := by
  unfold potential cylinderPotential
  apply ContDiff.sum
  intro l _
  apply (smooth_coefficient W a b l).smul
  exact contDiff_iff_contDiffAt.mpr fun _ ↦ Prism.smooth_pull (smooth_reorient (smooth_pair F a b) l).contDiffAt
    (GlobalPrimitives.smooth_potential ..).contDiffAt

private theorem zero_of_coefficients {z : PairChart} (hc : ∀ l, coefficient W a b l z = 0) :
    potential F W a b z = 0 := by
  unfold potential cylinderPotential
  simp only [hc,zero_smul,Finset.sum_const_zero]

private theorem diagonal_coefficient (l : Leaf) (q : Base) (x : E) :
    coefficient W a b l =ᶠ[𝓝 (q,x,x)] 0 := by
  let K := Icc (0:ℝ) 1
  let A := tsupport (W.valueAt a b (owner l))
  let B := tsupport (W.valueAt a b (owner (other l)))
  let g (u : K × (E × E)) := gauge S a b u.1.1
  let C : Set (K × (E × E)) :=
    (fun z ↦ g z z.2.1) ⁻¹' A ∩ (fun z ↦ g z z.2.2) ⁻¹' B
  have h₁ : Continuous (fun z : K × (E × E) ↦ g z z.2.1) :=
    (smooth_gauge (S := S) a b).continuous.comp (f := fun z : K × (E × E) ↦ (z.1.1,z.2.1))
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have h₂ : Continuous (fun z : K × (E × E) ↦ g z z.2.2) :=
    (smooth_gauge (S := S) a b).continuous.comp (f := fun z : K × (E × E) ↦ (z.1.1,z.2.2))
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  have hc : IsClosed C := (isClosed_closure.preimage h₁).inter (isClosed_closure.preimage h₂)
  have hD : IsClosed (Prod.snd '' C) := isClosedMap_snd_of_compactSpace _ hc
  have hx : (x,x) ∉ Prod.snd '' C := by
    rintro ⟨⟨k,p⟩,hu,rfl⟩
    exact disjoint_left.mp (W.disjoint_at a b (SpatialCutoffs.different l)) hu.1 hu.2
  filter_upwards [(hD.isOpen_compl.preimage (continuous_snd (X := Base))).mem_nhds hx] with z hz
  let k : K := ⟨circleClock z.1.2,circleClock_mem _⟩
  have ex : (k,z.2) ∉ C := fun h ↦ hz ⟨(k,z.2),h,rfl⟩
  change ¬ (g (k,z.2) z.2.1 ∈ A ∧ g (k,z.2) z.2.2 ∈ B) at ex
  change W.valueAt a b (owner l) (g (k,z.2) z.2.1) * W.valueAt a b (owner (other l)) (g (k,z.2) z.2.2) = 0
  rcases not_and_or.mp ex with ha | hb
  · rw [image_eq_zero_of_notMem_tsupport ha,zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport hb,mul_zero]

theorem potential_diagonal (q : Base) (x : E) : potential F W a b =ᶠ[𝓝 (q,x,x)] 0 := by
  filter_upwards [eventually_all.mpr (fun l ↦ diagonal_coefficient W a b l q x)] with z hz
  exact zero_of_coefficients F W a b hz

theorem potential_bounded : ∃ R : ℝ, ∀ z : PairChart, R < max ‖z.2.1‖ ‖z.2.2‖ →
    potential F W a b =ᶠ[𝓝 z] 0 := by
  have hc : IsCompact (⋃ i, tsupport (W.valueAt a b i)) := isCompact_iUnion (fun i ↦ W.compact_valueAt a b i)
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball (0:E)).mp hc.isBounded
  obtain ⟨v,_,hv⟩ := fiber_collar (S := S) a b
  have zero (q : Base) (x : E) (h : max r v < ‖x‖) (i : Fin 4) : weight W a b i (q,x) = 0 := by
    change W.valueAt a b i (fiber S a b q.2 x) = 0
    rw [hv q.2 x ((le_max_right ..).trans_lt h)]
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    exact ((le_max_left ..).trans_lt h).asymm (mem_ball_zero_iff.mp (hr (mem_iUnion.mpr ⟨i,hx⟩)))
  refine ⟨max r v,fun z hz ↦ ?_⟩
  have hm : Continuous (fun z : PairChart ↦ max ‖z.2.1‖ ‖z.2.2‖) :=
    (continuous_fst.comp continuous_snd).norm.max (continuous_snd.comp continuous_snd).norm
  filter_upwards [(isOpen_lt continuous_const hm).mem_nhds hz] with w hw
  apply zero_of_coefficients F W a b
  intro l
  rcases lt_max_iff.mp hw with h | h
  · rw [coefficient,zero w.1 w.2.1 h,zero_mul]
  · rw [coefficient,zero w.1 w.2.2 h,mul_zero]

section Pullback

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem pull_potential (f : X → PairChart) (z : X) (hf : DifferentiableAt ℝ f z) :
    Prism.pull f (potential F W a b) z =
      ∑ l : Leaf, coefficient W a b l (f z) • Prism.pull (reorient (pair F a b) l ∘ f)
        (GlobalPrimitives.potential S.disk (positive S.stationary S.moving) l.2) z := by
  let L := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 2) (F := ℝ) (fderiv ℝ f z)
  change L (∑ l : Leaf, coefficient W a b l (f z) • Prism.pull (reorient (pair F a b) l)
    (GlobalPrimitives.potential S.disk (positive S.stationary S.moving) l.2) (f z)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul]
  apply congrArg (_ • ·)
  exact Prism.pull_comp _ hf ((smooth_reorient (smooth_pair F a b) l).differentiable (by simp) _)

private theorem natural_potential {f g : X → PairChart} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (π : Equiv.Perm Leaf) (he : ∀ l, (π l).2 = l.2)
    (hc : ∀ l z, coefficient W a b l (f z) = coefficient W a b (π l) (g z))
    (hp : ∀ l z, reorient (pair F a b) l (f z) = reorient (pair F a b) (π l) (g z)) :
    Prism.pull f (potential F W a b) = Prism.pull g (potential F W a b) := by
  funext z
  rw [pull_potential F W a b f z (hf z),pull_potential F W a b g z (hg z)]
  let term (l : Leaf) := coefficient W a b l (g z) • Prism.pull (reorient (pair F a b) l ∘ g)
    (GlobalPrimitives.potential S.disk (positive S.stationary S.moving) l.2) z
  change _ = ∑ l : Leaf, term l
  rw [← Equiv.sum_comp π term]
  apply Finset.sum_congr rfl
  intro l _
  dsimp only [term]
  rw [hc,he]
  have h : reorient (pair F a b) l ∘ f = reorient (pair F a b) (π l) ∘ g := funext (hp l)
  rw [h]

end Pullback

private def flip : Equiv.Perm Leaf := ⟨other,other,by decide,by decide⟩

theorem symmetric_potential : Prism.pull swap (potential F W a b) = potential F W a b := by
  have hs : ContDiff ℝ ∞ swap := contDiff_fst.prodMk
    ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd))
  have e := natural_potential F W a b (f := swap) (g := id) (hs.differentiable (by simp)) differentiable_id flip
    (fun _ ↦ rfl) (by
      intro l z
      have he : other (flip l) = l := flip.left_inv l
      simp only [coefficient,PairMapPolar.swap,id_eq,he]
      rw [mul_comm]
      rfl) (by
      rintro ⟨o,k⟩ z
      cases o
      · change (pair F a b (swap z)).swap = pair F a b z
        rw [exchange,Prod.swap_swap]
      · exact exchange F a b z)
  refine e.trans ?_
  funext z
  unfold Prism.pull
  rw [fderiv_id]
  ext v
  rfl

def right (v : ℝ × E × E) : PairChart := ((1,v.1),v.2)

def left (S : System) (a b : Bool) (v : ℝ × E × E) : PairChart :=
  ((0,v.1),clutch S a b v.1 v.2.1,clutch S a b v.1 v.2.2)

theorem smooth_right : ContDiff ℝ ∞ right := (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd

theorem smooth_left : ContDiff ℝ ∞ (left S a b) :=
  (contDiff_const.prodMk contDiff_fst).prodMk
    (((smooth_clutch (S := S) a b).comp (f := fun z : ℝ × E × E ↦ (z.1,z.2.1))
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
    ((smooth_clutch (S := S) a b).comp (f := fun z : ℝ × E × E ↦ (z.1,z.2.2))
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))

theorem seam_potential : Prism.pull right (potential F W a b) = Prism.pull (left S a b) (potential F W a b) := by
  apply natural_potential F W a b (smooth_right.differentiable (by simp)) ((smooth_left a b).differentiable (by simp))
    (Equiv.refl _) (fun _ ↦ rfl)
  · intro l z
    simp only [coefficient,right,left,Equiv.refl_apply,weight_seam]
  · rintro l ⟨t,x,y⟩
    simp only [reorient,right,left,Equiv.refl_apply,pair_seam]
    rfl

/-- Translation by one unit of the vertical clock in a chart with a fixed fiber. -/
def shift (X : Type*) [Zero X] : Base × X := ((0,1),0)

theorem shift_eq {X : Type*} [AddZeroClass X] (z : Base × X) :
    z + shift X = ((z.1.1,z.1.2+1),z.2) := by
  rcases z with ⟨⟨s,t⟩,x⟩
  simp [shift,Prod.mk_add_mk]

theorem pair_shift : Periodic (pair F a b) (shift (E × E)) := by
  rintro ⟨⟨s,t⟩,x,y⟩
  rw [shift_eq]
  exact periodic_pair F a b s x y t

theorem potential_shift : Periodic (potential F W a b) (shift (E × E)) := by
  intro z
  unfold potential cylinderPotential
  apply Finset.sum_congr rfl
  intro l _
  have hp : Periodic (reorient (pair F a b) l) (shift (E × E)) := by
    intro w
    simp only [reorient,pair_shift F a b w]
  have hc : coefficient W a b l (z+shift _) = coefficient W a b l z := by
    rw [shift_eq]
    exact congrArg₂ (· * ·) (periodic_weight W a b (owner l) z.1.1 z.2.1 z.1.2)
      (periodic_weight W a b (owner (other l)) z.1.1 z.2.2 z.1.2)
  simp only [hc,Prism.pull,hp z,← fderiv_comp_add_right,funext hp]


end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalCylinder
