import Submission.Obl.Surgery__localizedTetrahedronTori.PatchNaturality
import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalIntegrable
import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalSeams

/-! The explicit meridian correction gives a closed, symmetric,
absolutely integrable square form with its actual two deck traces. -/
namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open PairMapPolar Set Filter Function Topology LinkedSpines
open Submission.Lib TetrahedronIntegral MeasureTheory
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open scoped ContDiff Manifold
noncomputable section
namespace Selection
variable {S : PhysicalSurgerySystem.System} (F : Selection S) (W : Weights S) (a b : Bool)

theorem correction_bounded : ∃ r : ℝ, ∀ z : PairChart, r < max ‖z.2.1‖ ‖z.2.2‖ →
    F.correctionPotential W a b =ᶠ[𝓝 z] 0 := by
  have hc : IsCompact (⋃ i, tsupport (W.valueAt a b i)) := isCompact_iUnion (fun i ↦ W.compact_valueAt a b i)
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball (0:E)).mp hc.isBounded
  have hh {x : E} (h : r < ‖x‖) (i : Fin 4) : x ∉ tsupport (W.valueAt a b i) :=
    fun hi ↦ h.asymm (mem_ball_zero_iff.mp (hr (mem_iUnion.mpr ⟨i,hi⟩)))
  refine ⟨r,?_⟩
  rintro ⟨q,x,y⟩ hz
  apply F.correction_zero W
  intro l
  exact (lt_max_iff.mp hz).imp (fun h ↦ hh h _) (fun h ↦ hh h _)

private def flip : Equiv.Perm Leaf where
  toFun := other
  invFun := other
  left_inv := by rintro ⟨b,e⟩; cases b <;> rfl
  right_inv := by rintro ⟨b,e⟩; cases b <;> rfl

private theorem ordered_swap (l : Leaf) (z : PairChart) :
    F.ordered a b l (swap z) = F.ordered a b (flip l) z := by
  have hp := F.physical_swap a b z.1 z.2
  cases l with
  | mk b' e =>
    cases b'
    · change (F.physicalPair a b (z.1,z.2.swap)).swap = F.physicalPair a b z
      rw [hp,Prod.swap_swap]
    · exact hp

private theorem coeff_swap (l : Leaf) (z : PairChart) :
    W.coefficient a b l (swap z) = W.coefficient a b (flip l) z := by
  have he : other (flip l) = l := flip.left_inv l
  change W.valueAt a b (owner l) z.2.2 * W.valueAt a b (owner (other l)) z.2.1 =
    W.valueAt a b (owner (flip l)) z.2.1 * W.valueAt a b (owner (other (flip l))) z.2.2
  rw [he,mul_comm]
  rfl

theorem correction_symmetric : Prism.pull swap (F.correctionPotential W a b) = F.correctionPotential W a b := by
  have hs : ContDiff ℝ ∞ swap := contDiff_fst.prodMk
    ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd))
  funext z
  have hp := F.potential_natural W a b a b flip (fun l ↦ rfl) (f := swap) (g := id)
    (hs.differentiable (by simp) z) differentiableAt_id (fun l ↦ coeff_swap W a b l z)
    (fun l ↦ .of_forall (fun w ↦ F.ordered_swap a b l w))
  refine hp.trans ?_
  unfold Prism.pull
  rw [fderiv_id]
  ext v
  rfl

private theorem correction_sides {u v : ℝ → Base} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    {i : Fin 4} (hi : 1 < i.val) (h : ∀ t x y,
      F.physicalPair a b (u t,x,y) = F.physicalPair a b (v t,returnMap S a b i hi x,returnMap S a b i hi y)) :
    Prism.pull (side u id) (F.correctionPotential W a b) =
      Prism.pull (side v (returnMap S a b i hi)) (F.correctionPotential W a b) := by
  funext z
  apply F.potential_natural W a b a b (Equiv.refl _) (fun _ ↦ rfl)
    ((smooth_side hu contDiff_id).differentiable (by simp) z)
    ((smooth_side hv (returnMap S a b i hi).contDiff).differentiable (by simp) z)
  · intro l
    simp only [Weights.coefficient,side,id_eq,Equiv.refl_apply,W.return_eq]
  · intro l
    apply Eventually.of_forall
    intro w
    change (if l.1 then F.physicalPair a b (u w.1,w.2.1,w.2.2) else _) =
      (if l.1 then F.physicalPair a b (v w.1,returnMap S a b i hi w.2.1,returnMap S a b i hi w.2.2) else _)
    simp only [side,id_eq,h]

theorem correction_horizontal :
    Prism.pull (side (fun t ↦ (1,t)) id) (F.correctionPotential W a b) =
    Prism.pull (side (fun t ↦ (0,t)) (horizontalDeck S a b)) (F.correctionPotential W a b) :=
  F.correction_sides W a b (contDiff_const.prodMk contDiff_id) (contDiff_const.prodMk contDiff_id)
    (by decide : 1 < (2 : Fin 4).val) (F.physical_horizontal a b)

theorem correction_vertical :
    Prism.pull (side (fun s ↦ (s,1)) id) (F.correctionPotential W a b) =
    Prism.pull (side (fun s ↦ (s,0)) (verticalDeck S a b)) (F.correctionPotential W a b) :=
  F.correction_sides W a b (contDiff_id.prodMk contDiff_const) (contDiff_id.prodMk contDiff_const)
    (by decide : 1 < (3 : Fin 4).val) (F.physical_vertical a b)

def installed := F.corrected a b (F.correctionPotential W a b)

theorem installed_interior {z : PairChart} (hz : z.2.1 ≠ z.2.2) : interior (F.installed W a b) z = F.pairForm W a b z :=
  F.interior_corrected a b _ hz

theorem installed_collision {z : PairChart} (hu : z.2.2 ≠ 0) :
    pull boundary (F.installed W a b) z = pull (fun w : PairChart ↦ F.frame a b (w.1,w.2.1) w.2.2)
      DiskAngular.normalizedAngular z :=
  F.collision_corrected a b _ hu (F.correction_diagonal W a b z.1 z.2.1)

theorem installed_exterior : ∃ R > (1:ℝ), ∀ z : PairChart, z.2.1 ≠ z.2.2 → R < max ‖z.2.1‖ ‖z.2.2‖ →
    interior (F.installed W a b) z = pull (FramedTorusCharts.chord (F.farField a b)) DiskAngular.normalizedAngular z := by
  obtain ⟨r,hr⟩ := F.correction_bounded W a b
  exact F.exterior_corrected a b _ hr

theorem installed_symmetric {z : PairChart} (hn : z.2.1 ≠ z.2.2) :
    pull swap (interior (F.installed W a b)) z = interior (F.installed W a b) z :=
  F.symmetric_corrected a b _ hn (F.smooth_correctionPotential W a b) (F.correction_symmetric W a b)

theorem installed_closed {z : PairChart} (hn : z.2.1 ≠ z.2.2) :
    extDeriv (interior (F.installed W a b)) z = 0 :=
  F.closed_corrected a b _ hn (F.smooth_correctionPotential W a b).contDiffAt

theorem installed_integrable : IntegrableOn (density (F.installed W a b)) configurations := by
  obtain ⟨r,hr⟩ := F.correction_bounded W a b
  exact F.integrable_corrected a b _ (F.smooth_correctionPotential W a b) (F.correction_symmetric W a b) hr

theorem installed_horizontal {z : ℝ × E × E} (hz : z.2.1 ≠ z.2.2) :
    pull (side (fun t ↦ (1,t)) id) (interior (F.installed W a b)) z =
      pull (side (fun t ↦ (0,t)) (horizontalDeck S a b)) (interior (F.installed W a b)) z :=
  F.corrected_horizontal a b _ (F.smooth_correctionPotential W a b) hz (F.correction_horizontal W a b).eventuallyEq

theorem installed_vertical {z : ℝ × E × E} (hz : z.2.1 ≠ z.2.2) :
    pull (side (fun s ↦ (s,1)) id) (interior (F.installed W a b)) z =
      pull (side (fun s ↦ (s,0)) (verticalDeck S a b)) (interior (F.installed W a b)) z :=
  F.corrected_vertical a b _ (F.smooth_correctionPotential W a b) hz (F.correction_vertical W a b).eventuallyEq

end Selection
end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
