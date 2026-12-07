-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/RegionTransport.lean.
-- Adapted from LOT o003/x0008, 11ad1df, Submission/Obl/Disk__nontrivialFundamentalGroup/RegionTransport.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.ConfigurationOrientation

/-! # Changes of the physical configuration chart on missing-piece domains -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.RegionTransport

open Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronTorus
open SwitchSupport ConfigurationOrientation Set Function Filter Topology
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open scoped ContDiff Manifold

noncomputable section

def spatial (e : E → E) (p : Base × E) := e p.2

private theorem lift_inverse (e : Equiv.Perm E) (z : Total) :
    changeVertices (spatial e.symm) (changeVertices (spatial e) z) = z := by
  simp only [changeVertices,spatial,parameter_packConfiguration,vertex_packConfiguration,Equiv.symm_apply_apply,packConfiguration_eta]

def lift (e : Equiv.Perm E) : Equiv.Perm Total :=
  ⟨changeVertices (spatial e),changeVertices (spatial e.symm),lift_inverse e,lift_inverse e.symm⟩

@[simp] theorem base_lift (e : Equiv.Perm E) (z : Total) : parameter (lift e z) = parameter z := rfl

@[simp] theorem vertex_lift (e : Equiv.Perm E) (z : Total) (i : Fin 4) :
    vertex (lift e z) i = e (vertex z i) := vertex_packConfiguration (parameter z) (fun j ↦ e (vertex z j)) i

@[simp] theorem admissible (e : Equiv.Perm E) (z : Total) : lift e z ∈ configurations ↔ z ∈ configurations := by
  have points : vertex (lift e z) = e ∘ vertex z := funext (vertex_lift e z)
  change parameter (lift e z) ∈ square ∧ Injective (vertex (lift e z)) ↔ _
  rw [base_lift,points]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.of_comp,fun h ↦ e.injective.comp h⟩

def Relates (e : Equiv.Perm E) (U W : Regions) : Prop := ∀ q x i, (q,e x) ∈ W.piece i ↔ (q,x) ∈ U.piece i

private theorem visit {e : Equiv.Perm E} {U W : Regions} (h : Relates e U W) (z : Total) (i : Fin 4) :
    lift e z ∈ visits W i ↔ z ∈ visits U i := by
  change (∃ j : Fin 4, (parameter (lift e z),vertex (lift e z) j) ∈ W.piece i) ↔ _
  simp only [base_lift,vertex_lift]
  exact exists_congr (fun j ↦ h _ (vertex z j) i)

theorem missing_first {e : Equiv.Perm E} {U W : Regions} (h : Relates e U W) (z : Total) :
    lift e z ∈ missingFirst W ↔ z ∈ missingFirst U :=
  and_congr (admissible e z) (not_congr (visit h z 0))

theorem missing_second {e : Equiv.Perm E} {U W : Regions} (h : Relates e U W) (z : Total) :
    lift e z ∈ missingSecond W ↔ z ∈ missingSecond U :=
  and_congr (and_congr (admissible e z) (visit h z 0)) (not_congr (visit h z 1))

/-- Only the equality of actual two-point forms and the germs of the
point coordinate changes are needed to identify the two integrals. -/
def complement {A B : ThreeForm PolarChart} {S T : Set Total} (e : Equiv.Perm E)
    (sets : ∀ z, lift e z ∈ T ↔ z ∈ S)
    (germs : ∀ z ∈ S, ∀ i, ∃ d : E ≃ₘ[ℝ] E, e =ᶠ[𝓝 (vertex z i)] d ∧ ∃ u : E, (d : E → E) =ᶠ[𝓝 u] id)
    (forms : ∀ z ∈ S, ∀ i, interior A (edgeProjection i z) =
      pull (changePair (spatial e)) (interior B) (edgeProjection i z)) : ComplementChange A B S T where
  map := spatial e
  diff z hz i := by
    obtain ⟨d,h,_⟩ := germs z hz i
    exact ((d.contDiff.differentiable (by simp) _).congr_of_eventuallyEq h).comp (parameter z,vertex z i) differentiableAt_snd
  image := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (sets z).mpr hz
    · intro hw
      exact ⟨(lift e).symm w,(sets _).mp (by simpa only [Equiv.apply_symm_apply] using hw),(lift e).apply_symm_apply w⟩
  injective := (lift e).injective.injOn
  orientation z hz := (positive_change (f := e) (germs z hz)).le
  pair_form := forms

/-- The four piece images may cross an actual jump of the cut coordinate
permutation. Its measurable embedding suffices for their measurability. -/
def regions (K : Fin 4 → Set E) (hm : ∀ i, MeasurableSet (K i)) (hd : Pairwise (Function.onFun Disjoint K))
    (e : Equiv.Perm E) (he : Measurable (e : E → E)) : Regions where
  piece i := univ ×ˢ (e '' K i)
  measurable i := MeasurableSet.univ.prod ((he.measurableEmbedding e.injective).measurableSet_image.mpr (hm i))
  disjoint i j hij := Set.disjoint_left.mpr (by
    rintro _ ⟨_,⟨x,hx,h⟩⟩ ⟨_,⟨y,hy,k⟩⟩
    exact Set.disjoint_left.mp (hd hij) hx (e.injective (h.trans k.symm) ▸ hy))

theorem related_images (K : Fin 4 → Set E) (hm : ∀ i, MeasurableSet (K i)) (hd : Pairwise (Function.onFun Disjoint K))
    {a b : Equiv.Perm E} (ha : Measurable (a : E → E)) (hb : Measurable (b : E → E))
    (c : Equiv.Perm E) (h : ∀ x, c (a x) = b x) :
    Relates c (regions K hm hd a ha) (regions K hm hd b hb) := by
  intro q u i
  obtain ⟨x,rfl⟩ := a.surjective u
  change (q ∈ (univ : Set Base) ∧ c (a x) ∈ b '' K i) ↔ q ∈ (univ : Set Base) ∧ a x ∈ a '' K i
  rw [h]
  simp only [Set.mem_univ,true_and,b.injective.mem_set_image,a.injective.mem_set_image]

end
end Submission.Obl.Surgery__localizedTetrahedronTori.RegionTransport
