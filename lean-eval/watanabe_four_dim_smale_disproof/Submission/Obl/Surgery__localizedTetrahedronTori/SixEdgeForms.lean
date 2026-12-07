import Submission.Obl.Surgery__localizedTetrahedronTori.EdgeReadout
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.IntervalPrimitive

/-! All six spatial two-form primitives in one tetrahedron placement.
Their differentials replace the normalized ambient chord form by the
ordinary product of the physical circle and sphere meridian forms. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori
namespace SixEdgeForms

open Submission.Lib TetrahedronIntegral DiskAngular LinkedSpines DrilledPages SixSpatialEdges EdgeReadout RoundLink
open Submission.Obl.Configuration__existsClutchingPropagator
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Filter Topology
open scoped ContDiff

noncomputable section

def nonzero (R : Fin 4 → ℝ) (r : Fin 4 → Fin 3 → ℝ) (n : ℕ) : Prop :=
  ∀ e : Fin 6, ∀ t : ℝ, ∀ x ∈ body (owner (true,e)) R r, ∀ y ∈ body (owner (false,e)) R r, chord e n (t,x,y) ≠ 0

def difference (e : Fin 6) (n : ℕ) (p : E × E) : E :=
  (place (owner (false,e)) n).chart p.2-(place (owner (true,e)) n).chart p.1

theorem smooth_difference (e : Fin 6) (n : ℕ) : ContDiff ℝ ∞ (difference e n) :=
  ((place (owner (false,e)) n).smooth.comp contDiff_snd).sub ((place (owner (true,e)) n).smooth.comp contDiff_fst)

def potential (e : Fin 6) (n : ℕ) : Prism.Form (E × E) 2 :=
  Prism.primitive (chord e n) normalizedAngular + Prism.primitive (widen e) normalizedAngular -
    Prism.pull (leaves e) roundLinkPrimitive

private theorem readout_germ {e : Fin 6} {p : E × E} (hp : p ∈ regular e) :
    Prism.pull (fun y : E × E ↦ widen e (0,y)) normalizedAngular p =
      Prism.pull (fun y : E × E ↦ coreChord e y.1 y.2) normalizedAngular p := by
  have he : (fun y : E × E ↦ widen e (0,y)) =ᶠ[𝓝 p] fun y ↦ coreChord e y.1 y.2 :=
    by filter_upwards [(isOpen_regular e).mem_nhds hp] with y hy using widen_start hy
  simp only [Prism.pull,he.eq_of_nhds,he.fderiv_eq]

private theorem readout_neg {e : Fin 6} {p : E × E} (hp : p ∈ regular e) :
    Prism.pull (fun y : E × E ↦ widen e (1,y)) normalizedAngular p =
      Prism.pull (linkChord 1 ∘ leaves e) normalizedAngular p := by
  rw [show (fun y : E × E ↦ widen e (1,y)) = fun y ↦ -(linkChord 1 ∘ leaves e) y from funext (widen_finish e)]
  exact pull_angular_neg ((smooth_linkChord.contDiffAt.comp p (leaves_smooth hp)).differentiableAt (by simp))
    (linkChord_ne_zero (by norm_num) (by norm_num) (leaves_mem hp))

/-- On this open set the entire chord homotopy stays in punctured
four-space; taking the interval primitive preserves smoothness. -/
def domain (e : Fin 6) (n : ℕ) : Set (E × E) := {p | p ∈ regular e ∧
  ∀ t ∈ Set.Icc (0:ℝ) 1, chord e n (t,p) ≠ 0}

theorem isOpen_domain (e : Fin 6) (n : ℕ) : IsOpen (domain e n) := by
  let V : Set (ℝ × E × E) := {z | z.2 ∈ regular e ∧ chord e n z ≠ 0}
  have hV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have h := smooth_chord_of_clear e n (z := z) hz.1.1 hz.1.2
    exact inter_mem ((isOpen_regular e).preimage continuous_snd |>.mem_nhds hz.1)
      (h.continuousAt.eventually_ne hz.2)
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hsub : Set.Icc (0:ℝ) 1 ×ˢ {p} ⊆ V := by
    rintro ⟨t,q⟩ ⟨ht,hq⟩
    rcases Set.mem_singleton_iff.mp hq with rfl
    exact ⟨hp.1,hp.2 t ht⟩
  obtain ⟨u,v,_,hv,hu,hp',huv⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hV hsub
  filter_upwards [hv.mem_nhds (hp' (Set.mem_singleton p))] with q hq
  exact ⟨(huv (Set.mk_mem_prod (hu (Set.left_mem_Icc.mpr zero_le_one)) hq)).1,
    fun t ht ↦ (huv (Set.mk_mem_prod (hu ht) hq)).2⟩

theorem potential_at (e : Fin 6) (n : ℕ) {p : E × E} (hp : p ∈ domain e n) :
    ContDiffAt ℝ ∞ (potential e n) p ∧ extDeriv (potential e n) p =
      pull (leaves e) linkProductForm p - pull (difference e n) normalizedAngular p := by
  have hC (t : ℝ) (_ : t ∈ Set.Icc (0:ℝ) 1) :=
    smooth_chord_of_clear e n (z := (t,p)) hp.1.1 hp.1.2
  have hA (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) := smooth_normalizedAngular (hp.2 t ht)
  have hB (t : ℝ) (_ : t ∈ Set.Icc (0:ℝ) 1) := widen_smooth e (z := (t,p)) hp.1
  have hD (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) := smooth_normalizedAngular (widen_ne e (z := (t,p)) ht hp.1)
  have h₁ := Prism.smooth_primitive (a := normalizedAngular) hC hA
  have h₂ := Prism.smooth_primitive (a := normalizedAngular) hB hD
  have h₃ := Prism.smooth_pull (a := roundLinkPrimitive) (leaves_smooth hp.1) (roundLinkPrimitive_smooth (leaves_mem hp.1))
  refine ⟨(h₁.add h₂).sub h₃,?_⟩
  have D₁ := Prism.extDeriv_primitive (a := normalizedAngular) hC hA
    (fun t ht ↦ extDeriv_normalizedAngular (hp.2 t ht))
  have D₂ := Prism.extDeriv_primitive (a := normalizedAngular) hB hD
    (fun t ht ↦ extDeriv_normalizedAngular (widen_ne e (z := (t,p)) ht hp.1))
  have D₃ := pull_roundLinkPrimitive (isOpen_regular e) (leaves e)
    (fun _ hy ↦ (leaves_smooth hy).contDiffWithinAt) (fun _ hy ↦ leaves_mem hy) hp.1
  have e1 : (fun y : E × E ↦ chord e n (1,y)) = fun y ↦ coreChord e y.1 y.2 := funext fun y ↦ chord_finish e n y.1 y.2
  have e0 : (fun y : E × E ↦ chord e n (0,y)) = difference e n := funext fun y ↦ chord_start e n y.1 y.2
  rw [e1,e0] at D₁
  rw [readout_germ hp.1,readout_neg hp.1] at D₂
  change extDeriv (Prism.pull (leaves e) roundLinkPrimitive) p =
    Prism.pull (linkChord 1 ∘ leaves e) normalizedAngular p - Prism.pull (leaves e) linkProductForm p at D₃
  change extDeriv _ p = Prism.pull (leaves e) linkProductForm p - Prism.pull (difference e n) normalizedAngular p
  have hsum : ContDiffAt ℝ ∞ (Prism.primitive (chord e n) normalizedAngular + Prism.primitive (widen e) normalizedAngular) p := h₁.add h₂
  rw [potential,IntervalPrimitive.extDeriv_sub (hsum.differentiableAt (by simp)) (h₃.differentiableAt (by simp)),
    extDeriv_add (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp)),D₁,D₂,D₃]
  abel

/-- Valid in every slot at points of the complete unfilled product,
including its boundary. -/
theorem potential_identity {R : Fin 4 → ℝ} {r : Fin 4 → Fin 3 → ℝ} (hr : ∀ i j, 0 < r i j)
    {n : ℕ} (hn : nonzero R r n) (e : Fin 6) {p : E × E}
    (hx : p.1 ∈ body (owner (true,e)) R r) (hy : p.2 ∈ body (owner (false,e)) R r) :
    ContDiffAt ℝ ∞ (potential e n) p ∧ extDeriv (potential e n) p =
      pull (leaves e) linkProductForm p - pull (difference e n) normalizedAngular p :=
  potential_at e n ⟨body_regular hr hx hy,fun t _ ↦ hn e t _ hx _ hy⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem moving_at (e : Fin 6) (n : ℕ) {f : X → E × E} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hp : f x ∈ domain e n) :
    extDeriv (Prism.pull f (potential e n)) x =
      pull (leaves e ∘ f) linkProductForm x - pull (difference e n ∘ f) normalizedAngular x := by
  obtain ⟨hsm,hd⟩ := potential_at e n hp
  have hf' := hf.differentiableAt (by simp)
  have ht := pull_compose linkProductForm hf' ((leaves_smooth hp.1).differentiableAt (by simp))
  have hs := pull_compose normalizedAngular hf' ((smooth_difference e n).differentiable (by simp) _)
  rw [Prism.extDeriv_pull hf hsm]
  change (extDeriv (potential e n) (f x)).compContinuousLinearMap (fderiv ℝ f x) = _
  rw [hd,← ht,← hs]
  ext v
  rfl

theorem moving_identity {R : Fin 4 → ℝ} {r : Fin 4 → Fin 3 → ℝ} (hr : ∀ i j, 0 < r i j)
    {n : ℕ} (hn : nonzero R r n) (e : Fin 6) {f : X → E × E} {x : X} (hf : ContDiffAt ℝ ∞ f x)
    (hx : (f x).1 ∈ body (owner (true,e)) R r) (hy : (f x).2 ∈ body (owner (false,e)) R r) :
    extDeriv (Prism.pull f (potential e n)) x =
      pull (leaves e ∘ f) linkProductForm x - pull (difference e n ∘ f) normalizedAngular x :=
  moving_at e n hf ⟨body_regular hr hx hy,fun t _ ↦ hn e t _ hx _ hy⟩

/-- The geometric and differential requirements hold together with one
scale for all vertices, all compatible fillings and every spatial edge. -/
theorem simultaneous (R : Fin 4 → ℝ) (r : Fin 4 → Fin 3 → ℝ) (hr : ∀ i j, 0 < r i j) :
    ∃ n : ℕ, nonzero R r n ∧ ∀ i j, i ≠ j → ∀ f g, compatible i j f g →
      Disjoint ((place i n).chart '' piece i (R i) (r i) f)
        ((place j n).chart '' piece j (R j) (r j) g) :=
  ((six_edges R r hr).and (all_fillings R r hr)).exists

end
end SixEdgeForms
end Submission.Obl.Surgery__localizedTetrahedronTori
