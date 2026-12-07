import Submission.Obl.hs304_sphere_telescope_lower_connectivity.TelescopeStages

/-!
# Compact maps into a telescope come from finite stages up to homotopy
-/

namespace Submission.Obl.hs304_sphere_telescope_lower_connectivity

open scoped unitInterval Topology

universe u v

variable {X : Type u} [TopologicalSpace X]

noncomputable section

def telescopeBelow (f : ℕ → C(X, X)) (a : ℕ) : Set (Telescope f) :=
  {t | telescopeHeight f t < (a : ℝ)}

theorem isOpen_telescopeBelow (f : ℕ → C(X, X)) (a : ℕ) : IsOpen (telescopeBelow f a) :=
  isOpen_lt (telescopeHeight f).continuous continuous_const

def telescopeStageInclusion (f : ℕ → C(X, X)) (a : ℕ) : C(X, Telescope f) :=
  (cylinderInclusion f a).comp ⟨fun x => (0, x), by fun_prop⟩

@[simp]
theorem telescopeStageInclusion_apply (f : ℕ → C(X, X)) (a : ℕ) (x : X) :
    telescopeStageInclusion f a x = cylinderInclusion f a (0, x) := rfl

/-- A total function used only on the open part of height below `a`.
The value outside this open part is immaterial. -/
def telescopeStageCoordinateAux (f : ℕ → C(X, X)) (a : ℕ) (x₀ : X)
    (p : ℕ × (I × X)) : X :=
  if (p.1 : ℝ) + (p.2.1 : ℝ) < (a : ℝ) then forwardComposite f p.1 a p.2.2 else x₀

theorem telescopeStageCoordinateAux_glue (f : ℕ → C(X, X)) (a : ℕ) (x₀ : X)
    (i : ℕ) (x : X) :
    telescopeStageCoordinateAux f a x₀ (i, 1, x) =
      telescopeStageCoordinateAux f a x₀ (i + 1, 0, f i x) := by
  change (if (i : ℝ) + 1 < (a : ℝ) then forwardComposite f i a x else x₀) =
    (if ((i + 1 : ℕ) : ℝ) + 0 < (a : ℝ) then forwardComposite f (i + 1) a (f i x) else x₀)
  simp only [Nat.cast_add, Nat.cast_one, add_zero]
  by_cases hi : (i : ℝ) + 1 < (a : ℝ)
  · simp only [ite_eq_left hi]
    have hia : i < a := by exact_mod_cast (show (i : ℝ) < (a : ℝ) by linarith)
    rw [forwardComposite_glue f hia]
    rfl
  · simp only [ite_eq_right hi]

def telescopeStageCoordinate (f : ℕ → C(X, X)) (a : ℕ) (x₀ : X) : Telescope f → X :=
  Quot.lift (telescopeStageCoordinateAux f a x₀) (by
    rintro p q ⟨i, x, rfl, rfl⟩
    exact telescopeStageCoordinateAux_glue f a x₀ i x)

@[simp]
theorem telescopeStageCoordinate_mk (f : ℕ → C(X, X)) (a : ℕ) (x₀ : X)
    (p : ℕ × (I × X)) :
    telescopeStageCoordinate f a x₀ (Quot.mk _ p) = telescopeStageCoordinateAux f a x₀ p := rfl

theorem continuous_telescopeStageCoordinate (f : ℕ → C(X, X)) (a : ℕ) (x₀ : X) :
    Continuous (fun t : telescopeBelow f a => telescopeStageCoordinate f a x₀ t.val) := by
  have hq := (isQuotientMap_quot_mk (r := telescopeRel f)).restrictPreimage_isOpen
    (isOpen_telescopeBelow f a)
  apply hq.continuous_iff.mpr
  have hc : Continuous (fun p : ℕ × (I × X) => forwardComposite f p.1 a p.2.2) := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    exact (forwardComposite f i a).continuous.comp continuous_snd
  convert hc.comp continuous_subtype_val using 1
  funext p
  change telescopeStageCoordinate f a x₀ (Quot.mk _ p.val) =
    forwardComposite f p.val.1 a p.val.2.2
  exact ite_eq_left p.property

def telescopeRetraction (f : ℕ → C(X, X)) (a : ℕ) (x₀ : X) :
    C(telescopeBelow f a, X) :=
  ⟨fun t => telescopeStageCoordinate f a x₀ t.val, continuous_telescopeStageCoordinate f a x₀⟩

theorem telescopeCollapse_eq_stage (f : ℕ → C(X, X)) (a : ℕ) (x₀ : X)
    (t : Telescope f) (ht : t ∈ telescopeBelow f a) :
    telescopeCollapse f a t = telescopeStageInclusion f a (telescopeStageCoordinate f a x₀ t) := by
  induction t using Quot.inductionOn with
  | h p =>
    rcases p with ⟨i, s, x⟩
    have hp : (i : ℝ) + (s : ℝ) < (a : ℝ) := ht
    have hi : i < a := by
      exact_mod_cast lt_of_le_of_lt (le_add_of_nonneg_right s.property.1) hp
    simp only [telescopeCollapse_mk, ite_eq_left hi, telescopeStageInclusion_apply,
      telescopeStageCoordinate_mk, telescopeStageCoordinateAux, ite_eq_left hp]

/-- Any compact-source map into the telescope is homotopic to a map landing in
one sphere stage. This is the topological input for homotopy direct limits. -/
theorem compact_homotopic_stage (f : ℕ → C(X, X)) (x₀ : X)
    {K : Type v} [TopologicalSpace K] [CompactSpace K] (g : C(K, Telescope f)) :
    ∃ (a : ℕ) (h : C(K, X)), g.Homotopic ((telescopeStageInclusion f a).comp h) := by
  obtain ⟨a, ha⟩ := compact_height_bound f g
  let g' : C(K, telescopeBelow f a) := ⟨fun x => ⟨g x, ha x⟩, g.continuous.subtype_mk _⟩
  let h : C(K, X) := (telescopeRetraction f a x₀).comp g'
  have he : (telescopeCollapse f a).comp g = (telescopeStageInclusion f a).comp h := by
    ext x
    exact telescopeCollapse_eq_stage f a x₀ (g x) (ha x)
  refine ⟨a, h, ?_⟩
  simpa only [ContinuousMap.id_comp, he] using
    (telescopeCollapse_homotopic f a).comp (ContinuousMap.Homotopic.refl g)

end

end Submission.Obl.hs304_sphere_telescope_lower_connectivity
