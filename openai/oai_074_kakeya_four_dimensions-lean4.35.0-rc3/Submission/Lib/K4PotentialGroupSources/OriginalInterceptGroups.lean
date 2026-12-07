/- Adapted from: here:o267
   session x0945, OriginalInterceptGroups.lean,
   commits499d1f20 and7ad65833, with the finite-family extension developed here. -/
import Submission.Lib.K4PotentialGroupSources.OwnInterceptMenus
import Submission.Lib.K4PotentialStripAtlas.OriginalSharePruning

namespace Submission.Lib.K4PotentialGroupSources.OriginalInterceptGroups

open MvPolynomial Set MeasureTheory Submission.Lib.K4PotentialStripAtlas
open scoped BigOperators ENNReal

noncomputable section

def code {W T : ℕ} (p : Submission.Lib.K4PotentialStripAtlas.Narrowing.StripParent W T)
    (P : MvPolynomial (Fin 3) ℝ) (width : ℝ) (x : Event) : ℤ :=
  ⌊OwnInterceptMenus.intercept p.test P p.start x.1 / width⌋

def source {W T : ℕ} (p : Submission.Lib.K4PotentialStripAtlas.Narrowing.StripParent W T)
    (P : MvPolynomial (Fin 3) ℝ) (width : ℝ) (g : ℤ) : Set Event :=
  p.incidences ∩ code p P width ⁻¹' {g}

theorem measurable_code {W T : ℕ} (p : Submission.Lib.K4PotentialStripAtlas.Narrowing.StripParent W T)
    (P : MvPolynomial (Fin 3) ℝ) (width : ℝ) : Measurable (code p P width) :=
  Int.measurable_floor.comp
    (((OwnInterceptMenus.measurable_intercept p.test P p.start).comp measurable_fst).div_const width)

theorem measurableSet_source {W T : ℕ} (p : Submission.Lib.K4PotentialStripAtlas.Narrowing.StripParent W T)
    (P : MvPolynomial (Fin 3) ℝ) (width : ℝ) (g : ℤ)
    (hp : MeasurableSet p.incidences) : MeasurableSet (source p P width g) :=
  hp.inter ((measurableSet_singleton g).preimage (measurable_code p P width))

theorem source_disjoint {W T : ℕ} (p : Submission.Lib.K4PotentialStripAtlas.Narrowing.StripParent W T)
    (P : MvPolynomial (Fin 3) ℝ) (width : ℝ) {g g' : ℤ} (hne : g ≠ g') :
    Disjoint (source p P width g) (source p P width g') := by
  apply disjoint_left.mpr
  intro x hx hx'
  exact hne (hx.2.symm.trans hx'.2)

/-- The group split preserves the full original source measure. The
catalogue is finite, but its size never enters the later share loss. -/
theorem source_mass_partition {W T : ℕ} (p : Submission.Lib.K4PotentialStripAtlas.Narrowing.StripParent W T)
    (P : MvPolynomial (Fin 3) ℝ) (width : ℝ)
    (hp : MeasurableSet p.incidences) (G : Finset ℤ)
    (hG : ∀ x ∈ p.incidences, code p P width x ∈ G) (μ : Measure Event) :
    (∑ g ∈ G, μ (source p P width g)) = μ p.incidences := by
  classical
  have hcover : (⋃ g ∈ G, source p P width g) = p.incidences := by
    ext x
    constructor
    · intro hx
      obtain ⟨g, _, hg⟩ := mem_iUnion₂.mp hx
      exact hg.1
    · intro hx
      exact mem_iUnion₂.mpr ⟨code p P width x, hG x hx, hx, rfl⟩
  rw [← hcover, measure_biUnion_finset]
  · intro g _ g' _ hne
    exact source_disjoint p P width hne
  · intro g _
    exact measurableSet_source p P width g hp

def familySource {α ι : Type*} {W T : ℕ}
    (p : α → Submission.Lib.K4PotentialStripAtlas.Narrowing.StripParent W T) (P : α → MvPolynomial (Fin 3) ℝ)
    (width : α → ℝ) (U : α → Set Event) (parent : ι → α) (group : ι → ℤ)
    (i : ι) : Set Event :=
  U (parent i) ∩ source (p (parent i)) (P (parent i)) (width (parent i)) (group i)

/-- Literal original own fits supply a threefold terminal list for all
parent/group sources. Thus the SAME original-world disintegration can be
pruned before any observation-readable base-cell refinement. -/
theorem original_group_share_pruning {α ι : Type*} [Fintype ι]
    {W T M D : ℕ} {N κ depth : ℝ}
    (p : α → Submission.Lib.K4PotentialStripAtlas.Narrowing.StripParent W T) (B h : Fin W → ℝ)
    (Eworld : Fin W → Set Event)
    (hp : ∀ a, (p a).Valid N M D κ depth B Eworld)
    (P : α → MvPolynomial (Fin 3) ℝ) (width Eown : α → ℝ)
    (hκ : 0 ≤ κ) (hB : ∀ w, 0 < B w) (hh : ∀ w, 0 < h w)
    (hsmall : ∀ w, h w ≤ Submission.Lib.K4XInterface.gδ N depth)
    (hwidth : ∀ a, 0 < width a)
    (hbudget : ∀ a, Eown a + 2 * κ * h (p a).world ≤ width a)
    (hfit : ∀ a, ∀ l ∈ (p a).trajectories,
      ∀ t ∈ Icc (p a).start ((p a).start + ((2 : ℝ) ^ T)⁻¹),
        |eval (point l t) (p a).test - eval (fun j : Fin 3 => point l t j.castSucc) (P a) -
          OwnInterceptMenus.intercept (p a).test (P a) (p a).start l| ≤ Eown a)
    (oldList : Fin W → Observation → Finset α)
    (hknown : ∀ a x, x ∈ (p a).incidences →
      a ∈ oldList (p a).world (observe (B (p a).world) (h (p a).world) x))
    (K : ℕ) (hK : ∀ w o, (oldList w o).card ≤ K)
    (U : α → Set Event) (hU : ∀ a, MeasurableSet (U a))
    (parent : ι → α) (group : ι → ℤ)
    (hinj : Function.Injective fun i => (parent i, group i))
    (μ : Fin W → Measure Event) [∀ w, IsFiniteMeasure (μ w)]
    (weight : Fin W → ENNReal) (θ : ENNReal) :
    (∀ i, MeasurableSet (originalShareSource μ (fun w => observe (B w) (h w))
      (fun i => (p (parent i)).world) (familySource p P width U parent group) θ i)) ∧
    (∑ i, weight (p (parent i)).world *
      μ (p (parent i)).world (familySource p P width U parent group i)) ≤
    (∑ i, weight (p (parent i)).world * μ (p (parent i)).world
      (originalShareSource μ (fun w => observe (B w) (h w))
        (fun i => (p (parent i)).world) (familySource p P width U parent group) θ i)) +
      (3 * K : ENNReal) * θ * ∑ w, weight w * μ w univ := by
  classical
  let obs : Fin W → Event → Observation := fun w => observe (B w) (h w)
  let lst (w : Fin W) (o : Observation) : Finset ι :=
    OwnInterceptMenus.labelMenu parent group (oldList w o) (fun a => (p a).test) P
      (fun a => B (p a).world) (fun a => h (p a).world) width o
  have hobs : ∀ w, Measurable (obs w) := by
    intro w
    dsimp [obs, observe, point, Submission.Lib.K4PotentialStripAtlas.observe,
      Submission.Lib.K4PotentialStripAtlas.point, Submission.Lib.K4PotentialPlaneMenus.observe,
      Submission.Lib.K4PotentialPlaneMenus.point]
    fun_prop
  have hF : ∀ i, MeasurableSet (familySource p P width U parent group i) := by
    intro i
    exact (hU (parent i)).inter (measurableSet_source _ _ _ _
      (hp (parent i)).2.2.2.2.2.2.2.1)
  have hlisted : ∀ i x, x ∈ familySource p P width U parent group i →
      i ∈ lst (p (parent i)).world (obs (p (parent i)).world x) := by
    intro i x hx
    have hinc := hx.2.1
    apply OwnInterceptMenus.mem_labelMenu parent group _ _ _ _ _ _ _ i
      (hknown (parent i) x hinc)
    have hcode := OwnInterceptMenus.code_mem_menu_of_valid (p (parent i)) (hp (parent i))
      (P (parent i)) hκ (hB _) (hh _) (hsmall _) (hwidth _) (hbudget _) (hfit _) x hinc
    change code (p (parent i)) (P (parent i)) (width (parent i)) x ∈ _ at hcode
    rw [hx.2.2] at hcode
    exact hcode
  have hcard : ∀ w o, (lst w o).card ≤ 3 * K := by
    intro w o
    exact (OwnInterceptMenus.labelMenu_card parent group hinj _ _ _ _ _ _ o).trans
      (Nat.mul_le_mul_left 3 (hK w o))
  simpa only [obs, Nat.cast_mul, Nat.cast_ofNat] using
    original_share_pruning μ weight obs hobs (fun i => (p (parent i)).world)
      (familySource p P width U parent group) hF lst hlisted (3 * K) hcard θ

end

end Submission.Lib.K4PotentialGroupSources.OriginalInterceptGroups
