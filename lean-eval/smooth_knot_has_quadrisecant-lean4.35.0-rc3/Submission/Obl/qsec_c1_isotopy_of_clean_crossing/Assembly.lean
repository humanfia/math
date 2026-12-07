import Mathlib
import ChallengeDeps
import Submission.Seed.Quadrisecant.ChordArc

open LeanEval.KnotTheory.Quadrisecant

namespace Submission.Obl.qsec_c1_isotopy_of_clean_crossing

/-- The slice conditions needed by the isotopy theorem. -/
def RegularPeriodic (f : ℝ → Space) : Prop :=
  Function.Periodic f period ∧ Set.InjOn f (Set.Ico (0 : ℝ) period) ∧
    ∀ t : ℝ, deriv f t ≠ 0

/-- A family with a jointly continuous first derivative in the curve parameter. -/
structure FamilyData (H : ℝ → ℝ → Space) : Prop where
  continuous : Continuous (fun p : ℝ × ℝ => H p.1 p.2)
  differentiable : ∀ s : ℝ, Differentiable ℝ (fun t : ℝ => H t s)
  continuous_deriv : Continuous (fun p : ℝ × ℝ => deriv (fun t : ℝ => H t p.2) p.1)
  slices : ∀ s ∈ Set.Icc (0 : ℝ) 1, RegularPeriodic (fun t : ℝ => H t s)

/-- C¹ isotopy of parametrized periodic curves, with a family defined on the whole plane. -/
def C1Isotopic (f g : ℝ → Space) : Prop :=
  ∃ H : ℝ → ℝ → Space, FamilyData H ∧ (∀ t, H t 0 = f t) ∧ (∀ t, H t 1 = g t)

theorem c1Isotopic_iff (f g : ℝ → Space) :
    C1Isotopic f g ↔ ∃ H : ℝ → ℝ → Space,
      Continuous (fun p : ℝ × ℝ => H p.1 p.2) ∧
      (∀ s : ℝ, Differentiable ℝ (fun t : ℝ => H t s)) ∧
      Continuous (fun p : ℝ × ℝ => deriv (fun t : ℝ => H t p.2) p.1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        Function.Periodic (fun t : ℝ => H t s) period ∧
        Set.InjOn (fun t : ℝ => H t s) (Set.Ico (0 : ℝ) period) ∧
        ∀ t : ℝ, deriv (fun t : ℝ => H t s) t ≠ 0) ∧
      (∀ t : ℝ, H t 0 = f t) ∧ (∀ t : ℝ, H t 1 = g t) := by
  constructor
  · rintro ⟨H, hH, h0, h1⟩
    exact ⟨H, hH.continuous, hH.differentiable, hH.continuous_deriv, hH.slices, h0, h1⟩
  · rintro ⟨H, hc, hd, hdc, hs, h0, h1⟩
    exact ⟨H, ⟨hc, hd, hdc, hs⟩, h0, h1⟩

theorem FamilyData.time_comp {H : ℝ → ℝ → Space} (hH : FamilyData H)
    {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφI : Set.MapsTo φ (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)) :
    FamilyData (fun t s => H t (φ s)) where
  continuous := hH.continuous.comp (continuous_fst.prodMk (hφ.comp continuous_snd))
  differentiable := fun s => hH.differentiable (φ s)
  continuous_deriv :=
    hH.continuous_deriv.comp (continuous_fst.prodMk (hφ.comp continuous_snd))
  slices := fun s hs => hH.slices (φ s) (hφI hs)

theorem C1Isotopic.refl {f : ℝ → Space} (hd : Differentiable ℝ f)
    (hc : Continuous (deriv f)) (hf : RegularPeriodic f) : C1Isotopic f f := by
  exact ⟨fun t _ => f t,
    ⟨hd.continuous.comp continuous_fst, fun _ => hd, hc.comp continuous_fst, fun _ _ => hf⟩,
    fun _ => rfl, fun _ => rfl⟩

theorem C1Isotopic.symm {f g : ℝ → Space} (h : C1Isotopic f g) : C1Isotopic g f := by
  obtain ⟨H, hH, h0, h1⟩ := h
  refine ⟨fun t s => H t (1 - s), hH.time_comp (continuous_const.sub continuous_id) ?_,
    ?_, ?_⟩
  · intro s hs
    constructor <;> linarith [hs.1, hs.2]
  · simpa using h1
  · simpa using h0

/-- Concatenation does not require differentiability in the isotopy parameter. -/
theorem C1Isotopic.trans {f g k : ℝ → Space} (hfg : C1Isotopic f g)
    (hgk : C1Isotopic g k) : C1Isotopic f k := by
  obtain ⟨A, hA, hA0, hA1⟩ := hfg
  obtain ⟨B, hB, hB0, hB1⟩ := hgk
  let H : ℝ → ℝ → Space := fun t s => if s ≤ 1 / 2 then A t (2 * s) else B t (2 * s - 1)
  have hderiv (t s : ℝ) : deriv (fun u => H u s) t =
      if s ≤ 1 / 2 then deriv (fun u => A u (2 * s)) t
      else deriv (fun u => B u (2 * s - 1)) t := by
    by_cases hs : s ≤ 1 / 2 <;> simp only [H, hs, ↓reduceIte]
  have hmatch (t : ℝ) : A t (2 * (1 / 2)) = B t (2 * (1 / 2) - 1) := by
    norm_num
    exact (hA1 t).trans (hB0 t).symm
  refine ⟨H, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · apply (hA.continuous.comp (continuous_fst.prodMk
        (continuous_const.mul continuous_snd))).if_le
      (hB.continuous.comp (continuous_fst.prodMk
        ((continuous_const.mul continuous_snd).sub continuous_const)))
      continuous_snd continuous_const
    intro p hp
    change A p.1 (2 * p.2) = B p.1 (2 * p.2 - 1)
    rw [hp]
    exact hmatch p.1
  · intro s
    by_cases hs : s ≤ 1 / 2
    · simpa only [H, hs, ↓reduceIte] using hA.differentiable (2 * s)
    · simpa only [H, hs, ↓reduceIte] using hB.differentiable (2 * s - 1)
  · simp_rw [hderiv]
    apply (hA.continuous_deriv.comp (continuous_fst.prodMk
        (continuous_const.mul continuous_snd))).if_le
      (hB.continuous_deriv.comp (continuous_fst.prodMk
        ((continuous_const.mul continuous_snd).sub continuous_const)))
      continuous_snd continuous_const
    intro p hp
    change deriv (fun t => A t (2 * p.2)) p.1 =
      deriv (fun t => B t (2 * p.2 - 1)) p.1
    rw [hp, funext hmatch]
  · intro s hs
    by_cases hs' : s ≤ 1 / 2
    · simpa only [H, hs', ↓reduceIte] using
        hA.slices (2 * s) ⟨by linarith [hs.1], by linarith⟩
    · simpa only [H, hs', ↓reduceIte] using
        hB.slices (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
  · intro t
    simpa [H] using hA0 t
  · intro t
    norm_num [H]
    exact hB1 t

/-- Clamp a strip family to produce a family on the whole plane. -/
theorem c1Isotopic_of_strip {f g : ℝ → Space} (H : ℝ → ℝ → Space)
    (hc : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1})
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, Differentiable ℝ (fun t => H t s))
    (hcd : ContinuousOn (fun p : ℝ × ℝ => deriv (fun t => H t p.2) p.1)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1})
    (hs : ∀ s ∈ Set.Icc (0 : ℝ) 1, RegularPeriodic (fun t => H t s))
    (h0 : ∀ t, H t 0 = f t) (h1 : ∀ t, H t 1 = g t) : C1Isotopic f g := by
  let c : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hccont : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hcI (s : ℝ) : c s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨fun t s => H t (c s), ⟨?_, fun s => hd (c s) (hcI s), ?_,
    fun s _ => hs (c s) (hcI s)⟩, ?_, ?_⟩
  · exact hc.comp_continuous (continuous_fst.prodMk (hccont.comp continuous_snd))
      (fun p => hcI p.2)
  · exact hcd.comp_continuous (continuous_fst.prodMk (hccont.comp continuous_snd))
      (fun p => hcI p.2)
  · simpa [c] using h0
  · simpa [c] using h1

end Submission.Obl.qsec_c1_isotopy_of_clean_crossing
