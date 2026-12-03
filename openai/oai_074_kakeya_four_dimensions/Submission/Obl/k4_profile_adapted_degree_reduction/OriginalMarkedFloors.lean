import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCoreCritical

/-! Restore full original references on every retained finite core mark,
before choosing any intercept class. The marks may already include density
and derivative cuts. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalMarkedFloors

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCoreCritical

noncomputable section
set_option autoImplicit false

theorem preclass_floor_world_cut {d : ProblemData} {k m Mp Dp : ℕ}
    {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ)
    {a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p}
    {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ} {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df q α e H)
    (hN : 0 ≤ d.N k) (hν : ∀ w, IsProbabilityMeasure (d.ν k w))
    (hω : ∀ w, 0 ≤ d.ω k w) (hω1 : ∑ w,d.ω k w=1)
    {ι : Type*} [Fintype ι]
    (marks : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α) → ι → Set Incidence)
    (hm : ∀ b i, MeasurableSet (marks b i)) (θ : ENNReal) :
    ∃ bad : Fin (d.W k) → Set Incidence, (∀ w, MeasurableSet (bad w)) ∧
      (∑ w,ENNReal.ofReal (d.ω k w)*d.incidenceMeasure k w (bad w)) ≤
        (Fintype.card ι : ENNReal)*θ*(ENNReal.ofReal (d.N k ^ α)*ENNReal.ofReal (m : ℝ)) ∧
      ∀ b i z, z ∈ marks b i → z ∉ bad (p.world b.1) →
        θ*originalReference p (d.ω k) (d.ν k) b.1 ≤
          ENNReal.ofReal (d.ω k (p.world b.1))*d.incidenceMeasure k (p.world b.1) (marks b i) := by
  classical
  let mass := fun b i => ENNReal.ofReal (d.ω k (p.world b.1))*
    d.incidenceMeasure k (p.world b.1) (marks b i)
  let omitted := fun b i => if mass b i < θ*originalReference p (d.ω k) (d.ν k) b.1
    then marks b i else ∅
  have hOm b i : MeasurableSet (omitted b i) := by
    dsimp only [omitted]
    split_ifs
    · exact hm b i
    · exact MeasurableSet.empty
  have hbill b i : ENNReal.ofReal (d.ω k (p.world b.1))*
      d.incidenceMeasure k (p.world b.1) (omitted b i) ≤
        θ*originalReference p (d.ω k) (d.ν k) b.1 := by
    dsimp only [omitted]
    split_ifs with h
    · exact h.le
    · simp
  obtain ⟨bad,hbad,hcost,hsub⟩ := marked_world_exception hp ha hN hν hω hω1 omitted hOm θ hbill
  refine ⟨bad,hbad,hcost,?_⟩
  intro b i z hz hnot
  by_contra hn
  have hlt : mass b i < θ*originalReference p (d.ω k) (d.ν k) b.1 := lt_of_not_ge hn
  apply hnot
  apply hsub b i
  dsimp only [omitted]
  rw [if_pos hlt]
  exact hz

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalMarkedFloors
