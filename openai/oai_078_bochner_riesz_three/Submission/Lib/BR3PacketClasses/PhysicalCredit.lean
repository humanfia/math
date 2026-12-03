/-
Adapted from: here:o016

Mixed earlier laws with the exact joint class/source marginal.
-/

import Submission.Lib.BR3Homogenization.FiniteObservations
import Submission.Lib.BR3PacketAssembly.ResampledInformation

namespace Submission.Lib.BR3PacketClasses

open Finset
open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

/-- Every statistic of the literal physical table has exactly its original
fiber masses, including statistics that ignore stochastic aperture labels. -/
theorem physical_table_fiberMass {Ω O D B : Type*} [Fintype Ω] [Fintype O] [Fintype D]
    (p : Ω → ℝ) (site : Ω → O) (label : Ω → D) (X : O → D → B) (b : B) :
    fiberMass (fun z : O × D => Submission.Lib.BR3Homogenization.FiniteObservations.table
      p site label z.1 z.2) (fun z => X z.1 z.2) b =
        fiberMass p (fun ω => X (site ω) (label ω)) b := by
  simpa only [fiberMass,Fintype.sum_prod_type] using
    Submission.Lib.BR3Homogenization.FiniteObservations.table_event p site label
      (fun o d => X o d=b)

/-- Zero-probability atoms impose no constraint on physical label identities. -/
theorem fiberMass_eq_on_positive {Ω B : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X Y : Ω → B)
    (hXY : ∀ ω, 0 < p ω → X ω=Y ω) (b : B) : fiberMass p X b=fiberMass p Y b := by
  classical
  unfold fiberMass
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hω : 0 < p ω
  · rw [hXY ω hω]
  · have hz : p ω=0 := le_antisymm (not_lt.mp hω) (hp ω)
    simp only [hz,ite_self]

/-- Mixed pointwise credit passes to the actual physical observation table.
Only support identities for the geometric statistics are needed; physical
rows may merge arbitrarily many original sample/auxiliary-label copies. -/
theorem physical_table_credit {Ω O D P W : Type*}
    [Fintype Ω] [Fintype O] [Fintype D]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (site : Ω → O) (label : Ω → D)
    (coarse : Ω → P) (fine : Ω → W) (physCoarse : O → D → P) (physFine : O → D → W)
    (hc : ∀ ω, 0 < p ω → physCoarse (site ω) (label ω)=coarse ω)
    (hf : ∀ ω, 0 < p ω → physFine (site ω) (label ω)=fine ω)
    {z : ℝ} (hcredit : ∀ c w, fiberMass p (fun ω => (fine ω,coarse ω)) (w,c) ≤
      z*fiberMass p coarse c) :
    let q := fun a : O × D => Submission.Lib.BR3Homogenization.FiniteObservations.table p site label a.1 a.2
    ∀ c w, fiberMass q (fun a => (physFine a.1 a.2,physCoarse a.1 a.2)) (w,c) ≤
      z*fiberMass q (fun a => physCoarse a.1 a.2) c := by
  dsimp only
  intro c w
  rw [physical_table_fiberMass p site label (fun o d => (physFine o d,physCoarse o d)) (w,c),
    physical_table_fiberMass p site label physCoarse c]
  rw [fiberMass_eq_on_positive p hp _ coarse hc c,
    fiberMass_eq_on_positive p hp _ (fun ω => (fine ω,coarse ω))
      (fun ω hω => Prod.ext (hf ω hω) (hc ω hω)) (w,c)]
  exact hcredit c w

/-- Composing a physical statistic with the site map commutes with the
finite pushforward. The statistic alphabet need not be finite. -/
theorem site_marginal_fiberMass {Ω O B : Type*} [Fintype Ω] [Fintype O]
    (p : Ω → ℝ) (site : Ω → O) (X : O → B) (b : B) :
    fiberMass (fiberMass p site) X b=fiberMass p (fun ω => X (site ω)) b := by
  classical
  simpa only [fiberMass,mul_ite,mul_one,mul_zero] using
    fiber_sum_mul p site (fun o => if X o=b then 1 else 0)

/-- Credit belongs to the prescribed physical source marginal, so it
holds for ANY earlier aperture table with that exact row marginal.
This attaches the returned credit to the same test as its score bound. -/
theorem credit_of_prescribed_site_marginal {Ω O D P W : Type*}
    [Fintype Ω] [Fintype O] [Fintype D]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (site : Ω → O)
    (q : O → D → ℝ) (hrow : ∀ o, (∑ d, q o d)=fiberMass p site o)
    (coarse : Ω → P) (fine : Ω → W) (physCoarse : O → P) (physFine : O → W)
    (hc : ∀ ω, 0 < p ω → physCoarse (site ω)=coarse ω)
    (hf : ∀ ω, 0 < p ω → physFine (site ω)=fine ω)
    {z : ℝ} (hcredit : ∀ c w, fiberMass p (fun ω => (fine ω,coarse ω)) (w,c) ≤
      z*fiberMass p coarse c) :
    ∀ c w, fiberMass (fun a : O × D => q a.1 a.2)
        (fun a => (physFine a.1,physCoarse a.1)) (w,c) ≤
      z*fiberMass (fun a : O × D => q a.1 a.2) (fun a => physCoarse a.1) c := by
  intro c w
  rw [Submission.Lib.BR3PacketAssembly.fiberMass_old_of_row_sums
      (fun a : O × D => q a.1 a.2) (fiberMass p site) hrow
      (fun o => (physFine o,physCoarse o)) (w,c),
    Submission.Lib.BR3PacketAssembly.fiberMass_old_of_row_sums
      (fun a : O × D => q a.1 a.2) (fiberMass p site) hrow physCoarse c,
    site_marginal_fiberMass,site_marginal_fiberMass]
  rw [fiberMass_eq_on_positive p hp _ coarse hc c,
    fiberMass_eq_on_positive p hp _ (fun ω => (fine ω,coarse ω))
      (fun ω hω => Prod.ext (hf ω hω) (hc ω hω)) (w,c)]
  exact hcredit c w

/-- Preserving the joint (class,physical source) marginal preserves EVERY
geometric statistic that also uses the selected numerical class. -/
theorem fiberMass_of_class_rows {J O B : Type*} {A : J → Type*}
    [Fintype J] [Fintype O] [∀ j, Fintype (A j)]
    (mu : J → O → ℝ) (q : O → ((j : J) × A j) → ℝ)
    (hrow : ∀ j o, (∑ a : A j, q o ⟨j,a⟩)=mu j o) (X : J → O → B) (b : B) :
    fiberMass (fun a : O × ((j : J) × A j) => q a.1 a.2) (fun a => X a.2.1 a.1) b=
      fiberMass (fun a : J × O => mu a.1 a.2) (fun a => X a.1 a.2) b := by
  classical
  simp only [fiberMass,Fintype.sum_prod_type,Fintype.sum_sigma]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro o _
  by_cases hx : X j o=b
  · simp only [hx,ite_true,hrow]
  · simp only [hx,ite_false,Finset.sum_const_zero]

end Submission.Lib.BR3PacketClasses
