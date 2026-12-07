-- Adapted from o004 x0003, 7199164.
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.RimParameters
import Submission.Lib.DiskMeridians

open Set Function Complex
open scoped Topology Real

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open Lib.RibbonSurface Lib.RibbonBoundary Lib.BraidedSurface

/-- Oriented angular lifts on the separate boundary components. -/
structure RimClocks {d n : ℕ} (P : Projection d n) where
  degree : Option (Fin d) → ℕ
  positive : ∀ i, 0 < degree i
  clock : Option (Fin d) → (ℝ ≃o ℝ)
  shift : ∀ i t, clock i (t+1) = clock i t + degree i
  base : ∀ i t, P.base (rimParameter i t) = phase (clock i t)

noncomputable def orientedClocks {d n : ℕ} (P : Projection d n) : RimClocks P := by
  choose m a pos shift hb using positive_rim_clock P
  exact ⟨m,pos,a,shift,fun i t => (hb i t).trans (phase_exp _).symm⟩

namespace RimClocks

variable {d n : ℕ} {P : Projection d n} (A : RimClocks P)

abbrev Label := Σ i, Fin (A.degree i)

noncomputable def source (l : A.Label) (t : ℝ) : Plane :=
  rimParameter l.1 ((A.clock l.1).symm (t+l.2.val))

theorem source_continuous (l : A.Label) : Continuous (A.source l) :=
  (rimParameter_continuous l.1).comp ((A.clock l.1).symm.continuous.comp (continuous_id.add_const _))

theorem source_mem (l : A.Label) (t : ℝ) :
    A.source l t ∈ domain d ∧ P.base (A.source l t) = phase t := by
  refine ⟨(rimParameter_mem _ _).1,?_⟩
  rw [source,A.base,OrderIso.apply_symm_apply]
  exact (phase_eq_iff _ _).mpr ⟨l.2.val,by norm_cast⟩

theorem source_injective (t : ℝ) : Injective (fun l => A.source l t) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  obtain rfl : i = j := rimParameter_index h
  obtain ⟨k,hk⟩ := (rimParameter_eq_iff i _ _).mp h
  have eq := congrArg (A.clock i) hk
  rw [drift_int (A.shift i),OrderIso.apply_symm_apply,OrderIso.apply_symm_apply] at eq
  have hr : (a.val:ℝ) = (b.val:ℝ) + (k:ℝ)*A.degree i := by linarith
  have hz : (a.val:ℤ) = (b.val:ℤ) + k*A.degree i := by exact_mod_cast hr
  have ha : (a.val:ℤ) < A.degree i := by exact_mod_cast a.isLt
  have hb : (b.val:ℤ) < A.degree i := by exact_mod_cast b.isLt
  have modEq := congrArg (fun x : ℤ => x % (A.degree i:ℤ)) hz
  simp only [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg a.val) ha,
    Int.emod_eq_of_lt (Int.natCast_nonneg b.val) hb] at modEq
  exact congrArg (Sigma.mk i) (Fin.ext (by exact_mod_cast modEq))

theorem source_range (t : ℝ) :
    range (fun l => A.source l t) = {x | x ∈ domain d ∧ P.base x = phase t} := by
  apply (range_eq_iff _ _).mpr
  refine ⟨fun l => A.source_mem l t,?_⟩
  rintro x ⟨hd,hb⟩
  have rim : x ∈ Lib.RibbonSurface.rim d := (P.boundary x hd).mp (hb ▸ phase_norm t)
  obtain ⟨i,s,rfl⟩ := exists_rimParameter rim
  obtain ⟨k,hk⟩ := (phase_eq_iff _ _).mp ((A.base i s).symm.trans hb)
  have pos : (0:ℤ) < A.degree i := by exact_mod_cast A.positive i
  let q := k / (A.degree i:ℤ)
  let r := k % (A.degree i:ℤ)
  have hr : 0 ≤ r := Int.emod_nonneg _ pos.ne'
  have hl : r < (A.degree i:ℤ) := Int.emod_lt_of_pos _ pos
  let j : Fin (A.degree i) := ⟨r.toNat,by omega⟩
  have jr : (j.val:ℤ) = r := Int.toNat_of_nonneg hr
  have kd : k = (j.val:ℤ) + q * A.degree i := by
    rw [jr,mul_comm q]
    exact (Int.emod_add_mul_ediv _ _).symm
  have kr : (k:ℝ) = j.val + (q:ℝ)*A.degree i := by exact_mod_cast kd
  have time : (A.clock i).symm (t+j.val) = s + ((-q:ℤ):ℝ) := by
    apply (A.clock i).injective
    rw [OrderIso.apply_symm_apply,drift_int (A.shift i),hk]
    push_cast
    linarith
  refine ⟨⟨i,j⟩,?_⟩
  change rimParameter i ((A.clock i).symm (t+j.val)) = rimParameter i s
  exact (rimParameter_eq_iff i _ _).mpr ⟨-q,time⟩

/-- The marked sheets over every base angle are all distinct, including points
belonging to different laps of one boundary component. -/
noncomputable def fiberEquiv (t : ℝ) :
    A.Label ≃ {x : Plane // x ∈ domain d ∧ P.base x = phase t} :=
  (Equiv.ofInjective _ (A.source_injective t)).trans (Equiv.cast
    (congrArg (fun s : Set Plane => ↥s) (A.source_range t)))

theorem total_degree : ∑ i, A.degree i = n := by
  have reg : phase 0 ∉ P.base '' (P.ramification : Set Plane) := by
    rintro ⟨x,hx,he⟩
    have xi := P.interiorPoints x hx
    exact xi.2 ((P.boundary x xi.1).mp (he ▸ phase_norm 0))
  obtain ⟨e⟩ := P.sheets (phase 0) (phase_norm 0).le reg
  simpa [Label,Fintype.card_sigma] using Fintype.card_congr ((A.fiberEquiv 0).trans e)

theorem fiber_coordinates (q : Plane → ℂ) (t : ℝ) :
    range (fun l => q (A.source l t)) = q '' {x | x ∈ domain d ∧ P.base x = phase t} := by
  rw [← A.source_range t]
  exact range_comp q _

theorem coordinates_injective {q : Plane → ℂ} (hq : FiberEmbedding P q) (t : ℝ) :
    Injective (fun l => q (A.source l t)) := by
  intro i j he
  apply A.source_injective t
  exact hq.2.2.1 (A.source_mem i t).1 (A.source_mem j t).1
    (Prod.ext ((A.source_mem i t).2.trans (A.source_mem j t).2.symm) he)

end RimClocks

end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
