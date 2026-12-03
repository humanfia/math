-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Chart/Retained.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.TubeCfg
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Incidence

/-!
# The retained law on the original incidence space

Own code of session x0827. A retained graph `W x ⊆ T x` defines the uniform law on its
incidences, viewed on the ORIGINAL incidence space `IΩ P T` (pruned incidences get mass
zero). Every mass of this law that is cut out by a predicate of the point and the line is a
count of retained incidences divided by the total `E = ∑ x, #(W x)`. Conditional masses of a
tube in `ChartInfoVar` are such counts, and a tube-mass ratio is a ratio of counts.
-/

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.Chart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
  (IΩ incPairs mem_incPairs)
open scoped Classical

variable {P : Finset Plane} {T W : Plane → Finset Plane}

/-- The total number of retained incidences. -/
noncomputable def retTotal (P : Finset Plane) (W : Plane → Finset Plane) : ℝ :=
  ∑ x ∈ P, ((W x).card : ℝ)

/-- The uniform law on the retained incidences, on the original incidence space. -/
noncomputable def retLaw (P : Finset Plane) (T W : Plane → Finset Plane) (ω : IΩ P T) : ℝ :=
  if ω.1.2 ∈ W ω.1.1 then 1 / retTotal P W else 0

theorem retTotal_nonneg : 0 ≤ retTotal P W :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem retLaw_nonneg (ω : IΩ P T) : 0 ≤ retLaw P T W ω := by
  unfold retLaw
  split_ifs
  · exact div_nonneg zero_le_one retTotal_nonneg
  · exact le_rfl

/-- A sum over the original incidence space is a double sum over points and pencils. -/
theorem sum_IΩ (F : Plane → Plane → ℝ) :
    ∑ ω : IΩ P T, F ω.1.1 ω.1.2 = ∑ x ∈ P, ∑ l ∈ T x, F x l := by
  have h1 : ∑ ω : IΩ P T, F ω.1.1 ω.1.2 = ∑ q ∈ incPairs P T, F q.1 q.2 :=
    Finset.sum_coe_sort (incPairs P T) (fun q => F q.1 q.2)
  rw [h1]
  unfold incPairs
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_image]
    intro l _ l' _ h
    exact (Prod.mk.injEq _ _ _ _).mp h |>.2
  · intro x _ y _ hxy
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hqx hqy
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hqx
    obtain ⟨l', _, hq⟩ := Finset.mem_image.mp hqy
    exact hxy ((Prod.mk.injEq _ _ _ _).mp hq).1.symm

/-- Masses of the retained law cut out by a predicate of the point and the line are counts. -/
theorem sum_retLaw_filter (hW : ∀ x ∈ P, W x ⊆ T x) (F : Plane → Plane → Prop) :
    (∑ ω : IΩ P T, if F ω.1.1 ω.1.2 then retLaw P T W ω else 0) =
      (∑ x ∈ P, (((W x).filter (F x)).card : ℝ)) / retTotal P W := by
  have h := sum_IΩ (P := P) (T := T)
    (fun x l => if F x l then (if l ∈ W x then 1 / retTotal P W else 0) else 0)
  unfold retLaw
  rw [h, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfil : ((T x).filter (F x)).filter (fun l => l ∈ W x) = (W x).filter (F x) := by
    ext l
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨_, hF⟩, hW'⟩
      exact ⟨hW', hF⟩
    · rintro ⟨hW', hF⟩
      exact ⟨⟨hW x hx hW', hF⟩, hW'⟩
  rw [hfil]
  ring

/-- The retained law is a probability as soon as some incidence is retained. -/
theorem sum_retLaw (hW : ∀ x ∈ P, W x ⊆ T x) (hpos : 0 < retTotal P W) :
    ∑ ω : IΩ P T, retLaw P T W ω = 1 := by
  have h := sum_IΩ (P := P) (T := T)
    (fun x l => if l ∈ W x then 1 / retTotal P W else 0)
  have h' : ∑ ω : IΩ P T, retLaw P T W ω =
      ∑ ω : IΩ P T, (if ω.1.2 ∈ W ω.1.1 then 1 / retTotal P W else 0) := rfl
  rw [h', h]
  have hrow : ∀ x ∈ P, (∑ l ∈ T x, if l ∈ W x then 1 / retTotal P W else 0) =
      ((W x).card : ℝ) / retTotal P W := by
    intro x hx
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfil : (T x).filter (fun l => l ∈ W x) = W x := by
      ext l
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hW x hx h, h⟩⟩
    rw [hfil]
    ring
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_div]
  exact div_self hpos.ne'

end Submission.Obl.br3_ren_wang.SupercriticalChart.Chart
