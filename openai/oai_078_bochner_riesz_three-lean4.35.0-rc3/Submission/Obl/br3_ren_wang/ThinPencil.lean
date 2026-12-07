import Submission.Lib.BR3TwoSided.Basic
import Submission.Lib.BR3AffineGain.SamplingCore.PointGrid
import Submission.Obl.br3_isotropic_grid_projections.Counting
import Submission.Lib.BR3ABCTools.FiberMass

namespace Submission.Obl.br3_ren_wang.ThinPencil

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane Nonconcentrated residual)
open Submission.Lib.BR3TwoSided (Rate)
open Submission.Lib.BR3AffineGain.SamplingCore (scalarCell scalarCell_close scalarCell_card)

/-- A point upper law bounds the actual points in one width-rho strip.
The proof uses horizontal cells and original point balls, including
radii larger than one. No pencil dimension is required. -/
theorem point_count_in_strip {ρ η d : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (P : Finset Plane) (hbox : ∀ x ∈ P, |x 0| ≤ 1)
    (hNC : Nonconcentrated ρ d (ρ ^ (-η)) P)
    (l : Plane) (hl : |l 0| ≤ 1) :
    ((P.filter (fun x => |residual x l| ≤ ρ)).card : ℝ) ≤
      (4 : ℝ) ^ (d + 1) * ρ ^ (d - 1 - η) * P.card := by
  classical
  let S := P.filter (fun x => |residual x l| ≤ ρ)
  let tag := fun x : Plane => scalarCell ρ (x 0)
  let B := ρ ^ (-η) * (4 * ρ) ^ d * P.card
  have hC : 1 ≤ ρ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
  have hfiber (b : ℤ) : ((S.filter (fun x => tag x = b)).card : ℝ) ≤ B := by
    by_cases hne : (S.filter (fun x => tag x = b)).Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨hxS, hxb⟩ := mem_filter.mp hx
      have hsub : S.filter (fun y => tag y = b) ⊆ P.filter (fun y => dist y x ≤ 4 * ρ) := by
        intro y hy
        obtain ⟨hyS, hyb⟩ := mem_filter.mp hy
        have hcoord : |y 0 - x 0| < ρ := scalarCell_close hρ (hyb.trans hxb.symm)
        have hvertical := Submission.Lib.BR3Incidence.incident_vertical_bound hl
          (mem_filter.mp hyS).2 (mem_filter.mp hxS).2
        apply mem_filter.mpr
        refine ⟨(mem_filter.mp hyS).1, ?_⟩
        have hdist := Submission.Lib.BR3Incidence.plane_dist_le y x
        linarith
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans
        (hNC.count_le hC hd x (4 * ρ) (by linarith))
    · have he : S.filter (fun x => tag x = b) = ∅ := not_nonempty_iff_eq_empty.mp hne
      simp only [he, card_empty, Nat.cast_zero]
      dsimp [B]
      positivity
  have htag : ((S.image tag).card : ℝ) ≤ 4 / ρ :=
    scalarCell_card hρ hρ1 S (fun x => x 0) (fun x hx => hbox x (mem_filter.mp hx).1)
  have hcount := Submission.Obl.br3_isotropic_grid_projections.card_le_of_fibers S tag hfiber
  have hρpowers : ρ ^ (-η) * ρ ^ d / ρ = ρ ^ (d - 1 - η) := by
    rw [show d - 1 - η = d + (-η) + (-1) by ring,
      Real.rpow_add hρ, Real.rpow_add hρ, Real.rpow_neg_one]
    ring
  have hfour : (4 : ℝ) ^ (d + 1) = (4 : ℝ) ^ d * 4 := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_one]
  calc
    _ ≤ B * (S.image tag).card := hcount
    _ ≤ B * (4 / ρ) := mul_le_mul_of_nonneg_left htag (by dsimp [B]; positivity)
    _ = ((4 : ℝ) ^ d * 4) * (ρ ^ (-η) * ρ ^ d / ρ) * P.card := by
      dsimp [B]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hρ.le]
      ring
    _ = _ := by rw [hρpowers, hfour]

/-- The spatial strip bound gives an explicit normalized configuration
estimate, including at angular dimension zero. -/
theorem configuration_union_bound {ρ η s d : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane)
    (cfg : Submission.Lib.BR3TwoSided.Configuration ρ η s d P m T) :
    (1 / (4 : ℝ) ^ (d + 1)) * ρ ^ (-(d - 1) + η) * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  let C := (4 : ℝ) ^ (d + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  rcases cfg with ⟨hP, hbox, _hsep, hPnc, hm, hT⟩
  have hPpos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  let K := C * ρ ^ (d - 1 - η) * P.card
  have hmult (l : Plane) (hl : l ∈ P.biUnion T) :
      ((P.filter (fun x => l ∈ T x)).card : ℝ) ≤ K := by
    obtain ⟨x₀, hx₀, hl₀⟩ := mem_biUnion.mp hl
    have hsub : P.filter (fun x => l ∈ T x) ⊆ P.filter (fun x => |residual x l| ≤ ρ) := by
      intro x hx
      obtain ⟨hxP, hlx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxP, (hT x hxP).2.2.2.2 l hlx⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      (point_count_in_strip hρ hρ1 hη hd P (fun x hx => (hbox x hx).1) hPnc l
        ((hT x₀ hx₀).2.1 l hl₀).1)
  have hsum := Submission.Lib.BR3ABCTools.sum_fiber_mass_le_of_multiplicity
    P T (fun _ => (1 : ℝ)) (by intro l hl; norm_num) hmult
  simp only [sum_const, nsmul_eq_mul, mul_one] at hsum
  have htotal : (P.card : ℝ) * m ≤ K * (P.biUnion T).card := by
    calc
      _ = ∑ _x ∈ P, (m : ℝ) := by simp
      _ = ∑ x ∈ P, ((T x).card : ℝ) := sum_congr rfl (fun x hx => by rw [(hT x hx).1])
      _ ≤ _ := hsum
  let A := (1 / C) * ρ ^ (-(d - 1) + η)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hcancel : A * (C * ρ ^ (d - 1 - η)) = 1 := by
    dsimp [A]
    calc
      _ = (1 / C * C) * (ρ ^ (-(d - 1) + η) * ρ ^ (d - 1 - η)) := by ring
      _ = 1 := by
        rw [one_div_mul_cancel hC.ne', ← Real.rpow_add hρ,
          show -(d - 1) + η + (d - 1 - η) = 0 by ring, Real.rpow_zero, mul_one]
  apply (mul_le_mul_iff_of_pos_right hPpos).mp
  calc
    _ = A * ((P.card : ℝ) * m) := by dsimp [A]; ring
    _ ≤ A * (K * (P.biUnion T).card) := mul_le_mul_of_nonneg_left htotal hA
    _ = (A * (C * ρ ^ (d - 1 - η))) * (P.biUnion T).card * P.card := by dsimp [K]; ring
    _ = _ := by rw [hcancel]; ring

/-- The spatial exponent d-1 is valid even for zero-dimensional pencils. -/
theorem rate_point_dimension_sub_one (s d : ℝ) (hd : 0 ≤ d) : Rate s d (d - 1) := by
  intro α hα
  refine ⟨α, 1, 1 / (4 : ℝ) ^ (d + 1), hα, zero_lt_one, by positivity, ?_⟩
  intro ρ hρ hρ1 P m T cfg
  exact configuration_union_bound hρ hρ1.le hα.le hd P m T cfg

/-- The zero-angular-dimension estimate is uniform over every point
dimension in [0,2], with explicit coefficient and tolerance. -/
theorem uniform_configuration_union_bound {ρ η s d : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane)
    (cfg : Submission.Lib.BR3TwoSided.Configuration ρ η s d P m T) :
    (1 / 64 : ℝ) * ρ ^ (-(d - 1) + η) * m ≤ ((P.biUnion T).card : ℝ) := by
  have hC64 : (4 : ℝ) ^ (d + 1) ≤ 64 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
      (show d + 1 ≤ (3 : ℝ) by linarith)
    norm_num at hh
    exact hh
  have hcoefficient : (1 / 64 : ℝ) ≤ 1 / (4 : ℝ) ^ (d + 1) :=
    one_div_le_one_div_of_le (by positivity) hC64
  apply le_trans _ (configuration_union_bound hρ hρ1 hη hd P m T cfg)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoefficient (Real.rpow_nonneg hρ.le _)) (Nat.cast_nonneg m)

/-- In a supercritical joint window, a small conditional pencil
already has a uniform gain from the spatial estimate. This includes
pencil exponent zero and assumes no positive-angular rate family. -/
theorem small_pencil_supercritical_gain {ρ η σ u γ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (_hγ : 0 < γ)
    (hη : 0 ≤ η) (hηcap : η ≤ γ / 4) (_hσ : 0 ≤ σ) (hσcap : σ ≤ γ / 2)
    (hu : 0 ≤ u) (hu2 : u ≤ 2) (hsuper : 2 ≤ u + σ)
    (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane)
    (cfg : Submission.Lib.BR3TwoSided.Configuration ρ η σ u P m T) :
    (1 / 64 : ℝ) * ρ ^ (-((u + σ) / 2 - γ + γ / 4)) * m ≤
      ((P.biUnion T).card : ℝ) := by
  apply le_trans _ (uniform_configuration_union_bound hρ hρ1 hη hu hu2 P m T cfg)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)) (by norm_num))
    (Nat.cast_nonneg m)

end Submission.Obl.br3_ren_wang.ThinPencil
