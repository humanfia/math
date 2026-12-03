import Submission.Lib.BR3PacketFinite.RelativeEntropy

/-!
Information estimates under a dominated restriction of the original
incidence law.  The reference information density is averaged against
the retained law; no closeness in total variation is required.  The
change of density costs at most one full relative entropy.

These are own deductions of o005/x0114 from the accepted finite entropy,
relative entropy and data-processing theorems of BR3PacketFinite.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ReferenceInformation

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω S T U : Type*} [Fintype Ω] [Fintype S] [Fintype T] [Fintype U]

/-- The original conditional information density, observed on a retained
incidence.  Its expectation uses the retained, rather than original, law. -/
noncomputable def density (p : Ω → ℝ) (X : Ω → S) (Y : Ω → T) (Z : Ω → U)
    (ω : Ω) : ℝ :=
  Real.log (fiberMass p (fun v => (X v, Y v, Z v)) (X ω, Y ω, Z ω) *
    fiberMass p Z (Z ω) /
      (fiberMass p (fun v => (X v, Z v)) (X ω, Z ω) *
        fiberMass p (fun v => (Y v, Z v)) (Y ω, Z ω)))

noncomputable def reference (p q : Ω → ℝ) (X : Ω → S) (Y : Ω → T) (Z : Ω → U) : ℝ :=
  ∑ ω, q ω * density p X Y Z ω

private theorem fiberMass_le_total (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    {A : Type*} (tag : Ω → A) (a : A) : fiberMass p tag a ≤ ∑ ω, p ω := by
  unfold fiberMass
  exact sum_le_sum fun ω _ => by split_ifs; exact le_rfl; exact hp ω

private theorem atom_le_fiberMass (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    {A : Type*} (tag : Ω → A) (ω : Ω) : p ω ≤ fiberMass p tag (tag ω) := by
  have h := single_le_sum (s := (univ : Finset Ω))
    (f := fun v => if tag v = tag ω then p v else 0)
    (fun v _ => by split_ifs; exact hp v; exact le_rfl) (mem_univ ω)
  simpa only [ite_true, fiberMass] using h

private theorem fiberMass_le_of_refinement (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    {A B : Type*} (fine : Ω → A) (coarse : Ω → B) (f : A → B)
    (hf : ∀ ω, coarse ω = f (fine ω)) (ω : Ω) :
    fiberMass p fine (fine ω) ≤ fiberMass p coarse (coarse ω) := by
  unfold fiberMass
  apply sum_le_sum
  intro v _
  by_cases hv : fine v = fine ω
  · have hc : coarse v = coarse ω := by rw [hf, hf, hv]
    simp only [hv, hc, ite_true, le_refl]
  · simp only [hv, ite_false]
    split_ifs
    · exact hp v
    · exact le_rfl

/-- A positive original atom bounds the negative part of its reference
information density, uniformly over every choice of finite labels. -/
theorem log_atom_le_density (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (X : Ω → S) (Y : Ω → T) (Z : Ω → U)
    (ω : Ω) (hω : 0 < p ω) : Real.log (p ω) ≤ density p X Y Z ω := by
  have ha := atom_le_fiberMass p hp (fun v => (X v, Y v, Z v)) ω
  have hc := fiberMass_le_of_refinement p hp (fun v => (X v, Z v)) Z
    Prod.snd (fun _ => rfl) ω
  have hd : fiberMass p (fun v => (Y v, Z v)) (Y ω, Z ω) ≤ 1 := by
    simpa only [hpsum] using fiberMass_le_total p hp (fun v => (Y v, Z v)) (Y ω, Z ω)
  have hxyz := fiber_mass_pos p hp (fun v => (X v, Y v, Z v)) ω hω
  have hxz := fiber_mass_pos p hp (fun v => (X v, Z v)) ω hω
  have hyz := fiber_mass_pos p hp (fun v => (Y v, Z v)) ω hω
  have hz := fiber_mass_pos p hp Z ω hω
  have hprod : fiberMass p (fun v => (X v, Z v)) (X ω, Z ω) *
      fiberMass p (fun v => (Y v, Z v)) (Y ω, Z ω) ≤ fiberMass p Z (Z ω) := by
    simpa only [mul_one] using mul_le_mul hc hd hyz.le hz.le
  have hratio : p ω ≤
      fiberMass p (fun v => (X v, Y v, Z v)) (X ω, Y ω, Z ω) * fiberMass p Z (Z ω) /
        (fiberMass p (fun v => (X v, Z v)) (X ω, Z ω) *
          fiberMass p (fun v => (Y v, Z v)) (Y ω, Z ω)) := by
    apply (le_div_iff₀ (mul_pos hxz hyz)).mpr
    exact (mul_le_mul_of_nonneg_left hprod hω.le).trans
      (mul_le_mul_of_nonneg_right ha hz.le)
  exact Real.log_le_log hω hratio

-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- ReferenceInformation.lean; this adds the missing public upper-density bound.
/-- Own addition by o005/x0093: the positive ORIGINAL atom also bounds
the upper side of its reference density, for every finite observation. -/
theorem density_le_neg_log_atom (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (X : Ω → S) (Y : Ω → T) (Z : Ω → U)
    (ω : Ω) (hω : 0 < p ω) : density p X Y Z ω ≤ -Real.log (p ω) := by
  have ha := fiberMass_le_of_refinement p hp (fun v => (X v, Y v, Z v))
    (fun v => (X v, Z v)) (fun a => (a.1, a.2.2)) (fun _ => rfl) ω
  have hb : fiberMass p Z (Z ω) ≤ 1 := by
    simpa only [hpsum] using fiberMass_le_total p hp Z (Z ω)
  have hd := atom_le_fiberMass p hp (fun v => (Y v, Z v)) ω
  have hxyz := fiber_mass_pos p hp (fun v => (X v, Y v, Z v)) ω hω
  have hxz := fiber_mass_pos p hp (fun v => (X v, Z v)) ω hω
  have hyz := fiber_mass_pos p hp (fun v => (Y v, Z v)) ω hω
  have hz := fiber_mass_pos p hp Z ω hω
  have hnum : fiberMass p (fun v => (X v, Y v, Z v)) (X ω, Y ω, Z ω) *
      fiberMass p Z (Z ω) ≤ fiberMass p (fun v => (X v, Z v)) (X ω, Z ω) := by
    simpa only [mul_one] using mul_le_mul ha hb hz.le hxz.le
  have hratio :
      fiberMass p (fun v => (X v, Y v, Z v)) (X ω, Y ω, Z ω) * fiberMass p Z (Z ω) /
        (fiberMass p (fun v => (X v, Z v)) (X ω, Z ω) *
          fiberMass p (fun v => (Y v, Z v)) (Y ω, Z ω)) ≤ 1 / p ω := by
    apply (div_le_div_iff₀ (mul_pos hxz hyz) hω).mpr
    exact (mul_le_mul_of_nonneg_right hnum hω.le).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_left hd hxz.le)
  simpa only [density, one_div, Real.log_inv] using
    Real.log_le_log (div_pos (mul_pos hxyz hz) (mul_pos hxz hyz)) hratio

/-- The geometric good-set inequality is precisely the lower bound on
the original information density at a positive original incidence. -/
theorem le_density_of_good (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (X : Ω → S) (Y : Ω → T) (Z : Ω → U) (ω : Ω) (hω : 0 < p ω) {L : ℝ}
    (hgood : Real.exp L *
        (fiberMass p (fun v => (X v, Z v)) (X ω, Z ω) *
          fiberMass p (fun v => (Y v, Z v)) (Y ω, Z ω)) ≤
      fiberMass p (fun v => (X v, Y v, Z v)) (X ω, Y ω, Z ω) * fiberMass p Z (Z ω)) :
    L ≤ density p X Y Z ω := by
  have hxz := fiber_mass_pos p hp (fun v => (X v, Z v)) ω hω
  have hyz := fiber_mass_pos p hp (fun v => (Y v, Z v)) ω hω
  have hratio := (le_div_iff₀ (mul_pos hxz hyz)).mpr hgood
  simpa only [Real.log_exp, density] using Real.log_le_log (Real.exp_pos L) hratio

section Measurable

variable [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass S]
  [MeasurableSingletonClass T] [MeasurableSingletonClass U]

/-- The four relative entropy correction terms for an arbitrary
reference law.  There is no conditional-product assumption. -/
theorem information_eq_reference_add_relativeEntropies (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω) (hqsum : ∑ ω, q ω = 1)
    (hsupport : ∀ ω, 0 < q ω → 0 < p ω)
    (X : Ω → S) (Y : Ω → T) (Z : Ω → U) :
    information (tableMeasure q) X Y Z = reference p q X Y Z +
      relativeEntropy (fiberMass p (fun v => (X v, Y v, Z v)))
          (fiberMass q (fun v => (X v, Y v, Z v))) -
        relativeEntropy (fiberMass p (fun v => (X v, Z v)))
          (fiberMass q (fun v => (X v, Z v))) -
        relativeEntropy (fiberMass p (fun v => (Y v, Z v)))
          (fiberMass q (fun v => (Y v, Z v))) +
        relativeEntropy (fiberMass p Z) (fiberMass q Z) := by
  have hpoint (ω : Ω) :
      q ω * density q X Y Z ω = q ω * density p X Y Z ω +
        q ω * (Real.log (fiberMass q (fun v => (X v, Y v, Z v)) (X ω, Y ω, Z ω)) -
          Real.log (fiberMass p (fun v => (X v, Y v, Z v)) (X ω, Y ω, Z ω))) -
        q ω * (Real.log (fiberMass q (fun v => (X v, Z v)) (X ω, Z ω)) -
          Real.log (fiberMass p (fun v => (X v, Z v)) (X ω, Z ω))) -
        q ω * (Real.log (fiberMass q (fun v => (Y v, Z v)) (Y ω, Z ω)) -
          Real.log (fiberMass p (fun v => (Y v, Z v)) (Y ω, Z ω))) +
        q ω * (Real.log (fiberMass q Z (Z ω)) - Real.log (fiberMass p Z (Z ω))) := by
    rcases (hq ω).eq_or_lt with hz | hpos
    · simp [← hz]
    · have hpω := hsupport ω hpos
      have hpxyz := fiber_mass_pos p hp (fun v => (X v, Y v, Z v)) ω hpω
      have hpxz := fiber_mass_pos p hp (fun v => (X v, Z v)) ω hpω
      have hpyz := fiber_mass_pos p hp (fun v => (Y v, Z v)) ω hpω
      have hpz := fiber_mass_pos p hp Z ω hpω
      have hqxyz := fiber_mass_pos q hq (fun v => (X v, Y v, Z v)) ω hpos
      have hqxz := fiber_mass_pos q hq (fun v => (X v, Z v)) ω hpos
      have hqyz := fiber_mass_pos q hq (fun v => (Y v, Z v)) ω hpos
      have hqz := fiber_mass_pos q hq Z ω hpos
      unfold density
      rw [Real.log_div (mul_pos hqxyz hqz).ne' (mul_pos hqxz hqyz).ne',
        Real.log_mul hqxyz.ne' hqz.ne', Real.log_mul hqxz.ne' hqyz.ne',
        Real.log_div (mul_pos hpxyz hpz).ne' (mul_pos hpxz hpyz).ne',
        Real.log_mul hpxyz.ne' hpz.ne', Real.log_mul hpxz.ne' hpyz.ne']
      ring
  rw [information_table_eq_sum q hq hqsum X Y Z]
  change (∑ ω, q ω * density q X Y Z ω) = _
  rw [sum_congr rfl (fun ω _ => hpoint ω)]
  unfold reference relativeEntropy
  rw [fiber_sum_mul, fiber_sum_mul, fiber_sum_mul, fiber_sum_mul]
  simp only [sum_sub_distrib, sum_add_distrib]

private theorem relativeEntropy_of_refinement_le (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hsupport : ∀ ω, 0 < q ω → 0 < p ω)
    {A : Type*} {B : Type*} [Fintype A] [Fintype B]
    (fine : Ω → A) (coarse : Ω → B) (f : A → B)
    (hf : ∀ ω, coarse ω = f (fine ω)) :
    relativeEntropy (fiberMass p coarse) (fiberMass q coarse) ≤
      relativeEntropy (fiberMass p fine) (fiberMass q fine) := by
  have he (r : Ω → ℝ) : fiberMass (fiberMass r fine) f = fiberMass r coarse := by
    funext b
    rw [fiberMass_comp]
    congr 1
    funext ω
    exact (hf ω).symm
  have h := relativeEntropy_data_processing (fiberMass p fine) (fiberMass q fine)
    (fiberMass_nonneg p hp fine) (fiberMass_nonneg q hq fine)
    (fiberMass_support p q hp hq hsupport fine) f
  rwa [he p, he q] at h

/-- The reference-density correction is bounded in absolute value by
the full change-of-law entropy.  Arbitrary zero retained masses are allowed. -/
theorem information_reference_abs_le (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hpsum : ∑ ω, p ω = 1) (hqsum : ∑ ω, q ω = 1)
    (hsupport : ∀ ω, 0 < q ω → 0 < p ω)
    (X : Ω → S) (Y : Ω → T) (Z : Ω → U) :
    |information (tableMeasure q) X Y Z - reference p q X Y Z| ≤ relativeEntropy p q := by
  have hid := information_eq_reference_add_relativeEntropies p q hp hq hqsum hsupport X Y Z
  have hxy_x := relativeEntropy_of_refinement_le p q hp hq hsupport
    (fun v => (X v, Y v, Z v)) (fun v => (X v, Z v))
    (fun a => (a.1, a.2.2)) (fun _ => rfl)
  have hx_z := relativeEntropy_of_refinement_le p q hp hq hsupport
    (fun v => (X v, Z v)) Z Prod.snd (fun _ => rfl)
  have hy := relativeEntropy_data_processing p q hp hq hsupport (fun v => (Y v, Z v))
  have hxy := relativeEntropy_data_processing p q hp hq hsupport (fun v => (X v, Y v, Z v))
  have hy0 := relativeEntropy_nonneg
    (fiberMass p (fun v => (Y v, Z v))) (fiberMass q (fun v => (Y v, Z v)))
    (fiberMass_nonneg p hp _) (fiberMass_nonneg q hq _)
    (by rw [fiberMass_sum, hpsum]) (by rw [fiberMass_sum, hqsum])
    (fiberMass_support p q hp hq hsupport _)
  have hz0 := relativeEntropy_nonneg (fiberMass p Z) (fiberMass q Z)
    (fiberMass_nonneg p hp _) (fiberMass_nonneg q hq _)
    (by rw [fiberMass_sum, hpsum]) (by rw [fiberMass_sum, hqsum])
    (fiberMass_support p q hp hq hsupport _)
  rw [abs_le]
  constructor <;> linarith only [hid, hxy_x, hx_z, hy, hxy, hy0, hz0]

/-- A power-sized retained mass is permitted: its logarithmic cost is
the same `log K` on every selected window. -/
theorem information_reference_abs_le_log (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hpsum : ∑ ω, p ω = 1) (hqsum : ∑ ω, q ω = 1)
    {K : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * p ω)
    (X : Ω → S) (Y : Ω → T) (Z : Ω → U) :
    |information (tableMeasure q) X Y Z - reference p q X Y Z| ≤ Real.log K := by
  have hsupport (ω : Ω) (hω : 0 < q ω) : 0 < p ω := by nlinarith [hdom ω]
  exact (information_reference_abs_le p q hp hq hpsum hqsum hsupport X Y Z).trans
    (relativeEntropy_le_log_of_domination p q hp hq hqsum hK hdom)

/-- An original pointwise good event survives a dominated pruning.
The bad mass is multiplied by `K`, while the change of density costs
only `log K`. This allows retention by a small power of the mesh. -/
theorem information_ge_of_reference_good (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hpsum : ∑ ω, p ω = 1) (hqsum : ∑ ω, q ω = 1)
    {K A L β : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * p ω)
    (X : Ω → S) (Y : Ω → T) (Z : Ω → U) (bad : Finset Ω)
    (hAL : A ≤ L) (hbad : ∑ ω ∈ bad, p ω ≤ β)
    (hfloor : ∀ ω, 0 < p ω → A ≤ density p X Y Z ω)
    (hgood : ∀ ω, ω ∉ bad → 0 < p ω → L ≤ density p X Y Z ω) :
    L - (L - A) * (K * β) - Real.log K ≤ information (tableMeasure q) X Y Z := by
  have hbadq : ∑ ω ∈ bad, q ω ≤ K * β := by
    calc
      _ ≤ ∑ ω ∈ bad, K * p ω := sum_le_sum fun ω _ => hdom ω
      _ = K * (∑ ω ∈ bad, p ω) := (mul_sum _ _ _).symm
      _ ≤ K * β := mul_le_mul_of_nonneg_left hbad hK.le
  have hpoint (ω : Ω) :
      L * q ω - (L - A) * (if ω ∈ bad then q ω else 0) ≤
        q ω * density p X Y Z ω := by
    rcases (hq ω).eq_or_lt with hz | hpos
    · simp [← hz]
    · have hpω : 0 < p ω := by nlinarith [hdom ω]
      by_cases hb : ω ∈ bad
      · rw [if_pos hb]
        have hh := mul_le_mul_of_nonneg_left (hfloor ω hpω) hpos.le
        nlinarith only [hh]
      · rw [if_neg hb, mul_zero, sub_zero]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hgood ω hb hpω) hpos.le
  have hbadEq : (∑ ω, if ω ∈ bad then q ω else 0) = ∑ ω ∈ bad, q ω := by simp
  have hs := sum_le_sum (s := (univ : Finset Ω)) (fun ω _ => hpoint ω)
  have href : L - (L - A) * (∑ ω ∈ bad, q ω) ≤ reference p q X Y Z := by
    simpa only [reference, sum_sub_distrib, ← mul_sum, hqsum, mul_one, hbadEq] using hs
  have hbadcost := mul_le_mul_of_nonneg_left hbadq (sub_nonneg.mpr hAL)
  have hchange := (abs_le.mp
    (information_reference_abs_le_log p q hp hq hpsum hqsum hK hdom X Y Z)).1
  linarith only [href, hbadcost, hchange]

/-- The original atom lower bound supplies the reference-density floor
needed by the preceding transfer, so it need not be assumed separately. -/
theorem information_ge_of_good_and_atom_bound (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hpsum : ∑ ω, p ω = 1) (hqsum : ∑ ω, q ω = 1)
    {K a L β : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * p ω)
    (ha : 0 < a) (hatom : ∀ ω, 0 < p ω → a ≤ p ω)
    (X : Ω → S) (Y : Ω → T) (Z : Ω → U) (bad : Finset Ω)
    (hAL : Real.log a ≤ L) (hbad : ∑ ω ∈ bad, p ω ≤ β)
    (hgood : ∀ ω, ω ∉ bad → 0 < p ω → L ≤ density p X Y Z ω) :
    L - (L - Real.log a) * (K * β) - Real.log K ≤
      information (tableMeasure q) X Y Z := by
  apply information_ge_of_reference_good p q hp hq hpsum hqsum hK hdom
    X Y Z bad hAL hbad _ hgood
  intro ω hω
  exact (Real.log_le_log ha (hatom ω hω)).trans (log_atom_le_density p hp hpsum X Y Z ω hω)

end Measurable

end Submission.Obl.br3_ren_wang.ReferenceInformation
