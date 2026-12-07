-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/ThickNodes/NodeSmoothing.lean.
-- Adapted from o097/x0221, NodalCurve/NodeSmoothing.lean at 96a2672.
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.NodeSmoothing
noncomputable section
variable {R A : Type*} [CommRing R] [CommRing A] (f : R →+* A) (π : R) (x y : A)
private structure Approx (n : ℕ) where
  left : A
  right : A
  scalar : R
  error : (f π)^(n+1) ∣
    (x + f π * left) * (y + f π * right) - f (π * scalar)
private def initial (hxy : f π ∣ x*y) : Approx f π x y 0 :=
  ⟨0, 0, 0, by simpa using hxy⟩
private theorem improve
    (hres : ∀ z : A, ∃ c : R, ∃ a b d : A, z = f c + x*a + y*b + f π*d)
    {n : ℕ} (U : Approx f π x y n) :
    ∃ V : Approx f π x y (n+1), (f π)^n ∣ U.left - V.left ∧
      (f π)^n ∣ U.right - V.right ∧ π^n ∣ U.scalar - V.scalar := by
  obtain ⟨w, hw⟩ := U.error
  obtain ⟨c, a, b, d, hc⟩ := hres w
  let u := f π
  let l := U.left - u^n*b
  let r := U.right - u^n*a
  let s := U.scalar + π^n*c
  have he : u^(n+1+1) ∣ (x+u*l)*(y+u*r) - f (π*s) := by
    refine ⟨d - b*U.right - a*U.left + u^n*b*a, ?_⟩
    change (x+u*U.left)*(y+u*U.right) - f (π*U.scalar) = u^(n+1)*w at hw
    rw [hc, map_mul] at hw
    dsimp only [l, r, s]
    simp only [map_mul, map_add, map_pow, ← show u = f π from rfl]
    simp only [pow_succ] at hw ⊢
    linear_combination hw
  exact ⟨⟨l,r,s,he⟩, ⟨b, sub_sub_cancel U.left _⟩, ⟨a, sub_sub_cancel U.right _⟩,
    ⟨-c, by dsimp only [s]; ring⟩⟩
private theorem successive_limit {B : Type*} [CommRing B] (I : Ideal B) [IsPrecomplete I B]
    {u : B} (hu : u ∈ I) (z : ℕ → B) (hz : ∀ n, u^n ∣ z n - z (n+1)) :
    ∃ b : B, ∀ n, Ideal.Quotient.mk (I^n) (z n) = Ideal.Quotient.mk (I^n) b := by
  have diff (n m : ℕ) (hnm : n ≤ m) : z n - z m ∈ I^n := by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      obtain ⟨c, hc⟩ := hz m
      have hstep : z m - z (m+1) ∈ I^m := hc ▸ Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu m)
      exact (sub_add_sub_cancel (z n) (z m) (z (m+1))) ▸
        (I^n).add_mem ih (Ideal.pow_le_pow_right hm hstep)
  obtain ⟨b, hb⟩ := IsPrecomplete.prec' (I := I) z fun {n m} h ↦ by
    rw [SModEq.sub_mem]
    simpa only [smul_eq_mul, Ideal.mul_top] using diff n m h
  exact ⟨b, fun n ↦ Ideal.Quotient.eq.mpr (by
    simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hb n)⟩
/-- Let the closed-fiber branch parameters have product zero and generate
the closed point with scalar residue field. They lift, with their reductions
preserved, to two elements whose product is a scalar in the maximal ideal of
the trait. Completeness on the total space can be for the closed-point ideal. -/
theorem lift_parameters (I : Ideal A) [IsAdicComplete I A]
    [IsPrecomplete (Ideal.span {π}) R] (hπ : f π ∈ I) (hxy : f π ∣ x*y)
    (hres : ∀ z : A, ∃ c : R, ∃ a b d : A, z = f c + x*a + y*b + f π*d) :
    ∃ l r : A, ∃ c : R, (x + f π*l)*(y + f π*r) = f (π*c) := by
  let next {n : ℕ} (U : Approx f π x y n) := (improve f π x y hres U).choose
  let seq : (n : ℕ) → Approx f π x y n := Nat.rec (initial f π x y hxy) fun _ U ↦ next U
  have step (n : ℕ) := (improve f π x y hres (seq n)).choose_spec
  obtain ⟨l, hl⟩ := successive_limit I hπ (fun n ↦ (seq n).left) fun n ↦ (step n).1
  obtain ⟨r, hr⟩ := successive_limit I hπ (fun n ↦ (seq n).right) fun n ↦ (step n).2.1
  let J := Ideal.span {π}
  have hmem : π ∈ J := Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨c, hc⟩ := successive_limit J hmem (fun n ↦ (seq n).scalar) fun n ↦ (step n).2.2
  refine ⟨l,r,c, (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ ?_⟩
  let e := Ideal.Quotient.mk (I^n)
  obtain ⟨w, hw⟩ : (π^n) ∣ (seq n).scalar - c := by
    have := Ideal.Quotient.eq.mp (hc n)
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  have hs : e (f (seq n).scalar) = e (f c) := Ideal.Quotient.eq.mpr (by
    rw [← map_sub, hw, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hπ n))
  have err := (seq n).error
  obtain ⟨w', hw'⟩ := err
  have eq : e ((x + f π*(seq n).left)*(y + f π*(seq n).right)) = e (f (π*(seq n).scalar)) :=
    Ideal.Quotient.eq.mpr (hw' ▸ Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (Nat.le_succ n)
      (Ideal.pow_mem_pow hπ (n+1))))
  rw [SModEq.sub_mem]
  suffices e ((x + f π*l)*(y + f π*r)) = e (f (π*c)) by
    simpa only [smul_eq_mul, Ideal.mul_top] using Ideal.Quotient.eq.mp this
  simp only [map_mul, map_add] at eq ⊢
  exact (by simpa only [e, hl n, hr n, show Ideal.Quotient.mk (I^n) (f (seq n).scalar) = _ from hs] using eq)
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.NodeSmoothing
