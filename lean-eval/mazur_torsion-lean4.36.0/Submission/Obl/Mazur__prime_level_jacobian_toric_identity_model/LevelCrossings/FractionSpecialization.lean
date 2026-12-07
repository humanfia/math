-- From o098/x0227 at 2d2e165.
-- Adapted from o035/x0177, FractionSpecialization.lean at 1ce2afd.
import Mathlib.RingTheory.Localization.FractionRing
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
noncomputable section
variable {S K L : Type*} [CommRing S] [Field K] [Field L] (j : S →+* K) (r : S →+* L)
/-- Pairs consisting of a fraction and its specialization, allowing exactly
the fractions with a representative whose denominator survives. -/
def fractionSpecialization : Subring (K × L) where
  carrier := { z | ∃ a b : S, r b ≠ 0 ∧ j a = z.1*j b ∧ r a = z.2*r b }
  zero_mem' := ⟨0,1,by simp,by simp,by simp⟩
  one_mem' := ⟨1,1,by simp,by simp,by simp⟩
  neg_mem' := by
    rintro x ⟨a,b,hb,ha,hr⟩
    exact ⟨-a,b,hb,by simp [ha],by simp [hr]⟩
  add_mem' := by
    rintro x y ⟨a,b,hb,ha,hr⟩ ⟨c,d,hd,hc,hs⟩
    refine ⟨a*d+c*b,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_,?_⟩
    · change j _ = (x.1+y.1)*j _
      rw [map_add,map_mul,map_mul,map_mul,ha,hc]; ring
    · change r _ = (x.2+y.2)*r _
      rw [map_add,map_mul,map_mul,map_mul,hr,hs]; ring
  mul_mem' := by
    rintro x y ⟨a,b,hb,ha,hr⟩ ⟨c,d,hd,hc,hs⟩
    exact ⟨a*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,
      by change j _ = (x.1*y.1)*j _; rw [map_mul,map_mul,ha,hc]; ring,
      by change r _ = (x.2*y.2)*r _; rw [map_mul,map_mul,hr,hs]; ring⟩
theorem specializes_image (a : S) : (j a,r a) ∈ fractionSpecialization j r :=
  ⟨a,1,by simp,by simp,by simp⟩
theorem specialization_unique (hj : Function.Injective j) {x : K} {u v : L}
    (h : (x,u) ∈ fractionSpecialization j r) (h' : (x,v) ∈ fractionSpecialization j r) : u = v := by
  obtain ⟨a,b,hb,ha,hr⟩ := h
  obtain ⟨c,d,hd,hc,hs⟩ := h'
  change j a = x*j b at ha
  change j c = x*j d at hc
  have he : a*d = c*b := hj (by rw [map_mul,map_mul,ha,hc]; ring)
  have eq := congrArg r he
  rw [map_mul,map_mul,hr,hs] at eq
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  simpa only [mul_assoc, mul_comm (r d) (r b)] using eq
theorem specializes_inverse (hj : Function.Injective j) {x : K} {u : L}
    (h : (x,u) ∈ fractionSpecialization j r) (hu : u ≠ 0) :
    (x⁻¹,u⁻¹) ∈ fractionSpecialization j r := by
  obtain ⟨a,b,hb,ha,hr⟩ := h
  change r a = u*r b at hr
  change j a = x*j b at ha
  have h₁ : r a ≠ 0 := hr ▸ mul_ne_zero hu hb
  have h₂ : j a ≠ 0 := (map_ne_zero_iff _ hj).mpr (fun h => h₁ (h ▸ map_zero _))
  have hx : x ≠ 0 := by rintro rfl; simp_all
  exact ⟨b,a,h₁,by rw [ha,inv_mul_cancel_left₀ hx],by rw [hr,inv_mul_cancel_left₀ hu]⟩
/-- Clear a fraction in a pair of rings and recover its value after
specialization, when the residue of its multiplier is nonzero. -/
theorem specializes_of_mul (hj : Function.Injective j) {x y : K} {u v : L}
    (hy : (y,v) ∈ fractionSpecialization j r) (hv : v ≠ 0)
    (h : (y*x,v*u) ∈ fractionSpecialization j r) :
    (x,u) ∈ fractionSpecialization j r := by
  have hy₀ : y ≠ 0 := by
    rintro rfl
    exact hv (specialization_unique j r hj hy (fractionSpecialization j r).zero_mem)
  have H := (fractionSpecialization j r).mul_mem (specializes_inverse j r hj hy hv) h
  change (y⁻¹*(y*x),v⁻¹*(v*u)) ∈ _ at H
  simpa only [inv_mul_cancel_left₀ hy₀,inv_mul_cancel_left₀ hv] using H
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
