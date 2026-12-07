import Submission.Obl.hs304_concrete_character_measures.NilKernelStar
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

namespace Submission.Obl.hs304_concrete_character_measures.Evaluated.Algebra

open NilKernelStar

variable {R : Type*} [Ring R] [StarRing R]

/-- Orthogonal projections onto the images of congruent idempotents differ
inside the adjoint closure of the original error ideal. -/
theorem projections_sub_mem_sup_starIdeal (I : TwoSidedIdeal R)
    (e f q r : R) (hqe : q * e = e) (heq : e * q = q)
    (hrf : r * f = f) (hfr : f * r = r)
    (hq : star q = q) (hr : star r = r) (hef : e - f ∈ I) :
    q - r ∈ I ⊔ starIdeal I := by
  have hqr : q * r - r ∈ I := by
    have h := I.mul_mem_left (1 - q) ((e - f) * r) (I.mul_mem_right (e - f) r hef)
    have heq' : (1 - q) * (e - f) * r = q * r - r := by
      calc
        _ = e * r - f * r - (q * e) * r + q * (f * r) := by noncomm_ring
        _ = _ := by rw [hqe, hfr]; noncomm_ring
    simpa only [← mul_assoc, heq'] using h
  have hrq : r * q - q ∈ I := by
    have hfe : f - e ∈ I := by simpa only [neg_sub] using I.neg_mem hef
    have h := I.mul_mem_left (1 - r) ((f - e) * q) (I.mul_mem_right (f - e) q hfe)
    have hfr' : (1 - r) * (f - e) * q = r * q - q := by
      calc
        _ = f * q - e * q - (r * f) * q + r * (e * q) := by noncomm_ring
        _ = _ := by rw [hrf, heq]; noncomm_ring
    simpa only [← mul_assoc, hfr'] using h
  have hstar : star (q * r - r) ∈ starIdeal I := by
    apply (mem_starIdeal I _).mpr
    simpa only [star_star] using hqr
  have h := (I ⊔ starIdeal I).sub_mem (TwoSidedIdeal.mem_sup_right hstar)
    (TwoSidedIdeal.mem_sup_left hrq)
  have hd : star (q * r - r) - (r * q - q) = q - r := by
    rw [star_sub, star_mul, hq, hr]
    noncomm_ring
  rwa [hd] at h

/-- Nil ideals suffice for comparison; no evaluation functor need commute
with the original transport of idempotents. -/
theorem projections_sub_isNilpotent_of_nilIdeal (I : TwoSidedIdeal R)
    (hn : ∀ x : R, x ∈ I → IsNilpotent x)
    (e f q r : R) (hqe : q * e = e) (heq : e * q = q)
    (hrf : r * f = f) (hfr : f * r = r)
    (hq : star q = q) (hr : star r = r) (hef : e - f ∈ I) :
    IsNilpotent (q - r) := by
  let φ := I.ringCon.mk'
  have hker : TwoSidedIdeal.ker φ = I := TwoSidedIdeal.ker_ringCon_mk' I
  apply symmetrizedKernel_nilpotent φ
    (fun x hx => hn x (by simpa only [← hker] using (TwoSidedIdeal.mem_ker φ).mpr hx))
  change q - r ∈ TwoSidedIdeal.ker φ ⊔ starIdeal (TwoSidedIdeal.ker φ)
  rw [hker]
  exact projections_sub_mem_sup_starIdeal I e f q r hqe heq hrf hfr hq hr hef

end Submission.Obl.hs304_concrete_character_measures.Evaluated.Algebra
