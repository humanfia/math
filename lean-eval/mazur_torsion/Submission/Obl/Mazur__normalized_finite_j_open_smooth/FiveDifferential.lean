import Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveIdentity
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
open TrivSqZeroExt
open scoped DualNumber
private def jet {K : Type*} (x s : K) : DualNumber K := ⟨x,s⟩
private theorem jet_fst {K : Type*} (x s : K) : (jet x s).fst = x := rfl
private theorem jet_snd {K : Type*} (x s : K) : (jet x s).snd = s := rfl
private theorem fst_numeral {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : DualNumber R).fst = ofNat(n) := rfl
private theorem snd_numeral {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : DualNumber R).snd = 0 := rfl
attribute [local simp] fst_numeral snd_numeral jet_fst jet_snd
private theorem affine_product {K : Type*} [Field K] (x s w w' m m' : K) (hw : w ≠ 0) :
    jet (x*w^2-m) ((w^2+2*x*w*w'-m')*s) =
      jet (w^2) (2*w*w'*s) * jet (x-m/w^2) (s*(w^3+2*m*w'-m'*w)/w^3) := by
  apply TrivSqZeroExt.ext
  · change x*w^2-m = w^2*(x-m/w^2)
    field_simp
  · change (w^2+2*x*w*w'-m')*s = w^2*(s*(w^3+2*m*w'-m'*w)/w^3)+(2*w*w'*s)*(x-m/w^2)
    field_simp
    ring
private theorem affine_square {K : Type*} [Field K] (a b x m w k s : K) (hw : w ≠ 0)
    (hc : (x^3+a*x+b)*k^2 =
      25*((x^3+a*x+b)*w^6-(3*x^2+a)*m*w^4+3*x*m^2*w^2-m^3)) :
    (x^3+a*x+b)*(s*k/w^3)^2 = 25*((x-m/w^2)^3+a*(x-m/w^2)+b)*s^2 := by
  field_simp
  linear_combination s^2*hc
private theorem ramified_slope {K : Type*} [Field K] (w s w' m m' : K) (hw : w ≠ 0)
    (hm : m=0) (hm' : m' = -24*w^2) : s*(w^3+2*m*w'-m'*w)/w^3 = 25*s := by
  rw [hm,hm']
  field_simp
  ring
theorem affine_differential {K : Type*} [Field K] (a b : K) (t : DualNumber K)
    (hd : (den (inl a) (inl b) t 1).fst ≠ 0) :
    ∃ q : DualNumber K,
      num (inl a) (inl b) t 1 = den (inl a) (inl b) t 1 * q ∧
      (t.fst^3+a*t.fst+b)*q.snd^2 = 25*(q.fst^3+a*q.fst+b)*t.snd^2 ∧
      (t.fst^3+a*t.fst+b = 0 → q.fst = t.fst ∧ q.snd = 25*t.snd) := by
  obtain ⟨x, hx⟩ : ∃ x : K, x = t.fst := ⟨t.fst, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : K, s = t.snd := ⟨t.snd, rfl⟩
  obtain ⟨g, hg_def⟩ : ∃ g : K, g = x^3+a*x+b := ⟨x^3+a*x+b, rfl⟩
  obtain ⟨e, he_def⟩ : ∃ e : K, e = 3*x^2+a := ⟨3*x^2+a, rfl⟩
  obtain ⟨u, hu_def⟩ : ∃ u : K, u = 12*x*g-e^2 := ⟨12*x*g-e^2, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v : K, v = 2*(e*u-8*g^2) := ⟨2*(e*u-8*g^2), rfl⟩
  obtain ⟨w, hw_def⟩ : ∃ w : K, w = 16*g^2*v-u^3 := ⟨16*g^2*v-u^3, rfl⟩
  obtain ⟨v', hv'_def⟩ : ∃ v' : K, v' = 12*x*u-8*e*g := ⟨12*x*u-8*e*g, rfl⟩
  obtain ⟨w', hw'_def⟩ : ∃ w' : K, w' = 32*g*e*v+16*g^2*v'-36*g*u^2 := ⟨32*g*e*v+16*g^2*v'-36*g*u^2, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m : K, m = 4*g*u*v*(w-v^2) := ⟨4*g*u*v*(w-v^2), rfl⟩
  obtain ⟨m', hm'_def⟩ : ∃ m' : K, m' = 4*((e*u*v+12*g^2*v+g*u*v')*(w-v^2)+g*u*v*(w'-2*v*v')) := ⟨_, rfl⟩
  have hG : cubic (inl a) (inl b) t 1 = jet g (e*s) := by
    apply TrivSqZeroExt.ext <;> simp [cubic,hg_def,he_def,hs,hx,smul_eq_mul,nsmul_eq_mul]
    ring
  have hE : tangent (inl a) t 1 = jet e (6*x*s) := by
    apply TrivSqZeroExt.ext <;> simp [tangent,he_def,hs,hx,smul_eq_mul,nsmul_eq_mul]
    ring
  have hU : three (inl a) (inl b) t 1 = jet u (12*g*s) := by
    unfold three
    rw [hG,hE]
    apply TrivSqZeroExt.ext <;> simp [hu_def,hs,hx,smul_eq_mul,nsmul_eq_mul]
    ring
  have hV : four (inl a) (inl b) t 1 = jet v (v'*s) := by
    unfold four
    rw [hG,hE,hU]
    apply TrivSqZeroExt.ext <;> simp [hv_def,hv'_def,smul_eq_mul,nsmul_eq_mul]
    ring
  have hW : five (inl a) (inl b) t 1 = jet w (w'*s) := by
    unfold five
    rw [hG,hU,hV]
    apply TrivSqZeroExt.ext <;> simp [hw_def,hw'_def,smul_eq_mul,nsmul_eq_mul]
    ring
  have hN : num (inl a) (inl b) t 1 = jet (x*w^2-m) ((w^2+2*x*w*w'-m')*s) := by
    unfold num
    rw [hG,hU,hV,hW]
    apply TrivSqZeroExt.ext <;> simp [hx,hs,hm_def,hm'_def,smul_eq_mul,nsmul_eq_mul]
    ring
  have hD : den (inl a) (inl b) t 1 = jet (w^2) (2*w*w'*s) := by
    unfold den
    rw [hW]
    apply TrivSqZeroExt.ext <;> simp [smul_eq_mul,nsmul_eq_mul]
    ring
  have hw : w ≠ 0 := fun he => hd (by rw [hD]; change w^2=0; simp [he])
  obtain ⟨k, hk_def⟩ : ∃ k : K, k = w^3+2*m*w'-m'*w := ⟨w^3+2*m*w'-m'*w, rfl⟩
  refine ⟨jet (x-m/w^2) (s*k/w^3),?_,?_,?_⟩
  · rw [hN,hD,hk_def]
    exact affine_product x s w w' m m' hw
  · rw [← hx, ← hs]
    have hdi := differential_identity x e g
    dsimp only at hdi
    rw [← hu_def] at hdi
    rw [← hv_def, ← hv'_def] at hdi
    rw [← hw_def, ← hw'_def] at hdi
    rw [← hm_def, ← hm'_def] at hdi
    rw [← hk_def, hg_def, he_def] at hdi
    exact affine_square a b x m w k s hw hdi
  · intro hg0
    have hg : g = 0 := by rw [hg_def, hx, hg0]
    have hm : m = 0 := by simp [hm_def,hg]
    have hw' : w=e^6 := by rw [hw_def,hv_def,hu_def,hg]; ring
    have hm' : m' = -24*w^2 := by
      rw [hm'_def,hg,hw',hv_def,hu_def,hg]
      ring
    exact ⟨by change x-m/w^2 = t.fst; simp [hm, hx], by change s*k/w^3 = 25*t.snd; rw [hk_def, ← hs]; exact ramified_slope w s w' m m' hw hm hm'⟩
end Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
