import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.GreenSublevelConnected

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Finite words of antiholomorphic inverse branches

Even words are holomorphic. A periodic orbit with prescribed inverse
choices gives a fixed point of the corresponding word.
-/

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

lemma differentiableOn_comp_antiholomorphic {D : Set ℂ} (hD : IsOpen D)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ (fun z => conj (f z)) D)
    (hg : DifferentiableOn ℂ (fun z => conj (g z)) D) (hm : MapsTo g D D) :
    DifferentiableOn ℂ (f ∘ g) D := by
  intro z hz
  have hh := (hf.differentiableAt (hD.mem_nhds (hm hz))).conj_conj
  have hgz := hg.differentiableAt (hD.mem_nhds hz)
  have hcomp := hh.comp z hgz
  simpa only [Function.comp_def, starRingEnd_self_apply] using hcomp.differentiableWithinAt (s := D)

/-- Compose the first `n` inverse choices in orbit order. -/
def inverseWord (g : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => id
  | n + 1 => inverseWord g n ∘ g n

lemma inverseWord_mapsTo {D : Set ℂ} {g : ℕ → ℂ → ℂ}
    (hm : ∀ i, MapsTo (g i) D D) (n : ℕ) : MapsTo (inverseWord g n) D D := by
  induction n with
  | zero => exact mapsTo_id D
  | succ n ih => exact ih.comp (hm n)

lemma inverseWord_mapsTo_first {D K : Set ℂ} {g : ℕ → ℂ → ℂ}
    (hm : ∀ i, MapsTo (g i) D D) (h₀ : MapsTo (g 0) D K) (n : ℕ) :
    MapsTo (inverseWord g (n + 1)) D K := by
  induction n with
  | zero => exact h₀
  | succ n ih => exact ih.comp (hm (n + 1))

lemma differentiableOn_inverseWord_even {D : Set ℂ} (hD : IsOpen D) {g : ℕ → ℂ → ℂ}
    (hg : ∀ i, DifferentiableOn ℂ (fun z => conj (g i z)) D)
    (hm : ∀ i, MapsTo (g i) D D) (n : ℕ) :
    DifferentiableOn ℂ (inverseWord g (2 * n)) D := by
  induction n with
  | zero => exact differentiableOn_id
  | succ n ih =>
    rw [Nat.mul_succ]
    change DifferentiableOn ℂ (inverseWord g (2 * n) ∘ (g (2 * n) ∘ g (2 * n + 1))) D
    exact ih.comp (differentiableOn_comp_antiholomorphic hD (hg _) (hg _) (hm _))
      ((hm _).comp (hm _))

lemma inverseWord_orbit {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {p : ℂ} (n : ℕ)
    (hg : ∀ i < n, g i (f^[i + 1] p) = f^[i] p) :
    inverseWord g n (f^[n] p) = p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change inverseWord g n (g n (f^[n + 1] p)) = p
    rw [hg n (Nat.lt_succ_self n)]
    exact ih (fun i hi => hg i (hi.trans (Nat.lt_succ_self n)))

lemma iterate_inverseWord {D : Set ℂ} {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ}
    (hm : ∀ i, MapsTo (g i) D D) (hg : ∀ i, ∀ z ∈ D, f (g i z) = z)
    (n : ℕ) {z : ℂ} (hz : z ∈ D) : f^[n] (inverseWord g n z) = z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change f (f^[n] (inverseWord g n (g n z))) = z
    rw [ih (hm n hz), hg n z hz]

lemma one_lt_norm_deriv_of_contracting_inverse {D : Set ℂ} (hD : IsOpen D)
    {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F D) (hG : DifferentiableOn ℂ G D)
    (hFG : ∀ z ∈ D, F (G z) = z) {p : ℂ} (hp : p ∈ D) (hfix : G p = p)
    (hder : ‖deriv G p‖ < 1) : 1 < ‖deriv F p‖ := by
  have hEq : (fun z => F (G z)) =ᶠ[𝓝 p] id := by
    filter_upwards [hD.mem_nhds hp] with z hz
    exact hFG z hz
  have hderiv := hEq.deriv_eq
  simp only [deriv_id] at hderiv
  have hcomp := (hF.differentiableAt (hD.mem_nhds (hfix.symm ▸ hp))).hasDerivAt.comp p
    (hG.differentiableAt (hD.mem_nhds hp)).hasDerivAt
  change deriv (F ∘ G) p = 1 at hderiv
  rw [hcomp.deriv, hfix] at hderiv
  have hn := congrArg norm hderiv
  rw [norm_mul, norm_one] at hn
  nlinarith [norm_nonneg (deriv F p), norm_nonneg (deriv G p)]

lemma critical_inverse_mapsTo {c : ℂ} (hc : c ∉ Mandelbar) {g : ℂ → ℂ}
    (hg : ∀ z ∈ criticalSublevel c, Tantibar c (g z) = z) :
    MapsTo g (criticalSublevel c) (criticalSublevel c) := by
  obtain ⟨K, _, hK, hgm⟩ := critical_inverse_compact_range hc hg
  intro z hz
  exact hK (hgm (mem_image_of_mem g hz))

/-- The whole bounded orbit stays in the strict critical sublevel. -/
lemma zero_green_orbit_mem_criticalSublevel {c p : ℂ} (hc : c ∉ Mandelbar)
    (hp : green c p = 0) (n : ℕ) : (Tantibar c)^[n] p ∈ criticalSublevel c := by
  change green c ((Tantibar c)^[n] p) < 2 * green c 0
  rw [green_iterate, hp, mul_zero]
  linarith [green_zero_pos hc]

lemma signed_sqrt_inverse_eq {s : ℂ → ℂ} {a b : ℂ} {P : Prop} [Decidable P]
    (hsq : s b ^ 2 = conj a ^ 2) (hP : P ↔ s b = conj a) :
    (if P then conj (s b) else -conj (s b)) = a := by
  by_cases h : P
  · rw [ite_eq_left h, hP.mp h, starRingEnd_self_apply]
  · have he := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left (hP.not.mp h)
    rw [ite_eq_right h, he, map_neg, starRingEnd_self_apply, neg_neg]

/-- Periodic orbits making the same square-root choices are fixed by one
holomorphic inverse word with compact image inside the critical sublevel. -/
theorem exists_common_fixed_inverse_word {c : ℂ} (hc : c ∉ Mandelbar)
    {s : ℂ → ℂ} (hs : DifferentiableOn ℂ s (criticalSublevel c))
    (he : ∀ z ∈ criticalSublevel c, s z ^ 2 = z - c)
    {n : ℕ} (hn : 0 < n) {p q : ℂ} (hp : green c p = 0) (hq : green c q = 0)
    (hpfix : (Tantibar c)^[2 * n] p = p) (hqfix : (Tantibar c)^[2 * n] q = q)
    (hchoice : ∀ i < 2 * n,
      (s ((Tantibar c)^[i + 1] p) = conj ((Tantibar c)^[i] p) ↔
       s ((Tantibar c)^[i + 1] q) = conj ((Tantibar c)^[i] q))) :
    ∃ F : ℂ → ℂ, ∃ K : Set ℂ,
      DifferentiableOn ℂ F (criticalSublevel c) ∧ IsCompact K ∧ K ⊆ criticalSublevel c ∧
      MapsTo F (criticalSublevel c) K ∧ F p = p ∧ F q = q := by
  classical
  let g : ℕ → ℂ → ℂ := fun i z =>
    if s ((Tantibar c)^[i + 1] p) = conj ((Tantibar c)^[i] p)
    then conj (s z) else -conj (s z)
  have hanti : ∀ i, DifferentiableOn ℂ (fun z => conj (g i z)) (criticalSublevel c) := by
    intro i
    by_cases h : s ((Tantibar c)^[i + 1] p) = conj ((Tantibar c)^[i] p)
    · simpa only [g, ite_eq_left h, starRingEnd_self_apply] using hs
    · simp only [g, ite_eq_right h, map_neg, starRingEnd_self_apply]
      convert! hs.neg using 1
  have hinv : ∀ i, ∀ z ∈ criticalSublevel c, Tantibar c (g i z) = z := by
    intro i z hz
    by_cases h : s ((Tantibar c)^[i + 1] p) = conj ((Tantibar c)^[i] p)
    · simp only [g, ite_eq_left h, Tantibar, starRingEnd_self_apply, he z hz, sub_add_cancel]
    · simp only [g, ite_eq_right h, Tantibar, map_neg, starRingEnd_self_apply, neg_sq,
        he z hz, sub_add_cancel]
  have hmaps : ∀ i, MapsTo (g i) (criticalSublevel c) (criticalSublevel c) :=
    fun i => critical_inverse_mapsTo hc (hinv i)
  obtain ⟨K, hK, hKD, hgK⟩ := critical_inverse_compact_range hc (hinv 0)
  have hsq (z : ℂ) (hz : green c z = 0) (i : ℕ) :
      s ((Tantibar c)^[i + 1] z) ^ 2 = conj ((Tantibar c)^[i] z) ^ 2 := by
    rw [he _ (zero_green_orbit_mem_criticalSublevel hc hz (i + 1)),
      Function.iterate_succ_apply']
    simp [Tantibar]
  refine ⟨inverseWord g (2 * n), K,
    differentiableOn_inverseWord_even (isOpen_criticalSublevel c) hanti hmaps n,
    hK, hKD, ?_, ?_, ?_⟩
  · have hm := inverseWord_mapsTo_first hmaps
      (show MapsTo (g 0) (criticalSublevel c) K from fun z hz => hgK (mem_image_of_mem _ hz))
      (2 * n - 1)
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)] using hm
  · have hh := inverseWord_orbit (f := Tantibar c) (g := g) (p := p) (2 * n) (fun i _ =>
      signed_sqrt_inverse_eq (hsq p hp i) Iff.rfl)
    rwa [hpfix] at hh
  · have hh := inverseWord_orbit (f := Tantibar c) (g := g) (p := q) (2 * n) (fun i hi =>
      signed_sqrt_inverse_eq (hsq q hq i) (hchoice i hi))
    rwa [hqfix] at hh

end Submission.Obl.attachment_periodic_access_height
