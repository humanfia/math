import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.Boettcher

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

/-- Accessibility uses an actual continuous curve with its endpoint included. -/
def Accessible (U : Set ℂ) (p : ℂ) : Prop :=
  ∃ δ : C(unitInterval, ℂ), δ 0 = p ∧ ∀ s : unitInterval, s ≠ 0 → δ s ∈ U

/-- The remaining geometric input, stated in the full coordinate plane. -/
structure CharacteristicAccess (E : Set ℂ) where
  loop : C(unitInterval, ℂ)
  endpoint : loop 1 = loop 0 + 1
  mem : ∀ s, loop s ∈ E
  simple : ∀ (s t : unitInterval) (k : ℤ), loop s = loop t + (k : ℂ) →
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)
  disjoint_half : ∀ (s t : unitInterval) (k : ℤ),
    loop s ≠ conj (loop t) + 1 / 2 + (k : ℂ)
  point : ℂ
  access : Accessible (pathComponentIn E (loop 0)) point
  access_half : Accessible (pathComponentIn E (conj (loop 0) + 1 / 2)) point

/-- The fundamental-loop block of the frozen conclusion. -/
def GoodLoop (c : ℂ) (ψ : ℂ → ℂ) (R : ℝ) (γ : C(unitInterval, ℂ)) : Prop :=
  γ 1 = γ 0 + 1 ∧
  (∀ s : unitInterval, (γ s).re < -R - 2 ∧ ψ (γ s) ∉ filledSet c) ∧
  (∀ (s t : unitInterval) (k : ℤ), γ s = γ t + (k : ℂ) →
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
  (∀ (s t : unitInterval) (k : ℤ), γ s ≠ conj (γ t) + 1 / 2 + (k : ℂ))

lemma Accessible.map {U V : Set ℂ} {p : ℂ} {f : ℂ → ℂ}
    (h : Accessible U p) (hf : Continuous f) (hm : MapsTo f U V) : Accessible V (f p) := by
  obtain ⟨δ, hδ, hmem⟩ := h
  refine ⟨⟨fun s => f (δ s), hf.comp δ.continuous⟩, ?_, ?_⟩
  · change f (δ 0) = f p
    rw [hδ]
  · intro s hs
    exact hm (hmem s hs)

lemma RepellingData.accessible_sub_nat {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) {a p : ℂ}
    (hp : Accessible (pathComponentIn (escapingCoordinates c ψ R) a) p) (n : ℕ) :
    Accessible (pathComponentIn (escapingCoordinates c ψ R) (a - (n : ℂ))) (p - (n : ℂ)) := by
  apply hp.map (continuous_id.sub continuous_const)
  intro w hw
  exact map_pathComponentIn_subset (continuous_id.sub continuous_const)
    (fun v hv => (h.mem_escapingCoordinates_sub_nat_iff v n).mpr hv) a
    (mem_image_of_mem _ hw)

/-- One uniform integer translation puts the compact loop in the required left half-plane
and transports both accesses to the exact components in the frozen statement. -/
lemma realize_characteristic_access {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) (hgeom : Nonempty (CharacteristicAccess (escapingCoordinates c ψ R))) :
    ∃ (γ : C(unitInterval, ℂ)) (p : ℂ), GoodLoop c ψ R γ ∧
      Accessible (pathComponentIn (escapingCoordinates c ψ R) (γ 0)) p ∧
      Accessible (pathComponentIn (escapingCoordinates c ψ R) (conj (γ 0) + 1 / 2)) p := by
  obtain ⟨d⟩ := hgeom
  obtain ⟨M, hM⟩ := (isCompact_range (Complex.continuous_re.comp d.loop.continuous)).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt (M + R + 2)
  let γ : C(unitInterval, ℂ) :=
    ⟨fun s => d.loop s - (n : ℂ), d.loop.continuous.sub continuous_const⟩
  have hleft (s : unitInterval) : (γ s).re < -R - 2 := by
    have hs : (d.loop s).re ≤ M := hM (mem_range_self s)
    change (d.loop s - (n : ℂ)).re < -R - 2
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  have hloop : GoodLoop c ψ R γ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change d.loop 1 - (n : ℂ) = (d.loop 0 - (n : ℂ)) + 1
      rw [d.endpoint]
      ring
    · intro s
      refine ⟨hleft s, ?_⟩
      have he := (h.mem_escapingCoordinates_sub_nat_iff (d.loop s) n).mpr (d.mem s)
      change γ s ∈ escapingCoordinates c ψ R at he
      rw [h.escapingCoordinates_eq_preimage] at he
      change repellingExtension c ψ R (γ s) ∉ filledSet c at he
      rwa [h.extension_eq (by linarith [hleft s])] at he
    · intro s t k he
      apply d.simple s t k
      change d.loop s - (n : ℂ) = d.loop t - (n : ℂ) + (k : ℂ) at he
      linear_combination he
    · intro s t k he
      apply d.disjoint_half s t k
      change d.loop s - (n : ℂ) = conj (d.loop t - (n : ℂ)) + 1 / 2 + (k : ℂ) at he
      simp only [map_sub, map_natCast] at he
      linear_combination he
  refine ⟨γ, d.point - (n : ℂ), hloop, h.accessible_sub_nat d.access n, ?_⟩
  have hh := h.accessible_sub_nat d.access_half n
  have he : conj (γ 0) + 1 / 2 = conj (d.loop 0) + 1 / 2 - (n : ℂ) := by
    change conj (d.loop 0 - (n : ℂ)) + 1 / 2 = _
    simp only [map_sub, map_natCast]
    ring
  rw [he]
  exact hh

end Submission.Obl.root_characteristic_loop_common_access
