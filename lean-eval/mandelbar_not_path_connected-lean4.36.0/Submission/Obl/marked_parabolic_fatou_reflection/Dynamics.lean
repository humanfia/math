import Submission.Port.RealIrreducible
import Submission.Obl.marked_parabolic_fatou_reflection.Transport

open Complex Filter Topology Set Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.marked_parabolic_fatou_reflection

open normalized_fatou_coordinates_five

namespace SymmetricPetal

variable {G B : ℂ → ℂ} {e a z s : ℂ} {R1 : ℝ} {D : ℂ → Prop}
variable (p : SymmetricPetal G B e R1 D) (ha : a ≠ 0)
variable (hp : ∀ u ∈ petal p.R, u + s ≠ 0)
variable {T : ℂ → ℂ} (hG : ∀ u, G u = coord a z s (T (uncoord a z s u)))

include ha hp hG in
/-- Conjugacy of all even-return iterates on the transported petal. -/
theorem plane_iterate_coord {w : ℂ} (hw : w ∈ p.planeSource (a := a) (z := z) (s := s))
    (n : ℕ) :
    (fun v => T (T v))^[n] w ∈ p.planeSource (a := a) (z := z) (s := s) ∧
      coord a z s ((fun v => T (T v))^[n] w) = (Fmap G)^[n] (coord a z s w) := by
  have hmT := p.maps_plane ha hp hG p.mapsG
  have hmF : MapsTo (fun v => T (T v)) p.planeSource p.planeSource := hmT.comp hmT
  have hstep : ∀ x ∈ p.planeSource (a := a) (z := z) (s := s), coord a z s (T x) = G (coord a z s x) := by
    intro x hx
    rw [hG, uncoord_coord ha hx.1]
  refine ⟨hmF.iterate n hw, ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    have hx := hmF.iterate n hw
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep _ (hmT hx), hstep _ hx, ih]
    rfl

include ha hp hG in
/-- Every point of the transported petal converges to the parabolic point. -/
theorem plane_orbit_tendsto {w : ℂ} (hw : w ∈ p.planeSource (a := a) (z := z) (s := s)) :
    Tendsto (fun n : ℕ => (fun v => T (T v))^[n] w) atTop (𝓝 z) := by
  have ht := (uncoord_tendsto (z := z) (s := s) ha).comp (p.good.tendsto_iterate hw.2.1)
  apply ht.congr
  intro n
  obtain ⟨hn, he⟩ := p.plane_iterate_coord ha hp hG hw n
  simp only [Function.comp_apply, ← he, uncoord_coord ha hn.1]

end SymmetricPetal

theorem even_return_iterates (f : ℂ → ℂ) (n : ℕ) :
    (fun v => f^[5] (f^[5] v))^[n] = f^[10 * n] := by
  rw [Function.iterate_mul]
  rfl

theorem critical_even_tendsto {c z : ℂ}
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] c) atTop (𝓝 z) := by
  have hn : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by omega) tendsto_id
  convert ht.comp hn using 1
  ext n
  change (Tantibar c)^[10 * n] c = (Tantibar c)^[5 * (2 * n)] c
  congr 1
  omega

/-- An open connected attracting petal meeting the selected basin component is contained in it. -/
theorem petal_subset_component {c z : ℂ} {U P : Set ℂ}
    (hU : U = connectedComponentIn
      (interior {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c)
    (hPopen : IsOpen P) (hPconn : IsPreconnected P)
    (hPtend : ∀ w ∈ P, Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z))
    (hmeet : (P ∩ U).Nonempty) : P ⊆ U := by
  obtain ⟨w, hwP, hwU⟩ := hmeet
  have hsub : P ⊆ interior {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)} :=
    interior_maximal hPtend hPopen
  rw [hU] at hwU ⊢
  rw [connectedComponentIn_eq hwU]
  exact hPconn.subset_connectedComponentIn hwP hsub

/-- The invariant basin component contains no point whose even orbit lands at its frontier point. -/
theorem basin_orbit_ne {c z w : ℂ} {U : Set ℂ}
    (hUopen : IsOpen U) (hz : z ∈ frontier U)
    (hmap : MapsTo ((Tantibar c)^[10]) U U) (hw : w ∈ U) (n : ℕ) :
    (Tantibar c)^[10 * n] w ≠ z := by
  have hznot : z ∉ U := by
    have hn := hz.2
    simpa only [hUopen.interior_eq] using hn
  intro he
  apply hznot
  have hm := hmap.iterate n hw
  rw [← Function.iterate_mul, he] at hm
  exact hm

/-- The coordinate of a nonlanding even orbit is an escaping orbit of the return at infinity. -/
theorem coordinate_even_sequence {a z s : ℂ} {T G : ℂ → ℂ} {v : ℕ → ℂ}
    (ha : a ≠ 0) (hz : T z = z)
    (hG : ∀ u, G u = coord a z s (T (uncoord a z s u)))
    (hv : Tendsto v atTop (𝓝 z)) (hne : ∀ n, v n ≠ z)
    (hstep : ∀ n, v (n + 1) = T (T (v n))) :
    Tendsto (fun n => coord a z s (v n)) atTop (cocompact ℂ) ∧
      (∀ n, coord a z s (v (n + 1)) = G (G (coord a z s (v n)))) := by
  refine ⟨(coord_tendsto ha).comp (tendsto_nhdsWithin_iff.mpr
    ⟨hv, Eventually.of_forall hne⟩), ?_⟩
  intro n
  have hTne : T (v n) ≠ z := by
    intro he
    apply hne (n + 1)
    rw [hstep, he, hz]
  simp only [hG, uncoord_coord ha (hne n), uncoord_coord ha hTne, hstep]

/-- Every sufficiently late odd-return point is in any invariant set that contains an even tail. -/
theorem odd_tail_of_even_tail {c : ℂ} {P : Set ℂ}
    (hm : MapsTo ((Tantibar c)^[5]) P P)
    (he : ∀ᶠ n : ℕ in atTop, (Tantibar c)^[10 * n] c ∈ P) :
    ∀ᶠ n : ℕ in atTop, (Tantibar c)^[5 * n] c ∈ P := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop (2 * N)] with n hn
  have hk : N ≤ n / 2 := by omega
  by_cases hpar : n % 2 = 0
  · have hn' : 5 * n = 10 * (n / 2) := by omega
    rw [hn']
    exact hN (n / 2) hk
  · have hn' : 5 * n = 5 + 10 * (n / 2) := by omega
    rw [hn', Function.iterate_add_apply]
    exact hm (hN (n / 2) hk)

/-- A marked point fixed by the reflection has zero Fatou height. -/
theorem height_zero_of_marking {p : OpenPartialHomeomorph ℂ ℂ} {h : ℂ → ℂ} {w : ℂ}
    (href : ∀ u ∈ p.source, p (conj (h u)) = conj (p u))
    (hw : w ∈ p.source) (hm : h w = conj w) : (p w).im = 0 := by
  have he := href w hw
  rw [hm, conj_conj] at he
  have hi := congrArg Complex.im he
  simp only [conj_im] at hi
  linarith

end Submission.Obl.marked_parabolic_fatou_reflection
