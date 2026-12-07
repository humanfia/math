import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Obl.hs304_fixed_lattice_characters.Helpers
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_compact_source_duality
import Submission.Obl.hs304_concrete_sphere_lattice
import Submission.Obl.hs304_concrete_character_measures
set_option linter.unusedVariables false

open Submission.Obl.hs304_fixed_lattice_characters
open Submission.Lib.HS304Characters

/-!
# `Submission.hs304_fixed_lattice_characters`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_fixed_lattice_characters`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_fixed_lattice_characters/`
belong to this obligation.
-/

theorem Submission.hs304_fixed_lattice_characters : ∀ j : ℕ, (fun (S : Type) [TopologicalSpace S] (e : OnePoint (EuclideanSpace ℝ (Fin (2 * j + 3))) ≃ₜ S) (deg : C(S, S) → ℤ) => ∃ L : ℕ, 0 < L ∧ ∀ (p : ℕ) [Fact p.Prime], ∀ (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))) (_hW : IsOpen W), IsConnected W → ∀ [AddAction (PadicInt p) W] [ContinuousVAdd (PadicInt p) W] [AddAction (PadicInt p) (OnePoint W)] [ContinuousVAdd (PadicInt p) (OnePoint W)] [TopologicalSpace.MetrizableSpace (OnePoint W)], (fun (Y : Type) [TopologicalSpace Y] (q : C(OnePoint W, Y)) => ∀ [TopologicalSpace.MetrizableSpace Y], (∀ b : PadicInt p, ∃ r : W ≃ₜ W, ∀ x : W, r (r x) = b +ᵥ x) → (∀ (b : PadicInt p) (x : W), b +ᵥ OnePoint.some x = OnePoint.some (b +ᵥ x)) → (∀ b : PadicInt p, b +ᵥ (OnePoint.infty : OnePoint W) = OnePoint.infty) → ∀ c : C(S, OnePoint W), (∀ x : W, c (e (OnePoint.some (x : (EuclideanSpace ℝ (Fin (2 * j + 3)))))) = OnePoint.some x) → (∀ x : (EuclideanSpace ℝ (Fin (2 * j + 3))), x ∉ W → c (e (OnePoint.some x)) = OnePoint.infty) → c (e OnePoint.infty) = OnePoint.infty → ∀ k : ℕ, 0 < k → ∃ v : C(Y, S) → Fin (p ^ k) → ℚ, (∀ (t : C(Y, S)) (i : Fin (p ^ k)), ∃ z : ℤ, (L : ℚ) * v t i = z) ∧ (∀ t : C(Y, S), (∑ i, v t i) = 4 * (deg ((t.comp q).comp c) : ℚ)) ∧ (∀ t₀ t₁ : C(Y, S), t₀.Homotopic t₁ → ∀ i : Fin (p ^ k), v t₀ i = v t₁ i) ∧ (∀ (D : C(S, S)) (t : C(Y, S)) (i : Fin (p ^ k)), v (D.comp t) i = (deg D : ℚ) * v t i) ∧ (∀ (V : Set Y) (h : C(Y, S)), (IsOpen V ∧ V.Nonempty ∧ q OnePoint.infty ∉ V ∧ (∃ β : W → ZMod (p ^ k), IsLocallyConstant ({w : W | q (OnePoint.some w) ∈ V}.domRestrict β) ∧ ∀ (b : PadicInt p) (w : W), q (OnePoint.some w) ∈ V → β (b +ᵥ w) = β w + PadicInt.toZModPow k b)) → (∀ y : Y, y ∉ V → h y = h (q OnePoint.infty)) → ∀ i l : Fin (p ^ k), v h i = v h l)) (Quotient (AddAction.orbitRel (PadicInt p) (OnePoint W))) (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) (OnePoint W))) (Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)) (Submission.Seed.HSPort.hs_newman.onePointSphereHomeomorph (2 * j + 2)) (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2)) := by
  intro j
  obtain ⟨T⟩ := Submission.hs304_compact_source_duality j
  obtain ⟨L, ρ, hL, hρ, hlat⟩ := Submission.hs304_concrete_sphere_lattice j T
  have hmeasures := Submission.hs304_concrete_character_measures j T ρ hρ
  refine ⟨L, hL, ?_⟩
  intro p hp W hW hconn act cact compactAct ccompactAct hmetric hY hsquare hsome hinfty c hcW hcout hcinfty k hk
  obtain ⟨μ, hfin, htotal, hhom, hcov, hsheet⟩ :=
    hmeasures p W hW hconn hsquare hsome hinfty c hcW hcout hcinfty
  let χ := finiteRootCharacter (p := p) k
  obtain ⟨b, hb⟩ := exists_character_coordinate χ (finiteRootCharacter_injective k)
  let ei : Fin (p ^ k) ≃ ZMod (p ^ k) := (ZMod.finEquiv (p ^ k)).toEquiv
  refine ⟨fun t i => ρ (μ t {z | b z = ei i}), ?_, ?_, ?_, ?_, ?_⟩
  · intro t i
    exact hlat (μ t {z | b z = ei i})
  · intro t
    calc
      (∑ i : Fin (p ^ k), ρ (μ t {z | b z = ei i})) =
          ∑ i : ZMod (p ^ k), ρ (μ t {z | b z = i}) :=
        Fintype.sum_equiv ei _ _ (fun _ => rfl)
      _ = ρ (∑ i : ZMod (p ^ k), μ t {z | b z = i}) := by rw [map_sum]
      _ = ρ (μ t Set.univ) := congrArg ρ (sum_fibers (μ t) (hfin t) b)
      _ = _ := htotal t
  · intro t₀ t₁ ht i
    exact congrArg ρ (hhom t₀ t₁ ht _)
  · intro D t i
    exact hcov D t _
  · intro V h hV hh i l
    have himage := image_fiber χ b hb (ei l - ei i) (ei i)
    have hmass := hsheet k hk V h hV hh χ (ei l - ei i) {z | b z = ei i}
    rw [himage, sub_add_cancel] at hmass
    exact congrArg ρ hmass.symm
