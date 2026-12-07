import Submission.Obl.hs304_signature_core.Interfaces
import Submission.Obl.hs304_prepare_signature_test
import Submission.Obl.hs304_concentrate_signature_test
import Submission.Obl.hs304_fixed_lattice_characters

namespace Submission.Obl.hs304_signature_core

open Interfaces

theorem prepare_test_bundled : Submission.Lib.HS304LocalInterfaces.Compactification → Submission.Lib.HS304LocalInterfaces.Averaging → Submission.Lib.HS304LocalInterfaces.CompactOrbitSpaces → ∀ (n p : ℕ) [Fact p.Prime] (O : Set (EuclideanSpace ℝ (Fin n))) (T : PadicInt p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)), 1 ≤ n → IsOpen O → IsConnected O → (∀ a, Set.MapsTo (T a) O O) → (∀ x ∈ O, T 0 x = x) → (∀ a b, ∀ x ∈ O, T (a + b) x = T a (T b x)) → ContinuousOn (fun q : PadicInt p × EuclideanSpace ℝ (Fin n) => T q.1 q.2) (Set.univ ×ˢ O) → (∀ a : PadicInt p, a ≠ 0 → ∃ x ∈ O, T a x ≠ x) → ∃ (M : Submission.Obl.hs304_signature_core.Interfaces.CompactChart p n) (a : C(Submission.Obl.hs304_signature_core.Interfaces.CompactChart.Space M, Submission.Obl.hs304_signature_core.Interfaces.Sphere n)), Submission.Obl.hs304_signature_core.Interfaces.CompactChart.Faithful M ∧ Submission.Obl.hs304_signature_core.Interfaces.CompactChart.Pinching M a ∧ IsUnit (Submission.Obl.hs304_signature_core.Interfaces.degree n (Submission.Obl.hs304_signature_core.Interfaces.CompactChart.sphereTest M a)) := by
  intro hcompact havg horbits n p _ O T hn hO hconn hmaps hzero hadd hcts hfaith
  obtain ⟨W, hW, hWconn, A, B, hA, hB, hsquare, hsome, hinfty,
    hmetric, hqmetric, c, a, hcsome, hcout, hcinf, hfaithW, hpinch, hdegree⟩ :=
    Submission.hs304_prepare_signature_test hcompact havg horbits
      n p O T hn hO hconn hmaps hzero hadd hcts hfaith
  let M : CompactChart p n := {
    domain := W
    isOpen_domain := hW
    isConnected_domain := hWconn
    action := A
    continuous_action := hA
    square_action := hsquare
    compactAction := B
    continuous_compactAction := hB
    compactAction_some := hsome
    compactAction_infty := hinfty
    metrizable_compact := hmetric
    metrizable_orbit := hqmetric
    collapse := c
    collapse_some := hcsome
    collapse_outside := hcout
    collapse_infty := hcinf }
  exact ⟨M, a, hfaithW, hpinch, hdegree⟩

theorem concentrate_test_bundled : Submission.Lib.HS304LocalInterfaces.PinchTransport → Submission.Lib.HS304LocalInterfaces.OrbitNullhomotopy → Submission.Lib.HS304LocalInterfaces.SphereHomotopyExtension → Submission.Lib.HS304LocalInterfaces.FiniteSheets → ∀ (p j : ℕ) [Fact p.Prime] (M : Submission.Obl.hs304_signature_core.Interfaces.CompactChart p j) (a : C(Submission.Obl.hs304_signature_core.Interfaces.CompactChart.Space M, Submission.Obl.hs304_signature_core.Interfaces.Sphere j)), Submission.Obl.hs304_signature_core.Interfaces.CompactChart.Faithful M → Submission.Obl.hs304_signature_core.Interfaces.CompactChart.Pinching M a → ∀ k : ℕ, 0 < k → ∃ V : Set (Submission.Obl.hs304_signature_core.Interfaces.CompactChart.Space M), Submission.Obl.hs304_signature_core.Interfaces.CompactChart.SheetRegion M k V ∧ ∃ (D : C(Submission.Obl.hs304_signature_core.Interfaces.Sphere j, Submission.Obl.hs304_signature_core.Interfaces.Sphere j)) (h : C(Submission.Obl.hs304_signature_core.Interfaces.CompactChart.Space M, Submission.Obl.hs304_signature_core.Interfaces.Sphere j)), Submission.Obl.hs304_signature_core.Interfaces.degree j D ≠ 0 ∧ (D.comp a).Homotopic h ∧ Submission.Obl.hs304_signature_core.Interfaces.CompactChart.Concentrated M h V := by
  intro hpinch horbitnull hextend hsheets p j _ M a hfaith hpinchM k hk
  letI := M.action
  letI := M.continuous_action
  letI := M.compactAction
  letI := M.continuous_compactAction
  letI := M.metrizable_compact
  letI := M.metrizable_orbit
  obtain ⟨V, hV, D, h, hdegree, hhom, hconc⟩ :=
    Submission.hs304_concentrate_signature_test hpinch horbitnull hextend hsheets
      p j M.domain M.isOpen_domain M.isConnected_domain M.square_action
      M.compactAction_some M.compactAction_infty M.collapse M.collapse_some
      M.collapse_outside M.collapse_infty a hfaith hpinchM k hk
  exact ⟨V, hV, D, h, hdegree, hhom, hconc⟩

theorem character_theory_bundled : CharacterTheory := by
  intro j
  obtain ⟨L, hL, hdata⟩ := Submission.hs304_fixed_lattice_characters j
  refine ⟨L, hL, ?_⟩
  intro p _ M k hk
  letI := M.action
  letI := M.continuous_action
  letI := M.compactAction
  letI := M.continuous_compactAction
  letI := M.metrizable_compact
  letI := M.metrizable_orbit
  obtain ⟨v, hint, hsum, hhom, hcov, heq⟩ :=
    hdata p M.domain M.isOpen_domain M.isConnected_domain M.square_action
      M.compactAction_some M.compactAction_infty M.collapse M.collapse_some
      M.collapse_outside M.collapse_infty k hk
  exact ⟨{
    value := v
    integral := hint
    sum := hsum
    homotopy := hhom
    covariance := hcov
    equal_concentrated := heq }⟩

end Submission.Obl.hs304_signature_core
