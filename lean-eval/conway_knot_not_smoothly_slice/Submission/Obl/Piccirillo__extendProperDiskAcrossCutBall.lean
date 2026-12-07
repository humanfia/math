import Mathlib
import ChallengeDeps
import Submission.Lib.PolyhedralPairs
import Submission.Lib.PolyhedralTorus
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.CappedFlat
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.LocalSphere
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.FlatSphereBridge

open Set Metric Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

/-- A locally flat sphere has a bicollar and a marked ball filling. -/
theorem fill_topologically_flat_sphere (Z : Set R3) (sphereChart : Nonempty (Z ≃ₜ sphere (0:R3) 1))
    (flat : ∀ y ∈ Z, TopologicallyFlatAt Z y) :
    ∃ S : Set R3, Nonempty (closedBall (0:R3) 1 ≃ₜ S) ∧ frontier S = Z := by
  obtain ⟨e⟩ := sphereChart
  have charts (x : Z) : ∃ c : C(ℂ × ℝ,R3), IsOpenEmbedding c ∧ c (0,0) = x ∧ ∀ q, c q ∈ Z ↔ q.2=0 := by
    obtain ⟨k,hk,near⟩ := flat x.val x.property
    exact chart_of_flat_germ k hk near
  obtain ⟨b,bo,b0⟩ := Filling.bicollar_of_flat_sphere e charts
  obtain ⟨U,op,_,fr,reg,H,_⟩ := Filling.bicollared_sphere_filling e b bo b0
  exact ⟨closure U,⟨H⟩,frontier_of_filled_closure op reg fr⟩

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

theorem Submission.Piccirillo.extendProperDiskAcrossCutBall : ∀ (t : Fin 4 → LeanEval.KnotTheory.R3) (D : Set LeanEval.KnotTheory.R3) (h : LeanEval.KnotTheory.R3 ≃ₜ LeanEval.KnotTheory.R3), AffineIndependent ℝ t → D = convexHull ℝ ({midpoint ℝ (t 0) (t 1), t 2, t 3} : Set LeanEval.KnotTheory.R3) → (∀ x ∈ D ∩ frontier (Submission.Lib.PolyhedralPairs.solid t), ∃ F : Finset (LeanEval.KnotTheory.R3 →ᵃ[ℝ] LeanEval.KnotTheory.R3), Filter.Eventually (fun y => ∃ L ∈ F, h y = L y) (nhds x)) → ∀ (P : Set LeanEval.KnotTheory.R3) (f : D ≃ₜ P), Submission.Lib.PolyhedralTorus.HasAffineFormulas f D → (∀ x : D, x.val ∈ frontier (Submission.Lib.PolyhedralPairs.solid t) → (f x).val = h x.val) → (∀ x : D, x.val ∉ frontier (Submission.Lib.PolyhedralPairs.solid t) → (f x).val ∈ h '' interior (Submission.Lib.PolyhedralPairs.solid t)) → ∃ u : Submission.Lib.PolyhedralPairs.solid t ≃ₜ (h '' Submission.Lib.PolyhedralPairs.solid t), (∀ x : Submission.Lib.PolyhedralPairs.solid t, x.val ∈ frontier (Submission.Lib.PolyhedralPairs.solid t) → (u x).val = h x.val) ∧ ∀ (x : Submission.Lib.PolyhedralPairs.solid t) (hx : x.val ∈ D), (u x).val = (f ⟨x.val, hx⟩).val := by
  intro t D h ht hd germ P f pl rim proper
  have hD : D = midsectionDisk t := hd
  subst D
  apply extend_disk_of_locally_flat_schoenflies fill_topologically_flat_sphere t ht h f _ germ rim proper
  obtain ⟨F,formulas⟩ := pl
  exact ⟨F,fun x => formulas x x.property⟩
