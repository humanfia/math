import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.GridRefinement
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.FamilyParameters

open LeanEval.KnotTheory Set Function Filter
open Submission.Lib.PolygonalMoves Submission.Lib.KnotMotion
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open scoped Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- Sufficiently fine samplings have ambient finite PL equivalent images,
using the same equally spaced clock at both endpoints. -/
def SampleEquivalence (f g : ℝ → R3) : Prop :=
  ∃ R > 0, ∀ (n : ℕ) (hn : 3 ≤ n), meshStep n < R →
    ∃ h : R3 ≃ₜ R3, FinitePL h ∧ h '' (sampledPolygon n hn f).image = (sampledPolygon n hn g).image

theorem ProjectedFamily.sampleEquivalence {F : unitInterval → ℝ → R3} (hf : ProjectedFamily F) :
    SampleEquivalence (F 0) (F 1) := by
  obtain ⟨R,hR,h⟩ := simple_samples_of_projected_family hf
  exact ⟨R,hR,fun n hn hstep => finitePL_between_samples hf n hn (h n hn hstep)⟩

theorem SampleEquivalence.trans {f g h : ℝ → R3} (h₁ : SampleEquivalence f g)
    (h₂ : SampleEquivalence g h) : SampleEquivalence f h := by
  obtain ⟨R,r,hA⟩ := h₁
  obtain ⟨B,b,hB⟩ := h₂
  refine ⟨min R B,lt_min r b,fun n hn hstep => ?_⟩
  obtain ⟨a,ha,he⟩ := hA n hn (hstep.trans_le (min_le_left ..))
  obtain ⟨c,hc,hf⟩ := hB n hn (hstep.trans_le (min_le_right ..))
  exact ⟨a.trans c,finitePL_trans ha hc,(image_comp c a _).trans ((congrArg (c '' ·) he).trans hf)⟩

/-- Arbitrarily fine common subdivisions of two positive mesh sizes. -/
theorem fine_common_mesh (p q : ℕ) (hp : 0 < p) (hq : 0 < q) {R : ℝ} (hR : 0 < R) :
    ∃ n : ℕ, 3 ≤ n ∧ meshStep n < R ∧ p ∣ n ∧ q ∣ n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 3 (period/R))
  let v := p * q
  let n := v*m
  have hv : 0 < v := Nat.mul_pos hp hq
  have hmn : m ≤ n := Nat.le_mul_of_pos_left _ hv
  have hn : 3 ≤ n := (show 3 ≤ m by exact_mod_cast (le_max_left ..).trans hm.le).trans hmn
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd : meshStep n < R := by
    apply (div_lt_iff₀ hnpos).mpr
    have hlt := (div_lt_iff₀ hR).mp ((le_max_right ..).trans_lt hm)
    have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
    nlinarith [mul_le_mul_of_nonneg_right hmn' hR.le]
  exact ⟨n,hn,hd,⟨q*m,by dsimp [n,v]; ring⟩,⟨p*m,by dsimp [n,v]; ring⟩⟩

theorem finitePL_of_sample_equivalence (P Q : PLKnot) {f g : ℝ → R3}
    (hf : f = parameter P ∨ f = fun s => parameter P (-s))
    (hg : g = parameter Q ∨ g = fun s => parameter Q (-s))
    (h : SampleEquivalence f g) : ∃ u : R3 ≃ₜ R3, FinitePL u ∧ u '' P.image = Q.image := by
  obtain ⟨R,hR,hpair⟩ := h
  obtain ⟨n,hn,hd,hPv,hQv⟩ := fine_common_mesh P.vertices.length Q.vertices.length
    (by have := P.three_le; omega) (by have := Q.three_le; omega) hR
  obtain ⟨u,hu,he⟩ := hpair n hn hd
  refine ⟨u,hu,?_⟩
  rwa [image_sampled_parameter P hn hPv f hf,image_sampled_parameter Q hn hQv g hg] at he

/-- A regular rounding with its ambient representative and a projected path
suitable for inscribed sampling, with both endpoint clocks specified. -/
theorem polygon_rounding_family (P : PLKnot) (hP : P.IsSimple) :
    ∃ (J : Knot) (F : unitInterval → ℝ → R3), P.HasSmoothRepresentative J ∧ ProjectedFamily F ∧
      F 0 = parameter P ∧ F 1 = J.curve := by
  obtain ⟨r,hr,h⟩ := ambient_controlled_rounding P hP
  let φ : ContDiffBump (0:ℝ) := ⟨r/4,r/2,by positivity,by linarith⟩
  obtain ⟨J,hJ,hrp,hc,hper,a,ha,hl⟩ := h φ (half_lt_self hr)
  exact ⟨J,_,hrp,ProjectedFamily.of_secants hc hper ha hl,roundingPath_zero ..,
    (roundingPath_one ..).trans hJ.symm⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
