import Mathlib
import ChallengeDeps
import Submission.Obl.br3_characteristic_plane_affine_decomposition.Geometry
import Submission.Obl.br3_plane_strong_gradient_traces
import Submission.Obl.br3_plane_mixed_measures_of_smooth_traces
import Submission.Obl.br3_affine_subsequence_of_averaged_gradient

open MeasureTheory
open scoped Topology

namespace Submission

/-- The characteristic-plane analysis is assembled from a common strong
trace, its mixed-measure representation, and the affine subsequence principle. -/
theorem br3_characteristic_plane_affine_decomposition :
∀ n:ℕ,2 ≤ n → ∀ c:Fin n → ℝ,StrictMono c → ∀ E:Finset (Fin n × Fin n),(∀ e ∈ E,e.1 < e.2) → ∀ d:Fin (n+1) → ℝ,(∀ j,0 ≤ d j) → ∀ (K:NNReal) (f:(Fin (n+1) → ℝ) → ℝ),LipschitzWith K f → ∀ (C:Set (Fin (n+1) → ℝ)),C = ({z | ∀ j k:Fin n,(j,k) ∈ E → z k.castSucc - z j.castSucc ≤ (c k - c j)*z (Fin.last n)}) → ∀ (Dm:Set (Fin (n+1) → ℝ)),Dm = ({z | z ∈ C ∧ z (Fin.last n) ∈ Set.Ioo (0:ℝ) 1}) → ∀ (W:Set (ℝ × ℝ)),W = ({q | q.2 ∈ Set.Ioo (0:ℝ) 1}) → ∀ (P:(ℝ × ℝ) → Fin (n+1) → ℝ),P = (fun q => Fin.snoc (fun j => q.1+c j*q.2) q.2) → (∀ (z:Fin (n+1) → ℝ) (j:Fin (n+1)) (t:ℝ),z ∈ Dm → 0 ≤ t → z+t • Pi.single j 1 ∈ Dm → 0 ≤ f (z+t • Pi.single j 1) - f z ∧ f (z+t • Pi.single j 1) - f z ≤ d j*t) → (∀ (z:Fin (n+1) → ℝ) (j k:Fin (n+1)) (t s:ℝ),j ≠ k → 0 ≤ t → 0 ≤ s → z ∈ Dm → z+t • Pi.single j 1 ∈ Dm → z+s • Pi.single k 1 ∈ Dm → z+t • Pi.single j 1+s • Pi.single k 1 ∈ Dm → f (z+t • Pi.single j 1+s • Pi.single k 1) - f (z+t • Pi.single j 1) - f (z+s • Pi.single k 1)+f z ≤ 0) → ∃ (a:Fin n → (ℝ × ℝ) → ℝ) (D:(ℝ × ℝ) → ℝ) (ν:Fin n → Fin n → MeasureTheory.Measure (ℝ × ℝ)) (σ:Fin n → MeasureTheory.Measure (ℝ × ℝ)) (h:ℕ → ℝ),(∀ j,Measurable (a j)) ∧ Measurable D ∧ (∀ j q,0 ≤ a j q ∧ a j q ≤ d j.castSucc) ∧ (∀ q,0 ≤ D q ∧ D q ≤ d (Fin.last n)) ∧ (∀ j k,ν j k = ν k j) ∧ (∀ j,ν j j = 0) ∧ (∀ j k (Q:Set (ℝ × ℝ)),IsCompact Q → Q ⊆ W → ν j k Q < ⊤) ∧ (∀ j (Q:Set (ℝ × ℝ)),IsCompact Q → Q ⊆ W → σ j Q < ⊤) ∧ (∀ φ:(ℝ × ℝ) → ℝ,ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W → (∫ q,f (P q)*(fderiv ℝ φ q) (1,0)) = -(∫ q,(∑ j,a j q)*φ q) ∧ (∫ q,f (P q)*(fderiv ℝ φ q) (0,1)) = -(∫ q,((∑ j,c j*a j q)+D q)*φ q) ∧ (∀ j,(∫ q,a j q*(fderiv ℝ φ q) (-c j,1)) = (∫ q,φ q ∂σ j)+∑ k,(c k - c j)*(∫ q,φ q ∂ν j k)) ∧ (∫ q,D q*(fderiv ℝ φ q) (1,0)) = ∑ j,∫ q,φ q ∂σ j) ∧ (∀ l,0 < h l) ∧ Filter.Tendsto h Filter.atTop (nhds (0:ℝ)) ∧ (∀ᵐ q ∂MeasureTheory.volume.restrict W,∀ R ε:ℝ,0 < R → 0 < ε → ∀ᶠ l in Filter.atTop,∀ ξ:Fin (n+1) → ℝ,ξ ∈ C → ‖ξ‖ ≤ R → |(f (P q+h l • ξ) - f (P q)) / h l - ((∑ j,a j q*ξ j.castSucc)+D q*ξ (Fin.last n))| ≤ ε) := by
  intro n hn c hc E hE d hd K f hf C hC Dm hDm W hW P hP hinc hrect
  obtain ⟨A, g, hAm, hAb, hg, hslice, havg⟩ :=
    br3_plane_strong_gradient_traces n hn c hc E hE d hd K f hf
      C hC Dm hDm W hW P hP hinc hrect
  have hopen : IsOpen W := by
    rw [hW]
    exact isOpen_Ioo.preimage continuous_snd
  obtain ⟨ν, σ, hνsym, hνdiag, hνfin, hσfin, hweak⟩ :=
    br3_plane_mixed_measures_of_smooth_traces n hn c hc d hd f hf.continuous
      W hopen P hP A hAm hAb g hg hslice
  have hConeEq : C = Obl.br3_characteristic_plane_affine_decomposition.depthCone c E := hC
  have hCclosed : IsClosed C := by
    rw [hConeEq]
    exact
      Obl.br3_characteristic_plane_affine_decomposition.isClosed_depthCone c E
  have hCconvex : Convex ℝ C := by
    rw [hConeEq]
    exact
      Obl.br3_characteristic_plane_affine_decomposition.convex_depthCone c E
  have hCzero : (0 : Fin (n+1) → ℝ) ∈ C := by
    rw [hConeEq]
    exact
      Obl.br3_characteristic_plane_affine_decomposition.zero_mem_depthCone c E
  have hCint : (interior C).Nonempty := by
    obtain ⟨z, hz⟩ :=
      Obl.br3_characteristic_plane_affine_decomposition.strictDepthCone_nonempty c hc E hE
    refine ⟨z, ?_⟩
    rw [hConeEq]
    exact
      Obl.br3_characteristic_plane_affine_decomposition.strictDepthCone_subset_interior c E hz
  have hPcont : Continuous P := by
    rw [hP]
    have heq : (fun q : ℝ × ℝ => Fin.snoc (fun j => q.1+c j*q.2) q.2) =
        Obl.br3_characteristic_plane_affine_decomposition.planeMap c := by
      funext q
      exact (Obl.br3_characteristic_plane_affine_decomposition.planeMap_eq_snoc c q).symm
    rw [heq]
    exact (Obl.br3_characteristic_plane_affine_decomposition.planeMap c).continuous
  obtain ⟨h, hhpos, hhzero, hblow⟩ :=
    br3_affine_subsequence_of_averaged_gradient (n+1) C hCclosed hCconvex hCzero hCint
      K f hf W hopen P hPcont d A hAm hAb havg
  refine ⟨(fun j => A j.castSucc), A (Fin.last n), ν, σ, h,
    (fun j => hAm j.castSucc), hAm (Fin.last n),
    (fun j q => hAb j.castSucc q), (fun q => hAb (Fin.last n) q),
    hνsym, hνdiag, hνfin, hσfin, hweak, hhpos, hhzero, ?_⟩
  filter_upwards [hblow] with q hq
  intro R ε hR hε
  filter_upwards [hq R ε hR hε] with l hl
  intro ξ hξ hnorm
  simpa only [Fin.sum_univ_castSucc] using hl ξ hξ hnorm

end Submission
