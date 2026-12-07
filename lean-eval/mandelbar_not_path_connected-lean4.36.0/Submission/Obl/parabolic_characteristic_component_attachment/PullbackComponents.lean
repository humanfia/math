import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_attachment.MovingInverse
import Submission.Obl.parabolic_characteristic_component_attachment.InverseBranches
import Submission.Obl.characteristic_basin_antiquadratic_cover.Uniformization

/-!
# Shrinking of connected pullbacks

On a disk of regular values, the image of the inverse branch through a given
preimage is the entire connected preimage component. Thus inverse-branch
shrinking controls components, with no prior choice of a branch in the result.
-/

open Set Filter Topology Metric Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_characteristic_component_attachment

open parabolic_characteristic_component_properties

/-- A univalent inverse defined on a neighborhood of a closed disk parametrizes
the whole connected pullback component of its open disk. -/
theorem inverse_disk_image_eq_component {F g : ℂ → ℂ} {V : Set ℂ} {a x : ℂ} {r : ℝ}
    (hVo : IsOpen V)
    (hgd : DifferentiableOn ℂ g V) (hgi : InjOn g V)
    (hinv : ∀ w ∈ V, F (g w) = w) (hax : g a = x)
    (hr : 0 < r) (hclosed : closedBall a r ⊆ V) :
    g '' ball a r = connectedComponentIn (F ⁻¹' ball a r) x := by
  have haV : a ∈ V := hclosed (mem_closedBall_self hr.le)
  have hball : ball a r ⊆ V := ball_subset_closedBall.trans hclosed
  have hFx : F x = a := by rw [← hax]; exact hinv a haV
  have hxpre : x ∈ F ⁻¹' ball a r := by simpa only [mem_preimage, hFx] using mem_ball_self hr
  have hxW : x ∈ g '' ball a r := ⟨a, mem_ball_self hr, hax⟩
  have hWsub : g '' ball a r ⊆ F ⁻¹' ball a r := by
    rintro _ ⟨w, hw, rfl⟩
    change F (g w) ∈ ball a r
    rwa [hinv w (hball hw)]
  have hWc : IsPreconnected (g '' ball a r) :=
    (convex_ball a r).isPreconnected.image g (hgd.continuousOn.mono hball)
  obtain ⟨q, hqs, -, hqg, -, -⟩ :=
    characteristic_basin_antiquadratic_cover.analytic_chart_of_injOn hVo hgd hgi
  have hWo : IsOpen (g '' ball a r) := by
    have hqeq : (fun w => q w) = g := funext hqg
    rw [← hqeq]
    exact q.isOpen_image_of_subset_source isOpen_ball (hqs.symm ▸ hball)
  have hrel : closure (g '' ball a r) ∩ (F ⁻¹' ball a r) ⊆ g '' ball a r := by
    intro w hw
    have hgc : IsClosed (g '' closedBall a r) :=
      ((isCompact_closedBall a r).image_of_continuousOn
        (hgd.continuousOn.mono hclosed)).isClosed
    obtain ⟨v, hv, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) hgc hw.1
    have hvball : v ∈ ball a r := by
      have hh : F (g v) ∈ ball a r := hw.2
      rwa [hinv v (hclosed hv)] at hh
    exact mem_image_of_mem g hvball
  apply (hWc.subset_connectedComponentIn hxW hWsub).antisymm
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hWo
    ⟨x, mem_connectedComponentIn hxpre, hxW⟩
  intro w hw
  exact hrel ⟨hw.1, connectedComponentIn_subset _ _ hw.2⟩

/-- Whole pullback components centered at closed-basin points shrink uniformly
when the terminal values remain in a smaller disk of regular values. -/
theorem return_pullback_components_shrink (c z b y : ℂ) {U : Set ℂ} {ρ ε : ℝ}
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) b)
    (hUb : Bornology.IsBounded U) (hρ : 0 < ρ) (hε : 0 < ε)
    (havoid : ∀ m : ℕ, 0 < m → (Tantibar c)^[m] 0 ∉ ball y ρ)
    (hz : z ∉ closedBall y (ρ / 4)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x ∈ closure U,
      (returnMap c)^[n] x ∈ closedBall y (ρ / 4) →
      connectedComponentIn (((returnMap c)^[n]) ⁻¹'
        ball ((returnMap c)^[n] x) (ρ / 4)) x ⊆ ball x ε := by
  have hhalf : closedBall y (ρ / 2) ⊆ ball y ρ := closedBall_subset_ball (by linarith)
  have hquarter : closedBall y (ρ / 4) ⊆ ball y ρ := closedBall_subset_ball (by linarith)
  have hVs : IsSimplyConnected (ball y ρ) := by
    let : ContractibleSpace (ball y ρ) :=
      (convex_ball y ρ).contractibleSpace ⟨y, mem_ball_self hρ⟩
    exact (inferInstance : SimplyConnectedSpace (ball y ρ))
  obtain ⟨N, hN⟩ := return_inverse_diam_shrinking_moving_mark c z b hU hUb isOpen_ball
    (convex_ball y ρ).isPreconnected isBounded_ball
    (isCompact_closedBall y (ρ / 2)) hhalf
    (isCompact_closedBall y (ρ / 4)) hquarter hz hε
  refine ⟨N, fun n hn x hx hxy => ?_⟩
  let a := (returnMap c)^[n] x
  have ha : a ∈ ball y ρ := hquarter hxy
  obtain ⟨g, hgd, hgi, hge, hga⟩ := return_inverse_branch c n isOpen_ball hVs havoid ha rfl
  have hcap : closedBall a (ρ / 4) ⊆ closedBall y (ρ / 2) := by
    intro w hw
    rw [mem_closedBall] at hw hxy ⊢
    have hh := dist_triangle w a y
    change dist a y ≤ ρ / 4 at hxy
    linarith
  have heq := inverse_disk_image_eq_component isOpen_ball
    hgd hgi hge hga (by linarith : 0 < ρ / 4) (hcap.trans hhalf)
  rw [← heq]
  rintro w ⟨v, hv, rfl⟩
  rw [mem_ball, ← hga]
  exact hN n hn g hgd hge ⟨a, hxy, hga.symm ▸ hx⟩ v
    (hcap (ball_subset_closedBall hv)) a
    (closedBall_subset_closedBall (by linarith) hxy)

/-- On a compact set outside the closed critical set, a single disk radius
works for all terminal values and all sufficiently deep pullbacks meeting
the closed basin. -/
theorem uniform_return_pullback_shrinking (c z b : ℂ) {U K P : Set ℂ}
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) b)
    (hUb : Bornology.IsBounded U) (hP : IsClosed P) (hzP : z ∈ P)
    (hcrit : ∀ m : ℕ, 0 < m → (Tantibar c)^[m] 0 ∈ P)
    (hK : IsCompact K) (hKP : Disjoint K P) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x ∈ closure U,
      (returnMap c)^[n] x ∈ K →
      connectedComponentIn (((returnMap c)^[n]) ⁻¹'
        ball ((returnMap c)^[n] x) δ) x ⊆ ball x ε := by
  let Q : Set ℂ → Prop := fun L =>
    ∃ δ > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x ∈ closure U,
      (returnMap c)^[n] x ∈ L →
      connectedComponentIn (((returnMap c)^[n]) ⁻¹'
        ball ((returnMap c)^[n] x) δ) x ⊆ ball x ε
  change Q K
  refine hK.induction_on (p := Q) ?_ ?_ ?_ ?_
  · exact ⟨1, zero_lt_one, 0, fun _ _ _ _ hx => hx.elim⟩
  · intro S T hST hT
    obtain ⟨δ, hδ, N, hN⟩ := hT
    exact ⟨δ, hδ, N, fun n hn x hx hSx => hN n hn x hx (hST hSx)⟩
  · intro S T hS hT
    obtain ⟨δ, hδ, M, hM⟩ := hS
    obtain ⟨η, hη, N, hN⟩ := hT
    refine ⟨min δ η, lt_min hδ hη, max M N, fun n hn x hx hSTx => ?_⟩
    rcases hSTx with hSx | hTx
    · exact (connectedComponentIn_mono x
        (preimage_mono (ball_subset_ball (min_le_left δ η)))).trans
        (hM n ((le_max_left M N).trans hn) x hx hSx)
    · exact (connectedComponentIn_mono x
        (preimage_mono (ball_subset_ball (min_le_right δ η)))).trans
        (hN n ((le_max_right M N).trans hn) x hx hTx)
  · intro a ha
    have haP : a ∉ P := disjoint_left.mp hKP ha
    obtain ⟨ρ, hρ, hρP⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (hP.isOpen_compl.mem_nhds haP)
    have hsmall : closedBall a (ρ / 4) ⊆ closedBall a ρ :=
      closedBall_subset_closedBall (by linarith)
    have havoid : ∀ m : ℕ, 0 < m → (Tantibar c)^[m] 0 ∉ ball a ρ := by
      intro m hm hmb
      exact hρP (ball_subset_closedBall hmb) (hcrit m hm)
    have hzL : z ∉ closedBall a (ρ / 4) := fun hz => hρP (hsmall hz) hzP
    obtain ⟨N, hN⟩ := return_pullback_components_shrink c z b a hU hUb hρ hε havoid hzL
    exact ⟨closedBall a (ρ / 4),
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds a (by linarith)),
      ρ / 4, by linarith, N, hN⟩

end Submission.Obl.parabolic_characteristic_component_attachment
