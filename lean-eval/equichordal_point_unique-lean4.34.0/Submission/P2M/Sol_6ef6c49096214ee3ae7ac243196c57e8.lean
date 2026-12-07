import Submission.P2M.Context_535b6ff818974d488c7df97624e13bb3
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_history_analyticAt_affine
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_continuous_lift_analyticAt
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Mathlib.Topology.OpenPartialHomeomorph.Basic
                                                                                       
                                                                                    
                                                                          
                                                   

open Geometry.Equichordal Set Topology Filter

theorem _root_.P2M_Sol_6ef6c49096214ee3ae7ac243196c57e8.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b : ℂ) (H : ℕ → E → CP2) (x : E) (p : ℕ → ℂ × ℂ)
    (hH : ∀ k, ContinuousAt (H k) x)
    (hp : ∀ k, H k x = affineToCP2 (p k))
    (hsource : ∀ k, affineDiscriminant b (p k) ≠ 0)
    (hrel : ∀ k, ∀ᶠ y in 𝓝 x, CartesianProjectiveRelation b (H k y) (H (k + 1) y))
    (n : ℕ) (q : E → ℂ × ℂ) (hq : AnalyticAt ℂ q x)
    (hterminal : ∀ᶠ y in 𝓝 x, H n y = affineToCP2 (q y))
    (htarget : ∀ i : Fin n, affineDiscriminant (-b) (p i.succ.val) ≠ 0) :
    ∃ P : ℕ → E → ℂ × ℂ,
      (∀ k, AnalyticAt ℂ (P k) x) ∧ (∀ k, P k x = p k) ∧
      ∀ k, ∀ᶠ y in 𝓝 x, affineToCP2 (P k y) = H k y := by
  obtain ⟨F, hFa, -, hFe⟩ := cartesian_projective_history_analyticAt_affine b n (fun i => H i.val) x
    (fun i => p i.val) q (fun i => hH i.val) (fun i => hp i.val) htarget hq
    hterminal (eventually_all.mpr fun i => hrel i.val)
  obtain ⟨he, -, hchar⟩ := cartesian_projective_affine_chart b
  let e := he.toOpenPartialHomeomorph affineToCP2
  let P : ℕ → E → ℂ × ℂ := fun k y => e.symm (H k y)
  have hm (k) : H k x ∈ e.target := by
    simpa only [e, IsOpenEmbedding.toOpenPartialHomeomorph_target] using
      (show H k x ∈ range affineToCP2 from ⟨p k, (hp k).symm⟩)
  have hPc (k) : ContinuousAt (P k) x :=
    (e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds (hm k))).comp (hH k)
  have hP0 (k) : P k x = p k := by
    dsimp [P]
    rw [hp]
    exact he.toOpenPartialHomeomorph_left_inv
  have hPe (k) : ∀ᶠ y in 𝓝 x, affineToCP2 (P k y) = H k y := by
    filter_upwards [(hH k).eventually (e.open_target.mem_nhds (hm k))] with y hy
    exact e.right_inv hy
  have hPa (k) : AnalyticAt ℂ (P k) x := by
    induction k with
    | zero =>
        apply (hFa 0).congr
        filter_upwards [hFe, hPe 0] with y hfy hpy
        exact he.injective ((hfy 0).trans hpy.symm)
    | succ k ih =>
        apply cartesian_affine_continuous_lift_analyticAt b (P k) (P (k + 1))
          x ih (hPc _) _ (by simpa only [hP0] using hsource k)
        filter_upwards [hPe k, hPe (k + 1), hrel k] with y hy hsy hrel_y
        exact (hchar _ _).mp (by rwa [hy, hsy])
  exact ⟨P, hPa, hP0, hPe⟩

