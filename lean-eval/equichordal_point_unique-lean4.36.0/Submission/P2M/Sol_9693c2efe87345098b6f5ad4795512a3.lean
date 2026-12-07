import Submission.P2M.Context_9774085d32c54a3aaa620def1acda7e8
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_local_power_normal_form
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
                                                                           
                                                           

open Geometry.Equichordal Set Filter Topology

theorem _root_.P2M_Sol_9693c2efe87345098b6f5ad4795512a3.solution (f g : ℂ → ℂ) (x y : ℂ)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g y) (hxy : f x = g y)
    (hfn : ¬ ∀ᶠ z in 𝓝 x, f z = f x) (hgn : ¬ ∀ᶠ z in 𝓝 y, g z = g y)
    (U V : Set ℂ) (hU : U ∈ 𝓝 x) (hV : V ∈ 𝓝 y) :
    ∃ (m n : ℕ) (c₁ c₂ : OpenPartialHomeomorph ℂ ℂ),
      0 < m ∧ 0 < n ∧
      analyticOrderAt (fun z => f z - f x) x = (m : ℕ∞) ∧
      analyticOrderAt (fun z => g z - g y) y = (n : ℕ∞) ∧
      x ∈ c₁.source ∧ c₁.source ⊆ U ∧ c₁ x = 0 ∧
      y ∈ c₂.source ∧ c₂.source ⊆ V ∧ c₂ y = 0 ∧
      AnalyticOnNhd ℂ c₁ c₁.source ∧ AnalyticOnNhd ℂ c₁.symm c₁.target ∧
      AnalyticOnNhd ℂ c₂ c₂.source ∧ AnalyticOnNhd ℂ c₂.symm c₂.target ∧
      (∀ z ∈ c₁.source, f z = f x + c₁ z ^ m) ∧
      (∀ z ∈ c₂.source, g z = g y + c₂ z ^ n) ∧
      (∀ z ∈ c₁.source, ∀ w ∈ c₂.source,
        f z = g w ↔ c₁ z ^ m = c₂ w ^ n) ∧
      ∃ e : {p : ℂ × ℂ | p.1 ∈ c₁.source ∧ p.2 ∈ c₂.source ∧ f p.1 = g p.2} ≃ₜ
          {p : ℂ × ℂ | p.1 ∈ c₁.target ∧ p.2 ∈ c₂.target ∧ p.1 ^ m = p.2 ^ n},
        (∀ p, (e p).val = (c₁ p.val.1, c₂ p.val.2)) ∧
        ∀ p, (e.symm p).val = (c₁.symm p.val.1, c₂.symm p.val.2) := by
  obtain ⟨m, hm, hom, c₁, hx, hc₁U, hc₁0, ha₁, hai₁, hmodel₁⟩ :=
    analyticAt_local_power_normal_form f x hf hfn U hU
  obtain ⟨n, hn, hon, c₂, hy, hc₂V, hc₂0, ha₂, hai₂, hmodel₂⟩ :=
    analyticAt_local_power_normal_form g y hg hgn V hV
  have heq : ∀ z ∈ c₁.source, ∀ w ∈ c₂.source,
      f z = g w ↔ c₁ z ^ m = c₂ w ^ n := by
    intro z hz w hw
    rw [hmodel₁ z hz, hmodel₂ w hw, hxy, add_right_inj]
  let S : Set (ℂ × ℂ) :=
    {p | p.1 ∈ c₁.source ∧ p.2 ∈ c₂.source ∧ f p.1 = g p.2}
  let T : Set (ℂ × ℂ) :=
    {p | p.1 ∈ c₁.target ∧ p.2 ∈ c₂.target ∧ p.1 ^ m = p.2 ^ n}
  let c := c₁.prod c₂
  have hS : S ⊆ c.source := fun p hp => ⟨hp.1, hp.2.1⟩
  have himage : c '' S = T := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨c₁.map_source hq.1, c₂.map_source hq.2.1,
        (heq q.1 hq.1 q.2 hq.2.1).mp hq.2.2⟩
    · intro hp
      refine ⟨c.symm p, ?_, c.right_inv ⟨hp.1, hp.2.1⟩⟩
      refine ⟨c₁.map_target hp.1, c₂.map_target hp.2.1, ?_⟩
      apply (heq _ (c₁.map_target hp.1) _ (c₂.map_target hp.2.1)).mpr
      simpa only [c₁.right_inv hp.1, c₂.right_inv hp.2.1] using hp.2.2
  exact ⟨m, n, c₁, c₂, hm, hn, hom, hon, hx, hc₁U, hc₁0, hy, hc₂V, hc₂0,
    ha₁, hai₁, ha₂, hai₂, hmodel₁, hmodel₂, heq,
    c.homeomorphOfImageSubsetSource hS himage, fun _ => rfl, fun _ => rfl⟩

