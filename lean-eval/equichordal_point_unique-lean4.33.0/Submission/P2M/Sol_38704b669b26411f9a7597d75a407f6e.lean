import Submission.P2M.Context_ce0ceef0f3b64d779a8a40bbba755ceb
import Submission.Theorems.Thm_Geometry_Equichordal_meromorphicAt_quadratic_pullback_square_root
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_source_fiber_eq_pair
import Submission.Definitions.Def_Geometry_Equichordal_AffineCovering
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
                                                                                     
                                                                              
                                                          
                               
                                       

open Geometry.Equichordal Filter Topology

theorem _root_.P2M_Sol_38704b669b26411f9a7597d75a407f6e.solution (b a : ℂ) (p : ℂ → ℂ × ℂ) (m : ℤ)
    (hp1 : MeromorphicAt (fun z => (p z).1) a)
    (hp2 : MeromorphicAt (fun z => (p z).2) a)
    (hm : meromorphicOrderAt (fun z => affineDiscriminant b (p z)) a =
      (m : WithTop ℤ)) :
    ∃ (r : ℂ → ℂ) (q : ℂ → ℂ × ℂ),
      MeromorphicAt r 0 ∧ meromorphicOrderAt r 0 = (m : WithTop ℤ) ∧
      (∀ z, r (-z) = (-1 : ℂ) ^ m * r z) ∧
      MeromorphicAt (fun z => (q z).1) 0 ∧
      MeromorphicAt (fun z => (q z).2) 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        r z ≠ 0 ∧ r z ^ 2 = affineDiscriminant b (p (a + z ^ 2)) ∧
        q z = (-(p (a + z ^ 2)).1 + ((p (a + z ^ 2)).1 - b) / r z,
          -(p (a + z ^ 2)).2 + (p (a + z ^ 2)).2 / r z) ∧
        q z ≠ -(2 : ℂ) • p (a + z ^ 2) - q z ∧
        ∀ q' : ℂ × ℂ, CartesianAffineRelation b (p (a + z ^ 2)) q' ↔
          q' = q z ∨ q' = -(2 : ℂ) • p (a + z ^ 2) - q z := by
  let f : ℂ → ℂ := fun z => affineDiscriminant b (p z)
  have hf : MeromorphicAt f a :=
    ((hp1.sub (.const b a)).pow 2).add (hp2.pow 2)
  obtain ⟨u, hu, hu0, hueven, hr, horder, hsquare⟩ :=
    meromorphicAt_quadratic_pullback_square_root f a m hf hm
  let r : ℂ → ℂ := fun z => z ^ m * u z
  let P : ℂ → ℂ × ℂ := fun z => p (a + z ^ 2)
  let q : ℂ → ℂ × ℂ := fun z =>
    (-(P z).1 + ((P z).1 - b) / r z, -(P z).2 + (P z).2 / r z)
  have hparam : AnalyticAt ℂ (fun z : ℂ => a + z ^ 2) 0 := by fun_prop
  have hP1 : MeromorphicAt (fun z => (P z).1) 0 :=
    (show MeromorphicAt (fun z => (p z).1) (a + (0 : ℂ) ^ 2) by simpa using hp1).comp_analyticAt
      (g := fun z : ℂ => a + z ^ 2) (x := 0) hparam
  have hP2 : MeromorphicAt (fun z => (P z).2) 0 :=
    (show MeromorphicAt (fun z => (p z).2) (a + (0 : ℂ) ^ 2) by simpa using hp2).comp_analyticAt
      (g := fun z : ℂ => a + z ^ 2) (x := 0) hparam
  have hq1 : MeromorphicAt (fun z => (q z).1) 0 :=
    hP1.neg.add ((hP1.sub (.const b 0)).div hr)
  have hq2 : MeromorphicAt (fun z => (q z).2) 0 := hP2.neg.add (hP2.div hr)
  refine ⟨r, q, hr, horder, ?_, hq1, hq2, ?_⟩
  · intro z
    dsimp [r]
    rw [hueven, show -z = (-1 : ℂ) * z by ring, mul_zpow]
    ring
  · filter_upwards [hu.continuousAt.eventually_ne hu0 |>.filter_mono nhdsWithin_le_nhds,
      hsquare, self_mem_nhdsWithin] with z huz hsz hz
    have hz0 : z ≠ 0 := hz
    have hrz : r z ≠ 0 := mul_ne_zero (zpow_ne_zero m hz0) huz
    have hroot : r z ^ 2 = affineDiscriminant b (P z) := hsz
    have hrel : CartesianAffineRelation b (P z) (q z) := by
      constructor
      · dsimp [q]
        field_simp [hrz]
        dsimp [affineDiscriminant] at hroot
        linear_combination -hroot
      · dsimp [q]
        field_simp [hrz]
        ring
    have hcenter : P z ≠ (b, 0) := by
      intro he
      have : r z ^ 2 = 0 := by simpa [he, affineDiscriminant] using hroot
      exact hrz (sq_eq_zero_iff.mp this)
    obtain ⟨hne, hfiber⟩ := cartesian_affine_source_fiber_eq_pair b (P z) (q z) hrel hcenter
    exact ⟨hrz, hroot, rfl, hne, hfiber⟩

