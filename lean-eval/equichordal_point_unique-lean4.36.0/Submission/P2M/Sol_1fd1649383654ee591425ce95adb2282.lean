import Submission.P2M.Context_c5ad9887776149c8825b17b4be52b5e0
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Data.Set.Card
                                              
                                                
                                                   
                            

open Metric Set

set_option autoImplicit false

theorem _root_.P2M_Sol_1fd1649383654ee591425ce95adb2282.solution {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M → N) (c : OpenPartialHomeomorph M ℂ)
    (q : OpenPartialHomeomorph N ℂ) (b : ℂ) (n : ℕ) (hn : 0 < n)
    (r : ℝ) (hr : 0 < r) (hrc : ball (0 : ℂ) r ⊆ c.target)
    (hmap : MapsTo f c.source q.source)
    (hmodel : ∀ x ∈ c.source, q (f x) = b + c x ^ n)
    (y : N) (hy : y ∈ q.source) (hne : q y - b ≠ 0)
    (hsmall : ‖q y - b‖ < r ^ n) :
    ((c.symm '' ball (0 : ℂ) r) ∩ f ⁻¹' {y}).Finite ∧
      ((c.symm '' ball (0 : ℂ) r) ∩ f ⁻¹' {y}).ncard = n := by
  classical
  let roots : Finset ℂ := Polynomial.nthRootsFinset n (q y - b)
  have hcard : roots.card = n := by
    have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
    dsimp only [roots]
    rw [Polynomial.nthRootsFinset_def]
    rw [Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup hne)]
    rw [hζ.card_nthRoots, if_pos (IsAlgClosed.exists_pow_nat_eq (q y - b) hn)]
  have hpow : ∀ z ∈ roots, z ^ n = q y - b := fun z hz =>
    (Polynomial.mem_nthRootsFinset hn _).mp hz
  have hrootDisk : ∀ z ∈ roots, z ∈ ball (0 : ℂ) r := by
    intro z hz
    rw [mem_ball, dist_zero_right]
    have hp : ‖z‖ ^ n < r ^ n := by rwa [← norm_pow, hpow z hz]
    by_contra hnot
    exact hp.not_ge (pow_le_pow_left₀ hr.le (le_of_not_gt hnot) n)
  have heq : ((c.symm '' ball (0 : ℂ) r) ∩ f ⁻¹' {y}) =
      c.symm '' (roots : Set ℂ) := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hfy⟩
      refine ⟨z, ?_, rfl⟩
      apply (Polynomial.mem_nthRootsFinset hn _).mpr
      have h := hmodel (c.symm z) (c.map_target (hrc hz))
      rw [c.right_inv (hrc hz)] at h
      change f (c.symm z) = y at hfy
      rw [hfy] at h
      exact eq_sub_of_add_eq' h.symm
    · rintro ⟨z, hz, rfl⟩
      have hzt := hrc (hrootDisk z hz)
      refine ⟨⟨z, hrootDisk z hz, rfl⟩, ?_⟩
      apply q.injOn (hmap (c.map_target hzt)) hy
      rw [hmodel (c.symm z) (c.map_target hzt), c.right_inv hzt, hpow z hz]
      exact add_sub_cancel _ _
  have hinj : InjOn c.symm (roots : Set ℂ) :=
    c.symm.injOn.mono (fun z hz => hrc (hrootDisk z hz))
  rw [heq]
  exact ⟨roots.finite_toSet.image c.symm, by rw [hinj.ncard_image, ncard_coe_finset, hcard]⟩

