import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_boundary_conjugacy_germs.JordanApproach

namespace Submission.Obl.jordan_biholomorph_uniform_continuity

open Set Function Filter Topology Metric
open Submission.Obl.parabolic_boundary_conjugacy_germs

/-- Janiszewski's theorem in path form: inside a bounded open set whose frontier lies in
`S ∪ T`, two closed sets with preconnected intersection, neither of which separates `p` from
`q`, do not separate them together. -/
lemma joinedIn_compl_union {S T V : Set ℂ} (hS : IsClosed S) (hT : IsClosed T)
    (hST : IsPreconnected (S ∩ T)) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hfr : frontier V ⊆ S ∪ T) {p q : ℂ} (hpV : p ∈ V)
    (hpS : JoinedIn Sᶜ p q) (hpT : JoinedIn Tᶜ p q) : JoinedIn (S ∪ T)ᶜ p q := by
  by_contra hne
  set O := (S ∪ T)ᶜ with hOdef
  have hO : IsOpen O := (hS.union hT).isOpen_compl
  have hpO : p ∈ O := by
    simp only [O, mem_compl_iff, mem_union, not_or]
    exact ⟨hpS.mem.1, hpT.mem.1⟩
  have hqO : q ∈ O := by
    simp only [O, mem_compl_iff, mem_union, not_or]
    exact ⟨hpS.mem.2, hpT.mem.2⟩
  set D := connectedComponentIn O p with hDdef
  have hDo : IsOpen D := hO.connectedComponentIn
  have hpD : p ∈ D := mem_connectedComponentIn hpO
  have hDO : D ⊆ O := connectedComponentIn_subset _ _
  have hDV : D ⊆ V := by
    apply preconnected_subset_of_avoids_frontier hV isPreconnected_connectedComponentIn _
      ⟨p, hpD, hpV⟩
    rw [disjoint_left]
    intro w hwD hwfr
    exact hDO hwD (hfr hwfr)
  have hqD : q ∉ closure D := by
    intro hq
    have hqD' : q ∈ D := closure_component_inter_subset hO p ⟨hq, hqO⟩
    apply hne
    have hDpc : IsPathConnected D :=
      (hDo.isConnected_iff_isPathConnected).mp ⟨⟨p, hpD⟩, isPreconnected_connectedComponentIn⟩
    exact (hDpc.joinedIn p hpD q hqD').mono hDO
  exact no_separation_of_connected_overlap hS hT hST hpS.symm hpT.symm hDo (hVb.subset hDV)
    hpD hqD (by simpa only [O, compl_compl] using frontier_component_subset hO p)

/-- Janiszewski's theorem for finitely many closed sets that pairwise meet only inside a
common preconnected set containing the frontier of a bounded open set around `p`. -/
lemma joinedIn_compl_biUnion {ι : Type*} (s : Finset ι) {S : ι → Set ℂ} {G V : Set ℂ}
    (hS : ∀ i, IsClosed (S i)) (hG : IsPreconnected G) (hGS : ∀ i, G ⊆ S i)
    (hinter : ∀ i j, i ≠ j → S i ∩ S j ⊆ G)
    (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hfr : frontier V ⊆ G)
    {p q : ℂ} (hpV : p ∈ V) (h : ∀ i ∈ s, JoinedIn (S i)ᶜ p q) :
    JoinedIn (⋃ i ∈ s, S i)ᶜ p q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, compl_empty]
    exact joinedIn_univ.mpr (PathConnectedSpace.joined p q)
  | insert j s hj ih =>
    rw [Finset.set_biUnion_insert]
    refine joinedIn_compl_union (hS j) (isClosed_biUnion_finset fun i _ => hS i) ?_ hV hVb
      (hfr.trans ((hGS j).trans subset_union_left)) hpV
      (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simp [isPreconnected_empty]
    · have heq : S j ∩ ⋃ i ∈ s, S i = G := by
        apply subset_antisymm
        · rintro z ⟨hzj, hz⟩
          obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
          exact hinter j i (fun hji => hj (hji ▸ hi)) ⟨hzj, hzi⟩
        · intro z hz
          exact ⟨hGS j hz, mem_iUnion₂.mpr ⟨i₀, hi₀, hGS i₀ hz⟩⟩
      rw [heq]
      exact hG

/-- The complement of a closed disc in `ℂ` is path connected. -/
lemma isPathConnected_compl_closedBall (c : ℂ) (R : ℝ) : IsPathConnected (closedBall c R)ᶜ := by
  rcases lt_or_ge R 0 with hR | hR
  · rw [closedBall_eq_empty.mpr hR, compl_empty]
    exact isPathConnected_univ
  have hconv : Convex ℝ (Ioi R ×ˢ (univ : Set ℝ)) := (convex_Ioi R).prod convex_univ
  have hne : (Ioi R ×ˢ (univ : Set ℝ)).Nonempty := ⟨(R + 1, 0), by simp, trivial⟩
  have hcont : Continuous fun p : ℝ × ℝ => c + (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) := by
    fun_prop
  have hpc := (hconv.isPathConnected hne).image hcont
  convert hpc using 1
  ext z
  constructor
  · intro hz
    have hz' : R < ‖z - c‖ := by
      simpa only [mem_compl_iff, mem_closedBall, not_le, dist_eq_norm] using hz
    refine ⟨(‖z - c‖, Complex.arg (z - c)), ⟨hz', trivial⟩, ?_⟩
    simp only
    rw [Complex.norm_mul_exp_arg_mul_I]
    ring
  · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
    have ht' : R < t := ht
    simp only [mem_compl_iff, mem_closedBall, not_le, dist_eq_norm, add_sub_cancel_left,
      norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith)]
    exact ht'

/-- Two points outside a closed disc are joined outside it. -/
lemma joinedIn_compl_closedBall {c p q : ℂ} {R : ℝ} (hp : p ∉ closedBall c R)
    (hq : q ∉ closedBall c R) : JoinedIn (closedBall c R)ᶜ p q :=
  (isPathConnected_compl_closedBall c R).joinedIn p hp q hq

end Submission.Obl.jordan_biholomorph_uniform_continuity
