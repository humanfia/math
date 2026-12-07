/-
Adapted from: here:o204
Original o204 sources and file-level provenance are recorded below.
-/
/- Original provenance: here:o204, session x0706, commit d013eb32;
   original file Submission/Obl/k4_uniform_sampled_isotropic_branches/PotentialGroups.lean. -/
import Mathlib

/-!
Base filling and the inherited joint support bound control the number of
potential-intercept groups. The resulting heavy group is selected with
its original mass; no floor from a preselected small group is assumed.
-/

namespace Submission.Lib.K4OriginalGeometricReference

open Set

noncomputable section

/-- Joint cells met by at most `D` groups pay for all group-cell counts. -/
theorem listed_group_cell_count
    {I J : Type*} [Fintype I] (joint : Finset J) (cells : I → Finset J)
    (lists : J → Finset I) {D : ℝ}
    (hsub : ∀ i, cells i ⊆ joint)
    (hlists : ∀ i j, j ∈ cells i → i ∈ lists j)
    (hD : ∀ j ∈ joint, ((lists j).card : ℝ) ≤ D) :
    (∑ i, ((cells i).card : ℝ)) ≤ D * (joint.card : ℝ) := by
  classical
  have hper (i : I) : ((cells i).card : ℝ) =
      ∑ j ∈ joint, if j ∈ cells i then (1 : ℝ) else 0 := by
    have hfilter : joint.filter (fun j => j ∈ cells i) = cells i := by
      ext j
      exact ⟨fun hj => (Finset.mem_filter.mp hj).2,
        fun hj => Finset.mem_filter.mpr ⟨hsub i hj, hj⟩⟩
    rw [← Finset.sum_filter, hfilter]
    simp
  have hinner (j : J) (hj : j ∈ joint) :
      (∑ i, if j ∈ cells i then (1 : ℝ) else 0) ≤ D := by
    have hfilter : Finset.univ.filter (fun i => j ∈ cells i) ⊆ lists j := by
      intro i hi
      exact hlists i j (Finset.mem_filter.mp hi).2
    calc
      _ = ((Finset.univ.filter (fun i => j ∈ cells i)).card : ℝ) := by
        rw [← Finset.sum_filter]
        simp
      _ ≤ ((lists j).card : ℝ) := by exact_mod_cast Finset.card_le_card hfilter
      _ ≤ D := hD j hj
  calc
    (∑ i, ((cells i).card : ℝ)) = ∑ i, ∑ j ∈ joint,
        if j ∈ cells i then (1 : ℝ) else 0 := Finset.sum_congr rfl (fun i _ => hper i)
    _ = ∑ j ∈ joint, ∑ i, if j ∈ cells i then (1 : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _j ∈ joint, D := Finset.sum_le_sum (fun j hj => hinner j hj)
    _ = _ := by simp [mul_comm]

/-- The mass-free MK base filling and the original joint support estimate
bound the TOTAL number of common potential-intercept groups. -/
theorem potential_group_count_from_base_filling
    {I J : Type*} [Fintype I] (joint : Finset J) (cells : I → Finset J)
    (lists : J → Finset I) {θ K D mesh V : ℝ}
    (hθ : 0 < θ) (hK : 0 ≤ K) (hD0 : 0 ≤ D) (hmesh : 0 < mesh)
    (hsub : ∀ i, cells i ⊆ joint)
    (hlists : ∀ i j, j ∈ cells i → i ∈ lists j)
    (hD : ∀ j ∈ joint, ((lists j).card : ℝ) ≤ D)
    (hfilling : ∀ i, θ ≤ ((cells i).card : ℝ) * K * mesh ^ 3)
    (hjoint : (joint.card : ℝ) * mesh ^ 3 ≤ V) :
    (Fintype.card I : ℝ) ≤ K * D * V / θ := by
  have hcount := listed_group_cell_count joint cells lists hsub hlists hD
  apply (le_div_iff₀ hθ).mpr
  calc
    (Fintype.card I : ℝ) * θ = ∑ _i : I, θ := by simp
    _ ≤ ∑ i, ((cells i).card : ℝ) * K * mesh ^ 3 :=
      Finset.sum_le_sum (fun i _ => hfilling i)
    _ = (∑ i, ((cells i).card : ℝ)) * K * mesh ^ 3 := by
      rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ (D * (joint.card : ℝ)) * K * mesh ^ 3 := by gcongr
    _ = K * D * ((joint.card : ℝ) * mesh ^ 3) := by ring
    _ ≤ K * D * V := mul_le_mul_of_nonneg_left hjoint (mul_nonneg hK hD0)

/-- Positive original mass distributed over these groups produces one
heavy ORIGINAL group at the support exponent. There is no division by a
later surviving-group probability. -/
theorem exists_heavy_potential_group_from_base_filling
    {I J : Type*} [Fintype I] (joint : Finset J) (cells : I → Finset J)
    (lists : J → Finset I) (mass : I → ℝ)
    {θ K D mesh V sourceMass : ℝ}
    (hθ : 0 < θ) (hK : 0 < K) (hD0 : 0 < D) (hmesh : 0 < mesh) (hV : 0 < V)
    (hsource : 0 < sourceMass) (hsourceMass : sourceMass ≤ ∑ i, mass i)
    (hsub : ∀ i, cells i ⊆ joint)
    (hlists : ∀ i j, j ∈ cells i → i ∈ lists j)
    (hD : ∀ j ∈ joint, ((lists j).card : ℝ) ≤ D)
    (hfilling : ∀ i, θ ≤ ((cells i).card : ℝ) * K * mesh ^ 3)
    (hjoint : (joint.card : ℝ) * mesh ^ 3 ≤ V) :
    ∃ i, sourceMass * θ / (K * D * V) ≤ mass i := by
  classical
  have hcard := potential_group_count_from_base_filling joint cells lists hθ hK.le hD0.le
    hmesh hsub hlists hD hfilling hjoint
  have huniv : (Finset.univ : Finset I).Nonempty := by
    by_contra hn
    have hzero : (∑ i, mass i) = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty]
    rw [hzero] at hsourceMass
    linarith
  have hsum : (∑ _i : I, sourceMass * θ / (K * D * V)) ≤ ∑ i, mass i := by
    calc
      _ = (Fintype.card I : ℝ) * (sourceMass * θ / (K * D * V)) := by simp
      _ ≤ (K * D * V / θ) * (sourceMass * θ / (K * D * V)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = sourceMass := by field_simp
      _ ≤ _ := hsourceMass
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le huniv hsum
  exact ⟨i, hi⟩


/-- Null original groups need no filling certificate. Only positive-mass
groups are counted, and deleting the null groups changes no source mass. -/
theorem exists_heavy_positive_potential_group_from_base_filling
    {I J : Type*} [Fintype I] (joint : Finset J) (cells : I → Finset J)
    (lists : J → Finset I) (mass : I → ℝ)
    {θ K D mesh V sourceMass : ℝ}
    (hθ : 0 < θ) (hK : 0 < K) (hD0 : 0 < D) (hmesh : 0 < mesh) (hV : 0 < V)
    (hsource : 0 < sourceMass) (hmass : ∀ i, 0 ≤ mass i)
    (hsourceMass : sourceMass ≤ ∑ i, mass i)
    (hsub : ∀ i, cells i ⊆ joint)
    (hlists : ∀ i j, j ∈ cells i → i ∈ lists j)
    (hD : ∀ j ∈ joint, ((lists j).card : ℝ) ≤ D)
    (hfilling : ∀ i, 0 < mass i → θ ≤ ((cells i).card : ℝ) * K * mesh ^ 3)
    (hjoint : (joint.card : ℝ) * mesh ^ 3 ≤ V) :
    ∃ i, 0 < mass i ∧ sourceMass * θ / (K * D * V) ≤ mass i := by
  classical
  let Positive := {i : I // 0 < mass i}
  let positiveLists (j : J) : Finset Positive :=
    Finset.univ.filter (fun i => i.1 ∈ lists j)
  have hpositiveSum : (∑ i : Positive, mass i.1) = ∑ i, mass i := by
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i => 0 < mass i), mass i := by
        simpa only [Finset.subtype_univ] using
          (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun i => 0 < mass i) mass)
      _ = _ := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        have hn : ¬ 0 < mass i := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
        exact le_antisymm (le_of_not_gt hn) (hmass i)
  have hpositiveD (j : J) (hj : j ∈ joint) : ((positiveLists j).card : ℝ) ≤ D := by
    have hh : (positiveLists j).card ≤ (lists j).card :=
      Finset.card_le_card_of_injOn Subtype.val
        (by intro i hi; exact (Finset.mem_filter.mp hi).2)
        (by intro i _ i' _ hii'; exact Subtype.ext hii')
    exact (by exact_mod_cast hh : ((positiveLists j).card : ℝ) ≤ ((lists j).card : ℝ)).trans (hD j hj)
  obtain ⟨i, hi⟩ := exists_heavy_potential_group_from_base_filling joint
    (fun i : Positive => cells i.1) positiveLists (fun i => mass i.1)
    hθ hK hD0 hmesh hV hsource (by rw [hpositiveSum]; exact hsourceMass)
    (fun i => hsub i.1)
    (fun i j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlists i.1 j hj⟩)
    hpositiveD (fun i => hfilling i.1 i.2) hjoint
  exact ⟨i.1, i.2, hi⟩

end

end Submission.Lib.K4OriginalGeometricReference
