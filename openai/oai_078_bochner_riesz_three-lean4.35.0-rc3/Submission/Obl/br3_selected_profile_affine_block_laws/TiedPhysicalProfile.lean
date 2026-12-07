/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/TiedPhysicalProfile.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/TiedPhysicalProfile.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedProfileLimits

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Set Finset

def tiedClocks : Fin 3 → ℝ := ![0, 1, 2]
def tiedFaces : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2)}
def tiedCoordinateCapacity : Fin 4 → ℝ := ![1, 2, 1, 2]
def tiedDepthIndex : Fin 5 → Fin 4 := ![0, 1, 1, 2, 3]
def tiedSingleIndex : Fin 4 → Fin 5 := ![0, 1, 3, 4]

noncomputable def groupedDepth (z : Fin 4 → ℝ) : Fin 5 → ℝ := fun j => z (tiedDepthIndex j)
noncomputable def groupedProfile (g : (Fin 5 → ℝ) → ℝ) : (Fin 4 → ℝ) → ℝ := fun z => g (groupedDepth z)

def tiedProfileCone : Set (Fin 4 → ℝ) :=
  {z | ∀ j k : Fin 3, (j, k) ∈ tiedFaces →
    z k.castSucc - z j.castSucc ≤ (tiedClocks k - tiedClocks j) * z (Fin.last 3)}

def tiedProfileDomain : Set (Fin 4 → ℝ) :=
  {z | z ∈ tiedProfileCone ∧ z (Fin.last 3) ∈ Ioo (0 : ℝ) 1}

theorem tiedClocks_strictMono : StrictMono tiedClocks := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [tiedClocks] at *

theorem tiedFaces_order : ∀ e ∈ tiedFaces, e.1 < e.2 := by
  intro e he
  simp only [tiedFaces, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> decide

theorem tiedProfileDomain_iff (z : Fin 4 → ℝ) : z ∈ tiedProfileDomain ↔
    0 < z 3 ∧ z 3 < 1 ∧ z 1 - z 0 ≤ z 3 ∧ z 2 - z 1 ≤ z 3 := by
  constructor
  · intro hz
    have h01 := hz.1 0 1 (by norm_num [tiedFaces])
    have h12 := hz.1 1 2 (by norm_num [tiedFaces])
    norm_num [tiedClocks] at h01 h12
    exact ⟨hz.2.1, hz.2.2, by linarith only [h01], by linarith only [h12]⟩
  · rintro ⟨hv0, hv1, h01, h12⟩
    refine ⟨?_, hv0, hv1⟩
    intro j k hjk
    simp only [tiedFaces, Finset.mem_insert, Finset.mem_singleton] at hjk
    rcases hjk with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      norm_num [tiedClocks]
      linarith only [h01]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      norm_num [tiedClocks]
      linarith only [h12]

theorem groupedDepth_lipschitz : LipschitzWith 1 groupedDepth := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [NNReal.coe_one, one_mul]
  exact (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist z w (tiedDepthIndex j)

theorem groupedProfile_lipschitz {K : NNReal} {g : (Fin 5 → ℝ) → ℝ}
    (hg : LipschitzWith K g) : LipschitzWith K (groupedProfile g) := by
  change LipschitzWith K (fun z => g (groupedDepth z))
  simpa only [mul_one, Function.comp_def] using hg.comp groupedDepth_lipschitz

theorem groupedDepth_mem_domain {z : Fin 4 → ℝ} (hz : z ∈ tiedProfileDomain) :
    groupedDepth z ∈ matchedProfileDomain 1 := by
  obtain ⟨hv0, hv1, h01, h12⟩ := (tiedProfileDomain_iff z).mp hz
  change 0 ≤ z 3 ∧ z 1 - z 0 ≤ z 3 ∧ z 1 - z 0 ≤ 1 * z 3 ∧
    z 2 - z 1 ≤ z 3 ∧ z 2 - z 1 ≤ 1 * z 3
  exact ⟨hv0.le, h01, by simpa only [one_mul] using h01, h12, by simpa only [one_mul] using h12⟩

theorem groupedDepth_add_single (z : Fin 4 → ℝ) (j : Fin 4) (t : ℝ) (hj : j ≠ 1) :
    groupedDepth (z + t • Pi.single j 1) = groupedDepth z + t • Pi.single (tiedSingleIndex j) 1 := by
  ext k
  fin_cases j <;> fin_cases k <;> simp_all [groupedDepth, tiedDepthIndex, tiedSingleIndex, Pi.single_apply]

theorem groupedDepth_add_middle (z : Fin 4 → ℝ) (t : ℝ) :
    groupedDepth (z + t • Pi.single (1 : Fin 4) 1) =
      groupedDepth z + t • Pi.single (1 : Fin 5) 1 + t • Pi.single (2 : Fin 5) 1 := by
  ext k
  fin_cases k <;> simp [groupedDepth, tiedDepthIndex, Pi.single_apply]

theorem tiedSingleIndex_injective : Function.Injective tiedSingleIndex := by decide

theorem tiedSingleIndex_ne_middle {j : Fin 4} (hj : j ≠ 1) :
    tiedSingleIndex j ≠ 1 ∧ tiedSingleIndex j ≠ 2 := by
  fin_cases j <;> simp_all [tiedSingleIndex]

theorem grouped_middle_stage_mem {z : Fin 4 → ℝ} {t : ℝ} (hz : z ∈ tiedProfileDomain)
    (ht : 0 ≤ t) (hzt : z + t • Pi.single (1 : Fin 4) 1 ∈ tiedProfileDomain) :
    groupedDepth z + t • Pi.single (1 : Fin 5) 1 ∈ matchedProfileDomain 1 := by
  obtain ⟨hv0, hv1, h01, h12⟩ := (tiedProfileDomain_iff z).mp hz
  have h01' := ((tiedProfileDomain_iff _).mp hzt).2.2.1
  let u : Fin 5 → ℝ := groupedDepth z + t • Pi.single (1 : Fin 5) 1
  change 0 ≤ u 4 ∧
    u 1 - u 0 ≤
      u 4 ∧
    u 2 - u 0 ≤
      1 * u 4 ∧
    u 3 - u 2 ≤
      u 4 ∧
    u 3 - u 1 ≤
      1 * u 4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [u, groupedDepth, tiedDepthIndex, Pi.single_apply] at h01' ⊢
    linarith only [hv0, h01, h12, h01', ht]

theorem groupedProfile_coordinate {g : (Fin 5 → ℝ) → ℝ} (hg : MatchedProfileBounds 1 g)
    (z : Fin 4 → ℝ) (j : Fin 4) (t : ℝ) (hz : z ∈ tiedProfileDomain) (ht : 0 ≤ t)
    (hzt : z + t • Pi.single j 1 ∈ tiedProfileDomain) :
    0 ≤ groupedProfile g (z + t • Pi.single j 1) - groupedProfile g z ∧
      groupedProfile g (z + t • Pi.single j 1) - groupedProfile g z ≤ tiedCoordinateCapacity j * t := by
  by_cases hj : j = 1
  · subst j
    have hmid := grouped_middle_stage_mem hz ht hzt
    have hfull := groupedDepth_mem_domain hzt
    rw [groupedDepth_add_middle] at hfull
    have h1 := hg.coordinate (groupedDepth z) 1 t (groupedDepth_mem_domain hz) ht hmid
    have h2 := hg.coordinate (groupedDepth z + t • Pi.single (1 : Fin 5) 1) 2 t hmid ht hfull
    norm_num [matchedCoordinateCapacity, Fin.snoc] at h1 h2
    change 0 ≤ g (groupedDepth (z + t • Pi.single (1 : Fin 4) 1)) - g (groupedDepth z) ∧
      g (groupedDepth (z + t • Pi.single (1 : Fin 4) 1)) - g (groupedDepth z) ≤ 2 * t
    rw [groupedDepth_add_middle]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  · have hfull := groupedDepth_mem_domain hzt
    rw [groupedDepth_add_single z j t hj] at hfull
    have hh := hg.coordinate (groupedDepth z) (tiedSingleIndex j) t (groupedDepth_mem_domain hz) ht hfull
    have hcap : matchedCoordinateCapacity 1 (tiedSingleIndex j) = tiedCoordinateCapacity j := by
      fin_cases j <;> norm_num [tiedSingleIndex, tiedCoordinateCapacity, matchedCoordinateCapacity, Fin.snoc] at *
    rw [← groupedDepth_add_single z j t hj, hcap] at hh
    exact hh

/-- Splitting the joint middle increment into its two physical
coordinates preserves the mixed sign through an admissible middle stage. -/
theorem groupedProfile_middle_mixed {g : (Fin 5 → ℝ) → ℝ} (hg : MatchedProfileBounds 1 g)
    (z : Fin 4 → ℝ) (k : Fin 4) (t s : ℝ) (hk : k ≠ 1) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hz : z ∈ tiedProfileDomain) (hzt : z + t • Pi.single (1 : Fin 4) 1 ∈ tiedProfileDomain)
    (hzs : z + s • Pi.single k 1 ∈ tiedProfileDomain)
    (hzts : z + t • Pi.single (1 : Fin 4) 1 + s • Pi.single k 1 ∈ tiedProfileDomain) :
    groupedProfile g (z + t • Pi.single (1 : Fin 4) 1 + s • Pi.single k 1) -
      groupedProfile g (z + t • Pi.single (1 : Fin 4) 1) -
      groupedProfile g (z + s • Pi.single k 1) + groupedProfile g z ≤ 0 := by
  have hmid := grouped_middle_stage_mem hz ht hzt
  have hfull := groupedDepth_mem_domain hzt
  rw [groupedDepth_add_middle] at hfull
  have hzs' := groupedDepth_mem_domain hzs
  rw [groupedDepth_add_single z k s hk] at hzs'
  have hzts' := groupedDepth_mem_domain hzts
  rw [groupedDepth_add_single _ k s hk, groupedDepth_add_middle] at hzts'
  have hswap : z + s • Pi.single k 1 + t • Pi.single (1 : Fin 4) 1 ∈ tiedProfileDomain := by
    convert hzts using 1 <;> abel
  have hmv := grouped_middle_stage_mem hzs ht hswap
  rw [groupedDepth_add_single z k s hk] at hmv
  have hmidv : groupedDepth z + t • Pi.single (1 : Fin 5) 1 + s • Pi.single (tiedSingleIndex k) 1 ∈
      matchedProfileDomain 1 := by
    convert hmv using 1 <;> abel
  have hne := tiedSingleIndex_ne_middle hk
  have hA := hg.mixed (groupedDepth z) 1 (tiedSingleIndex k) t s hne.1.symm ht hs
    (groupedDepth_mem_domain hz) hmid hzs' hmidv
  have hB := hg.mixed (groupedDepth z + t • Pi.single (1 : Fin 5) 1) 2 (tiedSingleIndex k)
    t s hne.2.symm ht hs hmid hfull hmidv hzts'
  unfold groupedProfile
  rw [groupedDepth_add_single _ k s hk, groupedDepth_add_middle, groupedDepth_add_single z k s hk]
  linarith only [hA, hB]

theorem groupedProfile_mixed {g : (Fin 5 → ℝ) → ℝ} (hg : MatchedProfileBounds 1 g)
    (z : Fin 4 → ℝ) (j k : Fin 4) (t s : ℝ) (hjk : j ≠ k) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hz : z ∈ tiedProfileDomain) (hzt : z + t • Pi.single j 1 ∈ tiedProfileDomain)
    (hzs : z + s • Pi.single k 1 ∈ tiedProfileDomain)
    (hzts : z + t • Pi.single j 1 + s • Pi.single k 1 ∈ tiedProfileDomain) :
    groupedProfile g (z + t • Pi.single j 1 + s • Pi.single k 1) -
      groupedProfile g (z + t • Pi.single j 1) -
      groupedProfile g (z + s • Pi.single k 1) + groupedProfile g z ≤ 0 := by
  by_cases hj : j = 1
  · subst j
    exact groupedProfile_middle_mixed hg z k t s hjk.symm ht hs hz hzt hzs hzts
  by_cases hk : k = 1
  · subst k
    have hswap : z + s • Pi.single (1 : Fin 4) 1 + t • Pi.single j 1 ∈ tiedProfileDomain := by
      convert hzts using 1 <;> abel
    have hh := groupedProfile_middle_mixed hg z j s t hj hs ht hz hzs hzt hswap
    have heq : z + t • Pi.single j 1 + s • Pi.single (1 : Fin 4) 1 =
        z + s • Pi.single (1 : Fin 4) 1 + t • Pi.single j 1 := by abel
    rw [heq]
    linarith only [hh]
  · have hzt' := groupedDepth_mem_domain hzt
    have hzs' := groupedDepth_mem_domain hzs
    have hzts' := groupedDepth_mem_domain hzts
    rw [groupedDepth_add_single z j t hj] at hzt'
    rw [groupedDepth_add_single z k s hk] at hzs'
    rw [groupedDepth_add_single _ k s hk, groupedDepth_add_single z j t hj] at hzts'
    have hh := hg.mixed (groupedDepth z) (tiedSingleIndex j) (tiedSingleIndex k) t s
      (fun h => hjk (tiedSingleIndex_injective h)) ht hs (groupedDepth_mem_domain hz) hzt' hzs' hzts'
    unfold groupedProfile
    rw [groupedDepth_add_single _ k s hk, groupedDepth_add_single z j t hj, groupedDepth_add_single z k s hk]
    exact hh

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
