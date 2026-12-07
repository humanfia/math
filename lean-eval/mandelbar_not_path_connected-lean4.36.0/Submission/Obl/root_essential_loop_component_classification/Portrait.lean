import Submission.Port.RealIrreducible
import Submission.Obl.root_essential_loop_component_classification.Sectors
import Submission.Obl.root_essential_loop_component_classification.Portrait_Dyn
import Submission.Obl.parabolic_characteristic_component_properties
import Submission.Obl.normalized_fatou_coordinates_five

/-!
# At most two accesses: the orbit portrait at the characteristic parabolic point

Let `A ⊆ ZMod 1023` be a nonempty set of angles, invariant under `u ↦ -32 u`, whose rays all
land at `z`. Then `A` has at most two elements, and if two, they are not both `-32`-fixed.

Put `z_j = f^[j] z` and `lev A j = (-2)^j • A`: the rays of `lev A j` land at `z_j`
(`rayLands_tantibar`). The `z_j` (`j < 5`) are distinct and none is `0`. Sectors at `z_j`
are given by `secInd` on consecutive angles of `lev A j` (`sum_secInd`: exactly one sector
contains a given point off the star).

Inputs for `portrait_combinatorics`:
* (semicircle) `x j` := start of the arc whose sector contains `0` (note `0 ∈ Kset c` is off
  every ray, and `0 ≠ z_j`). If that arc were short, `secInd_tantibar_short` at `w = 0`
  would give the value `2` at `f 0 = c`; if of length exactly `1/2`, `secInd_half` gives
  `2 = 1`. So `gap ≥ 512` (lengths are multiples of `1/1023`).
* (nesting) for `1 ≤ j < 5`: let `U` be the immediate basin from o027
  (`c ∈ U`, `U` open connected, `z ∈ frontier U`; `U ⊆ interior (Kset c)`). `U ∪ {z}` and the
  whole star at `z` (rays of `A` with their landing point, `isPreconnected_rayCl`) form a
  connected set avoiding the star at `z_j`, so (`secInd_eventuallyEq` ⇒ constancy on
  preconnected sets) every angle of `A` lies in the arc `I_c` whose sector contains `c`.
  `I_c` is the image `CV j` of the long arc at level `j-1`: otherwise `I_c` is the image of a
  short arc `S` and `secInd_tantibar_short` at `w = 0` gives value `0` at `c`.
* (`he`) the arcs `W_j` at `z_j` whose sectors contain `U_j = f^[j] '' U` satisfy
  `W_(j+1) = f_* W_j`: if `W_j` is short use `secInd_tantibar_short` at points of `U_j`;
  if `W_j` is the long arc, use `secInd_tantibar_long` at a point `w ∈ U_j` near `z_j`:
  `-w` is near `-z_j`, which lies in the long-arc sector (the rays at `lev A j + 1/2` land
  at `-z_j`, `rayLands_neg`, and their angles lie in the long arc). Since `W_0` contains `c`
  it is `CV 0`, and `g U ∩ U ≠ ∅` (o012's attracting domain is `g`-invariant, lies in `U`
  and contains `f^[10 n] c`) gives `W_5 = W_0`, i.e. `f_*^[5] (CV 0) = CV 0`, which is `he`.

Formal organisation: `Portrait_Sec.lean` packages the sectors of a star
(`portrait_sec`, `portrait_offStar`, constancy, values on rays, and `portrait_sec_image`:
`sec' (-2 * next s) (f w) = sec s w + sec s (-w) - [s long]`, from `arc_image` and
`secInd_tantibar_short/long` up to integer shifts of the angles). `Portrait_Dyn.lean` proves
the one-level steps (`portrait_long`, `portrait_sec_image_zero` — the image of the long arc
contains `c` since `sec' = 1 + 1 - 1` at `f 0` —, `portrait_chain_step`,
`portrait_inOpenArc_of_sec`) and extracts the basin `U` from o027/o012 (`portrait_basin`).
-/

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace Submission.Obl.root_essential_loop_component_classification

open LeanEval.ComplexAnalysis

variable {c z : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

theorem portrait_lev_zero (A : Finset (ZMod 1023)) : lev A 0 = A := by
  unfold lev
  simp

theorem portrait_lev_five {A : Finset (ZMod 1023)} (hA32 : A.image (fun u => -32 * u) = A) :
    lev A 5 = A := by
  have h : (fun u : ZMod 1023 => (-2 : ZMod 1023) ^ 5 * u) = fun u => -32 * u := by
    funext u
    norm_num
  unfold lev
  rw [h, hA32]

/-- The rays of `lev A j` land at `f^[j] z`. -/
theorem portrait_lands_lev (hB : BoettcherHyp c b) {A : Finset (ZMod 1023)}
    (hland : ∀ m ∈ A, RayLands b ((m.val : ℝ) / 1023) z) (j : ℕ) :
    portrait_lands b (lev A j) ((Tantibar c)^[j] z) := by
  induction j with
  | zero =>
    rw [portrait_lev_zero, Function.iterate_zero_apply]
    exact hland
  | succ j ih =>
    rw [lev_succ, Function.iterate_succ_apply']
    exact portrait_lands_image hB ih

/-- The orbit of an arc under the arc map `s ↦ -2 * next s`, starting at level `0`. -/
noncomputable def portrait_orb (A : Finset (ZMod 1023)) (W₀ : ZMod 1023) : ℕ → ZMod 1023
  | 0 => W₀
  | k + 1 => -2 * next (lev A k) (portrait_orb A W₀ k)

theorem card_le_two_of_rayLands (hData : DataHyp c z) (hB : BoettcherHyp c b)
    (A : Finset (ZMod 1023)) (hA : A.Nonempty) (hA32 : A.image (fun u => -32 * u) = A)
    (hland : ∀ m ∈ A, RayLands b ((m.val : ℝ) / 1023) z) :
    A.card ≤ 2 ∧ (A.card = 2 → ∃ a ∈ A, -32 * a ≠ a) := by
  /- Setup: the star of `lev A j` at `z_j = f^[j] z`. -/
  have hl := portrait_lands_lev hB hland
  have hne : ∀ j, (lev A j).Nonempty := fun j => hA.image _
  have hpK : ∀ j, (Tantibar c)^[j] z ∈ Kset c := fun j =>
    (iterate_mem_Kset_iff c z j).2 (z_mem_Kset hData)
  have hp0 : ∀ j, (Tantibar c)^[j] z ≠ 0 := iterate_z_ne_zero hData
  have hpint : ∀ j, (Tantibar c)^[j] z ∉ interior (Kset c) := fun j => by
    obtain ⟨s, hs⟩ := hne j
    exact rayLands_not_mem_interior hB (hl j s hs)
  have h0off : ∀ j, portrait_offStar b (lev A j) ((Tantibar c)^[j] z) 0 := fun j =>
    portrait_offStar_of_mem_Kset hB (zero_mem_Kset hData) (hp0 j).symm
  /- (hx) the arc whose sector contains `0` is long. -/
  have hxex : ∀ j : ℕ, ∃ s, s ∈ lev A j ∧
      portrait_sec c b (lev A j) ((Tantibar c)^[j] z) s 0 = 1 := fun j =>
    portrait_exists_sec_eq_one hB (hl j) (hne j) (h0off j)
  choose x hxm hx0 using hxex
  have hlong : ∀ j, 512 ≤ gap (lev A j) (x j) := fun j => by
    refine portrait_long hB (hl j) (hxm j) (h0off j) (hx0 j) (c_mem_Kset hData) ?_
    rw [← Function.iterate_succ_apply' (Tantibar c) j z]
    exact portrait_c_ne hData (j + 1)
  /- The arc at level `j + 1` whose sector contains `c` is the image of the long arc. -/
  have hCV : ∀ j, portrait_sec c b (lev A (j + 1)) ((Tantibar c)^[j + 1] z)
      (-2 * next (lev A j) (x j)) c = 1 := fun j => by
    rw [lev_succ, Function.iterate_succ_apply']
    exact portrait_sec_image_zero hB (hl j) (hxm j) (hlong j) (h0off j) (hx0 j)
  have hCVmem : ∀ j, -2 * next (lev A j) (x j) ∈ lev A (j + 1) := fun j => by
    rw [lev_succ]
    exact (arc_image (hxm j) (hlong j) (hxm j)).1
  have hCVgap : ∀ j, gap (lev A (j + 1)) (-2 * next (lev A j) (x j)) =
      2 * gap (lev A j) (x j) - 1023 := fun j => by
    have h := (arc_image (hxm j) (hlong j) (hxm j)).2.2
    rw [ite_eq_left rfl] at h
    rw [lev_succ]
    exact h
  /- The immediate basin `U`. -/
  obtain ⟨U, hcU, -, hUc, hzU, hUint, w₅, hw₅U, hw₅U'⟩ := portrait_basin hData
  /- (hd) every angle of `A` lies in the arc `CV j` (`1 ≤ j < 5`). -/
  have hd : ∀ j, 1 ≤ j → j < 5 → ∀ a ∈ A,
      inOpenArc (-2 * next (lev A (j - 1)) (x (j - 1)))
        (2 * gap (lev A (j - 1)) (x (j - 1)) - 1023) a := by
    intro j hj1 hj5 a ha
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel, ← hCVgap i]
    have hzj : z ≠ (Tantibar c)^[i + 1] z := fun h =>
      hData.2.2.2.1 (i + 1) (by omega) hj5 h.symm
    have haL : a ∉ lev A (i + 1) := fun h =>
      hzj (rayLands_unique (hland a ha) (hl (i + 1) a h))
    have hS : IsPreconnected (insert z U ∪ rayCl b z ((a.val : ℝ) / 1023)) := by
      have h1 : IsPreconnected (insert z U) :=
        hUc.subset_closure (subset_insert z U) (insert_subset hzU subset_closure)
      exact h1.union z (mem_insert z U) (portrait_mem_rayCl_self z _)
        (isPreconnected_rayCl hB (hland a ha))
    have hSoff : ∀ w ∈ insert z U ∪ rayCl b z ((a.val : ℝ) / 1023),
        portrait_offStar b (lev A (i + 1)) ((Tantibar c)^[i + 1] z) w := by
      rintro w ((rfl | hwU) | hwr)
      · exact portrait_offStar_of_mem_Kset hB (z_mem_Kset hData) hzj
      · exact portrait_offStar_of_mem_interior hB (hUint hwU) (hpint (i + 1))
      · rcases hwr with rfl | ⟨ρ, hρ, rfl⟩
        · exact portrait_offStar_of_mem_Kset hB (z_mem_Kset hData) hzj
        · intro s hs hmem
          have := portrait_eq_of_Bpt_mem_rayCl hB (hpK (i + 1)) hρ hmem
          subst this
          exact haL hs
    exact portrait_inOpenArc_of_sec hB (hl (i + 1)) (hCVmem i) haL hS hSoff
      (mem_union_left _ (mem_insert_of_mem z hcU)) (hCV i) one_pos
      (mem_union_right _ (portrait_Bpt_mem_rayCl z one_pos _))
  /- (he) the arcs whose sectors contain `U_j = f^[j] '' U`. -/
  have hUj : ∀ j, IsPreconnected ((Tantibar c)^[j] '' U) ∧
      (Tantibar c)^[j] '' U ⊆ interior (Kset c) ∧
      (Tantibar c)^[j] z ∈ closure ((Tantibar c)^[j] '' U) ∧
      ((Tantibar c)^[j] '' U).Nonempty := fun j =>
    ⟨hUc.image _ ((Tantibar_continuous c).iterate j).continuousOn,
      by rintro _ ⟨w, hw, rfl⟩; exact portrait_mapsTo_interior c j (hUint hw),
      image_closure_subset_closure_image ((Tantibar_continuous c).iterate j)
        (mem_image_of_mem _ hzU),
      ⟨_, mem_image_of_mem _ hcU⟩⟩
  have hlev0 : lev A 0 = A := portrait_lev_zero A
  have hlev5 : lev A 5 = A := portrait_lev_five hA32
  have hz5 : (Tantibar c)^[5] z = z := hData.2.2.1
  obtain ⟨W₀, hW₀⟩ : ∃ W₀, W₀ = -2 * next (lev A 4) (x 4) := ⟨_, rfl⟩
  have hW₀mem : W₀ ∈ lev A 0 := by
    rw [hlev0, ← hlev5, hW₀]
    exact hCVmem 4
  have hW₀c : portrait_sec c b (lev A 0) ((Tantibar c)^[0] z) W₀ c = 1 := by
    have h := hCV 4
    rw [show (4 : ℕ) + 1 = 5 from rfl, hlev5, hz5, ← hW₀] at h
    rw [hlev0, Function.iterate_zero_apply]
    exact h
  have horb : ∀ k, portrait_orb A W₀ k ∈ lev A k ∧ ∀ w ∈ (Tantibar c)^[k] '' U,
      portrait_sec c b (lev A k) ((Tantibar c)^[k] z) (portrait_orb A W₀ k) w = 1 := by
    intro k
    induction k with
    | zero =>
      refine ⟨hW₀mem, ?_⟩
      intro w hw
      rw [Function.iterate_zero, image_id] at hw
      rw [← hW₀c]
      exact portrait_sec_const hB (hl 0) hW₀mem hUc
        (fun v hv => portrait_offStar_of_mem_interior hB (hUint hv) (hpint 0)) hw hcU
    | succ k ih =>
      obtain ⟨hmem, hsec⟩ := ih
      refine ⟨?_, ?_⟩
      · show -2 * next (lev A k) (portrait_orb A W₀ k) ∈ lev A (k + 1)
        rw [lev_succ]
        exact (arc_image (hxm k) (hlong k) hmem).1
      · rintro _ ⟨u, hu, rfl⟩
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', lev_succ]
        exact portrait_chain_step hB (hl k) (hne k) (hpK k) (hp0 k) (hpint k) (hxm k)
          (hlong k) (hUj k).1 (hUj k).2.1 (hUj k).2.2.1 (hUj k).2.2.2 hmem hsec _
          (mem_image_of_mem _ (mem_image_of_mem _ hu))
  /- `g U ∩ U ≠ ∅` gives `W 5 = W 0`. -/
  have heq : portrait_orb A W₀ 5 = portrait_orb A W₀ 0 := by
    obtain ⟨h5mem, h5sec⟩ := horb 5
    obtain ⟨h0mem, h0sec⟩ := horb 0
    have e5 := h5sec _ (mem_image_of_mem _ hw₅U)
    have e0 := h0sec ((Tantibar c)^[5] w₅) (by rw [Function.iterate_zero, image_id]; exact hw₅U')
    rw [hlev5, hz5] at e5
    rw [hlev5] at h5mem
    rw [hlev0, Function.iterate_zero_apply] at e0
    rw [hlev0] at h0mem
    have hvoff : portrait_offStar b A z ((Tantibar c)^[5] w₅) :=
      portrait_offStar_of_mem_interior hB (hUint hw₅U') (by simpa using hpint 0)
    exact portrait_sec_unique hB hland h5mem h0mem hvoff e5 e0
  /- The arc map: `W (k + 2) = 4 * W k`. -/
  have hnext : ∀ k, next (lev A (k + 1)) (portrait_orb A W₀ (k + 1)) =
      -2 * portrait_orb A W₀ k := by
    intro k
    rw [lev_succ]
    exact (arc_image (hxm k) (hlong k) (horb k).1).2.1
  have hnext0 : next (lev A 0) W₀ = -2 * x 4 := by
    have h := (arc_image (hxm 4) (hlong 4) (hxm 4)).2.1
    rw [← lev_succ, show (4 : ℕ) + 1 = 5 from rfl, hlev5, ← hW₀] at h
    rw [hlev0]
    exact h
  have horb2 : ∀ k, portrait_orb A W₀ (k + 2) = 4 * portrait_orb A W₀ k := by
    intro k
    show -2 * next (lev A (k + 1)) (portrait_orb A W₀ (k + 1)) = 4 * portrait_orb A W₀ k
    rw [hnext k]
    ring
  have horb1 : portrait_orb A W₀ 1 = 4 * x 4 := by
    show -2 * next (lev A 0) (portrait_orb A W₀ 0) = 4 * x 4
    rw [show portrait_orb A W₀ 0 = W₀ from rfl, hnext0]
    ring
  have h53 : portrait_orb A W₀ 5 = 4 * portrait_orb A W₀ 3 := horb2 3
  have h31 : portrait_orb A W₀ 3 = 4 * portrait_orb A W₀ 1 := horb2 1
  have he : next (lev A 4) (x 4) = -32 * x 4 := by
    have h := heq
    rw [h53, h31, horb1, show portrait_orb A W₀ 0 = W₀ from rfl, hW₀] at h
    have h1023 : (1023 : ZMod 1023) = 0 := by decide
    linear_combination (-511 : ZMod 1023) * h + (next (lev A 4) (x 4) + 32 * x 4) * h1023
  exact portrait_combinatorics A hA hA32 x (fun j _ => ⟨hxm j, hlong j⟩) hd he

end Submission.Obl.root_essential_loop_component_classification
