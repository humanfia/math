import Submission.Port.RealIrreducible
import Submission.Obl.root_essential_loop_component_classification.Portrait_Sec
import Submission.Obl.parabolic_characteristic_component_properties
import Submission.Obl.normalized_fatou_coordinates_five

/-!
# One step of the dynamics on sectors (helper for `Portrait.lean`)

Generic statements at one point `p` with a star `L` of landing rays:
* `portrait_long`: the arc whose sector contains `0` is long (`gap ≥ 512`), provided `c = f 0`
  is off the image star;
* `portrait_sec_image_zero`: the image of the long arc is the arc whose sector contains `c`;
* `portrait_chain_step`: if the sector of `W` contains a preconnected set `V ⊆ int K` whose
  closure contains `p`, then the sector of the image arc of `W` contains `f '' V`;
* `portrait_inOpenArc_of_sec`: an angle whose ray lies in a sector lies in its arc.

Dynamical inputs: `portrait_basin` (the immediate basin `U`, from o027 and o012) and
`portrait_c_ne` (`c` is not on the cycle of `z`).
-/

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace Submission.Obl.root_essential_loop_component_classification

open LeanEval.ComplexAnalysis

variable {c z : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

theorem portrait_tantibar_zero (c : ℂ) : Tantibar c 0 = c := by simp [Tantibar]

theorem portrait_mapsTo_interior (c : ℂ) (n : ℕ) :
    MapsTo ((Tantibar c)^[n]) (interior (Kset c)) (interior (Kset c)) :=
  Submission.Obl.parabolic_characteristic_component_properties.mapsTo_interior_of_mapsTo
    (Submission.Obl.parabolic_characteristic_component_properties.isOpenMap_iterate
      (Submission.Obl.parabolic_characteristic_component_properties.isOpenMap_tantibar c) n)
    (fun w hw => (iterate_mem_Kset_iff c w n).2 hw)

section

variable (hB : BoettcherHyp c b) {L : Finset (ZMod 1023)} {p : ℂ} (hl : portrait_lands b L p)
include hB hl

/-- The arc whose sector contains `0` is long. -/
theorem portrait_long {x : ZMod 1023} (hx : x ∈ L) (h0 : portrait_offStar b L p 0)
    (hx0 : portrait_sec c b L p x 0 = 1) (hcK : c ∈ Kset c) (hcp : c ≠ Tantibar c p) :
    512 ≤ gap L x := by
  by_contra hlt
  push Not at hlt
  have hα := hl x hx
  have hβ := portrait_lands_end hl hx
  have hαβ := portrait_ang_lt hx
  have hβα := portrait_ang_le hx
  have hw := portrait_not_mem_union h0 hx
  have hg : (gap L x : ℝ) ≤ 511 := by exact_mod_cast (by omega : gap L x ≤ 511)
  have hshort : ((x.val : ℝ) + gap L x) / 1023 - (x.val : ℝ) / 1023 < 1 / 2 := by
    have : ((x.val : ℝ) + gap L x) / 1023 - (x.val : ℝ) / 1023 = (gap L x : ℝ) / 1023 := by
      ring
    rw [this, div_lt_iff₀ (by norm_num)]
    linarith
  have key := secInd_tantibar_short hB hα hβ hαβ hβα hshort hw (by rw [neg_zero]; exact hw)
  rw [neg_zero] at key
  unfold portrait_sec at hx0
  rw [hx0, portrait_tantibar_zero] at key
  have hα' := rayLands_tantibar hB hβ
  have hβ' := rayLands_tantibar hB hα
  have hc : c ∉ rayCl b (Tantibar c p) (-2 * (((x.val : ℝ) + gap L x) / 1023)) ∪
      rayCl b (Tantibar c p) (-2 * ((x.val : ℝ) / 1023)) := by
    rintro (h | h) <;> exact portrait_not_mem_rayCl_of_mem_Kset hB hcK hcp h
  rcases secInd_zero_or_one hB hα' hβ' (by linarith) (by linarith) hc with h | h <;>
    rw [h] at key <;> norm_num at key

/-- The image of the long arc is the arc whose sector contains `c = f 0`. -/
theorem portrait_sec_image_zero {x : ZMod 1023} (hx : x ∈ L) (hlong : 512 ≤ gap L x)
    (h0 : portrait_offStar b L p 0) (hx0 : portrait_sec c b L p x 0 = 1) :
    portrait_sec c b (L.image (fun u => -2 * u)) (Tantibar c p) (-2 * next L x) c = 1 := by
  have h := portrait_sec_image hB hl hx hlong hx h0 (by rwa [neg_zero])
  rw [neg_zero, hx0, ite_eq_left rfl, portrait_tantibar_zero] at h
  rw [h]
  norm_num

/-- An angle whose ray (at potential `ρ`) lies in the sector of `t` lies in the arc of `t`. -/
theorem portrait_inOpenArc_of_sec {t : ZMod 1023} (ht : t ∈ L) {a : ZMod 1023} (haL : a ∉ L)
    {S : Set ℂ} (hS : IsPreconnected S) (hSoff : ∀ w ∈ S, portrait_offStar b L p w)
    {w₀ : ℂ} (hw₀ : w₀ ∈ S) (h1 : portrait_sec c b L p t w₀ = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (haS : Bpt b ρ ((a.val : ℝ) / 1023) ∈ S) : inOpenArc t (gap L t) a := by
  by_contra hna
  have h0 := portrait_sec_Bpt_zero hB hl ht hρ haL hna
  have := portrait_sec_const hB hl ht hS hSoff hw₀ haS
  rw [h1, h0] at this
  exact one_ne_zero this

/-- The long arc's sector contains `-p`. -/
theorem portrait_sec_neg_self {x : ZMod 1023} (hx : x ∈ L) (hlong : 512 ≤ gap L x)
    (hpK : p ∈ Kset c) (hp0 : p ≠ 0) : portrait_sec c b L p x (-p) = 1 := by
  have hnegl : RayLands b ((x.val : ℝ) / 1023 + 1 / 2) (-p) := rayLands_neg hB (hl x hx)
  have hS := isPreconnected_rayCl hB hnegl
  have hSoff : ∀ w ∈ rayCl b (-p) ((x.val : ℝ) / 1023 + 1 / 2), portrait_offStar b L p w := by
    rintro w (rfl | ⟨ρ, hρ, rfl⟩)
    · exact portrait_offStar_of_mem_Kset hB ((neg_mem_Kset_iff c p).2 hpK)
        (fun h => hp0 (by linear_combination (-1 / 2 : ℂ) * h))
    · intro s _
      exact portrait_Bpt_half_not_mem_rayCl hB hpK hρ x s
  have := portrait_sec_const hB hl hx hS hSoff (portrait_mem_rayCl_self (-p) _)
    (portrait_Bpt_mem_rayCl (-p) one_pos _)
  rw [this]
  exact portrait_sec_Bpt_half hB hl hx hlong one_pos

/-- The sector of the image arc of `W` contains `f '' V` when the sector of `W` contains `V`. -/
theorem portrait_chain_step (hL : L.Nonempty) (hpK : p ∈ Kset c) (hp0 : p ≠ 0)
    (hpint : p ∉ interior (Kset c)) {x : ZMod 1023} (hx : x ∈ L) (hlong : 512 ≤ gap L x)
    {V : Set ℂ} (hV : IsPreconnected V) (hVK : V ⊆ interior (Kset c)) (hpV : p ∈ closure V)
    (hVne : V.Nonempty) {W : ZMod 1023} (hW : W ∈ L)
    (hW1 : ∀ w ∈ V, portrait_sec c b L p W w = 1) :
    ∀ w ∈ Tantibar c '' V,
      portrait_sec c b (L.image (fun u => -2 * u)) (Tantibar c p) (-2 * next L W) w = 1 := by
  have hl' := portrait_lands_image hB hl
  have hfpint : Tantibar c p ∉ interior (Kset c) := by
    obtain ⟨s, hs⟩ := hL.image (fun u => -2 * u)
    exact rayLands_not_mem_interior hB (hl' s hs)
  have hfV : Tantibar c '' V ⊆ interior (Kset c) := by
    rintro _ ⟨w, hw, rfl⟩
    exact portrait_mapsTo_interior c 1 (hVK hw)
  have hfVc : IsPreconnected (Tantibar c '' V) := hV.image _ (Tantibar_continuous c).continuousOn
  have hoffV : ∀ w ∈ V, portrait_offStar b L p w := fun w hw =>
    portrait_offStar_of_mem_interior hB (hVK hw) hpint
  have hoffV' : ∀ w ∈ V, portrait_offStar b L p (-w) := fun w hw =>
    portrait_offStar_of_mem_interior hB (portrait_neg_mem_interior (hVK hw)) hpint
  have hofffV : ∀ w ∈ Tantibar c '' V,
      portrait_offStar b (L.image (fun u => -2 * u)) (Tantibar c p) w := fun w hw =>
    portrait_offStar_of_mem_interior hB (hfV hw) hfpint
  have ht : -2 * next L W ∈ L.image (fun u => -2 * u) := (arc_image hx hlong hW).1
  obtain ⟨w₀, hw₀V, hw₀1⟩ : ∃ w₀ ∈ V, portrait_sec c b (L.image (fun u => -2 * u))
      (Tantibar c p) (-2 * next L W) (Tantibar c w₀) = 1 := by
    by_cases hWx : W = x
    · subst hWx
      have hneg := portrait_sec_neg_self hB hl hW hlong hpK hp0
      have hnegoff : portrait_offStar b L p (-p) :=
        portrait_offStar_of_mem_Kset hB ((neg_mem_Kset_iff c p).2 hpK)
          (fun h => hp0 (by linear_combination (-1 / 2 : ℂ) * h))
      have hev := portrait_sec_eventuallyEq hB hl hW hnegoff
      rw [hneg] at hev
      have hev' : ∀ᶠ v in 𝓝 p, portrait_sec c b L p W (-v) = 1 :=
        (continuous_neg.tendsto p).eventually hev
      obtain ⟨w₀, hw₀V, hw₀1⟩ :=
        ((mem_closure_iff_frequently.1 hpV).and_eventually hev').exists
      refine ⟨w₀, hw₀V, ?_⟩
      rw [portrait_sec_image hB hl hW hlong hW (hoffV w₀ hw₀V) (hoffV' w₀ hw₀V), hW1 w₀ hw₀V,
        hw₀1, ite_eq_left rfl]
      norm_num
    · obtain ⟨w₀, hw₀V⟩ := hVne
      refine ⟨w₀, hw₀V, ?_⟩
      have h := portrait_sec_image hB hl hx hlong hW (hoffV w₀ hw₀V) (hoffV' w₀ hw₀V)
      rw [hW1 w₀ hw₀V, ite_eq_right hWx] at h
      have h1 := portrait_sec_zero_or_one hB hl' ht (hofffV _ (mem_image_of_mem _ hw₀V))
      have h2 := portrait_sec_zero_or_one hB hl hW (hoffV' w₀ hw₀V)
      omega
  intro w hw
  rw [← hw₀1]
  exact portrait_sec_const hB hl' ht hfVc hofffV hw (mem_image_of_mem _ hw₀V)

end

/-! ### Dynamical inputs -/

/-- `c` does not lie on the cycle of `z` (the critical orbit is not periodic). -/
theorem portrait_c_ne (hData : DataHyp c z) (k : ℕ) : c ≠ (Tantibar c)^[k] z := by
  intro h
  have h5 : (Tantibar c)^[5] ((Tantibar c)^[k] z) = (Tantibar c)^[k] z := by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hData.2.2.1]
  rw [← h] at h5
  have h6 : (Tantibar c)^[6] 0 = (Tantibar c)^[1] 0 := by
    rw [Function.iterate_succ_apply, portrait_tantibar_zero, h5, Function.iterate_one,
      portrait_tantibar_zero]
  have := hData.2.1 h6
  omega

/-- The immediate basin `U` (o027), and the fact that `g = f^[5]` maps a point of `U` into `U`
(o012: the attracting domain is `g`-invariant, lies in `U` and meets the orbit of `c`). -/
theorem portrait_basin (hData : DataHyp c z) :
    ∃ U : Set ℂ, c ∈ U ∧ IsOpen U ∧ IsPreconnected U ∧ z ∈ closure U ∧
      U ⊆ interior (Kset c) ∧ ∃ w ∈ U, (Tantibar c)^[5] w ∈ U := by
  obtain ⟨him, hinj, hfix, hper, hd1, hd2, htend⟩ := hData
  obtain ⟨U, hUdef, hcU, hUo, hUc, -, hzU, hU10⟩ :=
    Submission.parabolic_characteristic_component_properties c z hinj hfix hper hd1 hd2 htend
  obtain ⟨Φ, Ψ, U', R, ⟨hU'o, hU'c, hU'5, hU'conv, -, -, -, -, hev⟩, -⟩ :=
    Submission.normalized_fatou_coordinates_five c z him hinj hfix hper hd1 hd2 htend
  have hUF : ∀ w ∈ U, Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z) := by
    intro w hw
    rw [hUdef] at hw
    exact interior_subset (connectedComponentIn_subset _ _ hw)
  have hUK : U ⊆ Kset c := by
    intro w hw
    have hev' : ∀ᶠ n in atTop, ‖(Tantibar c)^[10 * n] w‖ ≤ ‖z‖ + 1 := by
      filter_upwards [(hUF w hw).eventually (Metric.closedBall_mem_nhds z one_pos)] with n hn
      exact norm_le_of_mem_closedBall hn
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev'
    exact mem_Kset_of_frequently_norm_le (‖z‖ + 1) fun M =>
      ⟨10 * (N + M), by omega, hN _ (by omega)⟩
  have hUint : U ⊆ interior (Kset c) := interior_maximal hUK hUo
  obtain ⟨n, hn⟩ := hev.exists
  have hcn : (Tantibar c)^[10 * n] c ∈ U := by
    have := hU10.iterate n hcU
    rwa [← Function.iterate_mul] at this
  have hU'F : U' ⊆ interior {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop
      (𝓝 z)} :=
    interior_maximal (fun w hw => hU'conv w hw) hU'o
  have hU'U : U' ⊆ U := by
    have h1 := hU'c.subset_connectedComponentIn hn hU'F
    rw [hUdef] at hcn ⊢
    rwa [← connectedComponentIn_eq hcn] at h1
  exact ⟨U, hcU, hUo, hUc.isPreconnected, frontier_subset_closure hzU, hUint, _, hU'U hn,
    hU'U (hU'5 hn)⟩

end Submission.Obl.root_essential_loop_component_classification
