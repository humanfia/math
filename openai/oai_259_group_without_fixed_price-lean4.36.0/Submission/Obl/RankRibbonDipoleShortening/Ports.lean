import Submission.Obl.RankRibbonDipoleShortening.Surgery

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Submission.Obl.RankRibbonDipoleShortening

open Equiv Equiv.Perm
open Submission.Obl.RankBigonMatching

variable {D V : Type*} [DecidableEq D] [DecidableEq V]

/-- The endpoint tails share the first endpoint's vertex; the bubble uses the second. -/
def bubbleSource (q : D → V) (v w : V) (i j : D) (a : D) : V :=
  if a = i ∨ a = j then w else if q a = w then v else q a

/-- Splice the endpoint tails, and retain the paired darts as a separate two-port vertex. -/
def bubblePorts (p : V → List D) (v w : V) (i j : D) (U W : List D) (x : V) : List D :=
  if x = v then U ++ W else if x = w then [i, j] else p x

/-- Reconnection leaves the other vertex cycles unchanged. -/
theorem rewire_apply_source {q : D → V} {p : V → List D} {ρ : Equiv.Perm D}
    (h : PortSystem q p ρ) (v w : V) (i j a : D) (hi : q i = v) (hj : q j = w)
    (ha : q a ≠ v) (hb : q a ≠ w) : rewire ρ i j a = ρ a := by
  have hq : q (ρ a) = q a := h.source_rotate a
  have hqi : q (ρ i) = v := (h.source_rotate i).trans hi
  have hqj : q (ρ j) = w := (h.source_rotate j).trans hj
  have h₁ : ρ a ≠ j := by intro he; exact hb (hq.symm.trans ((congrArg q he).trans hj))
  have h₂ : ρ a ≠ ρ i := by intro he; exact ha (hq.symm.trans ((congrArg q he).trans hqi))
  have h₃ : ρ a ≠ i := by intro he; exact ha (hq.symm.trans ((congrArg q he).trans hi))
  have h₄ : ρ a ≠ Equiv.swap j (ρ i) (ρ j) := by
    intro he
    rw [Equiv.swap_apply_def] at he
    split_ifs at he with hc hd
    · exact h₂ he
    · exact h₁ he
    · exact hb (hq.symm.trans ((congrArg q he).trans hqj))
  change Equiv.swap i (Equiv.swap j (ρ i) (ρ j)) (Equiv.swap j (ρ i) (ρ a)) = ρ a
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, Equiv.swap_apply_of_ne_of_ne h₃ h₄]

private theorem rotatedCycle {ρ : Equiv.Perm D} {L K : List D}
    (hL : PortCycle ρ L) (hK : K.IsRotated L) : PortCycle ρ K := by
  obtain ⟨k, hk⟩ := hK.symm
  simpa only [hk] using hL.rotate k

/-- The complete port system for the bubble construction, without reindexing. -/
theorem bubble_portSystem {q : D → V} {p : V → List D} {ρ : Equiv.Perm D}
    (h : PortSystem q p ρ) (v w : V) (i j : D) (U W : List D)
    (hvw : v ≠ w) (hi : q i = v) (hj : q j = w)
    (hU : (i :: U).IsRotated (p v)) (hW : (j :: W).IsRotated (p w))
    (hne : U ++ W ≠ []) :
    PortSystem (bubbleSource q v w i j) (bubblePorts p v w i j U W) (rewire ρ i j) := by
  have cU := rotatedCycle (h.cycle v) hU
  have cW := rotatedCycle (h.cycle w) hW
  have mU (a : D) : a ∈ i :: U ↔ q a = v := hU.mem_iff.trans (h.mem_iff v a)
  have mW (a : D) : a ∈ j :: W ↔ q a = w := hW.mem_iff.trans (h.mem_iff w a)
  have hij : i ≠ j := by intro he; exact hvw (hi.symm.trans ((congrArg q he).trans hj))
  have hn : (i :: U ++ j :: W).Nodup := by
    exact List.nodup_append.mpr ⟨cU.nodup, cW.nodup,
      fun a ha b hb he => hvw ((mU a).mp ha |>.symm.trans ((congrArg q he).trans ((mW b).mp hb)))⟩
  have hiU : i ∉ U := cU.nodup.notMem
  have hjW : j ∉ W := cW.nodup.notMem
  have hiW : i ∉ W := by
    intro ha
    exact hvw (hi.symm.trans ((mW i).mp (by simp [ha])))
  have hjU : j ∉ U := by
    intro ha
    exact hvw (((mU j).mp (by simp [ha])).symm.trans hj)
  have hρi : ρ i ≠ j := by
    intro he
    exact hvw (((h.source_rotate i).trans hi).symm.trans ((congrArg q he).trans hj))
  have hρj : ρ j ≠ i := by
    intro he
    exact hvw (hi.symm.trans ((congrArg q he.symm).trans ((h.source_rotate j).trans hj)))
  have hp := rewire_pair ρ i j hij hρi hρj
  constructor
  · intro x
    by_cases hxv : x = v
    · subst x
      simp only [bubblePorts, if_pos rfl]
      exact ⟨List.nodup_append.mpr ⟨cU.nodup.tail, cW.nodup.tail,
          fun a ha b hb he => (List.nodup_append.mp hn).2.2 a (by simp [ha]) b (by simp [hb]) he⟩,
        List.length_pos_iff.mpr hne, rewire_rotate ρ i j U W hn cU.rotate_one cW.rotate_one⟩
    · by_cases hxw : x = w
      · subst x
        simp only [bubblePorts, if_neg hvw.symm, if_pos rfl]
        exact ⟨by simp [hij], by simp, by simp [hp.1, hp.2]⟩
      · simp only [bubblePorts, if_neg hxv, if_neg hxw]
        refine ⟨(h.cycle x).nodup, (h.cycle x).positive, ?_⟩
        rw [(h.cycle x).rotate_one]
        exact List.map_congr_left (fun a ha =>
          (rewire_apply_source h v w i j a hi hj
            (by simpa only [(h.mem_iff x a).mp ha] using hxv)
            (by simpa only [(h.mem_iff x a).mp ha] using hxw)).symm)
  · intro x a
    by_cases hai : a = i
    · subst a
      by_cases hxv : x = v
      · subst x; simp [bubblePorts, bubbleSource, hiU, hiW, hvw, hvw.symm]
      · by_cases hxw : x = w
        · subst x; simp [bubblePorts, bubbleSource, hvw.symm]
        · simp [bubblePorts, bubbleSource, hxv, hxw, h.mem_iff, hi, Ne.symm hxv, Ne.symm hxw]
    · by_cases haj : a = j
      · subst a
        by_cases hxv : x = v
        · subst x; simp [bubblePorts, bubbleSource, hjU, hjW, hvw, hvw.symm]
        · by_cases hxw : x = w
          · subst x; simp [bubblePorts, bubbleSource, hvw.symm]
          · simp [bubblePorts, bubbleSource, hxv, hxw, h.mem_iff, hj, Ne.symm hxw]
      · have hu : a ∈ U ↔ q a = v := by simpa only [List.mem_cons, hai, false_or] using mU a
        have hw : a ∈ W ↔ q a = w := by simpa only [List.mem_cons, haj, false_or] using mW a
        by_cases hxv : x = v
        · subst x
          simp only [bubblePorts, if_pos rfl, List.mem_append, hu, hw, bubbleSource,
            hai, haj, or_self, if_false]
          split_ifs <;> simp_all
        · by_cases hxw : x = w
          · subst x
            simp only [bubblePorts, if_neg hvw.symm, if_pos rfl,
              List.mem_cons, List.not_mem_nil, or_false, hai, haj, or_self,
              bubbleSource, if_false, false_iff]
            split_ifs <;> simp_all
          · simp only [bubblePorts, if_neg hxv, if_neg hxw, h.mem_iff, bubbleSource,
              hai, haj, or_self, if_false]
            split_ifs with hqa
            · simp [hqa, Ne.symm hxw, Ne.symm hxv]
            · rfl

end Submission.Obl.RankRibbonDipoleShortening
