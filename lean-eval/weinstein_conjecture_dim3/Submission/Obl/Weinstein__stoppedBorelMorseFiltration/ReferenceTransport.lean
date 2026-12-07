-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, ReferenceTransport.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CappedMaps

/-! Transport of a low reference cycle, comparison across adjacent filling
ceilings, and downward comparison at the same ceiling. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CappedSystem

open Set ActionFiltration MorseFiltration
open Submission.Lib.FiniteMorseApproximation (Parameter)
open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains

variable {X : Type*} [TopologicalSpace X] {S : CappedSystem X} {C : ℝ}

structure Costs (S : CappedSystem X) (C : ℝ) where
  κ : ℝ
  pos : 0 < κ
  cost_nonneg : 0 ≤ C
  leg : ∀ p q : Parameter, |(p.1:ℝ)-(q.1:ℝ)| < κ → S.LegBound p q C
  down : ∀ p q : Parameter, |(p.1:ℝ)-(q.1:ℝ)| < κ → p.2 = q.2 → q.1 ≤ p.1 → S.LegBound p q 0

/-- Facts about the reference homology at the chosen degree. Uniqueness is
only used at the low ceiling. Nonvanishing is needed through the reserve. -/
structure Reference (S : CappedSystem X) (p : Parameter) (W V : ℝ) (k : ℕ) where
  chain : Chains (S.Space p) (k+1)
  cycle : chain ∈ (S.filtration p).cycles W (k+1)
  persists : chain ∉ (S.filtration p).bounds V (k+1)
  low : (S.filtration p).cycles (-W) (k+1) ≤ (S.filtration p).bounds V (k+1)
  uniqueClass : RankPair ((S.filtration p).sublevel W) (S.filtration p).exit (k+1)

namespace Costs

variable (h : S.Costs C)

def Near (p q : Parameter) := |(p.1:ℝ)-(q.1:ℝ)| < h.κ

theorem near_self (p : Parameter) : h.Near p p := by simpa [Near] using h.pos

theorem near_symm {p q : Parameter} (hpq : h.Near p q) : h.Near q p := by
  simpa only [Near,abs_sub_comm (q.1:ℝ) (p.1:ℝ)] using hpq

private def mix (p q : Parameter) : C(unitInterval,Parameter) :=
  ⟨fun s => (Icc.convexComb p.1 q.1 s,Icc.convexComb p.2 q.2 s),
   (Icc.continuous_convexComb ..).prodMk (Icc.continuous_convexComb ..)⟩

private theorem near_mix {p q r : Parameter} (hqp : h.Near q p) (hqr : h.Near q r) (s : unitInterval) :
    h.Near q (mix p r s) := by
  obtain ⟨ha,hb⟩ := abs_lt.mp hqp
  obtain ⟨hc,hd⟩ := abs_lt.mp hqr
  change |(q.1:ℝ) - ((Icc.convexComb p.1 r.1 s : unitInterval):ℝ)| < _
  have hp : (p.1:ℝ) ∈ Ioo ((q.1:ℝ)-h.κ) (q.1+h.κ) := ⟨by linarith,by linarith⟩
  have hr : (r.1:ℝ) ∈ Ioo ((q.1:ℝ)-h.κ) (q.1+h.κ) := ⟨by linarith,by linarith⟩
  have hseg := (convex_Ioo ((q.1:ℝ)-h.κ) (q.1+h.κ)) hp hr
    (sub_nonneg.mpr s.property.2) s.property.1 (show 1-(s:ℝ)+s=1 by ring)
  rw [Icc.coe_convexComb,abs_lt]
  rw [mem_Ioo] at hseg
  simp only [smul_eq_mul] at hseg
  constructor <;> linarith [hseg.1,hseg.2]

theorem compose {p q r : Parameter} (hpq : h.Near p q) (hqr : h.Near q r) (hpr : h.Near p r)
    {k : ℕ} {u : ℝ} {z : Chains (S.Space p) (k+1)} (hz : z ∈ (S.filtration p).cycles u (k+1)) :
    inducedChain (S.map q r) (k+1) (inducedChain (S.map p q) (k+1) z) -
      inducedChain (S.map p r) (k+1) z ∈ (S.filtration r).bounds (u+(C+C)) (k+1) :=
  S.slide (mix p q) (by ext <;> simp [mix]) (by ext <;> simp [mix]) h.cost_nonneg
    (fun t => h.leg _ _ (h.near_mix (h.near_self p) hpq t))
    (fun t => h.leg _ _ (h.near_symm (h.near_mix (h.near_symm hpr) (h.near_symm hqr) t))) hz

theorem roundtrip {p q : Parameter} (hpq : h.Near p q)
    {k : ℕ} {u : ℝ} {z : Chains (S.Space p) (k+1)} (hz : z ∈ (S.filtration p).cycles u (k+1)) :
    inducedChain (S.map q p) (k+1) (inducedChain (S.map p q) (k+1) z) - z ∈
      (S.filtration p).bounds (u+(C+C)) (k+1) := by
  have he := h.compose hpq (h.near_symm hpq) (h.near_self p) hz
  have hd := (S.filtration p).bounds_mono
    (show u ≤ u+(C+C) by linarith [h.cost_nonneg]) _ (S.diagonal_class p hz)
  simpa only [sub_add_sub_cancel] using ((S.filtration p).bounds _ _).add_mem he hd

end Costs

namespace Reference

variable {p q r : Parameter} {W V : ℝ} {k : ℕ}
  (z : S.Reference p W V k) (h : S.Costs C)

def image (q : Parameter) : Chains (S.Space q) (k+1) :=
  inducedChain (S.map p q) (k+1) z.chain

theorem image_cycle (hpq : h.Near p q) : z.image q ∈ (S.filtration q).cycles (W+C) (k+1) :=
  (S.gain (h.leg p q hpq)).cycles z.cycle

theorem return_class (hpq : h.Near p q) (hV : W+(C+C) ≤ V) :
    inducedChain (S.map q p) (k+1) (z.image q) - z.chain ∈ (S.filtration p).bounds V (k+1) :=
  (S.filtration p).bounds_mono hV _ (h.roundtrip hpq z.cycle)

/-- Every homologous representative at the sample costs at least the
reference lower bound minus one leg, provided its filling can be sent back. -/
theorem lower (hpq : h.Near p q) {u v : ℝ} (hV : W+(C+C) ≤ V) (hv : v+C ≤ V)
    (hu : u ∈ (S.filtration q).levels v (z.image q)) : -(W+C) ≤ u := by
  obtain ⟨w,hw,he⟩ := hu
  by_contra! hlt
  have hf := S.gain (h.leg q p (h.near_symm hpq))
  let β := (S.filtration p).bounds V (k+1)
  have hdiff : inducedChain (S.map q p) (k+1) w - z.chain ∈ β := by
    simpa only [map_sub,sub_add_sub_cancel] using β.add_mem
      ((S.filtration p).bounds_mono hv _ (hf.bounds he)) (z.return_class h hpq hV)
  have hbd : bd _ k w ∈ carried (S.filtration q).exit k := by
    have hcy : bd _ k (z.image q) ∈ carried (S.filtration q).exit k := (z.image_cycle h hpq).2
    simpa only [map_sub,sub_add_cancel] using (carried (S.filtration q).exit k).add_mem
      ((S.filtration q).bd_of_bounds he) hcy
  have hlow := hf.cycles (show w ∈ (S.filtration q).cycles u (k+1) from ⟨hw,hbd⟩)
  apply z.persists
  have hfill : inducedChain (S.map q p) (k+1) w ∈ β :=
    z.low ⟨carried_mono ((S.filtration p).sublevel_mono (by linarith : u+C ≤ -W)) _ hlow.1,hlow.2⟩
  simpa only [sub_sub_cancel] using β.sub_mem hfill hdiff

theorem value_bounds (hpq : h.Near p q) {v : ℝ} (hV : W+(C+C) ≤ V) (hv : v+C ≤ V) :
    -(W+C) ≤ (S.filtration q).value v (z.image q) ∧ (S.filtration q).value v (z.image q) ≤ W+C := by
  have hm := (S.filtration q).mem_levels v (z.image_cycle h hpq).1
  exact ⟨le_csInf ⟨_,hm⟩ (fun _ hu => z.lower h hpq hV hv hu),
    csInf_le ⟨_,fun _ hu => z.lower h hpq hV hv hu⟩ hm⟩

/-- A downward leg at the reference identifies the two low cycles before
the continuation to the sample. -/
theorem match_reference (z' : S.Reference q W V k) (hpq : h.Near p q) (hs : p.2 = q.2)
    (ht : q.1 ≤ p.1) (hV : W+(C+C) ≤ V) :
    z.image q - z'.chain ∈ (S.filtration q).bounds W (k+1) := by
  have hf := S.gain (h.down p q hpq hs ht)
  have hcyc : z.image q ∈ (S.filtration q).cycles W (k+1) := by
    simpa only [image,add_zero] using hf.cycles z.cycle
  apply z'.uniqueClass hcyc z'.cycle
  · intro hb
    have hback := (S.gain (h.leg q p (h.near_symm hpq))).bounds hb
    have hVW : W+C ≤ V := by linarith [h.cost_nonneg]
    apply z.persists
    simpa only [sub_sub_cancel] using ((S.filtration p).bounds V (k+1)).sub_mem
      ((S.filtration p).bounds_mono hVW _ hback) (z.return_class h hpq hV)
  · exact fun hb => z'.persists ((S.filtration q).bounds_mono
      (show W ≤ V by linarith [h.cost_nonneg]) _ hb)

/-- Two source parameters in descending penalty order at the same sample
can be compared without enlarging that sample's ceiling. -/
private theorem same_first {a b : Parameter} (he : a.1 = b.1) : h.Near a b := by
  unfold Costs.Near
  rw [he,sub_self,abs_zero]
  exact h.pos

theorem downward {a b : Parameter} (z' : S.Reference q W V k)
    (hpq : h.Near p q) (hs : p.2 = q.2) (ht : q.1 ≤ p.1)
    (ha : a.1 = p.1) (hb : b.1 = q.1) (hV : W+(C+C) ≤ V) :
    inducedChain (S.map a b) (k+1) (z.image a) - z'.image b ∈
      (S.filtration b).bounds (W+(C+C)) (k+1) := by
  have hpa := same_first h ha.symm
  have hqb := same_first h hb.symm
  have hpb : h.Near p b := by simpa only [Costs.Near,hb] using hpq
  have hnab : h.Near a b := by simpa only [Costs.Near,ha,hb] using hpq
  have h₁ := h.compose hpa hnab hpb z.cycle
  have h₂ := h.compose hpq hqb hpb z.cycle
  have hm := (S.gain (h.leg q b hqb)).bounds (z.match_reference h z' hpq hs ht hV)
  let β := (S.filtration b).bounds (W+(C+C)) (k+1)
  have hm' := (S.filtration b).bounds_mono (show W+C ≤ W+(C+C) by linarith [h.cost_nonneg]) _ hm
  change inducedChain _ _ (z.image a) - inducedChain _ _ z'.chain ∈ β
  dsimp only [image] at hm' ⊢
  rw [map_sub] at hm'
  have hsum := β.add_mem (β.sub_mem h₁ h₂) hm'
  convert hsum using 1
  abel

end Reference
end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CappedSystem
