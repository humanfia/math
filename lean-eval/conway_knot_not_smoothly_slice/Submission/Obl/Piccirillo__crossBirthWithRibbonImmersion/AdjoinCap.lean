import Submission.Lib.RibbonImmersion
import Submission.Lib.MarkedSuperlevels.Extension

namespace Submission.Obl.Piccirillo__crossBirthWithRibbonImmersion

open Function Set Filter LeanEval.KnotTheory
open Lib.RibbonSurface Lib.RibbonImmersion Lib.BandedUnlink
open scoped ContDiff Topology

/-- Attach an embedded component whose parameter and spatial images are both
disjoint from the old sheet. The old rectangles still account for every double point. -/
theorem adjoin_cap {A B : Set Plane} (cA : IsCompact A) (cB : IsCompact B) (sep : Disjoint A B)
    {g X : Plane → R3} (ribbon : IsRibbon A g) (sX : ContDiff ℝ ∞ X)
    (iX : InjOn X B) (imX : ∀ x ∈ B, Injective (fderiv ℝ X x))
    (space : Disjoint (g '' A) (X '' B)) :
    ∃ G, IsRibbon (A ∪ B) G ∧ EqOn G g A ∧ EqOn G X B := by
  obtain ⟨sg,ig,n,q,sq,iq,jq,feet,dbl⟩ := ribbon
  obtain ⟨w,sw,_,supp,agree⟩ := Lib.MarkedSuperlevels.compact_germ_extension
    (f := X - g) cB cA.isClosed.isOpen_compl (disjoint_left.mp sep.symm) (sX.sub sg).contDiffOn
  let G := g + w
  have nearA (x : Plane) (hx : x ∈ A) : G =ᶠ[𝓝 x] g := by
    have hn : x ∉ tsupport w := fun hit => supp hit hx
    filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hn] with y hy
    have zero : w y = 0 := notMem_support.mp (fun hs => hy (subset_closure hs))
    simp [G,zero]
  have nearB (x : Plane) (hx : x ∈ B) : G =ᶠ[𝓝 x] X := by
    filter_upwards [agree x hx] with y hy
    simp only [G,Pi.add_apply,hy,Pi.sub_apply,add_sub_cancel]
  have sameA : EqOn G g A := fun x hx => (nearA x hx).eq_of_nhds
  have sameB : EqOn G X B := fun x hx => (nearB x hx).eq_of_nhds
  have boundary {x : Plane} (hx : x ∈ A) : x ∈ frontier (A ∪ B) ↔ x ∈ frontier A := by
    have noB : x ∉ interior B := fun hit => disjoint_left.mp sep hx (interior_subset hit)
    have cs : Disjoint (closure A) (closure B) := by rwa [cA.isClosed.closure_eq,cB.isClosed.closure_eq]
    simp only [frontier,(cA.isClosed.union cB.isClosed).closure_eq,cA.isClosed.closure_eq,
      interior_union_of_disjoint_closure cs,Set.mem_sdiff,mem_union,hx,noB,true_or,or_false,true_and]
  refine ⟨G,⟨sg.add sw,?_,n,q,sq,iq,jq,?_,?_⟩,sameA,sameB⟩
  · rintro x (hx | hx)
    · rw [(nearA x hx).fderiv_eq]; exact ig x hx
    · rw [(nearB x hx).fderiv_eq]; exact imX x hx
  · intro b i u hu
    obtain ⟨mem,front⟩ := feet b i u hu
    exact ⟨Or.inl mem,(boundary mem).trans front⟩
  · intro x hx y hy ne
    have cross {a b : Plane} (ha : a ∈ A) (hb : b ∈ B) : G a ≠ G b := by
      rw [sameA ha,sameB hb]
      exact fun eq => disjoint_left.mp space (mem_image_of_mem g ha) (eq ▸ mem_image_of_mem X hb)
    constructor
    · intro eq
      rcases hx with hxa | hxb <;> rcases hy with hya | hyb
      · exact (dbl x hxa y hya ne).mp ((sameA hxa).symm.trans (eq.trans (sameA hya)))
      · exact (cross hxa hyb eq).elim
      · exact (cross hya hxb eq.symm).elim
      · exact (ne (iX hxb hyb ((sameB hxb).symm.trans (eq.trans (sameB hyb))))).elim
    · rintro ⟨b,i,t,ht,hxq,hyq⟩
      have mid : ((1/2,t) : Plane) ∈ strip := ⟨by norm_num [Set.mem_Icc],ht⟩
      have hxa : x ∈ A := hxq ▸ (feet b i _ mid).1
      have hya : y ∈ A := hyq ▸ (feet (!b) i _ mid).1
      exact (sameA hxa).trans (((dbl x hxa y hya ne).mpr ⟨b,i,t,ht,hxq,hyq⟩).trans (sameA hya).symm)

end Submission.Obl.Piccirillo__crossBirthWithRibbonImmersion
